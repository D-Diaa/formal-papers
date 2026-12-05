module

public import PaperLib.Analysis.BanachLatticeAlgebra.Complexification
public import Mathlib.Analysis.Normed.Algebra.Spectrum

import PaperLib.Analysis.Normed.BanachLattice.OrderedDual
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Complex Lattice Homomorphisms and the Schaefer–Wolff–Arendt Theorem

This module develops operator and spectral theory for complexified Banach lattices under standard
Lean axioms:

1. **Complex lattice homomorphisms, isomorphisms, and complex center**: `IsComplexLatticeHom`,
   `IsComplexLatticeIso`, and `IsComplexCentral` on
   `BanachLatticeAlgebra.BanachLatticeComplexification`, with complete characterizations via Riesz
   homomorphisms, join-preserving continuous linear equivalences, and `rePart` / `imPart` central
   operators.
2. **Schaefer–Wolff–Arendt theorem (`schaefer_wolff_arendt`)**: a complex lattice isomorphism `T`
   on `BanachLatticeAlgebra.BanachLatticeComplexification X` is complex central if and only if
   `spectrum ℂ T ⊆ [0, ∞)`, proved without Dedekind completeness on `X` via inverse-closedness of
   `(BanachLatticeAlgebra.CentralOperator X)_ℂ`, order-dualization to
   `BanachLatticeAlgebra.RegularOperator X ℝ`, and Boolean-algebra orbit dichotomy on
   `BanachLatticeAlgebra.BandProjection`.

## Main declarations

- `BanachLatticeAlgebra.BanachLatticeComplexification.IsComplexLatticeHom`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.isComplexLatticeHom_iff_exists_map_sup`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.IsComplexLatticeIso`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.isComplexLatticeIso_iff_exists_equiv`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.IsComplexCentral`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.isComplexCentral_complexify_iff`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.isComplexCentral_iff_rePart_and_imPart`
- `BanachLatticeAlgebra.BanachLatticeComplexification.schaefer_wolff_arendt`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.schaefer_wolff_arendt_subset`,
  `BanachLatticeAlgebra.BanachLatticeComplexification.finTwoSwap_isComplexLatticeIso_not_central`
-/

public section

open Filter Metric Topology
open scoped ENNReal
open BanachLatticeAlgebra (RegularOperator BandProjection CentralOperator)

universe u v w

/-! ### Section 1: Complex Lattice Homomorphisms, Isomorphisms, and Complex Center -/

namespace BanachLatticeAlgebra.BanachLatticeComplexification

section ComplexLatticeHom
variable {X : Type u} {Y : Type v} {Z : Type w}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Lattice Y] [IsOrderedAddMonoid Y]
  [PosSMulMono ℝ Y] [HasSolidNorm Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Lattice Z] [IsOrderedAddMonoid Z]
  [PosSMulMono ℝ Z] [HasSolidNorm Z] [CompleteSpace Z]

/-- A bounded `ℂ`-linear operator `T : X_ℂ →L[ℂ] Y_ℂ` between complexified Banach lattices is a
*complex lattice homomorphism* if `T (ofReal (complexAbs z)) = ofReal (complexAbs (T z))` for every
`z : BanachLatticeComplexification X` (Meyer-Nieberg, *Banach Lattices*, §2.2). -/
def IsComplexLatticeHom
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) : Prop :=
  ∀ z : BanachLatticeComplexification X,
    T (ofReal (complexAbs z)) = ofReal (complexAbs (T z))

theorem isComplexLatticeHom_def
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y) :
    IsComplexLatticeHom T =
      ∀ z : BanachLatticeComplexification X,
        T (ofReal (complexAbs z)) = ofReal (complexAbs (T z)) := by rfl

@[simp, grind =]
theorem isComplexLatticeHom_iff
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y} :
    IsComplexLatticeHom T ↔
      ∀ z : BanachLatticeComplexification X,
        T (ofReal (complexAbs z)) = ofReal (complexAbs (T z)) := by rfl

/-- The identity operator on `BanachLatticeComplexification X` is a complex lattice homomorphism.
-/
theorem isComplexLatticeHom_id :
    IsComplexLatticeHom (ContinuousLinearMap.id ℂ (BanachLatticeComplexification X)) := by
  intro _; rfl

/-- `1 : X_ℂ →L[ℂ] X_ℂ` is a complex lattice homomorphism. -/
theorem isComplexLatticeHom_one :
    IsComplexLatticeHom
      (1 : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X) :=
  isComplexLatticeHom_id

/-- Composition of complex lattice homomorphisms is a complex lattice homomorphism. -/
theorem IsComplexLatticeHom.comp
    {S : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Z}
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hS : IsComplexLatticeHom S) (hT : IsComplexLatticeHom T) :
    IsComplexLatticeHom (S.comp T) := by
  intro z
  rw [isComplexLatticeHom_iff] at hS hT
  simp only [ContinuousLinearMap.comp_apply, hT z, hS (T z)]

/-- Multiplication of complex lattice endomorphisms preserves `IsComplexLatticeHom`. -/
theorem IsComplexLatticeHom.mul
    {S T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hS : IsComplexLatticeHom S) (hT : IsComplexLatticeHom T) :
    IsComplexLatticeHom (S * T) := hS.comp hT

/-- Every complex lattice homomorphism has vanishing imaginary part (`imPart T = 0`). -/
theorem IsComplexLatticeHom.imPart_eq_zero
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) : imPart T = 0 := by
  rw [isComplexLatticeHom_iff] at hT
  have hnonneg : ∀ {x : X}, 0 ≤ x → imPart T x = 0 := fun {x} hx ↦ by
    have h1 := congrArg im (hT (ofReal x))
    rw [complexAbs_ofReal, abs_of_nonneg hx, ofReal_im] at h1
    exact h1
  ext x
  rw [← posPart_sub_negPart x, map_sub, hnonneg (posPart_nonneg x),
    hnonneg (negPart_nonneg x), sub_zero, zero_apply]

/-- Every complex lattice homomorphism is the complexification of its real part
(`T = complexify (rePart T)`). -/
theorem IsComplexLatticeHom.eq_complexify_rePart
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) : T = complexify (rePart T) := by
  have h0 : complexify (0 : X →L[ℝ] Y) = 0 := by ext z <;> simp
  conv_lhs => rw [eq_complexify_rePart_add_I_smul_imPart T]
  rw [hT.imPart_eq_zero, h0, smul_zero, add_zero]

/-- For a complex lattice homomorphism `T`, `complexAbs (T z) = rePart T (complexAbs z)`. -/
theorem IsComplexLatticeHom.complexAbs_apply
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) (z : BanachLatticeComplexification X) :
    complexAbs (T z) = rePart T (complexAbs z) := by
  have h1 := congrArg re (isComplexLatticeHom_iff.mp hT z)
  rwa [← rePart_apply, ofReal_re, eq_comm] at h1

/-- The real part of a complex lattice homomorphism preserves lattice modulus. -/
theorem IsComplexLatticeHom.rePart_map_abs
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) (x : X) : |rePart T x| = rePart T |x| := by
  have h1 := hT.complexAbs_apply (ofReal x)
  have h2 : T (ofReal x) = ofReal (rePart T x) := by
    conv_lhs => rw [hT.eq_complexify_rePart, complexify_ofReal]
  rwa [h2, complexAbs_ofReal, complexAbs_ofReal] at h1

private lemma two_smul_sup_eq_add_abs_sub {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] (a b : E) :
    (2 : ℝ) • (a ⊔ b) = a + b + |a - b| := by
  have hsup : a ⊔ b = (a - b)⁺ + b := by
    rw [posPart_def, sup_add, sub_add_cancel, zero_add]
  calc (2 : ℝ) • (a ⊔ b)
      = ((a - b)⁺ + b) + ((a - b)⁺ + b) := by rw [two_smul, hsup]
    _ = ((a - b)⁺ - (a - b)⁻ + b) + b + ((a - b)⁺ + (a - b)⁻) := by abel
    _ = a + b + |a - b| := by rw [posPart_sub_negPart, sub_add_cancel, posPart_add_negPart]

/-- The real part of a complex lattice homomorphism is a Riesz homomorphism preserving binary
suprema (`rePart T (a ⊔ b) = rePart T a ⊔ rePart T b`). -/
theorem IsComplexLatticeHom.rePart_map_sup
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) (a b : X) :
    rePart T (a ⊔ b) = rePart T a ⊔ rePart T b := by
  have h2 : (2 : ℝ) • rePart T (a ⊔ b) = (2 : ℝ) • (rePart T a ⊔ rePart T b) := by
    rw [← map_smul, two_smul_sup_eq_add_abs_sub, map_add, map_add, ← hT.rePart_map_abs,
      map_sub, ← two_smul_sup_eq_add_abs_sub]
  simpa [inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using congrArg ((2 : ℝ)⁻¹ • ·) h2

/-- The real part of a complex lattice homomorphism preserves binary infima. -/
theorem IsComplexLatticeHom.rePart_map_inf
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) (a b : X) :
    rePart T (a ⊓ b) = rePart T a ⊓ rePart T b := by
  have h : a ⊓ b = -((-a) ⊔ (-b)) := by rw [neg_sup, neg_neg, neg_neg]
  rw [h, map_neg, hT.rePart_map_sup, map_neg, map_neg, neg_sup, neg_neg, neg_neg]

/-- The real part of a complex lattice homomorphism is a positive linear operator. -/
theorem IsComplexLatticeHom.isPositiveLinearMap_rePart
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) : IsPositiveLinearMap (rePart T) :=
  (isPositiveLinearMap_iff _).mpr fun x hx ↦ by
    rw [← abs_of_nonneg hx, ← hT.rePart_map_abs]; exact abs_nonneg _

/-- Every complex lattice homomorphism is complex regular. -/
theorem IsComplexLatticeHom.isComplexRegular
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y}
    (hT : IsComplexLatticeHom T) : IsComplexRegular T :=
  ⟨.of_isPositiveLinearMap hT.isPositiveLinearMap_rePart,
    hT.imPart_eq_zero ▸ ContinuousLinearMap.isRegular_zero⟩

/-- `complexify S` is a complex lattice homomorphism if and only if `S` preserves binary suprema.
-/
theorem isComplexLatticeHom_complexify_iff {S : X →L[ℝ] Y} :
    IsComplexLatticeHom (complexify S) ↔ ∀ a b : X, S (a ⊔ b) = S a ⊔ S b := by
  refine ⟨fun h a b ↦ by simpa only [rePart_complexify] using h.rePart_map_sup a b,
    fun hsup ↦ isComplexLatticeHom_iff.mpr fun z ↦ ?_⟩
  rw [complexify_ofReal, complexAbs_complexify_of_map_sup S hsup z]

/-- **Characterization of Complex Lattice Homomorphisms**: `T : X_ℂ →L[ℂ] Y_ℂ` satisfies
`IsComplexLatticeHom T` if and only if `T = complexify S` for some continuous Riesz homomorphism
`S : X →L[ℝ] Y`. -/
theorem isComplexLatticeHom_iff_exists_map_sup
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification Y} :
    IsComplexLatticeHom T ↔
      ∃ S : X →L[ℝ] Y, (∀ a b : X, S (a ⊔ b) = S a ⊔ S b) ∧ T = complexify S := by
  refine ⟨fun hT ↦ ⟨rePart T, hT.rePart_map_sup, hT.eq_complexify_rePart⟩, ?_⟩
  rintro ⟨_, hsup, rfl⟩
  exact isComplexLatticeHom_complexify_iff.mpr hsup

end ComplexLatticeHom

section ComplexLatticeIsoAndCenter
variable {X : Type u}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

/-- A bounded `ℂ`-linear operator `T : X_ℂ →L[ℂ] X_ℂ` is a *complex lattice isomorphism* if `T` is
a complex lattice homomorphism admitting a two-sided inverse `T_inv` that is also a complex lattice
homomorphism. -/
def IsComplexLatticeIso
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X) : Prop :=
  IsComplexLatticeHom T ∧
    ∃ T_inv : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X,
      T * T_inv = 1 ∧ T_inv * T = 1 ∧ IsComplexLatticeHom T_inv

theorem isComplexLatticeIso_def
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X) :
    IsComplexLatticeIso T =
      (IsComplexLatticeHom T ∧
        ∃ T_inv : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X,
          T * T_inv = 1 ∧ T_inv * T = 1 ∧ IsComplexLatticeHom T_inv) := by rfl

@[simp, grind =]
theorem isComplexLatticeIso_iff
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X} :
    IsComplexLatticeIso T ↔
      IsComplexLatticeHom T ∧
        ∃ T_inv : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X,
          T * T_inv = 1 ∧ T_inv * T = 1 ∧ IsComplexLatticeHom T_inv := by rfl

/-- Every complex lattice isomorphism is a unit in the Banach algebra `X_ℂ →L[ℂ] X_ℂ`. -/
theorem IsComplexLatticeIso.isUnit
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hT : IsComplexLatticeIso T) : IsUnit T := by
  obtain ⟨_, T_inv, h1, h2, _⟩ := isComplexLatticeIso_iff.mp hT
  exact ⟨⟨T, T_inv, h1, h2⟩, rfl⟩

/-- `0` never belongs to `spectrum ℂ T` for a complex lattice isomorphism `T`. -/
theorem IsComplexLatticeIso.zero_notMem_spectrum
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hT : IsComplexLatticeIso T) : (0 : ℂ) ∉ spectrum ℂ T := by
  rw [spectrum.notMem_iff, map_zero, zero_sub]
  exact hT.isUnit.neg

/-- **Characterization of Complex Lattice Isomorphisms**: `T : X_ℂ →L[ℂ] X_ℂ` satisfies
`IsComplexLatticeIso T` if and only if `T = complexify S.toContinuousLinearMap` for a
join-preserving continuous linear equivalence `S : X ≃L[ℝ] X`. -/
theorem isComplexLatticeIso_iff_exists_equiv
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X} :
    IsComplexLatticeIso T ↔
      ∃ S : X ≃L[ℝ] X, (∀ a b : X, S (a ⊔ b) = S a ⊔ S b) ∧
        T = complexify S.toContinuousLinearMap := by
  rw [isComplexLatticeIso_iff]
  refine ⟨fun ⟨hT, T_inv, h1, h2, hT_inv⟩ ↦ ?_, ?_⟩
  · have hcomp1 : (rePart T).comp (rePart T_inv) = ContinuousLinearMap.id ℝ X := by
      have hc : complexify ((rePart T).comp (rePart T_inv)) =
          complexify (ContinuousLinearMap.id ℝ X) := by
        rw [complexify_comp, ← hT.eq_complexify_rePart,
          ← hT_inv.eq_complexify_rePart, complexify_id]
        exact h1
      simpa only [rePart_complexify] using congrArg rePart hc
    have hcomp2 : (rePart T_inv).comp (rePart T) = ContinuousLinearMap.id ℝ X := by
      have hc : complexify ((rePart T_inv).comp (rePart T)) =
          complexify (ContinuousLinearMap.id ℝ X) := by
        rw [complexify_comp, ← hT.eq_complexify_rePart,
          ← hT_inv.eq_complexify_rePart, complexify_id]
        exact h2
      simpa only [rePart_complexify] using congrArg rePart hc
    let S : X ≃L[ℝ] X := ContinuousLinearEquiv.equivOfInverse (rePart T) (rePart T_inv)
      (fun x ↦ DFunLike.congr_fun hcomp2 x) (fun x ↦ DFunLike.congr_fun hcomp1 x)
    exact ⟨S, hT.rePart_map_sup, hT.eq_complexify_rePart⟩
  · rintro ⟨S, hsup, rfl⟩
    have hsymm_sup : ∀ a b : X, S.symm (a ⊔ b) = S.symm a ⊔ S.symm b := fun a b ↦
      S.injective (by rw [S.apply_symm_apply, hsup, S.apply_symm_apply, S.apply_symm_apply])
    have hc1 : S.toContinuousLinearMap.comp S.symm.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ X := by ext x; simp
    have hc2 : S.symm.toContinuousLinearMap.comp S.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ X := by ext x; simp
    refine ⟨isComplexLatticeHom_complexify_iff.mpr hsup,
      complexify S.symm.toContinuousLinearMap, ?_, ?_,
      isComplexLatticeHom_complexify_iff.mpr hsymm_sup⟩
    · change (complexify S.toContinuousLinearMap).comp (complexify S.symm.toContinuousLinearMap) =
        ContinuousLinearMap.id ℂ _
      rw [← complexify_comp, hc1, complexify_id]
    · change (complexify S.symm.toContinuousLinearMap).comp (complexify S.toContinuousLinearMap) =
        ContinuousLinearMap.id ℂ _
      rw [← complexify_comp, hc2, complexify_id]

/-- A bounded `ℂ`-linear operator `T : X_ℂ →L[ℂ] X_ℂ` is *complex central* if there exists `r > 0`
such that `complexAbs (T z) ≤ r • complexAbs z` for every `z : BanachLatticeComplexification X`. -/
def IsComplexCentral
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X) : Prop :=
  ∃ r > (0 : ℝ), ∀ z : BanachLatticeComplexification X, complexAbs (T z) ≤ r • complexAbs z

theorem isComplexCentral_def
    (T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X) :
    IsComplexCentral T =
      (∃ r > (0 : ℝ),
        ∀ z : BanachLatticeComplexification X, complexAbs (T z) ≤ r • complexAbs z) := by rfl

@[simp, grind =]
theorem isComplexCentral_iff
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X} :
    IsComplexCentral T ↔
      ∃ r > (0 : ℝ),
        ∀ z : BanachLatticeComplexification X, complexAbs (T z) ≤ r • complexAbs z := by rfl

private lemma abs_rot_le_complexAbs (z : BanachLatticeComplexification X) (θ : ℝ) :
    |Real.cos θ • z.re + Real.sin θ • z.im| ≤ complexAbs z := by
  refine sup_le (rot_le_complexAbs z θ) ?_
  have h := rot_le_complexAbs z (θ + Real.pi)
  rw [Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul] at h
  exact (by abel : -(Real.cos θ • z.re + Real.sin θ • z.im) =
    -(Real.cos θ • z.re) + -(Real.sin θ • z.im)) ▸ h

/-- **Real-Slice Equivalence for Complex Central Operators**: for `S : X →L[ℝ] X`, `complexify S`
is complex central if and only if `S` is central (`S.IsCentral`). -/
theorem isComplexCentral_complexify_iff {S : X →L[ℝ] X} :
    IsComplexCentral (complexify S) ↔ S.IsCentral := by
  rw [isComplexCentral_iff, ContinuousLinearMap.isCentral_iff]
  refine ⟨fun ⟨r, hr, hbd⟩ ↦ ⟨r, hr, fun x ↦ ?_⟩, fun ⟨r, hr, hbd⟩ ↦ ⟨r, hr, fun z ↦ ?_⟩⟩
  · simpa only [complexify_ofReal, complexAbs_ofReal] using hbd (ofReal x)
  · refine complexAbs_le_iff.mpr fun θ ↦ ?_
    have hid : Real.cos θ • (complexify S z).re + Real.sin θ • (complexify S z).im =
        S (Real.cos θ • z.re + Real.sin θ • z.im) := by simp
    rw [hid]
    exact (le_abs_self _).trans <| (hbd _).trans <|
      smul_le_smul_of_nonneg_left (abs_rot_le_complexAbs z θ) hr.le

/-- **Coordinate Characterization of Complex Central Operators**: `T : X_ℂ →L[ℂ] X_ℂ` satisfies
`IsComplexCentral T` if and only if both `rePart T` and `imPart T` are central operators on `X`. -/
theorem isComplexCentral_iff_rePart_and_imPart
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X} :
    IsComplexCentral T ↔ (rePart T).IsCentral ∧ (imPart T).IsCentral := by
  refine ⟨fun hT ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
  · obtain ⟨r, hr, hbd⟩ := isComplexCentral_iff.mp hT
    refine ⟨⟨r, hr, fun x ↦ ?_⟩, ⟨r, hr, fun x ↦ ?_⟩⟩
    · have h1 := (abs_re_le_complexAbs (T (ofReal x))).trans (hbd (ofReal x))
      rwa [apply_ofReal_eq_rePart_imPart, complexAbs_ofReal] at h1
    · have h1 := (abs_im_le_complexAbs (T (ofReal x))).trans (hbd (ofReal x))
      rwa [apply_ofReal_eq_rePart_imPart, complexAbs_ofReal] at h1
  · obtain ⟨r₁, hr₁, h₁⟩ := isComplexCentral_iff.mp (isComplexCentral_complexify_iff.mpr hre)
    obtain ⟨r₂, hr₂, h₂⟩ := isComplexCentral_iff.mp (isComplexCentral_complexify_iff.mpr him)
    refine isComplexCentral_iff.mpr ⟨r₁ + r₂, add_pos hr₁ hr₂, fun z ↦ ?_⟩
    conv_lhs => rw [eq_complexify_rePart_add_I_smul_imPart T]
    calc complexAbs (complexify (rePart T) z + Complex.I • complexify (imPart T) z)
        ≤ complexAbs (complexify (rePart T) z) + complexAbs (Complex.I • complexify (imPart T) z) :=
          complexAbs_add_le _ _
      _ = complexAbs (complexify (rePart T) z) + complexAbs (complexify (imPart T) z) := by
          rw [complexAbs_smul, Complex.norm_I, one_smul]
      _ ≤ r₁ • complexAbs z + r₂ • complexAbs z := add_le_add (h₁ z) (h₂ z)
      _ = (r₁ + r₂) • complexAbs z := (add_smul r₁ r₂ _).symm

/-- Every complex central operator is complex regular. -/
theorem IsComplexCentral.isComplexRegular
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hT : IsComplexCentral T) : IsComplexRegular T :=
  let ⟨hre, him⟩ := isComplexCentral_iff_rePart_and_imPart.mp hT
  ⟨hre.isRegular, him.isRegular⟩

end ComplexLatticeIsoAndCenter

/-! ### Section 2: The Schaefer–Wolff–Arendt Theorem -/

section SchaeferWolffArendt

private lemma star_mul_eq {A : Type*} [Ring A] (z w : BanachLatticeComplexification A) :
    star (z * w) = star z * star w := by ext <;> simp [add_comm]

private lemma star_one_eq {A : Type*} [Ring A] :
    star (1 : BanachLatticeComplexification A) = 1 := by ext <;> simp

private lemma isUnit_star_of_isUnit {A : Type*} [Ring A]
    {z : BanachLatticeComplexification A} (hz : IsUnit z) : IsUnit (star z) := by
  obtain ⟨u, rfl⟩ := hz
  refine ⟨⟨star (u : BanachLatticeComplexification A),
    star (↑u⁻¹ : BanachLatticeComplexification A), ?_, ?_⟩, rfl⟩
  · rw [← star_mul_eq, Units.mul_inv, star_one_eq]
  · rw [← star_mul_eq, Units.inv_mul, star_one_eq]

private lemma star_mul_self_ofReal {R : Type*} [CommRing R] [Module ℝ R]
    (z : BanachLatticeComplexification R) :
    star z * z = ofReal (z.re * z.re + z.im * z.im) := by
  ext
  · simp [sub_neg_eq_add]
  · simp [_root_.mul_comm, neg_add_cancel]

private lemma isUnit_ofReal_iff {A : Type*} [Ring A] [Module ℝ A]
    {a : A} : IsUnit (ofReal a : BanachLatticeComplexification A) ↔ IsUnit a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hmul : a * (↑u⁻¹ : BanachLatticeComplexification A).re = 1 := by
      have h1 := congrArg re (hu ▸ u.mul_inv); simpa using h1
    have hinv : (↑u⁻¹ : BanachLatticeComplexification A).re * a = 1 := by
      have h1 := congrArg re (hu ▸ u.inv_mul); simpa using h1
    exact ⟨⟨a, (↑u⁻¹ : BanachLatticeComplexification A).re, hmul, hinv⟩, rfl⟩
  · subst hu
    refine ⟨⟨ofReal (u : A), ofReal (↑u⁻¹ : A), ?_, ?_⟩, rfl⟩
    · rw [← ofReal_mul, Units.mul_inv, ofReal_one]
    · rw [← ofReal_mul, Units.inv_mul, ofReal_one]

/-- Complexification of an `ℝ`-algebra isomorphism `A ≃ₐ[ℝ] B` to a `ℂ`-algebra isomorphism
`BanachLatticeComplexification A ≃ₐ[ℂ] BanachLatticeComplexification B`. -/
private def complexifyAlgEquiv {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
    (Ψ : A ≃ₐ[ℝ] B) :
    BanachLatticeComplexification A ≃ₐ[ℂ] BanachLatticeComplexification B where
  toFun z := ⟨Ψ z.re, Ψ z.im⟩
  invFun w := ⟨Ψ.symm w.re, Ψ.symm w.im⟩
  left_inv z := by ext <;> simp
  right_inv w := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_add' z w := by ext <;> simp
  commutes' c := by
    rw [algebraMap_apply, algebraMap_apply]
    ext <;> simp

private def continuousMapComplexAlgEquiv (K : Type*) [TopologicalSpace K] :
    BanachLatticeComplexification C(K, ℝ) ≃ₐ[ℂ] C(K, ℂ) where
  toFun z := ⟨fun t ↦ ⟨z.re t, z.im t⟩,
    ((Complex.continuous_ofReal.comp z.re.continuous).add
      ((Complex.continuous_ofReal.comp z.im.continuous).mul continuous_const)).congr
      fun t ↦ (Complex.mk_eq_add_mul_I (z.re t) (z.im t)).symm⟩
  invFun F := ⟨⟨fun t ↦ (F t).re, Complex.continuous_re.comp F.continuous⟩,
    ⟨fun t ↦ (F t).im, Complex.continuous_im.comp F.continuous⟩⟩
  left_inv _ := by ext t <;> rfl
  right_inv _ := by ext t; rfl
  map_mul' _ _ := by ext t; apply Complex.ext <;> simp
  map_add' _ _ := by ext t; apply Complex.ext <;> simp
  commutes' _ := by
    rw [algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    ext t; apply Complex.ext <;> simp

section ForwardDirection
variable {X : Type u}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

private noncomputable def opComplexifyAlgEquiv :
    BanachLatticeComplexification (X →L[ℝ] X) ≃ₐ[ℂ]
      (BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X) where
  toFun W := complexify W.re + Complex.I • complexify W.im
  invFun T := ⟨rePart T, imPart T⟩
  left_inv W := by ext <;> simp
  right_inv T := (eq_complexify_rePart_add_I_smul_imPart T).symm
  map_mul' W₁ W₂ := by
    have hsub : ∀ A B : X →L[ℝ] X, complexify (A - B) = complexify A - complexify B :=
      fun A B ↦ by ext u <;> simp
    ext z <;>
    · simp only [mul_re, mul_im, add_apply, smul_apply, mul_apply_eq_comp,
        complexify_add, hsub, sub_apply, smul_re, smul_im, add_re, add_im, sub_re, sub_im,
        complexify_apply_re, complexify_apply_im, Complex.I_re, Complex.I_im,
        zero_smul, one_smul, zero_sub, zero_add, map_add, map_neg]
      abel
  map_add' W₁ W₂ := by
    simp only [add_re, add_im, complexify_add, smul_add]
    abel
  commutes' c := by
    rw [algebraMap_apply, Algebra.algebraMap_eq_smul_one]
    ext z <;>
    · simp [show (1 : X →L[ℝ] X) = ContinuousLinearMap.id ℝ X from rfl, sub_eq_add_neg]

private noncomputable def embedCentralAlgHom :
    BanachLatticeComplexification (CentralOperator X) →ₐ[ℂ]
      (BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X) :=
  (opComplexifyAlgEquiv (X := X)).toAlgHom.comp
    { toFun := fun Z ↦ ⟨Z.re.toContinuousLinearMap, Z.im.toContinuousLinearMap⟩
      map_one' := by ext <;> rfl
      map_mul' := fun _ _ ↦ by ext <;> rfl
      map_zero' := by ext <;> rfl
      map_add' := fun _ _ ↦ by ext <;> rfl
      commutes' := fun c ↦ by
        rw [algebraMap_apply, algebraMap_apply]
        ext <;> simp }

private lemma isUnit_embedCentralAlgHom_iff
    {Z : BanachLatticeComplexification (CentralOperator X)} :
    IsUnit (embedCentralAlgHom Z) ↔ IsUnit Z := by
  refine ⟨fun hU ↦ ?_, fun hZ ↦ hZ.map embedCentralAlgHom⟩
  let W : BanachLatticeComplexification (X →L[ℝ] X) :=
    ⟨Z.re.toContinuousLinearMap, Z.im.toContinuousLinearMap⟩
  have hW : IsUnit W := by
    simpa [embedCentralAlgHom, W] using hU.map (opComplexifyAlgEquiv (X := X)).symm.toAlgHom
  let D : CentralOperator X := Z.re * Z.re + Z.im * Z.im
  have hprod : star W * W = ofReal D.toContinuousLinearMap := by
    refine BanachLatticeComplexification.ext ?_ ?_
    · simp [W, D, sub_neg_eq_add]
    · have hc : Z.im.toContinuousLinearMap * Z.re.toContinuousLinearMap =
          Z.re.toContinuousLinearMap * Z.im.toContinuousLinearMap := by
        rw [← CentralOperator.toContinuousLinearMap_mul,
          ← CentralOperator.toContinuousLinearMap_mul, _root_.mul_comm]
      simp [W, D, hc]
  have hD_clm : IsUnit D.toContinuousLinearMap :=
    isUnit_ofReal_iff.mp (hprod ▸ (isUnit_star_of_isUnit hW).mul hW)
  have hD_unit : IsUnit (ofReal D : BanachLatticeComplexification (CentralOperator X)) :=
    isUnit_ofReal_iff.mpr (CentralOperator.isUnit_toContinuousLinearMap_iff.mp hD_clm)
  rw [← star_mul_self_ofReal] at hD_unit
  exact isUnit_of_mul_isUnit_right hD_unit

private lemma sWA_forward
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hIso : IsComplexLatticeIso T) (hCent : IsComplexCentral T) :
    ∀ μ ∈ spectrum ℂ T, μ.im = 0 ∧ 0 ≤ μ.re := by
  by_cases hN : Nontrivial X
  · obtain ⟨S, hsup, rfl⟩ := isComplexLatticeIso_iff_exists_equiv.mp hIso
    have hSCent : S.toContinuousLinearMap.IsCentral :=
      isComplexCentral_complexify_iff.mp hCent
    let Sc : CentralOperator X := ⟨S.toContinuousLinearMap, hSCent⟩
    have hSpos : IsPositiveLinearMap S.toContinuousLinearMap :=
      (isPositiveLinearMap_iff _).mpr fun x hx ↦ by
        have hx0 : S x = S (x ⊔ 0) := congrArg S (sup_eq_left.mpr hx).symm
        change 0 ≤ S x
        rw [hx0, hsup, map_zero]
        exact le_sup_right
    have hSc_pos : (0 : CentralOperator X) ≤ Sc :=
      CentralOperator.nonneg_iff_isPositiveLinearMap.mpr hSpos
    have hT_eq : complexify S.toContinuousLinearMap = embedCentralAlgHom (ofReal Sc) := by
      have h0 : complexify (0 : X →L[ℝ] X) = 0 := by ext z <;> simp
      simp [embedCentralAlgHom, opComplexifyAlgEquiv, Sc, h0]
    have hspec_eq : spectrum ℂ (complexify S.toContinuousLinearMap) =
        spectrum ℂ (ofReal Sc : BanachLatticeComplexification (CentralOperator X)) := by
      rw [hT_eq]
      ext μ
      rw [spectrum.mem_iff, spectrum.mem_iff, not_iff_not, ← embedCentralAlgHom.commutes μ,
        ← map_sub]
      exact isUnit_embedCentralAlgHom_iff
    obtain ⟨K, tK, cK, _, _, Ψ, _, hΨsup, _⟩ :=
      CentralOperator.exists_algEquiv_continuousMap (X := X)
    let Φ : BanachLatticeComplexification (CentralOperator X) ≃ₐ[ℂ] C(K, ℂ) :=
      (complexifyAlgEquiv Ψ).trans (continuousMapComplexAlgEquiv K)
    intro μ hμ
    rw [hspec_eq, ← AlgEquiv.spectrum_eq Φ] at hμ
    have hΦ_nonneg : ∀ t : K, 0 ≤ Ψ Sc t := fun t ↦ by
      have hsup0 : Ψ Sc = Ψ (Sc ⊔ 0) := congrArg Ψ (sup_eq_left.mpr hSc_pos).symm
      rw [hsup0, hΨsup, map_zero]
      exact le_sup_right
    have hΦ_apply : ∀ t : K, Φ (ofReal Sc) t = ((Ψ Sc t : ℝ) : ℂ) := fun t ↦ by
      simp [Φ, complexifyAlgEquiv, continuousMapComplexAlgEquiv]
      rfl
    by_contra hbad
    have hne : ∀ t : K, (algebraMap ℂ C(K, ℂ) μ - Φ (ofReal Sc)) t ≠ 0 := fun t h0 ↦ by
      have heq : μ = ((Ψ Sc t : ℝ) : ℂ) := sub_eq_zero.mp (by simpa [hΦ_apply t] using h0)
      subst heq
      exact hbad ⟨Complex.ofReal_im _, by simpa using hΦ_nonneg t⟩
    let G : C(K, ℂ) := algebraMap ℂ C(K, ℂ) μ - Φ (ofReal Sc)
    let G_inv : C(K, ℂ) := ⟨fun t ↦ (G t)⁻¹, G.continuous.inv₀ hne⟩
    have hunit : IsUnit G :=
      ⟨⟨G, G_inv, by ext t; exact mul_inv_cancel₀ (hne t),
        by ext t; exact inv_mul_cancel₀ (hne t)⟩, rfl⟩
    exact hμ hunit
  · rw [not_nontrivial_iff_subsingleton] at hN
    have hSub : Subsingleton (BanachLatticeComplexification X) :=
      ⟨fun z w ↦ BanachLatticeComplexification.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
    intro μ hμ
    exfalso
    exact hμ ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

end ForwardDirection

section BooleanAlgebraDichotomy

private lemma orderIso_map_bot {B : Type*} [BooleanAlgebra B] (α : B ≃o B) : α ⊥ = ⊥ :=
  le_bot_iff.mp (α.symm.le_iff_le.mp (by rw [α.symm_apply_apply]; exact bot_le))

private lemma orderIso_map_top {B : Type*} [BooleanAlgebra B] (α : B ≃o B) : α ⊤ = ⊤ :=
  top_le_iff.mp (α.symm.le_iff_le.mp (by rw [α.symm_apply_apply]; exact le_top))

private lemma orderIso_map_compl {B : Type*} [BooleanAlgebra B] (α : B ≃o B) (x : B) :
    α xᶜ = (α x)ᶜ := by
  have hd : Disjoint (α x) (α xᶜ) := by
    rw [disjoint_iff, ← α.map_inf, inf_compl_eq_bot, orderIso_map_bot]
  have hc : Codisjoint (α x) (α xᶜ) := by
    rw [codisjoint_iff, ← α.map_sup, sup_compl_eq_top, orderIso_map_top]
  exact (IsCompl.compl_eq ⟨hd, hc⟩).symm

private lemma orderIso_iterate_bot {B : Type*} [BooleanAlgebra B] (α : B ≃o B) :
    ∀ n : ℕ, (α^[n]) ⊥ = ⊥
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', orderIso_iterate_bot α n, orderIso_map_bot]

private lemma orderIso_iterate_inf {B : Type*} [BooleanAlgebra B] (α : B ≃o B) :
    ∀ (n : ℕ) (x y : B), (α^[n]) (x ⊓ y) = (α^[n]) x ⊓ (α^[n]) y
  | 0, _, _ => rfl
  | n + 1, x, y => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', orderIso_iterate_inf α n, α.map_inf]

private lemma orderIso_iterate_mono {B : Type*} [BooleanAlgebra B] (α : B ≃o B) :
    ∀ {n : ℕ} {x y : B}, x ≤ y → (α^[n]) x ≤ (α^[n]) y
  | 0, _, _, h => h
  | n + 1, _, _, h => by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact α.monotone (orderIso_iterate_mono α h)

private lemma symm_iterate_apply_iterate {B : Type*} [BooleanAlgebra B] (α : B ≃o B) :
    ∀ (n : ℕ) (x : B), (α.symm^[n]) ((α^[n]) x) = x
  | 0, _ => rfl
  | n + 1, x => by
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', α.symm_apply_apply,
        symm_iterate_apply_iterate α n]

private lemma iterate_apply_symm_iterate {B : Type*} [BooleanAlgebra B] (α : B ≃o B) :
    ∀ (n : ℕ) (x : B), (α^[n]) ((α.symm^[n]) x) = x :=
  symm_iterate_apply_iterate α.symm

/-- **Boolean Algebra Orbit Dichotomy**: for any non-identity order automorphism `α : B ≃o B` of a
Boolean algebra `B`, either `α` admits a periodic disjoint cycle of period `p ≥ 2` or for every
`n : ℕ` there exists `b > ⊥` whose iterates `b, α b, …, α^[n] b` are pairwise disjoint. -/
private lemma booleanAlgebra_orbit_dichotomy {B : Type*} [BooleanAlgebra B] (α : B ≃o B)
    (hne : ∃ x : B, α x ≠ x) :
    (∃ (p : ℕ) (b : B), 2 ≤ p ∧ ⊥ < b ∧ (α^[p]) b = b ∧
      ∀ i j : ℕ, i < j → j < p → (α^[i]) b ⊓ (α^[j]) b = ⊥) ∨
    (∀ n : ℕ, ∃ b : B, ⊥ < b ∧ ∀ i j : ℕ, i < j → j ≤ n → (α^[i]) b ⊓ (α^[j]) b = ⊥) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hex_b1 : ∃ b₁ : B, ⊥ < b₁ ∧ b₁ ⊓ α b₁ = ⊥ := by
    rcases Classical.em (x₀ ≤ α x₀) with hle | hle
    · have hnot : ¬ (α x₀ ≤ x₀) := fun h2 ↦ hx₀ (le_antisymm h2 hle)
      have hnot' : ¬ (x₀ᶜ ≤ α x₀ᶜ) := by
        rw [orderIso_map_compl, compl_le_compl_iff_le]; exact hnot
      refine ⟨x₀ᶜ \ α x₀ᶜ, bot_lt_iff_ne_bot.mpr (sdiff_eq_bot_iff.not.mpr hnot'), ?_⟩
      rw [sdiff_eq]
      have hα : α (x₀ᶜ ⊓ (α x₀ᶜ)ᶜ) ≤ α x₀ᶜ := α.monotone inf_le_left
      exact le_bot_iff.mp ((inf_le_inf inf_le_right hα).trans_eq compl_inf_eq_bot)
    · refine ⟨x₀ \ α x₀, bot_lt_iff_ne_bot.mpr (sdiff_eq_bot_iff.not.mpr hle), ?_⟩
      rw [sdiff_eq]
      have hα : α (x₀ ⊓ (α x₀)ᶜ) ≤ α x₀ := α.monotone inf_le_left
      exact le_bot_iff.mp ((inf_le_inf inf_le_right hα).trans_eq compl_inf_eq_bot)
  obtain ⟨b₁, hb₁_pos, hb₁_disj⟩ := hex_b1
  let c : ℕ → B := fun m ↦ Nat.rec b₁ (fun k u ↦ u \ (α^[k + 2]) u) m
  have hc_disj : ∀ m k : ℕ, 1 ≤ k → k ≤ m + 1 → c m ⊓ (α^[k]) (c m) = ⊥ := fun m ↦ by
    induction m with
    | zero =>
      intro k hk1 hk2
      obtain rfl : k = 1 := by omega
      exact hb₁_disj
    | succ m ih =>
      intro k hk1 hk2
      have hle : c (m + 1) ≤ c m := sdiff_le
      rcases Nat.eq_or_lt_of_le hk2 with rfl | hklt
      · have h1 : c (m + 1) ≤ ((α^[m + 2]) (c m))ᶜ := by
          change c m \ (α^[m + 2]) (c m) ≤ _; rw [sdiff_eq]; exact inf_le_right
        have h2 : (α^[m + 2]) (c (m + 1)) ≤ (α^[m + 2]) (c m) := orderIso_iterate_mono α hle
        exact le_bot_iff.mp ((inf_le_inf h1 h2).trans_eq compl_inf_eq_bot)
      · exact le_bot_iff.mp ((inf_le_inf hle (orderIso_iterate_mono α hle)).trans_eq
          (ih k hk1 (by omega)))
  have hpair_of_shift : ∀ {u : B} {N : ℕ},
      (∀ k : ℕ, 1 ≤ k → k ≤ N → u ⊓ (α^[k]) u = ⊥) →
      ∀ i j : ℕ, i < j → j ≤ N → (α^[i]) u ⊓ (α^[j]) u = ⊥ := fun {u N} hsh i j hij hjN ↦ by
    have hj : j = i + (j - i) := (Nat.add_sub_of_le hij.le).symm
    rw [hj, Function.iterate_add_apply, ← orderIso_iterate_inf α i,
      hsh (j - i) (by omega) (by omega), orderIso_iterate_bot]
  rcases Classical.em (∀ m : ℕ, ⊥ < c m) with hall | hall
  · right
    intro n
    exact ⟨c n, hall n, hpair_of_shift (fun k hk1 hk2 ↦ hc_disj n k hk1 (by omega))⟩
  · have hex_zero : ∃ m : ℕ, ⊥ < c m ∧ c (m + 1) = ⊥ := by
      have hex_not : ∃ m₀ : ℕ, ¬ (⊥ < c m₀) := by
        by_contra h
        exact hall fun m ↦ Classical.not_not.mp fun hm ↦ h ⟨m, hm⟩
      obtain ⟨m₀, hm₀⟩ := hex_not
      induction m₀ with
      | zero => exact absurd hb₁_pos hm₀
      | succ m ih =>
        rcases Classical.em (⊥ < c m) with hm | hm
        · exact ⟨m, hm, (eq_bot_or_bot_lt (c (m + 1))).resolve_right hm₀⟩
        · exact ih hm
    obtain ⟨m, hm_pos, hm_next⟩ := hex_zero
    set u : B := c m
    set p : ℕ := m + 2
    have hp2 : 2 ≤ p := by omega
    have hu_le : u ≤ (α^[p]) u := sdiff_eq_bot_iff.mp hm_next
    rcases eq_or_lt_of_le hu_le with heq | hlt
    · left
      exact ⟨p, u, hp2, hm_pos, heq.symm, fun i j hij hjp ↦
        hpair_of_shift (fun k hk1 hk2 ↦ hc_disj m k hk1 (by omega)) i j hij (by omega)⟩
    · right
      set e : B := u \ (α.symm^[p]) u
      have hu_symm_le : (α.symm^[p]) u ≤ u := by
        simpa only [symm_iterate_apply_iterate α p u] using
          orderIso_iterate_mono α.symm (n := p) hu_le
      have he_pos : ⊥ < e := by
        have hnot : ¬ (u ≤ (α.symm^[p]) u) := fun h ↦ hlt.not_ge <| by
          simpa only [iterate_apply_symm_iterate α p u] using
            orderIso_iterate_mono α (n := p) h
        exact bot_lt_iff_ne_bot.mpr (sdiff_eq_bot_iff.not.mpr hnot)
      have hq_le : ∀ q : ℕ, (α.symm^[q * p]) u ≤ u := fun q ↦ by
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, Function.iterate_add_apply]
          exact (orderIso_iterate_mono α.symm hu_symm_le).trans ih
      have hq_pos_le : ∀ q : ℕ, 1 ≤ q → (α.symm^[q * p]) u ≤ (α.symm^[p]) u := fun q hq ↦ by
        obtain ⟨q', rfl⟩ := Nat.exists_eq_add_of_le' hq
        rw [Nat.add_mul, one_mul, add_comm (q' * p) p, Function.iterate_add_apply]
        exact orderIso_iterate_mono α.symm (hq_le q')
      have he_disj_symm : ∀ k : ℕ, 1 ≤ k → e ⊓ (α.symm^[k]) e = ⊥ := fun k hk ↦ by
        have hk_eq : k = (k % p) + (k / p) * p := by
          linarith [Nat.div_add_mod k p, _root_.mul_comm p (k / p)]
        set r : ℕ := k % p
        set q : ℕ := k / p
        have hr_lt : r < p := Nat.mod_lt k (by omega)
        have he_u : e ≤ u := sdiff_le
        rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · have hq1 : 1 ≤ q := by
            rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
            · exfalso; rw [hk_eq, hr0, hq0] at hk; omega
            · exact hq_pos
          have h1 : e ≤ ((α.symm^[p]) u)ᶜ := by
            change u \ (α.symm^[p]) u ≤ _; rw [sdiff_eq]; exact inf_le_right
          have h2 : (α.symm^[k]) e ≤ (α.symm^[p]) u := by
            rw [hk_eq, hr0, zero_add]
            exact (orderIso_iterate_mono α.symm he_u).trans (hq_pos_le q hq1)
          exact le_bot_iff.mp ((inf_le_inf h1 h2).trans_eq compl_inf_eq_bot)
        · have h2 : (α.symm^[k]) e ≤ (α.symm^[r]) u := by
            rw [hk_eq, Function.iterate_add_apply]
            exact orderIso_iterate_mono α.symm
              ((orderIso_iterate_mono α.symm he_u).trans (hq_le q))
          have hur : u ⊓ (α.symm^[r]) u = ⊥ := by
            have himg : (α^[r]) (u ⊓ (α.symm^[r]) u) = (α^[r]) ⊥ := by
              rw [orderIso_iterate_inf, iterate_apply_symm_iterate, inf_comm,
                hc_disj m r hr_pos (by omega), orderIso_iterate_bot]
            exact (Function.Injective.iterate α.injective r) himg
          exact le_bot_iff.mp ((inf_le_inf he_u h2).trans_eq hur)
      have he_disj : ∀ k : ℕ, 1 ≤ k → e ⊓ (α^[k]) e = ⊥ := fun k hk ↦ by
        have himg : (α^[k]) (e ⊓ (α.symm^[k]) e) = ⊥ := by
          rw [he_disj_symm k hk, orderIso_iterate_bot]
        rwa [orderIso_iterate_inf, iterate_apply_symm_iterate, inf_comm] at himg
      intro n
      exact ⟨e, he_pos, hpair_of_shift fun k hk1 _ ↦ he_disj k hk1⟩

end BooleanAlgebraDichotomy

section RieszEquivHelpers
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
private lemma rieszEquiv_pos {S : E ≃L[ℝ] E} (hsup : ∀ a b : E, S (a ⊔ b) = S a ⊔ S b)
    ⦃y : E⦄ (hy : 0 ≤ y) : 0 ≤ S y := by
  have hy0 : S y = S (y ⊔ 0) := congrArg S (sup_eq_left.mpr hy).symm
  rw [hy0, hsup, map_zero]; exact le_sup_right

private lemma rieszEquiv_symm_sup {S : E ≃L[ℝ] E} (hsup : ∀ a b : E, S (a ⊔ b) = S a ⊔ S b)
    (a b : E) : S.symm (a ⊔ b) = S.symm a ⊔ S.symm b :=
  S.injective (by rw [S.apply_symm_apply, hsup, S.apply_symm_apply, S.apply_symm_apply])
end RieszEquivHelpers

section DedekindCompleteBackward
variable {Y : Type*}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ConditionallyCompleteLattice Y]
  [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y] [HasSolidNorm Y] [CompleteSpace Y]
private noncomputable def complexifyEndRingHom :
    (Y →L[ℝ] Y) →+* (BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y) where
  toFun := complexify
  map_one' := complexify_id
  map_mul' A B := complexify_comp A B
  map_zero' := by ext z <;> simp
  map_add' A B := complexify_add A B

private def conjBandProj (S : Y ≃L[ℝ] Y) (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b)
    (P : BandProjection Y) : BandProjection Y :=
  ⟨S.toContinuousLinearMap * P.toContinuousLinearMap * S.symm.toContinuousLinearMap, by
    have hSpos := rieszEquiv_pos hsup
    have hSsymm := rieszEquiv_pos (rieszEquiv_symm_sup hsup)
    have hmono : Monotone S := fun a b hab ↦
      sub_nonneg.mp (by simpa only [map_sub] using hSpos (sub_nonneg.mpr hab))
    refine ContinuousLinearMap.isBandProjection_iff_idem_and_le.mpr ⟨?_, fun y hy ↦ ?_⟩
    · ext z
      have hidem := DFunLike.congr_fun P.2.mul_self_eq (S.symm z)
      simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe, S.symm_apply_apply] at hidem ⊢
      exact congrArg S hidem
    · simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe]
      exact ⟨hSpos (P.2.isPositiveLinearMap (hSsymm hy)),
        (hmono (P.2.apply_le (hSsymm hy))).trans_eq (S.apply_symm_apply y)⟩⟩

omit [CompleteSpace Y] in
@[simp] private lemma conjBandProj_apply (S : Y ≃L[ℝ] Y)
    (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b) (P : BandProjection Y) (y : Y) :
    conjBandProj S hsup P y = S (P (S.symm y)) := rfl

private def conjBandOrderIso (S : Y ≃L[ℝ] Y) (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b) :
    BandProjection Y ≃o BandProjection Y where
  toFun := conjBandProj S hsup
  invFun := conjBandProj S.symm (rieszEquiv_symm_sup hsup)
  left_inv P := by ext y; simp
  right_inv P := by ext y; simp
  map_rel_iff' {P₁ P₂} := by
    have hposS := rieszEquiv_pos hsup
    have hposSymm := rieszEquiv_pos (rieszEquiv_symm_sup hsup)
    have hmonoS : Monotone S := fun a b hab ↦
      sub_nonneg.mp (by simpa only [map_sub] using hposS (sub_nonneg.mpr hab))
    have hmonoSymm : Monotone S.symm := fun a b hab ↦
      sub_nonneg.mp (by simpa only [map_sub] using hposSymm (sub_nonneg.mpr hab))
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · have h1 := h (hposS hy)
      change S (P₁ (S.symm (S y))) ≤ S (P₂ (S.symm (S y))) at h1
      rw [S.symm_apply_apply] at h1
      simpa only [S.symm_apply_apply] using hmonoSymm h1
    · change S (P₁ (S.symm y)) ≤ S (P₂ (S.symm y))
      exact hmonoS (h (hposSymm hy))

omit [CompleteSpace Y] in
@[simp] private lemma conjBandOrderIso_apply (S : Y ≃L[ℝ] Y)
    (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b) (P : BandProjection Y) :
    conjBandOrderIso S hsup P = conjBandProj S hsup P := rfl

omit [CompleteSpace Y] in
private lemma conjBandOrderIso_iterate_intertwine (S : Y ≃L[ℝ] Y)
    (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b) (P : BandProjection Y) :
    ∀ k : ℕ, (((conjBandOrderIso S hsup)^[k]) P).toContinuousLinearMap *
      (S.toContinuousLinearMap ^ k) =
      (S.toContinuousLinearMap ^ k) * P.toContinuousLinearMap
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', pow_succ']
      have ih := conjBandOrderIso_iterate_intertwine S hsup P k
      ext y
      have ih_y := DFunLike.congr_fun ih y
      simp only [conjBandOrderIso_apply, conjBandProj, mul_apply_eq_comp,
        ContinuousLinearEquiv.coe_coe, S.symm_apply_apply] at ih_y ⊢
      exact congrArg S ih_y

private def restrictSubmoduleCLM {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (E : Submodule ℂ W) (A : W →L[ℂ] W) (hA : ∀ z ∈ E, A z ∈ E) : E →L[ℂ] E :=
  (A.comp E.subtypeL).codRestrict E fun z ↦ hA z.1 z.2

private lemma restrictSubmoduleCLM_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (E : Submodule ℂ W) (A : W →L[ℂ] W) (hA : ∀ z ∈ E, A z ∈ E) (z : E) :
    (restrictSubmoduleCLM E A hA z).1 = A z.1 := rfl

private lemma sWA_rule_out_periodic (S : Y ≃L[ℝ] Y) (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b)
    (hSpec : ∀ μ ∈ spectrum ℂ (complexify S.toContinuousLinearMap), μ.im = 0 ∧ 0 ≤ μ.re)
    {p : ℕ} {b : BandProjection Y} (hp2 : 2 ≤ p) (hb_pos : ⊥ < b)
    (hper : ((conjBandOrderIso S hsup)^[p]) b = b)
    (hdisj : ∀ i j : ℕ, i < j → j < p →
      ((conjBandOrderIso S hsup)^[i]) b ⊓ ((conjBandOrderIso S hsup)^[j]) b = ⊥) : False := by
  set α := conjBandOrderIso S hsup
  set T : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y :=
    complexify S.toContinuousLinearMap
  have hIso : IsComplexLatticeIso T := isComplexLatticeIso_iff_exists_equiv.mpr ⟨S, hsup, rfl⟩
  let Q : Fin p → BandProjection Y := fun i ↦ (α^[i.1]) b
  have hQ_mul : ∀ i j : Fin p,
      (Q i).toContinuousLinearMap * (Q j).toContinuousLinearMap =
        if i = j then (Q i).toContinuousLinearMap else 0 := fun i j ↦ by
    split_ifs with hij
    · subst hij; exact (Q i).2.mul_self_eq
    · rw [← BandProjection.toContinuousLinearMap_inf]
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · rw [hdisj i.1 j.1 hlt j.2, BandProjection.toContinuousLinearMap_bot]
      · exact absurd (Fin.ext heq) hij
      · rw [inf_comm, hdisj j.1 i.1 hgt i.2, BandProjection.toContinuousLinearMap_bot]
  let Pclm : Y →L[ℝ] Y := ∑ i : Fin p, (Q i).toContinuousLinearMap
  have hPQ : ∀ j : Fin p, Pclm * (Q j).toContinuousLinearMap = (Q j).toContinuousLinearMap :=
    fun j ↦ by simp [Pclm, Finset.sum_mul, hQ_mul]
  let nextFin : Fin p ≃ Fin p :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
      invFun := fun j ↦ ⟨(j.1 + p - 1) % p, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        rcases Nat.lt_or_ge (i.1 + 1) p with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + p - 1 = i.1 + p by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have heq : i.1 + 1 = p := by omega
          have hm1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
          rw [heq, Nat.mod_self, zero_add, hm1]
          omega
      right_inv := fun j ↦ Fin.ext <| by
        dsimp only
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
        · have hm1 : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
          rw [hj0, zero_add, hm1, show p - 1 + 1 = p by omega, Nat.mod_self]
        · have hm1 : (j.1 + p - 1) % p = j.1 - 1 := by
            rw [show j.1 + p - 1 = (j.1 - 1) + p by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hm1, show j.1 - 1 + 1 = j.1 by omega, Nat.mod_eq_of_lt j.2] }
  have hSQ : ∀ i : Fin p,
      S.toContinuousLinearMap * (Q i).toContinuousLinearMap =
        (Q (nextFin i)).toContinuousLinearMap * S.toContinuousLinearMap := fun i ↦ by
    have hαQ : Q (nextFin i) = α (Q i) := by
      set m : ℕ := i.1
      change (α^[(m + 1) % p]) b = α ((α^[m]) b)
      rw [← Function.iterate_succ_apply' α m b]
      rcases Nat.lt_or_ge (m + 1) p with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt]
      · have heq : m + 1 = p := by omega
        rw [Nat.succ_eq_add_one, heq, Nat.mod_self, hper]; rfl
    rw [hαQ]; ext y; simp [α, conjBandProj]
  have hSP : S.toContinuousLinearMap * Pclm = Pclm * S.toContinuousLinearMap := by
    calc S.toContinuousLinearMap * Pclm
        = ∑ i : Fin p, (Q (nextFin i)).toContinuousLinearMap * S.toContinuousLinearMap := by
          simp [Pclm, Finset.mul_sum, hSQ]
      _ = (∑ j : Fin p, (Q j).toContinuousLinearMap) * S.toContinuousLinearMap := by
          rw [nextFin.sum_comp (fun j ↦ (Q j).toContinuousLinearMap * S.toContinuousLinearMap),
            Finset.sum_mul]
  let Pc : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y :=
    complexifyEndRingHom Pclm
  have hTPc : T * Pc = Pc * T := by
    change complexifyEndRingHom S.toContinuousLinearMap * complexifyEndRingHom Pclm =
      complexifyEndRingHom Pclm * complexifyEndRingHom S.toContinuousLinearMap
    rw [← map_mul, ← map_mul, hSP]
  let E : Submodule ℂ (BanachLatticeComplexification Y) :=
    LinearMap.ker (1 - Pc : _ →L[ℂ] _).toLinearMap
  have hmemE : ∀ z, z ∈ E ↔ Pc z = z := fun z ↦ by
    change (1 - Pc) z = 0 ↔ Pc z = z
    rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]
  let _ : CompleteSpace E := (isClosed_singleton.preimage (1 - Pc).continuous).completeSpace_coe
  have hNontrivE : Nontrivial E := by
    have hex_y : ∃ y₀ : Y, b y₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hb_pos.ne' (BandProjection.ext hall)
    obtain ⟨y₀, hy₀⟩ := hex_y
    have hPy₀ : Pclm (b y₀) = b y₀ := by
      simpa [Q] using DFunLike.congr_fun (hPQ ⟨0, by omega⟩) y₀
    refine ⟨⟨0, E.zero_mem⟩, ⟨ofReal (b y₀), (hmemE _).mpr ?_⟩,
      fun h ↦ hy₀ (congrArg re (congrArg Subtype.val h).symm)⟩
    simp [Pc, complexifyEndRingHom, hPy₀]
  have hTE_mem : ∀ z ∈ E, T z ∈ E := fun z hz ↦ by
    rw [hmemE] at hz ⊢
    calc Pc (T z) = (T * Pc) z := by rw [hTPc]; rfl
      _ = T z := by change T (Pc z) = T z; rw [hz]
  let TE : E →L[ℂ] E := restrictSubmoduleCLM E T hTE_mem
  have hspec_sub : spectrum ℂ TE ⊆ spectrum ℂ T := fun μ hμE ↦ by
    by_contra hμT
    rw [spectrum.notMem_iff] at hμT
    obtain ⟨u, hu⟩ := hμT
    let R : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y := ↑u⁻¹
    have hcomm_sub : (algebraMap ℂ _ μ - T) * Pc = Pc * (algebraMap ℂ _ μ - T) := by
      rw [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, hTPc]
    have hRPc : R * Pc = Pc * R := by
      calc R * Pc = R * Pc * ((algebraMap ℂ _ μ - T) * R) := by rw [← hu, u.mul_inv, mul_one]
        _ = R * (Pc * (algebraMap ℂ _ μ - T)) * R := by simp only [mul_assoc]
        _ = (R * (algebraMap ℂ _ μ - T)) * Pc * R := by rw [← hcomm_sub]; simp only [mul_assoc]
        _ = Pc * R := by rw [← hu, u.inv_mul, one_mul]
    have hRE_mem : ∀ z ∈ E, R z ∈ E := fun z hz ↦ by
      rw [hmemE] at hz ⊢
      calc Pc (R z) = (Pc * R) z := rfl
        _ = (R * Pc) z := by rw [hRPc]
        _ = R z := by change R (Pc z) = R z; rw [hz]
    let RE : E →L[ℂ] E := restrictSubmoduleCLM E R hRE_mem
    refine spectrum.mem_iff.mp hμE ⟨⟨algebraMap ℂ _ μ - TE, RE, ?_, ?_⟩, rfl⟩
    · refine ContinuousLinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
      have h1 := DFunLike.congr_fun (hu ▸ u.mul_inv) z
      simpa only [Algebra.algebraMap_eq_smul_one, TE, RE, restrictSubmoduleCLM_apply,
        mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self,
        Submodule.coe_sub, Submodule.coe_smul] using h1
    · refine ContinuousLinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ?_
      have h1 := DFunLike.congr_fun (hu ▸ u.inv_mul) z
      simpa only [Algebra.algebraMap_eq_smul_one, TE, RE, restrictSubmoduleCLM_apply,
        mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self,
        Submodule.coe_sub, Submodule.coe_smul] using h1
  obtain ⟨μ₀, hμ₀E⟩ := spectrum.nonempty TE
  have hμ₀T : μ₀ ∈ spectrum ℂ T := hspec_sub hμ₀E
  have hμ₀_ne : μ₀ ≠ 0 := fun h0 ↦ hIso.zero_notMem_spectrum (h0 ▸ hμ₀T)
  obtain ⟨hμ₀_im, hμ₀_re⟩ := hSpec μ₀ hμ₀T
  set r₀ : ℝ := μ₀.re
  have hμ₀_eq : μ₀ = (r₀ : ℂ) := Complex.ext rfl hμ₀_im
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hμ₀_re fun h0 ↦ hμ₀_ne (by rw [hμ₀_eq, ← h0]; simp)
  set θ : ℝ := 2 * Real.pi / (p : ℝ)
  set ω : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hωp : ω ^ p = 1 := by
    rw [← Complex.exp_nat_mul]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : (p : ℂ) * ((θ : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      simp only [θ, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_natCast]
      field_simp [hp0]
    rw [hexp, Complex.exp_two_pi_mul_I]
  let Qc : Fin p → BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y :=
    fun i ↦ complexifyEndRingHom (Q i).toContinuousLinearMap
  have hQc_mul : ∀ i j : Fin p, Qc i * Qc j = if i = j then Qc i else 0 := fun i j ↦ by
    dsimp only [Qc]
    rw [← map_mul, hQ_mul]
    split_ifs <;> simp
  have hsum_Qc : ∑ i : Fin p, Qc i = Pc := (map_sum complexifyEndRingHom _ Finset.univ).symm
  let U : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y :=
    ∑ i : Fin p, (ω ^ i.1) • Qc i
  let V : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y :=
    ∑ i : Fin p, (ω⁻¹ ^ i.1) • Qc i
  have hω_ne : ω ≠ 0 := Complex.exp_ne_zero _
  have hPcQc : ∀ i : Fin p, Pc * Qc i = Qc i := fun i ↦ by
    dsimp only [Pc, Qc]; rw [← map_mul, hPQ]
  have hUV : U * V = Pc := by
    calc U * V = ∑ i : Fin p, ∑ j : Fin p, (ω ^ i.1 * ω⁻¹ ^ j.1) • (Qc i * Qc j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ∑ i : Fin p, (ω ^ i.1 * ω⁻¹ ^ i.1) • Qc i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [hQc_mul]
      _ = Pc := by
          rw [← hsum_Qc]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hω_ne), one_smul]
  have hVU : V * U = Pc := by
    calc V * U = ∑ i : Fin p, ∑ j : Fin p, (ω⁻¹ ^ i.1 * ω ^ j.1) • (Qc i * Qc j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = ∑ i : Fin p, (ω⁻¹ ^ i.1 * ω ^ i.1) • Qc i :=
          Finset.sum_congr rfl fun i _ ↦ by simp [hQc_mul]
      _ = Pc := by
          rw [← hsum_Qc]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hω_ne), one_smul]
  have hUE_mem : ∀ z ∈ E, U z ∈ E := fun z _ ↦ by
    rw [hmemE]; change (Pc * U) z = U z
    simp [U, Finset.mul_sum, hPcQc]
  have hVE_mem : ∀ z ∈ E, V z ∈ E := fun z _ ↦ by
    rw [hmemE]; change (Pc * V) z = V z
    simp [V, Finset.mul_sum, hPcQc]
  let UE : E →L[ℂ] E := restrictSubmoduleCLM E U hUE_mem
  let VE : E →L[ℂ] E := restrictSubmoduleCLM E V hVE_mem
  have hUE_VE : UE * VE = 1 :=
    ContinuousLinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ((DFunLike.congr_fun hUV z).trans
      ((hmemE z).mp hz))
  have hVE_UE : VE * UE = 1 :=
    ContinuousLinearMap.ext fun ⟨z, hz⟩ ↦ Subtype.ext ((DFunLike.congr_fun hVU z).trans
      ((hmemE z).mp hz))
  have hUT : U * T = ω • (T * U) := by
    have hTQc : ∀ i : Fin p, T * Qc i = Qc (nextFin i) * T := fun i ↦ by
      change complexifyEndRingHom S.toContinuousLinearMap * Qc i =
        Qc (nextFin i) * complexifyEndRingHom S.toContinuousLinearMap
      dsimp only [Qc]; rw [← map_mul, ← map_mul, hSQ]
    have hω_next : ∀ i : Fin p, ω ^ (nextFin i).1 = ω * ω ^ i.1 := fun i ↦ by
      set m : ℕ := i.1
      change ω ^ ((m + 1) % p) = ω * ω ^ m
      rcases Nat.lt_or_ge (m + 1) p with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt, pow_succ']
      · have heq : m + 1 = p := by omega
        rw [← pow_succ' ω m, heq, Nat.mod_self, pow_zero, hωp]
    calc U * T = ∑ j : Fin p, (ω ^ j.1) • (Qc j * T) := by
          simp [U, Finset.sum_mul]
      _ = ∑ i : Fin p, (ω ^ (nextFin i).1) • (Qc (nextFin i) * T) := by
          rw [nextFin.sum_comp (fun j ↦ (ω ^ j.1) • (Qc j * T))]
      _ = ∑ i : Fin p, (ω * ω ^ i.1) • (T * Qc i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hω_next i, ← hTQc i]
      _ = ω • (T * U) := by
          simp [U, Finset.mul_sum, Finset.smul_sum, mul_smul]
  have hUETE : UE * TE = ω • (TE * UE) :=
    ContinuousLinearMap.ext fun ⟨z, _⟩ ↦ Subtype.ext <| by
      simpa [UE, TE, restrictSubmoduleCLM_apply] using DFunLike.congr_fun hUT z
  have hTE_conj : TE = ω • (VE * TE * UE) := by
    calc TE = (VE * UE) * TE := by rw [hVE_UE, one_mul]
      _ = VE * (UE * TE) := by rw [mul_assoc]
      _ = ω • (VE * TE * UE) := by rw [hUETE, mul_smul_comm, mul_assoc]
  have hωμ_mem : ω * μ₀ ∈ spectrum ℂ TE := by
    by_contra hnot
    rw [spectrum.notMem_iff] at hnot
    have hconj : algebraMap ℂ _ (ω * μ₀) - TE =
        ω • (VE * (algebraMap ℂ _ μ₀ - TE) * UE) := by
      calc algebraMap ℂ _ (ω * μ₀) - TE
          = (ω * μ₀) • 1 - ω • (VE * TE * UE) := by
            conv_lhs => rw [Algebra.algebraMap_eq_smul_one, hTE_conj]
        _ = ω • (μ₀ • (VE * UE) - VE * TE * UE) := by
            rw [hVE_UE, smul_sub, smul_smul]
        _ = ω • (VE * (algebraMap ℂ _ μ₀ - TE) * UE) := by
            rw [Algebra.algebraMap_eq_smul_one, mul_sub, sub_mul, mul_smul_comm, mul_one,
              smul_mul_assoc, mul_assoc]
    let uUE : (E →L[ℂ] E)ˣ := ⟨UE, VE, hUE_VE, hVE_UE⟩
    let uVE : (E →L[ℂ] E)ˣ := ⟨VE, UE, hVE_UE, hUE_VE⟩
    have h1 : IsUnit (VE * (algebraMap ℂ _ μ₀ - TE) * UE) := by
      have hsmul : ω⁻¹ • (algebraMap ℂ _ (ω * μ₀) - TE) =
          VE * (algebraMap ℂ _ μ₀ - TE) * UE := by rw [hconj, inv_smul_smul₀ hω_ne]
      rw [← hsmul, Algebra.smul_def]
      exact ((Ne.isUnit (inv_ne_zero hω_ne)).map (algebraMap ℂ (E →L[ℂ] E))).mul hnot
    have h2 : algebraMap ℂ _ μ₀ - TE =
        (uUE : E →L[ℂ] E) * (VE * (algebraMap ℂ _ μ₀ - TE) * UE) * (uVE : E →L[ℂ] E) := by
      dsimp only [uUE, uVE]
      calc (algebraMap ℂ _ μ₀ - TE)
          = (UE * VE) * (algebraMap ℂ _ μ₀ - TE) * (UE * VE) := by rw [hUE_VE, one_mul, mul_one]
        _ = UE * (VE * (algebraMap ℂ _ μ₀ - TE) * UE) * VE := by simp only [mul_assoc]
    exact spectrum.mem_iff.mp hμ₀E (h2 ▸ (uUE.isUnit.mul h1).mul uVE.isUnit)
  obtain ⟨him, hre⟩ := hSpec (ω * μ₀) (hspec_sub hωμ_mem)
  have hω_re_im : ω = ⟨Real.cos θ, Real.sin θ⟩ := by
    change Complex.exp ((θ : ℂ) * Complex.I) = ⟨Real.cos θ, Real.sin θ⟩
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  rw [hμ₀_eq, hω_re_im] at him hre
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
    Complex.mul_re, sub_zero] at him hre
  rcases eq_or_lt_of_le hp2 with rfl | hp3
  · have hθ : θ = Real.pi := by simp [θ]
    rw [hθ, Real.cos_pi] at hre
    linarith
  · have hθ_pos : 0 < θ := div_pos (mul_pos zero_lt_two Real.pi_pos) (by positivity)
    have hθ_lt : θ < Real.pi := by
      have hp_gt : (2 : ℝ) < p := by exact_mod_cast hp3
      rw [show θ = 2 * Real.pi / (p : ℝ) from rfl, div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    nlinarith

private lemma sWA_rule_out_chain (S : Y ≃L[ℝ] Y) (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b)
    (hSpec : ∀ μ ∈ spectrum ℂ (complexify S.toContinuousLinearMap), μ.im = 0 ∧ 0 ≤ μ.re)
    (hchain : ∀ n : ℕ, ∃ b : BandProjection Y, ⊥ < b ∧
      ∀ i j : ℕ, i < j → j ≤ n →
        ((conjBandOrderIso S hsup)^[i]) b ⊓ ((conjBandOrderIso S hsup)^[j]) b = ⊥) : False := by
  set α := conjBandOrderIso S hsup
  set T : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y :=
    complexify S.toContinuousLinearMap
  have hIso : IsComplexLatticeIso T := isComplexLatticeIso_iff_exists_equiv.mpr ⟨S, hsup, rfl⟩
  have hNontrivY : Nontrivial (BanachLatticeComplexification Y) := by
    obtain ⟨b₀, hb₀, _⟩ := hchain 0
    have hex : ∃ y₀ : Y, b₀ y₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hb₀.ne' (BandProjection.ext hall)
    obtain ⟨y₀, hy₀⟩ := hex
    exact ⟨0, ofReal (b₀ y₀), fun h ↦ hy₀ (congrArg re h).symm⟩
  set M : ℝ := ‖T‖
  set c : ℝ := M + 1
  have hc_pos : 0 < c := by dsimp [c, M]; positivity
  set μ : ℂ := (c : ℂ)
  set A : BanachLatticeComplexification Y →L[ℂ] BanachLatticeComplexification Y :=
    algebraMap ℂ _ μ - T
  have hsr_lt : spectralRadius ℂ A < ENNReal.ofReal c := by
    obtain ⟨w, hwA, hw_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius A
    have hμw_T : μ - w ∈ spectrum ℂ T := by
      by_contra hnot
      rw [spectrum.notMem_iff] at hnot
      have heq : algebraMap ℂ _ w - A = -(algebraMap ℂ _ (μ - w) - T) := by
        dsimp only [A]; rw [map_sub]; abel
      exact spectrum.mem_iff.mp hwA (heq ▸ hnot.neg)
    have hzw_ne : μ - w ≠ 0 := fun h0 ↦ hIso.zero_notMem_spectrum (h0 ▸ hμw_T)
    obtain ⟨hz_im, hz_re⟩ := hSpec (μ - w) hμw_T
    set r : ℝ := (μ - w).re
    have hμw_eq : μ - w = (r : ℂ) := Complex.ext rfl hz_im
    have hr_pos : 0 < r := lt_of_le_of_ne hz_re fun h0 ↦ hzw_ne (by rw [hμw_eq, ← h0]; simp)
    have hr_le : r ≤ M := by
      have h1 := spectrum.norm_le_norm_of_mem hμw_T
      rwa [hμw_eq, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
    have hw_eq_c : w = ((c - r : ℝ) : ℂ) := by
      have h1 : w = μ - (μ - w) := by ring
      rw [h1, hμw_eq]; simp [μ]
    have hnorm_w : ‖w‖ = c - r := by
      rw [hw_eq_c, Complex.norm_real, Real.norm_of_nonneg (by dsimp [c]; linarith)]
    rw [← hw_eq, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hnorm_w]
    exact ENNReal.ofReal_lt_ofReal_iff hc_pos |>.mpr (by linarith)
  let R : Y →L[ℝ] Y := c • 1 - S.toContinuousLinearMap
  have hA_eq : A = complexifyEndRingHom R := by
    ext z <;> simp [A, T, R, μ, complexifyEndRingHom, Algebra.algebraMap_eq_smul_one,
      sub_eq_add_neg]
  have hAn_eq : ∀ k : ℕ, A ^ k = complexify (R ^ k) := fun k ↦ by
    rw [hA_eq, ← map_pow]; rfl
  have hpow_ge : ∀ n : ℕ, 1 ≤ n → c ^ n ≤ ‖A ^ n‖ := fun n hn ↦ by
    obtain ⟨b, hb_pos, hb_disj⟩ := hchain n
    have hex_y : ∃ y₀ : Y, b y₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hb_pos.ne' (BandProjection.ext hall)
    obtain ⟨y₀, hy₀⟩ := hex_y
    set w : Y := ‖b y₀‖⁻¹ • b y₀
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy₀)]
    have hbw : b w = w := by
      have hidem : b (b y₀) = b y₀ := DFunLike.congr_fun b.2.mul_self_eq y₀
      simp only [w, map_smul, hidem]
    have hcomm : Commute (-S.toContinuousLinearMap) (c • (1 : Y →L[ℝ] Y)) :=
      (Commute.one_right (-S.toContinuousLinearMap)).smul_right c
    have hR_pow_w : b.toContinuousLinearMap ((R ^ n) w) = c ^ n • w := by
      have hR_eq : R = -S.toContinuousLinearMap + c • 1 := by simp [R, sub_eq_neg_add]
      rw [hR_eq, hcomm.add_pow n]
      simp only [Finset.sum_apply, FunLike.coe_sum, map_sum]
      rw [Finset.sum_eq_single 0]
      · simp [smul_pow, hbw]
      · intro m hm hm0
        have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hdisj_m : b.toContinuousLinearMap * ((α^[m]) b).toContinuousLinearMap = 0 := by
          have h0m := hb_disj 0 m hm_pos hm_le
          simp only [Function.iterate_zero_apply] at h0m
          rw [← BandProjection.toContinuousLinearMap_inf, h0m,
            BandProjection.toContinuousLinearMap_bot]
        have hinter := conjBandOrderIso_iterate_intertwine S hsup b m
        have hneg_pow : (-S.toContinuousLinearMap) ^ m =
            ((-1 : ℝ) ^ m) • (S.toContinuousLinearMap ^ m) := by
          rw [← neg_one_smul ℝ (S.toContinuousLinearMap : Y →L[ℝ] Y), smul_pow]
        have hbm : ∀ z : Y,
            b.toContinuousLinearMap (((S.toContinuousLinearMap ^ m)) (b z)) = 0 := fun z ↦ by
          change (b.toContinuousLinearMap *
            (S.toContinuousLinearMap ^ m * b.toContinuousLinearMap)) z = 0
          rw [← hinter, ← mul_assoc, hdisj_m, zero_mul, zero_apply]
        simp only [smul_apply, map_smul, hneg_pow, mul_apply_eq_comp, smul_pow, one_pow,
          one_apply_eq_self]
        rw [← nsmul_one (n.choose m), smul_apply, one_apply_eq_self, map_nsmul, map_nsmul,
          ← hbw, hbm w]
        simp
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h0
    have hb_norm_le : ‖b.toContinuousLinearMap‖ ≤ 1 := by
      obtain ⟨B, hB, hBeq⟩ := b.2
      rw [hBeq]; exact VectorLattice.opNorm_bandProjCLM_le_one B hB
    have hRn_ge : c ^ n ≤ ‖R ^ n‖ := by
      calc c ^ n = ‖c ^ n • w‖ := by
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hc_pos.le n), hw_norm, mul_one]
        _ = ‖b.toContinuousLinearMap ((R ^ n) w)‖ := by rw [← hR_pow_w]
        _ ≤ ‖b.toContinuousLinearMap‖ * ‖(R ^ n) w‖ := b.1.le_opNorm _
        _ ≤ 1 * (‖R ^ n‖ * ‖w‖) := mul_le_mul hb_norm_le ((R ^ n).le_opNorm w)
            (norm_nonneg _) zero_le_one
        _ = ‖R ^ n‖ := by rw [one_mul, hw_norm, mul_one]
    have hR_le_A : ‖R ^ n‖ ≤ ‖A ^ n‖ := by
      rw [hAn_eq n]
      refine (R ^ n).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
      simpa using (complexify (R ^ n)).le_opNorm (ofReal y)
    exact hRn_ge.trans hR_le_A
  have hsr_ge : ENNReal.ofReal c ≤ spectralRadius ℂ A := by
    refine ge_of_tendsto (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine ENNReal.ofReal_le_ofReal ?_
    have hc_rpow : (c ^ n) ^ (1 / (n : ℝ)) = c := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hn0,
        Real.rpow_one]
    exact hc_rpow ▸ Real.rpow_le_rpow (pow_nonneg hc_pos.le n) (hpow_ge n hn) (by positivity)
  exact not_lt_of_ge hsr_ge hsr_lt

private lemma sWA_backward_dedekind (S : Y ≃L[ℝ] Y) (hsup : ∀ a b : Y, S (a ⊔ b) = S a ⊔ S b)
    (hSpec : ∀ μ ∈ spectrum ℂ (complexify S.toContinuousLinearMap), μ.im = 0 ∧ 0 ≤ μ.re) :
    S.toContinuousLinearMap.IsCentral := by
  by_contra hnot
  rw [ContinuousLinearMap.isCentral_iff_isBandPreserving,
    ContinuousLinearMap.isBandPreserving_iff] at hnot
  push Not at hnot
  obtain ⟨B, hB, y₀, hy₀B, hSy₀⟩ := hnot
  have hPB : VectorLattice.IsProjectionBand B :=
    VectorLattice.isProjectionBand_of_conditionallyCompleteLattice hB
  let P₀ : BandProjection Y :=
    ⟨VectorLattice.bandProjCLM B hPB, ContinuousLinearMap.isBandProjection_bandProjCLM B hPB⟩
  have hα_ne : conjBandOrderIso S hsup P₀ ≠ P₀ := fun heq ↦ hSy₀ <| by
    have h1 : conjBandOrderIso S hsup P₀ (S y₀) = P₀ (S y₀) :=
      DFunLike.congr_fun (congrArg BandProjection.toContinuousLinearMap heq) (S y₀)
    have hPy₀ : P₀ y₀ = y₀ := (VectorLattice.bandProj_eq_self_iff hPB).mpr hy₀B
    rw [conjBandOrderIso_apply, conjBandProj_apply, S.symm_apply_apply, hPy₀] at h1
    exact (VectorLattice.bandProj_eq_self_iff hPB).mp h1.symm
  rcases booleanAlgebra_orbit_dichotomy (conjBandOrderIso S hsup) ⟨P₀, hα_ne⟩ with
    ⟨p, b, hp2, hb_pos, hper, hdisj⟩ | hchain
  · exact sWA_rule_out_periodic S hsup hSpec hp2 hb_pos hper hdisj
  · exact sWA_rule_out_chain S hsup hSpec hchain

end DedekindCompleteBackward

section DualReduction
variable {X : Type u}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X]
  [PosSMulMono ℝ X] [HasSolidNorm X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma isRegular_strongDual (f : StrongDual ℝ X) : f.IsRegular := by
  let φ : OrderedDual X := OrderedDual.toOrderedDual f
  refine ⟨OrderedDual.ofOrderedDual φ⁺, OrderedDual.ofOrderedDual φ⁻,
    (isPositiveLinearMap_iff _).mpr fun x hx ↦ OrderedDual.nonneg_iff.mp (posPart_nonneg φ) x hx,
    (isPositiveLinearMap_iff _).mpr fun x hx ↦ OrderedDual.nonneg_iff.mp (negPart_nonneg φ) x hx,
    ?_⟩
  rw [← map_sub, posPart_sub_negPart, OrderedDual.ofOrderedDual_toOrderedDual]

private lemma norm_regularOperator_real (R : RegularOperator X ℝ) :
    ‖R‖ = ‖R.toContinuousLinearMap‖ := by
  refine le_antisymm ?_ (RegularOperator.opNorm_toContinuousLinearMap_le_norm R)
  rw [RegularOperator.norm_def]
  refine (|R| : RegularOperator X ℝ).1.opNorm_le_bound (norm_nonneg R.1) fun x ↦ ?_
  have hle_abs : ‖(|R| : RegularOperator X ℝ).1 x‖ ≤ (|R| : RegularOperator X ℝ) |x| := by
    rw [Real.norm_eq_abs]
    have hpos : IsPositiveLinearMap (|R| : RegularOperator X ℝ).1 :=
      (isPositiveLinearMap_iff _).mpr (RegularOperator.nonneg_iff.mp (abs_nonneg R))
    have h1 : -((|R| : RegularOperator X ℝ).1 |x|) ≤ (|R| : RegularOperator X ℝ).1 x :=
      neg_le.mp (by simpa only [map_neg] using hpos.monotone (neg_le_abs x))
    have h2 : (|R| : RegularOperator X ℝ).1 x ≤ (|R| : RegularOperator X ℝ).1 |x| :=
      hpos.monotone (le_abs_self x)
    exact abs_le.mpr ⟨h1, h2⟩
  have habs_le : (|R| : RegularOperator X ℝ) |x| ≤ ‖R.1‖ * ‖x‖ := by
    rw [RegularOperator.abs_apply_of_nonneg R (abs_nonneg x)]
    refine csSup_le ⟨0, 0, by simp [abs_nonneg x], by simp⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    have hnorm_y : ‖y‖ ≤ ‖x‖ := by
      simpa only [norm_abs_eq_norm] using HasSolidNorm.solid (hy.trans_eq (abs_abs x).symm)
    exact (Real.norm_eq_abs (R.1 y)).symm.trans_le <|
      (R.1.le_opNorm y).trans (_root_.mul_le_mul_of_nonneg_left hnorm_y (norm_nonneg R.1))
  exact hle_abs.trans habs_le

private noncomputable def dualRegCLM (A : X →L[ℝ] X) :
    RegularOperator X ℝ →L[ℝ] RegularOperator X ℝ :=
  LinearMap.mkContinuous
    { toFun := fun R ↦ ⟨R.1.comp A, isRegular_strongDual (R.1.comp A)⟩
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    ‖A‖ fun R ↦ by
      rw [norm_regularOperator_real, norm_regularOperator_real, _root_.mul_comm]
      exact R.1.opNorm_comp_le A

private lemma dualRegCLM_apply (A : X →L[ℝ] X) (R : RegularOperator X ℝ) (x : X) :
    dualRegCLM A R x = R (A x) := rfl

omit [CompleteSpace X] in
private lemma nonneg_of_forall_pos_regularOperator {z : X}
    (h : ∀ R : RegularOperator X ℝ, 0 ≤ R → 0 ≤ R z) : 0 ≤ z := by
  have hcl : IsClosed {x : X | 0 ≤ x} := by
    have hcl0 := isClosed_eq
      (continuous_id'.sup (continuous_const : Continuous fun _ : X ↦ (0 : X))) continuous_id'
    simpa only [sup_eq_left] using hcl0
  let T : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  have hdual : IsPositiveLinearMap (OrderedDual.dualMap T) :=
    (isPositiveLinearMap_iff _).mpr fun ψ hψ ↦ OrderedDual.nonneg_iff.mpr fun c hc ↦ by
      rw [OrderedDual.dualMap_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
      exact mul_nonneg hc (h ⟨OrderedDual.ofOrderedDual ψ, isRegular_strongDual _⟩
        (RegularOperator.nonneg_iff.mpr fun x hx ↦ OrderedDual.nonneg_iff.mp hψ x hx))
  simpa [T] using ((OrderedDual.isPositiveLinearMap_dualMap_iff hcl T).mp hdual) zero_le_one

private lemma sWA_backward
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hIso : IsComplexLatticeIso T)
    (hSpec : ∀ μ ∈ spectrum ℂ T, μ.im = 0 ∧ 0 ≤ μ.re) : IsComplexCentral T := by
  obtain ⟨S, hsup, rfl⟩ := isComplexLatticeIso_iff_exists_equiv.mp hIso
  rw [isComplexCentral_complexify_iff]
  let Y := RegularOperator X ℝ
  have hc1 : (dualRegCLM S.toContinuousLinearMap).comp (dualRegCLM S.symm.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ Y := by
    ext R x; change R (S.symm (S x)) = R x; rw [S.symm_apply_apply]
  have hc2 : (dualRegCLM S.symm.toContinuousLinearMap).comp (dualRegCLM S.toContinuousLinearMap) =
      ContinuousLinearMap.id ℝ Y := by
    ext R x; change R (S (S.symm x)) = R x; rw [S.apply_symm_apply]
  let Sdual : Y ≃L[ℝ] Y := ContinuousLinearEquiv.equivOfInverse
    (dualRegCLM S.toContinuousLinearMap) (dualRegCLM S.symm.toContinuousLinearMap)
    (fun R ↦ DFunLike.congr_fun hc2 R) (fun R ↦ DFunLike.congr_fun hc1 R)
  have hSpos : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ S x := rieszEquiv_pos hsup
  have hSymm_pos : ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ S.symm x :=
    rieszEquiv_pos (rieszEquiv_symm_sup hsup)
  let SdualOrderIso : Y ≃o Y :=
    { toEquiv := Sdual.toEquiv
      map_rel_iff' := fun {R₁ R₂} ↦
        ⟨fun h x hx ↦ by
          have h' := RegularOperator.le_iff.mp h (hSymm_pos hx)
          change R₁ (S (S.symm x)) ≤ R₂ (S (S.symm x)) at h'
          rwa [S.apply_symm_apply] at h',
         fun h x hx ↦ h (hSpos hx)⟩ }
  have hSdual_sup : ∀ R₁ R₂ : Y, Sdual (R₁ ⊔ R₂) = Sdual R₁ ⊔ Sdual R₂ :=
    fun R₁ R₂ ↦ SdualOrderIso.map_sup R₁ R₂
  have hSpec_dual : ∀ μ ∈ spectrum ℂ (complexify Sdual.toContinuousLinearMap),
      μ.im = 0 ∧ 0 ≤ μ.re := fun μ hμ_dual ↦ hSpec μ <| by
    by_contra hnot
    rw [spectrum.notMem_iff] at hnot
    obtain ⟨u, hu⟩ := hnot
    let W := (opComplexifyAlgEquiv (X := X)).symm ↑u⁻¹
    let Wdual : BanachLatticeComplexification (Y →L[ℝ] Y) := ⟨dualRegCLM W.re, dualRegCLM W.im⟩
    let A : BanachLatticeComplexification (X →L[ℝ] X) :=
      algebraMap ℂ _ μ - ofReal S.toContinuousLinearMap
    have hA_map : opComplexifyAlgEquiv (X := X) A =
        algebraMap ℂ _ μ - complexify S.toContinuousLinearMap := by
      rw [map_sub, AlgEquiv.commutes]
      have h0 : complexify (0 : X →L[ℝ] X) = 0 := by ext z <;> simp
      simp [opComplexifyAlgEquiv, h0]
    have hAW : A * W = 1 :=
      (opComplexifyAlgEquiv (X := X)).injective
        (by rw [map_mul, map_one, hA_map, AlgEquiv.apply_symm_apply, ← hu, u.mul_inv])
    have hWA : W * A = 1 :=
      (opComplexifyAlgEquiv (X := X)).injective
        (by rw [map_mul, map_one, hA_map, AlgEquiv.apply_symm_apply, ← hu, u.inv_mul])
    let Adual : BanachLatticeComplexification (Y →L[ℝ] Y) :=
      algebraMap ℂ _ μ - ofReal Sdual.toContinuousLinearMap
    have hAdual_map : opComplexifyAlgEquiv (X := Y) Adual =
        algebraMap ℂ _ μ - complexify Sdual.toContinuousLinearMap := by
      rw [map_sub, AlgEquiv.commutes]
      have h0 : complexify (0 : Y →L[ℝ] Y) = 0 := by ext z <;> simp
      simp [opComplexifyAlgEquiv, h0]
    have hdual_anti : ∀ P Q : BanachLatticeComplexification (X →L[ℝ] X),
        (⟨dualRegCLM (P * Q).re, dualRegCLM (P * Q).im⟩ :
          BanachLatticeComplexification (Y →L[ℝ] Y)) =
        ⟨dualRegCLM Q.re, dualRegCLM Q.im⟩ * ⟨dualRegCLM P.re, dualRegCLM P.im⟩ := fun P Q ↦ by
      refine BanachLatticeComplexification.ext ?_ ?_
      · ext R x
        change R ((P.re * Q.re - P.im * Q.im) x) = R (P.re (Q.re x)) - R (P.im (Q.im x))
        simp
      · ext R x
        change R ((P.re * Q.im + P.im * Q.re) x) = R (P.im (Q.re x)) + R (P.re (Q.im x))
        simp [add_comm]
    have hAdual_eq : Adual = ⟨dualRegCLM A.re, dualRegCLM A.im⟩ := by
      refine BanachLatticeComplexification.ext ?_ ?_
      · ext R x
        dsimp only [A, Adual]
        simp only [algebraMap_apply, sub_re, smul_re, one_re, one_im, smul_zero, sub_zero,
          ofReal_re]
        change μ.re * R x - R (S x) = R ((μ.re • (1 : X →L[ℝ] X) - S.toContinuousLinearMap) x)
        simp [smul_eq_mul]
      · ext R x
        dsimp only [A, Adual]
        simp only [algebraMap_apply, sub_im, smul_im, one_re, one_im, smul_zero, zero_add,
          ofReal_im, sub_zero]
        change μ.im * R x = R ((μ.im • (1 : X →L[ℝ] X)) x)
        simp [smul_eq_mul]
    have h1 : dualRegCLM (1 : X →L[ℝ] X) = 1 := by ext R x; rfl
    have h0 : dualRegCLM (0 : X →L[ℝ] X) = 0 := by ext R x; simp [dualRegCLM_apply]
    have hprod1 : Adual * Wdual = 1 := by
      have h := hdual_anti W A; rw [hWA] at h; rw [hAdual_eq, ← h]
      refine BanachLatticeComplexification.ext ?_ ?_ <;> simp [h1, h0]
    have hprod2 : Wdual * Adual = 1 := by
      have h := hdual_anti A W; rw [hAW] at h; rw [hAdual_eq, ← h]
      refine BanachLatticeComplexification.ext ?_ ?_ <;> simp [h1, h0]
    let uA : (BanachLatticeComplexification (Y →L[ℝ] Y))ˣ := ⟨Adual, Wdual, hprod1, hprod2⟩
    exact spectrum.mem_iff.mp hμ_dual
      (hAdual_map ▸ uA.isUnit.map (opComplexifyAlgEquiv (X := Y)).toAlgHom)
  obtain ⟨r, hr, hbd⟩ := sWA_backward_dedekind Sdual hSdual_sup hSpec_dual
  refine ⟨r, hr, fun x ↦ ?_⟩
  have hSabs : |S x| = S |x| := by
    change S x ⊔ -S x = S (x ⊔ -x)
    rw [hsup, map_neg]
  change |S x| ≤ r • |x|
  rw [hSabs]
  refine sub_nonneg.mp (nonneg_of_forall_pos_regularOperator fun R hR ↦ ?_)
  have hle_R : Sdual.toContinuousLinearMap R ≤ r • R :=
    (le_abs_self _).trans ((hbd R).trans_eq (by rw [abs_of_nonneg hR]))
  have hval := RegularOperator.le_iff.mp hle_R (abs_nonneg x)
  change R (S |x|) ≤ r * R |x| at hval
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg]
  exact hval

/-- **Schaefer–Wolff–Arendt Theorem**: on any real Banach lattice `X`, a complex lattice
isomorphism `T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X` is complex
central if and only if every spectral value `μ ∈ spectrum ℂ T` is real and nonnegative. -/
theorem schaefer_wolff_arendt
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hIso : IsComplexLatticeIso T) :
    IsComplexCentral T ↔ ∀ μ ∈ spectrum ℂ T, μ.im = 0 ∧ 0 ≤ μ.re :=
  ⟨sWA_forward hIso, sWA_backward hIso⟩

/-- **Schaefer–Wolff–Arendt Theorem (`Set.Subset` Form)**: for a complex lattice isomorphism `T`
on `BanachLatticeComplexification X`, `IsComplexCentral T ↔ spectrum ℂ T ⊆ (↑) '' Set.Ici 0`. -/
theorem schaefer_wolff_arendt_subset
    {T : BanachLatticeComplexification X →L[ℂ] BanachLatticeComplexification X}
    (hIso : IsComplexLatticeIso T) :
    IsComplexCentral T ↔ spectrum ℂ T ⊆ Complex.ofReal '' Set.Ici (0 : ℝ) := by
  rw [schaefer_wolff_arendt hIso]
  refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
  · obtain ⟨him, hre⟩ := h μ hμ
    exact ⟨μ.re, hre, Complex.ext rfl him.symm⟩
  · obtain ⟨r, hr, rfl⟩ := h hμ
    exact ⟨Complex.ofReal_im r, by simpa using hr⟩

end DualReduction

/-- **Sharpness witness for the Schaefer–Wolff–Arendt theorem**: on `Fin 2 → ℝ`, the complexified
coordinate-swap operator is a complex lattice isomorphism that fails to be complex central and has
`-1 ∈ spectrum ℂ (complexify CentralOperator.finTwoSwapCLM)`. -/
theorem finTwoSwap_isComplexLatticeIso_not_central :
    IsComplexLatticeIso (complexify CentralOperator.finTwoSwapCLM) ∧
      ¬ IsComplexCentral (complexify CentralOperator.finTwoSwapCLM) ∧
      (-1 : ℂ) ∈ spectrum ℂ (complexify CentralOperator.finTwoSwapCLM) := by
  have hhom : IsComplexLatticeHom (complexify CentralOperator.finTwoSwapCLM) :=
    isComplexLatticeHom_complexify_iff.mpr fun a b ↦ by ext i; fin_cases i <;> simp
  have hsq : complexify CentralOperator.finTwoSwapCLM *
      complexify CentralOperator.finTwoSwapCLM = 1 := by
    change (complexify CentralOperator.finTwoSwapCLM).comp
      (complexify CentralOperator.finTwoSwapCLM) = ContinuousLinearMap.id ℂ _
    rw [← complexify_comp, ← complexify_id]; congr 1; ext f i; fin_cases i <;> simp
  refine ⟨⟨hhom, complexify CentralOperator.finTwoSwapCLM, hsq, hsq, hhom⟩, ?_,
    spectrum.mem_iff.mpr fun ⟨u, hu⟩ ↦ ?_⟩
  · rw [isComplexCentral_complexify_iff]
    exact CentralOperator.finTwoSwapCLM_positive_regular_not_isCentral.2.2.1
  · let v : BanachLatticeComplexification (Fin 2 → ℝ) := ofReal ![1, -1]
    have hv0 : u.1 v = 0 := by
      rw [hu, Algebra.algebraMap_eq_smul_one]
      refine BanachLatticeComplexification.ext ?_ ?_ <;> (ext i; fin_cases i <;> simp [v])
    have hv : v = 0 := by
      calc v = (↑u⁻¹ * u.1) v := by rw [u.inv_mul]; rfl
        _ = (↑u⁻¹ : _ →L[ℂ] _) (u.1 v) := rfl
        _ = 0 := by rw [hv0, map_zero]
    have h1 : (1 : ℝ) = 0 := by simpa [v] using congr_fun (congrArg re hv) 0
    norm_num at h1

end SchaeferWolffArendt
end BanachLatticeAlgebra.BanachLatticeComplexification
