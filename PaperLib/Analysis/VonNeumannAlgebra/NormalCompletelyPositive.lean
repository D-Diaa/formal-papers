module

public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.VonNeumannAlgebra.BoundedProduct
public import PaperLib.Analysis.VonNeumannAlgebra.HereditarilyAtomic
public import PaperLib.Order.Domain.Kegelspitze
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Order.ScottContinuity

import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# Normal Subunital Completely Positive Maps and Von Neumann Categories

This module develops normal, subunital, completely positive (*NCPSU*) maps and normal unital
`⋆`-algebra homomorphisms between concrete von Neumann algebras (`VonNeumannAlgebra.VNObject`),
together with the Loewner/completely positive partial order, pointed barycentric convex structure,
and the categories `WStarNCPSU` ($\mathbf{vN}$), `WStarStarHom` ($\mathbf{vN}_*$),
`HANCPSU` ($\mathbf{HA}$), `HAStarHom` ($\mathbf{HA}_*$), and their formal duals
`QuantumCat` ($\mathbf{Q} = \mathbf{HA}^{\mathrm{op}}$) and
`QuantumStarCat` ($\mathbf{Q}_* = \mathbf{HA}_*^{\mathrm{op}}$). All proofs use standard Lean
axioms only.

## Main declarations

- `VonNeumannAlgebra.restrictUnitInterval`, `VonNeumannAlgebra.NCPSUMap`: normal, subunital,
  completely positive maps between concrete von Neumann algebras, their unit-interval restrictions
  `NCPSUMap.toUnitIntervalHom` and Kegelspitze morphisms `NCPSUMap.toKegelspitzeHom`, composition,
  completely positive partial order (`PartialOrder`, `OrderBot`), and pointed barycentric algebra
  structure (`BarycentricAlgebra`, `Order.PointedBarycentricAlgebra`).
- `VonNeumannAlgebra.starAlgHomRestrictUnitInterval`, `VonNeumannAlgebra.NormalStarAlgHom`,
  `VonNeumannAlgebra.NormalStarAlgHom.toNCPSUMap`, `VonNeumannAlgebra.piProduct.normalProj`,
  `VonNeumannAlgebra.ellInftyMap`: normal unital `⋆`-algebra homomorphisms, inclusion into NCPSU
  maps, normality of bounded-product coordinate projections, and contravariant functoriality of
  $\ell^\infty(-)$.
- `VonNeumannAlgebra.WStarNCPSU`, `VonNeumannAlgebra.WStarStarHom`,
  `VonNeumannAlgebra.HANCPSU`, `VonNeumannAlgebra.HAStarHom`,
  `VonNeumannAlgebra.QuantumCat`, `VonNeumannAlgebra.QuantumStarCat`,
  `VonNeumannAlgebra.wStarStarHomToNCPSU`, `VonNeumannAlgebra.haStarHomToNCPSU`,
  `VonNeumannAlgebra.quantumStarToQuantum`, `VonNeumannAlgebra.ellInftyFunctor`:
  categories of concrete and hereditarily atomic von Neumann algebras, faithful inclusion functors,
  and the contravariant functor $\ell^\infty : \mathbf{Set} \to \mathbf{Q}_*$.
- `VonNeumannAlgebra.witness_ncpsu_positive`, `VonNeumannAlgebra.doubleComplexCP`,
  `VonNeumannAlgebra.not_subunital_doubleComplexCP`,
  `VonNeumannAlgebra.not_unital_zero_complexVN`: non-degeneracy and strict separation witnesses.
-/

public section

open scoped CStarAlgebra ComplexOrder
open CategoryTheory PaperLib

universe u

namespace VonNeumannAlgebra

/-! ### 1. Private Operations on Completely Positive Maps -/

section CPHelpers

theorem cp_map_nonneg {M N : VNObject.{u}} (φ : M.alg →CP N.alg) {x : M.alg} (hx : 0 ≤ x) :
    0 ≤ φ x := by
  let _ : OrderHomClass (M.alg →CP N.alg) M.alg N.alg :=
    @CompletelyPositiveMapClass.instOrderHomClass _ _ _ _ _ _ _
      (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _ _
  exact _root_.map_nonneg φ hx

theorem cp_mono {M N : VNObject.{u}} (φ : M.alg →CP N.alg) : Monotone φ := by
  let _ : OrderHomClass (M.alg →CP N.alg) M.alg N.alg :=
    @CompletelyPositiveMapClass.instOrderHomClass _ _ _ _ _ _ _
      (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _ _
  exact OrderHomClass.mono φ

theorem starAlgHom_map_nonneg {M N : VNObject.{u}} (f : M.alg →⋆ₐ[ℂ] N.alg) {x : M.alg}
    (hx : 0 ≤ x) : 0 ≤ f x := by
  let _ : CompletelyPositiveMapClass (M.alg →⋆ₐ[ℂ] N.alg) M.alg N.alg :=
    @NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass _ _ _ _ _ _ _
      (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _ _
  let _ : OrderHomClass (M.alg →⋆ₐ[ℂ] N.alg) M.alg N.alg :=
    @CompletelyPositiveMapClass.instOrderHomClass _ _ _ _ _ _ _
      (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _ _
  exact _root_.map_nonneg f hx

theorem starAlgHom_mono {M N : VNObject.{u}} (f : M.alg →⋆ₐ[ℂ] N.alg) : Monotone f := by
  let _ : CompletelyPositiveMapClass (M.alg →⋆ₐ[ℂ] N.alg) M.alg N.alg :=
    @NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass _ _ _ _ _ _ _
      (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _ _
  let _ : OrderHomClass (M.alg →⋆ₐ[ℂ] N.alg) M.alg N.alg :=
    @CompletelyPositiveMapClass.instOrderHomClass _ _ _ _ _ _ _
      (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _ _
  exact OrderHomClass.mono f

private lemma add_map_cstarMatrix_nonneg {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder A] [PartialOrder B] [StarOrderedRing A]
    [StarOrderedRing B] (φ ψ : A →CP B) (k : ℕ) (P : CStarMatrix (Fin k) (Fin k) A)
    (hP : 0 ≤ P) : 0 ≤ P.map (⇑(φ.toLinearMap + ψ.toLinearMap)) := by
  have hmap : P.map (⇑(φ.toLinearMap + ψ.toLinearMap)) = P.map φ + P.map ψ := by
    ext i j; rfl
  rw [hmap]
  exact add_nonneg (φ.map_cstarMatrix_nonneg' k P hP) (ψ.map_cstarMatrix_nonneg' k P hP)

private lemma real_smul_nonneg_alg {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {r : ℝ} (hr : 0 ≤ r) {x : M} (hx : 0 ≤ x) :
    0 ≤ (r : ℂ) • x := by
  change (0 : H →L[ℂ] H) ≤ (r : ℂ) • (x : H →L[ℂ] H)
  have hpos : (x : H →L[ℂ] H).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp (Subtype.coe_le_coe.mpr hx)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun ξ ↦ ?_⟩
  · change star ((r : ℂ) • (x : H →L[ℂ] H)) = (r : ℂ) • (x : H →L[ℂ] H)
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hpos.isSelfAdjoint.star_eq]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex,
      smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    exact mul_nonneg hr (by simpa using hpos.re_inner_nonneg_left ξ)

private lemma real_smul_map_cstarMatrix_nonneg {M N : VNObject.{u}} (r : ℝ) (hr : 0 ≤ r)
    (φ : M.alg →CP N.alg) (k : ℕ) (P : CStarMatrix (Fin k) (Fin k) M.alg) (hP : 0 ≤ P) :
    0 ≤ P.map (⇑((r : ℂ) • φ.toLinearMap)) := by
  have hmap : P.map (⇑((r : ℂ) • φ.toLinearMap)) = r • P.map φ := by
    ext i j
    simp only [CStarMatrix.map_apply, LinearMap.smul_apply]
    rfl
  rw [hmap]
  exact smul_nonneg hr (φ.map_cstarMatrix_nonneg' k P hP)

private lemma bary_map_cstarMatrix_nonneg {M N : VNObject.{u}} {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (φ ψ : M.alg →CP N.alg) (k : ℕ) (P : CStarMatrix (Fin k) (Fin k) M.alg)
    (hP : 0 ≤ P) :
    0 ≤ P.map (⇑((r : ℂ) • φ.toLinearMap + (s : ℂ) • ψ.toLinearMap)) := by
  have hmap : P.map (⇑((r : ℂ) • φ.toLinearMap + (s : ℂ) • ψ.toLinearMap)) =
      r • P.map φ + s • P.map ψ := by
    ext i j
    simp only [CStarMatrix.map_apply, LinearMap.add_apply, LinearMap.smul_apply]
    rfl
  rw [hmap]
  exact add_nonneg (smul_nonneg hr (φ.map_cstarMatrix_nonneg' k P hP))
    (smul_nonneg hs (ψ.map_cstarMatrix_nonneg' k P hP))

private lemma selfAdjoint_eq_sub_nonneg {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {a : M} (ha : IsSelfAdjoint a) :
    ∃ p q : M, 0 ≤ p ∧ 0 ≤ q ∧ a = p - q := by
  let r : ℝ := ‖a‖
  have hr : 0 ≤ r := norm_nonneg a
  have hle : a ≤ algebraMap ℝ M r := ha.le_algebraMap_norm_self
  have h1 : algebraMap ℝ M r = (r : ℂ) • (1 : M) := by
    rw [Algebra.algebraMap_eq_smul_one]; rfl
  refine ⟨(r : ℂ) • (1 : M), (r : ℂ) • (1 : M) - a,
    real_smul_nonneg_alg hr zero_le_one, sub_nonneg.mpr (h1 ▸ hle), ?_⟩
  abel

private lemma eq_zero_of_map_nonneg_eq_zero {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M : VonNeumannAlgebra H₁} {N : VonNeumannAlgebra H₂}
    (δ : M →CP N) (hpos : ∀ p : M, 0 ≤ p → δ p = 0) (x : M) : δ x = 0 := by
  have hsa : ∀ a : M, IsSelfAdjoint a → δ a = 0 := by
    intro a ha
    obtain ⟨p, q, hp, hq, rfl⟩ := selfAdjoint_eq_sub_nonneg ha
    rw [map_sub, hpos p hp, hpos q hq, sub_zero]
  let a₁ : M := x + star x
  let a₂ : M := Complex.I • (x - star x)
  have ha₁ : IsSelfAdjoint a₁ := by
    change star (x + star x) = x + star x
    rw [star_add, star_star, add_comm]
  have ha₂ : IsSelfAdjoint a₂ := by
    change star (Complex.I • (x - star x)) = Complex.I • (x - star x)
    rw [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star, neg_smul, ← smul_neg,
      neg_sub]
  have hx : x = (2 : ℂ)⁻¹ • a₁ - ((2 : ℂ)⁻¹ * Complex.I) • a₂ := by
    dsimp only [a₁, a₂]
    calc
      x = (2 : ℂ)⁻¹ • ((2 : ℂ) • x) := by
        rw [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul]
      _ = (2 : ℂ)⁻¹ • ((x + star x) + (x - star x)) := by
        congr 1; rw [two_smul]; abel
      _ = (2 : ℂ)⁻¹ • (x + star x) + (2 : ℂ)⁻¹ • (x - star x) := smul_add _ _ _
      _ = (2 : ℂ)⁻¹ • (x + star x) - ((2 : ℂ)⁻¹ * Complex.I) • (Complex.I • (x - star x)) := by
        rw [smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one, neg_smul, sub_neg_eq_add]
  rw [hx, map_sub, map_smul, map_smul, hsa a₁ ha₁, hsa a₂ ha₂, smul_zero, smul_zero, sub_zero]

end CPHelpers

/-! ### 2. Normal, Subunital, Completely Positive (NCPSU) Maps -/

section NCPSUMap

/-- Restriction of a subunital completely positive map `φ : M.alg →CP N.alg` (`φ 1 ≤ 1`) to the
operator unit intervals `unitInterval M.alg → unitInterval N.alg`. -/
@[expose]
def restrictUnitInterval {M N : VNObject.{u}} (φ : M.alg →CP N.alg) (h1 : φ 1 ≤ 1)
    (x : unitInterval M.alg) : unitInterval N.alg :=
  ⟨φ x.val, cp_map_nonneg φ x.nonneg, (cp_mono φ x.le_one).trans h1⟩

theorem restrictUnitInterval_def {M N : VNObject.{u}} (φ : M.alg →CP N.alg) (h1 : φ 1 ≤ 1)
    (x : unitInterval M.alg) :
    restrictUnitInterval φ h1 x =
      ⟨φ x.val, cp_map_nonneg φ x.nonneg, (cp_mono φ x.le_one).trans h1⟩ :=
  rfl

@[simp, grind =]
theorem coe_restrictUnitInterval {M N : VNObject.{u}} (φ : M.alg →CP N.alg) (h1 : φ 1 ≤ 1)
    (x : unitInterval M.alg) : (restrictUnitInterval φ h1 x : N.alg) = φ x.val := rfl

/-- A normal, subunital, completely positive (*NCPSU*) map between concrete von Neumann algebras. -/
structure NCPSUMap (M N : VNObject.{u}) : Type u where
  /-- Underlying completely positive map `M.alg →CP N.alg`. -/
  toCP : M.alg →CP N.alg
  /-- Subunitality: `toCP 1 ≤ 1`. -/
  subunital' : toCP 1 ≤ 1
  /-- Normality: the restriction of `toCP` to `[0, 1]_M → [0, 1]_N` is Scott-continuous. -/
  normal' : ScottContinuous (restrictUnitInterval toCP subunital')

namespace NCPSUMap

variable {M N P Q : VNObject.{u}}

instance instFunLike : FunLike (NCPSUMap M N) M.alg N.alg where
  coe φ := φ.toCP
  coe_injective φ ψ h := by
    cases φ; cases ψ; congr; exact DFunLike.coe_injective h

instance instLinearMapClass : LinearMapClass (NCPSUMap M N) ℂ M.alg N.alg where
  map_add φ := _root_.map_add φ.toCP
  map_smulₛₗ φ := _root_.map_smul φ.toCP

instance instCompletelyPositiveMapClass :
    CompletelyPositiveMapClass (NCPSUMap M N) M.alg N.alg where
  map_cstarMatrix_nonneg' φ := φ.toCP.map_cstarMatrix_nonneg'

instance instOrderHomClass : OrderHomClass (NCPSUMap M N) M.alg N.alg :=
  @CompletelyPositiveMapClass.instOrderHomClass _ _ _ _ _ _ _
    (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _
    instCompletelyPositiveMapClass

@[ext]
theorem ext {φ ψ : NCPSUMap M N} (h : ∀ x : M.alg, φ x = ψ x) : φ = ψ :=
  DFunLike.ext φ ψ h

@[simp, grind =]
theorem toCP_apply (φ : NCPSUMap M N) (x : M.alg) : φ.toCP x = φ x := rfl

theorem map_zero (φ : NCPSUMap M N) : φ 0 = 0 := _root_.map_zero φ.toCP

theorem map_add (φ : NCPSUMap M N) (x y : M.alg) : φ (x + y) = φ x + φ y :=
  _root_.map_add φ.toCP x y

theorem map_smul (φ : NCPSUMap M N) (c : ℂ) (x : M.alg) : φ (c • x) = c • φ x :=
  _root_.map_smul φ.toCP c x

theorem map_nonneg (φ : NCPSUMap M N) {x : M.alg} (hx : 0 ≤ x) : 0 ≤ φ x :=
  cp_map_nonneg φ.toCP hx

theorem monotone (φ : NCPSUMap M N) : Monotone φ := OrderHomClass.mono φ

theorem map_one_le (φ : NCPSUMap M N) : φ 1 ≤ 1 := φ.subunital'

/-- Restriction of an `NCPSUMap` to the operator unit intervals `[0, 1]_M → [0, 1]_N`. -/
@[expose]
def toUnitIntervalHom (φ : NCPSUMap M N) : unitInterval M.alg → unitInterval N.alg :=
  restrictUnitInterval φ.toCP φ.subunital'

theorem toUnitIntervalHom_def (φ : NCPSUMap M N) :
    φ.toUnitIntervalHom = restrictUnitInterval φ.toCP φ.subunital' := rfl

@[simp, grind =]
theorem coe_toUnitIntervalHom (φ : NCPSUMap M N) (x : unitInterval M.alg) :
    (φ.toUnitIntervalHom x : N.alg) = φ x.val := rfl

theorem scottContinuous_toUnitInterval (φ : NCPSUMap M N) :
    ScottContinuous φ.toUnitIntervalHom := φ.normal'

/-- View the restriction of `φ : NCPSUMap M N` to `[0, 1]_M → [0, 1]_N` as a Kegelspitze
morphism. -/
@[expose]
noncomputable def toKegelspitzeHom (φ : NCPSUMap M N) :
    Order.KegelspitzeHom (unitInterval M.alg) (unitInterval N.alg) where
  toFun := φ.toUnitIntervalHom
  map_op' p x y := by
    ext
    simp only [coe_toUnitIntervalHom, unitInterval.coe_op, φ.map_add, φ.map_smul]
  map_bot' := by ext; simp [φ.map_zero]
  scottContinuous' := φ.normal'

theorem toKegelspitzeHom_def (φ : NCPSUMap M N) :
    (φ.toKegelspitzeHom : unitInterval M.alg → unitInterval N.alg) = φ.toUnitIntervalHom := rfl

@[simp, grind =]
theorem toKegelspitzeHom_apply (φ : NCPSUMap M N) (x : unitInterval M.alg) :
    φ.toKegelspitzeHom x = φ.toUnitIntervalHom x := rfl

variable (M N) in
/-- The zero NCPSU map `0 : M → N`. -/
@[expose]
noncomputable def zero : NCPSUMap M N where
  toCP := (0 : M.alg →CP N.alg)
  subunital' := by simp
  normal' D hne _ _ _ := by
    have hconst : (restrictUnitInterval (0 : M.alg →CP N.alg) (by simp)) '' D =
        {(⊥ : unitInterval N.alg)} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨x, _, rfl⟩; ext; simp
      · rintro rfl; obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, by ext; simp⟩
    rw [hconst]
    convert isLUB_singleton
    ext; simp

theorem zero_def (M N : VNObject.{u}) : (zero M N).toCP = 0 := rfl

@[simp, grind =]
theorem zero_apply (M N : VNObject.{u}) (x : M.alg) : zero M N x = 0 := rfl

variable (M) in
/-- The identity NCPSU map `id : M → M`. -/
@[expose]
noncomputable def id : NCPSUMap M M where
  toCP := CompletelyPositiveMap.id M.alg
  subunital' := by simp
  normal' := by
    have h : restrictUnitInterval (CompletelyPositiveMap.id M.alg) (by simp) = _root_.id := by
      ext x; rfl
    rw [h]
    exact ScottContinuous.id

theorem id_def (M : VNObject.{u}) : (id M).toCP = CompletelyPositiveMap.id M.alg := rfl

@[simp, grind =]
theorem id_apply (M : VNObject.{u}) (x : M.alg) : id M x = x := rfl

/-- Composition of NCPSU maps `ψ : N → P` and `φ : M → N`. -/
@[expose]
noncomputable def comp (ψ : NCPSUMap N P) (φ : NCPSUMap M N) : NCPSUMap M P where
  toCP := ψ.toCP.comp φ.toCP
  subunital' := (cp_mono ψ.toCP φ.subunital').trans ψ.subunital'
  normal' := by
    have h : restrictUnitInterval (ψ.toCP.comp φ.toCP)
        ((cp_mono ψ.toCP φ.subunital').trans ψ.subunital') =
        ψ.toUnitIntervalHom ∘ φ.toUnitIntervalHom := by
      ext x; rfl
    rw [h]
    exact φ.normal'.comp ψ.normal'

theorem comp_def (ψ : NCPSUMap N P) (φ : NCPSUMap M N) :
    (ψ.comp φ).toCP = ψ.toCP.comp φ.toCP := rfl

@[simp, grind =]
theorem comp_apply (ψ : NCPSUMap N P) (φ : NCPSUMap M N) (x : M.alg) :
    (ψ.comp φ) x = ψ (φ x) := rfl

@[simp, grind =]
theorem id_comp (φ : NCPSUMap M N) : (id N).comp φ = φ := ext fun _ ↦ rfl

@[simp, grind =]
theorem comp_id (φ : NCPSUMap M N) : φ.comp (id M) = φ := ext fun _ ↦ rfl

theorem comp_assoc (χ : NCPSUMap P Q) (ψ : NCPSUMap N P) (φ : NCPSUMap M N) :
    (χ.comp ψ).comp φ = χ.comp (ψ.comp φ) := ext fun _ ↦ rfl

/-! #### Completely Positive Order (Loewner Order) -/

/-- Completely positive partial order on `NCPSUMap M N`: `φ ≤ ψ` iff `ψ - φ` is completely
positive. -/
instance instPartialOrder : PartialOrder (NCPSUMap M N) where
  le φ ψ := ∃ δ : M.alg →CP N.alg, ∀ x : M.alg, ψ x - φ x = δ x
  le_refl φ := ⟨0, fun x ↦ by simp⟩
  le_trans φ ψ χ := fun ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩ ↦
    ⟨⟨δ₁.toLinearMap + δ₂.toLinearMap, by exact add_map_cstarMatrix_nonneg δ₁ δ₂⟩,
      fun x ↦ by
        change χ x - φ x = δ₁ x + δ₂ x
        rw [← h₁ x, ← h₂ x]; abel⟩
  le_antisymm φ ψ := fun ⟨δ₁, h₁⟩ ⟨δ₂, h₂⟩ ↦ by
    have hδ₀ : ∀ p : M.alg, 0 ≤ p → δ₁ p = 0 := by
      intro p hp
      have hnonneg : 0 ≤ δ₁ p := cp_map_nonneg δ₁ hp
      have hneg : 0 ≤ -δ₁ p := by
        have hsum : δ₁ p + δ₂ p = 0 := by rw [← h₁ p, ← h₂ p]; abel
        have heq : δ₂ p = -δ₁ p := eq_neg_of_add_eq_zero_right hsum
        rw [← heq]
        exact cp_map_nonneg δ₂ hp
      exact le_antisymm (neg_nonneg.mp hneg) hnonneg
    refine ext fun x ↦ ?_
    have hzero := eq_zero_of_map_nonneg_eq_zero δ₁ hδ₀ x
    rw [← h₁ x] at hzero
    exact (sub_eq_zero.mp hzero).symm

theorem le_iff {φ ψ : NCPSUMap M N} :
    φ ≤ ψ ↔ ∃ δ : M.alg →CP N.alg, ∀ x : M.alg, ψ x - φ x = δ x := Iff.rfl

noncomputable instance instZero : Zero (NCPSUMap M N) where
  zero := zero M N

@[simp, grind =]
theorem zero_eq_zero (M N : VNObject.{u}) : (0 : NCPSUMap M N) = zero M N := rfl

noncomputable instance instBot : Bot (NCPSUMap M N) where
  bot := zero M N

@[simp, grind =]
theorem bot_def (M N : VNObject.{u}) : (⊥ : NCPSUMap M N) = zero M N := rfl

noncomputable instance instOrderBot : OrderBot (NCPSUMap M N) where
  bot_le φ := ⟨φ.toCP, fun x ↦ by simp⟩

theorem apply_le_apply_of_le {φ ψ : NCPSUMap M N} (h : φ ≤ ψ) {x : M.alg} (hx : 0 ≤ x) :
    φ x ≤ ψ x := by
  obtain ⟨δ, hδ⟩ := h
  rw [← sub_nonneg, hδ x]
  exact cp_map_nonneg δ hx

theorem toUnitIntervalHom_mono {φ ψ : NCPSUMap M N} (h : φ ≤ ψ) :
    φ.toUnitIntervalHom ≤ ψ.toUnitIntervalHom :=
  fun x ↦ apply_le_apply_of_le h x.nonneg

/-! #### Pointed Barycentric Convex Structure -/

private lemma bary_subunital (p : Set.Ioo (0 : ℝ) 1) (φ ψ : NCPSUMap M N) :
    (⟨((1 - (p : ℝ) : ℝ) : ℂ) • φ.toCP.toLinearMap + ((p : ℝ) : ℂ) • ψ.toCP.toLinearMap,
        bary_map_cstarMatrix_nonneg (sub_pos.2 p.2.2).le p.2.1.le φ.toCP ψ.toCP⟩ :
      M.alg →CP N.alg) 1 ≤ 1 := by
  change ((1 - (p : ℝ) : ℝ) : ℂ) • φ.toCP 1 + ((p : ℝ) : ℂ) • ψ.toCP 1 ≤ 1
  have h1 : ((1 - (p : ℝ) : ℝ) : ℂ) • φ.toCP 1 ≤ ((1 - (p : ℝ) : ℝ) : ℂ) • (1 : N.alg) := by
    have h := real_smul_nonneg_alg (sub_pos.2 p.2.2).le (sub_nonneg.mpr φ.subunital')
    rwa [smul_sub, sub_nonneg] at h
  have h2 : ((p : ℝ) : ℂ) • ψ.toCP 1 ≤ ((p : ℝ) : ℂ) • (1 : N.alg) := by
    have h := real_smul_nonneg_alg p.2.1.le (sub_nonneg.mpr ψ.subunital')
    rwa [smul_sub, sub_nonneg] at h
  have hsum : ((1 - (p : ℝ) : ℝ) : ℂ) • (1 : N.alg) + ((p : ℝ) : ℂ) • (1 : N.alg) = 1 := by
    rw [← add_smul]; norm_cast; simp
  exact (add_le_add h1 h2).trans_eq hsum

/-- Open-interval convex combination `(1 - p) • φ + p • ψ` of NCPSU maps for `p ∈ (0, 1)`. -/
@[expose]
noncomputable def baryOp (p : Set.Ioo (0 : ℝ) 1) (φ ψ : NCPSUMap M N) : NCPSUMap M N where
  toCP :=
    ⟨((1 - (p : ℝ) : ℝ) : ℂ) • φ.toCP.toLinearMap + ((p : ℝ) : ℂ) • ψ.toCP.toLinearMap,
      by exact bary_map_cstarMatrix_nonneg (sub_pos.2 p.2.2).le p.2.1.le φ.toCP ψ.toCP⟩
  subunital' := by exact bary_subunital p φ ψ
  normal' := by
    let r : Set.Icc (0 : ℝ) 1 :=
      ⟨1 - (p : ℝ), ⟨(sub_pos.2 p.2.2).le, sub_le_self 1 p.2.1.le⟩⟩
    have hfun : restrictUnitInterval
        ⟨((1 - (p : ℝ) : ℝ) : ℂ) • φ.toCP.toLinearMap + ((p : ℝ) : ℂ) • ψ.toCP.toLinearMap,
          bary_map_cstarMatrix_nonneg (sub_pos.2 p.2.2).le p.2.1.le φ.toCP ψ.toCP⟩
        (bary_subunital p φ ψ) =
        (fun q : unitInterval N.alg × unitInterval N.alg ↦
          BarycentricAlgebra.convComb r q.1 q.2) ∘
        (fun x : unitInterval M.alg ↦ (φ.toUnitIntervalHom x, ψ.toUnitIntervalHom x)) := by
      funext x
      ext
      simp only [coe_restrictUnitInterval, Function.comp_apply,
        unitInterval.coe_convComb, coe_toUnitIntervalHom, r]
      rw [show (1 - (1 - (p : ℝ)) : ℝ) = (p : ℝ) by ring]
      rfl
    rw [hfun]
    exact (φ.normal'.prodMk ψ.normal').comp (Order.Kegelspitze.scottContinuous_convComb r)

theorem baryOp_def (p : Set.Ioo (0 : ℝ) 1) (φ ψ : NCPSUMap M N) (x : M.alg) :
    baryOp p φ ψ x = ((1 - (p : ℝ) : ℝ) : ℂ) • φ x + ((p : ℝ) : ℂ) • ψ x := rfl

noncomputable instance instBarycentricAlgebra : BarycentricAlgebra (NCPSUMap M N) where
  op := baryOp
  op_self p φ := by
    ext x
    simp only [baryOp_def, ← add_smul]
    norm_cast
    simp
  op_symm p φ ψ := by
    ext x
    simp only [baryOp_def, BarycentricAlgebra.coe_compl]
    rw [show (1 - (1 - (p : ℝ)) : ℝ) = (p : ℝ) by ring, add_comm]
  op_assoc p r φ ψ χ := by
    ext x
    simp only [baryOp_def, BarycentricAlgebra.coe_dualMul, BarycentricAlgebra.coe_divDualMul,
      smul_add, smul_smul, add_assoc]
    set u : ℝ := (r : ℝ) + (p : ℝ) - (r : ℝ) * (p : ℝ)
    have hu : u ≠ 0 := by
      have := p.2.1; have := r.2.1; have := p.2.2; have := r.2.2; dsimp [u]; nlinarith
    have hpr : (p : ℝ) + (r : ℝ) - (p : ℝ) * (r : ℝ) = u := by dsimp [u]; ring
    rw [hpr,
      show ((1 - (p : ℝ) : ℝ) : ℂ) * ((1 - (r : ℝ) : ℝ) : ℂ) = ((1 - u : ℝ) : ℂ) from by
        exact_mod_cast (by dsimp [u]; ring : (1 - (p : ℝ)) * (1 - (r : ℝ)) = 1 - u),
      show ((1 - (p : ℝ) : ℝ) : ℂ) * ((r : ℝ) : ℂ) =
          ((u : ℝ) : ℂ) * ((1 - (p : ℝ) / u : ℝ) : ℂ) from by
        exact_mod_cast (by rw [one_sub_div hu, mul_div_cancel₀ _ hu]; dsimp [u]; ring :
          (1 - (p : ℝ)) * (r : ℝ) = u * (1 - (p : ℝ) / u)),
      show ((p : ℝ) : ℂ) = ((u : ℝ) : ℂ) * (((p : ℝ) / u : ℝ) : ℂ) from by
        exact_mod_cast (mul_div_cancel₀ (p : ℝ) hu).symm]

noncomputable instance instPointedBarycentricAlgebra :
    Order.PointedBarycentricAlgebra (NCPSUMap M N) where

@[simp, grind =]
theorem op_apply (p : Set.Ioo (0 : ℝ) 1) (φ ψ : NCPSUMap M N) (x : M.alg) :
    BarycentricAlgebra.op p φ ψ x =
      ((1 - (p : ℝ) : ℝ) : ℂ) • φ x + ((p : ℝ) : ℂ) • ψ x := rfl

@[simp, grind =]
theorem convComb_apply (r : Set.Icc (0 : ℝ) 1) (φ ψ : NCPSUMap M N) (x : M.alg) :
    BarycentricAlgebra.convComb r φ ψ x =
      ((r : ℝ) : ℂ) • φ x + ((1 - (r : ℝ) : ℝ) : ℂ) • ψ x := by
  classical
  rw [BarycentricAlgebra.convComb_def]
  split_ifs with h1 h0
  · rw [h1]; simp
  · rw [h0]; simp
  · simp only [op_apply]; rw [show (1 - (1 - (r : ℝ)) : ℝ) = (r : ℝ) by ring]

@[simp, grind =]
theorem smulUnit_apply (r : Set.Icc (0 : ℝ) 1) (φ : NCPSUMap M N) (x : M.alg) :
    Order.PointedBarycentricAlgebra.smulUnit r φ x = ((r : ℝ) : ℂ) • φ x := by
  rw [Order.PointedBarycentricAlgebra.smulUnit_def, convComb_apply, bot_def, zero_apply,
    smul_zero, add_zero]

end NCPSUMap
end NCPSUMap

/-! ### 3. Normal Unital `⋆`-Algebra Homomorphisms -/

section NormalStarAlgHom

/-- Restriction of a unital `⋆`-algebra homomorphism `f : M.alg →⋆ₐ[ℂ] N.alg` to the operator
unit intervals `unitInterval M.alg → unitInterval N.alg`. -/
@[expose]
def starAlgHomRestrictUnitInterval {M N : VNObject.{u}} (f : M.alg →⋆ₐ[ℂ] N.alg)
    (x : unitInterval M.alg) : unitInterval N.alg :=
  ⟨f x.val, starAlgHom_map_nonneg f x.nonneg, (starAlgHom_mono f x.le_one).trans (map_one f).le⟩

theorem starAlgHomRestrictUnitInterval_def {M N : VNObject.{u}} (f : M.alg →⋆ₐ[ℂ] N.alg)
    (x : unitInterval M.alg) :
    starAlgHomRestrictUnitInterval f x =
      ⟨f x.val, starAlgHom_map_nonneg f x.nonneg,
        (starAlgHom_mono f x.le_one).trans (map_one f).le⟩ := rfl

@[simp, grind =]
theorem coe_starAlgHomRestrictUnitInterval {M N : VNObject.{u}} (f : M.alg →⋆ₐ[ℂ] N.alg)
    (x : unitInterval M.alg) : (starAlgHomRestrictUnitInterval f x : N.alg) = f x.val := rfl

/-- A normal unital `⋆`-algebra homomorphism between concrete von Neumann algebras. -/
structure NormalStarAlgHom (M N : VNObject.{u}) : Type u where
  /-- Underlying unital `⋆`-algebra homomorphism `M.alg →⋆ₐ[ℂ] N.alg`. -/
  toStarAlgHom : M.alg →⋆ₐ[ℂ] N.alg
  /-- Normality: the restriction of `toStarAlgHom` to `[0, 1]_M → [0, 1]_N` is Scott-continuous. -/
  normal' : ScottContinuous (starAlgHomRestrictUnitInterval toStarAlgHom)

namespace NormalStarAlgHom

variable {M N P Q : VNObject.{u}}

instance instFunLike : FunLike (NormalStarAlgHom M N) M.alg N.alg where
  coe f := f.toStarAlgHom
  coe_injective f g h := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

instance instAlgHomClass : AlgHomClass (NormalStarAlgHom M N) ℂ M.alg N.alg where
  map_mul f := _root_.map_mul f.toStarAlgHom
  map_one f := _root_.map_one f.toStarAlgHom
  map_add f := _root_.map_add f.toStarAlgHom
  map_zero f := _root_.map_zero f.toStarAlgHom
  commutes f := f.toStarAlgHom.commutes

instance instStarHomClass : StarHomClass (NormalStarAlgHom M N) M.alg N.alg where
  map_star f := f.toStarAlgHom.map_star'

@[ext]
theorem ext {f g : NormalStarAlgHom M N} (h : ∀ x : M.alg, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem toStarAlgHom_apply (f : NormalStarAlgHom M N) (x : M.alg) : f.toStarAlgHom x = f x := rfl

/-- Restriction of a `NormalStarAlgHom` to the operator unit intervals `[0, 1]_M → [0, 1]_N`. -/
@[expose]
def toUnitIntervalHom (f : NormalStarAlgHom M N) : unitInterval M.alg → unitInterval N.alg :=
  starAlgHomRestrictUnitInterval f.toStarAlgHom

theorem toUnitIntervalHom_def (f : NormalStarAlgHom M N) :
    f.toUnitIntervalHom = starAlgHomRestrictUnitInterval f.toStarAlgHom := rfl

@[simp, grind =]
theorem coe_toUnitIntervalHom (f : NormalStarAlgHom M N) (x : unitInterval M.alg) :
    (f.toUnitIntervalHom x : N.alg) = f x.val := rfl

theorem scottContinuous_toUnitInterval (f : NormalStarAlgHom M N) :
    ScottContinuous f.toUnitIntervalHom := f.normal'

variable (M) in
/-- Identity normal unital `⋆`-algebra homomorphism on `M`. -/
@[expose]
noncomputable def id : NormalStarAlgHom M M where
  toStarAlgHom := StarAlgHom.id ℂ M.alg
  normal' := by
    have h : starAlgHomRestrictUnitInterval (StarAlgHom.id ℂ M.alg) = _root_.id := by
      ext x; rfl
    rw [h]
    exact ScottContinuous.id

theorem id_def (M : VNObject.{u}) : (id M).toStarAlgHom = StarAlgHom.id ℂ M.alg := rfl

@[simp, grind =]
theorem id_apply (M : VNObject.{u}) (x : M.alg) : id M x = x := rfl

/-- Composition of normal unital `⋆`-algebra homomorphisms. -/
@[expose]
noncomputable def comp (g : NormalStarAlgHom N P) (f : NormalStarAlgHom M N) :
    NormalStarAlgHom M P where
  toStarAlgHom := g.toStarAlgHom.comp f.toStarAlgHom
  normal' := by
    have h : starAlgHomRestrictUnitInterval (g.toStarAlgHom.comp f.toStarAlgHom) =
        g.toUnitIntervalHom ∘ f.toUnitIntervalHom := by
      ext x; rfl
    rw [h]
    exact f.normal'.comp g.normal'

theorem comp_def (g : NormalStarAlgHom N P) (f : NormalStarAlgHom M N) :
    (g.comp f).toStarAlgHom = g.toStarAlgHom.comp f.toStarAlgHom := rfl

@[simp, grind =]
theorem comp_apply (g : NormalStarAlgHom N P) (f : NormalStarAlgHom M N) (x : M.alg) :
    (g.comp f) x = g (f x) := rfl

@[simp, grind =]
theorem id_comp (f : NormalStarAlgHom M N) : (id N).comp f = f := ext fun _ ↦ rfl

@[simp, grind =]
theorem comp_id (f : NormalStarAlgHom M N) : f.comp (id M) = f := ext fun _ ↦ rfl

theorem comp_assoc (h : NormalStarAlgHom P Q) (g : NormalStarAlgHom N P)
    (f : NormalStarAlgHom M N) : (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

/-- Forget unitality and multiplicativity to view a `NormalStarAlgHom` as an `NCPSUMap`. -/
@[expose]
noncomputable def toNCPSUMap (f : NormalStarAlgHom M N) : NCPSUMap M N where
  toCP :=
    @CompletelyPositiveMapClass.toCompletelyPositiveLinearMap _ _ _ _ _ _ _
      (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _
      (@NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass _ _ _ _ _ _ _
        (Subtype.starOrderedRing M.alg) (Subtype.starOrderedRing N.alg) _ _ _)
      f.toStarAlgHom
  subunital' := by
    change f 1 ≤ 1
    rw [_root_.map_one]
  normal' := f.normal'

theorem toNCPSUMap_def (f : NormalStarAlgHom M N) :
    f.toNCPSUMap.toCP.toLinearMap = f.toStarAlgHom.toLinearMap := rfl

@[simp, grind =]
theorem toNCPSUMap_apply (f : NormalStarAlgHom M N) (x : M.alg) : f.toNCPSUMap x = f x := rfl

theorem toNCPSUMap_injective : Function.Injective (toNCPSUMap (M := M) (N := N)) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

@[simp, grind =]
theorem toNCPSUMap_id (M : VNObject.{u}) : (id M).toNCPSUMap = NCPSUMap.id M :=
  NCPSUMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem toNCPSUMap_comp (g : NormalStarAlgHom N P) (f : NormalStarAlgHom M N) :
    (g.comp f).toNCPSUMap = g.toNCPSUMap.comp f.toNCPSUMap :=
  NCPSUMap.ext fun _ ↦ rfl

end NormalStarAlgHom

/-! #### Normality of Bounded-Product Projections and `ℓ^∞` Functoriality -/

private lemma norm_dite_unit_le {ι : Type u} (M : ι → VNObject.{u}) [DecidableEq ι]
    (i j : ι) (b : unitInterval (M i).alg) (u : unitInterval (piProduct M).alg) :
    ‖((if h : j = i then h ▸ b.val else piProduct.proj M j u.val : (M j).alg) :
      (M j).H →L[ℂ] (M j).H)‖ ≤ 1 := by
  rcases eq_or_ne j i with rfl | h
  · simp only [↓reduceDIte]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg b.le_one b.nonneg).trans
      ContinuousLinearMap.norm_id_le
  · simp only [h, ↓reduceDIte]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      ((starAlgHom_mono (piProduct.proj M j) u.le_one).trans (map_one _).le)
      (starAlgHom_map_nonneg (piProduct.proj M j) u.nonneg)).trans ContinuousLinearMap.norm_id_le

/-- The `i`-th coordinate projection `piProduct M → M i` is a normal unital `⋆`-homomorphism. -/
@[expose]
noncomputable def piProduct.normalProj {ι : Type u} (M : ι → VNObject.{u}) (i : ι) :
    NormalStarAlgHom (piProduct M) (M i) where
  toStarAlgHom := piProduct.proj M i
  normal' := by
    classical
    intro D _ _ u hu
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact starAlgHom_mono (piProduct.proj M i) (hu.1 hx)
    · let wAlg : (piProduct M).alg :=
        piProduct.mk M (fun j ↦ if h : j = i then h ▸ b.val else piProduct.proj M j u.val)
          zero_le_one (fun j ↦ norm_dite_unit_le M i j b u)
      have hw0 : 0 ≤ wAlg := by
        rw [piProduct.le_iff_proj]
        intro j
        rw [piProduct.proj_zero, piProduct.proj_mk]
        rcases eq_or_ne j i with rfl | h
        · simp only [↓reduceDIte]
          exact b.nonneg
        · simp only [h, ↓reduceDIte]
          exact starAlgHom_map_nonneg (piProduct.proj M j) u.nonneg
      have hw1 : wAlg ≤ 1 := by
        rw [piProduct.le_iff_proj]
        intro j
        rw [piProduct.proj_one, piProduct.proj_mk]
        rcases eq_or_ne j i with rfl | h
        · simp only [↓reduceDIte]
          exact b.le_one
        · simp only [h, ↓reduceDIte]
          exact (starAlgHom_mono (piProduct.proj M j) u.le_one).trans (map_one _).le
      let w : unitInterval (piProduct M).alg := ⟨wAlg, hw0, hw1⟩
      have huw : u ≤ w := by
        refine hu.2 fun x hx ↦ ?_
        rw [unitInterval.le_iff_val, piProduct.le_iff_proj]
        intro j
        change piProduct.proj M j x.val ≤ piProduct.proj M j wAlg
        rw [piProduct.proj_mk]
        rcases eq_or_ne j i with rfl | h
        · simp only [↓reduceDIte]
          exact hb ⟨x, hx, rfl⟩
        · simp only [h, ↓reduceDIte]
          exact starAlgHom_mono (piProduct.proj M j) (hu.1 hx)
      have hproj := starAlgHom_mono (piProduct.proj M i) huw
      change piProduct.proj M i u.val ≤ piProduct.proj M i wAlg at hproj
      rw [piProduct.proj_mk] at hproj
      simp only [↓reduceDIte] at hproj
      exact unitInterval.le_iff_val.mpr hproj

theorem piProduct.normalProj_def {ι : Type u} (M : ι → VNObject.{u}) (i : ι) :
    (piProduct.normalProj M i).toStarAlgHom = piProduct.proj M i := rfl

@[simp, grind =]
theorem piProduct.normalProj_apply {ι : Type u} (M : ι → VNObject.{u}) (i : ι)
    (x : (piProduct M).alg) : piProduct.normalProj M i x = piProduct.proj M i x := rfl

/-- Precomposition `k ↦ k ∘ f` on `ℓ^∞` algebras as a unital `⋆`-algebra homomorphism. -/
@[expose]
noncomputable def ellInftyStarAlgHom {X Y : Type u} (f : X → Y) :
    (ellInftyVN Y).alg →⋆ₐ[ℂ] (ellInftyVN X).alg :=
  let hom : (piProduct (fun _ : Y ↦ complexVN.{u})).alg →⋆ₐ[ℂ]
      (piProduct (fun _ : X ↦ complexVN.{u})).alg :=
    { toFun := fun k ↦
        piProduct.mk (fun _ : X ↦ complexVN.{u})
          (fun x ↦ piProduct.proj (fun _ : Y ↦ complexVN.{u}) (f x) k)
          (norm_nonneg (k.1 : (piProduct (fun _ : Y ↦ complexVN.{u})).H →L[ℂ]
            (piProduct (fun _ : Y ↦ complexVN.{u})).H))
          (fun x ↦ piProduct.norm_proj_le (fun _ : Y ↦ complexVN.{u}) k (f x))
      map_one' := piProduct.ext_proj _ fun x ↦ by
        rw [piProduct.proj_mk, piProduct.proj_one, piProduct.proj_one]
      map_mul' := fun k₁ k₂ ↦ piProduct.ext_proj _ fun x ↦ by
        rw [piProduct.proj_mk, piProduct.proj_mul, piProduct.proj_mul, piProduct.proj_mk,
          piProduct.proj_mk]
      map_zero' := piProduct.ext_proj _ fun x ↦ by
        rw [piProduct.proj_mk, piProduct.proj_zero, piProduct.proj_zero]
      map_add' := fun k₁ k₂ ↦ piProduct.ext_proj _ fun x ↦ by
        rw [piProduct.proj_mk, piProduct.proj_add, piProduct.proj_add, piProduct.proj_mk,
          piProduct.proj_mk]
      commutes' := fun c ↦ piProduct.ext_proj _ fun x ↦ by
        rw [piProduct.proj_mk, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          piProduct.proj_smul, piProduct.proj_smul, piProduct.proj_one, piProduct.proj_one]
      map_star' := fun k ↦ piProduct.ext_proj _ fun x ↦ by
        rw [piProduct.proj_mk, piProduct.proj_star, piProduct.proj_star, piProduct.proj_mk] }
  hom

theorem ellInftyStarAlgHom_def {X Y : Type u} (f : X → Y) (k : (ellInftyVN Y).alg) :
    ellInftyStarAlgHom f k =
      piProduct.mk (fun _ : X ↦ complexVN.{u})
        (fun x ↦ piProduct.proj (fun _ : Y ↦ complexVN.{u}) (f x) k)
        (norm_nonneg (k.1 : (ellInftyVN Y).H →L[ℂ] (ellInftyVN Y).H))
        (fun x ↦ piProduct.norm_proj_le (fun _ : Y ↦ complexVN.{u}) k (f x)) := rfl

@[simp, grind =]
theorem proj_ellInftyStarAlgHom_apply {X Y : Type u} (f : X → Y) (k : (ellInftyVN Y).alg)
    (x : X) :
    piProduct.proj (fun _ : X ↦ complexVN.{u}) x (ellInftyStarAlgHom f k) =
      piProduct.proj (fun _ : Y ↦ complexVN.{u}) (f x) k :=
  piProduct.proj_mk _ _ _ _ x

/-- Precomposition `k ↦ k ∘ f` induces a normal unital `⋆`-algebra homomorphism
`ellInftyVN Y → ellInftyVN X`. -/
@[expose]
noncomputable def ellInftyMap {X Y : Type u} (f : X → Y) :
    NormalStarAlgHom (ellInftyVN Y) (ellInftyVN X) where
  toStarAlgHom := ellInftyStarAlgHom f
  normal' D hne hdir u hu := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact starAlgHom_mono (ellInftyStarAlgHom f) (hu.1 hd)
    · rw [unitInterval.le_iff_val]
      refine (piProduct.le_iff_proj (fun _ : X ↦ complexVN.{u})).mpr fun x ↦ ?_
      have hproj_lub :=
        (piProduct.normalProj (fun _ : Y ↦ complexVN.{u}) (f x)).scottContinuous_toUnitInterval
          hne hdir hu
      have hb_x :
          (piProduct.normalProj (fun _ : Y ↦ complexVN.{u}) (f x)).toUnitIntervalHom u ≤
            (piProduct.normalProj (fun _ : X ↦ complexVN.{u}) x).toUnitIntervalHom b := by
        refine hproj_lub.2 ?_
        rintro _ ⟨d, hd, rfl⟩
        have hdb := starAlgHom_mono (piProduct.proj (fun _ : X ↦ complexVN.{u}) x)
          (hb ⟨d, hd, rfl⟩)
        change piProduct.proj (fun _ : X ↦ complexVN.{u}) x (ellInftyStarAlgHom f d.val) ≤
          piProduct.proj (fun _ : X ↦ complexVN.{u}) x b.val at hdb
        exact (proj_ellInftyStarAlgHom_apply f d.val x).symm.trans_le hdb
      exact (proj_ellInftyStarAlgHom_apply f u.val x).trans_le hb_x

theorem ellInftyMap_def {X Y : Type u} (f : X → Y) :
    (ellInftyMap f).toStarAlgHom = ellInftyStarAlgHom f := rfl

@[simp, grind =]
theorem proj_ellInftyMap_apply {X Y : Type u} (f : X → Y) (k : (ellInftyVN Y).alg) (x : X) :
    piProduct.proj (fun _ : X ↦ complexVN.{u}) x (ellInftyMap f k) =
      piProduct.proj (fun _ : Y ↦ complexVN.{u}) (f x) k :=
  piProduct.proj_mk _ _ _ _ x

@[simp, grind =]
theorem ellInftyMap_id (X : Type u) :
    ellInftyMap (_root_.id : X → X) = NormalStarAlgHom.id (ellInftyVN X) := by
  apply NormalStarAlgHom.ext
  intro k
  apply piProduct.ext_proj
  intro x
  exact (proj_ellInftyMap_apply _ k x).trans (NormalStarAlgHom.id_apply _ k ▸ rfl)

@[simp, grind =]
theorem ellInftyMap_comp {X Y Z : Type u} (g : Y → Z) (f : X → Y) :
    ellInftyMap (g ∘ f) = (ellInftyMap f).comp (ellInftyMap g) := by
  apply NormalStarAlgHom.ext
  intro k
  apply piProduct.ext_proj
  intro x
  exact (proj_ellInftyMap_apply (g ∘ f) k x).trans
    ((proj_ellInftyMap_apply g k (f x)).symm.trans
      (proj_ellInftyMap_apply f (ellInftyMap g k) x).symm)

end NormalStarAlgHom

/-! ### 4. Categories `WStarNCPSU`, `WStarStarHom`, `HANCPSU`, `HAStarHom`, `QuantumCat`,
  `QuantumStarCat` -/

section Categories

/-- Objects of the category `WStarNCPSU` ($\mathbf{vN}$) of concrete von Neumann algebras and
normal, subunital, completely positive maps. -/
@[ext]
structure WStarNCPSU : Type (u + 1) where
  /-- Bundle a `VNObject` as an object of `WStarNCPSU`. -/
  of ::
  /-- Underlying concrete von Neumann algebra. -/
  toVNObject : VNObject.{u}

noncomputable instance : Category.{u} WStarNCPSU.{u} where
  Hom M N := NCPSUMap M.toVNObject N.toVNObject
  id M := NCPSUMap.id M.toVNObject
  comp f g := g.comp f

@[simp]
theorem WStarNCPSU.id_def (M : WStarNCPSU.{u}) :
    (𝟙 M : M ⟶ M) = NCPSUMap.id M.toVNObject := rfl

@[simp]
theorem WStarNCPSU.comp_def {M N P : WStarNCPSU.{u}} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g) = g.comp f := rfl

/-- Objects of the category `WStarStarHom` ($\mathbf{vN}_*$) of concrete von Neumann algebras and
normal unital `⋆`-algebra homomorphisms. -/
@[ext]
structure WStarStarHom : Type (u + 1) where
  /-- Bundle a `VNObject` as an object of `WStarStarHom`. -/
  of ::
  /-- Underlying concrete von Neumann algebra. -/
  toVNObject : VNObject.{u}

noncomputable instance : Category.{u} WStarStarHom.{u} where
  Hom M N := NormalStarAlgHom M.toVNObject N.toVNObject
  id M := NormalStarAlgHom.id M.toVNObject
  comp f g := g.comp f

@[simp]
theorem WStarStarHom.id_def (M : WStarStarHom.{u}) :
    (𝟙 M : M ⟶ M) = NormalStarAlgHom.id M.toVNObject := rfl

@[simp]
theorem WStarStarHom.comp_def {M N P : WStarStarHom.{u}} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g) = g.comp f := rfl

/-- Objects of the category `HANCPSU` ($\mathbf{HA}$) of hereditarily atomic von Neumann algebras
and normal, subunital, completely positive maps. -/
@[ext]
structure HANCPSU : Type (u + 1) where
  /-- Bundle an `HAObject` as an object of `HANCPSU`. -/
  of ::
  /-- Underlying hereditarily atomic von Neumann algebra. -/
  toHAObject : HAObject.{u}

noncomputable instance : Category.{u} HANCPSU.{u} where
  Hom A B := NCPSUMap A.toHAObject.toVNObject B.toHAObject.toVNObject
  id A := NCPSUMap.id A.toHAObject.toVNObject
  comp f g := g.comp f

@[simp]
theorem HANCPSU.id_def (A : HANCPSU.{u}) :
    (𝟙 A : A ⟶ A) = NCPSUMap.id A.toHAObject.toVNObject := rfl

@[simp]
theorem HANCPSU.comp_def {A B C : HANCPSU.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g) = g.comp f := rfl

/-- Objects of the category `HAStarHom` ($\mathbf{HA}_*$) of hereditarily atomic von Neumann
algebras and normal unital `⋆`-algebra homomorphisms. -/
@[ext]
structure HAStarHom : Type (u + 1) where
  /-- Bundle an `HAObject` as an object of `HAStarHom`. -/
  of ::
  /-- Underlying hereditarily atomic von Neumann algebra. -/
  toHAObject : HAObject.{u}

noncomputable instance : Category.{u} HAStarHom.{u} where
  Hom A B := NormalStarAlgHom A.toHAObject.toVNObject B.toHAObject.toVNObject
  id A := NormalStarAlgHom.id A.toHAObject.toVNObject
  comp f g := g.comp f

@[simp]
theorem HAStarHom.id_def (A : HAStarHom.{u}) :
    (𝟙 A : A ⟶ A) = NormalStarAlgHom.id A.toHAObject.toVNObject := rfl

@[simp]
theorem HAStarHom.comp_def {A B C : HAStarHom.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g) = g.comp f := rfl

/-- Formal dual category $\mathbf{Q} := \mathbf{HA}^{\mathrm{op}}$ of quantum sets and quantum
channels (normal subunital CP maps in the Heisenberg picture). -/
abbrev QuantumCat := HANCPSU.{u}ᵒᵖ

/-- Formal dual category $\mathbf{Q}_* := \mathbf{HA}_*^{\mathrm{op}}$ of quantum sets and
deterministic quantum maps (normal unital `⋆`-homomorphisms in the Heisenberg picture). -/
abbrev QuantumStarCat := HAStarHom.{u}ᵒᵖ

/-- Faithful inclusion functor `WStarStarHom ⥤ WStarNCPSU`. -/
@[expose]
noncomputable def wStarStarHomToNCPSU : WStarStarHom.{u} ⥤ WStarNCPSU.{u} where
  obj M := WStarNCPSU.of M.toVNObject
  map f := f.toNCPSUMap
  map_id M := NormalStarAlgHom.toNCPSUMap_id M.toVNObject
  map_comp f g := NormalStarAlgHom.toNCPSUMap_comp g f

@[simp]
theorem wStarStarHomToNCPSU_obj (M : WStarStarHom.{u}) :
    wStarStarHomToNCPSU.obj M = WStarNCPSU.of M.toVNObject := rfl

@[simp]
theorem wStarStarHomToNCPSU_map {M N : WStarStarHom.{u}} (f : M ⟶ N) :
    wStarStarHomToNCPSU.map f = f.toNCPSUMap := rfl

instance wStarStarHomToNCPSU_faithful : wStarStarHomToNCPSU.{u}.Faithful where
  map_injective h := NormalStarAlgHom.toNCPSUMap_injective h

/-- Faithful inclusion functor `HAStarHom ⥤ HANCPSU`. -/
@[expose]
noncomputable def haStarHomToNCPSU : HAStarHom.{u} ⥤ HANCPSU.{u} where
  obj A := HANCPSU.of A.toHAObject
  map f := f.toNCPSUMap
  map_id A := NormalStarAlgHom.toNCPSUMap_id A.toHAObject.toVNObject
  map_comp f g := NormalStarAlgHom.toNCPSUMap_comp g f

@[simp]
theorem haStarHomToNCPSU_obj (A : HAStarHom.{u}) :
    haStarHomToNCPSU.obj A = HANCPSU.of A.toHAObject := rfl

@[simp]
theorem haStarHomToNCPSU_map {A B : HAStarHom.{u}} (f : A ⟶ B) :
    haStarHomToNCPSU.map f = f.toNCPSUMap := rfl

instance haStarHomToNCPSU_faithful : haStarHomToNCPSU.{u}.Faithful where
  map_injective h := NormalStarAlgHom.toNCPSUMap_injective h

/-- Faithful inclusion functor `QuantumStarCat ⥤ QuantumCat` induced by `haStarHomToNCPSU.op`. -/
@[expose]
noncomputable def quantumStarToQuantum : QuantumStarCat.{u} ⥤ QuantumCat.{u} :=
  haStarHomToNCPSU.{u}.op

@[simp]
theorem quantumStarToQuantum_obj (A : QuantumStarCat.{u}) :
    quantumStarToQuantum.obj A = Opposite.op (HANCPSU.of A.unop.toHAObject) := rfl

@[simp]
theorem quantumStarToQuantum_map {A B : QuantumStarCat.{u}} (f : A ⟶ B) :
    quantumStarToQuantum.map f = Quiver.Hom.op f.unop.toNCPSUMap := rfl

instance quantumStarToQuantum_faithful : quantumStarToQuantum.{u}.Faithful where
  map_injective h :=
    Quiver.Hom.unop_inj (NormalStarAlgHom.toNCPSUMap_injective (congrArg Quiver.Hom.unop h))

/-- Forgetful inclusion functor `HANCPSU ⥤ WStarNCPSU`. -/
@[expose]
noncomputable def haNCPSUToWStar : HANCPSU.{u} ⥤ WStarNCPSU.{u} where
  obj A := WStarNCPSU.of A.toHAObject.toVNObject
  map f := f

@[simp]
theorem haNCPSUToWStar_obj (A : HANCPSU.{u}) :
    haNCPSUToWStar.obj A = WStarNCPSU.of A.toHAObject.toVNObject := rfl

@[simp]
theorem haNCPSUToWStar_map {A B : HANCPSU.{u}} (f : A ⟶ B) :
    haNCPSUToWStar.map f = f := rfl

/-- Forgetful inclusion functor `HAStarHom ⥤ WStarStarHom`. -/
@[expose]
noncomputable def haStarHomToWStar : HAStarHom.{u} ⥤ WStarStarHom.{u} where
  obj A := WStarStarHom.of A.toHAObject.toVNObject
  map f := f

@[simp]
theorem haStarHomToWStar_obj (A : HAStarHom.{u}) :
    haStarHomToWStar.obj A = WStarStarHom.of A.toHAObject.toVNObject := rfl

@[simp]
theorem haStarHomToWStar_map {A B : HAStarHom.{u}} (f : A ⟶ B) :
    haStarHomToWStar.map f = f := rfl

/-- Contravariant functor `Type u ⥤ QuantumStarCat.{u}` sending `X` to `ℓ^∞(X)` and `f : X → Y`
to the opposite of precomposition `ellInftyMap f`. -/
@[expose]
noncomputable def ellInftyFunctor : Type u ⥤ QuantumStarCat.{u} where
  obj X := Opposite.op (HAStarHom.of (HAObject.ellInftyHA X))
  map f := Quiver.Hom.op (ellInftyMap (⇑f))
  map_id X := congrArg Quiver.Hom.op (ellInftyMap_id X)
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    exact ellInftyMap_comp (⇑g) (⇑f)

@[simp]
theorem ellInftyFunctor_obj (X : Type u) :
    ellInftyFunctor.obj X = Opposite.op (HAStarHom.of (HAObject.ellInftyHA X)) := rfl

@[simp]
theorem ellInftyFunctor_map {X Y : Type u} (f : X ⟶ Y) :
    ellInftyFunctor.map f = Quiver.Hom.op (ellInftyMap (⇑f)) := rfl

end Categories

/-! ### 5. Non-Degeneracy and Strict Separation Witnesses -/

section Witnesses

private lemma one_ne_zero_complexVN : (1 : complexVN.{u}.alg) ≠ 0 := by
  intro h
  have h1 := congrArg complexVNEquiv.{u}.symm h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

private lemma one_ne_zero_qbitVN : (1 : qbitVN.{u}.alg) ≠ 0 := by
  intro h
  rw [qbitVN_def] at h
  have h1 := congrArg (matrixVNEquiv.{u} 2).symm h
  rw [map_one, map_zero] at h1
  exact one_ne_zero h1

/-- Positive non-degeneracy witness: `0 < id` on `complexVN` and `0 ≠ id` on `qbitVN`. -/
theorem witness_ncpsu_positive :
    (0 : NCPSUMap complexVN.{u} complexVN.{u}) < NCPSUMap.id complexVN.{u} ∧
      NCPSUMap.zero qbitVN.{u} qbitVN.{u} ≠ NCPSUMap.id qbitVN.{u} := by
  refine ⟨lt_of_le_of_ne bot_le ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun φ : NCPSUMap complexVN.{u} complexVN.{u} ↦ φ 1) h
    simp only [NCPSUMap.zero_eq_zero, NCPSUMap.zero_apply, NCPSUMap.id_apply] at h1
    exact one_ne_zero_complexVN h1.symm
  · intro h
    have h1 := congrArg (fun φ : NCPSUMap qbitVN.{u} qbitVN.{u} ↦ φ 1) h
    simp only [NCPSUMap.zero_apply, NCPSUMap.id_apply] at h1
    exact one_ne_zero_qbitVN h1.symm

/-- Multiplication by `2` on `complexVN` as a completely positive map. -/
@[expose]
noncomputable def doubleComplexCP : complexVN.{u}.alg →CP complexVN.{u}.alg where
  toLinearMap := (2 : ℂ) • (CompletelyPositiveMap.id complexVN.{u}.alg).toLinearMap
  map_cstarMatrix_nonneg' := by
    exact real_smul_map_cstarMatrix_nonneg 2 zero_le_two
      (CompletelyPositiveMap.id complexVN.{u}.alg)

theorem doubleComplexCP_def :
    doubleComplexCP.{u}.toLinearMap =
      (2 : ℂ) • (CompletelyPositiveMap.id complexVN.{u}.alg).toLinearMap := rfl

@[simp, grind =]
theorem doubleComplexCP_apply (x : complexVN.{u}.alg) :
    doubleComplexCP.{u} x = (2 : ℂ) • x := rfl

/-- Negative separation witness 1: `doubleComplexCP` is completely positive on `complexVN` but fails
subunitality (`2 • 1 ≰ 1`). -/
theorem not_subunital_doubleComplexCP : ¬ (doubleComplexCP.{u} 1 ≤ 1) := by
  intro hle
  have h1 : complexVNEquiv.{u}.symm (doubleComplexCP.{u} 1) ≤ complexVNEquiv.{u}.symm 1 :=
    OrderHomClass.mono complexVNEquiv.{u}.symm hle
  simp only [doubleComplexCP_apply, map_smul, map_one, smul_eq_mul, mul_one] at h1
  norm_num at h1

/-- Negative separation witness 2: `NCPSUMap.zero` on `complexVN` is NCPSU but is not unital,
hence does not lie in the image of `NormalStarAlgHom.toNCPSUMap`. -/
theorem not_unital_zero_complexVN :
    (NCPSUMap.zero complexVN.{u} complexVN.{u}) 1 ≠ 1 ∧
      ¬ ∃ f : NormalStarAlgHom complexVN.{u} complexVN.{u},
        f.toNCPSUMap = NCPSUMap.zero complexVN.{u} complexVN.{u} := by
  refine ⟨?_, ?_⟩
  · rw [NCPSUMap.zero_apply]
    exact one_ne_zero_complexVN.symm
  · rintro ⟨f, hf⟩
    have h1 := congrArg (fun φ : NCPSUMap complexVN.{u} complexVN.{u} ↦ φ 1) hf
    simp only [NormalStarAlgHom.toNCPSUMap_apply, map_one, NCPSUMap.zero_apply] at h1
    exact one_ne_zero_complexVN h1

end Witnesses

end VonNeumannAlgebra
