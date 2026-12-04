/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.Analytification.ProjectiveSpace
public import PaperLib.AlgebraicGeometry.Arakelov.ArithmeticNakaiAmpleness
public import PaperLib.AlgebraicGeometry.Arithmetic.SuccessiveMinimaNakai.CycleHeight
public import PaperLib.AlgebraicGeometry.Picard.Basic
public import PaperLib.Topology.ComplexProjectiveSpace.FubiniStudy.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra

/-!
# Zhang's Arithmetic Nakai–Moishezon Criterion and `ℙ¹_ℤ` Fubini–Study Realization

This module bridges `normalizedArithHeight` directly to Zhang's arithmetic Nakai–Moishezon
criterion (`PaperLib.AlgebraicGeometry.Arakelov.ArithmeticNakaiAmpleness`), constructs the canonical
twisting sheaves `projectiveSpaceTwist R n m` (`𝒪_{ℙⁿ_R}(m)`) on `projectiveSpace R n`, proves
ampleness (`m > 0`) and global generation (`m ≥ 0`), realizes degree-`m` homogeneous polynomials and
monomials `Z₀^{m-k} Z₁^k` as global sections, defines the `ε`-scaled Fubini–Study supremum norms
`fubiniStudySupNorm m ε P hP`, and proves both small-section generation on `ℙ¹_ℤ` for every
`ε > 0` and its sharp boundary failure at `ε = 0`.

## Main definitions

- `PaperLib.AlgebraicGeometry.SuccessiveMinima.projectiveSpaceTwist`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.mvPolynomialToTwistSection`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.coordMonomialSection`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.fubiniStudyEvalNorm`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.fubiniStudyAnalytificationNorm`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.fubiniStudySupNorm`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.projPointOneZero`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.projPointZeroOne`

## Main results

- `zhang_arithmetic_nakai_moishezon_normalized_iff`,
  `isEventuallySmallGenerated_of_forall_normalizedArithHeight_pos`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.isAmple_projectiveSpaceTwist`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.isGloballyGenerated_projectiveSpaceTwist`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.iSup_nonvanishingLocus_coordMonomialSection`
- `PaperLib.AlgebraicGeometry.SuccessiveMinima.arithmeticNakai_pos_for_p1`,
  `PaperLib.AlgebraicGeometry.SuccessiveMinima.arithmeticNakai_zero_obstruction_for_p1`

## References

* S. Zhang, *Positive line bundles on arithmetic varieties*, J. Amer. Math. Soc. **8** (1995),
  187--221.
* J.-B. Bost, H. Gillet, and C. Soulé, *Heights of projective varieties and positive Green forms*,
  J. Amer. Math. Soc. **7** (1994), 903--1027.
* A. Moriwaki, *Arakelov Geometry*, Transl. Math. Monogr. **244**, Amer. Math. Soc., 2014.
-/

public noncomputable section

open CategoryTheory Filter MeasureTheory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Arakelov
open scoped Topology

attribute [local instance] MvPolynomial.gradedAlgebra

local notation3 "botHomIdeal" K:arg n:arg =>
  (⊥ : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K))

universe u

namespace PaperLib.AlgebraicGeometry.SuccessiveMinima

/-! ### Part 1: Normalized-Height Arithmetic Nakai–Moishezon Bridge -/

section NormalizedHeightNakaiBridge

/-- **Zhang's Arithmetic Nakai–Moishezon Criterion in Normalized-Height Form**: under positive
geometric degree, relative Hilbert–Samuel asymptotics, Cartier-divisor devisage, and horizontal
divisor Bézout bounds, `0 < normalizedArithHeight subDim arithTopSelf geomDeg Y L` for every
horizontal integral subvariety `Y : Sub` if and only if `Λ topSub` is eventually generated over `ℤ`
by sections of norm `< 1`. -/
theorem zhang_arithmetic_nakai_moishezon_normalized_iff
    {Sub R : Type*} (topSub : Sub) (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    (L : R)
    {E : Sub → ℕ → Type*} [∀ Y m, NormedAddCommGroup (E Y m)]
    [∀ Y m, NormedSpace ℝ (E Y m)] [∀ Y m, FiniteDimensional ℝ (E Y m)]
    [∀ Y m, MeasurableSpace (E Y m)] [∀ Y m, BorelSpace (E Y m)]
    (μ : ∀ Y m, Measure (E Y m)) [∀ Y m, (μ Y m).IsAddHaarMeasure]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) [∀ Y m, DiscreteTopology (Λ Y m)]
    [∀ Y m, IsZLattice ℝ (Λ Y m)] (resMap : ∀ Y m, E topSub m →ₗ[ℤ] E Y m)
    (hdeg_pos : ∀ Y : Sub, 0 < geomDeg Y L)
    (hres_norm : ∀ Y m, ∀ s ∈ Λ topSub m, ‖resMap Y m s‖ ≤ ‖s‖)
    (hbezout : IsHorizontalDivisorBezout topSub (fun Y ↦ subDim Y + 1)
      (fun Y ↦ geomDeg Y L) (fun Y ↦ arithTopSelf Y L) Λ resMap)
    (hrk_lim : ∀ Y : Sub, Tendsto
      (fun m : ℕ ↦ ((subDim Y).factorial : ℝ) * (latticeRank (E Y m) : ℝ) /
        (m : ℝ) ^ (subDim Y)) atTop (𝓝 (geomDeg Y L)))
    (hGS : ∀ Y : Sub, IsArithmeticHilbertSamuel (subDim Y) (arithTopSelf Y L)
      (fun m ↦ minkowskiEulerChar (Λ Y m) (μ Y m)))
    (hdevisage : IsCartierDivisorDevisage (fun Y ↦ subDim Y + 1) Λ) :
    (∀ Y : Sub, 0 < normalizedArithHeight subDim arithTopSelf geomDeg Y L) ↔
      IsEventuallySmallGenerated (Λ topSub) := by
  have hpos_equiv : (∀ Y : Sub, 0 < normalizedArithHeight subDim arithTopSelf geomDeg Y L) ↔
      (∀ Y : Sub, 0 < arithTopSelf Y L) :=
    forall_congr' fun Y ↦ normalizedArithHeight_pos_iff subDim arithTopSelf geomDeg (hdeg_pos Y)
  refine hpos_equiv.trans (zhang_arithmetic_nakai_moishezon_iff topSub (fun Y ↦ subDim Y + 1)
    (fun Y ↦ geomDeg Y L) (fun Y ↦ arithTopSelf Y L)
    μ Λ resMap (fun Y ↦ Nat.succ_pos (subDim Y)) hdeg_pos hres_norm hbezout ?_ ?_ hdevisage)
  · intro Y
    simpa [Nat.add_sub_cancel] using hrk_lim Y
  · intro Y
    simpa [Nat.add_sub_cancel] using hGS Y

/-- **Sufficient Condition for Eventual Small-Section Generation**: strict positivity
`0 < normalizedArithHeight subDim arithTopSelf geomDeg Y L` on every horizontal integral
subvariety `Y` implies eventual generation of `Λ topSub` by sections of norm `< 1`. -/
theorem isEventuallySmallGenerated_of_forall_normalizedArithHeight_pos
    {Sub R : Type*} (topSub : Sub) (subDim : Sub → ℕ) (arithTopSelf geomDeg : Sub → R → ℝ)
    (L : R)
    {E : Sub → ℕ → Type*} [∀ Y m, NormedAddCommGroup (E Y m)]
    [∀ Y m, NormedSpace ℝ (E Y m)] [∀ Y m, FiniteDimensional ℝ (E Y m)]
    [∀ Y m, MeasurableSpace (E Y m)] [∀ Y m, BorelSpace (E Y m)]
    (μ : ∀ Y m, Measure (E Y m)) [∀ Y m, (μ Y m).IsAddHaarMeasure]
    (Λ : ∀ Y m, Submodule ℤ (E Y m)) [∀ Y m, DiscreteTopology (Λ Y m)]
    [∀ Y m, IsZLattice ℝ (Λ Y m)]
    (hdeg_pos : ∀ Y : Sub, 0 < geomDeg Y L)
    (hrk_lim : ∀ Y : Sub, Tendsto
      (fun m : ℕ ↦ ((subDim Y).factorial : ℝ) * (latticeRank (E Y m) : ℝ) /
        (m : ℝ) ^ (subDim Y)) atTop (𝓝 (geomDeg Y L)))
    (hGS : ∀ Y : Sub, IsArithmeticHilbertSamuel (subDim Y) (arithTopSelf Y L)
      (fun m ↦ minkowskiEulerChar (Λ Y m) (μ Y m)))
    (hdevisage : IsCartierDivisorDevisage (fun Y ↦ subDim Y + 1) Λ)
    (hpos : ∀ Y : Sub, 0 < normalizedArithHeight subDim arithTopSelf geomDeg Y L) :
    IsEventuallySmallGenerated (Λ topSub) := by
  have hpos_top : ∀ Y : Sub, 0 < arithTopSelf Y L := fun Y ↦
    (normalizedArithHeight_pos_iff subDim arithTopSelf geomDeg (hdeg_pos Y)).mp (hpos Y)
  refine isEventuallySmallGenerated_of_forall_heightArith_pos topSub (fun Y ↦ subDim Y + 1)
    (fun Y ↦ geomDeg Y L) (fun Y ↦ arithTopSelf Y L)
    μ Λ (fun Y ↦ Nat.succ_pos (subDim Y)) hdeg_pos ?_ ?_ hdevisage hpos_top
  · intro Y
    simpa [Nat.add_sub_cancel] using hrk_lim Y
  · intro Y
    simpa [Nat.add_sub_cancel] using hGS Y

end NormalizedHeightNakaiBridge

/-! ### Part 2: Twisting Sheaves and Monomial Global Sections on `ℙⁿ_R` -/

section MonomialSectionsP1

private def pCoordGen (R : Type u) [CommRing R] (n : ℕ) (i : ULift.{u} (Fin (n + 1))) :
    MvPolynomial (Fin (n + 1)) R ⧸ (botHomIdeal R n).toIdeal :=
  Ideal.Quotient.mk (botHomIdeal R n).toIdeal (MvPolynomial.X i.down)

private lemma pCoordGen_mem (R : Type u) [CommRing R] (n : ℕ) (i : ULift.{u} (Fin (n + 1))) :
    pCoordGen R n i ∈ (botHomIdeal R n).quotientGrading 1 :=
  (botHomIdeal R n).mk_X_mem_quotientGrading i.down

private lemma iSup_pCoordGen (R : Type u) [CommRing R] (n : ℕ) :
    ⨆ i : ULift.{u} (Fin (n + 1)),
      Proj.basicOpen (botHomIdeal R n).quotientGrading (pCoordGen R n i) = ⊤ := by
  change _ = (⊤ : (projectiveSpace R n).Opens)
  rw [← iSup_projectiveSpaceBasicOpen R n]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun i ↦ ?_)
  · exact le_iSup (projectiveSpaceBasicOpen R n) i.down
  · exact le_iSup
      (fun j : ULift.{u} (Fin (n + 1)) ↦
        Proj.basicOpen (botHomIdeal R n).quotientGrading (pCoordGen R n j))
      ⟨i⟩

/-- Invertibility of the twisting sheaf `Proj.twistingSheaf (botHomIdeal R n).quotientGrading m`
on `projectiveSpace R n`. -/
theorem isInvertible_projectiveSpaceTwistingSheaf (R : Type u) [CommRing R] (n : ℕ) (m : ℤ) :
    TauCeti.SheafOfModules.IsInvertible (R := (projectiveSpace R n).ringCatSheaf)
      (Proj.twistingSheaf (botHomIdeal R n).quotientGrading m) :=
  Proj.isInvertible_twistingSheaf_of_iSup_eq_top (pCoordGen R n) (pCoordGen_mem R n)
    (iSup_pCoordGen R n) m

/-- The canonical `m`-th twisting invertible sheaf `𝒪_{ℙⁿ_R}(m)` on `projectiveSpace R n`. -/
@[expose]
def projectiveSpaceTwist (R : Type u) [CommRing R] (n : ℕ) (m : ℤ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf (projectiveSpace R n) :=
  ⟨Proj.twistingSheaf (botHomIdeal R n).quotientGrading m,
    isInvertible_projectiveSpaceTwistingSheaf R n m⟩

/-- Projective `n`-space `projectiveSpace R n` is compact over any commutative ring `R`. -/
theorem compactSpace_projectiveSpace (R : Type u) [CommRing R] (n : ℕ) :
    CompactSpace (projectiveSpace R n) := by
  let e := projSymmetricAlgebraIsoProjectiveSpace (Pi.basisFun R (Fin (n + 1)))
  have : CompactSpace (Proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin (n + 1) → R))) :=
    inferInstance
  exact (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)).compactSpace

/-- Ampleness of `𝒪_{ℙⁿ_R}(m)` for every `m > 0` over any commutative ring `R`. -/
theorem isAmple_projectiveSpaceTwist (R : Type u) [CommRing R] (n : ℕ) {m : ℕ} (hm : 0 < m) :
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk (projectiveSpaceTwist R n m)).IsAmple := by
  have : CompactSpace (Proj (botHomIdeal R n).quotientGrading) :=
    compactSpace_projectiveSpace R n
  exact Proj.isAmple_twistingSheaf (pCoordGen R n) (pCoordGen_mem R n) (iSup_pCoordGen R n) hm

/-- Global generation of `𝒪_{ℙⁿ_R}(m)` for every `m : ℕ` over any commutative ring `R`. -/
theorem isGloballyGenerated_projectiveSpaceTwist (R : Type u) [CommRing R] (n m : ℕ) :
    (projectiveSpaceTwist R n m).IsGloballyGenerated :=
  Proj.isGloballyGenerated_twistingSheaf (pCoordGen R n) (pCoordGen_mem R n)
    (iSup_pCoordGen R n) m

/-- Realization of any degree-`m` homogeneous polynomial `P ∈ MvPolynomial (Fin (n + 1)) R` as a
global section of `𝒪_{ℙⁿ_R}(m)` on `projectiveSpace R n`. -/
def mvPolynomialToTwistSection (R : Type u) [CommRing R] (n m : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (hP : P.IsHomogeneous m) :
    Γ((projectiveSpaceTwist R n m).obj, ⊤) :=
  Proj.toTwistingSheaf (botHomIdeal R n).quotientGrading rfl ⊤
    ⟨Ideal.Quotient.mk (botHomIdeal R n).toIdeal P,
      TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
        ((MvPolynomial.mem_homogeneousSubmodule m P).mpr hP)⟩

/-- Exact nonvanishing locus `D₊(P)` of `mvPolynomialToTwistSection R n m P hP` on
`projectiveSpace R n`. -/
@[simp]
theorem nonvanishingLocus_mvPolynomialToTwistSection (R : Type u) [CommRing R] (n m : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (hP : P.IsHomogeneous m) :
    (projectiveSpaceTwist R n m).obj.nonvanishingLocus
        (mvPolynomialToTwistSection R n m P hP) =
      Proj.basicOpen (botHomIdeal R n).quotientGrading
        (Ideal.Quotient.mk (botHomIdeal R n).toIdeal P) :=
  Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf (pCoordGen R n) (pCoordGen_mem R n)
    (iSup_pCoordGen R n) m _

/-- Homogeneity of the binary degree-`m` monomial `X₀^{m - k} X₁^k`. -/
theorem isHomogeneous_p1Monomial (m : ℕ) (k : Fin (m + 1)) (R : Type*) [CommRing R] :
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (m - k.1) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ k.1).IsHomogeneous m := by
  have hsub : m - k.1 + k.1 = m := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
  have hdeg := ((MvPolynomial.isHomogeneous_X R (0 : Fin 2)).pow (m - k.1)).mul
    ((MvPolynomial.isHomogeneous_X R (1 : Fin 2)).pow k.1)
  simpa [one_mul, mul_one, hsub] using hdeg

/-- Degree-`m` monomial global section `Z₀^{m - k} Z₁^k` of `projectiveSpaceTwist R 1 m` on
`projectiveSpace R 1`. -/
def coordMonomialSection (R : Type u) [CommRing R] (m : ℕ) (k : Fin (m + 1)) :
    Γ((projectiveSpaceTwist R 1 m).obj, ⊤) :=
  mvPolynomialToTwistSection R 1 m
    ((MvPolynomial.X 0 : MvPolynomial (Fin 2) R) ^ (m - k.1) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ k.1)
    (isHomogeneous_p1Monomial m k R)

/-- Nonvanishing locus of `Z₀^m` (`k = 0`) on `projectiveSpace R 1` for `m ≥ 1`. -/
@[simp]
theorem nonvanishingLocus_coordMonomialSection_zero (R : Type u) [CommRing R] {m : ℕ}
    (hm : 0 < m) :
    (projectiveSpaceTwist R 1 m).obj.nonvanishingLocus (coordMonomialSection R m 0) =
      projectiveSpaceBasicOpen R 1 0 := by
  rw [coordMonomialSection, nonvanishingLocus_mvPolynomialToTwistSection]
  simp only [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one, map_pow]
  rw [Proj.basicOpen_pow (botHomIdeal R 1).quotientGrading _ m hm, projectiveSpaceBasicOpen_def]

/-- Nonvanishing locus of `Z₁^m` (`k = m`) on `projectiveSpace R 1` for `m ≥ 1`. -/
@[simp]
theorem nonvanishingLocus_coordMonomialSection_last (R : Type u) [CommRing R] {m : ℕ}
    (hm : 0 < m) :
    (projectiveSpaceTwist R 1 m).obj.nonvanishingLocus
        (coordMonomialSection R m ⟨m, Nat.lt_succ_self m⟩) =
      projectiveSpaceBasicOpen R 1 1 := by
  rw [coordMonomialSection, nonvanishingLocus_mvPolynomialToTwistSection]
  simp only [Nat.sub_self, pow_zero, one_mul, map_pow]
  rw [Proj.basicOpen_pow (botHomIdeal R 1).quotientGrading _ m hm, projectiveSpaceBasicOpen_def]

/-- Nonvanishing locus of any interior monomial `Z₀^{m - k} Z₁^k` (`0 < k < m`) on
`projectiveSpace R 1`. -/
theorem nonvanishingLocus_coordMonomialSection_interior (R : Type u) [CommRing R] {m : ℕ}
    {k : Fin (m + 1)} (hk0 : 0 < k.1) (hkm : k.1 < m) :
    (projectiveSpaceTwist R 1 m).obj.nonvanishingLocus (coordMonomialSection R m k) =
      projectiveSpaceBasicOpen R 1 0 ⊓ projectiveSpaceBasicOpen R 1 1 := by
  rw [coordMonomialSection, nonvanishingLocus_mvPolynomialToTwistSection]
  simp only [map_mul, map_pow]
  rw [Proj.basicOpen_mul (botHomIdeal R 1).quotientGrading,
    Proj.basicOpen_pow (botHomIdeal R 1).quotientGrading _ (m - k.1) (Nat.sub_pos_of_lt hkm),
    Proj.basicOpen_pow (botHomIdeal R 1).quotientGrading _ k.1 hk0,
    projectiveSpaceBasicOpen_def, projectiveSpaceBasicOpen_def]
  rfl

/-- Global generation of `𝒪_{ℙ¹_R}(m)` (`projectiveSpaceTwist R 1 m`) by
`coordMonomialSection R m` (and already by `{Z₀^m, Z₁^m}`) for every `m ≥ 1` over any
commutative ring `R` (including `R = ℤ`). -/
theorem iSup_nonvanishingLocus_coordMonomialSection (R : Type u) [CommRing R] {m : ℕ}
    (hm : 0 < m) :
    (⨆ k : Fin (m + 1),
      (projectiveSpaceTwist R 1 m).obj.nonvanishingLocus (coordMonomialSection R m k)) = ⊤ := by
  rw [eq_top_iff]
  have hcov : projectiveSpaceBasicOpen R 1 0 ⊔ projectiveSpaceBasicOpen R 1 1 = ⊤ := by
    rw [← iSup_projectiveSpaceBasicOpen R 1]
    refine le_antisymm (sup_le ?_ ?_) (iSup_le fun i ↦ ?_)
    · exact le_iSup (projectiveSpaceBasicOpen R 1) 0
    · exact le_iSup (projectiveSpaceBasicOpen R 1) 1
    · fin_cases i
      · exact le_sup_left
      · exact le_sup_right
  have hle : projectiveSpaceBasicOpen R 1 0 ⊔ projectiveSpaceBasicOpen R 1 1 ≤
      ⨆ k : Fin (m + 1),
        (projectiveSpaceTwist R 1 m).obj.nonvanishingLocus (coordMonomialSection R m k) := by
    refine sup_le ?_ ?_
    · rw [← nonvanishingLocus_coordMonomialSection_zero R hm]
      exact le_iSup (fun k ↦ (projectiveSpaceTwist R 1 m).obj.nonvanishingLocus
        (coordMonomialSection R m k)) 0
    · rw [← nonvanishingLocus_coordMonomialSection_last R hm]
      exact le_iSup (fun k ↦ (projectiveSpaceTwist R 1 m).obj.nonvanishingLocus
        (coordMonomialSection R m k)) ⟨m, Nat.lt_succ_self m⟩
  rwa [hcov] at hle

end MonomialSectionsP1

end PaperLib.AlgebraicGeometry.SuccessiveMinima

namespace PaperLib.AlgebraicGeometry.SuccessiveMinima

/-! ### Part 3: Scaled Fubini–Study Norms and `ℙ¹_ℤ` Nakai–Moishezon Sharpness -/

section ScaledFubiniStudyNorm

/-- Continuous `ε`-scaled Fubini–Study pointwise norm `‖P‖_{m,ε}(p) = exp(-m ε) |P(v)|` on
`TauCeti.ComplexProjectiveSpace 1` for any degree-`m` homogeneous polynomial `P` over `ℂ`. -/
def fubiniStudyEvalNorm (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ) (hP : P.IsHomogeneous m)
    (p : TauCeti.ComplexProjectiveSpace 1) : ℝ :=
  TauCeti.ComplexProjectiveSpace.lift 1
    (fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
      Real.exp (- (m : ℝ) * ε) *
        ‖MvPolynomial.aeval (fun i : Fin 2 ↦ (v : EuclideanSpace ℂ (Fin 2)) i) P‖)
    (fun c v ↦ by
      have hsmul : (fun i : Fin 2 ↦
          ((c • v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
            EuclideanSpace ℂ (Fin 2)) i) =
          (c : ℂ) • (fun i : Fin 2 ↦ (v : EuclideanSpace ℂ (Fin 2)) i) := by
        ext i
        simp [TauCeti.Sphere.coe_sphere_smul]
      rw [hsmul, hP.aeval_smul, smul_eq_mul, norm_mul, norm_pow,
        norm_eq_of_mem_sphere c, one_pow, one_mul])
    p

/-- Evaluation of `fubiniStudyEvalNorm` on a unit-sphere representative `mk 1 v`. -/
@[simp]
theorem fubiniStudyEvalNorm_mk (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    fubiniStudyEvalNorm m ε P hP (TauCeti.ComplexProjectiveSpace.mk 1 v) =
      Real.exp (- (m : ℝ) * ε) *
        ‖MvPolynomial.aeval (fun i : Fin 2 ↦ (v : EuclideanSpace ℂ (Fin 2)) i) P‖ :=
  TauCeti.ComplexProjectiveSpace.lift_mk _ _ _ _

/-- Nonnegativity of `fubiniStudyEvalNorm`. -/
theorem fubiniStudyEvalNorm_nonneg (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) (p : TauCeti.ComplexProjectiveSpace 1) :
    0 ≤ fubiniStudyEvalNorm m ε P hP p := by
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [fubiniStudyEvalNorm_mk]
  positivity

private lemma continuous_mvPolynomial_aeval (P : MvPolynomial (Fin 2) ℂ) :
    Continuous (fun z : Fin 2 → ℂ ↦ MvPolynomial.aeval z P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      exact continuous_const
  | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
  | mul_X p j hp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact hp.mul (continuous_apply j)

/-- Continuity of `fubiniStudyEvalNorm m ε P hP` on `TauCeti.ComplexProjectiveSpace 1`. -/
@[continuity, fun_prop]
theorem continuous_fubiniStudyEvalNorm (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) :
    Continuous (fubiniStudyEvalNorm m ε P hP) := by
  rw [(TauCeti.ComplexProjectiveSpace.isOpenQuotientMap_mk 1).isQuotientMap.continuous_iff]
  have heq : (fubiniStudyEvalNorm m ε P hP ∘ TauCeti.ComplexProjectiveSpace.mk 1) =
      fun v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        Real.exp (- (m : ℝ) * ε) *
          ‖MvPolynomial.aeval (fun i : Fin 2 ↦ (v : EuclideanSpace ℂ (Fin 2)) i) P‖ := by
    ext v
    exact fubiniStudyEvalNorm_mk m ε P hP v
  rw [heq]
  have hcoord : Continuous (fun (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (i : Fin 2) ↦
      (v : EuclideanSpace ℂ (Fin 2)) i) :=
    continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℂ) i).comp continuous_subtype_val
  exact continuous_const.mul ((continuous_mvPolynomial_aeval P).comp hcoord).norm

/-- Transport of `fubiniStudyEvalNorm` across `complexProjectiveSpaceAnalytificationHomeomorph 1`
to `(projectiveSpace ℂ 1).Analytification ℂ`. -/
def fubiniStudyAnalytificationNorm (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) (p : (projectiveSpace ℂ 1).Analytification ℂ) : ℝ :=
  fubiniStudyEvalNorm m ε P hP (complexProjectiveSpaceAnalytificationHomeomorph 1 p)

/-- Nonnegativity of `fubiniStudyAnalytificationNorm`. -/
theorem fubiniStudyAnalytificationNorm_nonneg (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) (p : (projectiveSpace ℂ 1).Analytification ℂ) :
    0 ≤ fubiniStudyAnalytificationNorm m ε P hP p :=
  fubiniStudyEvalNorm_nonneg m ε P hP _

/-- Continuity of `fubiniStudyAnalytificationNorm` on `(projectiveSpace ℂ 1).Analytification ℂ`. -/
@[continuity, fun_prop]
theorem continuous_fubiniStudyAnalytificationNorm (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) :
    Continuous (fubiniStudyAnalytificationNorm m ε P hP) :=
  (continuous_fubiniStudyEvalNorm m ε P hP).comp
    (complexProjectiveSpaceAnalytificationHomeomorph 1).continuous

/-- The `ε`-scaled Fubini–Study supremum norm `‖P‖_{m,ε,∞}` on `ℂℙ¹`. -/
def fubiniStudySupNorm (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) : ℝ :=
  sSup (Set.range (fubiniStudyEvalNorm m ε P hP))

/-- Every pointwise value of `fubiniStudyEvalNorm` is bounded above by `fubiniStudySupNorm`. -/
theorem fubiniStudyEvalNorm_le_supNorm (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) (p : TauCeti.ComplexProjectiveSpace 1) :
    fubiniStudyEvalNorm m ε P hP p ≤ fubiniStudySupNorm m ε P hP := by
  have hbdd : BddAbove (Set.range (fubiniStudyEvalNorm m ε P hP)) :=
    (isCompact_range (continuous_fubiniStudyEvalNorm m ε P hP)).bddAbove
  exact le_csSup hbdd ⟨p, rfl⟩

/-- Every pointwise value of `fubiniStudyAnalytificationNorm` is bounded above by
`fubiniStudySupNorm`. -/
theorem fubiniStudyAnalytificationNorm_le_supNorm (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) (p : (projectiveSpace ℂ 1).Analytification ℂ) :
    fubiniStudyAnalytificationNorm m ε P hP p ≤ fubiniStudySupNorm m ε P hP :=
  fubiniStudyEvalNorm_le_supNorm m ε P hP _

/-- Universal upper bound criterion for `fubiniStudySupNorm`. -/
theorem fubiniStudySupNorm_le (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) {C : ℝ}
    (hbound : ∀ p : TauCeti.ComplexProjectiveSpace 1, fubiniStudyEvalNorm m ε P hP p ≤ C) :
    fubiniStudySupNorm m ε P hP ≤ C := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact hbound p

/-- Sphere-coordinate upper bound criterion for `fubiniStudySupNorm`. -/
theorem fubiniStudySupNorm_le_of_sphere (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) {C : ℝ}
    (hbound : ∀ v : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
      Real.exp (- (m : ℝ) * ε) *
        ‖MvPolynomial.aeval (fun i : Fin 2 ↦ (v : EuclideanSpace ℂ (Fin 2)) i) P‖ ≤ C) :
    fubiniStudySupNorm m ε P hP ≤ C := by
  refine fubiniStudySupNorm_le m ε P hP fun p ↦ ?_
  induction p using TauCeti.ComplexProjectiveSpace.inductionOn with | h v => ?_
  rw [fubiniStudyEvalNorm_mk]
  exact hbound v

/-- Nonnegativity of `fubiniStudySupNorm`. -/
theorem fubiniStudySupNorm_nonneg (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) :
    0 ≤ fubiniStudySupNorm m ε P hP :=
  (fubiniStudyEvalNorm_nonneg m ε P hP (TauCeti.ComplexProjectiveSpace.basePoint 1)).trans
    (fubiniStudyEvalNorm_le_supNorm m ε P hP _)

/-- Vanishing of `fubiniStudySupNorm` on the zero polynomial. -/
@[simp]
theorem fubiniStudySupNorm_zero (m : ℕ) (ε : ℝ) :
    fubiniStudySupNorm m ε (0 : MvPolynomial (Fin 2) ℂ) (MvPolynomial.isHomogeneous_zero _ _ m) =
      0 := by
  refine le_antisymm (fubiniStudySupNorm_le_of_sphere m ε 0 _ fun v ↦ ?_)
    (fubiniStudySupNorm_nonneg m ε 0 _)
  simp

private lemma aeval_unitBasis {m : ℕ} (k : Fin 2) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) :
    MvPolynomial.aeval (fun i : Fin 2 ↦ (EuclideanSpace.single k (1 : ℂ)) i) P =
      P.coeff (Finsupp.single k m) := by
  let v : Fin 2 → ℂ := fun i ↦ (EuclideanSpace.single k (1 : ℂ)) i
  have hv_k : v k = 1 := by simp [v]
  have hv_rev : v k.rev = 0 := by
    have hne : k.rev ≠ k := by fin_cases k <;> decide
    simp [v, hne]
  change MvPolynomial.aeval v P = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  rw [Finset.sum_eq_single (Finsupp.single k m)]
  · have hprod : ∏ i : Fin 2, v i ^ (Finsupp.single k m) i = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hi : i = k
      · subst hi; simp [hv_k]
      · simp [hi]
    simp [hprod]
  · intro d hd hne
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hd)
    simp only [Finsupp.weight_apply, smul_eq_mul] at hdeg
    have hd_sum : d k + d k.rev = m := by
      have hsum2 : (∑ i : Fin 2, d i) = d k + d k.rev := by
        fin_cases k <;> simp [Fin.sum_univ_two, add_comm]
      have hsum1 : (d.sum fun i c ↦ c * (1 : Fin 2 → ℕ) i) = ∑ i : Fin 2, d i := by
        rw [Finsupp.sum_fintype d (fun i c ↦ c * (1 : Fin 2 → ℕ) i) (fun _ ↦ by simp)]
        simp
      exact hsum2.symm.trans (hsum1.symm.trans hdeg)
    have hd_rev : d k.rev ≠ 0 := by
      intro h0
      apply hne
      ext i
      have hsum_01 : d 0 + d 1 = m := by
        fin_cases k <;> simpa [Fin.rev, add_comm] using hd_sum
      fin_cases k <;> fin_cases i
      · have h1 : d 1 = 0 := h0
        simp only [Finsupp.single_eq_same]
        change d 0 = m
        omega
      · dsimp only
        rw [Finsupp.single_eq_of_ne (by decide)]
        exact h0
      · dsimp only
        rw [Finsupp.single_eq_of_ne (by decide)]
        exact h0
      · have h0' : d 0 = 0 := h0
        simp only [Finsupp.single_eq_same]
        change d 1 = m
        omega
    have hprod0 : (∏ i : Fin 2, v i ^ d i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k.rev) (by rw [hv_rev, zero_pow hd_rev])
    rw [hprod0, mul_zero]
  · intro hnot
    have hc0 : P.coeff (Finsupp.single k m) = 0 := MvPolynomial.notMem_support_iff.mp hnot
    simp [hc0]

/-- Evaluation of `fubiniStudyEvalNorm` at `[1 : 0]` (`basePoint 1`) isolates
`P.coeff (single 0 m)`. -/
theorem fubiniStudyEvalNorm_basePoint (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) :
    fubiniStudyEvalNorm m ε P hP (TauCeti.ComplexProjectiveSpace.basePoint 1) =
      Real.exp (- (m : ℝ) * ε) * ‖P.coeff (Finsupp.single 0 m)‖ := by
  rw [TauCeti.ComplexProjectiveSpace.basePoint_def, fubiniStudyEvalNorm_mk,
    aeval_unitBasis 0 P hP]

/-- Evaluation of `fubiniStudyEvalNorm` at `[0 : 1]` isolates `P.coeff (single 1 m)`. -/
theorem fubiniStudyEvalNorm_single_one (m : ℕ) (ε : ℝ) (P : MvPolynomial (Fin 2) ℂ)
    (hP : P.IsHomogeneous m) :
    fubiniStudyEvalNorm m ε P hP
        (TauCeti.ComplexProjectiveSpace.mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩) =
      Real.exp (- (m : ℝ) * ε) * ‖P.coeff (Finsupp.single 1 m)‖ := by
  rw [fubiniStudyEvalNorm_mk, aeval_unitBasis 1 P hP]

end ScaledFubiniStudyNorm

section ArithmeticNakaiP1

private def axisEvalHom (k : Fin 2) : MvPolynomial (Fin 2) ℤ →+* Polynomial ℤ :=
  MvPolynomial.eval₂Hom Polynomial.C (Pi.single k Polynomial.X)

private lemma axisEvalHom_coeff (k : Fin 2) (f : MvPolynomial (Fin 2) ℤ) (d : ℕ) :
    (axisEvalHom k f).coeff d = f.coeff (Finsupp.single k d) := by
  rw [axisEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm (e : Fin 2 →₀ ℕ) :
      (Polynomial.C (f.coeff e) *
        ∏ i : Fin 2, Pi.single k (Polynomial.X : Polynomial ℤ) i ^ e i).coeff d =
      if e = Finsupp.single k d then f.coeff (Finsupp.single k d) else 0 := by
    have hprod : (∏ i : Fin 2, Pi.single k (Polynomial.X : Polynomial ℤ) i ^ e i) =
        if e k.rev = 0 then Polynomial.X ^ e k else 0 := by
      have hmul : (∏ i : Fin 2, Pi.single k (Polynomial.X : Polynomial ℤ) i ^ e i) =
          (Polynomial.X ^ e k) * (0 : Polynomial ℤ) ^ e k.rev := by
        fin_cases k
        · simp [Fin.prod_univ_two, Fin.rev]
        · simp [Fin.prod_univ_two, Fin.rev, mul_comm]
      rw [hmul]
      by_cases hr : e k.rev = 0
      · simp [hr]
      · simp [hr, zero_pow hr]
    rw [hprod]
    by_cases hr : e k.rev = 0
    · simp only [hr, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
      by_cases hk : e k = d
      · have heq : e = Finsupp.single k d := by
          ext i
          rcases eq_or_ne i k with rfl | hik
          · rw [Finsupp.single_eq_same]; exact hk
          · have hrev : i = k.rev := by
              fin_cases k <;> fin_cases i <;> simp_all [Fin.rev]
            rw [Finsupp.single_eq_of_ne hik, hrev]
            exact hr
        subst heq
        simp only [Finsupp.single_eq_same, ↓reduceIte]
      · have hne : e ≠ Finsupp.single k d := by
          intro h
          apply hk
          simpa using congrArg (fun g : Fin 2 →₀ ℕ ↦ g k) h
        have hL : (if d = e k then f.coeff e else 0) = 0 := by
          split_ifs with h
          · exact absurd h.symm hk
          · rfl
        have hR : (if e = Finsupp.single k d then f.coeff (Finsupp.single k d) else 0) = 0 := by
          split_ifs with h
          · exact absurd h hne
          · rfl
        exact hL.trans hR.symm
    · have hne : e ≠ Finsupp.single k d := by
        intro h
        apply hr
        have h0 := congrArg (fun g : Fin 2 →₀ ℕ ↦ g k.rev) h
        have hkrev : k.rev ≠ k := by fin_cases k <;> decide
        simpa [Finsupp.single_eq_of_ne hkrev] using h0
      simp only [hr, ↓reduceIte, mul_zero, Polynomial.coeff_zero]
      split_ifs with h2
      · exact absurd h2 hne
      · rfl
  simp only [hterm, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · exact (not_not.mp h).symm

private lemma axisEvalHom_homogeneous {k : Fin 2} {m : ℕ} {P : MvPolynomial (Fin 2) ℤ}
    (hP : P.IsHomogeneous m) (hc : P.coeff (Finsupp.single k m) = 0) :
    axisEvalHom k P = 0 := by
  ext d
  rw [axisEvalHom_coeff, Polynomial.coeff_zero]
  by_cases hdm : d = m
  · subst hdm; exact hc
  · by_contra hne
    have hdeg := hP hne
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.sum_single_index rfl] at hdeg
    exact hdm hdeg

private lemma axisEvalHom_ker_isHomogeneous (k : Fin 2) :
    (RingHom.ker (axisEvalHom k)).IsHomogeneous
      (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) := by
  intro d f hf
  have hcoeff0 : f.coeff (Finsupp.single k d) = 0 := by
    rw [← axisEvalHom_coeff]
    rw [RingHom.mem_ker] at hf
    simp [hf]
  let dec := DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) f
  have hsum : f = ∑ j ∈ dec.support, (dec j : MvPolynomial (Fin 2) ℤ) :=
    (DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule (Fin 2) ℤ) f).symm
  have hdec_coeff : (dec d : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single k d) =
      f.coeff (Finsupp.single k d) := by
    have hcoeff_sum := congrArg (fun p : MvPolynomial (Fin 2) ℤ ↦ p.coeff (Finsupp.single k d))
      hsum
    rw [hcoeff_sum, MvPolynomial.coeff_sum]
    by_cases hds : d ∈ dec.support
    · rw [Finset.sum_eq_single d]
      · intro j _ hjd
        by_contra hne
        have hj_hom : (dec j : MvPolynomial (Fin 2) ℤ).IsHomogeneous j :=
          (MvPolynomial.mem_homogeneousSubmodule j _).mp (dec j).2
        have hdeg := hj_hom hne
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        rw [Finsupp.sum_single_index rfl] at hdeg
        exact hjd hdeg.symm
      · intro hn; exact False.elim (hn hds)
    · have h0 : (dec d : MvPolynomial (Fin 2) ℤ) = 0 := by
        have hdec0 : dec d = 0 := not_not.mp (DFinsupp.mem_support_iff.not.mp hds)
        simp [hdec0]
      have hzero_sum : ∑ j ∈ dec.support,
          (dec j : MvPolynomial (Fin 2) ℤ).coeff (Finsupp.single k d) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        by_contra hne
        have hj_hom : (dec j : MvPolynomial (Fin 2) ℤ).IsHomogeneous j :=
          (MvPolynomial.mem_homogeneousSubmodule j _).mp (dec j).2
        have hdeg := hj_hom hne
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        rw [Finsupp.sum_single_index rfl] at hdeg
        exact hds (hdeg ▸ hj)
      simp [h0, hzero_sum]
  have hd_hom : (dec d : MvPolynomial (Fin 2) ℤ).IsHomogeneous d :=
    (MvPolynomial.mem_homogeneousSubmodule d _).mp (dec d).2
  rw [RingHom.mem_ker]
  exact axisEvalHom_homogeneous hd_hom (hdec_coeff.trans hcoeff0)

private lemma axisEvalHom_X_self (k : Fin 2) : axisEvalHom k (MvPolynomial.X k) = Polynomial.X := by
  simp [axisEvalHom]

private def axisProjIdeal (k : Fin 2) :
    HomogeneousIdeal (botHomIdeal ℤ 1).quotientGrading :=
  { Ideal.comap (RingEquiv.quotientBot (MvPolynomial (Fin 2) ℤ)).toRingHom
        (RingHom.ker (axisEvalHom k)) with
    is_homogeneous' := fun d x hx ↦ by
      classical
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : p ∈ RingHom.ker (axisEvalHom k) := by
        simpa [Ideal.mem_comap, RingEquiv.quotientBot_mk] using hx
      have hcomp := axisEvalHom_ker_isHomogeneous k d hmem
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℤ
      let 𝒬 := (botHomIdeal ℤ 1).quotientGrading
      let dec := DirectSum.decompose 𝒜 p
      have hsum : Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) ℤ)) p =
          ∑ j ∈ dec.support, Ideal.Quotient.mk ⊥ (dec j : MvPolynomial (Fin 2) ℤ) := by
        rw [← map_sum (Ideal.Quotient.mk (⊥ : Ideal (MvPolynomial (Fin 2) ℤ)))]
        congr 1
        exact (DirectSum.sum_support_decompose 𝒜 p).symm
      have hsum_d (s : Finset ℕ) (g : ℕ → DirectSum ℕ (fun j ↦ 𝒬 j)) :
          ((∑ j ∈ s, g j) d :
            MvPolynomial (Fin 2) ℤ ⧸ (⊥ : Ideal (MvPolynomial (Fin 2) ℤ))) =
          ∑ j ∈ s, (g j d :
            MvPolynomial (Fin 2) ℤ ⧸ (⊥ : Ideal (MvPolynomial (Fin 2) ℤ))) := by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          rw [DirectSum.add_apply, Submodule.coe_add, ih]
      have hd_eq : (DirectSum.decompose 𝒬 (Ideal.Quotient.mk ⊥ p) d :
          MvPolynomial (Fin 2) ℤ ⧸ (⊥ : Ideal (MvPolynomial (Fin 2) ℤ))) =
          Ideal.Quotient.mk ⊥ (dec d : MvPolynomial (Fin 2) ℤ) := by
        rw [hsum, DirectSum.decompose_sum, hsum_d]
        by_cases hds : d ∈ dec.support
        · rw [Finset.sum_eq_single d]
          · exact DirectSum.decompose_of_mem_same 𝒬
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 ⊥ (dec d).2)
          · intro j _ hjd
            exact DirectSum.decompose_of_mem_ne 𝒬
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 ⊥ (dec j).2) hjd
          · intro hn; exact False.elim (hn hds)
        · have hdec0 : dec d = 0 := not_not.mp (DFinsupp.mem_support_iff.not.mp hds)
          have h0 : (dec d : MvPolynomial (Fin 2) ℤ) = 0 := by simp [hdec0]
          rw [h0, map_zero]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          exact DirectSum.decompose_of_mem_ne 𝒬
            (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 ⊥ (dec j).2) (fun h ↦ hds (h ▸ hj))
      change (DirectSum.decompose 𝒬 (Ideal.Quotient.mk ⊥ p) d :
          MvPolynomial (Fin 2) ℤ ⧸ (⊥ : Ideal (MvPolynomial (Fin 2) ℤ))) ∈ _
      rw [hd_eq]
      simpa [Ideal.mem_comap, RingEquiv.quotientBot_mk] using hcomp }

private lemma mem_axisProjIdeal_iff (k : Fin 2) (p : MvPolynomial (Fin 2) ℤ) :
    Ideal.Quotient.mk (botHomIdeal ℤ 1).toIdeal p ∈ axisProjIdeal k ↔
      axisEvalHom k p = 0 := by
  change RingEquiv.quotientBot (MvPolynomial (Fin 2) ℤ)
      (Ideal.Quotient.mk ⊥ p) ∈ RingHom.ker (axisEvalHom k) ↔ _
  rw [RingEquiv.quotientBot_mk, RingHom.mem_ker]

private lemma axisProjIdeal_isPrime (k : Fin 2) :
    (axisProjIdeal k).toIdeal.IsPrime := by
  change (Ideal.comap (RingEquiv.quotientBot (MvPolynomial (Fin 2) ℤ)).toRingHom
    (RingHom.ker (axisEvalHom k))).IsPrime
  have : (RingHom.ker (axisEvalHom k)).IsPrime := RingHom.ker_isPrime (axisEvalHom k)
  exact Ideal.IsPrime.comap _

private lemma not_irrelevant_le_axisProjIdeal (k : Fin 2) :
    ¬ HomogeneousIdeal.irrelevant (botHomIdeal ℤ 1).quotientGrading ≤ axisProjIdeal k := by
  intro hle
  have hirr : Ideal.Quotient.mk (botHomIdeal ℤ 1).toIdeal (MvPolynomial.X k) ∈
      HomogeneousIdeal.irrelevant (botHomIdeal ℤ 1).quotientGrading :=
    HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
      ((botHomIdeal ℤ 1).mk_X_mem_quotientGrading k)
  have hmem := (mem_axisProjIdeal_iff k (MvPolynomial.X k)).mp (hle hirr)
  rw [axisEvalHom_X_self] at hmem
  exact Polynomial.X_ne_zero hmem

/-- The coordinate point `[1 : 0]` on `projectiveSpace ℤ 1`. -/
def projPointOneZero : projectiveSpace ℤ 1 where
  asHomogeneousIdeal := axisProjIdeal 0
  isPrime := axisProjIdeal_isPrime 0
  not_irrelevant_le := not_irrelevant_le_axisProjIdeal 0

/-- The coordinate point `[0 : 1]` on `projectiveSpace ℤ 1`. -/
def projPointZeroOne : projectiveSpace ℤ 1 where
  asHomogeneousIdeal := axisProjIdeal 1
  isPrime := axisProjIdeal_isPrime 1
  not_irrelevant_le := not_irrelevant_le_axisProjIdeal 1

private lemma mem_nonvanishingLocus_axisProj_iff (k : Fin 2) {m : ℕ}
    (P : MvPolynomial (Fin 2) ℤ) (hP : P.IsHomogeneous m) :
    (⟨axisProjIdeal k, axisProjIdeal_isPrime k, not_irrelevant_le_axisProjIdeal k⟩ :
        projectiveSpace ℤ 1) ∈
      (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 m P hP) ↔
      P.coeff (Finsupp.single k m) ≠ 0 := by
  rw [nonvanishingLocus_mvPolynomialToTwistSection]
  change Ideal.Quotient.mk (botHomIdeal ℤ 1).toIdeal P ∉ axisProjIdeal k ↔ _
  rw [mem_axisProjIdeal_iff]
  constructor
  · intro hne hc
    exact hne (axisEvalHom_homogeneous hP hc)
  · intro hc heq
    apply hc
    rw [← axisEvalHom_coeff k P m, heq, Polynomial.coeff_zero]

/-- On `projectiveSpace ℤ 1`, `[1 : 0]` (`projPointOneZero`) lies in the nonvanishing locus
`D₊(P)` of a degree-`m` integer homogeneous polynomial `P` if and only if its `Z₀^m` coefficient
is nonzero. -/
theorem mem_nonvanishingLocus_projPointOneZero_iff {m : ℕ} (P : MvPolynomial (Fin 2) ℤ)
    (hP : P.IsHomogeneous m) :
    projPointOneZero ∈ (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 m P hP) ↔
      P.coeff (Finsupp.single 0 m) ≠ 0 :=
  mem_nonvanishingLocus_axisProj_iff 0 P hP

/-- On `projectiveSpace ℤ 1`, `[0 : 1]` (`projPointZeroOne`) lies in the nonvanishing locus
`D₊(P)` of a degree-`m` integer homogeneous polynomial `P` if and only if its `Z₁^m` coefficient
is nonzero. -/
theorem mem_nonvanishingLocus_projPointZeroOne_iff {m : ℕ} (P : MvPolynomial (Fin 2) ℤ)
    (hP : P.IsHomogeneous m) :
    projPointZeroOne ∈ (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 m P hP) ↔
      P.coeff (Finsupp.single 1 m) ≠ 0 :=
  mem_nonvanishingLocus_axisProj_iff 1 P hP

/-- The point `[1 : 0]` lies in the standard affine chart `D₊(Z₀)` on `projectiveSpace ℤ 1`. -/
theorem projPointOneZero_mem_basicOpen_zero :
    projPointOneZero ∈ projectiveSpaceBasicOpen ℤ 1 0 := by
  rw [← nonvanishingLocus_coordMonomialSection_zero ℤ one_pos, coordMonomialSection,
    mem_nonvanishingLocus_projPointOneZero_iff]
  simp

/-- The point `[1 : 0]` lies outside the standard affine chart `D₊(Z₁)` on `projectiveSpace ℤ 1`. -/
theorem projPointOneZero_notMem_basicOpen_one :
    projPointOneZero ∉ projectiveSpaceBasicOpen ℤ 1 1 := by
  rw [← nonvanishingLocus_coordMonomialSection_last ℤ one_pos, coordMonomialSection,
    mem_nonvanishingLocus_projPointOneZero_iff]
  simp

/-- The point `[0 : 1]` lies in the standard affine chart `D₊(Z₁)` on `projectiveSpace ℤ 1`. -/
theorem projPointZeroOne_mem_basicOpen_one :
    projPointZeroOne ∈ projectiveSpaceBasicOpen ℤ 1 1 := by
  rw [← nonvanishingLocus_coordMonomialSection_last ℤ one_pos, coordMonomialSection,
    mem_nonvanishingLocus_projPointZeroOne_iff]
  simp

/-- The point `[0 : 1]` lies outside the standard affine chart `D₊(Z₀)` on `projectiveSpace ℤ 1`. -/
theorem projPointZeroOne_notMem_basicOpen_zero :
    projPointZeroOne ∉ projectiveSpaceBasicOpen ℤ 1 0 := by
  rw [← nonvanishingLocus_coordMonomialSection_zero ℤ one_pos, coordMonomialSection,
    mem_nonvanishingLocus_projPointZeroOne_iff]
  simp

/-- Distinctness of `[1 : 0]` and `[0 : 1]` on `projectiveSpace ℤ 1`. -/
theorem projPointOneZero_ne_projPointZeroOne : projPointOneZero ≠ projPointZeroOne := by
  intro heq
  exact projPointZeroOne_notMem_basicOpen_zero (heq ▸ projPointOneZero_mem_basicOpen_zero)

/-- Uniform exponential upper bound `‖Z₀^{m-k} Z₁^k‖_{m,ε,∞} ≤ exp(-m ε)` for every monomial
`k : Fin (m + 1)` on `ℂℙ¹`. -/
theorem fubiniStudySupNorm_monomial_le (m : ℕ) (ε : ℝ) (k : Fin (m + 1)) :
    let P : MvPolynomial (Fin 2) ℂ :=
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ (m - k.1) *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ k.1
    fubiniStudySupNorm m ε P (isHomogeneous_p1Monomial m k ℂ) ≤ Real.exp (- (m : ℝ) * ε) := by
  intro P
  refine fubiniStudySupNorm_le_of_sphere m ε P _ fun v ↦ ?_
  have hnorm_v (i : Fin 2) : ‖(v : EuclideanSpace ℂ (Fin 2)) i‖ ≤ 1 := by
    have hle := PiLp.norm_apply_le (v : EuclideanSpace ℂ (Fin 2)) i
    have hv1 : ‖(v : EuclideanSpace ℂ (Fin 2))‖ = 1 := by simp
    exact hle.trans hv1.le
  have haev : ‖MvPolynomial.aeval (fun i : Fin 2 ↦ (v : EuclideanSpace ℂ (Fin 2)) i) P‖ ≤ 1 := by
    simp only [P, map_mul, map_pow, MvPolynomial.aeval_X, norm_mul, norm_pow]
    calc ‖(v : EuclideanSpace ℂ (Fin 2)) 0‖ ^ (m - k.1) *
          ‖(v : EuclideanSpace ℂ (Fin 2)) 1‖ ^ k.1
        ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) (hnorm_v 0))
          (pow_le_one₀ (norm_nonneg _) (hnorm_v 1)) (by positivity) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_right (Real.exp_pos _).le haev

/-- **Positive Nakai–Moishezon threshold on `ℙ¹_ℤ`**: for every `ε > 0` and every `m ≥ 1`,
`𝒪_{ℙ¹_ℤ}(m)` is globally generated by `coordMonomialSection ℤ m` whose corresponding complex
monomials satisfy the strict `ε`-scaled Fubini–Study supremum norm bound
`‖Z₀^{m-k} Z₁^k‖_{m,ε,∞} < 1`. -/
theorem arithmeticNakai_pos_for_p1 {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    (⨆ k : Fin (m + 1),
        (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus (coordMonomialSection ℤ m k)) = ⊤ ∧
      (projectiveSpaceTwist ℤ 1 m).IsGloballyGenerated ∧
      ∀ k : Fin (m + 1),
        fubiniStudySupNorm m ε
          ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ (m - k.1) *
            (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) ^ k.1)
          (isHomogeneous_p1Monomial m k ℂ) < 1 := by
  refine ⟨iSup_nonvanishingLocus_coordMonomialSection ℤ hm,
    isGloballyGenerated_projectiveSpaceTwist ℤ 1 m, fun k ↦ ?_⟩
  refine lt_of_le_of_lt (fubiniStudySupNorm_monomial_le m ε k) ?_
  rw [Real.exp_lt_one_iff]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  nlinarith

/-- **Sharp boundary obstruction at `ε = 0` on `ℙ¹_ℤ`**: for any `m : ℕ`, any family of integer
homogeneous polynomials `P : ι → MvPolynomial (Fin 2) ℤ` of degree `m` whose untwisted (`ε = 0`)
Fubini–Study sup-norm is strictly less than `1` vanishes at `[1 : 0]` (`projPointOneZero`) and
`[0 : 1]` (`projPointZeroOne`), and hence its global sections fail to generate `𝒪_{ℙ¹_ℤ}(m)` on
`projectiveSpace ℤ 1`. -/
theorem arithmeticNakai_zero_obstruction_for_p1 {ι : Type*} {m : ℕ}
    (P : ι → MvPolynomial (Fin 2) ℤ) (hP : ∀ j, (P j).IsHomogeneous m)
    (hnorm : ∀ j,
      fubiniStudySupNorm m 0 (MvPolynomial.map (Int.castRingHom ℂ) (P j))
        ((hP j).map (Int.castRingHom ℂ)) < 1) :
    (∀ j, (P j).coeff (Finsupp.single 0 m) = 0 ∧ (P j).coeff (Finsupp.single 1 m) = 0) ∧
      (∀ j, projPointOneZero ∉ (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
          (mvPolynomialToTwistSection ℤ 1 m (P j) (hP j)) ∧
        projPointZeroOne ∉ (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
          (mvPolynomialToTwistSection ℤ 1 m (P j) (hP j))) ∧
      (⨆ j : ι, (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
          (mvPolynomialToTwistSection ℤ 1 m (P j) (hP j))) ≠ ⊤ := by
  have hvanish : ∀ j, (P j).coeff (Finsupp.single 0 m) = 0 ∧
      (P j).coeff (Finsupp.single 1 m) = 0 := by
    intro j
    let Pℂ := MvPolynomial.map (Int.castRingHom ℂ) (P j)
    have hPℂ : Pℂ.IsHomogeneous m := (hP j).map (Int.castRingHom ℂ)
    have h0_lt : |(P j).coeff (Finsupp.single 0 m)| < 1 := by
      have hle := (fubiniStudyEvalNorm_le_supNorm m 0 Pℂ hPℂ
        (TauCeti.ComplexProjectiveSpace.basePoint 1)).trans_lt (hnorm j)
      rw [fubiniStudyEvalNorm_basePoint] at hle
      simp only [mul_zero, Real.exp_zero, one_mul, Pℂ, MvPolynomial.coeff_map,
        eq_intCast, Complex.norm_intCast] at hle
      exact_mod_cast hle
    have h1_lt : |(P j).coeff (Finsupp.single 1 m)| < 1 := by
      have hle := (fubiniStudyEvalNorm_le_supNorm m 0 Pℂ hPℂ
        (TauCeti.ComplexProjectiveSpace.mk 1 ⟨EuclideanSpace.single 1 1, by simp⟩)).trans_lt
        (hnorm j)
      rw [fubiniStudyEvalNorm_single_one] at hle
      simp only [mul_zero, Real.exp_zero, one_mul, Pℂ, MvPolynomial.coeff_map,
        eq_intCast, Complex.norm_intCast] at hle
      exact_mod_cast hle
    exact ⟨Int.abs_lt_one_iff.mp h0_lt, Int.abs_lt_one_iff.mp h1_lt⟩
  have hnotmem : ∀ j,
      projPointOneZero ∉ (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 m (P j) (hP j)) ∧
      projPointZeroOne ∉ (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 m (P j) (hP j)) := by
    intro j
    exact ⟨by rw [mem_nonvanishingLocus_projPointOneZero_iff, not_not]; exact (hvanish j).1,
      by rw [mem_nonvanishingLocus_projPointZeroOne_iff, not_not]; exact (hvanish j).2⟩
  refine ⟨hvanish, hnotmem, fun htop ↦ ?_⟩
  have hmem : projPointOneZero ∈ ⨆ j : ι,
      (projectiveSpaceTwist ℤ 1 m).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 m (P j) (hP j)) := by
    rw [htop]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hmem
  exact (hnotmem j).1 hj

private theorem arithmeticNakai_zero_sharpness_concrete_witness :
    let P : Fin 1 → MvPolynomial (Fin 2) ℤ := fun _ ↦ MvPolynomial.X 0 * MvPolynomial.X 1
    let hP : ∀ j, (P j).IsHomogeneous 2 :=
      fun _ ↦ (MvPolynomial.isHomogeneous_X ℤ (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X ℤ (1 : Fin 2))
    P 0 ≠ 0 ∧
      fubiniStudySupNorm 2 0 (MvPolynomial.map (Int.castRingHom ℂ) (P 0))
        ((hP 0).map (Int.castRingHom ℂ)) ≤ 1 / 2 ∧
      fubiniStudySupNorm 2 0 (MvPolynomial.map (Int.castRingHom ℂ) (P 0))
        ((hP 0).map (Int.castRingHom ℂ)) < 1 ∧
      projPointOneZero ∉ (projectiveSpaceTwist ℤ 1 2).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 2 (P 0) (hP 0)) ∧
      projPointZeroOne ∉ (projectiveSpaceTwist ℤ 1 2).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 2 (P 0) (hP 0)) ∧
      (⨆ j : Fin 1, (projectiveSpaceTwist ℤ 1 2).obj.nonvanishingLocus
        (mvPolynomialToTwistSection ℤ 1 2 (P j) (hP j))) ≠ ⊤ := by
  intro P hP
  have hP0_ne : P 0 ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))) h0
    simp [P] at hev
  have hbound :
      fubiniStudySupNorm 2 0 (MvPolynomial.map (Int.castRingHom ℂ) (P 0))
        ((hP 0).map (Int.castRingHom ℂ)) ≤ 1 / 2 := by
    refine fubiniStudySupNorm_le_of_sphere 2 0 _ _ fun v ↦ ?_
    have hv_sq :
        ‖(v : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 + ‖(v : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 = 1 := by
      have hv1 : ‖(v : EuclideanSpace ℂ (Fin 2))‖ = 1 := by simp
      have hsq : ‖(v : EuclideanSpace ℂ (Fin 2))‖ ^ 2 =
          ∑ i : Fin 2, ‖(v : EuclideanSpace ℂ (Fin 2)) i‖ ^ 2 :=
        EuclideanSpace.norm_sq_eq (v : EuclideanSpace ℂ (Fin 2))
      rw [hv1, one_pow, Fin.sum_univ_two] at hsq
      exact hsq.symm
    have h2ab := two_mul_le_add_sq ‖(v : EuclideanSpace ℂ (Fin 2)) 0‖
      ‖(v : EuclideanSpace ℂ (Fin 2)) 1‖
    simp only [P, mul_zero, Real.exp_zero, one_mul, map_mul, MvPolynomial.map_X,
      MvPolynomial.aeval_X, norm_mul]
    linarith
  have hlt :
      fubiniStudySupNorm 2 0 (MvPolynomial.map (Int.castRingHom ℂ) (P 0))
        ((hP 0).map (Int.castRingHom ℂ)) < 1 :=
    lt_of_le_of_lt hbound (by norm_num)
  have hw := arithmeticNakai_zero_obstruction_for_p1 P hP (fun _ ↦ hlt)
  exact ⟨hP0_ne, hbound, hlt, (hw.2.1 0).1, (hw.2.1 0).2, hw.2.2⟩

private theorem projectiveFlag_normalized_nakai_witness (d : ℕ) (c : ℝ) :
    ((∀ Y : Fin (d + 1), 0 < normalizedArithHeight (fun Z : Fin (d + 1) ↦ Z.1)
        (fun Z (x : ℝ) ↦ ((Z.1 + 1 : ℕ) : ℝ) * x) (fun _ _ ↦ 1) Y c) ↔
      IsEventuallySmallGenerated (projectiveFlagLattice d c (Fin.last d))) ∧
      ((0 < c → IsEventuallySmallGenerated (projectiveFlagLattice d c (Fin.last d))) ∧
        (c ≤ 0 → ¬ IsEventuallySmallGenerated (projectiveFlagLattice d c (Fin.last d)))) := by
  have hequiv : (∀ Y : Fin (d + 1), 0 < normalizedArithHeight (fun Z : Fin (d + 1) ↦ Z.1)
        (fun Z (x : ℝ) ↦ ((Z.1 + 1 : ℕ) : ℝ) * x) (fun _ _ ↦ 1) Y c) ↔
      IsEventuallySmallGenerated (projectiveFlagLattice d c (Fin.last d)) := by
    refine zhang_arithmetic_nakai_moishezon_normalized_iff (Fin.last d)
      (fun Z : Fin (d + 1) ↦ Z.1) (fun Z (x : ℝ) ↦ ((Z.1 + 1 : ℕ) : ℝ) * x)
      (fun _ _ ↦ 1) c (fun _ _ ↦ volume) (projectiveFlagLattice d c)
      (projectiveFlagResMap d) (fun _ ↦ zero_lt_one)
      (fun Y m s _ ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg s)).mpr fun p ↦
        norm_le_pi_norm s (p.1, extFlagMonomial Y m p.2))
      (isHorizontalDivisorBezout_projectiveFlag d c) (fun Y ↦ ?_) (fun Y ↦ ?_)
      (isCartierDivisorDevisage_projectiveFlag d c)
    · rcases eq_zero_or_pos Y.1 with h0 | hpos
      · refine tendsto_const_nhds.congr fun m ↦ ?_
        rw [h0, latticeRank_projectiveSectionSpace, numberFieldRank_rat]
        simp
      · have htend := tendsto_hilbertRank_div_pow hpos (isHilbertRankAsymptotic_mul_choose 1 Y.1)
        rw [Nat.cast_one] at htend
        refine htend.congr fun m ↦ ?_
        rw [latticeRank_projectiveSectionSpace, numberFieldRank_rat]
    · have hfn : (fun m ↦ minkowskiEulerChar (projectiveFlagLattice d c Y m) volume) =
          fun m ↦ covolumeEulerChar (projectiveSectionLattice ℚ Y.1 (fun _ ↦ c) m) volume :=
        funext fun _ ↦ minkowskiEulerChar_pi_eq_covolumeEulerChar _
      rw [hfn]
      have hgs := isArithmeticHilbertSamuel_projectiveSectionLattice ℚ Y.1 (fun _ ↦ c)
      have hsum : (numberFieldRank ℚ : ℝ) * (∑ _ : Fin (Y.1 + 1), c) = ((Y.1 + 1 : ℕ) : ℝ) * c := by
        rw [numberFieldRank_rat, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rwa [hsum] at hgs
  refine ⟨hequiv, fun hc ↦ hequiv.mp fun Y ↦ ?_, fun hle hgen ↦ ?_⟩
  · rw [normalizedArithHeight_pos_iff (fun Z : Fin (d + 1) ↦ Z.1)
      (fun Z (x : ℝ) ↦ ((Z.1 + 1 : ℕ) : ℝ) * x) (fun _ _ ↦ 1) zero_lt_one]
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos Y.1)) hc
  · have hpos := hequiv.mpr hgen ⟨0, Nat.succ_pos d⟩
    rw [normalizedArithHeight_pos_iff (fun Z : Fin (d + 1) ↦ Z.1)
      (fun Z (x : ℝ) ↦ ((Z.1 + 1 : ℕ) : ℝ) * x) (fun _ _ ↦ 1) zero_lt_one] at hpos
    simp at hpos
    linarith

end ArithmeticNakaiP1

end PaperLib.AlgebraicGeometry.SuccessiveMinima
