/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChevalleyCell
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
import TauCeti.Algebra.AlgebraicGroup.Hopf.Translation
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.RingTheory.FiniteType.PointSeparation

/-!
# Smoothness, Full Field-Point Generation, and Geometric Connectedness of Chevalley Group Schemes

For every valid Dynkin type `t` and every Chevalley datum `D : t.ChevalleyDatum ht`, this module
deduces the fundamental scheme-theoretic and point-level structure of the integral Chevalley group
scheme `Spec(chevalleyHopfAlg D)` from the integral open big-cell isomorphism
`chevalleyBigCellAlgEquiv D`:

## Main declarations

* `AlgebraicGeometry.Parahoric.chevalleyHopfAlg_isDomain`,
  `AlgebraicGeometry.Parahoric.chevalleyHopfAlg_flat`,
  `AlgebraicGeometry.Parahoric.chevalleyHopfAlg_finiteType`,
  `AlgebraicGeometry.Parahoric.chevalleyHopfAlg_finitePresentation`: `O(G_D, ℤ)` is a flat,
  finitely presented integral domain over `ℤ`.
* `AlgebraicGeometry.Parahoric.baseChangeChevalleyPointsEquiv`,
  `AlgebraicGeometry.Parahoric.baseChangeChevalleyPointsEquiv_symm_apply_one_tmul`: canonical
  identification of `A`-points of `A ⊗[ℤ] chevalleyHopfAlg D` with `D.points A`.
* `AlgebraicGeometry.Parahoric.mem_chevalleyBigCell_iff_isUnit_denom`: over any commutative ring
  `A`, a point lies in `chevalleyBigCell D A` if and only if the leading weight-block minor product
  `Δ(g)` is a unit in `A`.
* `AlgebraicGeometry.Parahoric.isReduced_baseChange_chevalleyHopfAlg_of_isAlgClosed`,
  `AlgebraicGeometry.Parahoric.smooth_chevalleyHopfAlg`: geometric reducedness over algebraically
  closed fields and smoothness of `O(G_D, ℤ)` over `ℤ`.
* `AlgebraicGeometry.Parahoric.iwasawa_chevalleyGenPoints`,
  `AlgebraicGeometry.Parahoric.chevalleyGenPoints_eq_top_of_valuationRing`,
  `AlgebraicGeometry.Parahoric.chevalleyGenPoints_eq_top`: elementary valuation-ring Iwasawa
  decomposition and full generation of `D.points F` in every characteristic.
* `AlgebraicGeometry.Parahoric.geometricallyConnected_chevalleyHopfAlg`: geometric connectedness of
  `k ⊗[ℤ] O(G_D, ℤ)` over every field `k`.
-/

public section

open CategoryTheory Multiplicative OrderDual TensorProduct TauCeti TauCeti.DynkinType
open TauCeti.HopfAlgebra

namespace AlgebraicGeometry.Parahoric

universe u v

attribute [local instance high] Algebra.toModule

variable {t : DynkinType} {ht : t.Valid}

/-! ### 1. Domain, Flatness, and Finite Presentation over `ℤ` -/

/-- Base-changing `ChevalleyBigCellCoord t` to any commutative ring `R` yields the Laurent
polynomial ring over `MvPolynomial (Fin t.numRoots) R`. -/
private noncomputable def baseChangeBigCellCoordEquiv (R : Type u) [CommRing R]
    (t : DynkinType) :
    R ⊗[ℤ] ChevalleyBigCellCoord t ≃ₐ[ℤ]
      MonoidAlgebra (MvPolynomial (Fin t.numRoots) R) (Multiplicative (Fin t.rank →₀ ℤ)) :=
  let eAssoc :=
    (Algebra.TensorProduct.assoc ℤ ℤ ℤ R (MvPolynomial (Fin t.numRoots) ℤ)
      (MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)))).symm
  let eMv :
      R ⊗[ℤ] MvPolynomial (Fin t.numRoots) ℤ ≃ₐ[ℤ] MvPolynomial (Fin t.numRoots) R :=
    (MvPolynomial.scalarRTensorAlgEquiv
      (R := ℤ) (N := R) (σ := Fin t.numRoots)).restrictScalars ℤ
  let eLeft := Algebra.TensorProduct.congr eMv
    (AlgEquiv.refl : MonoidAlgebra ℤ (Multiplicative (Fin t.rank →₀ ℤ)) ≃ₐ[ℤ] _)
  let eMon := (MonoidAlgebra.scalarTensorEquiv ℤ (MvPolynomial (Fin t.numRoots) R)
    (M := Multiplicative (Fin t.rank →₀ ℤ))).restrictScalars ℤ
  (eAssoc.trans eLeft).trans eMon

private theorem isDomain_baseChange_bigCellCoord (R : Type u) [CommRing R] [IsDomain R]
    (t : DynkinType) :
    IsDomain (R ⊗[ℤ] ChevalleyBigCellCoord t) :=
  (baseChangeBigCellCoordEquiv R t).toMulEquiv.isDomain _

private theorem isDomain_chevalleyBigCellCoord (t : DynkinType) :
    IsDomain (ChevalleyBigCellCoord t) := by
  have _ : IsDomain (ℤ ⊗[ℤ] ChevalleyBigCellCoord t) := isDomain_baseChange_bigCellCoord ℤ t
  exact (Algebra.TensorProduct.lid ℤ (ChevalleyBigCellCoord t)).symm.toMulEquiv.isDomain _

/-- The integral coordinate ring `chevalleyHopfAlg D` is an integral domain. -/
theorem chevalleyHopfAlg_isDomain (D : t.ChevalleyDatum ht) :
    IsDomain (chevalleyHopfAlg D) := by
  have _ : IsDomain (ChevalleyBigCellCoord t) := isDomain_chevalleyBigCellCoord t
  have hinj := chevalleyBigCellRawMap_injective D
  have hnt : Nontrivial (chevalleyHopfAlg D) := Bialgebra.nontrivial ℤ
  have hnozero : NoZeroDivisors (chevalleyHopfAlg D) :=
    Function.Injective.noZeroDivisors (chevalleyBigCellRawMap D) hinj (map_zero _) (map_mul _)
  exact NoZeroDivisors.to_isDomain _

private theorem charZero_chevalleyBigCellCoord (t : DynkinType) :
    CharZero (ChevalleyBigCellCoord t) := by
  let M := MonoidAlgebra (MvPolynomial (Fin t.numRoots) ℤ)
    (Multiplicative (Fin t.rank →₀ ℤ))
  let f : ℤ →+* M := MonoidAlgebra.singleOneRingHom.comp MvPolynomial.C
  have hf : Function.Injective f := fun a b hab => by
    have h0 := congrArg (fun p : M => p.coeff 1) hab
    change (MonoidAlgebra.single (1 : Multiplicative (Fin t.rank →₀ ℤ))
        (MvPolynomial.C a)).coeff 1 =
      (MonoidAlgebra.single (1 : Multiplicative (Fin t.rank →₀ ℤ))
        (MvPolynomial.C b)).coeff 1 at h0
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h0
    exact MvPolynomial.C_injective (Fin t.numRoots) ℤ h0
  have _ : CharZero M := charZero_of_inj_zero fun n hn => by
    have h1 : f (n : ℤ) = f 0 := by simpa [f] using hn
    exact Int.natCast_eq_zero.mp (hf h1)
  have _ : CharZero (ℤ ⊗[ℤ] ChevalleyBigCellCoord t) :=
    charZero_of_inj_zero fun n hn => by
      have h := congrArg (baseChangeBigCellCoordEquiv ℤ t) hn
      simpa using h
  exact charZero_of_inj_zero fun n hn => by
    have h := congrArg (Algebra.TensorProduct.lid ℤ (ChevalleyBigCellCoord t)).symm hn
    simpa using h

private theorem charZero_chevalleyHopfAlg (D : t.ChevalleyDatum ht) :
    CharZero (chevalleyHopfAlg D) := by
  have _ : CharZero (ChevalleyBigCellCoord t) := charZero_chevalleyBigCellCoord t
  exact charZero_of_inj_zero fun n hn => by
    have h := congrArg (chevalleyBigCellRawMap D) hn
    simpa using h

/-- `chevalleyHopfAlg D` is flat over `ℤ`. -/
theorem chevalleyHopfAlg_flat (D : t.ChevalleyDatum ht) :
    Module.Flat ℤ (chevalleyHopfAlg D) := by
  have _ : IsDomain (chevalleyHopfAlg D) := chevalleyHopfAlg_isDomain D
  have _ : CharZero (chevalleyHopfAlg D) := charZero_chevalleyHopfAlg D
  have htf : Module.IsTorsionFree ℤ (chevalleyHopfAlg D) := by
    refine Module.IsTorsionFree.mk fun a ha x y hxy => ?_
    have hmul : (a : chevalleyHopfAlg D) * x = (a : chevalleyHopfAlg D) * y := by
      simpa [Algebra.smul_def] using hxy
    have ha' : (a : chevalleyHopfAlg D) ≠ 0 := Int.cast_ne_zero.mpr ha.ne_zero
    exact mul_left_cancel₀ ha' hmul
  exact inferInstance

/-- `chevalleyHopfAlg D` is of finite type over `ℤ`. -/
theorem chevalleyHopfAlg_finiteType (D : t.ChevalleyDatum ht) :
    Algebra.FiniteType ℤ (chevalleyHopfAlg D) :=
  Algebra.FiniteType.of_surjective
    (CommHopfAlgCat.mkQuotient (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
      (chevalleyDefiningIdeal D)).hom.toAlgHom
    (CommHopfAlgCat.mkQuotient_surjective _ _)

/-- `chevalleyHopfAlg D` is of finite presentation over `ℤ`. -/
theorem chevalleyHopfAlg_finitePresentation (D : t.ChevalleyDatum ht) :
    Algebra.FinitePresentation ℤ (chevalleyHopfAlg D) := by
  have _ : Algebra.FiniteType ℤ (chevalleyHopfAlg D) := chevalleyHopfAlg_finiteType D
  exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

/-! ### 2. Base-Change Point Dictionary and Open Big-Cell Criterion -/

private theorem mulEquiv_symm_map_apply_cat (D : t.ChevalleyDatum ht)
    (A : CommAlgCat.{u} ℤ) (B : CommAlgCat.{v} ℤ) (f : A →+* B) (g : D.points A)
    (x : chevalleyHopfAlg D) :
    ((D.pointsPresentation B).mulEquiv.symm
      ((D.pointsPresentation A).map (D.pointsPresentation B) f g)).ofConv x =
      f (((D.pointsPresentation A).mulEquiv.symm g).ofConv x) := by
  obtain ⟨F, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective
    (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) (chevalleyDefiningIdeal D) x
  have hA := congrArg (fun p => p.ofConv F)
    ((D.pointsPresentation A).quotientPointsHom_mulEquiv_symm g)
  have hB := congrArg (fun p => p.ofConv F)
    ((D.pointsPresentation B).quotientPointsHom_mulEquiv_symm
      ((D.pointsPresentation A).map (D.pointsPresentation B) f g))
  rw [CommHopfAlgCat.quotientPointsHom_apply_apply] at hA hB
  let fAlg : A →ₐ[ℤ] B :=
    { toRingHom := f
      commutes' := fun n => by
        have h1 : algebraMap ℤ A n = (n : A) := map_intCast (algebraMap ℤ A) n
        have h2 : algebraMap ℤ B n = (n : B) := map_intCast (algebraMap ℤ B) n
        rw [h1, h2]
        exact map_intCast f n }
  have hnat := congrArg (fun p => p.ofConv F)
    (GeneralLinear.mapValue_pointsMulEquiv_symm_apply (R := ℤ) (n := D.dim) fAlg
      (g : Matrix.GeneralLinearGroup (Fin D.dim) A))
  rw [AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply] at hnat
  rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hB
  exact hB.trans (hnat.symm.trans (congrArg f hA.symm))

private theorem mulEquiv_symm_map_apply (D : t.ChevalleyDatum ht) {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] (f : A →+* B) (g : D.points A) (x : chevalleyHopfAlg D) :
    ((D.pointsPresentation (CommAlgCat.of ℤ B)).mulEquiv.symm
      ((D.pointsPresentation A).map (D.pointsPresentation B) f g)).ofConv x =
      f (((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv x) :=
  mulEquiv_symm_map_apply_cat D (CommAlgCat.of ℤ A) (CommAlgCat.of ℤ B) f g x

/-- Canonical identification of `A`-points of `A ⊗[ℤ] chevalleyHopfAlg D` with `D.points A`. -/
noncomputable def baseChangeChevalleyPointsEquiv (D : t.ChevalleyDatum ht) (A : Type u)
    [CommRing A] :
    WithConv ((A ⊗[ℤ] chevalleyHopfAlg D) →ₐ[A] A) ≃* D.points A :=
  (CommHopfAlgCat.baseChangePointsMulEquiv (k := ℤ) (K := A) (A := CommAlgCat.of A A)
    (chevalleyHopfAlg D)).trans
    (D.pointsPresentation
      (CommAlgCat.restrictScalarsObj (algebraMap ℤ A) (CommAlgCat.of A A))).mulEquiv

/-- Evaluating the base-changed `A`-algebra homomorphism associated to `g : D.points A` on a pure
tensor `1 ⊗ₜ[ℤ] x` agrees with the `ℤ`-algebra homomorphism given by `D.pointsPresentation`. -/
@[simp]
theorem baseChangeChevalleyPointsEquiv_symm_apply_one_tmul (D : t.ChevalleyDatum ht)
    (A : Type u) [CommRing A] (g : D.points A) (x : chevalleyHopfAlg D) :
    ((baseChangeChevalleyPointsEquiv D A).symm g).ofConv (1 ⊗ₜ[ℤ] x) =
      ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv x := by
  rw [baseChangeChevalleyPointsEquiv, MulEquiv.symm_trans_apply,
    CommHopfAlgCat.baseChangePointsMulEquiv_symm_apply_tmul, one_smul]
  let A' := CommAlgCat.restrictScalarsObj (algebraMap ℤ A) (CommAlgCat.of A A)
  have h := mulEquiv_symm_map_apply_cat D (CommAlgCat.of ℤ A) A' (RingHom.id A) g x
  rw [GeneralLinear.IntegralPointsPresentation.map_id, MonoidHom.id_apply,
    RingHom.id_apply] at h
  exact h

private theorem map_chevalleyBigCellDenom_one (D : t.ChevalleyDatum ht) (A : Type u) [CommRing A] :
    ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm (1 : D.points A)).ofConv
      (chevalleyBigCellDenom D) = 1 := by
  rw [eval_chevalleyBigCellDenom_of_point]
  refine Finset.prod_eq_one fun i _ => ?_
  have hone : (((1 : D.points A) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A) = 1 := rfl
  rw [hone]
  have hblk : ((1 : Matrix (Fin D.dim) (Fin D.dim) A).toSquareBlockProp
      fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i) = 1 := by
    ext ⟨r, _⟩ ⟨s, _⟩
    simp [Matrix.toSquareBlockProp, Matrix.one_apply]
  rw [hblk, Matrix.det_one]

/-- Over any commutative ring `A`, a point `g ∈ D.points A` lies in the open big cell
`chevalleyBigCell D A` if and only if the leading weight-block minor product `Δ(g)` is a unit. -/
theorem mem_chevalleyBigCell_iff_isUnit_denom (D : t.ChevalleyDatum ht) {A : Type u} [CommRing A]
    (g : D.points A) :
    g ∈ chevalleyBigCell D A ↔
      IsUnit (((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
        (chevalleyBigCellDenom D)) := by
  constructor
  · rw [mem_chevalleyBigCell_iff]
    rintro ⟨uNeg, huNeg, s, uPos, huPos, rfl⟩
    rw [eval_chevalleyBigCellDenom_of_point, IsUnit.prod_univ_iff]
    refine (Matrix.exists_blockLDU_iff _).mpr ⟨
      ((uNeg : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A),
      ((D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A),
      ((uPos : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A),
      blockUnitriangular_chevalleyNegPoints D A huNeg,
      (blockTriangular_torusPoints D A s).1,
      (blockTriangular_torusPoints D A s).2,
      blockUnitriangular_positivePoints D A huPos,
      ⟨Matrix.GeneralLinearGroup.det
        (D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A), rfl⟩,
      by simp⟩
  · intro hu
    let φ : chevalleyHopfAlg D →ₐ[ℤ] A :=
      ((D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm g).ofConv
    let ψ : Localization.Away (chevalleyBigCellDenom D) →ₐ[ℤ] A :=
      IsLocalization.Away.liftAlgHom (chevalleyBigCellDenom D) (f := φ) hu
    let θ : ChevalleyBigCellCoord t →ₐ[ℤ] A :=
      ψ.comp (chevalleyBigCellAlgEquiv D).symm.toAlgHom
    let m := (D.pointsPresentation (ChevalleyBigCellCoord t)).map
      (D.pointsPresentation A) θ.toRingHom
    have hcomp : θ.comp (chevalleyBigCellRawMap D) = φ := by
      ext x
      change ψ ((chevalleyBigCellAlgEquiv D).symm (chevalleyBigCellRawMap D x)) = φ x
      rw [← chevalleyBigCellMap_algebraMap D x, ← chevalleyBigCellAlgEquiv_toAlgHom D]
      change ψ ((chevalleyBigCellAlgEquiv D).symm
        (chevalleyBigCellAlgEquiv D (algebraMap (chevalleyHopfAlg D) _ x))) = φ x
      rw [AlgEquiv.symm_apply_apply]
      simp [ψ]
    have hg_eq : m (chevalleyBigCellUniv D) = g := by
      apply (D.pointsPresentation (CommAlgCat.of ℤ A)).mulEquiv.symm.injective
      apply WithConv.ofConv_injective
      ext x
      rw [mulEquiv_symm_map_apply_cat D (CommAlgCat.of ℤ (ChevalleyBigCellCoord t))
        (CommAlgCat.of ℤ A) θ.toRingHom (chevalleyBigCellUniv D) x,
        ← chevalleyBigCellRawMap_apply D x]
      exact AlgHom.congr_fun hcomp x
    rw [← hg_eq, chevalleyBigCellUniv_eq, map_mul, map_mul, mem_chevalleyBigCell_iff]
    refine ⟨m (chevalleyBigCellNegUniv D), ?_, fun i => Units.map θ.toRingHom.toMonoidHom
      (chevalleyBigCellTorusUnits t i), m (chevalleyBigCellPosUniv D), ?_, ?_⟩
    · have hsub : chevalleyNegPoints D (ChevalleyBigCellCoord t) ≤
          (chevalleyNegPoints D A).comap m :=
        (chevalleyNegPoints_le_iff D).mpr fun γ hγ u => by
          change m (D.rootSubgroupPoints γ (ChevalleyBigCellCoord t) u) ∈ chevalleyNegPoints D A
          rw [D.map_rootSubgroupPoints]
          exact rootSubgroupPoints_mem_chevalleyNegPoints D A hγ _
      exact hsub (chevalleyBigCellNegUniv_mem D)
    · exact D.map_positivePoints_le θ.toRingHom ⟨_, chevalleyBigCellPosUniv_mem D, rfl⟩
    · congr 2
      exact D.map_torusPoints θ.toRingHom (chevalleyBigCellTorusUnits t)

/-! ### 3. Geometric Reducedness and Smoothness over `ℤ` -/

/-- For every algebraically closed field `L`, the base-changed coordinate ring
`L ⊗[ℤ] chevalleyHopfAlg D` is reduced. -/
theorem isReduced_baseChange_chevalleyHopfAlg_of_isAlgClosed (D : t.ChevalleyDatum ht)
    (L : Type u) [Field L] [IsAlgClosed L] :
    _root_.IsReduced (L ⊗[ℤ] chevalleyHopfAlg D) := by
  let A := L ⊗[ℤ] chevalleyHopfAlg D
  let Δ : chevalleyHopfAlg D := chevalleyBigCellDenom D
  let ΔL : A := (1 : L) ⊗ₜ[ℤ] Δ
  have _ : Algebra.FiniteType ℤ (chevalleyHopfAlg D) := chevalleyHopfAlg_finiteType D
  have _ : Algebra.FiniteType L A := inferInstance
  let eLoc : Localization.Away ΔL ≃ₐ[ℤ] L ⊗[ℤ] ChevalleyBigCellCoord t :=
    ((IsLocalization.Away.tensorProductEquivTMulRight ℤ L Δ
      (Localization.Away Δ)).symm.restrictScalars ℤ).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[ℤ] L) (chevalleyBigCellAlgEquiv D))
  have _ : IsDomain (L ⊗[ℤ] ChevalleyBigCellCoord t) := isDomain_baseChange_bigCellCoord L t
  have _ : IsDomain (Localization.Away ΔL) := eLoc.toMulEquiv.isDomain _
  refine ⟨fun x hx => ?_⟩
  by_contra hx0
  let I : Ideal A :=
    { carrier := {y : A | y * x = 0}
      zero_mem' := zero_mul x
      add_mem' := fun {a b} ha hb => by change (a + b) * x = 0; rw [add_mul, ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by change (c * a) * x = 0; rw [mul_assoc, ha, mul_zero] }
  have h1 : (1 : A) ∉ I.radical := by
    rintro ⟨n, hn⟩
    rw [one_pow] at hn
    exact hx0 (by simpa [I] using hn)
  obtain ⟨g, hIg, _⟩ :=
    TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical (k := L) (K := L) I h1
  let f : A ≃ₐ[L] A := rightTranslationAlgEquiv (WithConv.toConv g)
  have hfx_nil : IsNilpotent (algebraMap A (Localization.Away ΔL) (f x)) :=
    (hx.map f.toRingHom).map (algebraMap A (Localization.Away ΔL))
  have hfx_zero : algebraMap A (Localization.Away ΔL) (f x) = 0 := hfx_nil.eq_zero
  obtain ⟨⟨s, k, rfl⟩, hsk⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers ΔL)
      (Localization.Away ΔL) (f x)).mp hfx_zero
  have hpow : (f.symm ΔL) ^ k * x = 0 := by
    have h := congrArg f.symm hsk
    simpa only [map_mul, map_pow, map_zero, AlgEquiv.symm_apply_apply] using h
  have hmemI : (f.symm ΔL) ^ k ∈ I := hpow
  have hgpow : g (f.symm ΔL) ^ k = 0 := by
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hIg hmemI)
  have hg0 : g (f.symm ΔL) = 0 := eq_zero_of_pow_eq_zero hgpow
  have hfsymm : ∀ y, f.symm y = rightTranslationAlgEquiv (WithConv.toConv g)⁻¹ y := by
    intro y
    apply f.injective
    rw [AlgEquiv.apply_symm_apply]
    symm
    change (rightTranslationAlgEquiv (WithConv.toConv g) *
      rightTranslationAlgEquiv (WithConv.toConv g)⁻¹) y = y
    rw [← rightTranslationAlgEquiv_mul, mul_inv_cancel, rightTranslationAlgEquiv_one]
    rfl
  have hgeval : g (f.symm ΔL) = 1 := by
    rw [hfsymm]
    have h1' : g (rightTranslationAlgEquiv (WithConv.toConv g)⁻¹ ΔL) =
        (WithConv.toConv g * (WithConv.toConv g)⁻¹).ofConv ΔL := by
      rw [← AlgEquiv.coe_toAlgHom, rightTranslationAlgEquiv_toAlgHom]
      exact ofConv_rightTranslationAlgHom (WithConv.toConv g) (WithConv.toConv g)⁻¹ ΔL
    rw [h1', mul_inv_cancel]
    have hone_pt : (1 : WithConv (A →ₐ[L] L)) =
        (baseChangeChevalleyPointsEquiv D L).symm (1 : D.points L) := (map_one _).symm
    rw [hone_pt, baseChangeChevalleyPointsEquiv_symm_apply_one_tmul]
    exact map_chevalleyBigCellDenom_one D L
  rw [hgeval] at hg0
  exact one_ne_zero hg0

/-- The integral Chevalley coordinate Hopf algebra `chevalleyHopfAlg D` is smooth over `ℤ`. -/
theorem smooth_chevalleyHopfAlg (D : t.ChevalleyDatum ht) :
    Algebra.Smooth ℤ (chevalleyHopfAlg D) := by
  have _ : Module.Flat ℤ (chevalleyHopfAlg D) := chevalleyHopfAlg_flat D
  have _ : Algebra.FinitePresentation ℤ (chevalleyHopfAlg D) :=
    chevalleyHopfAlg_finitePresentation D
  have _ : Algebra.FiniteType ℤ (chevalleyHopfAlg D) := chevalleyHopfAlg_finiteType D
  refine Algebra.Smooth.of_formallySmooth_fiber fun p _ => ?_
  let k := p.ResidueField
  let Hk : _root_.CommHopfAlgCat.{0} k :=
    TauCeti.CommHopfAlgCat.baseChange (K := k) (chevalleyHopfAlg D)
  have _ : Algebra.FiniteType k Hk := inferInstance
  have hGeomRed : TauCeti.geometricallyReducedCommHopfAlgProperty k Hk := by
    rw [TauCeti.geometricallyReducedCommHopfAlgProperty_iff]
    intro K _ _
    let L := AlgebraicClosure K
    have _ : _root_.IsReduced (L ⊗[ℤ] chevalleyHopfAlg D) :=
      isReduced_baseChange_chevalleyHopfAlg_of_isAlgClosed D L
    have _ := IsScalarTower.of_algebraMap_eq' (R := ℤ) (S := k) (A := L) (RingHom.ext_int _ _)
    let eComm : (k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] L ≃+* L ⊗[ℤ] chevalleyHopfAlg D :=
      (Algebra.TensorProduct.comm k (k ⊗[ℤ] chevalleyHopfAlg D) L).toRingEquiv.trans
        (Algebra.TensorProduct.cancelBaseChange ℤ k L L (chevalleyHopfAlg D)).toRingEquiv
    have hredL : _root_.IsReduced ((k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] L) :=
      isReduced_of_injective eComm.toRingHom eComm.injective
    let ι : (k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] K →ₐ[k]
        (k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] L :=
      Algebra.TensorProduct.map (AlgHom.id k _) (IsScalarTower.toAlgHom k K L)
    have hι_inj : Function.Injective ι :=
      Module.Flat.lTensor_preserves_injective_linearMap
        (IsScalarTower.toAlgHom k K L).toLinearMap (algebraMap K L).injective
    exact isReduced_of_injective ι.toRingHom hι_inj
  have hSmooth : TauCeti.smoothCommHopfAlgProperty k Hk :=
    TauCeti.smoothCommHopfAlgProperty_of_geometricallyReduced k Hk hGeomRed
  have _ : Algebra.Smooth k (p.Fiber (chevalleyHopfAlg D)) :=
    (TauCeti.smoothCommHopfAlgProperty_iff Hk).mp hSmooth
  exact inferInstance

/-! ### 4. Generation of Field Points in Characteristic Zero and Descent -/

private theorem chevalleyGenPoints_eq_top_of_isAlgClosed_charZero (D : t.ChevalleyDatum ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K] :
    chevalleyGenPoints D K = ⊤ := by
  let A := K ⊗[ℤ] chevalleyHopfAlg D
  let Δ : chevalleyHopfAlg D := chevalleyBigCellDenom D
  let ΔK : A := (1 : K) ⊗ₜ[ℤ] Δ
  have _ : Algebra.FiniteType ℤ (chevalleyHopfAlg D) := chevalleyHopfAlg_finiteType D
  have _ : Algebra.FiniteType K A := inferInstance
  have htfK : Module.IsTorsionFree ℤ K := by
    refine Module.IsTorsionFree.mk fun a ha x y hxy => ?_
    have hmul : (a : K) * x = (a : K) * y := by simpa [Algebra.smul_def] using hxy
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr ha.ne_zero) hmul
  have _ : Module.Flat ℤ K := inferInstance
  have hinj : Function.Injective
      (Algebra.TensorProduct.map (AlgHom.id ℤ K) (chevalleyBigCellRawMap D)) :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (chevalleyBigCellRawMap D).toLinearMap (chevalleyBigCellRawMap_injective D)
  have _ : IsDomain (K ⊗[ℤ] ChevalleyBigCellCoord t) := isDomain_baseChange_bigCellCoord K t
  have _ : Nontrivial A := Bialgebra.nontrivial K
  have hnozero : NoZeroDivisors A :=
    Function.Injective.noZeroDivisors _ hinj (map_zero _) (map_mul _)
  have _ : IsDomain A := NoZeroDivisors.to_isDomain _
  have hΔne : ΔK ≠ 0 := by
    intro h0
    have h1 := congrArg ((baseChangeChevalleyPointsEquiv D K).symm (1 : D.points K)).ofConv h0
    rw [baseChangeChevalleyPointsEquiv_symm_apply_one_tmul, map_chevalleyBigCellDenom_one,
      map_zero] at h1
    exact one_ne_zero h1
  rw [eq_top_iff]
  intro g _
  let ptg := (baseChangeChevalleyPointsEquiv D K).symm g
  let tΔ : A := rightTranslationAlgEquiv ptg⁻¹ ΔK
  have htΔne : tΔ ≠ 0 := fun h0 => hΔne ((rightTranslationAlgEquiv ptg⁻¹).injective
    (by simpa [tΔ] using h0))
  have hprod_ne : ΔK * tΔ ≠ 0 := mul_ne_zero hΔne htΔne
  obtain ⟨hpt, hhpt⟩ :=
    TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) hprod_ne
  rw [map_mul] at hhpt
  have hh1 : hpt ΔK ≠ 0 := left_ne_zero_of_mul hhpt
  have hh2 : hpt tΔ ≠ 0 := right_ne_zero_of_mul hhpt
  let h : D.points K := baseChangeChevalleyPointsEquiv D K (WithConv.toConv hpt)
  have hh_big : h ∈ chevalleyBigCell D K := by
    rw [mem_chevalleyBigCell_iff_isUnit_denom, isUnit_iff_ne_zero]
    rw [← baseChangeChevalleyPointsEquiv_symm_apply_one_tmul D K h Δ]
    simpa [h, ΔK] using hh1
  have hhg_big : h * g⁻¹ ∈ chevalleyBigCell D K := by
    rw [mem_chevalleyBigCell_iff_isUnit_denom, isUnit_iff_ne_zero,
      ← baseChangeChevalleyPointsEquiv_symm_apply_one_tmul D K (h * g⁻¹) Δ, map_mul, map_inv]
    have hconv : ((baseChangeChevalleyPointsEquiv D K).symm h * ptg⁻¹).ofConv ΔK = hpt tΔ := by
      have hsymm : (baseChangeChevalleyPointsEquiv D K).symm h = WithConv.toConv hpt :=
        MulEquiv.symm_apply_apply _ _
      rw [hsymm]
      dsimp only [tΔ]
      rw [← AlgEquiv.coe_toAlgHom, rightTranslationAlgEquiv_toAlgHom]
      exact (ofConv_rightTranslationAlgHom (WithConv.toConv hpt) ptg⁻¹ ΔK).symm
    change ((baseChangeChevalleyPointsEquiv D K).symm h * ptg⁻¹).ofConv ΔK ≠ 0
    rw [hconv]
    exact hh2
  have hg_eq : g = (h * g⁻¹)⁻¹ * h := by group
  rw [hg_eq]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (chevalleyBigCell_subset_chevalleyGenPoints D K
    hhg_big)) (chevalleyBigCell_subset_chevalleyGenPoints D K hh_big)

/-- Generation of field points descends along any field homomorphism `F →+* K`. -/
private theorem chevalleyGenPoints_eq_top_of_field_hom (D : t.ChevalleyDatum ht)
    {F : Type u} {K : Type v} [Field F] [Field K] (f : F →+* K)
    (hK : chevalleyGenPoints D K = ⊤) :
    chevalleyGenPoints D F = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let m := (D.pointsPresentation F).map (D.pointsPresentation K) f
  have hmg : m g ∈ chevalleyGenPoints D K := by rw [hK]; trivial
  obtain ⟨l, h, hh, hmg_eq⟩ := chevalleyGenPoints_subset_iUnion_weylWord_mul_bigCell D K hmg
  let nlF : D.points F := (l.map fun i => D.weylElement (t.simpleIndex ht i) F 1).prod
  let nlK : D.points K := (l.map fun i => D.weylElement (t.simpleIndex ht i) K 1).prod
  have hmnl : m nlF = nlK := by
    dsimp only [nlF, nlK]
    rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    apply Subtype.ext
    rw [Function.comp_apply, GeneralLinear.IntegralPointsPresentation.coe_map]
    simpa using D.map_weylElement f (t.simpleIndex ht i) 1
  have hm_mem : m (nlF⁻¹ * g) ∈ chevalleyBigCell D K := by
    rw [map_mul, map_inv, hmnl, hmg_eq]
    simpa [nlK] using hh
  have hunitK : IsUnit (((D.pointsPresentation (CommAlgCat.of ℤ K)).mulEquiv.symm
      (m (nlF⁻¹ * g))).ofConv (chevalleyBigCellDenom D)) :=
    (mem_chevalleyBigCell_iff_isUnit_denom D (m (nlF⁻¹ * g))).mp hm_mem
  rw [mulEquiv_symm_map_apply D f (nlF⁻¹ * g) (chevalleyBigCellDenom D),
    isUnit_iff_ne_zero] at hunitK
  have hneF : ((D.pointsPresentation (CommAlgCat.of ℤ F)).mulEquiv.symm
      (nlF⁻¹ * g)).ofConv (chevalleyBigCellDenom D) ≠ 0 :=
    fun h0 => hunitK (by rw [h0, map_zero])
  have hbigF : nlF⁻¹ * g ∈ chevalleyBigCell D F :=
    (mem_chevalleyBigCell_iff_isUnit_denom D (nlF⁻¹ * g)).mpr (isUnit_iff_ne_zero.mpr hneF)
  have hnlF_mem : nlF ∈ chevalleyGenPoints D F :=
    Subgroup.list_prod_mem _ fun x hx => by
      rw [List.mem_map] at hx
      obtain ⟨i, _, rfl⟩ := hx
      exact weylSubgroup_le_chevalleyGenPoints D F (D.weylElement_mem_weylSubgroup F i)
  have hg_eq : g = nlF * (nlF⁻¹ * g) := by group
  rw [hg_eq]
  exact Subgroup.mul_mem _ hnlF_mem (chevalleyBigCell_subset_chevalleyGenPoints D F hbigF)

/-! ### 5. Elementary Valuation-Ring Iwasawa Decomposition and Integral Lifting -/

private theorem blockTriangular_borelSubgroup (D : t.ChevalleyDatum ht) (A : Type u) [CommRing A]
    {b : D.points A} (hb : b ∈ D.borelSubgroup A) :
    ((b : Matrix.GeneralLinearGroup (Fin D.dim) A) :
      Matrix (Fin D.dim) (Fin D.dim) A).BlockTriangular (chevalleyWeightRank D) := by
  obtain ⟨u, hu, s, rfl⟩ := (D.mem_borelSubgroup_iff A).mp hb
  have h1 := (blockUnitriangular_positivePoints D A hu).blockTriangular
  have h2 := (blockTriangular_torusPoints D A s).1
  simpa using h1.mul h2

private theorem toSquareBlockProp_mul_of_blockTriangular {n : Type*} [Fintype n]
    {α : Type*} [LinearOrder α] {R : Type*} [CommRing R] (b : n → α) (r : α)
    {M N : Matrix n n R} (hN : N.BlockTriangular b) :
    (M * N).toSquareBlockProp (fun j => b j ≤ r) =
      M.toSquareBlockProp (fun j => b j ≤ r) * N.toSquareBlockProp (fun j => b j ≤ r) := by
  classical
  ext ⟨i, hi⟩ ⟨j, hj⟩
  change (M * N) i j = ∑ k : {k // b k ≤ r}, M i k.1 * N k.1 j
  rw [Matrix.mul_apply, ← Finset.sum_subtype (Finset.univ.filter fun k => b k ≤ r) (by simp)
    (fun k => M i k * N k j)]
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
  have hlt : b j < b k := lt_of_le_of_lt hj (lt_of_not_ge (by simpa using hk))
  rw [hN hlt, mul_zero]

/-- Elementary Iwasawa decomposition for the generated Chevalley subgroup over the fraction field
`K` of a valuation ring `W`: `G_gen(K) ⊆ B(K) · ι(G_gen(W))`. -/
theorem iwasawa_chevalleyGenPoints (D : t.ChevalleyDatum ht) {W : Type u} [CommRing W]
    [IsDomain W] [ValuationRing W] {K : Type u} [Field K] [Algebra W K] [IsFractionRing W K] :
    let ι := (D.pointsPresentation W).map (D.pointsPresentation K) (algebraMap W K)
    ∀ g ∈ chevalleyGenPoints D K,
      ∃ b ∈ D.borelSubgroup K, ∃ k ∈ chevalleyGenPoints D W, g = b * ι k := by
  intro ι
  let S : Set (D.points K) :=
    {x | ∃ b ∈ D.borelSubgroup K, ∃ k ∈ chevalleyGenPoints D W, x = b * ι k}
  have h1S : (1 : D.points K) ∈ S :=
    ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
  have hBS : ∀ b ∈ D.borelSubgroup K, ∀ x ∈ S, b * x ∈ S := by
    rintro b hb x ⟨b', hb', k, hk, rfl⟩
    exact ⟨b * b', Subgroup.mul_mem _ hb hb', k, hk, by group⟩
  have hniS : ∀ (i : Fin t.rank) (x : D.points K), x ∈ S →
      D.weylElement (t.simpleIndex ht i) K 1 * x ∈ S := by
    rintro i x ⟨b, hb, k, hk, rfl⟩
    let α := t.simpleIndex ht i
    let niK := D.weylElement α K 1
    let niW := D.weylElement α W 1
    have hniW_mem : niW ∈ chevalleyGenPoints D W :=
      weylSubgroup_le_chevalleyGenPoints D W (D.weylElement_mem_weylSubgroup W i)
    have hι_ni : ι niW = niK := by
      apply Subtype.ext
      rw [GeneralLinear.IntegralPointsPresentation.coe_map]
      simpa [niW, niK] using D.map_weylElement (algebraMap W K) α 1
    obtain ⟨u₀, hu₀, s, rfl⟩ := (D.mem_borelSubgroup_iff K).mp hb
    let u := (D.torusPoints K s)⁻¹ * u₀ * D.torusPoints K s
    have hu : u ∈ D.positivePoints K := by
      have hnorm := D.range_torusPoints_le_normalizer_positivePoints K ⟨s⁻¹, map_inv _ _⟩
      simpa [u] using (Subgroup.mem_normalizer_iff.mp hnorm u₀).mp hu₀
    obtain ⟨a, u', hu', hu_eq⟩ := (mem_positivePoints_iff_exists_simple_mul_diff D i K u).mp hu
    let u'' := D.rootSubgroupPoints α K (ofAdd a) * u' * (D.rootSubgroupPoints α K (ofAdd a))⁻¹
    have hu''_mem : u'' ∈ posPointsDiffSimple D i K :=
      (Subgroup.mem_normalizer_iff.mp
        (simpleRoot_mem_normalizer_posPointsDiffSimple D i K a).1 u').mp hu'
    have hdiff_le_B : posPointsDiffSimple D i K ≤ D.borelSubgroup K := by
      rw [posPointsDiffSimple_def]
      refine iSup₂_le fun γ hγ => ?_
      rintro _ ⟨v, rfl⟩
      exact D.positivePoints_le_borelSubgroup K (D.rootSubgroupPoints_mem_positivePoints K hγ.1 v)
    have hni_u'' : niK * u'' * niK⁻¹ ∈ D.borelSubgroup K :=
      hdiff_le_B ((Subgroup.mem_normalizer_iff.mp
        (weylElement_mem_normalizer_posPointsDiffSimple D i K) u'').mp hu''_mem)
    have hni_T : niK * D.torusPoints K s * niK⁻¹ ∈ D.borelSubgroup K := by
      rw [D.weylElement_conj_torusPoints i K s]
      exact D.range_torusPoints_le_borelSubgroup K ⟨_, rfl⟩
    let b₁ := (niK * D.torusPoints K s * niK⁻¹) * (niK * u'' * niK⁻¹)
    have hb₁ : b₁ ∈ D.borelSubgroup K := Subgroup.mul_mem _ hni_T hni_u''
    have hrewrite : niK * (u₀ * D.torusPoints K s) =
        b₁ * (niK * D.rootSubgroupPoints α K (ofAdd a)) := by
      have hu0 : u₀ * D.torusPoints K s = D.torusPoints K s * (u'' *
          D.rootSubgroupPoints α K (ofAdd a)) := by
        have hswap : u'' * D.rootSubgroupPoints α K (ofAdd a) = u := by
          rw [← hu_eq]; dsimp only [u'', α]; group
        rw [hswap]; dsimp only [u]; group
      rw [hu0]; dsimp only [b₁]; group
    have hni_x_S : ∃ b₂ ∈ D.borelSubgroup K, ∃ k₂ ∈ chevalleyGenPoints D W,
        niK * D.rootSubgroupPoints α K (ofAdd a) = b₂ * ι k₂ := by
      rcases ValuationRing.isInteger_or_isInteger (R := W) a with ⟨c, hc⟩ | ⟨c, hc⟩
      · refine ⟨1, Subgroup.one_mem _, niW * D.rootSubgroupPoints α W (ofAdd c),
          Subgroup.mul_mem _ hniW_mem (rootSubgroupPoints_mem_chevalleyGenPoints D W α _), ?_⟩
        rw [one_mul, map_mul, hι_ni, D.map_rootSubgroupPoints]
        simp [hc]
      · by_cases ha0 : a = 0
        · refine ⟨1, Subgroup.one_mem _, niW, hniW_mem, ?_⟩
          rw [ha0, ofAdd_zero, map_one, mul_one, one_mul, hι_ni]
        · let au : Kˣ := Units.mk0 a ha0
          have hexch := D.weylElement_mul_rootSubgroup_mul_weylElement i K au
          dsimp only at hexch
          have hni_x : niK * D.rootSubgroupPoints α K (ofAdd a) =
              (D.rootSubgroupPoints α K (ofAdd (-((au⁻¹ : Kˣ) : K))) *
                D.simpleCorootPoints i K (-au⁻¹)) *
              (niK * D.rootSubgroupPoints α K (ofAdd (-((au⁻¹ : Kˣ) : K))) * niK⁻¹) := by
            have h1 := congrArg (· * niK⁻¹) hexch
            rw [mul_inv_cancel_right] at h1
            simpa only [au, Units.val_mk0, mul_assoc] using h1
          have hposα : α ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) :=
            (mem_posRoots _ _ _).mpr
              (RootPairing.Base.isPos_of_mem_support (DynkinType.simpleIndex_mem_support i))
          have hb₂ : D.rootSubgroupPoints α K (ofAdd (-((au⁻¹ : Kˣ) : K))) *
              D.simpleCorootPoints i K (-au⁻¹) ∈ D.borelSubgroup K :=
            Subgroup.mul_mem _
              (D.positivePoints_le_borelSubgroup K
                (D.rootSubgroupPoints_mem_positivePoints K hposα _))
              (by rw [D.simpleCorootPoints_eq_torusPoints]
                  exact D.range_torusPoints_le_borelSubgroup K ⟨_, rfl⟩)
          have hval : -((au⁻¹ : Kˣ) : K) = algebraMap W K (-c) := by
            simp [au, hc]
          refine ⟨_, hb₂, niW * D.rootSubgroupPoints α W (ofAdd (-c)) * niW⁻¹,
            Subgroup.mul_mem _ (Subgroup.mul_mem _ hniW_mem
              (rootSubgroupPoints_mem_chevalleyGenPoints D W α _))
              (Subgroup.inv_mem _ hniW_mem), ?_⟩
          rw [hni_x, hval, map_mul, map_mul, map_inv, hι_ni, D.map_rootSubgroupPoints]
          simp
    obtain ⟨b₂, hb₂, k₂, hk₂, hkx⟩ := hni_x_S
    refine ⟨b₁ * b₂, Subgroup.mul_mem _ hb₁ hb₂,
      k₂ * k, Subgroup.mul_mem _ hk₂ hk, ?_⟩
    calc
      niK * (u₀ * D.torusPoints K s * ι k) =
          (niK * (u₀ * D.torusPoints K s)) * ι k := by group
      _ = b₁ * (b₂ * ι k₂) * ι k := by rw [hrewrite, hkx]
      _ = (b₁ * b₂) * ι (k₂ * k) := by rw [map_mul]; group
  intro g hg
  obtain ⟨n, hn, b₁, hb₁, b₂, hb₂, rfl⟩ :=
    (mem_chevalleyGenPoints_iff_exists_bruhat D K g).mp hg
  obtain ⟨l, s, rfl⟩ := (mem_weylSubgroup_iff_exists_word_mul_torus D K n).mp hn
  have hbase : D.torusPoints K s * b₂ ∈ S := by
    simpa using hBS _
      (Subgroup.mul_mem _ (D.range_torusPoints_le_borelSubgroup K ⟨s, rfl⟩) hb₂) 1 h1S
  have hword : ∀ (m : List (Fin t.rank)),
      (m.map fun i => D.weylElement (t.simpleIndex ht i) K 1).prod *
        (D.torusPoints K s * b₂) ∈ S := by
    intro m
    induction m with
    | nil => simpa using hbase
    | cons i tl ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc]
      exact hniS i _ ih
  have heq : b₁ * ((l.map fun i => D.weylElement (t.simpleIndex ht i) K 1).prod *
      D.torusPoints K s) * b₂ =
      b₁ * ((l.map fun i => D.weylElement (t.simpleIndex ht i) K 1).prod *
        (D.torusPoints K s * b₂)) := by group
  rw [heq]
  exact hBS b₁ hb₁ _ (hword l)

/-- Over any valuation ring `W` whose fraction field satisfies `chevalleyGenPoints D K = ⊤`,
all `W`-points of `D` lie in `chevalleyGenPoints D W`. -/
theorem chevalleyGenPoints_eq_top_of_valuationRing (D : t.ChevalleyDatum ht) {W : Type u}
    [CommRing W] [IsDomain W] [ValuationRing W] {K : Type u} [Field K] [Algebra W K]
    [IsFractionRing W K] (hK : chevalleyGenPoints D K = ⊤) :
    chevalleyGenPoints D W = ⊤ := by
  let ι := (D.pointsPresentation W).map (D.pointsPresentation K) (algebraMap W K)
  rw [eq_top_iff]
  intro g _
  have hιg : ι g ∈ chevalleyGenPoints D K := by rw [hK]; trivial
  obtain ⟨b, hb, k, hk, hgk⟩ := iwasawa_chevalleyGenPoints D (W := W) (K := K) (ι g) hιg
  change ι g = b * ι k at hgk
  let h := g * k⁻¹
  have hιh : ι h = b := by
    dsimp only [h]
    rw [map_mul, map_inv, hgk]
    group
  have hιhinv : ι h⁻¹ = b⁻¹ := by rw [map_inv, hιh]
  have hbt1 := blockTriangular_borelSubgroup D K hb
  have hbt2 := blockTriangular_borelSubgroup D K (Subgroup.inv_mem _ hb)
  have hprodK :
      ((D.pointsPresentation (CommAlgCat.of ℤ K)).mulEquiv.symm b).ofConv
        (chevalleyBigCellDenom D) *
      ((D.pointsPresentation (CommAlgCat.of ℤ K)).mulEquiv.symm b⁻¹).ofConv
        (chevalleyBigCellDenom D) = 1 := by
    rw [eval_chevalleyBigCellDenom_of_point, eval_chevalleyBigCellDenom_of_point,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Matrix.det_mul, ← toSquareBlockProp_mul_of_blockTriangular (chevalleyWeightRank D)
      (chevalleyWeightRank D i) hbt2]
    have hmul1 : (((b : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K) *
        (((b⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K)) = 1 := by
      have : ((b * b⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) = 1 := by simp
      have hval := congrArg Units.val this
      simpa only [Subgroup.coe_mul, Units.val_mul, Units.val_one] using hval
    rw [hmul1]
    have hblk : ((1 : Matrix (Fin D.dim) (Fin D.dim) K).toSquareBlockProp
        fun j => chevalleyWeightRank D j ≤ chevalleyWeightRank D i) = 1 := by
      ext ⟨r, _⟩ ⟨s, _⟩
      simp [Matrix.toSquareBlockProp, Matrix.one_apply]
    rw [hblk, Matrix.det_one]
  rw [← hιhinv, ← hιh,
    mulEquiv_symm_map_apply D (algebraMap W K) h (chevalleyBigCellDenom D),
    mulEquiv_symm_map_apply D (algebraMap W K) h⁻¹ (chevalleyBigCellDenom D),
    ← map_mul, ← map_one (algebraMap W K)] at hprodK
  have hprodW :
      ((D.pointsPresentation (CommAlgCat.of ℤ W)).mulEquiv.symm h).ofConv
        (chevalleyBigCellDenom D) *
      ((D.pointsPresentation (CommAlgCat.of ℤ W)).mulEquiv.symm h⁻¹).ofConv
        (chevalleyBigCellDenom D) = 1 :=
    IsFractionRing.injective W K hprodK
  have hunitW : IsUnit (((D.pointsPresentation (CommAlgCat.of ℤ W)).mulEquiv.symm h).ofConv
      (chevalleyBigCellDenom D)) := isUnit_iff_exists_inv.mpr ⟨_, hprodW⟩
  have hh_mem : h ∈ chevalleyGenPoints D W :=
    chevalleyBigCell_subset_chevalleyGenPoints D W
      ((mem_chevalleyBigCell_iff_isUnit_denom D h).mpr hunitW)
  have hg_eq : g = h * k := by dsimp only [h]; group
  rw [hg_eq]
  exact Subgroup.mul_mem _ hh_mem hk

private theorem charZero_wittVector (p : ℕ) [Fact p.Prime] (L : Type u) [Field L]
    [CharP L p] [PerfectRing L p] : CharZero (WittVector p L) := by
  refine charZero_of_inj_zero fun n hn => ?_
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · exact hn0
    · have hL : (n : L) = 0 := by
        simpa using congrArg (WittVector.constantCoeff (p := p) (R := L)) hn
      have hdvd : p ∣ n := (CharP.cast_eq_zero_iff L p n).mp hL
      obtain ⟨m, rfl⟩ := hdvd
      have hm_mul : (m : WittVector p L) * (p : WittVector p L) = 0 := by
        simpa [Nat.cast_mul, mul_comm] using hn
      have hm0 : (m : WittVector p L) = 0 :=
        WittVector.eq_zero_of_p_mul_eq_zero (m : WittVector p L) hm_mul
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hn0
        · exact hpos
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm_pos (Fact.out : p.Prime).one_lt
      have hm_eq : m = 0 := ih m hm_lt hm0
      simp [hm_eq]

private theorem chevalleyGenPoints_eq_top_of_isAlgClosed_charP (D : t.ChevalleyDatum ht)
    (L : Type u) [Field L] [IsAlgClosed L] (p : ℕ) [Fact p.Prime] [CharP L p] :
    chevalleyGenPoints D L = ⊤ := by
  let W := WittVector p L
  have _ : CharZero W := charZero_wittVector p L
  let K := FractionRing W
  have _ : CharZero K :=
    charZero_of_inj_zero fun n hn =>
      Nat.cast_injective (R := W)
        (IsFractionRing.injective W K (by simpa using hn))
  let L' := AlgebraicClosure K
  have _ : CharZero L' :=
    charZero_of_inj_zero fun n hn =>
      Nat.cast_injective (R := K)
        ((algebraMap K L').injective (by simpa using hn))
  have hL' : chevalleyGenPoints D L' = ⊤ :=
    chevalleyGenPoints_eq_top_of_isAlgClosed_charZero D L'
  have hK : chevalleyGenPoints D K = ⊤ :=
    chevalleyGenPoints_eq_top_of_field_hom D (algebraMap K L') hL'
  have hW : chevalleyGenPoints D W = ⊤ :=
    chevalleyGenPoints_eq_top_of_valuationRing D (W := W) (K := K) hK
  have _ : Algebra.Smooth ℤ (chevalleyHopfAlg D) := smooth_chevalleyHopfAlg D
  have _ : Algebra.FormallySmooth ℤ (chevalleyHopfAlg D) := inferInstance
  let eQ : W ⧸ Ideal.span {(p : W)} ≃+* L := WittVector.quotientPEquiv
  rw [eq_top_iff]
  intro g _
  let φ : chevalleyHopfAlg D →ₐ[ℤ] L :=
    ((D.pointsPresentation (CommAlgCat.of ℤ L)).mulEquiv.symm g).ofConv
  let fQ : chevalleyHopfAlg D →ₐ[ℤ] W ⧸ Ideal.span {(p : W)} :=
    eQ.symm.toRingHom.toIntAlgHom.comp φ
  obtain ⟨φW, hφW⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := Ideal.span {(p : W)}) fQ
  let gW : D.points W :=
    (D.pointsPresentation (CommAlgCat.of ℤ W)).mulEquiv (WithConv.toConv φW)
  let red := (D.pointsPresentation W).map (D.pointsPresentation L)
    (WittVector.constantCoeff (p := p) (R := L))
  have hred_gW : red gW = g := by
    apply (D.pointsPresentation (CommAlgCat.of ℤ L)).mulEquiv.symm.injective
    apply WithConv.ofConv_injective
    ext x
    rw [mulEquiv_symm_map_apply D (WittVector.constantCoeff (p := p) (R := L)) gW x]
    have hmulW :
        ((D.pointsPresentation (CommAlgCat.of ℤ W)).mulEquiv.symm gW).ofConv x = φW x := by
      dsimp only [gW]; rw [MulEquiv.symm_apply_apply]
    rw [hmulW]
    have hx := AlgHom.congr_fun hφW x
    have hq := congrArg eQ hx
    have hmk : eQ (Ideal.Quotient.mkₐ ℤ (Ideal.span {(p : W)}) (φW x)) =
        WittVector.constantCoeff (φW x) := WittVector.quotientPEquiv_mk (φW x)
    have hrhs : eQ (fQ x) = φ x := by
      change eQ (eQ.symm (φ x)) = φ x
      exact eQ.apply_symm_apply (φ x)
    change WittVector.constantCoeff (φW x) = φ x
    rw [← hmk, ← hrhs]
    exact hq
  have hgW_mem : gW ∈ chevalleyGenPoints D W := by rw [hW]; trivial
  have hmap_le : chevalleyGenPoints D W ≤ (chevalleyGenPoints D L).comap red := by
    rw [chevalleyGenPoints_def, Subgroup.closure_le]
    rintro _ (hx | ⟨s, rfl⟩)
    · rw [Set.mem_iUnion] at hx
      obtain ⟨γ, u, rfl⟩ := hx
      change red (D.rootSubgroupPoints γ W u) ∈ chevalleyGenPoints D L
      rw [D.map_rootSubgroupPoints]
      exact rootSubgroupPoints_mem_chevalleyGenPoints D L γ _
    · change red (D.torusPoints W s) ∈ chevalleyGenPoints D L
      rw [D.map_torusPoints]
      exact torusPoints_mem_chevalleyGenPoints D L _
  rw [← hred_gW]
  exact hmap_le hgW_mem

/-- **Full generation of Chevalley field points in every characteristic**: for every valid Dynkin
type `t`, Chevalley datum `D`, and field `F`, the group `D.points F` is generated by its root
subgroups `U_γ(F)` and its torus `T_D(F)`. -/
theorem chevalleyGenPoints_eq_top (D : t.ChevalleyDatum ht) (F : Type u) [Field F] :
    chevalleyGenPoints D F = ⊤ := by
  let L := AlgebraicClosure F
  have hL : chevalleyGenPoints D L = ⊤ := by
    rcases CharP.exists' L with _ | ⟨p, hp, hchar⟩
    · exact chevalleyGenPoints_eq_top_of_isAlgClosed_charZero D L
    · exact chevalleyGenPoints_eq_top_of_isAlgClosed_charP D L p
  exact chevalleyGenPoints_eq_top_of_field_hom D (algebraMap F L) hL

/-! ### 6. Geometric Connectedness of Chevalley Group Schemes -/

private theorem idempotent_eq_zero_or_one_of_isAlgClosed (D : t.ChevalleyDatum ht)
    (L : Type u) [Field L] [IsAlgClosed L] (e : L ⊗[ℤ] chevalleyHopfAlg D)
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let A := L ⊗[ℤ] chevalleyHopfAlg D
  have _ : Algebra.FiniteType ℤ (chevalleyHopfAlg D) := chevalleyHopfAlg_finiteType D
  have _ : Algebra.FiniteType L A := inferInstance
  let pt (g : D.points L) : A →ₐ[L] L :=
    ((baseChangeChevalleyPointsEquiv D L).symm g).ofConv
  have hpt_nat : ∀ {B : Type u} [CommRing B] [Algebra L B] (ev : B →ₐ[L] L)
      (gB : D.points B),
      pt ((D.pointsPresentation B).map (D.pointsPresentation L) ev.toRingHom gB) e =
        ev (Algebra.TensorProduct.lift (Algebra.ofId L B)
          ((D.pointsPresentation (CommAlgCat.of ℤ B)).mulEquiv.symm gB).ofConv
          (fun _ _ => Commute.all _ _) e) := by
    intro B _ _ ev gB
    let ψ : A →ₐ[L] B := Algebra.TensorProduct.lift (Algebra.ofId L B)
      ((D.pointsPresentation (CommAlgCat.of ℤ B)).mulEquiv.symm gB).ofConv
      (fun _ _ => Commute.all _ _)
    have hhom : pt ((D.pointsPresentation B).map (D.pointsPresentation L) ev.toRingHom gB) =
        ev.comp ψ := by
      apply Algebra.TensorProduct.ext'
      intro r x
      have h1 : pt ((D.pointsPresentation B).map (D.pointsPresentation L) ev.toRingHom gB)
          (r ⊗ₜ[ℤ] x) =
          r * pt ((D.pointsPresentation B).map (D.pointsPresentation L) ev.toRingHom gB)
            (1 ⊗ₜ[ℤ] x) := by
        rw [← smul_eq_mul, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h1, baseChangeChevalleyPointsEquiv_symm_apply_one_tmul,
        mulEquiv_symm_map_apply D ev.toRingHom gB x]
      simp [ψ]
    exact AlgHom.congr_fun hhom e
  have hroot_step : ∀ (g : D.points L) (γ : Fin t.numRoots) (a : L),
      pt (g * D.rootSubgroupPoints γ L (ofAdd a)) e = pt g e := by
    intro g γ a
    let gP : D.points (Polynomial L) :=
      (D.pointsPresentation L).map (D.pointsPresentation (Polynomial L)) Polynomial.C g *
      D.rootSubgroupPoints γ (Polynomial L) (ofAdd Polynomial.X)
    let ψ : A →ₐ[L] Polynomial L := Algebra.TensorProduct.lift (Algebra.ofId L (Polynomial L))
      ((D.pointsPresentation (CommAlgCat.of ℤ (Polynomial L))).mulEquiv.symm gP).ofConv
      (fun _ _ => Commute.all _ _)
    have hψe : IsIdempotentElem (ψ e) := he.map ψ
    have hdom : ψ e = 0 ∨ ψ e = 1 :=
      (mul_eq_zero.mp (by rw [mul_sub, mul_one, hψe.eq, sub_self])).imp_right sub_eq_zero.mp
    have hev : ∀ r : L,
        pt (g * D.rootSubgroupPoints γ L (ofAdd r)) e = (Polynomial.aeval r) (ψ e) := by
      intro r
      have hmap : (D.pointsPresentation (Polynomial L)).map (D.pointsPresentation L)
          (Polynomial.aeval (R := L) r).toRingHom gP =
          g * D.rootSubgroupPoints γ L (ofAdd r) := by
        dsimp only [gP]
        rw [map_mul, ← MonoidHom.comp_apply,
          ← GeneralLinear.IntegralPointsPresentation.map_comp]
        have hcomp : (Polynomial.aeval (R := L) r).toRingHom.comp Polynomial.C = RingHom.id L := by
          ext c; simp
        rw [hcomp, GeneralLinear.IntegralPointsPresentation.map_id, MonoidHom.id_apply,
          D.map_rootSubgroupPoints]
        simp
      rw [← hmap]
      exact hpt_nat (Polynomial.aeval (R := L) r) gP
    rw [hev a]
    have h0 := hev 0
    rw [ofAdd_zero, map_one, mul_one] at h0
    rw [h0]
    rcases hdom with hzero | hone
    · simp [hzero]
    · simp [hone]
  have htorus_step : ∀ (g : D.points L) (s : Fin t.rank → Lˣ),
      pt (g * D.torusPoints L s) e = pt g e := by
    intro g s
    let R := MonoidAlgebra L (Multiplicative (Fin t.rank →₀ ℤ))
    have _ : IsDomain R := inferInstance
    let uT : Fin t.rank → Rˣ := fun i =>
      { val := MonoidAlgebra.single (ofAdd (Finsupp.single i (1 : ℤ))) (1 : L)
        inv := MonoidAlgebra.single (ofAdd (Finsupp.single i (-1 : ℤ))) (1 : L)
        val_inv := by
          rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add]
          simp [← MonoidAlgebra.one_def]
        inv_val := by
          rw [MonoidAlgebra.single_mul_single, ← ofAdd_add, ← Finsupp.single_add]
          simp [← MonoidAlgebra.one_def] }
    let gR : D.points R :=
      (D.pointsPresentation L).map (D.pointsPresentation R) (algebraMap L R) g *
      D.torusPoints R uT
    let ψ : A →ₐ[L] R := Algebra.TensorProduct.lift (Algebra.ofId L R)
      ((D.pointsPresentation (CommAlgCat.of ℤ R)).mulEquiv.symm gR).ofConv
      (fun _ _ => Commute.all _ _)
    have hdom : ψ e = 0 ∨ ψ e = 1 :=
      (mul_eq_zero.mp (by rw [mul_sub, mul_one, (he.map ψ).eq, sub_self])).imp_right sub_eq_zero.mp
    let evalT (w : Fin t.rank → Lˣ) : R →ₐ[L] L :=
      MonoidAlgebra.lift L L (Multiplicative (Fin t.rank →₀ ℤ))
        { toFun := fun m => (Finsupp.prod (toAdd m) fun i k => (w i : Lˣ) ^ k : Lˣ)
          map_one' := by simp
          map_mul' := fun a b => by
            simp only [toAdd_mul]
            rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)]
            simp }
    have hev : ∀ w : Fin t.rank → Lˣ, pt (g * D.torusPoints L w) e = evalT w (ψ e) := by
      intro w
      have hmap : (D.pointsPresentation R).map (D.pointsPresentation L)
          (evalT w).toRingHom gR = g * D.torusPoints L w := by
        dsimp only [gR]
        rw [map_mul, ← MonoidHom.comp_apply,
          ← GeneralLinear.IntegralPointsPresentation.map_comp]
        have hcomp : (evalT w).toRingHom.comp (algebraMap L R) = RingHom.id L := by
          ext c; simp
        rw [hcomp, GeneralLinear.IntegralPointsPresentation.map_id, MonoidHom.id_apply,
          D.map_torusPoints]
        congr 2
        ext i
        change evalT w (uT i : R) = (w i : L)
        dsimp only [evalT, uT]
        rw [MonoidAlgebra.lift_single]
        simp [Finsupp.single_apply]
      rw [← hmap]
      exact hpt_nat (evalT w) gR
    rw [hev s]
    have h1 := hev 1
    rw [map_one, mul_one] at h1
    rw [h1]
    rcases hdom with hzero | hone
    · simp [hzero]
    · simp [hone]
  have hconst : ∀ g : D.points L, pt g e = pt 1 e := by
    have hmul_const : ∀ h ∈ chevalleyGenPoints D L,
        (∀ g : D.points L, pt (g * h) e = pt g e) ∧
        (∀ g : D.points L, pt (g * h⁻¹) e = pt g e) := by
      intro h hh
      rw [chevalleyGenPoints_def] at hh
      induction hh using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with hz | ⟨s, rfl⟩
        · rw [Set.mem_iUnion] at hz
          obtain ⟨γ, a, rfl⟩ := hz
          exact ⟨fun g => by rw [← ofAdd_toAdd a]; exact hroot_step g γ (toAdd a),
            fun g => by
              rw [← map_inv, ← ofAdd_toAdd a⁻¹]; exact hroot_step g γ (toAdd a⁻¹)⟩
        · exact ⟨fun g => htorus_step g s,
            fun g => by rw [← map_inv]; exact htorus_step g s⁻¹⟩
      | one => exact ⟨fun g => by simp, fun g => by simp⟩
      | mul a b _ _ iha ihb =>
        exact ⟨fun g => by rw [← mul_assoc, ihb.1, iha.1],
          fun g => by rw [mul_inv_rev, ← mul_assoc, iha.2, ihb.2]⟩
      | inv a _ iha =>
        exact ⟨iha.2, fun g => by rw [inv_inv]; exact iha.1 g⟩
    intro g
    have hg : g ∈ chevalleyGenPoints D L := by rw [chevalleyGenPoints_eq_top D L]; trivial
    simpa using (hmul_const g hg).1 1
  have hpt1_idem : pt 1 e = 0 ∨ pt 1 e = 1 :=
    (mul_eq_zero.mp (by rw [mul_sub, mul_one, (he.map (pt 1)).eq, sub_self])).imp_right
      sub_eq_zero.mp
  have hall : ∀ f : A →ₐ[L] L, f e = pt 1 e := by
    intro f
    let g := baseChangeChevalleyPointsEquiv D L (WithConv.toConv f)
    have hf : pt g = f := by
      dsimp only [pt, g]
      rw [MulEquiv.symm_apply_apply]
    rw [← hf]
    exact hconst g
  rcases hpt1_idem with h0 | h1
  · left
    exact TauCeti.eq_of_isIdempotentElem_of_forall_algHom_apply_eq (k := L) (K := L)
      he .zero fun f => by rw [hall f, h0, map_zero]
  · right
    exact TauCeti.eq_one_of_isIdempotentElem_of_forall_algHom_apply_eq_one (k := L) (K := L)
      he fun f => by rw [hall f, h1]

/-- For every field `k`, the base-changed Chevalley Hopf algebra `k ⊗[ℤ] chevalleyHopfAlg D` is
geometrically connected. -/
theorem geometricallyConnected_chevalleyHopfAlg (D : t.ChevalleyDatum ht) (k : Type u) [Field k] :
    TauCeti.geometricallyConnectedCommHopfAlgProperty k
      (TauCeti.CommHopfAlgCat.baseChange (K := k) (chevalleyHopfAlg D)) := by
  rw [TauCeti.geometricallyConnectedCommHopfAlgProperty_iff_idempotent_eq_zero_or_one]
  intro K _ _ e he
  let L := AlgebraicClosure K
  let ι₁ : (k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] K →ₐ[k]
      (k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] L :=
    Algebra.TensorProduct.map (AlgHom.id k _) (IsScalarTower.toAlgHom k K L)
  have hι₁_inj : Function.Injective ι₁ :=
    Module.Flat.lTensor_preserves_injective_linearMap
      (IsScalarTower.toAlgHom k K L).toLinearMap (algebraMap K L).injective
  let eComm : (k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] L ≃ₐ[ℤ] L ⊗[ℤ] chevalleyHopfAlg D :=
    ((Algebra.TensorProduct.comm k (k ⊗[ℤ] chevalleyHopfAlg D) L).restrictScalars ℤ).trans
      ((Algebra.TensorProduct.cancelBaseChange ℤ k L L (chevalleyHopfAlg D)).restrictScalars ℤ)
  let φ : (k ⊗[ℤ] chevalleyHopfAlg D) ⊗[k] K →+* L ⊗[ℤ] chevalleyHopfAlg D :=
    eComm.toRingHom.comp ι₁.toRingHom
  have hφ_inj : Function.Injective φ := eComm.injective.comp hι₁_inj
  rcases idempotent_eq_zero_or_one_of_isAlgClosed D L (φ e) (he.map φ) with h0 | h1
  · exact Or.inl (hφ_inj (by rw [h0, map_zero]))
  · exact Or.inr (hφ_inj (by rw [h1, map_one]))

end AlgebraicGeometry.Parahoric
