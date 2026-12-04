module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ModularPolynomialVelu
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.PointedCurveModuli
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.ProperModularCurve
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.Basic

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The `ℓ`-Torsion Hecke Splitting Field and Vélu Function-Field Embeddings

For level `L ≥ 4` and a prime `ℓ` coprime to `L`, this module constructs the finite Galois
`ℓ`-torsion splitting field `HeckeSplitField L ℓ h4` over `Y1FunctionField ℚ L` together with the
`ℓ + 1` algebraic Hecke pullback embeddings `heckePullbackFieldHom H : Y1FunctionField ℚ L →ₐ[ℚ]
HeckeSplitField L ℓ h4` indexed by the order-`ℓ` cyclic subgroups `H` of the universal elliptic
curve `y1GenericCurve L h4`:

1. **Universal generic curve and `ℓ`-torsion splitting field**:
   * `y1GenericCurve L h4` and `y1GenericPoint L h4` over `Y1FunctionField ℚ L`.
   * `HeckeSplitField L ℓ h4`: finite Galois extension of `Y1FunctionField ℚ L` obtained inside
     `AlgebraicClosure (Y1FunctionField ℚ L)` by adjoining all coordinates of the `ℓ`-torsion of
     `y1GenericCurve L h4`.
   * `HeckeCycSubgroups L ℓ h4`: the `ℓ + 1` cyclic subgroups of order `ℓ` of `y1GenericCurve` over
     `HeckeSplitField L ℓ h4`, permuted by `Gal(HeckeSplitField L ℓ h4 / Y1FunctionField ℚ L)`.
2. **Vélu pullbacks, modular equation, Galois equivariance, and diamond lift**:
   * `heckePullbackFieldHom H`: the `ℓ + 1` `ℚ`-algebra embeddings `Y1FunctionField ℚ L →ₐ[ℚ]
     HeckeSplitField L ℓ h4` sending `j` to a root of `Φ_ℓ(j, Y) = 0`.
   * `gal_comp_heckePullbackFieldHom`: Galois equivariance under `Gal(K_W / K₀)`.
   * `heckeSplitDiamondEquiv u`: lift of `y1FunctionFieldDiamondEquiv L h4 u` to a `ℚ`-automorphism
     of `HeckeSplitField L ℓ h4` intertwining `{heckePullbackFieldHom H}` up to a permutation.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti WeierstrassCurve
open scoped IntermediateField

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 1: Generic Curve `y1GenericCurve` and Finite Galois Splitting Field -/

section SplittingField

/-- The universal elliptic curve in Tate normal form over `Y1FunctionField ℚ L` (`4 ≤ L`). -/
def y1GenericCurve (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : WeierstrassCurve (Y1FunctionField ℚ L) :=
  (WeierstrassCurve.tateNormalForm (y1CoordA ℚ L h4) (y1CoordB ℚ L h4)).map
    (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L))

theorem y1GenericCurve_eq_tateNormalForm (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    y1GenericCurve L h4 = WeierstrassCurve.tateNormalForm
      (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1CoordA ℚ L h4))
      (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1CoordB ℚ L h4)) :=
  WeierstrassCurve.map_tateNormalForm _ _ _

theorem isElliptic_y1GenericCurve (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1GenericCurve L h4).IsElliptic := by
  have : (WeierstrassCurve.tateNormalForm (y1CoordA ℚ L h4) (y1CoordB ℚ L h4)).IsElliptic :=
    ⟨isUnit_tateNormalForm_y1Coord_Δ ℚ L h4⟩
  dsimp only [y1GenericCurve]
  infer_instance

theorem y1GenericCurve_j (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : (y1GenericCurve L h4).IsElliptic := isElliptic_y1GenericCurve L h4
    (y1GenericCurve L h4).j =
      algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1JInvariant ℚ L) := by
  dsimp only
  have : (WeierstrassCurve.tateNormalForm (y1CoordA ℚ L h4) (y1CoordB ℚ L h4)).IsElliptic :=
    ⟨isUnit_tateNormalForm_y1Coord_Δ ℚ L h4⟩
  rw [y1JInvariant_eq_tateNormalForm_j ℚ L h4]
  exact WeierstrassCurve.map_j _ (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L))

/-- The tautological exact-order-`L` point `(0, 0)` on `y1GenericCurve L h4`. -/
@[expose] def y1GenericPoint (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (y1GenericCurve L h4).toAffine.Point :=
  have hb : algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1CoordB ℚ L h4) ≠ 0 := by
    have hu : IsUnit (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (y1CoordB ℚ L h4)) :=
      (isUnit_y1CoordB ℚ L h4).map _
    have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    exact hu.ne_zero
  .some 0 0 (y1GenericCurve_eq_tateNormalForm L h4 ▸
    WeierstrassCurve.nonsingular_tateNormalForm_zero _ hb)

theorem y1GenericPoint_mem_exactOrder (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    let _ : DecidableEq (Y1FunctionField ℚ L) := Classical.decEq _
    (⟨y1GenericCurve L h4, y1GenericPoint L h4⟩ :
      PointedWeierstrassCurve (Y1FunctionField ℚ L)) ∈
      PointedWeierstrassCurve.exactOrder (Y1FunctionField ℚ L) L := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : DecidableEq (Y1FunctionField ℚ L) := Classical.decEq _
  let K₀ := Y1FunctionField ℚ L
  have hLQ : IsUnit (L : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  have hLK₀ : IsUnit (L : K₀) :=
    isUnit_iff_ne_zero.mpr (by
      have : (L : K₀) = algebraMap ℚ K₀ (L : ℚ) := by simp
      rw [this, ← map_zero (algebraMap ℚ K₀)]
      exact (algebraMap ℚ K₀).injective.ne (Nat.cast_ne_zero.mpr (NeZero.ne L)))
  let ψK₀ : Y1CoordRing K₀ L →ₐ[K₀] K₀ :=
    (Algebra.TensorProduct.lift (Algebra.ofId K₀ K₀)
      (IsScalarTower.toAlgHom ℚ (Y1CoordRing ℚ L) K₀) (fun _ _ ↦ mul_comm _ _)).comp
      (y1CoordRingBaseChangeEquiv ℚ K₀ L h4 hLQ).symm.toAlgHom
  have hmem := eval_y1Coord_mem_tateNormalFormExactOrder K₀ L h4 hLK₀ ψK₀
  have hA : ψK₀ (y1CoordA K₀ L h4) =
      algebraMap (Y1CoordRing ℚ L) K₀ (y1CoordA ℚ L h4) := by
    have h1 : (y1CoordRingBaseChangeEquiv ℚ K₀ L h4 hLQ) (1 ⊗ₜ[ℚ] y1CoordA ℚ L h4) =
        y1CoordA K₀ L h4 := by
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul, y1CoordRingMap_y1CoordA]
    rw [← h1]
    simp [ψK₀]
  have hB : ψK₀ (y1CoordB K₀ L h4) =
      algebraMap (Y1CoordRing ℚ L) K₀ (y1CoordB ℚ L h4) := by
    have h1 : (y1CoordRingBaseChangeEquiv ℚ K₀ L h4 hLQ) (1 ⊗ₜ[ℚ] y1CoordB ℚ L h4) =
        y1CoordB K₀ L h4 := by
      rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul, y1CoordRingMap_y1CoordB]
    rw [← h1]
    simp [ψK₀]
  rw [hA, hB] at hmem
  obtain ⟨hb, hex⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp hmem
  have hE : (⟨y1GenericCurve L h4, y1GenericPoint L h4⟩ : PointedWeierstrassCurve K₀) =
      PointedWeierstrassCurve.tateNormalForm
        (algebraMap (Y1CoordRing ℚ L) K₀ (y1CoordA ℚ L h4)) hb := by
    rw [PointedWeierstrassCurve.tateNormalForm_def]
    apply PointedWeierstrassCurve.ext_cast (y1GenericCurve_eq_tateNormalForm L h4)
    have hcast : ∀ {E₁ E₂ : WeierstrassCurve K₀} (he : E₁ = E₂) {x y : K₀}
        (hns : E₁.toAffine.Nonsingular x y),
        cast (congrArg (fun V : WeierstrassCurve K₀ ↦ V.toAffine.Point) he) (.some x y hns) =
          .some x y (he ▸ hns) := by
      intro E₁ E₂ he x y hns; subst he; rfl
    exact hcast (y1GenericCurve_eq_tateNormalForm L h4) _
  rw [hE]; exact hex


/-- The set of affine coordinates of all `ℓ`-torsion points of `y1GenericCurve L h4` inside
`AlgebraicClosure (Y1FunctionField ℚ L)`. -/
@[expose] def heckeTorsionCoords (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    Set (AlgebraicClosure (Y1FunctionField ℚ L)) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : DecidableEq (AlgebraicClosure (Y1FunctionField ℚ L)) := Classical.decEq _
  let EΩ := (y1GenericCurve L h4).map
    (algebraMap (Y1FunctionField ℚ L) (AlgebraicClosure (Y1FunctionField ℚ L)))
  {x | ∃ P : EΩ.toAffine.Point, ℓ • P = 0 ∧
    (x = Affine.Point.xCoord P ∨ x = Affine.Point.yCoord P)}

theorem heckeTorsionCoords_finite (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    (heckeTorsionCoords L ℓ h4).Finite := by
  classical
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let K₀ := Y1FunctionField ℚ L
  let Ω₀ := AlgebraicClosure K₀
  let EΩ := (y1GenericCurve L h4).map (algebraMap K₀ Ω₀)
  have : (y1GenericCurve L h4).IsElliptic := isElliptic_y1GenericCurve L h4
  have : EΩ.IsElliptic := inferInstance
  have hfin : Finite (AddSubgroup.torsionBy EΩ.toAffine.Point (ℓ : ℤ)) :=
    EΩ.finite_torsionBy (Int.natCast_ne_zero.mpr hℓ.ne_zero)
  have hset : (Set.range (fun P : AddSubgroup.torsionBy EΩ.toAffine.Point (ℓ : ℤ) ↦
        Affine.Point.xCoord P.1) ∪
      Set.range (fun P : AddSubgroup.torsionBy EΩ.toAffine.Point (ℓ : ℤ) ↦
        Affine.Point.yCoord P.1)).Finite :=
    (Set.finite_range _).union (Set.finite_range _)
  refine hset.subset fun x hx ↦ ?_
  obtain ⟨P, hP, hx' | hy'⟩ := hx
  · refine Or.inl ⟨⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩, hx'.symm⟩
  · refine Or.inr ⟨⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr hP⟩, hy'.symm⟩

/-- The `ℓ`-torsion splitting intermediate field inside `AlgebraicClosure (Y1FunctionField ℚ L)`. -/
@[expose] def heckeSplitIntermediate (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    IntermediateField (Y1FunctionField ℚ L) (AlgebraicClosure (Y1FunctionField ℚ L)) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  IntermediateField.adjoin (Y1FunctionField ℚ L) (heckeTorsionCoords L ℓ h4)

/-- **The finite Galois `ℓ`-torsion Hecke splitting field** over `Y1FunctionField ℚ L`. -/
@[expose] def HeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : Type :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  ↥(heckeSplitIntermediate L ℓ h4)

instance instFieldHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Field (HeckeSplitField L ℓ h4) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  inferInstanceAs (Field ↥(heckeSplitIntermediate L ℓ h4))

instance instAlgebraY1FunctionFieldHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  inferInstanceAs (Algebra (Y1FunctionField ℚ L) ↥(heckeSplitIntermediate L ℓ h4))

instance instAlgebraRatHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra ℚ (HeckeSplitField L ℓ h4) :=
  ((algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).comp
    (algebraMap ℚ (Y1FunctionField ℚ L))).toAlgebra

instance instIsScalarTowerRatY1HeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsScalarTower ℚ (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance instCharZeroHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    CharZero (HeckeSplitField L ℓ h4) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (HeckeSplitField L ℓ h4)).injective

instance instDecidableEqHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    DecidableEq (HeckeSplitField L ℓ h4) :=
  Classical.decEq _

instance instAlgebraY1CoordRingRatHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    Algebra (Y1CoordRing ℚ L) (HeckeSplitField L ℓ h4) :=
  ((algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).comp
    (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L))).toAlgebra

instance instIsScalarTowerY1CoordRingRatHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsScalarTower (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance instIsScalarTowerRatY1CoordRingHeckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsScalarTower ℚ (Y1CoordRing ℚ L) (HeckeSplitField L ℓ h4) :=
  IsScalarTower.of_algebraMap_eq fun q ↦ by
    change algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)
        (algebraMap ℚ (Y1FunctionField ℚ L) q) =
      algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)
        (algebraMap (Y1CoordRing ℚ L) (Y1FunctionField ℚ L) (algebraMap ℚ (Y1CoordRing ℚ L) q))
    rw [← IsScalarTower.algebraMap_apply ℚ (Y1CoordRing ℚ L) (Y1FunctionField ℚ L)]

/-- `Y1CoordRing ℚ L` is a finite module over `ℚ[X]` via `y1JAlgHom ℚ L`. -/
theorem finite_y1CoordRing_over_poly_rat (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : Algebra ℚ[X] (Y1CoordRing ℚ L) := (y1JAlgHom ℚ L).toRingHom.toAlgebra
    Module.Finite ℚ[X] (Y1CoordRing ℚ L) := by
  dsimp only
  let _ : Algebra ℚ[X] (Y1CoordRing ℚ L) := (y1JAlgHom ℚ L).toRingHom.toAlgebra
  exact RingHom.finite_algebraMap.mp (ringHomFinite_y1JAlgHom_rat L h4)

/-- Embedding `HeckeSplitField L ℓ h4 →ₐ[Y1FunctionField ℚ L] AlgebraicClosure ...`. -/
def heckeSplitToClosure (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    HeckeSplitField L ℓ h4 →ₐ[Y1FunctionField ℚ L] AlgebraicClosure (Y1FunctionField ℚ L) :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  (heckeSplitIntermediate L ℓ h4).val

theorem finiteDimensional_heckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    FiniteDimensional (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have : Finite (heckeTorsionCoords L ℓ h4) := (heckeTorsionCoords_finite L ℓ h4 hℓ).to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ ↦
    ((AlgebraicClosure.isAlgebraic _).isAlgebraic x).isIntegral

theorem isGalois_heckeSplitField (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
    IsGalois (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) := by
  classical
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  have : CharZero (Y1FunctionField ℚ L) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (Y1FunctionField ℚ L)).injective
  have : FiniteDimensional (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
    finiteDimensional_heckeSplitField L ℓ h4 hℓ
  have : Algebra.IsAlgebraic (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsSeparable (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4) := inferInstance
  let K₀ := Y1FunctionField ℚ L
  let Ω₀ := AlgebraicClosure K₀
  have hnorm : Normal K₀ (HeckeSplitField L ℓ h4) := by
    have hstab (τ : Ω₀ ≃ₐ[K₀] Ω₀) :
        τ '' heckeTorsionCoords L ℓ h4 ⊆ heckeTorsionCoords L ℓ h4 := by
      rintro _ ⟨x, ⟨P, hP, hxy⟩, rfl⟩
      have hmap : ((y1GenericCurve L h4).map (algebraMap K₀ Ω₀)).map τ.toRingHom =
          (y1GenericCurve L h4).map (algebraMap K₀ Ω₀) := by
        rw [WeierstrassCurve.map_map]
        congr 1; ext a; exact τ.commutes a
      let Q : ((y1GenericCurve L h4).map (algebraMap K₀ Ω₀)).toAffine.Point :=
        cast (congrArg (fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) hmap)
          (P.mapAlong τ.toRingHom τ.injective)
      have hQ_kill : ℓ • Q = 0 := by
        have h1 : ℓ • P.mapAlong τ.toRingHom τ.injective = 0 := by
          rw [← natCast_zsmul, ← Affine.Point.mapAlong_zsmul τ.toRingHom τ.injective,
            natCast_zsmul, hP]
          exact Affine.Point.mapAlong_zero τ.toRingHom τ.injective
        dsimp only [Q]
        generalize hmap = he at *
        have : ∀ {E₁ E₂ : WeierstrassCurve Ω₀} (h : E₁ = E₂) (R : E₁.toAffine.Point),
            ℓ • R = 0 →
              ℓ • cast (congrArg (fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) h) R = 0 := by
          intro E₁ E₂ h R hR; subst h; exact hR
        exact this he _ h1
      refine ⟨Q, hQ_kill, ?_⟩
      have hxQ : Affine.Point.xCoord Q = τ (Affine.Point.xCoord P) := by
        have hcastx : ∀ {E₁ E₂ : WeierstrassCurve Ω₀} (h : E₁ = E₂) (R : E₁.toAffine.Point),
            Affine.Point.xCoord
              (cast (congrArg (fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) h) R) =
              Affine.Point.xCoord R := by
          intro E₁ E₂ h R; subst h; rfl
        rw [hcastx hmap, Affine.Point.xCoord_mapAlong τ.toRingHom τ.injective]; rfl
      have hyQ : Affine.Point.yCoord Q = τ (Affine.Point.yCoord P) := by
        have hcasty : ∀ {E₁ E₂ : WeierstrassCurve Ω₀} (h : E₁ = E₂) (R : E₁.toAffine.Point),
            Affine.Point.yCoord
              (cast (congrArg (fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) h) R) =
              Affine.Point.yCoord R := by
          intro E₁ E₂ h R; subst h; rfl
        rw [hcasty hmap]
        cases P with
        | zero =>
          have h0 : Affine.Point.mapAlong τ.toRingHom τ.injective
              (0 : ((y1GenericCurve L h4).map (algebraMap K₀ Ω₀)).toAffine.Point) = 0 :=
            Affine.Point.mapAlong_zero τ.toRingHom τ.injective
          change (Affine.Point.mapAlong τ.toRingHom τ.injective 0).yCoord =
            τ (Affine.Point.yCoord 0)
          rw [h0, Affine.Point.yCoord_zero, Affine.Point.yCoord_zero, map_zero]
        | some px py hp =>
          have hs := Affine.Point.mapAlong_some (W := ((y1GenericCurve L h4).map
            (algebraMap K₀ Ω₀)).toAffine) τ.toRingHom τ.injective hp
          change (Affine.Point.mapAlong τ.toRingHom τ.injective
            (Affine.Point.some px py hp)).yCoord =
            τ (Affine.Point.yCoord (Affine.Point.some px py hp))
          rw [hs, Affine.Point.yCoord_some, Affine.Point.yCoord_some]; rfl
      rcases hxy with hx | hy
      · exact Or.inl (by rw [hx, hxQ])
      · exact Or.inr (by rw [hy, hyQ])
    refine { toIsAlgebraic := inferInstance, splits' := fun x ↦ ?_ }
    have hsplit_Ω : Splits ((minpoly K₀ x).map (algebraMap K₀ Ω₀)) := IsAlgClosed.splits _
    have hmem_root : ∀ r ∈ ((minpoly K₀ x).map (algebraMap K₀ Ω₀)).roots,
        r ∈ heckeSplitIntermediate L ℓ h4 := by
      intro r hr
      have hne0 : (minpoly K₀ x).map (algebraMap K₀ Ω₀) ≠ 0 :=
        Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
      have hroot : Polynomial.aeval r (minpoly K₀ x) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact (Polynomial.mem_roots hne0).mp hr
      have hmin_eq : minpoly K₀ x.1 = minpoly K₀ x :=
        minpoly.algHom_eq (heckeSplitToClosure L ℓ h4) (heckeSplitToClosure L ℓ h4).injective x
      have hroot' : Polynomial.aeval r (minpoly K₀ x.1) = 0 := hmin_eq ▸ hroot
      have hx_int : IsIntegral K₀ x.1 :=
        ((AlgebraicClosure.isAlgebraic K₀).isAlgebraic x.1).isIntegral
      have hmin_gen : minpoly K₀ (IntermediateField.AdjoinSimple.gen K₀ x.1) = minpoly K₀ x.1 :=
        (minpoly.algHom_eq (K₀⟮x.1⟯).val (K₀⟮x.1⟯).val.injective
          (IntermediateField.AdjoinSimple.gen K₀ x.1)).symm
      have hroot_gen :
          Polynomial.aeval r (minpoly K₀ (IntermediateField.adjoin.powerBasis hx_int).gen) =
            0 := by
        rw [IntermediateField.adjoin.powerBasis_gen hx_int, hmin_gen]; exact hroot'
      let φ : K₀⟮x.1⟯ →ₐ[K₀] Ω₀ :=
        (IntermediateField.adjoin.powerBasis hx_int).lift r hroot_gen
      let τ : Ω₀ ≃ₐ[K₀] Ω₀ :=
        AlgEquiv.ofBijective (φ.liftNormal Ω₀) (φ.liftNormal Ω₀).normal_bijective
      have hτx : τ x.1 = r := by
        have h1 := φ.liftNormal_commutes Ω₀ (IntermediateField.AdjoinSimple.gen K₀ x.1)
        have h2 : φ (IntermediateField.AdjoinSimple.gen K₀ x.1) = r := by
          rw [← IntermediateField.adjoin.powerBasis_gen hx_int]
          exact (IntermediateField.adjoin.powerBasis hx_int).lift_gen r hroot_gen
        change (φ.liftNormal Ω₀) (algebraMap K₀⟮x.1⟯ Ω₀
          (IntermediateField.AdjoinSimple.gen K₀ x.1)) = r
        exact h1.trans h2
      have hτ_le : (heckeSplitIntermediate L ℓ h4).map τ.toAlgHom ≤
          heckeSplitIntermediate L ℓ h4 := by
        rw [heckeSplitIntermediate, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        exact (hstab τ).trans (IntermediateField.subset_adjoin _ _)
      rw [← hτx]
      exact hτ_le ⟨x.1, x.2, rfl⟩
    let s : Multiset (HeckeSplitField L ℓ h4) :=
      ((minpoly K₀ x).map (algebraMap K₀ Ω₀)).roots.pmap Subtype.mk hmem_root
    have hprod_Ω : (minpoly K₀ x).map (algebraMap K₀ Ω₀) =
        (s.map fun a ↦ Polynomial.X - Polynomial.C (heckeSplitToClosure L ℓ h4 a)).prod := by
      have hmon : ((minpoly K₀ x).map (algebraMap K₀ Ω₀)).Monic :=
        (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
      have hfac := hsplit_Ω.eq_prod_roots_of_monic hmon
      rw [hfac]
      congr 1
      change _ = Multiset.map
        (fun a : ↥(heckeSplitIntermediate L ℓ h4) ↦ Polynomial.X - Polynomial.C a.1)
        (Multiset.pmap Subtype.mk ((minpoly K₀ x).map (algebraMap K₀ Ω₀)).roots hmem_root)
      rw [Multiset.map_pmap]
      exact (Multiset.pmap_eq_map _ _ _ _).symm
    have hmap_eq : ((minpoly K₀ x).map (algebraMap K₀ (HeckeSplitField L ℓ h4))).map
          (heckeSplitToClosure L ℓ h4).toRingHom =
        ((s.map fun a ↦ Polynomial.X - Polynomial.C a).prod).map
          (heckeSplitToClosure L ℓ h4).toRingHom := by
      rw [Polynomial.map_map, Polynomial.map_multiset_prod, Multiset.map_map]
      have hcomp : (heckeSplitToClosure L ℓ h4).toRingHom.comp
          (algebraMap K₀ (HeckeSplitField L ℓ h4)) = algebraMap K₀ Ω₀ := by
        ext c; exact (heckeSplitToClosure L ℓ h4).commutes c
      rw [hcomp, hprod_Ω]
      congr 1; ext a; simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hfac_KW : (minpoly K₀ x).map (algebraMap K₀ (HeckeSplitField L ℓ h4)) =
        (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod :=
      Polynomial.map_injective _ (heckeSplitToClosure L ℓ h4).injective hmap_eq
    rw [hfac_KW]
    exact Splits.multisetProd fun p hp ↦ by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hp
      exact Splits.X_sub_C a
  exact ⟨⟩

/-- The generic curve base-changed to `HeckeSplitField L ℓ h4`. -/
@[expose] def heckeSplitCurve (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    WeierstrassCurve (HeckeSplitField L ℓ h4) :=
  (y1GenericCurve L h4).map (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4))

instance instIsEllipticHeckeSplitCurve (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (heckeSplitCurve L ℓ h4).IsElliptic := by
  have : (y1GenericCurve L h4).IsElliptic := isElliptic_y1GenericCurve L h4
  dsimp only [heckeSplitCurve]
  infer_instance

/-- The tautological exact-order-`L` point on `heckeSplitCurve L ℓ h4`. -/
@[expose] def heckeSplitPoint (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (heckeSplitCurve L ℓ h4).toAffine.Point :=
  let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  (y1GenericPoint L h4).mapAlong
    (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4))
    (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4)).injective

theorem heckeSplitPoint_mem_exactOrder (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    (⟨heckeSplitCurve L ℓ h4, heckeSplitPoint L ℓ h4⟩ :
      PointedWeierstrassCurve (HeckeSplitField L ℓ h4)) ∈
      PointedWeierstrassCurve.exactOrder (HeckeSplitField L ℓ h4) L := by
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let _ : DecidableEq (Y1FunctionField ℚ L) := Classical.decEq _
  exact mapAlong_mem_exactOrder (algebraMap (Y1FunctionField ℚ L) (HeckeSplitField L ℓ h4))
    (y1GenericCurve L h4) (y1GenericPoint L h4) (y1GenericPoint_mem_exactOrder L h4)

/-- Every `ℓ`-torsion point of `heckeSplitCurve L ℓ h4` over `AlgebraicClosure` is rational over
`HeckeSplitField L ℓ h4`, so the `ℓ`-torsion group has order `ℓ ^ 2`. -/
theorem natCard_torsionBy_heckeSplitCurve (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Nat.card (AddSubgroup.torsionBy
      ((heckeSplitCurve L ℓ h4)⁄(HeckeSplitField L ℓ h4)).toAffine.Point (ℓ : ℤ)) = ℓ ^ 2 := by
  classical
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let K₀ := Y1FunctionField ℚ L
  let K_W := HeckeSplitField L ℓ h4
  let Ω₀ := AlgebraicClosure K₀
  let ι : K_W →+* Ω₀ := (heckeSplitToClosure L ℓ h4).toRingHom
  let EΩ := (y1GenericCurve L h4).map (algebraMap K₀ Ω₀)
  have hmap : (heckeSplitCurve L ℓ h4).map ι = EΩ := by
    dsimp only [heckeSplitCurve, EΩ]
    rw [WeierstrassCurve.map_map]; congr 1
  have : (y1GenericCurve L h4).IsElliptic := isElliptic_y1GenericCurve L h4
  have : EΩ.IsElliptic := inferInstance
  have hchar : ((ℓ : ℤ) : Ω₀) ≠ 0 := by
    have : CharZero Ω₀ :=
      charZero_of_injective_algebraMap ((algebraMap K₀ Ω₀).comp (algebraMap ℚ K₀)).injective
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hcard_Ω : Nat.card (AddSubgroup.torsionBy EΩ.toAffine.Point (ℓ : ℤ)) = ℓ ^ 2 := by
    simpa [Int.natAbs_natCast] using EΩ.natCard_torsionBy (n := (ℓ : ℤ)) hchar
  let toΩ : (heckeSplitCurve L ℓ h4).toAffine.Point →+ EΩ.toAffine.Point :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) hmap).toAddMonoidHom.comp
      { toFun := fun P ↦ P.mapAlong ι ι.injective
        map_zero' := Affine.Point.mapAlong_zero ι ι.injective
        map_add' := fun P Q ↦ Affine.Point.mapAlong_add ι ι.injective P Q }
  have htoΩ_inj : Function.Injective toΩ :=
    (AddEquiv.cast (M := fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) hmap).injective.comp
      (Affine.Point.mapAlong_injective ι ι.injective)
  have hbij : Function.Bijective
      (fun P : AddSubgroup.torsionBy (heckeSplitCurve L ℓ h4).toAffine.Point (ℓ : ℤ) ↦
        (⟨toΩ P.1, by
          rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
            AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero]⟩ :
          AddSubgroup.torsionBy EΩ.toAffine.Point (ℓ : ℤ))) := by
    refine ⟨fun P Q h ↦ Subtype.ext (htoΩ_inj (congrArg Subtype.val h)), fun Q ↦ ?_⟩
    rcases Q with ⟨Q, hQ⟩
    have hQ_nsmul : ℓ • Q = 0 := AddSubgroup.torsionBy.nsmul_iff.mp hQ
    cases Q with
    | zero =>
      refine ⟨⟨0, zero_mem _⟩, Subtype.ext ?_⟩
      change toΩ 0 = Affine.Point.zero
      rw [map_zero]; rfl
    | some x y hns =>
      have hx_mem : x ∈ heckeSplitIntermediate L ℓ h4 :=
        IntermediateField.subset_adjoin _ _
          ⟨.some x y hns, hQ_nsmul, Or.inl (Affine.Point.xCoord_some hns).symm⟩
      have hy_mem : y ∈ heckeSplitIntermediate L ℓ h4 :=
        IntermediateField.subset_adjoin _ _
          ⟨.some x y hns, hQ_nsmul, Or.inr (Affine.Point.yCoord_some hns).symm⟩
      let x' : K_W := ⟨x, hx_mem⟩
      let y' : K_W := ⟨y, hy_mem⟩
      have hns' : (heckeSplitCurve L ℓ h4).toAffine.Nonsingular x' y' := by
        rw [← Affine.map_nonsingular (heckeSplitCurve L ℓ h4).toAffine ι.injective x' y']
        have hmap' : (heckeSplitCurve L ℓ h4).toAffine.map ι = EΩ.toAffine :=
          congrArg WeierstrassCurve.toAffine hmap
        rw [hmap']
        exact hns
      let P' : (heckeSplitCurve L ℓ h4).toAffine.Point := .some x' y' hns'
      have htoP : toΩ P' = .some x y hns := by
        have hcast : ∀ {E₁ E₂ : WeierstrassCurve Ω₀} (he : E₁ = E₂) {u v : Ω₀}
            (huv : E₁.toAffine.Nonsingular u v),
            cast (congrArg (fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) he) (.some u v huv) =
              .some u v (he ▸ huv) := by
          intro E₁ E₂ he u v huv; subst he; rfl
        change cast (congrArg (fun V : WeierstrassCurve Ω₀ ↦ V.toAffine.Point) hmap)
          (P'.mapAlong ι ι.injective) = .some x y hns
        rw [Affine.Point.mapAlong_some ι ι.injective hns', hcast hmap]
        rfl
      have hP'_tor : P' ∈ AddSubgroup.torsionBy (heckeSplitCurve L ℓ h4).toAffine.Point (ℓ : ℤ) :=
        by
        rw [AddSubgroup.torsionBy.nsmul_iff]
        apply htoΩ_inj
        rw [map_nsmul, map_zero, htoP]
        exact hQ_nsmul
      exact ⟨⟨P', hP'_tor⟩, Subtype.ext htoP⟩
  have heq1 : Nat.card (AddSubgroup.torsionBy (heckeSplitCurve L ℓ h4).toAffine.Point (ℓ : ℤ)) =
      ℓ ^ 2 := (Nat.card_congr (Equiv.ofBijective _ hbij)).trans hcard_Ω
  let eSelf := Affine.Point.equivBaseChangeSelf (heckeSplitCurve L ℓ h4).toAffine
  let eTor : AddSubgroup.torsionBy (heckeSplitCurve L ℓ h4).toAffine.Point (ℓ : ℤ) ≃
      AddSubgroup.torsionBy ((heckeSplitCurve L ℓ h4)⁄K_W).toAffine.Point (ℓ : ℤ) :=
    { toFun := fun P ↦ ⟨eSelf P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
      invFun := fun P ↦ ⟨eSelf.symm P.1, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.2, map_zero])⟩
      left_inv := fun P ↦ Subtype.ext (eSelf.symm_apply_apply P.1)
      right_inv := fun P ↦ Subtype.ext (eSelf.apply_symm_apply P.1) }
  exact (Nat.card_congr eTor).symm.trans heq1

/-- The cyclic subgroups of prime order `ℓ` on `(heckeSplitCurve L ℓ h4)⁄(HeckeSplitField L ℓ h4)`.
-/
abbrev HeckeCycSubgroups (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) : Type :=
  {H : AddSubgroup ((heckeSplitCurve L ℓ h4)⁄(HeckeSplitField L ℓ h4)).toAffine.Point //
    Finite H ∧ Nat.card H = ℓ}

theorem finite_heckeCycSubgroups (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Finite (HeckeCycSubgroups L ℓ h4) := by
  classical
  let E := heckeSplitCurve L ℓ h4
  let K_W := HeckeSplitField L ℓ h4
  have hfin_tor : Finite (AddSubgroup.torsionBy (E⁄K_W).toAffine.Point (ℓ : ℤ)) := by
    have hcard := natCard_torsionBy_heckeSplitCurve L ℓ h4 hℓ
    exact Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hℓ.ne_zero)
  have hinj : Function.Injective (fun H : HeckeCycSubgroups L ℓ h4 ↦
      ({P : AddSubgroup.torsionBy (E⁄K_W).toAffine.Point (ℓ : ℤ) | P.1 ∈ H.1} :
        Set (AddSubgroup.torsionBy (E⁄K_W).toAffine.Point (ℓ : ℤ)))) := by
    intro H₁ H₂ hEq
    apply Subtype.ext; ext P
    constructor
    · intro hP
      have htor : P ∈ AddSubgroup.torsionBy (E⁄K_W).toAffine.Point (ℓ : ℤ) := by
        have : Finite H₁.1 := H₁.2.1
        rw [AddSubgroup.torsionBy.nsmul_iff]
        have h1 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H₁.1) (x := ⟨P, hP⟩))
        rw [H₁.2.2] at h1
        simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h1
      have := Set.ext_iff.mp hEq ⟨P, htor⟩
      exact this.mp hP
    · intro hP
      have htor : P ∈ AddSubgroup.torsionBy (E⁄K_W).toAffine.Point (ℓ : ℤ) := by
        have : Finite H₂.1 := H₂.2.1
        rw [AddSubgroup.torsionBy.nsmul_iff]
        have h2 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H₂.1) (x := ⟨P, hP⟩))
        rw [H₂.2.2] at h2
        simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h2
      have := Set.ext_iff.mp hEq ⟨P, htor⟩
      exact this.mpr hP
  exact Finite.of_injective _ hinj

/-- There are precisely `ℓ + 1` cyclic subgroups of prime order `ℓ` on `heckeSplitCurve L ℓ h4`. -/
theorem natCard_heckeCycSubgroups (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L) (hℓ : ℓ.Prime) :
    Nat.card (HeckeCycSubgroups L ℓ h4) = ℓ + 1 := by
  classical
  let E := heckeSplitCurve L ℓ h4
  let K_W := HeckeSplitField L ℓ h4
  let T := AddSubgroup.torsionBy (E⁄K_W).toAffine.Point (ℓ : ℤ)
  have hT_card : Nat.card T = ℓ ^ 2 := natCard_torsionBy_heckeSplitCurve L ℓ h4 hℓ
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hT_card]; exact pow_ne_zero 2 hℓ.ne_zero)
  have : Finite (HeckeCycSubgroups L ℓ h4) := finite_heckeCycSubgroups L ℓ h4 hℓ
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (HeckeCycSubgroups L ℓ h4) := Fintype.ofFinite _
  have hord_ne (P : T) (hP : P ≠ 0) : addOrderOf P.1 = ℓ := by
    have hkill : ℓ • P.1 = 0 := AddSubgroup.torsionBy.nsmul_iff.mp P.2
    have hdvd : addOrderOf P.1 ∣ ℓ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
    rcases (Nat.dvd_prime hℓ).mp hdvd with h1 | hEq
    · have h0 := addOrderOf_nsmul_eq_zero P.1
      rw [h1, one_nsmul] at h0
      exact absurd (Subtype.ext h0) hP
    · exact hEq
  let f : {P : T // P ≠ 0} → HeckeCycSubgroups L ℓ h4 := fun P ↦
    ⟨AddSubgroup.zmultiples P.1.1, by
      have hord := hord_ne P.1 P.2
      have hcard : Nat.card (AddSubgroup.zmultiples P.1.1) = ℓ := by
        rw [Nat.card_zmultiples, hord]
      exact ⟨Nat.finite_of_card_ne_zero (by rw [hcard]; exact hℓ.ne_zero), hcard⟩⟩
  have hfib_card (H : HeckeCycSubgroups L ℓ h4) :
      (Finset.univ.filter (fun P : {P : T // P ≠ 0} ↦ f P = H)).card = ℓ - 1 := by
    have : Finite H.1 := H.2.1
    let _ : Fintype H.1 := Fintype.ofFinite H.1
    have hHcard : Fintype.card H.1 = ℓ := by rw [← Nat.card_eq_fintype_card]; exact H.2.2
    have hmem_T (Q : H.1) : Q.1 ∈ AddSubgroup.torsionBy (E⁄K_W).toAffine.Point (ℓ : ℤ) := by
      rw [AddSubgroup.torsionBy.nsmul_iff]
      have h1 := congrArg Subtype.val (card_nsmul_eq_zero' (G := H.1) (x := Q))
      rw [H.2.2] at h1
      simpa only [AddSubgroup.coe_nsmul, ZeroMemClass.coe_zero] using h1
    have hgen_H (Q : H.1) (hQ : Q ≠ 0) : AddSubgroup.zmultiples Q.1 = H.1 := by
      have hle : AddSubgroup.zmultiples Q.1 ≤ H.1 := AddSubgroup.zmultiples_le.mpr Q.2
      have hord : addOrderOf Q.1 = ℓ := hord_ne ⟨Q.1, hmem_T Q⟩ fun h0 ↦
        hQ (Subtype.ext (congrArg (Subtype.val : T → _) h0))
      have hc : Nat.card (AddSubgroup.zmultiples Q.1) = ℓ := by rw [Nat.card_zmultiples, hord]
      exact AddSubgroup.eq_of_le_of_card_ge hle (by rw [H.2.2, hc])
    let e : {P : {P : T // P ≠ 0} // f P = H} ≃ {Q : H.1 // Q ≠ 0} :=
      { toFun := fun P ↦ ⟨⟨P.1.1.1, by
          rw [← congrArg Subtype.val P.2]; exact AddSubgroup.mem_zmultiples _⟩,
          fun h0 ↦ P.1.2 (Subtype.ext (congrArg (Subtype.val : H.1 → _) h0))⟩
        invFun := fun Q ↦ ⟨⟨⟨Q.1.1, hmem_T Q.1⟩,
          fun h0 ↦ Q.2 (Subtype.ext (congrArg (Subtype.val : T → _) h0))⟩,
          Subtype.ext (hgen_H Q.1 Q.2)⟩
        left_inv := fun P ↦ Subtype.ext (Subtype.ext (Subtype.ext rfl))
        right_inv := fun Q ↦ Subtype.ext (Subtype.ext rfl) }
    calc (Finset.univ.filter (fun P : {P : T // P ≠ 0} ↦ f P = H)).card
        = Fintype.card {P : {P : T // P ≠ 0} // f P = H} := (Fintype.card_subtype _).symm
      _ = Fintype.card {Q : H.1 // Q ≠ 0} := Fintype.card_congr e
      _ = Fintype.card H.1 - 1 := by simp [Fintype.card_subtype_compl]
      _ = ℓ - 1 := by rw [hHcard]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  have hLHS : Fintype.card {P : T // P ≠ 0} = ℓ ^ 2 - 1 := by
    have hTc : Fintype.card T = ℓ ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hT_card
    simp [Fintype.card_subtype_compl, hTc]
  have hRHS : ∑ H : HeckeCycSubgroups L ℓ h4,
      (Finset.univ.filter (fun P : {P : T // P ≠ 0} ↦ f P = H)).card =
      Fintype.card (HeckeCycSubgroups L ℓ h4) * (ℓ - 1) := by
    simp [hfib_card, Finset.sum_const]
  rw [Finset.card_univ, hLHS, hRHS] at hsum
  have hfac : ℓ ^ 2 - 1 = (ℓ + 1) * (ℓ - 1) := by
    have h1 := hℓ.one_lt
    zify [Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hℓ.ne_zero), Nat.le_of_lt h1]
    ring
  rw [hfac] at hsum
  have hpos : 0 < ℓ - 1 := Nat.sub_pos_of_lt hℓ.one_lt
  rw [Nat.card_eq_fintype_card]
  exact (Nat.mul_right_cancel hpos hsum).symm

/-- Action of a field automorphism `σ : K_W ≃ₐ[K₀] K_W` on `HeckeCycSubgroups L ℓ h4`. -/
def heckeCycSubgroupPerm (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (σ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4) :
    Equiv.Perm (HeckeCycSubgroups L ℓ h4) := by
  classical
  have : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
  let K_W := HeckeSplitField L ℓ h4
  let E := heckeSplitCurve L ℓ h4
  have hmap (τ : K_W ≃ₐ[Y1FunctionField ℚ L] K_W) : E.map τ.toRingHom = E := by
    dsimp only [E, heckeSplitCurve]
    rw [WeierstrassCurve.map_map]; congr 1
    ext c; exact τ.commutes c
  let act (τ : K_W ≃ₐ[Y1FunctionField ℚ L] K_W) (H : HeckeCycSubgroups L ℓ h4) :
      HeckeCycSubgroups L ℓ h4 :=
    let eCast : ((E.map τ.toRingHom)⁄K_W).toAffine.Point ≃+ (E⁄K_W).toAffine.Point :=
      AddEquiv.cast (M := fun V : WeierstrassCurve K_W ↦ (V⁄K_W).toAffine.Point) (hmap τ)
    ⟨(subgroupMapAlong E τ.toRingHom H.1).map eCast.toAddMonoidHom, by
      have : Finite H.1 := H.2.1
      let eqv : subgroupMapAlong E τ.toRingHom H.1 ≃+
          (subgroupMapAlong E τ.toRingHom H.1).map eCast.toAddMonoidHom :=
        AddEquiv.ofBijective
          ({ toFun := fun Q ↦ ⟨eCast Q.1, ⟨Q.1, Q.2, rfl⟩⟩
             map_zero' := Subtype.ext (map_zero _)
             map_add' := fun Q₁ Q₂ ↦ Subtype.ext (map_add _ _ _) } :
            subgroupMapAlong E τ.toRingHom H.1 →+
              (subgroupMapAlong E τ.toRingHom H.1).map eCast.toAddMonoidHom)
          ⟨fun Q₁ Q₂ h ↦ Subtype.ext (eCast.injective (congrArg Subtype.val h)),
            by rintro ⟨_, ⟨Q, hQ, rfl⟩⟩; exact ⟨⟨Q, hQ⟩, rfl⟩⟩
      refine ⟨Finite.of_equiv _ eqv.toEquiv, ?_⟩
      exact (Nat.card_congr eqv.toEquiv).symm.trans
        ((natCard_subgroupMapAlong E τ.toRingHom H.1).trans H.2.2)⟩
  have hact_inv (τ : K_W ≃ₐ[Y1FunctionField ℚ L] K_W) (H : HeckeCycSubgroups L ℓ h4) :
      act τ.symm (act τ H) = H := by
    apply Subtype.ext; ext P
    have hcomp_pt : ∀ Q : (E⁄K_W).toAffine.Point,
        (AddEquiv.cast (M := fun V : WeierstrassCurve K_W ↦ (V⁄K_W).toAffine.Point) (hmap τ.symm))
          (baseChangeSelfMapAlong E τ.symm.toRingHom
            ((AddEquiv.cast (M := fun V : WeierstrassCurve K_W ↦ (V⁄K_W).toAffine.Point) (hmap τ))
              (baseChangeSelfMapAlong E τ.toRingHom Q))) = Q := by
      intro Q
      set R := (Affine.Point.equivBaseChangeSelf E.toAffine).symm Q
      have hQ : Q = Affine.Point.equivBaseChangeSelf E.toAffine R :=
        ((Affine.Point.equivBaseChangeSelf E.toAffine).apply_symm_apply Q).symm
      rw [hQ, baseChangeSelfMapAlong_equivBaseChangeSelf]
      have hcast_eq : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂) (S : E₁.toAffine.Point),
          AddEquiv.cast (M := fun V : WeierstrassCurve K_W ↦ (V⁄K_W).toAffine.Point) he
              (Affine.Point.equivBaseChangeSelf E₁.toAffine S) =
            Affine.Point.equivBaseChangeSelf E₂.toAffine
              (cast (congrArg (fun V : WeierstrassCurve K_W ↦ V.toAffine.Point) he) S) := by
        intro E₁ E₂ he S; subst he; rfl
      rw [hcast_eq (hmap τ), baseChangeSelfMapAlong_equivBaseChangeSelf, hcast_eq (hmap τ.symm)]
      congr 1
      have hcast_map : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂) (S : E₁.toAffine.Point),
          (cast (congrArg (fun V : WeierstrassCurve K_W ↦ V.toAffine.Point) he) S).mapAlong
              τ.symm.toRingHom τ.symm.injective =
            cast (congrArg (fun V : WeierstrassCurve K_W ↦ (V.map τ.symm.toRingHom).toAffine.Point)
              he) (S.mapAlong τ.symm.toRingHom τ.symm.injective) := by
        intro E₁ E₂ he S; subst he; rfl
      rw [hcast_map (hmap τ)]
      cases R with
      | zero =>
        have hcz : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂),
            cast (congrArg (fun V : WeierstrassCurve K_W ↦ V.toAffine.Point) he)
              (0 : E₁.toAffine.Point) = 0 := by intro E₁ E₂ he; subst he; rfl
        have hcz' : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂),
            cast (congrArg (fun V : WeierstrassCurve K_W ↦ (V.map τ.symm.toRingHom).toAffine.Point)
              he) (0 : (E₁.map τ.symm.toRingHom).toAffine.Point) = 0 := by
          intro E₁ E₂ he; subst he; rfl
        have h0a : Affine.Point.mapAlong τ.toRingHom τ.injective (0 : E.toAffine.Point) = 0 :=
          Affine.Point.mapAlong_zero τ.toRingHom τ.injective
        have h0b : Affine.Point.mapAlong τ.symm.toRingHom τ.symm.injective
            (0 : (E.map τ.toRingHom).toAffine.Point) = 0 :=
          Affine.Point.mapAlong_zero τ.symm.toRingHom τ.symm.injective
        change cast _ (cast _ (Affine.Point.mapAlong τ.symm.toRingHom τ.symm.injective
          (Affine.Point.mapAlong τ.toRingHom τ.injective (0 : E.toAffine.Point)))) = 0
        rw [h0a, h0b, hcz' (hmap τ), hcz (hmap τ.symm)]
      | some rx ry hr =>
        have hcs : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂) {u v : K_W}
            (huv : E₁.toAffine.Nonsingular u v),
            cast (congrArg (fun V : WeierstrassCurve K_W ↦ V.toAffine.Point) he) (.some u v huv) =
              .some u v (he ▸ huv) := by intro E₁ E₂ he u v huv; subst he; rfl
        have hcs' : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂) {u v : K_W}
            (huv : (E₁.map τ.symm.toRingHom).toAffine.Nonsingular u v),
            cast (congrArg (fun V : WeierstrassCurve K_W ↦ (V.map τ.symm.toRingHom).toAffine.Point)
              he) (.some u v huv) = .some u v (he ▸ huv) := by
          intro E₁ E₂ he u v huv; subst he; rfl
        have h1 := Affine.Point.mapAlong_some (W := E.toAffine) τ.toRingHom τ.toRingHom.injective hr
        have hr1 : (E.toAffine.map τ.toRingHom).Nonsingular (τ.toRingHom rx) (τ.toRingHom ry) :=
          (Affine.map_nonsingular E.toAffine τ.toRingHom.injective rx ry).mpr hr
        have h2 := Affine.Point.mapAlong_some (W := E.toAffine.map τ.toRingHom)
          τ.symm.toRingHom τ.symm.toRingHom.injective hr1
        change cast _ (cast _ (Affine.Point.mapAlong τ.symm.toRingHom τ.symm.toRingHom.injective
          (Affine.Point.mapAlong τ.toRingHom τ.toRingHom.injective
            (Affine.Point.some rx ry hr)))) = Affine.Point.some rx ry hr
        rw [h1, h2, hcs' (hmap τ), hcs (hmap τ.symm)]
        simp only [AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          AlgEquiv.symm_apply_apply]
    simp only [act, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    have hsm_iff : ∀ (ρ : K_W ≃ₐ[Y1FunctionField ℚ L] K_W)
        (Φ : AddSubgroup (E⁄K_W).toAffine.Point) (A : ((E.map ρ.toRingHom)⁄K_W).toAffine.Point),
        A ∈ subgroupMapAlong E ρ.toRingHom Φ ↔
          ∃ Q ∈ Φ, baseChangeSelfMapAlong E ρ.toRingHom Q = A := by
      intro ρ Φ A
      constructor
      · intro hA
        have hA' : A = Affine.Point.equivBaseChangeSelf (E.map ρ.toRingHom).toAffine
            ((Affine.Point.equivBaseChangeSelf (E.map ρ.toRingHom).toAffine).symm A) :=
          ((Affine.Point.equivBaseChangeSelf _).apply_symm_apply A).symm
        set S := (Affine.Point.equivBaseChangeSelf (E.map ρ.toRingHom).toAffine).symm A
        let S₀ : E.toAffine.Point :=
          cast (congrArg (fun V : WeierstrassCurve K_W ↦ V.toAffine.Point) (hmap ρ.symm))
            (cast (congrArg (fun V : WeierstrassCurve K_W ↦ (V.map ρ.symm.toRingHom).toAffine.Point)
              (hmap ρ)) (S.mapAlong ρ.symm.toRingHom ρ.symm.injective))
        have hS_eq : S₀.mapAlong ρ.toRingHom ρ.injective = S := by
          cases hS : S with
          | zero =>
            have h0a : Affine.Point.mapAlong ρ.symm.toRingHom ρ.symm.injective
                (0 : (E.map ρ.toRingHom).toAffine.Point) = 0 :=
              Affine.Point.mapAlong_zero _ _
            have h0b : Affine.Point.mapAlong ρ.toRingHom ρ.injective
                (0 : E.toAffine.Point) = 0 :=
              Affine.Point.mapAlong_zero _ _
            have hcz : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂),
                cast (congrArg (fun V : WeierstrassCurve K_W ↦ V.toAffine.Point) he)
                  (0 : E₁.toAffine.Point) = 0 := by intro E₁ E₂ he; subst he; rfl
            have hcz' : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂),
                cast (congrArg (fun V : WeierstrassCurve K_W ↦
                  (V.map ρ.symm.toRingHom).toAffine.Point) he)
                  (0 : (E₁.map ρ.symm.toRingHom).toAffine.Point) = 0 := by
              intro E₁ E₂ he; subst he; rfl
            dsimp only [S₀]; rw [hS]
            change Affine.Point.mapAlong ρ.toRingHom ρ.injective
              (cast _ (cast _ (Affine.Point.mapAlong ρ.symm.toRingHom ρ.symm.injective
                (0 : (E.map ρ.toRingHom).toAffine.Point)))) = 0
            rw [h0a, hcz' (hmap ρ), hcz (hmap ρ.symm), h0b]
          | some sx sy hs =>
            have hs1 := Affine.Point.mapAlong_some (W := (E.map ρ.toRingHom).toAffine)
              ρ.symm.toRingHom ρ.symm.injective hs
            have hcs : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂) {u v : K_W}
                (huv : E₁.toAffine.Nonsingular u v),
                cast (congrArg (fun V : WeierstrassCurve K_W ↦ V.toAffine.Point) he)
                  (.some u v huv) = .some u v (he ▸ huv) := by
              intro E₁ E₂ he u v huv; subst he; rfl
            have hcs' : ∀ {E₁ E₂ : WeierstrassCurve K_W} (he : E₁ = E₂) {u v : K_W}
                (huv : (E₁.map ρ.symm.toRingHom).toAffine.Nonsingular u v),
                cast (congrArg (fun V : WeierstrassCurve K_W ↦
                  (V.map ρ.symm.toRingHom).toAffine.Point) he) (.some u v huv) =
                  .some u v (he ▸ huv) := by intro E₁ E₂ he u v huv; subst he; rfl
            dsimp only [S₀]; rw [hS]
            change Affine.Point.mapAlong ρ.toRingHom ρ.toRingHom.injective
              (cast _ (cast _ (Affine.Point.mapAlong ρ.symm.toRingHom ρ.symm.toRingHom.injective
                (Affine.Point.some sx sy hs)))) = Affine.Point.some sx sy hs
            rw [hs1, hcs' (hmap ρ), hcs (hmap ρ.symm)]
            rw [Affine.Point.mapAlong_some (W := E.toAffine) ρ.toRingHom ρ.toRingHom.injective]
            simp only [AlgEquiv.coe_toRingEquiv, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
              AlgEquiv.apply_symm_apply]
        refine ⟨Affine.Point.equivBaseChangeSelf E.toAffine S₀, ?_, ?_⟩
        · rw [← mem_subgroupMapAlong_iff E ρ.toRingHom Φ S₀, hS_eq, ← hA']
          exact hA
        · rw [baseChangeSelfMapAlong_equivBaseChangeSelf, hS_eq, ← hA']
      · rintro ⟨Q, hQ, rfl⟩
        set R₀ := (Affine.Point.equivBaseChangeSelf E.toAffine).symm Q
        have hQeq : Q = Affine.Point.equivBaseChangeSelf E.toAffine R₀ :=
          ((Affine.Point.equivBaseChangeSelf E.toAffine).apply_symm_apply Q).symm
        rw [hQeq, baseChangeSelfMapAlong_equivBaseChangeSelf, mem_subgroupMapAlong_iff]
        rwa [← hQeq]
    constructor
    · rintro ⟨a₁, ha₁, rfl⟩
      obtain ⟨a₂, ⟨a₃, ha₃, rfl⟩, rfl⟩ := (hsm_iff τ.symm _ _).mp ha₁
      obtain ⟨Q, hQ, rfl⟩ := (hsm_iff τ _ _).mp ha₃
      simpa only [AddEquiv.coe_toAddMonoidHom, hcomp_pt Q] using hQ
    · intro hP
      refine ⟨baseChangeSelfMapAlong E τ.symm.toRingHom
        ((AddEquiv.cast (M := fun V : WeierstrassCurve K_W ↦ (V⁄K_W).toAffine.Point) (hmap τ))
          (baseChangeSelfMapAlong E τ.toRingHom P)), ?_, hcomp_pt P⟩
      exact (hsm_iff τ.symm _ _).mpr ⟨_, ⟨_, (hsm_iff τ _ _).mpr ⟨P, hP, rfl⟩, rfl⟩, rfl⟩
  exact
    { toFun := act σ
      invFun := act σ.symm
      left_inv := hact_inv σ
      right_inv := hact_inv σ.symm }

theorem heckeCycSubgroupPerm_val (L ℓ : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (σ : let _ : IsDomain (Y1CoordRing ℚ L) := isDomain_y1CoordRing_rat L h4
      HeckeSplitField L ℓ h4 ≃ₐ[Y1FunctionField ℚ L] HeckeSplitField L ℓ h4)
    (H : HeckeCycSubgroups L ℓ h4) :
    have hE : (heckeSplitCurve L ℓ h4).map σ.toRingHom = heckeSplitCurve L ℓ h4 := by
      dsimp only [heckeSplitCurve]; rw [WeierstrassCurve.map_map]; congr 1
      ext c; exact σ.commutes c
    (heckeCycSubgroupPerm L ℓ h4 σ H).1 =
      (subgroupMapAlong (heckeSplitCurve L ℓ h4) σ.toRingHom H.1).map
        (AddEquiv.cast (M := fun V : WeierstrassCurve (HeckeSplitField L ℓ h4) ↦
          (V⁄(HeckeSplitField L ℓ h4)).toAffine.Point) hE).toAddMonoidHom := by
  dsimp only [heckeCycSubgroupPerm]; rfl

end SplittingField


end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
