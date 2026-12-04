/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.PuncturedDiscDescent

/-!
# Formal Cusp Completion Isomorphism for `X₁(L)` over `ℤ[1/L, ζ_L]`

Building on `CuspFormalCompletion` and `PuncturedDiscDescent`, this module constructs the
`v_c`-expansion homomorphisms
`y1InfRingCycloCuspHom L h4 c : Y1InfRingCyclo L h4 →ₐ[D[X]] TateBranchSeries D (cuspWidth c)`
for every cusp `c : CuspIndex L` (`D := CycloBase L = ℤ[1/L, ζ_L]`) and proves the formal
cusp completion isomorphism

```
D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4 ≃ₐ[D⟦X⟧] (c : CuspIndex L) → TateBranchSeries D (cuspWidth c).
```

## Main definitions and results

* `tateCuspHomCyclo`, `y1InfRingCycloCuspHom`: extension of the `v_c`-expansion at cusp `c` from
  `Y1CoordRing D L` across the overlap localization to `Y1InfRingCyclo L h4`.
* `y1InfRingCycloCompletionHom`: the `D⟦X⟧`-algebra homomorphism from
  `D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4` to the product of formal cusp branches.
* `y1InfRingCycloTensorPowerSeriesEquiv`: the formal cusp completion isomorphism over `D⟦X⟧`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics 349, Springer, 1973, Chapitre VII.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 8.
-/

public noncomputable section

open scoped Polynomial PowerSeries NumberField TensorProduct
open CategoryTheory AlgebraicGeometry TauCeti

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

/-! ### Section 2: Cyclotomic Cusp Expansion Homomorphisms on `Y1InfRingCyclo` -/

section CuspHomomorphisms

/-- Cyclotomic lift `Y1CoordRing D L →ₐ[D] PowerSeriesLoc D` of `tateCuspHom L h4 c`. -/
def tateCuspHomCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    Y1CoordRing (CycloBase L) L →ₐ[CycloBase L] PowerSeriesLoc (CycloBase L) :=
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  let eBC := y1CoordRingBaseChangeEquiv R D L h4 hLR
  have hRS_eq : algebraMap R S = (algebraMap D S).comp (algebraMap R D) :=
    IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext_int _ _)
  let _ := IsScalarTower.of_algebraMap_eq' hRS_eq
  let liftD : D ⊗[R] Y1CoordRing R L →ₐ[D] S :=
    Algebra.TensorProduct.lift (Algebra.ofId D S) (tateCuspHom L h4 c)
      (fun _ _ ↦ Commute.all _ _)
  liftD.comp eBC.symm.toAlgHom

theorem tateCuspHomCyclo_map (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L)
    (y : Y1CoordRing (Localization.Away (L : ℤ)) L) :
    tateCuspHomCyclo L h4 c (y1CoordRingMap (awayIntToCycloBase L) L h4 y) =
      tateCuspHom L h4 c y := by
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  let eBC := y1CoordRingBaseChangeEquiv R D L h4 hLR
  have hRS_eq : algebraMap R S = (algebraMap D S).comp (algebraMap R D) :=
    IsLocalization.ringHom_ext (Submonoid.powers (L : ℤ)) (RingHom.ext_int _ _)
  let _ := IsScalarTower.of_algebraMap_eq' hRS_eq
  have h1 : eBC.symm (y1CoordRingMap (awayIntToCycloBase L) L h4 y) = 1 ⊗ₜ[R] y := by
    apply eBC.injective
    rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
    rfl
  unfold tateCuspHomCyclo
  change Algebra.TensorProduct.lift (Algebra.ofId D S) (tateCuspHom L h4 c)
      (fun _ _ ↦ Commute.all _ _) (eBC.symm (y1CoordRingMap (awayIntToCycloBase L) L h4 y)) = _
  rw [h1, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

@[simp]
theorem tateCuspHomCyclo_y1JInvariant (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    tateCuspHomCyclo L h4 c (y1JInvariant (CycloBase L) L) =
      (tateCurveOverLoc (CycloBase L) (cuspWidth c : ℕ)).j := by
  rw [← y1CoordRingMap_y1JInvariant (awayIntToCycloBase L) L h4, tateCuspHomCyclo_map]
  exact tateCuspHom_y1JInvariant L h4 c

/-- Compatibility of `tateCuspHomCyclo` with `expandLoc`, `rescaleLocAut`, and
`tateSignedClassifyingHomCyclo`. -/
theorem rescaleLocAut_expandLoc_tateCuspHomCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (c : CuspIndex L) (k : ZMod L) (y : Y1CoordRing (CycloBase L) L) :
    rescaleLocAut L k (expandLoc (cuspStabCard c : ℕ) (tateCuspHomCyclo L h4 c y)) =
      tateSignedClassifyingHomCyclo L h4 (k +ᵥ c.out) y := by
  let R := Localization.Away (L : ℤ)
  let D := CycloBase L
  let S := PowerSeriesLoc D
  let s : ℕ := cuspStabCard c
  let _ : Algebra R D := (awayIntToCycloBase L).toAlgebra
  have hLR : IsUnit (L : R) := by
    simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R) (L : ℤ)
  let eBC := y1CoordRingBaseChangeEquiv R D L h4 hLR
  let φ₁ : Y1CoordRing D L →+* S :=
    ((rescaleLocAut L k).toRingHom.comp (expandLoc s)).comp (tateCuspHomCyclo L h4 c).toRingHom
  let φ₂ : Y1CoordRing D L →+* S := (tateSignedClassifyingHomCyclo L h4 (k +ᵥ c.out)).toRingHom
  have hEq : φ₁.comp eBC.toRingHom = φ₂.comp eBC.toRingHom := by
    apply Algebra.TensorProduct.ringHom_ext
    · ext d
      have h1 : eBC (d ⊗ₜ[R] (1 : Y1CoordRing R L)) = algebraMap D (Y1CoordRing D L) d := by
        rw [y1CoordRingBaseChangeEquiv_tmul, map_one, mul_one]
      change rescaleLocAut L k (expandLoc s (tateCuspHomCyclo L h4 c (eBC (d ⊗ₜ[R] 1)))) =
        tateSignedClassifyingHomCyclo L h4 (k +ᵥ c.out) (eBC (d ⊗ₜ[R] 1))
      rw [h1, (tateCuspHomCyclo L h4 c).commutes, (tateSignedClassifyingHomCyclo L h4 _).commutes]
      change rescaleLocAut L k (expandLoc s (algebraMap D⟦X⟧ S (PowerSeries.C d))) =
        algebraMap D⟦X⟧ S (PowerSeries.C d)
      rw [expandLoc_algebraMap, PowerSeries.expand_C, rescaleLocAut_algebraMap]
      congr 1
      ext n
      rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with hn <;> simp [hn]
    · ext y₀
      have hmap : eBC ((1 : D) ⊗ₜ[R] y₀) = y1CoordRingMap (awayIntToCycloBase L) L h4 y₀ := by
        rw [y1CoordRingBaseChangeEquiv_tmul, map_one, one_mul]
        rfl
      change rescaleLocAut L k (expandLoc s (tateCuspHomCyclo L h4 c (eBC ((1 : D) ⊗ₜ[R] y₀)))) =
        tateSignedClassifyingHomCyclo L h4 (k +ᵥ c.out) (eBC ((1 : D) ⊗ₜ[R] y₀))
      rw [hmap, tateCuspHomCyclo_map, tateSignedClassifyingHomCyclo_map, expandLoc_tateCuspHom]
      have hr := RingHom.congr_fun (tateClassifyingHom_rescale L h4 k c.out.out) y₀
      change rescaleLocAut L k (tateClassifyingHom L h4 c.out.out y₀) =
        tateClassifyingHom L h4 (zmodActExactOrder k c.out.out) y₀ at hr
      rw [hr]
      have hq : k +ᵥ c.out = ⟦zmodActExactOrder k c.out.out⟧ := by
        conv_lhs => rw [← Quotient.out_eq c.out]
        rfl
      rw [hq, tateSignedClassifyingHom_mk]
  have h1 := RingHom.congr_fun hEq (eBC.symm y)
  change φ₁ (eBC (eBC.symm y)) = φ₂ (eBC (eBC.symm y)) at h1
  rwa [eBC.apply_symm_apply] at h1

/-- Canonical overlap equivalence over `D = CycloBase L` selected from
`exists_y1InfRingCyclo_away_equiv_y1CoordRing_away`. -/
def y1InfCycloOverlapEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    Localization.Away (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X) ≃ₐ[D]
      Localization.Away (y1JInvariant D L) :=
  (exists_y1InfRingCyclo_away_equiv_y1CoordRing_away L h4).choose

theorem y1InfCycloOverlapEquiv_X_mul_j (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D (Y1InfRingCyclo L h4) :=
      ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
    y1InfCycloOverlapEquiv L h4
        (algebraMap (Y1InfRingCyclo L h4)
          (Localization.Away (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X))
          (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X)) *
      algebraMap (Y1CoordRing D L) (Localization.Away (y1JInvariant D L)) (y1JInvariant D L) = 1 :=
  (exists_y1InfRingCyclo_away_equiv_y1CoordRing_away L h4).choose_spec

/-- Lift of `tateCuspHomCyclo L h4 c` to `Localization.Away (y1JInvariant D L)`. -/
def tateCuspHomCycloAway (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    Localization.Away (y1JInvariant (CycloBase L) L) →ₐ[CycloBase L]
      PowerSeriesLoc (CycloBase L) :=
  let D := CycloBase L
  have hj_unit : IsUnit (tateCuspHomCyclo L h4 c (y1JInvariant D L)) := by
    rw [tateCuspHomCyclo_y1JInvariant]
    exact isUnit_iff_exists_inv'.mpr ⟨_, tateCurveOverLoc_mul_reciprocalJ D (cuspWidth c : ℕ)⟩
  let liftR : Localization.Away (y1JInvariant D L) →+* PowerSeriesLoc D :=
    IsLocalization.Away.lift (y1JInvariant D L) (g := (tateCuspHomCyclo L h4 c).toRingHom) hj_unit
  { liftR with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply D (Y1CoordRing D L) (Localization.Away (y1JInvariant D L))]
      exact (IsLocalization.Away.lift_eq (y1JInvariant D L) hj_unit
        (algebraMap D (Y1CoordRing D L) a)).trans ((tateCuspHomCyclo L h4 c).commutes a) }

theorem tateCuspHomCycloAway_algebraMap (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L)
    (y : Y1CoordRing (CycloBase L) L) :
    tateCuspHomCycloAway L h4 c
        (algebraMap (Y1CoordRing (CycloBase L) L)
          (Localization.Away (y1JInvariant (CycloBase L) L)) y) =
      tateCuspHomCyclo L h4 c y := by
  let D := CycloBase L
  have hj_unit : IsUnit (tateCuspHomCyclo L h4 c (y1JInvariant D L)) := by
    rw [tateCuspHomCyclo_y1JInvariant]
    exact isUnit_iff_exists_inv'.mpr ⟨_, tateCurveOverLoc_mul_reciprocalJ D (cuspWidth c : ℕ)⟩
  exact IsLocalization.Away.lift_eq (y1JInvariant D L) hj_unit y

/-- Lift of `tateSignedClassifyingHomCyclo L h4 s` to `Localization.Away (y1JInvariant D L)`. -/
def tateSignedClassifyingHomCycloAway (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) :
    Localization.Away (y1JInvariant (CycloBase L) L) →ₐ[CycloBase L]
      PowerSeriesLoc (CycloBase L) :=
  let D := CycloBase L
  have hj_unit : IsUnit (tateSignedClassifyingHomCyclo L h4 s (y1JInvariant D L)) := by
    rw [tateSignedClassifyingHomCyclo_y1JInvariant]
    exact isUnit_iff_exists_inv'.mpr ⟨_, tateCurveOverLoc_mul_reciprocalJ D L⟩
  let liftR : Localization.Away (y1JInvariant D L) →+* PowerSeriesLoc D :=
    IsLocalization.Away.lift (y1JInvariant D L)
      (g := (tateSignedClassifyingHomCyclo L h4 s).toRingHom) hj_unit
  { liftR with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply D (Y1CoordRing D L) (Localization.Away (y1JInvariant D L))]
      exact (IsLocalization.Away.lift_eq (y1JInvariant D L) hj_unit
        (algebraMap D (Y1CoordRing D L) a)).trans
        ((tateSignedClassifyingHomCyclo L h4 s).commutes a) }

theorem tateSignedClassifyingHomCycloAway_algebraMap (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) (y : Y1CoordRing (CycloBase L) L) :
    tateSignedClassifyingHomCycloAway L h4 s
        (algebraMap (Y1CoordRing (CycloBase L) L)
          (Localization.Away (y1JInvariant (CycloBase L) L)) y) =
      tateSignedClassifyingHomCyclo L h4 s y := by
  let D := CycloBase L
  have hj_unit : IsUnit (tateSignedClassifyingHomCyclo L h4 s (y1JInvariant D L)) := by
    rw [tateSignedClassifyingHomCyclo_y1JInvariant]
    exact isUnit_iff_exists_inv'.mpr ⟨_, tateCurveOverLoc_mul_reciprocalJ D L⟩
  exact IsLocalization.Away.lift_eq (y1JInvariant D L) hj_unit y

theorem rescaleLocAut_expandLoc_tateCuspHomCycloAway (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (c : CuspIndex L) (k : ZMod L)
    (z : Localization.Away (y1JInvariant (CycloBase L) L)) :
    rescaleLocAut L k (expandLoc (cuspStabCard c : ℕ) (tateCuspHomCycloAway L h4 c z)) =
      tateSignedClassifyingHomCycloAway L h4 (k +ᵥ c.out) z := by
  let D := CycloBase L
  have hEq : (((rescaleLocAut L k).toRingHom.comp (expandLoc (cuspStabCard c : ℕ))).comp
      (tateCuspHomCycloAway L h4 c).toRingHom) =
      (tateSignedClassifyingHomCycloAway L h4 (k +ᵥ c.out)).toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (y1JInvariant D L)) ?_
    ext y
    change rescaleLocAut L k (expandLoc (cuspStabCard c : ℕ)
        (tateCuspHomCycloAway L h4 c (algebraMap _ _ y))) =
      tateSignedClassifyingHomCycloAway L h4 (k +ᵥ c.out) (algebraMap _ _ y)
    rw [tateCuspHomCycloAway_algebraMap, tateSignedClassifyingHomCycloAway_algebraMap]
    exact rescaleLocAut_expandLoc_tateCuspHomCyclo L h4 c k y
  exact RingHom.congr_fun hEq z

/-- Auxiliary punctured-disc expansion ring homomorphism
`Y1InfRingCyclo L h4 →+* PowerSeriesLoc (CycloBase L)` at cusp `c`. -/
def y1InfToLocCyclo (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    Y1InfRingCyclo L h4 →+* PowerSeriesLoc (CycloBase L) :=
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  let B := Y1InfRingCyclo L h4
  let tB : B := algebraMap D[X] B Polynomial.X
  ((tateCuspHomCycloAway L h4 c).toRingHom.comp (y1InfCycloOverlapEquiv L h4).toRingHom).comp
    (algebraMap B (Localization.Away tB))

theorem y1InfToLocCyclo_apply (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L)
    (x : Y1InfRingCyclo L h4) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    y1InfToLocCyclo L h4 c x =
      tateCuspHomCycloAway L h4 c
        (y1InfCycloOverlapEquiv L h4
          (algebraMap (Y1InfRingCyclo L h4)
            (Localization.Away (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X)) x)) := by
  rfl

theorem y1InfToLocCyclo_C (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) (a : CycloBase L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    y1InfToLocCyclo L h4 c (algebraMap D[X] (Y1InfRingCyclo L h4) (Polynomial.C a)) =
      algebraMap D (PowerSeriesLoc D) a := by
  dsimp only
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  let B := Y1InfRingCyclo L h4
  let tB : B := algebraMap D[X] B Polynomial.X
  change tateCuspHomCycloAway L h4 c (y1InfCycloOverlapEquiv L h4
      (algebraMap B (Localization.Away tB) (algebraMap D[X] B (Polynomial.C a)))) = _
  have h1 : algebraMap B (Localization.Away tB) (algebraMap D[X] B (Polynomial.C a)) =
      algebraMap D (Localization.Away tB) a := rfl
  rw [h1, (y1InfCycloOverlapEquiv L h4).commutes, (tateCuspHomCycloAway L h4 c).commutes]

theorem y1InfToLocCyclo_X (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    y1InfToLocCyclo L h4 c (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X) =
      algebraMap D⟦X⟧ (PowerSeriesLoc D) (tateRecJPowerSeries D (cuspWidth c : ℕ)) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  have hrel0 := y1InfCycloOverlapEquiv_X_mul_j L h4
  dsimp only at hrel0
  let g := tateCuspHomCycloAway L h4 c
  have hgj : g (algebraMap (Y1CoordRing D L) (Localization.Away (y1JInvariant D L))
      (y1JInvariant D L)) = (tateCurveOverLoc D (cuspWidth c : ℕ)).j :=
    (tateCuspHomCycloAway_algebraMap L h4 c (y1JInvariant D L)).trans
      (tateCuspHomCyclo_y1JInvariant L h4 c)
  have hrel : y1InfToLocCyclo L h4 c (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X) *
      (tateCurveOverLoc D (cuspWidth c : ℕ)).j = 1 :=
    (congrArg (y1InfToLocCyclo L h4 c (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X) * ·)
      hgj.symm).trans
      (((g.map_mul _ _).symm).trans ((congrArg g hrel0).trans g.map_one))
  have hj_unit : IsUnit ((tateCurveOverLoc D (cuspWidth c : ℕ)).j) :=
    isUnit_iff_exists_inv'.mpr ⟨_, tateCurveOverLoc_mul_reciprocalJ D (cuspWidth c : ℕ)⟩
  apply hj_unit.mul_right_cancel
  exact hrel.trans ((tateCurveOverLoc_mul_reciprocalJ D (cuspWidth c : ℕ)).symm.trans
    (congrArg (fun f ↦ algebraMap D⟦X⟧ (PowerSeriesLoc D) f *
      (tateCurveOverLoc D (cuspWidth c : ℕ)).j)
      (tateRecJPowerSeries_eq D (cuspWidth c : ℕ)).symm))

theorem y1InfToLocCyclo_poly (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L)
    (p : (CycloBase L)[X]) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    y1InfToLocCyclo L h4 c (algebraMap D[X] (Y1InfRingCyclo L h4) p) =
      algebraMap D⟦X⟧ (PowerSeriesLoc D) (tateRecJSubstAlgHom D (cuspWidth c : ℕ) (p : D⟦X⟧)) := by
  dsimp only
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let d : ℕ := cuspWidth c
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let lhs : D[X] →+* PowerSeriesLoc D :=
    (y1InfToLocCyclo L h4 c).comp (algebraMap D[X] (Y1InfRingCyclo L h4))
  let rhs : D[X] →+* PowerSeriesLoc D :=
    (algebraMap D⟦X⟧ (PowerSeriesLoc D)).comp
      ((tateRecJSubstAlgHom D d).toRingHom.comp Polynomial.coeToPowerSeries.ringHom)
  have hEq : lhs = rhs := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · dsimp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coeToPowerSeries.ringHom_apply]
      rw [y1InfToLocCyclo_C, Polynomial.coe_C, ← PowerSeries.algebraMap_eq,
        (tateRecJSubstAlgHom D d).commutes]
      rfl
    · dsimp only [lhs, rhs, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.coeToPowerSeries.ringHom_apply]
      rw [y1InfToLocCyclo_X, Polynomial.coe_X, tateRecJSubstAlgHom_X]
  exact RingHom.congr_fun hEq p

/-- Every element of `Y1InfRingCyclo L h4` maps under `y1InfToLocCyclo L h4 c` into the
power-series subring `D⟦X⟧ ⊂ PowerSeriesLoc D`. -/
theorem y1InfToLocCyclo_mem_range (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L)
    (x : Y1InfRingCyclo L h4) :
    y1InfToLocCyclo L h4 c x ∈
      Set.range (algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let d : ℕ := cuspWidth c
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  refine mem_powerSeries_of_isIntegral_powerSeriesLoc (y1InfToLocCyclo L h4 c x) ?_
  obtain ⟨P, hP_monic, hP_eval⟩ := x.2
  let ψ : D[X] →+* D⟦X⟧ :=
    (tateRecJSubstAlgHom D d).toRingHom.comp Polynomial.coeToPowerSeries.ringHom
  refine ⟨P.map ψ, hP_monic.map ψ, ?_⟩
  have hP_sub : Polynomial.eval₂ (algebraMap D[X] (Y1InfRingCyclo L h4)) x P = 0 := by
    apply Subtype.ext
    rw [Subalgebra.coe_zero, Polynomial.eval₂_eq_sum_range]
    change (Y1InfRingCyclo L h4).val (∑ i ∈ Finset.range (P.natDegree + 1), _) = 0
    rw [map_sum]
    simpa only [Subalgebra.coe_val, Subalgebra.coe_mul, Subalgebra.coe_pow,
      Subalgebra.coe_algebraMap, Polynomial.eval₂_eq_sum_range] using hP_eval
  have hmap := congrArg (y1InfToLocCyclo L h4 c) hP_sub
  rw [(y1InfToLocCyclo L h4 c).map_zero, Polynomial.hom_eval₂] at hmap
  rw [Polynomial.eval₂_map]
  have hring : (y1InfToLocCyclo L h4 c).comp (algebraMap D[X] (Y1InfRingCyclo L h4)) =
      (algebraMap D⟦X⟧ (PowerSeriesLoc D)).comp ψ :=
    RingHom.ext fun p ↦ y1InfToLocCyclo_poly L h4 c p
  simpa only [hring] using hmap

/-- `A[X]`-algebra structure on `TateBranchSeries A m` via
`A[X] → A⟦X⟧ → TateBranchSeries A m`. -/
instance instAlgebraPolyTateBranchSeries (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    Algebra A[X] (TateBranchSeries A m) :=
  ((algebraMap A⟦X⟧ (TateBranchSeries A m)).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra

instance instIsScalarTowerPolyPowerSeriesTateBranch (A : Type*) [CommRing A] (m : ℕ) [NeZero m] :
    IsScalarTower A[X] A⟦X⟧ (TateBranchSeries A m) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The `v_c`-expansion `D[X]`-algebra homomorphism
`Y1InfRingCyclo L h4 →ₐ[D[X]] TateBranchSeries D (cuspWidth c)` at each cusp `c : CuspIndex L`. -/
def y1InfRingCycloCuspHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    Y1InfRingCyclo L h4 →ₐ[D[X]] TateBranchSeries D (cuspWidth c : ℕ) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  have hX_reg : Submonoid.powers (PowerSeries.X : D⟦X⟧) ≤ nonZeroDivisors D⟦X⟧ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n PowerSeries.X_ne_zero)
  have hinj : Function.Injective (algebraMap D⟦X⟧ (PowerSeriesLoc D)) :=
    IsLocalization.injective (PowerSeriesLoc D) hX_reg
  choose f hf using fun x ↦ y1InfToLocCyclo_mem_range L h4 c x
  exact
    { toFun := fun x ↦ ⟨f x⟩
      map_one' := TateBranchSeries.ext (hinj (by
        rw [hf 1, (y1InfToLocCyclo L h4 c).map_one, TateBranchSeries.val_one, map_one]))
      map_mul' := fun x y ↦ TateBranchSeries.ext (hinj (by
        rw [hf, (y1InfToLocCyclo L h4 c).map_mul, TateBranchSeries.val_mul, map_mul, hf, hf]))
      map_zero' := TateBranchSeries.ext (hinj (by
        rw [hf 0, (y1InfToLocCyclo L h4 c).map_zero, TateBranchSeries.val_zero, map_zero]))
      map_add' := fun x y ↦ TateBranchSeries.ext (hinj (by
        rw [hf, (y1InfToLocCyclo L h4 c).map_add, TateBranchSeries.val_add, map_add, hf, hf]))
      commutes' := fun p ↦ TateBranchSeries.ext (hinj (by
        rw [hf, y1InfToLocCyclo_poly]
        change algebraMap D⟦X⟧ (PowerSeriesLoc D)
            (tateRecJSubstAlgHom D (cuspWidth c : ℕ) (p : D⟦X⟧)) =
          algebraMap D⟦X⟧ (PowerSeriesLoc D)
            (algebraMap D⟦X⟧ (TateBranchSeries D (cuspWidth c : ℕ)) (p : D⟦X⟧)).val
        rw [TateBranchSeries.val_algebraMap_powerSeries])) }

theorem algebraMap_y1InfRingCycloCuspHom_val (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (c : CuspIndex L)
    (x : Y1InfRingCyclo L h4) :
    algebraMap (CycloBase L)⟦X⟧ (PowerSeriesLoc (CycloBase L))
        (y1InfRingCycloCuspHom L h4 c x).val =
      y1InfToLocCyclo L h4 c x :=
  (y1InfToLocCyclo_mem_range L h4 c x).choose_spec

theorem cuspBranchToDiscHom_y1InfRingCycloCuspHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (c : CuspIndex L) (k : ZMod L) (x : Y1InfRingCyclo L h4) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    (cuspBranchToDiscHom L c k (y1InfRingCycloCuspHom L h4 c x)).val =
      tateSignedClassifyingHomCycloAway L h4 (k +ᵥ c.out)
        (y1InfCycloOverlapEquiv L h4
          (algebraMap (Y1InfRingCyclo L h4)
            (Localization.Away (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X)) x)) := by
  dsimp only
  rw [cuspBranchToDiscHom_val, algebraMap_y1InfRingCycloCuspHom_val]
  exact rescaleLocAut_expandLoc_tateCuspHomCycloAway L h4 c k _

end CuspHomomorphisms

/-! ### Section 3: Formal Cusp Completion Isomorphism over `D⟦X⟧` -/

section FormalCompletionIsomorphism

/-- The canonical `D⟦X⟧`-algebra homomorphism
`D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4 →ₐ[D⟦X⟧] (c : CuspIndex L) → TateBranchSeries D (cuspWidth c)`. -/
def y1InfRingCycloCompletionHom (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4 →ₐ[D⟦X⟧]
      ((c : CuspIndex L) → TateBranchSeries D (cuspWidth c : ℕ)) :=
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let C := (c : CuspIndex L) → TateBranchSeries D (cuspWidth c : ℕ)
  have _ : IsScalarTower D[X] D⟦X⟧ C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let piHom : Y1InfRingCyclo L h4 →ₐ[D[X]] C :=
    AlgHom.pi (y1InfRingCycloCuspHom L h4)
  Algebra.TensorProduct.lift (Algebra.ofId D⟦X⟧ C) piHom (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem y1InfRingCycloCompletionHom_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (f : (CycloBase L)⟦X⟧) (x : Y1InfRingCyclo L h4) (c : CuspIndex L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    y1InfRingCycloCompletionHom L h4 (f ⊗ₜ[D[X]] x) c =
      algebraMap D⟦X⟧ (TateBranchSeries D (cuspWidth c : ℕ)) f *
        y1InfRingCycloCuspHom L h4 c x := by
  dsimp only
  unfold y1InfRingCycloCompletionHom
  rw [Algebra.TensorProduct.lift_tmul]
  rfl

/-- Pure `D`-algebra wrapper around `PowerSeriesLoc D` without `OreLocalization`'s `D[X]`-module. -/
@[ext]
private structure PureLoc (D : Type*) [CommRing D] where
  val : PowerSeriesLoc D

namespace PureLoc

private def equiv (D : Type*) [CommRing D] : PureLoc D ≃ PowerSeriesLoc D :=
  ⟨PureLoc.val, PureLoc.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance (D : Type*) [CommRing D] : CommRing (PureLoc D) := (equiv D).commRing

private def toLocEquiv (D : Type*) [CommRing D] : PureLoc D ≃+* PowerSeriesLoc D :=
  (equiv D).ringEquiv

private instance instAlgebraBase (D : Type*) [CommRing D] : Algebra D (PureLoc D) :=
  ((toLocEquiv D).symm.toRingHom.comp (algebraMap D (PowerSeriesLoc D))).toAlgebra

end PureLoc

/-- Wrapper around `PowerSeriesLoc D` carrying the `j`-invariant `D[X]`-algebra structure
`X ↦ (tateCurveOverLoc D L).j` without conflicting with `Localization`'s `D[X]`-module instance. -/
@[ext]
private structure PowerSeriesLocJ (D : Type*) [CommRing D] (L : ℕ) [NeZero L] where
  val : PowerSeriesLoc D

namespace PowerSeriesLocJ

private def equiv (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    PowerSeriesLocJ D L ≃ PowerSeriesLoc D :=
  ⟨PowerSeriesLocJ.val, PowerSeriesLocJ.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

private instance (D : Type*) [CommRing D] (L : ℕ) [NeZero L] : CommRing (PowerSeriesLocJ D L) :=
  (equiv D L).commRing

private def toLocEquiv (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    PowerSeriesLocJ D L ≃+* PowerSeriesLoc D := (equiv D L).ringEquiv

private instance instAlgebraBase (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    Algebra D (PowerSeriesLocJ D L) :=
  ((toLocEquiv D L).symm.toRingHom.comp (algebraMap D (PowerSeriesLoc D))).toAlgebra

private instance instAlgebraPoly (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    Algebra D[X] (PowerSeriesLocJ D L) :=
  ((toLocEquiv D L).symm.toRingHom.comp
    (Polynomial.eval₂RingHom (algebraMap D (PowerSeriesLoc D))
      (tateCurveOverLoc D L).j)).toAlgebra

private instance instIsScalarTowerBasePoly (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    IsScalarTower D D[X] (PowerSeriesLocJ D L) :=
  IsScalarTower.of_algebraMap_eq fun d ↦ PowerSeriesLocJ.ext (by
    change algebraMap D (PowerSeriesLoc D) d =
      Polynomial.eval₂ (algebraMap D (PowerSeriesLoc D)) (tateCurveOverLoc D L).j (Polynomial.C d)
    rw [Polynomial.eval₂_C])

private instance instAlgebraPurePoly (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    Algebra (PureLoc D)[X] (PowerSeriesLocJ D L) :=
  ((toLocEquiv D L).symm.toRingHom.comp
    (Polynomial.eval₂RingHom (PureLoc.toLocEquiv D).toRingHom
      (tateCurveOverLoc D L).j)).toAlgebra

private instance instIsScalarTowerPolyPurePoly (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    let _ : Algebra D[X] (PureLoc D)[X] := Polynomial.algebra D (PureLoc D)
    IsScalarTower D[X] (PureLoc D)[X] (PowerSeriesLocJ D L) :=
  let _ : Algebra D[X] (PureLoc D)[X] := Polynomial.algebra D (PureLoc D)
  IsScalarTower.of_algebraMap_eq fun p ↦ PowerSeriesLocJ.ext (by
    change Polynomial.eval₂ (algebraMap D (PowerSeriesLoc D)) (tateCurveOverLoc D L).j p =
      Polynomial.eval₂ (PureLoc.toLocEquiv D).toRingHom (tateCurveOverLoc D L).j
        (p.map (algebraMap D (PureLoc D)))
    rw [Polynomial.eval₂_map]
    rfl)

end PowerSeriesLocJ

private theorem isUnit_X_powerSeriesLocJ (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    IsUnit (algebraMap D[X] (PowerSeriesLocJ D L) Polynomial.X) := by
  have hval : IsUnit ((tateCurveOverLoc D L).j) :=
    isUnit_iff_exists_inv'.mpr ⟨_, tateCurveOverLoc_mul_reciprocalJ D L⟩
  have h1 := hval.map (PowerSeriesLocJ.toLocEquiv D L).symm.toRingHom
  have heq : (PowerSeriesLocJ.toLocEquiv D L).symm.toRingHom (tateCurveOverLoc D L).j =
      algebraMap D[X] (PowerSeriesLocJ D L) Polynomial.X := PowerSeriesLocJ.ext (by
    change (tateCurveOverLoc D L).j =
      Polynomial.eval₂ (algebraMap D (PowerSeriesLoc D)) (tateCurveOverLoc D L).j Polynomial.X
    rw [Polynomial.eval₂_X])
  rwa [heq] at h1

private theorem isUnit_level_cycloBase (L : ℕ) : IsUnit (L : CycloBase L) := by
  have hLR : IsUnit (L : Localization.Away (L : ℤ)) := by
    simpa only [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (L : ℤ)) (L : ℤ)
  simpa only [map_natCast] using hLR.map (awayIntToCycloBase L)

private def y1CoordRingRingEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) : Y1CoordRing R L ≃+* Y1CoordRing S L where
  toFun := y1CoordRingMap e.toRingHom L h4
  invFun := y1CoordRingMap e.symm.toRingHom L h4
  left_inv x := by
    change ((y1CoordRingMap e.symm.toRingHom L h4).comp (y1CoordRingMap e.toRingHom L h4)) x = x
    rw [← y1CoordRingMap_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id R from
      RingHom.ext fun r ↦ e.symm_apply_apply r, y1CoordRingMap_id, RingHom.id_apply]
  right_inv x := by
    change ((y1CoordRingMap e.toRingHom L h4).comp (y1CoordRingMap e.symm.toRingHom L h4)) x = x
    rw [← y1CoordRingMap_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id S from
      RingHom.ext fun s ↦ e.apply_symm_apply s, y1CoordRingMap_id, RingHom.id_apply]
  map_mul' := map_mul _
  map_add' := map_add _

private def sjTensorPureToSlocEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let D := CycloBase L
    let P := PureLoc D
    let Sloc := PowerSeriesLoc D
    let _ : Algebra P[X] (Y1CoordRing P L) := (y1JAlgHom P L).toRingHom.toAlgebra
    let _ : Algebra Sloc[X] Sloc :=
      (Polynomial.eval₂RingHom (RingHom.id Sloc) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra Sloc[X] (Y1CoordRing Sloc L) := (y1JAlgHom Sloc L).toRingHom.toAlgebra
    (PowerSeriesLocJ D L ⊗[P[X]] Y1CoordRing P L) ≃+* (Sloc ⊗[Sloc[X]] Y1CoordRing Sloc L) := by
  let D := CycloBase L
  let P := PureLoc D
  let Sloc := PowerSeriesLoc D
  let _ : Algebra P[X] (Y1CoordRing P L) := (y1JAlgHom P L).toRingHom.toAlgebra
  let _ : Algebra Sloc[X] Sloc :=
    (Polynomial.eval₂RingHom (RingHom.id Sloc) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra Sloc[X] (Y1CoordRing Sloc L) := (y1JAlgHom Sloc L).toRingHom.toAlgebra
  let ψ := PureLoc.toLocEquiv D
  exact tensorBaseRingEquiv (Polynomial.mapEquiv ψ) (PowerSeriesLocJ.toLocEquiv D L)
    (y1CoordRingRingEquiv ψ L h4)
    (fun p ↦ by
      change Polynomial.eval₂ ψ.toRingHom (tateCurveOverLoc D L).j p =
        Polynomial.eval₂ (RingHom.id Sloc) (tateCurveOverLoc D L).j (p.map ψ.toRingHom)
      rw [Polynomial.eval₂_map, RingHom.id_comp])
    (fun p ↦ DFunLike.congr_fun (y1CoordRingMap_comp_y1JAlgHom ψ.toRingHom L h4) p)

private theorem sjTensorPureToSlocEquiv_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (v : PowerSeriesLocJ (CycloBase L) L) (y : Y1CoordRing (PureLoc (CycloBase L)) L) :
    let D := CycloBase L
    let P := PureLoc D
    let Sloc := PowerSeriesLoc D
    let _ : Algebra P[X] (Y1CoordRing P L) := (y1JAlgHom P L).toRingHom.toAlgebra
    let _ : Algebra Sloc[X] Sloc :=
      (Polynomial.eval₂RingHom (RingHom.id Sloc) (tateCurveOverLoc D L).j).toAlgebra
    let _ : Algebra Sloc[X] (Y1CoordRing Sloc L) := (y1JAlgHom Sloc L).toRingHom.toAlgebra
    sjTensorPureToSlocEquiv L h4 (v ⊗ₜ[P[X]] y) =
      v.val ⊗ₜ[Sloc[X]] y1CoordRingMap (PureLoc.toLocEquiv D).toRingHom L h4 y := by
  let D := CycloBase L
  let P := PureLoc D
  let Sloc := PowerSeriesLoc D
  let _ : Algebra P[X] (Y1CoordRing P L) := (y1JAlgHom P L).toRingHom.toAlgebra
  let _ : Algebra Sloc[X] Sloc :=
    (Polynomial.eval₂RingHom (RingHom.id Sloc) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra Sloc[X] (Y1CoordRing Sloc L) := (y1JAlgHom Sloc L).toRingHom.toAlgebra
  unfold sjTensorPureToSlocEquiv
  exact tensorBaseRingEquiv_tmul _ _ _ _ _ v y

/-- Helper equivalence
`PowerSeriesLocJ D L ⊗[D[X]] Localization.Away (y1JInvariant D L) ≃+* (SignedExactOrderPair L → S)`
obtained by combining localization-tensor cancellation, polynomial base change, and
`y1CoordRingTensorPowerSeriesLocEquiv`. -/
private def y1CoordLocTensorEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let D := CycloBase L
    let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
    (PowerSeriesLocJ D L ⊗[D[X]] Localization.Away (y1JInvariant D L)) ≃+*
      (SignedExactOrderPair L → TatePuncturedDisc D L) := by
  let D := CycloBase L
  let P := PureLoc D
  let S := TatePuncturedDisc D L
  let Sloc := PowerSeriesLoc D
  let SJ := PowerSeriesLocJ D L
  let A := Y1CoordRing D L
  let A_loc := Localization.Away (y1JInvariant D L)
  let _ : Algebra D[X] A := (y1JAlgHom D L).toRingHom.toAlgebra
  have _ : IsLocalization.Away (algebraMap D[X] A Polynomial.X) A_loc := by
    have hj_X : algebraMap D[X] A Polynomial.X = y1JInvariant D L := y1JAlgHom_X D L
    rw [hj_X]; infer_instance
  let e4 : (SJ ⊗[D[X]] A_loc) ≃+* (SJ ⊗[D[X]] A) :=
    (tensorLocalizationAwayEquiv (M_loc := A_loc) (Polynomial.X : D[X])
      (isUnit_X_powerSeriesLocJ D L)).symm.toRingEquiv
  let _ : Algebra Sloc[X] Sloc :=
    (Polynomial.eval₂RingHom (RingHom.id Sloc) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra Sloc[X] (Y1CoordRing Sloc L) := (y1JAlgHom Sloc L).toRingHom.toAlgebra
  let _ : Algebra P[X] (Y1CoordRing P L) := (y1JAlgHom P L).toRingHom.toAlgebra
  let _ : Algebra D[X] P[X] := Polynomial.algebra D P
  let _ : Algebra P[X] SJ := PowerSeriesLocJ.instAlgebraPurePoly D L
  have _ : IsScalarTower D[X] P[X] SJ := PowerSeriesLocJ.instIsScalarTowerPolyPurePoly D L
  let eP := (exists_y1CoordRingBaseChangeOverPolyEquiv (R := D) (S := P) L h4
    (isUnit_level_cycloBase L)).choose
  let e5a : (SJ ⊗[P[X]] (P[X] ⊗[D[X]] A)) ≃ₐ[SJ] (SJ ⊗[D[X]] A) :=
    Algebra.TensorProduct.cancelBaseChange D[X] P[X] SJ SJ A
  let e5b : (SJ ⊗[P[X]] (P[X] ⊗[D[X]] A)) ≃ₐ[SJ] (SJ ⊗[P[X]] Y1CoordRing P L) :=
    Algebra.TensorProduct.congr (AlgEquiv.refl : SJ ≃ₐ[SJ] SJ) eP
  let e5 : (SJ ⊗[D[X]] A) ≃+* (Sloc ⊗[Sloc[X]] Y1CoordRing Sloc L) :=
    ((e5a.symm.trans e5b).toRingEquiv).trans (sjTensorPureToSlocEquiv L h4)
  let e6 : (Sloc ⊗[Sloc[X]] Y1CoordRing Sloc L) ≃+* (SignedExactOrderPair L → S) :=
    (y1CoordRingTensorPowerSeriesLocEquiv L h4).toRingEquiv.trans
      (RingEquiv.piCongrRight fun _ ↦ (TatePuncturedDisc.toLocEquiv D L).symm)
  exact e4.trans (e5.trans e6)

private theorem y1CoordLocTensorEquiv_tmul_algebraMap_val (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) (v : PowerSeriesLocJ (CycloBase L) L)
    (y₀ : Y1CoordRing (CycloBase L) L) :
    let D := CycloBase L
    let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
    (y1CoordLocTensorEquiv L h4
        (v ⊗ₜ[D[X]] algebraMap (Y1CoordRing D L) (Localization.Away (y1JInvariant D L)) y₀) s).val =
      v.val * tateSignedClassifyingHomCyclo L h4 s y₀ := by
  dsimp only
  let D := CycloBase L
  let P := PureLoc D
  let Sloc := PowerSeriesLoc D
  let SJ := PowerSeriesLocJ D L
  let A := Y1CoordRing D L
  let A_loc := Localization.Away (y1JInvariant D L)
  let _ : Algebra D[X] A := (y1JAlgHom D L).toRingHom.toAlgebra
  have _ : IsLocalization.Away (algebraMap D[X] A Polynomial.X) A_loc := by
    have hj_X : algebraMap D[X] A Polynomial.X = y1JInvariant D L := y1JAlgHom_X D L
    rw [hj_X]; infer_instance
  let _ : Algebra Sloc[X] Sloc :=
    (Polynomial.eval₂RingHom (RingHom.id Sloc) (tateCurveOverLoc D L).j).toAlgebra
  let _ : Algebra Sloc[X] (Y1CoordRing Sloc L) := (y1JAlgHom Sloc L).toRingHom.toAlgebra
  let _ : Algebra P[X] (Y1CoordRing P L) := (y1JAlgHom P L).toRingHom.toAlgebra
  let _ : Algebra D[X] P[X] := Polynomial.algebra D P
  let _ : Algebra P[X] SJ := PowerSeriesLocJ.instAlgebraPurePoly D L
  have _ : IsScalarTower D[X] P[X] SJ := PowerSeriesLocJ.instIsScalarTowerPolyPurePoly D L
  unfold y1CoordLocTensorEquiv
  dsimp only [RingEquiv.trans_apply]
  rw [RingEquiv.piCongrRight_apply, TatePuncturedDisc.val_toLocEquiv_symm]
  have hXj_SJ := isUnit_X_powerSeriesLocJ D L
  have hLD := isUnit_level_cycloBase L
  have he4 : (tensorLocalizationAwayEquiv (M_loc := A_loc) (Polynomial.X : D[X]) hXj_SJ).symm
      (v ⊗ₜ[D[X]] algebraMap A A_loc y₀) = v ⊗ₜ[D[X]] y₀ := by
    rw [← tensorLocalizationAwayEquiv_tmul (M_loc := A_loc) (Polynomial.X : D[X]) hXj_SJ,
      AlgEquiv.symm_apply_apply]
  have he5a : (Algebra.TensorProduct.cancelBaseChange D[X] P[X] SJ SJ A).symm (v ⊗ₜ[D[X]] y₀) =
      v ⊗ₜ[P[X]] ((1 : P[X]) ⊗ₜ[D[X]] y₀) :=
    Algebra.TensorProduct.cancelBaseChange_symm_tmul D[X] P[X] SJ SJ A v y₀
  have heP : (exists_y1CoordRingBaseChangeOverPolyEquiv (R := D) (S := P) L h4 hLD).choose
      ((1 : P[X]) ⊗ₜ[D[X]] y₀) = y1CoordRingMap (algebraMap D P) L h4 y₀ := by
    rw [(exists_y1CoordRingBaseChangeOverPolyEquiv (R := D) (S := P) L h4 hLD).choose_spec,
      map_one, one_mul]
  have he5b : Algebra.TensorProduct.congr (AlgEquiv.refl : SJ ≃ₐ[SJ] SJ)
      (exists_y1CoordRingBaseChangeOverPolyEquiv (R := D) (S := P) L h4 hLD).choose
      (v ⊗ₜ[P[X]] ((1 : P[X]) ⊗ₜ[D[X]] y₀)) =
      v ⊗ₜ[P[X]] y1CoordRingMap (algebraMap D P) L h4 y₀ :=
    congrArg (v ⊗ₜ[P[X]] ·) heP
  have hcomp : y1CoordRingMap (PureLoc.toLocEquiv D).toRingHom L h4
      (y1CoordRingMap (algebraMap D P) L h4 y₀) = y1CoordRingMap (algebraMap D Sloc) L h4 y₀ := by
    change ((y1CoordRingMap (PureLoc.toLocEquiv D).toRingHom L h4).comp
      (y1CoordRingMap (algebraMap D P) L h4)) y₀ = _
    rw [← y1CoordRingMap_comp]; rfl
  have he5c : sjTensorPureToSlocEquiv L h4 (v ⊗ₜ[P[X]] y1CoordRingMap (algebraMap D P) L h4 y₀) =
      v.val ⊗ₜ[Sloc[X]] y1CoordRingMap (algebraMap D Sloc) L h4 y₀ :=
    (sjTensorPureToSlocEquiv_tmul L h4 v _).trans (congrArg (v.val ⊗ₜ[Sloc[X]] ·) hcomp)
  have hstep : sjTensorPureToSlocEquiv L h4
      (Algebra.TensorProduct.congr (AlgEquiv.refl : SJ ≃ₐ[SJ] SJ)
        (exists_y1CoordRingBaseChangeOverPolyEquiv (R := D) (S := P) L h4 hLD).choose
        ((Algebra.TensorProduct.cancelBaseChange D[X] P[X] SJ SJ A).symm
          ((tensorLocalizationAwayEquiv (M_loc := A_loc) (Polynomial.X : D[X]) hXj_SJ).symm
            (v ⊗ₜ[D[X]] algebraMap A A_loc y₀)))) =
      v.val ⊗ₜ[Sloc[X]] y1CoordRingMap (algebraMap D Sloc) L h4 y₀ :=
    (congrArg (fun z ↦ sjTensorPureToSlocEquiv L h4 (Algebra.TensorProduct.congr
      (AlgEquiv.refl : SJ ≃ₐ[SJ] SJ)
      (exists_y1CoordRingBaseChangeOverPolyEquiv (R := D) (S := P) L h4 hLD).choose
      ((Algebra.TensorProduct.cancelBaseChange D[X] P[X] SJ SJ A).symm z))) he4).trans
      ((congrArg (fun z ↦ sjTensorPureToSlocEquiv L h4 (Algebra.TensorProduct.congr
        (AlgEquiv.refl : SJ ≃ₐ[SJ] SJ)
        (exists_y1CoordRingBaseChangeOverPolyEquiv (R := D) (S := P) L h4 hLD).choose z))
        he5a).trans ((congrArg (sjTensorPureToSlocEquiv L h4) he5b).trans he5c))
  exact (congrArg (fun z ↦ y1CoordRingTensorPowerSeriesLocEquiv L h4 z s) hstep).trans
    ((y1CoordRing_tensor_powerSeriesLoc_equiv_tmul L h4 v.val _ s).trans
      (congrArg (v.val * ·) (tateSignedClassifyingHomLoc_map L h4 s y₀)))

private theorem y1CoordLocTensorEquiv_tmul_val (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (s : SignedExactOrderPair L) (u : PowerSeriesLocJ (CycloBase L) L)
    (z : Localization.Away (y1JInvariant (CycloBase L) L)) :
    let D := CycloBase L
    let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
    (y1CoordLocTensorEquiv L h4 (u ⊗ₜ[D[X]] z) s).val =
      u.val * tateSignedClassifyingHomCycloAway L h4 s z := by
  dsimp only
  let D := CycloBase L
  let Sloc := PowerSeriesLoc D
  let SJ := PowerSeriesLocJ D L
  let A := Y1CoordRing D L
  let A_loc := Localization.Away (y1JInvariant D L)
  let _ : Algebra D[X] A := (y1JAlgHom D L).toRingHom.toAlgebra
  let ev_s : (SJ ⊗[D[X]] A_loc) →+* Sloc :=
    (TatePuncturedDisc.toLocEquiv D L).toRingHom.comp
      ((Pi.evalRingHom (fun _ ↦ TatePuncturedDisc D L) s).comp
        (y1CoordLocTensorEquiv L h4).toRingHom)
  have hev_alg : ∀ (v : SJ) (y₀ : A),
      ev_s (v ⊗ₜ[D[X]] algebraMap A A_loc y₀) =
        v.val * tateSignedClassifyingHomCyclo L h4 s y₀ := fun v y₀ ↦
    (TatePuncturedDisc.toLocEquiv_apply D L _).trans
      (y1CoordLocTensorEquiv_tmul_algebraMap_val L h4 s v y₀)
  rw [← TatePuncturedDisc.toLocEquiv_apply]
  change ev_s (u ⊗ₜ[D[X]] z) = u.val * tateSignedClassifyingHomCycloAway L h4 s z
  obtain ⟨⟨y, ⟨_, k, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (y1JInvariant D L)) z
  have hj_pow : IsUnit ((tateCurveOverLoc D L).j ^ k) :=
    (isUnit_iff_exists_inv'.mpr ⟨_, tateCurveOverLoc_mul_reciprocalJ D L⟩).pow k
  apply hj_pow.mul_right_cancel
  have hmul_z : tateSignedClassifyingHomCycloAway L h4 s z * (tateCurveOverLoc D L).j ^ k =
      tateSignedClassifyingHomCyclo L h4 s y := by
    have h1 := congrArg (tateSignedClassifyingHomCycloAway L h4 s) hy
    rw [map_mul, tateSignedClassifyingHomCycloAway_algebraMap,
      tateSignedClassifyingHomCycloAway_algebraMap, map_pow,
      tateSignedClassifyingHomCyclo_y1JInvariant] at h1
    exact h1
  rw [mul_assoc, hmul_z]
  have h1 : ev_s (u ⊗ₜ[D[X]] z) * (tateCurveOverLoc D L).j ^ k =
      ev_s ((u ⊗ₜ[D[X]] z) *
        ((1 : SJ) ⊗ₜ[D[X]] algebraMap A A_loc (y1JInvariant D L ^ k))) := by
    rw [map_mul]; congr 1
    rw [hev_alg, show (1 : SJ).val = 1 from rfl, one_mul, map_pow,
      tateSignedClassifyingHomCyclo_y1JInvariant]
  rw [h1, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  have hzy : z * algebraMap A A_loc (y1JInvariant D L ^ k) = algebraMap A A_loc y := hy
  rw [hzy, hev_alg]

private def discToLocJEquiv (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    TatePuncturedDisc D L ≃ₐ[D] PowerSeriesLocJ D L :=
  { (TatePuncturedDisc.toLocEquiv D L).trans (PowerSeriesLocJ.toLocEquiv D L).symm with
    commutes' := fun d ↦ PowerSeriesLocJ.ext (by
      rw [RingEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, RingEquiv.coe_toEquiv,
        RingEquiv.trans_apply, TatePuncturedDisc.toLocEquiv_apply]
      change (algebraMap D⟦X⟧ (TatePuncturedDisc D L) (PowerSeries.C d)).val =
        algebraMap D (PowerSeriesLoc D) d
      rw [TatePuncturedDisc.val_algebraMap_powerSeries, ← PowerSeries.algebraMap_eq,
        (tateRecJSubstAlgHom D L).commutes d]; rfl) }

private theorem isUnit_X_tatePuncturedDisc (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    let _ : Algebra D[X] (TatePuncturedDisc D L) :=
      ((algebraMap D⟦X⟧ (TatePuncturedDisc D L)).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
    IsUnit (algebraMap D[X] (TatePuncturedDisc D L) Polynomial.X) := by
  let S := TatePuncturedDisc D L
  let _ : Algebra D[X] S :=
    ((algebraMap D⟦X⟧ S).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
  have _ : IsLocalization.Away (algebraMap D⟦X⟧ (TateBranchSeries D L) PowerSeries.X) S :=
    TatePuncturedDisc.isLocalization_away_t D L
  have h1 : IsUnit (algebraMap D⟦X⟧ S PowerSeries.X) := by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := S)
      (algebraMap D⟦X⟧ (TateBranchSeries D L) PowerSeries.X)
    rwa [← IsScalarTower.algebraMap_apply D⟦X⟧ (TateBranchSeries D L) S] at hu
  change IsUnit (algebraMap D⟦X⟧ S (Polynomial.coeToPowerSeries.ringHom Polynomial.X))
  rwa [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]

private theorem discToLocJEquiv_X_mul_j (D : Type*) [CommRing D] (L : ℕ) [NeZero L] :
    let _ : Algebra D[X] (TatePuncturedDisc D L) :=
      ((algebraMap D⟦X⟧ (TatePuncturedDisc D L)).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
    discToLocJEquiv D L (algebraMap D[X] (TatePuncturedDisc D L) Polynomial.X) *
      algebraMap D[X] (PowerSeriesLocJ D L) Polynomial.X = 1 :=
  let _ : Algebra D[X] (TatePuncturedDisc D L) :=
    ((algebraMap D⟦X⟧ (TatePuncturedDisc D L)).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
  PowerSeriesLocJ.ext (by
    have heS_X : (discToLocJEquiv D L (algebraMap D[X] (TatePuncturedDisc D L) Polynomial.X)).val =
        algebraMap D⟦X⟧ (PowerSeriesLoc D) (tateRecJPowerSeries D L) := by
      change (TatePuncturedDisc.toLocEquiv D L)
          (algebraMap D⟦X⟧ (TatePuncturedDisc D L)
            (Polynomial.coeToPowerSeries.ringHom Polynomial.X)) = _
      rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
        TatePuncturedDisc.toLocEquiv_apply, TatePuncturedDisc.val_algebraMap_powerSeries,
        tateRecJSubstAlgHom_X]
    change (discToLocJEquiv D L _).val *
      Polynomial.eval₂ (algebraMap D (PowerSeriesLoc D)) (tateCurveOverLoc D L).j Polynomial.X = 1
    rw [heS_X, tateRecJPowerSeries_eq, Polynomial.eval₂_X]
    exact tateCurveOverLoc_mul_reciprocalJ D L)

/-- Punctured-disc equivalence `S ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] B) ≃+* SJ ⊗[D[X]] A_loc`. -/
private def y1InfCycloToCoordLocEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
    (TatePuncturedDisc D L ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4)) ≃+*
      (PowerSeriesLocJ D L ⊗[D[X]] Localization.Away (y1JInvariant D L)) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let S := TatePuncturedDisc D L
  let SJ := PowerSeriesLocJ D L
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  have _ : IsScalarTower D D[X] (Y1InfRingCyclo L h4) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let B := Y1InfRingCyclo L h4
  let B_loc := Localization.Away (algebraMap D[X] B Polynomial.X)
  let A := Y1CoordRing D L
  let A_loc := Localization.Away (y1JInvariant D L)
  let _ : Algebra D[X] S :=
    ((algebraMap D⟦X⟧ S).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
  have _ : IsScalarTower D[X] D⟦X⟧ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower D D[X] S := IsScalarTower.of_algebraMap_eq fun d ↦
    congrArg (algebraMap D⟦X⟧ S)
      ((Polynomial.coeToPowerSeries.ringHom_apply (φ := Polynomial.C d)).trans
        (Polynomial.coe_C d)).symm
  have _ : IsScalarTower D D[X] B_loc := IsScalarTower.of_algebraMap_eq fun d ↦
    (IsScalarTower.algebraMap_apply D B B_loc d).trans
      ((congrArg (algebraMap B B_loc) (IsScalarTower.algebraMap_apply D D[X] B d)).trans
        (IsScalarTower.algebraMap_apply D[X] B B_loc _).symm)
  let _ : Algebra D[X] A := (y1JAlgHom D L).toRingHom.toAlgebra
  have _ : IsScalarTower D D[X] A := IsScalarTower.of_algebraMap_eq fun d ↦
    ((y1JAlgHom D L).commutes d).symm
  have _ : IsScalarTower D D[X] A_loc := IsScalarTower.of_algebraMap_eq fun d ↦
    (IsScalarTower.algebraMap_apply D A A_loc d).trans
      ((congrArg (algebraMap A A_loc) (IsScalarTower.algebraMap_apply D D[X] A d)).trans
        (IsScalarTower.algebraMap_apply D[X] A A_loc _).symm)
  let e1 : (S ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] B)) ≃+* (S ⊗[D[X]] B) :=
    (Algebra.TensorProduct.cancelBaseChange D[X] D⟦X⟧ S S B).toRingEquiv
  let e2 : (S ⊗[D[X]] B) ≃+* (S ⊗[D[X]] B_loc) :=
    (tensorLocalizationAwayEquiv (M_loc := B_loc) (Polynomial.X : D[X])
      (isUnit_X_tatePuncturedDisc D L)).toRingEquiv
  have hA_X : algebraMap D[X] A_loc Polynomial.X = algebraMap A A_loc (y1JInvariant D L) :=
    congrArg (algebraMap A A_loc) (y1JAlgHom_X D L)
  let eOv : B_loc ≃ₐ[D] A_loc := y1InfCycloOverlapEquiv L h4
  have hA_inv : eOv (algebraMap D[X] B_loc Polynomial.X) *
      algebraMap D[X] A_loc Polynomial.X = 1 :=
    (congrArg (eOv (algebraMap D[X] B_loc Polynomial.X) * ·) hA_X).trans
      (y1InfCycloOverlapEquiv_X_mul_j L h4)
  let e3 : (S ⊗[D[X]] B_loc) ≃+* (SJ ⊗[D[X]] A_loc) :=
    tensorPolyInvEquivOfEquiv (discToLocJEquiv D L) eOv (discToLocJEquiv_X_mul_j D L) hA_inv
  exact e1.trans (e2.trans e3)

private theorem y1InfCycloToCoordLocEquiv_tmul (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (a : TatePuncturedDisc (CycloBase L) L) (f : (CycloBase L)⟦X⟧) (x : Y1InfRingCyclo L h4) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
    y1InfCycloToCoordLocEquiv L h4 (a ⊗ₜ[D⟦X⟧] (f ⊗ₜ[D[X]] x)) =
      (⟨a.val * algebraMap D⟦X⟧ (PowerSeriesLoc D) (tateRecJSubstAlgHom D L f)⟩ :
          PowerSeriesLocJ D L) ⊗ₜ[D[X]]
        y1InfCycloOverlapEquiv L h4
          (algebraMap (Y1InfRingCyclo L h4)
            (Localization.Away (algebraMap D[X] (Y1InfRingCyclo L h4) Polynomial.X)) x) := by
  dsimp only
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let S := TatePuncturedDisc D L
  let Sloc := PowerSeriesLoc D
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let _ : Algebra D (Y1InfRingCyclo L h4) :=
    ((algebraMap D[X] (Y1InfRingCyclo L h4)).comp Polynomial.C).toAlgebra
  let B := Y1InfRingCyclo L h4
  let B_loc := Localization.Away (algebraMap D[X] B Polynomial.X)
  let A_loc := Localization.Away (y1JInvariant D L)
  let eOv : B_loc ≃ₐ[D] A_loc := y1InfCycloOverlapEquiv L h4
  let _ : Algebra D[X] S :=
    ((algebraMap D⟦X⟧ S).comp Polynomial.coeToPowerSeries.ringHom).toAlgebra
  have _ : IsScalarTower D D[X] S := IsScalarTower.of_algebraMap_eq fun d ↦
    congrArg (algebraMap D⟦X⟧ S)
      ((Polynomial.coeToPowerSeries.ringHom_apply (φ := Polynomial.C d)).trans
        (Polynomial.coe_C d)).symm
  have _ : IsScalarTower D D[X] B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower D D[X] B_loc := IsScalarTower.of_algebraMap_eq fun d ↦
    (IsScalarTower.algebraMap_apply D B B_loc d).trans
      ((congrArg (algebraMap B B_loc) (IsScalarTower.algebraMap_apply D D[X] B d)).trans
        (IsScalarTower.algebraMap_apply D[X] B B_loc _).symm)
  let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
  have _ : IsScalarTower D D[X] (Y1CoordRing D L) := IsScalarTower.of_algebraMap_eq fun d ↦
    ((y1JAlgHom D L).commutes d).symm
  have _ : IsScalarTower D D[X] A_loc := IsScalarTower.of_algebraMap_eq fun d ↦
    (IsScalarTower.algebraMap_apply D (Y1CoordRing D L) A_loc d).trans
      ((congrArg (algebraMap (Y1CoordRing D L) A_loc)
        (IsScalarTower.algebraMap_apply D D[X] (Y1CoordRing D L) d)).trans
        (IsScalarTower.algebraMap_apply D[X] (Y1CoordRing D L) A_loc _).symm)
  unfold y1InfCycloToCoordLocEquiv
  dsimp only [RingEquiv.trans_apply]
  have h1 : ∀ hXt_S,
      tensorLocalizationAwayEquiv (M_loc := B_loc) (Polynomial.X : D[X]) hXt_S
        ((f • a) ⊗ₜ[D[X]] x) = (f • a) ⊗ₜ[D[X]] algebraMap B B_loc x := fun hXt_S ↦
    tensorLocalizationAwayEquiv_tmul (M_loc := B_loc) (Polynomial.X : D[X]) hXt_S (f • a) x
  have hfa : discToLocJEquiv D L (f • a) =
      ⟨a.val * algebraMap D⟦X⟧ Sloc (tateRecJSubstAlgHom D L f)⟩ :=
    PowerSeriesLocJ.ext (by
      change (TatePuncturedDisc.toLocEquiv D L (f • a)) = _
      rw [TatePuncturedDisc.toLocEquiv_apply, Algebra.smul_def, TatePuncturedDisc.val_mul,
        TatePuncturedDisc.val_algebraMap_powerSeries, mul_comm])
  exact (congrArg _ (h1 _)).trans
    ((tensorPolyInvEquivOfEquiv_tmul (discToLocJEquiv D L) eOv _ _
      (f • a) (algebraMap B B_loc x)).trans (congrArg (· ⊗ₜ[D[X]] _) hfa))

/-- Base-changing `y1InfRingCycloCompletionHom L h4` along `D⟦X⟧ → TatePuncturedDisc D L` yields a
bijection, by comparison with `y1CoordRingTensorPowerSeriesLocEquiv L h4`. -/
theorem bijective_lTensor_tatePuncturedDisc_y1InfRingCycloCompletionHom (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    Function.Bijective
      ((y1InfRingCycloCompletionHom L h4).toLinearMap.lTensor (TatePuncturedDisc D L)) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let S := TatePuncturedDisc D L
  let Sloc := PowerSeriesLoc D
  let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
  let B := Y1InfRingCyclo L h4
  let B_loc := Localization.Away (algebraMap D[X] B Polynomial.X)
  let _ : Algebra D[X] (Y1CoordRing D L) := (y1JAlgHom D L).toRingHom.toAlgebra
  let Ξ : (S ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] B)) ≃+* (SignedExactOrderPair L → S) :=
    (y1InfCycloToCoordLocEquiv L h4).trans (y1CoordLocTensorEquiv L h4)
  let ψ : (S ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] B)) →ₐ[S] (SignedExactOrderPair L → S) :=
    (cuspProductTensorDiscEquiv L).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id S S) (y1InfRingCycloCompletionHom L h4))
  have hagree : ∀ (a : S) (f : D⟦X⟧) (x : B), ψ (a ⊗ₜ[D⟦X⟧] (f ⊗ₜ[D[X]] x)) =
      Ξ (a ⊗ₜ[D⟦X⟧] (f ⊗ₜ[D[X]] x)) := fun a f x ↦ by
    funext s
    apply TatePuncturedDisc.ext
    have hlhs : (ψ (a ⊗ₜ[D⟦X⟧] (f ⊗ₜ[D[X]] x)) s).val =
        a.val * algebraMap D⟦X⟧ Sloc (tateRecJSubstAlgHom D L f) *
          tateSignedClassifyingHomCycloAway L h4 s
            (y1InfCycloOverlapEquiv L h4 (algebraMap B B_loc x)) := by
      let p := (cuspOrbitEquiv L).symm s
      have hp_eq : ((p.2 : ℕ) : ZMod L) +ᵥ p.1.out = s :=
        (cuspOrbitEquiv_apply L p).symm.trans ((cuspOrbitEquiv L).apply_symm_apply s)
      have h1 : (ψ (a ⊗ₜ[D⟦X⟧] (f ⊗ₜ[D[X]] x)) s).val =
          a.val * (cuspBranchToDiscHom L p.1 ((p.2 : ℕ) : ZMod L)
            (y1InfRingCycloCompletionHom L h4 (f ⊗ₜ[D[X]] x) p.1)).val := by
        change (cuspProductTensorDiscEquiv L
          (a ⊗ₜ[D⟦X⟧] y1InfRingCycloCompletionHom L h4 (f ⊗ₜ[D[X]] x)) s).val = _
        rw [cuspProduct_tensor_disc_equiv_tmul]
        rfl
      have h2 : (cuspBranchToDiscHom L p.1 ((p.2 : ℕ) : ZMod L)
            (y1InfRingCycloCompletionHom L h4 (f ⊗ₜ[D[X]] x) p.1)).val =
          algebraMap D⟦X⟧ Sloc (tateRecJSubstAlgHom D L f) *
            (cuspBranchToDiscHom L p.1 ((p.2 : ℕ) : ZMod L)
              (y1InfRingCycloCuspHom L h4 p.1 x)).val := by
        rw [y1InfRingCycloCompletionHom_tmul, map_mul, (cuspBranchToDiscHom L p.1 _).commutes,
          TatePuncturedDisc.val_mul, TatePuncturedDisc.val_algebraMap_powerSeries]
      have h3 : (cuspBranchToDiscHom L p.1 ((p.2 : ℕ) : ZMod L)
            (y1InfRingCycloCuspHom L h4 p.1 x)).val =
          tateSignedClassifyingHomCycloAway L h4 s
            (y1InfCycloOverlapEquiv L h4 (algebraMap B B_loc x)) :=
        (cuspBranchToDiscHom_y1InfRingCycloCuspHom L h4 p.1 ((p.2 : ℕ) : ZMod L) x).trans
          (congrArg (fun t ↦ tateSignedClassifyingHomCycloAway L h4 t
            (y1InfCycloOverlapEquiv L h4 (algebraMap B B_loc x))) hp_eq)
      exact h1.trans ((congrArg (a.val * ·) (h2.trans (congrArg _ h3))).trans
        (mul_assoc _ _ _).symm)
    have hrhs : (Ξ (a ⊗ₜ[D⟦X⟧] (f ⊗ₜ[D[X]] x)) s).val =
        a.val * algebraMap D⟦X⟧ Sloc (tateRecJSubstAlgHom D L f) *
          tateSignedClassifyingHomCycloAway L h4 s
            (y1InfCycloOverlapEquiv L h4 (algebraMap B B_loc x)) :=
      (congrArg (fun z ↦ (y1CoordLocTensorEquiv L h4 z s).val)
        (y1InfCycloToCoordLocEquiv_tmul L h4 a f x)).trans
        (y1CoordLocTensorEquiv_tmul_val L h4 s _ _)
    exact hlhs.trans hrhs.symm
  have hfun : (ψ : (S ⊗[D⟦X⟧] (D⟦X⟧ ⊗[D[X]] B)) → _) = Ξ := by
    have hring : ψ.toRingHom = Ξ.toRingHom := by
      apply Algebra.TensorProduct.ringHom_ext
      · refine RingHom.ext fun a ↦ ?_
        exact hagree a 1 1
      · apply Algebra.TensorProduct.ringHom_ext
        · refine RingHom.ext fun f ↦ ?_
          exact hagree 1 f 1
        · refine RingHom.ext fun x ↦ ?_
          exact hagree 1 1 x
    exact congrArg DFunLike.coe hring
  have hψ_bij : Function.Bijective ψ := hfun ▸ Ξ.bijective
  exact (Function.Bijective.of_comp_iff' (cuspProductTensorDiscEquiv L).bijective _).mp hψ_bij

/-- **Formal cusp completion isomorphism over `D⟦X⟧`**:
`D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4 ≃ₐ[D⟦X⟧] (c : CuspIndex L) → TateBranchSeries D (cuspWidth c)`. -/
def y1InfRingCycloTensorPowerSeriesEquiv (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
      isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
    let D := CycloBase L
    let _ : Algebra D[X] (Y1FunctionField (CycloField L) L) := (y1InvJPolyHomCyclo L h4).toAlgebra
    D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4 ≃ₐ[D⟦X⟧]
      ((c : CuspIndex L) → TateBranchSeries D (cuspWidth c : ℕ)) := by
  let _ : IsDomain (Y1CoordRing (CycloField L) L) :=
    isDomain_y1CoordRing_of_ringHom_complex (cycloFieldToComplex L) L h4
  let D := CycloBase L
  let F := Y1FunctionField (CycloField L) L
  let _ : Algebra D[X] F := (y1InvJPolyHomCyclo L h4).toAlgebra
  let C := (c : CuspIndex L) → TateBranchSeries D (cuspWidth c : ℕ)
  have _ : Module.Finite D[X] (Y1InfRingCyclo L h4) := moduleFinite_y1InfRingCyclo L h4
  have _ : Module.Flat D[X] D⟦X⟧ := moduleFlat_polynomial_powerSeries D
  have _ : Module.Finite D⟦X⟧ C := inferInstance
  have hDX_inj : Function.Injective (algebraMap D[X] F) := by
    have hEq : y1InvJPolyHomCyclo L h4 =
        (y1InvJRatFuncHom (cycloFieldToComplex L) L h4).toRingHom.comp
          ((algebraMap (CycloField L)[X] (RatFunc (CycloField L))).comp
            (Polynomial.mapRingHom (cycloBaseToField L))) := by
      refine Polynomial.ringHom_ext (fun u ↦ ?_) ?_
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1InvJPolyHomCyclo_C]
        change algebraMap (CycloField L) F (cycloBaseToField L u) =
          y1InvJRatFuncHom (cycloFieldToComplex L) L h4
            (algebraMap (CycloField L)[X] (RatFunc (CycloField L))
              (Polynomial.C (cycloBaseToField L u)))
        rw [← Polynomial.algebraMap_eq,
          ← IsScalarTower.algebraMap_apply (CycloField L) (CycloField L)[X]
            (RatFunc (CycloField L))]
        exact ((y1InvJRatFuncHom (cycloFieldToComplex L) L h4).commutes _).symm
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, y1InvJPolyHomCyclo_X]
        rw [RatFunc.algebraMap_X]
        exact (y1InvJRatFuncHom_X (cycloFieldToComplex L) L h4).symm
    change Function.Injective (y1InvJPolyHomCyclo L h4)
    rw [hEq]
    have h1 : Function.Injective (Polynomial.mapRingHom (cycloBaseToField L)) :=
      Polynomial.map_injective (cycloBaseToField L) (IsFractionRing.injective D (CycloField L))
    have h2 : Function.Injective (algebraMap (CycloField L)[X] (RatFunc (CycloField L))) :=
      IsFractionRing.injective (CycloField L)[X] (RatFunc (CycloField L))
    have h3 : Function.Injective (y1InvJRatFuncHom (cycloFieldToComplex L) L h4) :=
      (y1InvJRatFuncHom (cycloFieldToComplex L) L h4).injective
    exact h3.comp (h2.comp h1)
  have hX_reg_C : IsSMulRegular C (PowerSeries.X : D⟦X⟧) := by
    intro f g hfg
    dsimp only at hfg
    funext c
    apply TateBranchSeries.ext
    have hc := congrArg (fun h : C ↦ (h c).val) hfg
    rw [Pi.smul_apply, Pi.smul_apply, TateBranchSeries.val_smul_powerSeries,
      TateBranchSeries.val_smul_powerSeries, tateRecJSubstAlgHom_X] at hc
    obtain ⟨u, hu⟩ := exists_unit_tateRecJPowerSeries D (cuspWidth c : ℕ)
    have hne : tateRecJPowerSeries D (cuspWidth c : ℕ) ≠ 0 := by
      rw [hu]
      exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) u.ne_zero
    exact mul_left_cancel₀ hne hc
  have hX_reg_M : IsSMulRegular (D⟦X⟧ ⊗[D[X]] Y1InfRingCyclo L h4) (PowerSeries.X : D⟦X⟧) := by
    let B := Y1InfRingCyclo L h4
    have hXB_ne : algebraMap D[X] B Polynomial.X ≠ 0 := fun h0 ↦ by
      have h1 : algebraMap D[X] F Polynomial.X = 0 := congrArg Subtype.val h0
      exact Polynomial.X_ne_zero (hDX_inj (h1.trans (map_zero _).symm))
    let mulX : B →ₗ[D[X]] B := LinearMap.mulLeft D[X] (algebraMap D[X] B Polynomial.X)
    have hmulX_inj : Function.Injective mulX := fun x y hxy ↦ mul_left_cancel₀ hXB_ne hxy
    have hl_inj : Function.Injective (mulX.lTensor D⟦X⟧) :=
      Module.Flat.lTensor_preserves_injective_linearMap mulX hmulX_inj
    intro x y hxy
    apply hl_inj
    have hEq : ∀ z : D⟦X⟧ ⊗[D[X]] B, mulX.lTensor D⟦X⟧ z = (PowerSeries.X : D⟦X⟧) • z := fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul s b =>
        change s ⊗ₜ[D[X]] (algebraMap D[X] B Polynomial.X * b) = (PowerSeries.X * s) ⊗ₜ[D[X]] b
        rw [← Algebra.smul_def, ← TensorProduct.smul_tmul,
          Algebra.smul_def (R := D[X]) (A := D⟦X⟧)]
        change (Polynomial.coeToPowerSeries.ringHom Polynomial.X * s) ⊗ₜ[D[X]] b = _
        rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
      | add z₁ z₂ h₁ h₂ => simp [map_add, smul_add, h₁, h₂]
    rwa [hEq, hEq]
  have hS_bij := bijective_lTensor_tatePuncturedDisc_y1InfRingCycloCompletionHom L h4
  have hφ_inj : Function.Injective (y1InfRingCycloCompletionHom L h4) :=
    injective_of_lTensor_tatePuncturedDisc_injective L
      (y1InfRingCycloCompletionHom L h4).toLinearMap hX_reg_M hS_bij.1
  have hX_kill : ∃ N₀ : ℕ, ∀ v : C,
      (PowerSeries.X : D⟦X⟧) ^ N₀ • v ∈ Set.range (y1InfRingCycloCompletionHom L h4) :=
    exists_pow_smul_mem_range_of_lTensor_tatePuncturedDisc_surjective L
      (y1InfRingCycloCompletionHom L h4).toLinearMap hS_bij.2
  have hbij : Function.Bijective (y1InfRingCycloCompletionHom L h4) :=
    bijective_integralClosure_tensor_powerSeries hDX_inj hX_reg_C (Y1InfRingCyclo L h4) rfl
      (y1InfRingCycloCompletionHom L h4) hφ_inj hX_kill
  exact AlgEquiv.ofBijective (y1InfRingCycloCompletionHom L h4) hbij

end FormalCompletionIsomorphism

end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
