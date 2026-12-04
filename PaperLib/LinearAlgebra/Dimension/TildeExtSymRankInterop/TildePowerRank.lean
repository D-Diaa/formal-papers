module

public import PaperLib.RingTheory.Projective.GrassChartProjModInterop.GrassmannianChartProjectiveQuotientBridge
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Affine
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Affine
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.Order.Hom.PowersetCard

/-!
# Affine Tilde Exterior-Symmetric Power Interoperability, Plücker Determinant Lines, and Free Ranks

Let `R` be a commutative ring, `M` an `R`-module, and `N : Module.Grassmannian.chart R x` a point
in the standard affine chart determined by a tuple `x : Fin k → M`. Under standard Lean axioms,
this module connects the associated-sheaf exterior-power and symmetric-power comparisons
`TauCeti.AlgebraicGeometry.tildeExteriorPowerIso`,
`TauCeti.AlgebraicGeometry.tildeSymmetricPowerIso`, and their affine pullback compatibilities with
Grassmannian chart trivializations, top-exterior Plücker determinant lines, free-module rank
formulas, and explicit Plücker coordinates in `Gr(2, 4)`.

## Main definitions

* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop.chartQuotBasis`,
  `chartQuotDetEquiv`, `chartQuotDetIso`, and `sheafExteriorPowerChartQuotDetIso`: ordered basis
  of a chart quotient `M ⧸ N.1.toSubmodule`, its top-exterior determinant trivializations, and its
  sheaf-level trivialization on `Spec R`.
* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop.tildeExteriorSymmetricIso` and
  `tildeExteriorSymmetricNatIso`: composite affine comparison identifying
  `((⋀^k M)ᵈ)~` with `Symᵈ(⋀^k(M~))` and its natural isomorphism on `ModuleCat R`.
* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop.extendScalarsExteriorSymmetricIso` and
  `grassmannianQuotBaseChangeIso`: scalar-extension comparison for composite exterior-symmetric
  powers and Grassmannian quotient base change along `Module.Grassmannian.map`.
* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop.planeInFourSpaceMatrix` and
  `planeInFourSpaceVectors`: explicit `ℤ`-chart matrix and spanning vectors in `Gr(2, 4)`.

## Main results

* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop.finrank_chartQuot_exteriorPower_top`,
  `tildeExteriorPowerIso_pluckerDet_section`, and `tildeExteriorPowerIso_pluckerDet_line`:
  rank-one Plücker determinant line compatibility and chart-coordinate determinant evaluation on
  sheafified wedge sections.
* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop` global-section rank and freeness API:
  `moduleFree_gamma_sheafSymmetricPower_tilde`, `moduleFinite_gamma_sheafSymmetricPower_tilde`,
  `moduleFree_gamma_sheafExteriorPower_tilde`, `moduleFinite_gamma_sheafExteriorPower_tilde`,
  `tildeSymmetricPowerIso_freeRank_simp`, `tildeExteriorPowerIso_freeRank_simp`,
  `tildeSymmetricPowerIso_chartQuot_freeRank_simp`, and
  `tildeSymmetricPowerIso_pluckerDet_freeRank_simp`: global-section freeness, finiteness, and
  binomial/multichoose rank formulas.
* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop.tildeExteriorSymmetric_natIso_baseChange`
  and `tildeExteriorSymmetric_chartQuot_baseChange`: affine pullback commutativity for composite
  exterior-symmetric comparisons and Grassmannian chart quotients.
* `PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop.planeInFourSpace_plucker_quadric`:
  non-vanishing, coordinate evaluation, and Plücker quadric verification in `Gr(2, 4)`.

## References

* Robin Hartshorne, *Algebraic Geometry*, Springer, 1977.
* David Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Springer, 1995.
* Nicolas Bourbaki, *Algebra I: Chapters 1–3*, Springer-Verlag, 1989 (reprint 1998).
-/

public section

open CategoryTheory AlgebraicGeometry Module.Grassmannian TauCeti.AlgebraicGeometry TensorProduct
  Opposite

namespace PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop

open _root_.AlgebraicGeometry.TildePowerGrassChartInterop

/-! ### 1. Plücker top-exterior determinant line of a chart quotient -/

section ChartQuotientDetLine

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M] {k : ℕ}

private theorem chartQuotEquiv_symm_mk_local {x : Fin k → M} (N : chart R x) (m : M) :
    (chartQuotEquiv N).symm (Submodule.Quotient.mk m) = (chartEquiv R x N).1 m := by
  apply (chartQuotEquiv N).injective
  rw [LinearEquiv.apply_symm_apply, chartQuotEquiv_chartEquiv_apply]

/-- The ordered `R`-basis of the chart quotient `M ⧸ N.1.toSubmodule` obtained by transporting the
standard basis of `Fin k → R` along `chartQuotEquiv N`. -/
noncomputable def chartQuotBasis {x : Fin k → M} (N : chart R x) :
    Module.Basis (Fin k) R (M ⧸ N.1.toSubmodule) :=
  (Pi.basisFun R (Fin k)).map (chartQuotEquiv N)

/-- The `i`-th basis vector of `chartQuotBasis N` is the quotient class of `x i`. -/
@[simp]
theorem chartQuotBasis_apply {x : Fin k → M} (N : chart R x) (i : Fin k) :
    chartQuotBasis N i = Submodule.Quotient.mk (x i) := by
  simp [chartQuotBasis, Pi.basisFun_apply, chartQuotEquiv_apply, Fintype.linearCombination_apply]

/-- The `i`-th coordinate of a quotient class in `chartQuotBasis N` is the `i`-th component of its
image under `(chartQuotEquiv N).symm`. -/
@[simp]
theorem chartQuotBasis_repr {x : Fin k → M} (N : chart R x) (q : M ⧸ N.1.toSubmodule)
    (i : Fin k) :
    (chartQuotBasis N).repr q i = (chartQuotEquiv N).symm q i := by
  simp [chartQuotBasis]

/-- The `i`-th coordinate of `Submodule.Quotient.mk m` in `chartQuotBasis N` is the `i`-th
chart coordinate `(chartEquiv R x N).1 m i`. -/
theorem chartQuotBasis_repr_mk {x : Fin k → M} (N : chart R x) (m : M) (i : Fin k) :
    (chartQuotBasis N).repr (Submodule.Quotient.mk m) i = (chartEquiv R x N).1 m i := by
  rw [chartQuotBasis_repr, chartQuotEquiv_symm_mk_local]

/-- The top-exterior determinant trivialization `⋀[R]^k (M ⧸ N.1.toSubmodule) ≃ₗ[R] R` induced
by `chartQuotBasis N`. -/
noncomputable def chartQuotDetEquiv {x : Fin k → M} (N : chart R x) :
    (⋀[R]^k (M ⧸ N.1.toSubmodule)) ≃ₗ[R] R :=
  (chartQuotBasis N).exteriorPowerTopEquiv

/-- Evaluating `chartQuotDetEquiv N` on the top wedge of quotient classes yields the determinant
of the matrix of chart coordinates `(chartEquiv R x N).1 (m i) j`. -/
theorem chartQuotDetEquiv_apply_ιMulti {x : Fin k → M} (N : chart R x) (m : Fin k → M) :
    chartQuotDetEquiv N (exteriorPower.ιMulti R k (fun i ↦ Submodule.Quotient.mk (m i))) =
      (Matrix.of fun i j ↦ (chartEquiv R x N).1 (m i) j).det := by
  rw [chartQuotDetEquiv, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Module.Basis.det_apply]
  rw [← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.transpose_apply, Module.Basis.toMatrix_apply, chartQuotEquiv_symm_mk_local]

/-- The inverse of `chartQuotDetEquiv N` sends a scalar `r` to `r` times the wedge of the quotient
classes of the chart generators `x i`. -/
@[simp]
theorem chartQuotDetEquiv_symm_apply {x : Fin k → M} (N : chart R x) (r : R) :
    (chartQuotDetEquiv N).symm r =
      r • exteriorPower.ιMulti R k (fun i ↦ Submodule.Quotient.mk (x i)) := by
  rw [chartQuotDetEquiv, Module.Basis.exteriorPowerTopEquiv_symm_apply]
  congr 2
  funext i
  exact chartQuotBasis_apply N i

/-- Under `[InvariantBasisNumber R]`, the top exterior power `⋀[R]^k (M ⧸ N.1.toSubmodule)` of a
standard chart quotient has `R`-finrank `1`. -/
theorem finrank_chartQuot_exteriorPower_top [InvariantBasisNumber R] {x : Fin k → M}
    (N : chart R x) :
    Module.finrank R (⋀[R]^k (M ⧸ N.1.toSubmodule)) = 1 := by
  have : Nontrivial R := inferInstance
  have : StrongRankCondition R := commRing_strongRankCondition R
  rw [(chartQuotDetEquiv N).finrank_eq, Module.finrank_self]

end ChartQuotientDetLine

section AffineChartDetSheaf

universe u

variable {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M] [Module R M] {k : ℕ}

/-- The categorical determinant isomorphism
`(ModuleCat.of R (M ⧸ N.1.toSubmodule)).exteriorPower k ≅ ModuleCat.of R R` induced by
`chartQuotDetEquiv N`. -/
noncomputable def chartQuotDetIso {x : Fin k → M} (N : chart R x) :
    (ModuleCat.of R (M ⧸ N.1.toSubmodule)).exteriorPower k ≅ ModuleCat.of R R :=
  (chartQuotDetEquiv N).toModuleIso

/-- Evaluating `(chartQuotDetIso N).hom` on a decomposable top wedge of quotient classes produces
the determinant of the chart-coordinate matrix. -/
@[simp]
theorem chartQuotDetIso_hom_mk {x : Fin k → M} (N : chart R x) (m : Fin k → M) :
    (chartQuotDetIso N).hom
        (ModuleCat.exteriorPower.mk (M := ModuleCat.of R (M ⧸ N.1.toSubmodule))
          (fun i ↦ Submodule.Quotient.mk (m i))) =
      (Matrix.of fun i j ↦ (chartEquiv R x N).1 (m i) j).det :=
  chartQuotDetEquiv_apply_ιMulti N m

/-- The sheaf-level determinant trivialization identifying
`⋀^k ((M ⧸ N.1.toSubmodule)~)` with the structure sheaf `𝒪_{Spec R}` on `Spec R`. -/
noncomputable def sheafExteriorPowerChartQuotDetIso {x : Fin k → M} (N : chart R x) :
    (SheafOfModules.exteriorPower (Spec R).sheaf k).obj
        (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule))) ≅
      SheafOfModules.unit (Spec R).ringCatSheaf :=
  (tildeExteriorPowerIso k (ModuleCat.of R (M ⧸ N.1.toSubmodule))).symm ≪≫
    (tilde.functor R).mapIso (chartQuotDetIso N) ≪≫ tildeSelf

/-- Evaluating `(tilde.map (chartQuotDetIso N).hom)` after `(tildeExteriorPowerIso k _).inv` on the
sheafified wedge of `tilde.toOpen _ U (Submodule.Quotient.mk (m i))` over any open `U` yields the
associated section of the chart-coordinate determinant. -/
theorem tildeExteriorPowerIso_pluckerDet_section {x : Fin k → M} (N : chart R x)
    (U : (Spec R).Opens) (m : Fin k → M) :
    (tilde.map (chartQuotDetIso N).hom).val.app (.op U)
        ((tildeExteriorPowerIso k (ModuleCat.of R (M ⧸ N.1.toSubmodule))).inv.val.app (.op U)
          ((SheafOfModules.exteriorPowerIso k
              (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule)))).inv.val.app (.op U)
            (((PresheafOfModules.sheafificationAdjunction (𝟙 (Spec R).ringCatSheaf.obj)).unit.app
              ((PresheafOfModulesOfCommRing.exteriorPower (R := (Spec R).presheaf) k).obj
                (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule))).val)).app (.op U)
              (ModuleCat.exteriorPower.mk
                (M := PresheafOfModulesOfCommRing.obj (R := (Spec R).presheaf)
                  (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule))).val (.op U))
                (fun i ↦ tilde.toOpen (ModuleCat.of R (M ⧸ N.1.toSubmodule)) U
                  (Submodule.Quotient.mk (m i))))))) =
      tilde.toOpen (ModuleCat.of R R) U
        (Matrix.of fun i j ↦ (chartEquiv R x N).1 (m i) j).det := by
  rw [tildeExteriorPowerIso_inv_toOpen_mk k (ModuleCat.of R (M ⧸ N.1.toSubmodule)) U
    (fun i ↦ Submodule.Quotient.mk (m i))]
  rw [tilde_map_val_app_toOpen]
  exact congrArg (tilde.toOpen (ModuleCat.of R R) U) (chartQuotDetIso_hom_mk N m)

private noncomputable def gammaTildeIso (A : ModuleCat.{u} R) :
    A ≅ (moduleSpecΓFunctor (R := R)).obj (tilde A) :=
  (tilde.toTildeΓNatIso (R := R)).app A

/-- Compatibility of `tildeExteriorPowerIso` with the Plücker determinant line of a standard chart
quotient `M ⧸ N.1.toSubmodule`: commutative triangle to `𝒪_{Spec R}`, module and global-section
finrank equal to `1`, and explicit determinant evaluation on sheafified wedge sections. -/
theorem tildeExteriorPowerIso_pluckerDet_line [InvariantBasisNumber R] {x : Fin k → M}
    (N : chart R x) :
    (tildeExteriorPowerIso k (ModuleCat.of R (M ⧸ N.1.toSubmodule))).hom ≫
        (sheafExteriorPowerChartQuotDetIso N).hom =
      tilde.map (chartQuotDetIso N).hom ≫ tildeSelf.hom ∧
    Module.finrank R ((ModuleCat.of R (M ⧸ N.1.toSubmodule)).exteriorPower k) = 1 ∧
    Module.finrank R ((moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.exteriorPower (Spec R).sheaf k).obj
          (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule))))) = 1 ∧
    ∀ (U : (Spec R).Opens) (m : Fin k → M),
      (tilde.map (chartQuotDetIso N).hom).val.app (.op U)
          ((tildeExteriorPowerIso k (ModuleCat.of R (M ⧸ N.1.toSubmodule))).inv.val.app (.op U)
            ((SheafOfModules.exteriorPowerIso k
                (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule)))).inv.val.app (.op U)
              (((PresheafOfModules.sheafificationAdjunction
                  (𝟙 (Spec R).ringCatSheaf.obj)).unit.app
                ((PresheafOfModulesOfCommRing.exteriorPower (R := (Spec R).presheaf) k).obj
                  (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule))).val)).app (.op U)
                (ModuleCat.exteriorPower.mk
                  (M := PresheafOfModulesOfCommRing.obj (R := (Spec R).presheaf)
                    (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule))).val (.op U))
                  (fun i ↦ tilde.toOpen (ModuleCat.of R (M ⧸ N.1.toSubmodule)) U
                    (Submodule.Quotient.mk (m i))))))) =
        tilde.toOpen (ModuleCat.of R R) U
          (Matrix.of fun i j ↦ (chartEquiv R x N).1 (m i) j).det := by
  have : Nontrivial R := inferInstance
  have : StrongRankCondition R := commRing_strongRankCondition R
  refine ⟨?_, finrank_chartQuot_exteriorPower_top N, ?_,
    fun U m ↦ tildeExteriorPowerIso_pluckerDet_section N U m⟩
  · dsimp only [sheafExteriorPowerChartQuotDetIso, Iso.trans_hom]
    erw [Iso.hom_inv_id_assoc]
    rfl
  · let e : (ModuleCat.of R (M ⧸ N.1.toSubmodule)).exteriorPower k ≅
        (moduleSpecΓFunctor (R := R)).obj
          ((SheafOfModules.exteriorPower (Spec R).sheaf k).obj
            (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule)))) :=
      gammaTildeIso _ ≪≫
        (moduleSpecΓFunctor (R := R)).mapIso
          (tildeExteriorPowerIso k (ModuleCat.of R (M ⧸ N.1.toSubmodule)))
    rw [← e.toLinearEquiv.finrank_eq]
    exact finrank_chartQuot_exteriorPower_top N

end AffineChartDetSheaf

/-! ### 2. Global-section freeness, finiteness, and free-rank API -/

section FreeRankAPI

universe u

variable {R : CommRingCat.{u}}

private noncomputable def gammaSymmetricPowerTildeEquiv (M : ModuleCat.{u} R) (d : ℕ) :
    M.symmetricPower d ≃ₗ[R]
      (moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.symmetricPower (Spec R).sheaf d).obj (tilde M)) :=
  (gammaTildeIso (M.symmetricPower d) ≪≫
    (moduleSpecΓFunctor (R := R)).mapIso (tildeSymmetricPowerIso d M)).toLinearEquiv

private noncomputable def gammaExteriorPowerTildeEquiv (M : ModuleCat.{u} R) (n : ℕ) :
    M.exteriorPower n ≃ₗ[R]
      (moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj (tilde M)) :=
  (gammaTildeIso (M.exteriorPower n) ≪≫
    (moduleSpecΓFunctor (R := R)).mapIso (tildeExteriorPowerIso n M)).toLinearEquiv

private theorem moduleFree_exteriorPower (M : ModuleCat.{u} R) [Module.Free R M] (n : ℕ) :
    Module.Free R (M.exteriorPower n) :=
  inferInstanceAs (Module.Free R (⋀[R]^n M))

private theorem moduleFinite_exteriorPower (M : ModuleCat.{u} R)
    [Module.Finite R M] (n : ℕ) :
    Module.Finite R (M.exteriorPower n) :=
  inferInstanceAs (Module.Finite R (⋀[R]^n M))

private theorem finrank_exteriorPower_eq_choose [StrongRankCondition R] (M : ModuleCat.{u} R)
    [Module.Free R M] [Module.Finite R M] (n : ℕ) :
    Module.finrank R (M.exteriorPower n) = (Module.finrank R M).choose n := by
  have : Nontrivial R := inferInstance
  exact exteriorPower.finrank_eq R M n

/-- Global sections of `Symᵈ(M~)` form a free `R`-module whenever `M` is free. -/
theorem moduleFree_gamma_sheafSymmetricPower_tilde (M : ModuleCat.{u} R) [Module.Free R M]
    (d : ℕ) :
    Module.Free R ((moduleSpecΓFunctor (R := R)).obj
      ((SheafOfModules.symmetricPower (Spec R).sheaf d).obj (tilde M))) :=
  Module.Free.of_equiv (gammaSymmetricPowerTildeEquiv M d)

/-- Global sections of `Symᵈ(M~)` form a finite `R`-module whenever `M` is finite free. -/
theorem moduleFinite_gamma_sheafSymmetricPower_tilde (M : ModuleCat.{u} R) [Module.Free R M]
    [Module.Finite R M] (d : ℕ) :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj
      ((SheafOfModules.symmetricPower (Spec R).sheaf d).obj (tilde M))) :=
  Module.Finite.equiv (gammaSymmetricPowerTildeEquiv M d)

/-- Global sections of `⋀ⁿ(M~)` form a free `R`-module whenever `M` is free. -/
theorem moduleFree_gamma_sheafExteriorPower_tilde (M : ModuleCat.{u} R) [Module.Free R M]
    (n : ℕ) :
    Module.Free R ((moduleSpecΓFunctor (R := R)).obj
      ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj (tilde M))) := by
  have : Module.Free R (M.exteriorPower n) := moduleFree_exteriorPower M n
  exact Module.Free.of_equiv (gammaExteriorPowerTildeEquiv M n)

/-- Global sections of `⋀ⁿ(M~)` form a finite `R`-module whenever `M` is finite. -/
theorem moduleFinite_gamma_sheafExteriorPower_tilde (M : ModuleCat.{u} R)
    [Module.Finite R M] (n : ℕ) :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj
      ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj (tilde M))) := by
  have : Module.Finite R (M.exteriorPower n) := moduleFinite_exteriorPower M n
  exact Module.Finite.equiv (gammaExteriorPowerTildeEquiv M n)

/-- The `R`-finrank of global sections of `Symᵈ(M~)` for a finite free `R`-module `M` is
`(Module.finrank R M).multichoose d`. -/
@[simp]
theorem tildeSymmetricPowerIso_freeRank_simp [StrongRankCondition R] (M : ModuleCat.{u} R)
    [Module.Free R M] [Module.Finite R M] (d : ℕ) :
    Module.finrank R ((moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.symmetricPower (Spec R).sheaf d).obj (tilde M))) =
      (Module.finrank R M).multichoose d := by
  rw [← (gammaSymmetricPowerTildeEquiv M d).finrank_eq]
  exact TauCeti.SymmetricAlgebra.finrank_homogeneousSubmodule R M d

/-- The `R`-finrank of global sections of `⋀ⁿ(M~)` for a finite free `R`-module `M` is
`(Module.finrank R M).choose n`. -/
@[simp]
theorem tildeExteriorPowerIso_freeRank_simp [StrongRankCondition R] (M : ModuleCat.{u} R)
    [Module.Free R M] [Module.Finite R M] (n : ℕ) :
    Module.finrank R ((moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.exteriorPower (Spec R).sheaf n).obj (tilde M))) =
      (Module.finrank R M).choose n := by
  rw [← (gammaExteriorPowerTildeEquiv M n).finrank_eq]
  exact finrank_exteriorPower_eq_choose M n

/-- The `R`-finrank of global sections of `Symᵈ((M ⧸ N.1.toSubmodule)~)` for a standard chart
point `N : chart R x` is `k.multichoose d`. -/
@[simp]
theorem tildeSymmetricPowerIso_chartQuot_freeRank_simp [StrongRankCondition R] {M : Type u}
    [AddCommGroup M] [Module R M] {k : ℕ} {x : Fin k → M} (N : chart R x) (d : ℕ) :
    Module.finrank R ((moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.symmetricPower (Spec R).sheaf d).obj
          (tilde (ModuleCat.of R (M ⧸ N.1.toSubmodule))))) =
      k.multichoose d := by
  let Q : ModuleCat.{u} R := ModuleCat.of R (M ⧸ N.1.toSubmodule)
  have : Module.Free R Q := Module.Free.of_basis (chartQuotBasis N)
  have : Module.Finite R Q := Module.Finite.of_basis (chartQuotBasis N)
  rw [tildeSymmetricPowerIso_freeRank_simp Q d]
  have hrank : Module.finrank R Q = k := by
    rw [Module.finrank_eq_card_basis (chartQuotBasis N), Fintype.card_fin]
  rw [hrank]

/-- The `R`-finrank of global sections of `Symᵈ((⋀^k (M ⧸ N.1.toSubmodule))~)` for a standard
chart point `N : chart R x` is `1`. -/
@[simp]
theorem tildeSymmetricPowerIso_pluckerDet_freeRank_simp [StrongRankCondition R] {M : Type u}
    [AddCommGroup M] [Module R M] {k : ℕ} {x : Fin k → M} (N : chart R x) (d : ℕ) :
    Module.finrank R ((moduleSpecΓFunctor (R := R)).obj
        ((SheafOfModules.symmetricPower (Spec R).sheaf d).obj
          (tilde ((ModuleCat.of R (M ⧸ N.1.toSubmodule)).exteriorPower k)))) = 1 := by
  let L : ModuleCat.{u} R := (ModuleCat.of R (M ⧸ N.1.toSubmodule)).exteriorPower k
  have : Module.Free R L := Module.Free.of_equiv (chartQuotDetEquiv N).symm
  have : Module.Finite R L := Module.Finite.equiv (chartQuotDetEquiv N).symm
  rw [tildeSymmetricPowerIso_freeRank_simp L d]
  have : Nontrivial R := inferInstance
  have hrank : Module.finrank R L = 1 := finrank_chartQuot_exteriorPower_top N
  rw [hrank, Nat.multichoose_one]

end FreeRankAPI

/-! ### 3. Composite exterior-symmetric natural isomorphism and base change -/

section CompositeNatIsoAndBaseChange

universe u

/-- Composite affine comparison identifying `((⋀^k M)ᵈ)~` with `Symᵈ(⋀^k(M~))` on `Spec R`. -/
@[expose]
noncomputable def tildeExteriorSymmetricIso (R : CommRingCat.{u}) (k d : ℕ)
    (M : ModuleCat.{u} R) :
    tilde ((M.exteriorPower k).symmetricPower d) ≅
      (SheafOfModules.symmetricPower (Spec R).sheaf d).obj
        ((SheafOfModules.exteriorPower (Spec R).sheaf k).obj (tilde M)) :=
  tildeSymmetricPowerIso d (M.exteriorPower k) ≪≫
    (SheafOfModules.symmetricPower (Spec R).sheaf d).mapIso (tildeExteriorPowerIso k M)

private theorem tildeExteriorSymmetricIso_hom_naturality (R : CommRingCat.{u}) (k d : ℕ)
    {M N : ModuleCat.{u} R} (g : M ⟶ N) :
    tilde.map (ModuleCat.symmetricPower.map (ModuleCat.exteriorPower.map g k) d) ≫
        (tildeExteriorSymmetricIso R k d N).hom =
      (tildeExteriorSymmetricIso R k d M).hom ≫
        (SheafOfModules.symmetricPower (Spec R).sheaf d).map
          ((SheafOfModules.exteriorPower (Spec R).sheaf k).map (tilde.map g)) := by
  dsimp only [tildeExteriorSymmetricIso, Iso.trans_hom, Functor.mapIso_hom]
  have hsym := tildeSymmetricPowerIso_hom_naturality (R := R) d (ModuleCat.exteriorPower.map g k)
  have hext :
      (SheafOfModules.symmetricPower (Spec R).sheaf d).map
          (tilde.map (ModuleCat.exteriorPower.map g k) ≫ (tildeExteriorPowerIso k N).hom) =
        (SheafOfModules.symmetricPower (Spec R).sheaf d).map
            (tildeExteriorPowerIso k M).hom ≫
          (SheafOfModules.symmetricPower (Spec R).sheaf d).map
            ((SheafOfModules.exteriorPower (Spec R).sheaf k).map (tilde.map g)) := by
    erw [tildeExteriorPowerIso_hom_naturality k g, Functor.map_comp]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hsym)).trans
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans hext)).trans
        (Category.assoc _ _ _).symm))

/-- The composite affine exterior-symmetric comparisons assemble into a natural isomorphism of
functors `ModuleCat.{u} R ⥤ (Spec R).Modules`. -/
noncomputable def tildeExteriorSymmetricNatIso (R : CommRingCat.{u}) (k d : ℕ) :
    (ModuleCat.exteriorPower.functor R k ⋙ ModuleCat.symmetricPower.functor R d) ⋙
        tilde.functor R ≅
      tilde.functor R ⋙
        (SheafOfModules.exteriorPower (Spec R).sheaf k ⋙
          SheafOfModules.symmetricPower (Spec R).sheaf d) :=
  NatIso.ofComponents (tildeExteriorSymmetricIso R k d) fun g ↦
    tildeExteriorSymmetricIso_hom_naturality R k d g

/-- The forward component of `tildeExteriorSymmetricNatIso` at `M` is
`(tildeExteriorSymmetricIso R k d M).hom`. -/
@[simp]
theorem tildeExteriorSymmetricNatIso_hom_app (R : CommRingCat.{u}) (k d : ℕ)
    (M : ModuleCat.{u} R) :
    (tildeExteriorSymmetricNatIso R k d).hom.app M =
      (tildeExteriorSymmetricIso R k d M).hom := by
  rfl

/-- The inverse component of `tildeExteriorSymmetricNatIso` at `M` is
`(tildeExteriorSymmetricIso R k d M).inv`. -/
@[simp]
theorem tildeExteriorSymmetricNatIso_inv_app (R : CommRingCat.{u}) (k d : ℕ)
    (M : ModuleCat.{u} R) :
    (tildeExteriorSymmetricNatIso R k d).inv.app M =
      (tildeExteriorSymmetricIso R k d M).inv := by
  rfl

/-- The scalar-extension isomorphism for the composite exterior-symmetric power
`S ⊗_R Symᵈ(⋀^k M) ≅ Symᵈ(⋀^k(S ⊗_R M))`. -/
noncomputable def extendScalarsExteriorSymmetricIso {R S : CommRingCat.{u}} (φ : R ⟶ S) (k d : ℕ)
    (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars φ.hom).obj ((M.exteriorPower k).symmetricPower d) ≅
      (((ModuleCat.extendScalars φ.hom).obj M).exteriorPower k).symmetricPower d :=
  φ.hom.extendScalarsSymmetricPowerIso.{u, u, u} d (M.exteriorPower k) ≪≫
    (ModuleCat.symmetricPower.functor S d).mapIso
      (TauCeti.extendScalarsExteriorPowerIso.{u, u, u} φ.hom k M)

/-- Base-change commutativity for `tildeExteriorSymmetricNatIso`: pulling back along `Spec φ` and
applying the canonical symmetric-power and exterior-power pullback comparisons agrees with
identifying the pullback of `tilde` with scalar extension and applying
`extendScalarsExteriorSymmetricIso`. -/
theorem tildeExteriorSymmetric_natIso_baseChange {R S : CommRingCat.{u}} (φ : R ⟶ S) (k d : ℕ)
    (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback (Spec.map φ)).map
          ((tildeExteriorSymmetricNatIso R k d).hom.app M) ≫
        (Scheme.Modules.pullbackSymmetricPowerComparison (Spec.map φ) d).app
          ((SheafOfModules.exteriorPower (Spec R).sheaf k).obj (tilde M)) ≫
        (SheafOfModules.symmetricPower (Spec S).sheaf d).map
          ((Scheme.Modules.pullbackExteriorPowerComparison (Spec.map φ) k).app (tilde M)) ≫
        (SheafOfModules.symmetricPower (Spec S).sheaf d).map
          ((SheafOfModules.exteriorPower (Spec S).sheaf k).map
            ((tildeFunctorCompPullbackIso φ).hom.app M)) =
      (tildeFunctorCompPullbackIso φ).hom.app ((M.exteriorPower k).symmetricPower d) ≫
        tilde.map (extendScalarsExteriorSymmetricIso φ k d M).hom ≫
        (tildeExteriorSymmetricNatIso S k d).hom.app ((ModuleCat.extendScalars φ.hom).obj M) := by
  let P := Scheme.Modules.pullback (Spec.map φ)
  let S_R := SheafOfModules.symmetricPower (Spec R).sheaf d
  let S_S := SheafOfModules.symmetricPower (Spec S).sheaf d
  let E_S := SheafOfModules.exteriorPower (Spec S).sheaf k
  let K_Sym := Scheme.Modules.pullbackSymmetricPowerComparison (Spec.map φ) d
  let K_Ext := Scheme.Modules.pullbackExteriorPowerComparison (Spec.map φ) k
  let eExt := (TauCeti.extendScalarsExteriorPowerIso.{u, u, u} φ.hom k M).hom
  let eSym := (φ.hom.extendScalarsSymmetricPowerIso.{u, u, u} d (M.exteriorPower k)).hom
  have h1 : P.map ((tildeExteriorSymmetricNatIso R k d).hom.app M) =
      P.map (tildeSymmetricPowerIso d (M.exteriorPower k)).hom ≫
        P.map (S_R.map (tildeExteriorPowerIso k M).hom) := by
    rw [tildeExteriorSymmetricNatIso_hom_app]
    exact P.map_comp _ _
  have hnat : P.map (S_R.map (tildeExteriorPowerIso k M).hom) ≫
        K_Sym.app ((SheafOfModules.exteriorPower (Spec R).sheaf k).obj (tilde M)) =
      K_Sym.app (tilde (M.exteriorPower k)) ≫ S_S.map (P.map (tildeExteriorPowerIso k M).hom) :=
    K_Sym.naturality (tildeExteriorPowerIso k M).hom
  have hmerge : S_S.map (P.map (tildeExteriorPowerIso k M).hom) ≫
        S_S.map (K_Ext.app (tilde M)) ≫
        S_S.map (E_S.map ((tildeFunctorCompPullbackIso φ).hom.app M)) =
      S_S.map ((tildeFunctorCompPullbackIso φ).hom.app (M.exteriorPower k)) ≫
        S_S.map (tilde.map eExt) ≫
        S_S.map (tildeExteriorPowerIso k ((ModuleCat.extendScalars φ.hom).obj M)).hom := by
    erw [← S_S.map_comp, ← S_S.map_comp, ← S_S.map_comp, ← S_S.map_comp]
    exact congrArg S_S.map (pullback_tildeExteriorPowerIso_hom φ k M)
  have hsym := pullback_tildeSymmetricPowerIso_hom φ d (M.exteriorPower k)
  have hnatSym := tildeSymmetricPowerIso_hom_naturality (R := S) d eExt
  have stepA :
      P.map ((tildeExteriorSymmetricNatIso R k d).hom.app M) ≫
          K_Sym.app ((SheafOfModules.exteriorPower (Spec R).sheaf k).obj (tilde M)) ≫
          S_S.map (K_Ext.app (tilde M)) ≫
          S_S.map (E_S.map ((tildeFunctorCompPullbackIso φ).hom.app M)) =
        (P.map (tildeSymmetricPowerIso d (M.exteriorPower k)).hom ≫
            K_Sym.app (tilde (M.exteriorPower k)) ≫
            S_S.map ((tildeFunctorCompPullbackIso φ).hom.app (M.exteriorPower k))) ≫
          S_S.map (tilde.map eExt) ≫
          S_S.map (tildeExteriorPowerIso k ((ModuleCat.extendScalars φ.hom).obj M)).hom := by
    refine (congrArg (· ≫ _) h1).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (P.map (tildeSymmetricPowerIso d (M.exteriorPower k)).hom ≫ ·) ?_).trans
      (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) hnat).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (K_Sym.app (tilde (M.exteriorPower k)) ≫ ·) hmerge).trans ?_
    exact (Category.assoc _ _ _).symm
  have stepB :
      tilde.map eSym ≫
          (tildeSymmetricPowerIso d
            ((ModuleCat.extendScalars φ.hom).obj (M.exteriorPower k))).hom ≫
          S_S.map (tilde.map eExt) ≫
          S_S.map (tildeExteriorPowerIso k ((ModuleCat.extendScalars φ.hom).obj M)).hom =
        tilde.map (extendScalarsExteriorSymmetricIso φ k d M).hom ≫
          (tildeExteriorSymmetricNatIso S k d).hom.app ((ModuleCat.extendScalars φ.hom).obj M) := by
    have hmid :
        (tildeSymmetricPowerIso d
              ((ModuleCat.extendScalars φ.hom).obj (M.exteriorPower k))).hom ≫
            S_S.map (tilde.map eExt) ≫
            S_S.map (tildeExteriorPowerIso k ((ModuleCat.extendScalars φ.hom).obj M)).hom =
          tilde.map (ModuleCat.symmetricPower.map eExt d) ≫
            (tildeExteriorSymmetricNatIso S k d).hom.app
              ((ModuleCat.extendScalars φ.hom).obj M) := by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) hnatSym.symm).trans ?_
      exact Category.assoc _ _ _
    refine (congrArg (tilde.map eSym ≫ ·) hmid).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ _) (tilde.map_comp eSym (ModuleCat.symmetricPower.map eExt d)).symm
  refine stepA.trans ?_
  refine (congrArg (· ≫ _) hsym).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg ((tildeFunctorCompPullbackIso φ).hom.app
      ((M.exteriorPower k).symmetricPower d) ≫ ·) ?_
  exact (Category.assoc _ _ _).trans stepB

/-- The canonical isomorphism in `ModuleCat.{u} B` identifying the base-changed Grassmannian
quotient `(B ⊗[R] M) ⧸ (Module.Grassmannian.map f N).toSubmodule` with the scalar extension
`B ⊗[A] ((A ⊗[R] M) ⧸ N.toSubmodule)` induced by `Module.Grassmannian.baseChangeMkQEquiv`. -/
noncomputable def grassmannianQuotBaseChangeIso {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] {A B : CommRingCat.{u}} [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {k : ℕ}
    (N : G(k, A ⊗[R] M; A)) :
    ModuleCat.of B ((B ⊗[R] M) ⧸ (Module.Grassmannian.map f N).toSubmodule) ≅
      (ModuleCat.extendScalars (CommRingCat.ofHom f.toRingHom).hom).obj
        (ModuleCat.of A ((A ⊗[R] M) ⧸ N.toSubmodule)) :=
  let : Algebra A B := f.toAlgebra
  have : IsScalarTower R A B :=
    IsScalarTower.of_algebraMap_eq' (IsScalarTower.algebraMap_eq R A B)
  (Submodule.quotEquivOfEq _ _ (Module.Grassmannian.map_toSubmodule f N)).toModuleIso ≪≫
    (Module.Grassmannian.baseChangeMkQEquiv (R := R) (A := A) (B := B) N.toSubmodule).toModuleIso

/-- Base-change compatibility for `tildeExteriorSymmetricNatIso` specialized to a standard chart
quotient `Q = ModuleCat.of A ((A ⊗[R] M) ⧸ N.1.toSubmodule)` and its image
`Module.Grassmannian.map f N.1` via `grassmannianQuotBaseChangeIso` (`baseChangeMkQEquiv`). -/
theorem tildeExteriorSymmetric_chartQuot_baseChange {R M : Type u} [CommRing R] [AddCommGroup M]
    [Module R M] {A B : CommRingCat.{u}} [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {k d : ℕ}
    {x : Fin k → A ⊗[R] M} (N : chart A x) :
    let φ : A ⟶ B := CommRingCat.ofHom f.toRingHom
    let Q_A : ModuleCat.{u} A := ModuleCat.of A ((A ⊗[R] M) ⧸ N.1.toSubmodule)
    let Q_B : ModuleCat.{u} B :=
      ModuleCat.of B ((B ⊗[R] M) ⧸ (Module.Grassmannian.map f N.1).toSubmodule)
    let eQ : Q_B ≅ (ModuleCat.extendScalars φ.hom).obj Q_A :=
      grassmannianQuotBaseChangeIso f N.1
    (Scheme.Modules.pullback (Spec.map φ)).map
          ((tildeExteriorSymmetricNatIso A k d).hom.app Q_A) ≫
        (Scheme.Modules.pullbackSymmetricPowerComparison (Spec.map φ) d).app
          ((SheafOfModules.exteriorPower (Spec A).sheaf k).obj (tilde Q_A)) ≫
        (SheafOfModules.symmetricPower (Spec B).sheaf d).map
          ((Scheme.Modules.pullbackExteriorPowerComparison (Spec.map φ) k).app (tilde Q_A)) ≫
        (SheafOfModules.symmetricPower (Spec B).sheaf d).map
          ((SheafOfModules.exteriorPower (Spec B).sheaf k).map
            ((tildeFunctorCompPullbackIso φ).hom.app Q_A ≫ tilde.map eQ.inv)) =
      (tildeFunctorCompPullbackIso φ).hom.app ((Q_A.exteriorPower k).symmetricPower d) ≫
        tilde.map (extendScalarsExteriorSymmetricIso φ k d Q_A).hom ≫
        tilde.map (ModuleCat.symmetricPower.map (ModuleCat.exteriorPower.map eQ.inv k) d) ≫
        (tildeExteriorSymmetricNatIso B k d).hom.app Q_B := by
  intro φ Q_A Q_B eQ
  have hbc := tildeExteriorSymmetric_natIso_baseChange φ k d Q_A
  have hnat := (tildeExteriorSymmetricNatIso B k d).hom.naturality eQ.inv
  let E_B := SheafOfModules.exteriorPower (Spec B).sheaf k
  let S_B := SheafOfModules.symmetricPower (Spec B).sheaf d
  let A1 := (Scheme.Modules.pullback (Spec.map φ)).map
    ((tildeExteriorSymmetricNatIso A k d).hom.app Q_A)
  let A2 := (Scheme.Modules.pullbackSymmetricPowerComparison (Spec.map φ) d).app
    ((SheafOfModules.exteriorPower (Spec A).sheaf k).obj (tilde Q_A))
  let A3 := S_B.map ((Scheme.Modules.pullbackExteriorPowerComparison (Spec.map φ) k).app
    (tilde Q_A))
  let A4 := S_B.map (E_B.map ((tildeFunctorCompPullbackIso φ).hom.app Q_A))
  let A5 := S_B.map (E_B.map (tilde.map eQ.inv))
  let B1 := (tildeFunctorCompPullbackIso φ).hom.app ((Q_A.exteriorPower k).symmetricPower d)
  let B2 := tilde.map (extendScalarsExteriorSymmetricIso φ k d Q_A).hom
  let B3 := (tildeExteriorSymmetricNatIso B k d).hom.app ((ModuleCat.extendScalars φ.hom).obj Q_A)
  have hsplit : S_B.map (E_B.map ((tildeFunctorCompPullbackIso φ).hom.app Q_A ≫ tilde.map eQ.inv)) =
      A4 ≫ A5 :=
    (congrArg S_B.map (E_B.map_comp _ _)).trans (S_B.map_comp _ _)
  have hreassoc : A1 ≫ A2 ≫ A3 ≫ (A4 ≫ A5) = (A1 ≫ A2 ≫ A3 ≫ A4) ≫ A5 :=
    (congrArg (fun t ↦ A1 ≫ A2 ≫ t) (Category.assoc A3 A4 A5).symm).trans
      ((congrArg (fun t ↦ A1 ≫ t) (Category.assoc A2 (A3 ≫ A4) A5).symm).trans
        (Category.assoc A1 (A2 ≫ A3 ≫ A4) A5).symm)
  refine (congrArg (fun t ↦ A1 ≫ A2 ≫ A3 ≫ t) hsplit).trans ?_
  refine hreassoc.trans ?_
  refine (congrArg (· ≫ A5) hbc).trans ?_
  refine (Category.assoc B1 (B2 ≫ B3) A5).trans ?_
  refine congrArg (B1 ≫ ·) ?_
  refine (Category.assoc B2 B3 A5).trans ?_
  exact congrArg (B2 ≫ ·) hnat.symm

end CompositeNatIsoAndBaseChange

/-! ### 4. Concrete `Gr(2, 4)` chart and Plücker witness -/

section ConcreteGr24Witness

/-- The `2 × 2` integer chart-coordinate matrix `[[1, 2], [1, 3]]` defining an explicit plane in
`Gr(2, 4)`. -/
def planeInFourSpaceMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 2; 1, 3]

/-- The two graph basis vectors `![1, 0, -1, -2]` and `![0, 1, -1, -3]` in `ℤ⁴` spanning the
`Gr(2, 4)` chart point corresponding to `planeInFourSpaceMatrix`. -/
def planeInFourSpaceVectors : Fin 2 → Fin 4 → ℤ :=
  ![![1, 0, -1, -2], ![0, 1, -1, -3]]

private theorem plucker_fin2_pair (v : Fin 2 → Fin 4 → ℤ) (a b : Fin 4) (h : a < b) :
    TauCeti.plucker v ⟨{a, b}, Finset.card_pair h.ne⟩ = v 0 a * v 1 b - v 0 b * v 1 a := by
  let emb : Fin 2 ↪o Fin 4 :=
    OrderEmbedding.ofStrictMono ![a, b]
      (Fin.strictMono_iff_lt_succ.2 fun m ↦ by fin_cases m; exact h)
  have hsub : Set.powersetCard.ofFinEmbEquiv emb =
      (⟨{a, b}, Finset.card_pair h.ne⟩ : Set.powersetCard (Fin 4) 2) := by
    apply Subtype.ext
    ext i
    simp [Set.powersetCard.ofFinEmbEquiv, Set.powersetCard.val_ofFinEmb, emb, Fin.exists_fin_two,
      eq_comm]
  rw [← hsub, TauCeti.plucker_apply, Equiv.symm_apply_apply, Matrix.det_fin_two]
  rfl

/-- Non-vanishing of the Plücker vector, exact evaluation of all six Plücker coordinates, and
satisfaction of the Plücker quadric
`p(0,1) p(2,3) - p(0,2) p(1,3) + p(0,3) p(1,2) = 0` for `planeInFourSpaceVectors`. -/
theorem planeInFourSpace_plucker_quadric :
    let s01 : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Finset.card_pair (by decide)⟩
    let s02 : Set.powersetCard (Fin 4) 2 := ⟨{0, 2}, Finset.card_pair (by decide)⟩
    let s03 : Set.powersetCard (Fin 4) 2 := ⟨{0, 3}, Finset.card_pair (by decide)⟩
    let s12 : Set.powersetCard (Fin 4) 2 := ⟨{1, 2}, Finset.card_pair (by decide)⟩
    let s13 : Set.powersetCard (Fin 4) 2 := ⟨{1, 3}, Finset.card_pair (by decide)⟩
    let s23 : Set.powersetCard (Fin 4) 2 := ⟨{2, 3}, Finset.card_pair (by decide)⟩
    TauCeti.plucker planeInFourSpaceVectors ≠ 0 ∧
    TauCeti.plucker planeInFourSpaceVectors s01 = 1 ∧
    TauCeti.plucker planeInFourSpaceVectors s02 = -1 ∧
    TauCeti.plucker planeInFourSpaceVectors s03 = -3 ∧
    TauCeti.plucker planeInFourSpaceVectors s12 = 1 ∧
    TauCeti.plucker planeInFourSpaceVectors s13 = 2 ∧
    TauCeti.plucker planeInFourSpaceVectors s23 = 1 ∧
    TauCeti.plucker planeInFourSpaceVectors s01 * TauCeti.plucker planeInFourSpaceVectors s23 -
      TauCeti.plucker planeInFourSpaceVectors s02 * TauCeti.plucker planeInFourSpaceVectors s13 +
      TauCeti.plucker planeInFourSpaceVectors s03 * TauCeti.plucker planeInFourSpaceVectors s12 =
        0 := by
  intro s01 s02 s03 s12 s13 s23
  have h01 : TauCeti.plucker planeInFourSpaceVectors s01 = 1 := by
    simpa [s01, planeInFourSpaceVectors] using
      plucker_fin2_pair planeInFourSpaceVectors 0 1 (by decide)
  have h02 : TauCeti.plucker planeInFourSpaceVectors s02 = -1 := by
    simpa [s02, planeInFourSpaceVectors] using
      plucker_fin2_pair planeInFourSpaceVectors 0 2 (by decide)
  have h03 : TauCeti.plucker planeInFourSpaceVectors s03 = -3 := by
    simpa [s03, planeInFourSpaceVectors] using
      plucker_fin2_pair planeInFourSpaceVectors 0 3 (by decide)
  have h12 : TauCeti.plucker planeInFourSpaceVectors s12 = 1 := by
    simpa [s12, planeInFourSpaceVectors] using
      plucker_fin2_pair planeInFourSpaceVectors 1 2 (by decide)
  have h13 : TauCeti.plucker planeInFourSpaceVectors s13 = 2 := by
    simpa [s13, planeInFourSpaceVectors] using
      plucker_fin2_pair planeInFourSpaceVectors 1 3 (by decide)
  have h23 : TauCeti.plucker planeInFourSpaceVectors s23 = 1 := by
    simpa [s23, planeInFourSpaceVectors] using
      plucker_fin2_pair planeInFourSpaceVectors 2 3 (by decide)
  refine ⟨?_, h01, h02, h03, h12, h13, h23, ?_⟩
  · intro hzero
    have := congrFun hzero s01
    rw [h01] at this
    exact one_ne_zero this
  · rw [h01, h02, h03, h12, h13, h23]
    norm_num

/-- Explicit non-degenerate `Gr(2, 4)` chart and Plücker witness over `ℤ`: exhibits the standard
chart point `N` associated to `planeInFourSpaceMatrix` via `chartBasisEquiv`, verifies
`N.1.toSubmodule ≠ ⊥` and `N.1.toSubmodule ≠ ⊤`, computes the ranks of the quotient (`2`), the
submodule (`2`), the quotient determinant line (`1`), the exterior square `⋀²(ℤ⁴)` (`6`), and the
global sections of `Sym²(⋀²(ℤ⁴)~)` (`21`), and attaches the non-vanishing Plücker quadric. -/
private theorem planeInFourSpace_chartPlucker_witness :
    let b : Module.Basis (Fin 2 ⊕ Fin 2) ℤ (Fin 4 → ℤ) :=
      (Pi.basisFun ℤ (Fin 4)).reindex (finSumFinEquiv (m := 2) (n := 2)).symm
    let x : Fin 2 → ℤ ⊗[ℤ] (Fin 4 → ℤ) := fun j ↦ (1 : ℤ) ⊗ₜ[ℤ] b (Sum.inr j)
    let s01 : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Finset.card_pair (by decide)⟩
    let s02 : Set.powersetCard (Fin 4) 2 := ⟨{0, 2}, Finset.card_pair (by decide)⟩
    let s03 : Set.powersetCard (Fin 4) 2 := ⟨{0, 3}, Finset.card_pair (by decide)⟩
    let s12 : Set.powersetCard (Fin 4) 2 := ⟨{1, 2}, Finset.card_pair (by decide)⟩
    let s13 : Set.powersetCard (Fin 4) 2 := ⟨{1, 3}, Finset.card_pair (by decide)⟩
    let s23 : Set.powersetCard (Fin 4) 2 := ⟨{2, 3}, Finset.card_pair (by decide)⟩
    ∃ N : chart ℤ x,
      N.1.toSubmodule ≠ ⊥ ∧
      N.1.toSubmodule ≠ ⊤ ∧
      Module.finrank ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ) ⧸ N.1.toSubmodule) = 2 ∧
      Module.finrank ℤ N.1.toSubmodule = 2 ∧
      Module.finrank ℤ
        ((ModuleCat.of ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ) ⧸ N.1.toSubmodule)).exteriorPower 2) = 1 ∧
      Module.finrank ℤ ((ModuleCat.of ℤ (Fin 4 → ℤ)).exteriorPower 2) = 6 ∧
      Module.finrank ℤ ((moduleSpecΓFunctor (R := CommRingCat.of ℤ)).obj
        ((SheafOfModules.symmetricPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
          ((SheafOfModules.exteriorPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
            (tilde (ModuleCat.of ℤ (Fin 4 → ℤ)))))) = 21 ∧
      TauCeti.plucker planeInFourSpaceVectors ≠ 0 ∧
      TauCeti.plucker planeInFourSpaceVectors s01 * TauCeti.plucker planeInFourSpaceVectors s23 -
        TauCeti.plucker planeInFourSpaceVectors s02 * TauCeti.plucker planeInFourSpaceVectors s13 +
        TauCeti.plucker planeInFourSpaceVectors s03 * TauCeti.plucker planeInFourSpaceVectors s12 =
          0 := by
  intro b x s01 s02 s03 s12 s13 s23
  let N : chart ℤ x := (chartBasisEquiv b ℤ).symm planeInFourSpaceMatrix
  have hquotRank : Module.finrank ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ) ⧸ N.1.toSubmodule) = 2 := by
    rw [Module.finrank_eq_card_basis (chartQuotBasis N), Fintype.card_fin]
  have hsubFree : Module.Free ℤ N.1.toSubmodule := by
    have : Module.Free ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ)) :=
      Module.Free.of_equiv (TensorProduct.lid ℤ (Fin 4 → ℤ)).symm
    exact Submodule.free_of_isPrincipalIdealRing N.1.toSubmodule
  have hsubFin : Module.Finite ℤ N.1.toSubmodule := by
    have : Module.Finite ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ)) :=
      Module.Finite.equiv (TensorProduct.lid ℤ (Fin 4 → ℤ)).symm
    have : Module.Finite ℤ (N.1.toSubmodule × (Fin 2 → ℤ)) :=
      Module.Finite.equiv (chartSplittingEquiv N)
    exact Module.Finite.of_surjective (LinearMap.fst ℤ N.1.toSubmodule (Fin 2 → ℤ))
      Prod.fst_surjective
  have hsubRank : Module.finrank ℤ N.1.toSubmodule = 2 := by
    have hsplit : Module.finrank ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ)) =
        Module.finrank ℤ N.1.toSubmodule + Module.finrank ℤ (Fin 2 → ℤ) := by
      rw [(chartSplittingEquiv N).finrank_eq, Module.finrank_prod]
    have hlid : Module.finrank ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ)) = 4 := by
      erw [(TensorProduct.lid ℤ (Fin 4 → ℤ)).finrank_eq, Module.finrank_fin_fun]
    have hfin2 : Module.finrank ℤ (Fin 2 → ℤ) = 2 := Module.finrank_fin_fun ℤ
    omega
  have hbot : N.1.toSubmodule ≠ ⊥ := by
    intro h
    have h0 : Module.finrank ℤ N.1.toSubmodule = 0 := by
      rw [h]
      exact finrank_bot ℤ (ℤ ⊗[ℤ] (Fin 4 → ℤ))
    omega
  have htop : N.1.toSubmodule ≠ ⊤ := by
    intro h
    have h4 : Module.finrank ℤ N.1.toSubmodule = 4 := by
      rw [h, finrank_top]
      erw [(TensorProduct.lid ℤ (Fin 4 → ℤ)).finrank_eq, Module.finrank_fin_fun]
    omega
  have hext2 : Module.finrank ℤ ((ModuleCat.of ℤ (Fin 4 → ℤ)).exteriorPower 2) = 6 := by
    rw [finrank_exteriorPower_eq_choose (R := CommRingCat.of ℤ) (ModuleCat.of ℤ (Fin 4 → ℤ)) 2]
    have h4 : Module.finrank ℤ (ModuleCat.of ℤ (Fin 4 → ℤ)) = 4 := Module.finrank_fin_fun ℤ
    rw [h4]
    decide
  have hsymExt : Module.finrank ℤ ((moduleSpecΓFunctor (R := CommRingCat.of ℤ)).obj
      ((SheafOfModules.symmetricPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
        ((SheafOfModules.exteriorPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
          (tilde (ModuleCat.of ℤ (Fin 4 → ℤ)))))) = 21 := by
    let M4 : ModuleCat.{0} (CommRingCat.of ℤ) := ModuleCat.of ℤ (Fin 4 → ℤ)
    let eSheaf :
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
          (tilde (M4.exteriorPower 2)) ≅
        (SheafOfModules.symmetricPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
          ((SheafOfModules.exteriorPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj (tilde M4)) :=
      (SheafOfModules.symmetricPower (Spec (CommRingCat.of ℤ)).sheaf 2).mapIso
        (tildeExteriorPowerIso 2 M4)
    have hEq : Module.finrank ℤ ((moduleSpecΓFunctor (R := CommRingCat.of ℤ)).obj
          ((SheafOfModules.symmetricPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
            ((SheafOfModules.exteriorPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
              (tilde M4)))) =
        Module.finrank ℤ ((moduleSpecΓFunctor (R := CommRingCat.of ℤ)).obj
          ((SheafOfModules.symmetricPower (Spec (CommRingCat.of ℤ)).sheaf 2).obj
            (tilde (M4.exteriorPower 2)))) :=
      (((moduleSpecΓFunctor (R := CommRingCat.of ℤ)).mapIso eSheaf).symm).toLinearEquiv.finrank_eq
    have : Module.Free ℤ (M4.exteriorPower 2) :=
      moduleFree_exteriorPower (R := CommRingCat.of ℤ) M4 2
    have : Module.Finite ℤ (M4.exteriorPower 2) :=
      moduleFinite_exteriorPower (R := CommRingCat.of ℤ) M4 2
    rw [hEq, tildeSymmetricPowerIso_freeRank_simp (R := CommRingCat.of ℤ) (M4.exteriorPower 2) 2,
      hext2, Nat.multichoose_eq]
    decide
  obtain ⟨hne, _, _, _, _, _, _, hquad⟩ := planeInFourSpace_plucker_quadric
  exact ⟨N, hbot, htop, hquotRank, hsubRank, finrank_chartQuot_exteriorPower_top N, hext2,
    hsymExt, hne, hquad⟩

end ConcreteGr24Witness

end PaperLib.AlgebraicGeometry.TildePowerGrassChartInterop
