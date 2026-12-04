module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Morita.Matrix
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.SimpleRing.Basic
import TauCeti.Algebra.Category.ModuleCat.CartanMap.Morita
import TauCeti.Algebra.Category.ModuleCat.Equivalence
import TauCeti.CategoryTheory.Adjunction.Additive
import TauCeti.CategoryTheory.GrothendieckGroup.Exact
import TauCeti.CategoryTheory.ObjectProperty
import TauCeti.LinearAlgebra.Matrix.Charpoly.Newton

/-!
# Matrix Ideal Lattice, Center, Morita Invariance, and the Amitsur–Levitzki Theorem

This module develops structural matrix-ring results for `Matrix ι ι R` over arbitrary nonempty
finite index types `[Fintype ι] [DecidableEq ι] [Nonempty ι]`, together with a self-contained
formalization of the Amitsur–Levitzki theorem and staircase sharpness:

1. **Two-sided ideal lattice, center, and structural permanence**:
   - `mem_orderIsoMatrix_symm_iff`: characterization of membership in the inverse image
     `(TwoSidedIdeal.orderIsoMatrix).symm J` in terms of elementary matrices `Matrix.single i j r`.
   - Structural permanence between `R` and `Matrix ι ι R`: simplicity (`isSimpleRing_matrix_iff`,
     `isSimpleRing_matrix_divisionRing`), left Noetherian permanence
     (`isNoetherianRing_matrix_iff`), and left Artinian permanence (`isArtinianRing_matrix_iff`).
   - `matrixCenterRingEquiv`: explicit center ring isomorphism
     `Subring.center (Matrix ι ι R) ≃+* Subring.center R` via evaluation at `(i₀, i₀)` and
     `Matrix.scalar ι`, with no `[Small]` assumption.
2. **Matrix Morita equivalence and invariant preservation**:
   - Preservation and reflection of categorical and module-theoretic projectivity, injectivity, and
     finite generation directly along Mathlib's `ModuleCat.matrixEquivalence R i₀`
     (`projective_matrixEquivalence_functor_iff`, `moduleProjective_matrixEquivalence_functor_iff`,
     `moduleProjective_matrixEquivalence_inverse_iff`, `injective_matrixEquivalence_functor_iff`,
     `moduleInjective_matrixEquivalence_functor_iff`,
     `moduleInjective_matrixEquivalence_inverse_iff`, `moduleFinite_matrixEquivalence_functor_iff`,
     `moduleFinite_matrixEquivalence_inverse_iff`).
   - Subcategory pullbacks (`finiteProjectiveModules_inverseImage_matrixEquivalence`,
     `finiteModules_inverseImage_matrixEquivalence`) and Morita invariance of projective `K₀` and
     finite-module `G₀` (`matrixK0AddEquiv`, `matrixG0AddEquiv`, with `@[simp]` `_of` and
     `_symm_of` evaluation lemmas).
3. **Standard polynomial, Rosset's proof of Amitsur–Levitzki, and staircase sharpness**:
   - `standardPolynomial` with algebraic API over arbitrary unital rings (including char 2),
     `amitsurLevitzki_matrixRing_vanishes` via Rosset's exterior algebra argument, and
     `amitsurLevitzki_fintype_matrixRing_vanishes` for arbitrary `[Fintype ι] [DecidableEq ι]`.
   - Staircase sharpness over semirings (`staircaseMatrix`,
     `staircaseMatrix_prod_eq_zero_of_ne_one`, `staircaseMatrix_prod_one`,
     `exists_multilinear_ne_zero_of_lt_two_mul`), `standardPolynomial_staircase_ne_zero`, and the
     full characterization `amitsurLevitzki_iff_two_mul_card_le`, plus concrete `Fin 1`, `Fin 2`,
     and `Bool` witnesses.
-/

public section

namespace RingTheory.DiscDivisionMatrix

open CategoryTheory Matrix

/-! ### 1. Matrix Two-Sided Ideal Lattice, Center, and Structural Permanence -/

section IdealLatticeAndCenter

/-- An element `r : R` belongs to `(TwoSidedIdeal.orderIsoMatrix).symm J` if and only if every
elementary matrix `Matrix.single i j r` belongs to `J`. -/
theorem mem_orderIsoMatrix_symm_iff {R : Type*} [NonAssocRing R] {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (J : TwoSidedIdeal (Matrix ι ι R)) (r : R) :
    r ∈ (TwoSidedIdeal.orderIsoMatrix (R := R) (n := ι)).symm J ↔
      ∀ i j : ι, Matrix.single i j r ∈ J := by
  change RingCon.ofMatrix J.ringCon r 0 ↔ _
  simp only [RingCon.ofMatrix_rel, Matrix.single_zero]
  rfl

/-- A matrix ring `Matrix ι ι R` over a nonempty finite index type `ι` is simple if and only if
`R` is simple. -/
theorem isSimpleRing_matrix_iff (R : Type*) [NonAssocRing R] (ι : Type*)
    [Fintype ι] [Nonempty ι] :
    IsSimpleRing (Matrix ι ι R) ↔ IsSimpleRing R := by
  classical
  constructor
  · intro h
    let e := (TwoSidedIdeal.orderIsoMatrix (R := R) (n := ι)).symm
    exact ⟨e.isSimpleOrder_iff.mp h.simple⟩
  · intro h
    let e := TwoSidedIdeal.orderIsoMatrix (R := R) (n := ι)
    exact ⟨e.isSimpleOrder_iff.mp h.simple⟩

/-- Every matrix ring `Matrix ι ι D` over a division ring `D` and a nonempty finite index type `ι`
is a simple ring. -/
theorem isSimpleRing_matrix_divisionRing (D : Type*) [DivisionRing D] (ι : Type*)
    [Fintype ι] [Nonempty ι] :
    IsSimpleRing (Matrix ι ι D) :=
  (isSimpleRing_matrix_iff D ι).mpr (DivisionRing.isSimpleRing D)

/-- A matrix ring `Matrix ι ι R` over a nonempty finite index type `ι` is left Noetherian if and
only if `R` is left Noetherian. (Self-contained proof avoiding the currently broken upstream
`PaperLib.RingTheory.Morita.Invariants` module.) -/
theorem isNoetherianRing_matrix_iff (R : Type*) [Ring R] (ι : Type*)
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsNoetherianRing (Matrix ι ι R) ↔ IsNoetherianRing R := by
  constructor
  · intro hM
    rw [isNoetherianRing_iff, isNoetherian_iff] at hM ⊢
    have hStrict : StrictMono (Ideal.matrix (R := R) ι) :=
      Ideal.matrix_strictMono_of_nonempty ι
    exact Subrelation.wf (r := InvImage (· > ·) (Ideal.matrix (R := R) ι))
      (fun h => hStrict h) (InvImage.wf _ hM)
  · intro hR
    rw [isNoetherianRing_iff]
    have : IsNoetherian R (Matrix ι ι R) := by
      change IsNoetherian R (ι → ι → R)
      infer_instance
    exact isNoetherian_of_tower R inferInstance

/-- A matrix ring `Matrix ι ι R` over a nonempty finite index type `ι` is left Artinian if and only
if `R` is left Artinian. (Self-contained proof avoiding the currently broken upstream
`PaperLib.RingTheory.Morita.Invariants` module.) -/
theorem isArtinianRing_matrix_iff (R : Type*) [Ring R] (ι : Type*)
    [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsArtinianRing (Matrix ι ι R) ↔ IsArtinianRing R := by
  constructor
  · intro hM
    rw [isArtinianRing_iff] at hM ⊢
    have hStrict : StrictMono (Ideal.matrix (R := R) ι) :=
      Ideal.matrix_strictMono_of_nonempty ι
    exact Subrelation.wf (r := InvImage (· < ·) (Ideal.matrix (R := R) ι))
      (fun h => hStrict h) (InvImage.wf _ hM)
  · intro hR
    rw [isArtinianRing_iff]
    have : IsArtinian R (Matrix ι ι R) := by
      change IsArtinian R (ι → ι → R)
      infer_instance
    exact isArtinian_of_tower R inferInstance

private lemma mem_center_entry_of_mem_center (R : Type*) [Ring R] (ι : Type*)
    [Fintype ι] [DecidableEq ι] (i₀ : ι) {M : Matrix ι ι R}
    (hM : M ∈ Subring.center (Matrix ι ι R)) :
    M i₀ i₀ ∈ Subring.center R ∧ Matrix.scalar ι (M i₀ i₀) = M := by
  have hEq : M ∈ Set.center (Matrix ι ι R) := hM
  rw [Matrix.center_eq_scalar_image] at hEq
  obtain ⟨r, hr, rfl⟩ := hEq
  refine ⟨?_, ?_⟩
  · simpa only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] using
      (Subring.mem_center_iff.mpr fun g => ((Set.mem_center_iff.mp hr).comm g).symm)
  · simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]

/-- For any finite index type `ι` and basepoint `i₀ : ι`, evaluation at `(i₀, i₀)` defines a ring
isomorphism `Subring.center (Matrix ι ι R) ≃+* Subring.center R` with inverse given by
`Matrix.scalar ι`. -/
def matrixCenterRingEquiv (R : Type*) [Ring R] (ι : Type*)
    [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    Subring.center (Matrix ι ι R) ≃+* Subring.center R where
  toFun M := ⟨M.1 i₀ i₀, (mem_center_entry_of_mem_center R ι i₀ M.2).1⟩
  invFun r := ⟨Matrix.scalar ι r.1, by
    rw [Matrix.subringCenter_eq_scalar_map]
    exact ⟨r.1, r.2, rfl⟩⟩
  left_inv M := Subtype.ext (mem_center_entry_of_mem_center R ι i₀ M.2).2
  right_inv r := Subtype.ext (by simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq])
  map_mul' M N := Subtype.ext <| by
    have hM := (mem_center_entry_of_mem_center R ι i₀ M.2).2
    have hN := (mem_center_entry_of_mem_center R ι i₀ N.2).2
    change (M.1 * N.1) i₀ i₀ = M.1 i₀ i₀ * N.1 i₀ i₀
    rw [← hM, ← hN, ← map_mul]
    simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
  map_add' _ _ := Subtype.ext rfl

@[simp]
theorem matrixCenterRingEquiv_apply_val (R : Type*) [Ring R] (ι : Type*)
    [Fintype ι] [DecidableEq ι] (i₀ : ι) (M : Subring.center (Matrix ι ι R)) :
    ((matrixCenterRingEquiv R ι i₀ M : Subring.center R) : R) = M.1 i₀ i₀ := by
  rfl

@[simp]
theorem matrixCenterRingEquiv_symm_apply_val (R : Type*) [Ring R] (ι : Type*)
    [Fintype ι] [DecidableEq ι] (i₀ : ι) (r : Subring.center R) :
    (((matrixCenterRingEquiv R ι i₀).symm r : Subring.center (Matrix ι ι R)) :
      Matrix ι ι R) = Matrix.scalar ι r.1 := by
  rfl

end IdealLatticeAndCenter

/-! ### 2. Matrix Morita Equivalence and Invariant Preservation -/

section MoritaEquivalence

open Matrix.Module

section GeneralUniverses

universe u v

variable (R : Type u) [Ring R] (ι : Type v) [Fintype ι] [DecidableEq ι] (i₀ : ι)

/-- Categorical projectivity is preserved and reflected by `ModuleCat.matrixEquivalence R i₀`. -/
theorem projective_matrixEquivalence_functor_iff (X : ModuleCat.{max u v} R) :
    CategoryTheory.Projective ((ModuleCat.matrixEquivalence R i₀).functor.obj X) ↔
      CategoryTheory.Projective X :=
  (ModuleCat.matrixEquivalence R i₀).map_projective_iff X

/-- Module-theoretic projectivity is preserved and reflected by the forward matrix Morita functor
`M ↦ (ι → M)`. -/
theorem moduleProjective_matrixEquivalence_functor_iff (X : ModuleCat.{max u v} R) :
    Module.Projective (Matrix ι ι R) ((ModuleCat.matrixEquivalence R i₀).functor.obj X) ↔
      Module.Projective R X := by
  have : Small.{max u v} R := small_max R
  rw [IsProjective.iff_projective (R := Matrix ι ι R), IsProjective.iff_projective (R := R)]
  exact projective_matrixEquivalence_functor_iff R ι i₀ X

/-- Module-theoretic projectivity is preserved and reflected by the inverse matrix Morita functor
`N ↦ E_{i₀,i₀} • N`. -/
theorem moduleProjective_matrixEquivalence_inverse_iff
    (Y : ModuleCat.{max u v} (Matrix ι ι R)) :
    Module.Projective R ((ModuleCat.matrixEquivalence R i₀).inverse.obj Y) ↔
      Module.Projective (Matrix ι ι R) Y := by
  have : Small.{max u v} R := small_max R
  rw [IsProjective.iff_projective (R := R), IsProjective.iff_projective (R := Matrix ι ι R)]
  exact (ModuleCat.matrixEquivalence R i₀).symm.map_projective_iff Y

/-- Categorical injectivity is preserved and reflected by `ModuleCat.matrixEquivalence R i₀`. -/
theorem injective_matrixEquivalence_functor_iff (X : ModuleCat.{max u v} R) :
    CategoryTheory.Injective ((ModuleCat.matrixEquivalence R i₀).functor.obj X) ↔
      CategoryTheory.Injective X :=
  (ModuleCat.matrixEquivalence R i₀).map_injective_iff X

/-- Module-theoretic injectivity is preserved and reflected by the forward matrix Morita functor
`M ↦ (ι → M)`. -/
theorem moduleInjective_matrixEquivalence_functor_iff (X : ModuleCat.{max u v} R) :
    Module.Injective (Matrix ι ι R) ((ModuleCat.matrixEquivalence R i₀).functor.obj X) ↔
      Module.Injective R X := by
  rw [Module.injective_iff_injective_object (R := Matrix ι ι R),
    Module.injective_iff_injective_object (R := R)]
  exact injective_matrixEquivalence_functor_iff R ι i₀ X

/-- Module-theoretic injectivity is preserved and reflected by the inverse matrix Morita functor
`N ↦ E_{i₀,i₀} • N`. -/
theorem moduleInjective_matrixEquivalence_inverse_iff
    (Y : ModuleCat.{max u v} (Matrix ι ι R)) :
    Module.Injective R ((ModuleCat.matrixEquivalence R i₀).inverse.obj Y) ↔
      Module.Injective (Matrix ι ι R) Y := by
  rw [Module.injective_iff_injective_object (R := R),
    Module.injective_iff_injective_object (R := Matrix ι ι R)]
  exact (ModuleCat.matrixEquivalence R i₀).symm.map_injective_iff Y

/-- Finite generation of modules is preserved and reflected by the forward matrix Morita functor
`M ↦ (ι → M)`. -/
theorem moduleFinite_matrixEquivalence_functor_iff (X : ModuleCat.{max u v} R) :
    Module.Finite (Matrix ι ι R) ((ModuleCat.matrixEquivalence R i₀).functor.obj X) ↔
      Module.Finite R X :=
  (ModuleCat.matrixEquivalence R i₀).finite_functor_obj_iff X

/-- Finite generation of modules is preserved and reflected by the inverse matrix Morita functor
`N ↦ E_{i₀,i₀} • N`. -/
theorem moduleFinite_matrixEquivalence_inverse_iff
    (Y : ModuleCat.{max u v} (Matrix ι ι R)) :
    Module.Finite R ((ModuleCat.matrixEquivalence R i₀).inverse.obj Y) ↔
      Module.Finite (Matrix ι ι R) Y :=
  (ModuleCat.matrixEquivalence R i₀).symm.finite_functor_obj_iff Y

/-- `ModuleCat.matrixEquivalence R i₀` pulls back finitely generated `Matrix ι ι R`-modules to
finitely generated `R`-modules. -/
theorem finiteModules_inverseImage_matrixEquivalence :
    (ModuleCat.isFG.{max u v} (Matrix ι ι R)).inverseImage
      (ModuleCat.matrixEquivalence R i₀).functor = ModuleCat.isFG.{max u v} R :=
  (ModuleCat.matrixEquivalence R i₀).isFG_inverseImage

end GeneralUniverses

-- `TauCeti.finiteProjectiveModules` and `TauCeti.ExactK0` fix the module universe equal to the
-- ring universe `u`, so `ι : Type` keeps `Matrix ι ι R : Type u` for every `R : Type u`.
section ExactK0Invariance

universe u

variable (R : Type u) [Ring R] (ι : Type) [Fintype ι] [DecidableEq ι] (i₀ : ι)

/-- `ModuleCat.matrixEquivalence R i₀` pulls back finitely generated projective modules over
`Matrix ι ι R` to finitely generated projective `R`-modules. -/
theorem finiteProjectiveModules_inverseImage_matrixEquivalence :
    (TauCeti.finiteProjectiveModules (Matrix ι ι R)).inverseImage
      (ModuleCat.matrixEquivalence R i₀).functor = TauCeti.finiteProjectiveModules R :=
  (ModuleCat.matrixEquivalence R i₀).finiteProjectiveModules_inverseImage

/-- **Morita invariance of projective `K₀`**: `ModuleCat.matrixEquivalence R i₀` induces an
additive isomorphism between the exact Grothendieck groups of finitely generated projective modules
over `R` and over `Matrix ι ι R`. -/
noncomputable def matrixK0AddEquiv :
    TauCeti.ExactK0.{u} (TauCeti.finiteProjectiveModulesExactStructure R) ≃+
      TauCeti.ExactK0.{u}
        (TauCeti.finiteProjectiveModulesExactStructure (Matrix ι ι R)) :=
  let h := finiteProjectiveModules_inverseImage_matrixEquivalence R ι i₀
  let e := ModuleCat.matrixEquivalence R i₀
  TauCeti.ExactK0.mapEquiv
    (e.congrFullSubcategory h)
    (e.isConflationExact_finiteProjectiveModules_congrFullSubcategory_functor h)
    (e.isConflationExact_finiteProjectiveModules_congrFullSubcategory_inverse h)

@[simp]
theorem matrixK0AddEquiv_of (X : (TauCeti.finiteProjectiveModules R).FullSubcategory) :
    matrixK0AddEquiv R ι i₀ (TauCeti.ExactK0.of.{u} X) =
      TauCeti.ExactK0.of.{u}
        (((ModuleCat.matrixEquivalence R i₀).congrFullSubcategory
          (finiteProjectiveModules_inverseImage_matrixEquivalence R ι i₀)).functor.obj X) :=
  let h := finiteProjectiveModules_inverseImage_matrixEquivalence R ι i₀
  let e := ModuleCat.matrixEquivalence R i₀
  TauCeti.ExactK0.mapEquiv_of.{u, u, u, u, u + 1, u + 1}
    (e.congrFullSubcategory h)
    (e.isConflationExact_finiteProjectiveModules_congrFullSubcategory_functor h)
    (e.isConflationExact_finiteProjectiveModules_congrFullSubcategory_inverse h) X

@[simp]
theorem matrixK0AddEquiv_symm_of
    (Y : (TauCeti.finiteProjectiveModules (Matrix ι ι R)).FullSubcategory) :
    (matrixK0AddEquiv R ι i₀).symm (TauCeti.ExactK0.of.{u} Y) =
      TauCeti.ExactK0.of.{u}
        (((ModuleCat.matrixEquivalence R i₀).congrFullSubcategory
          (finiteProjectiveModules_inverseImage_matrixEquivalence R ι i₀)).inverse.obj Y) :=
  let h := finiteProjectiveModules_inverseImage_matrixEquivalence R ι i₀
  let e := ModuleCat.matrixEquivalence R i₀
  TauCeti.ExactK0.mapEquiv_symm_of.{u, u, u, u, u + 1, u + 1}
    (e.congrFullSubcategory h)
    (e.isConflationExact_finiteProjectiveModules_congrFullSubcategory_functor h)
    (e.isConflationExact_finiteProjectiveModules_congrFullSubcategory_inverse h) Y

/-- **Morita invariance of finite-module `G₀`**: `ModuleCat.matrixEquivalence R i₀` induces an
additive isomorphism between the exact Grothendieck groups of finitely generated modules over `R`
and over `Matrix ι ι R`. -/
noncomputable def matrixG0AddEquiv :
    TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure R) ≃+
      TauCeti.ExactK0.{u} (TauCeti.finiteModulesExactStructure (Matrix ι ι R)) :=
  let h := finiteModules_inverseImage_matrixEquivalence R ι i₀
  let e := ModuleCat.matrixEquivalence R i₀
  TauCeti.ExactK0.mapEquiv
    (e.congrFullSubcategory h)
    (e.isConflationExact_finiteModules_congrFullSubcategory_functor h)
    (e.isConflationExact_finiteModules_congrFullSubcategory_inverse h)

@[simp]
theorem matrixG0AddEquiv_of (X : FGModuleCat.{u} R) :
    matrixG0AddEquiv R ι i₀ (TauCeti.ExactK0.of.{u} X) =
      TauCeti.ExactK0.of.{u}
        (((ModuleCat.matrixEquivalence R i₀).congrFullSubcategory
          (finiteModules_inverseImage_matrixEquivalence R ι i₀)).functor.obj X) :=
  let h := finiteModules_inverseImage_matrixEquivalence R ι i₀
  let e := ModuleCat.matrixEquivalence R i₀
  TauCeti.ExactK0.mapEquiv_of.{u, u, u, u, u + 1, u + 1}
    (e.congrFullSubcategory h)
    (e.isConflationExact_finiteModules_congrFullSubcategory_functor h)
    (e.isConflationExact_finiteModules_congrFullSubcategory_inverse h) X

@[simp]
theorem matrixG0AddEquiv_symm_of (Y : FGModuleCat.{u} (Matrix ι ι R)) :
    (matrixG0AddEquiv R ι i₀).symm (TauCeti.ExactK0.of.{u} Y) =
      TauCeti.ExactK0.of.{u}
        (((ModuleCat.matrixEquivalence R i₀).congrFullSubcategory
          (finiteModules_inverseImage_matrixEquivalence R ι i₀)).inverse.obj Y) :=
  let h := finiteModules_inverseImage_matrixEquivalence R ι i₀
  let e := ModuleCat.matrixEquivalence R i₀
  TauCeti.ExactK0.mapEquiv_symm_of.{u, u, u, u, u + 1, u + 1}
    (e.congrFullSubcategory h)
    (e.isConflationExact_finiteModules_congrFullSubcategory_functor h)
    (e.isConflationExact_finiteModules_congrFullSubcategory_inverse h) Y

end ExactK0Invariance

end MoritaEquivalence

/-! ### 3. Standard Polynomial, Rosset's Proof of Amitsur–Levitzki, and Staircase Sharpness -/

section StandardPolynomial

/-- The standard alternating polynomial of degree `m` evaluated on a tuple `f : Fin m → A`:
`S_m(f_0, …, f_{m-1}) = ∑_{σ ∈ S_m} sgn(σ) f_{σ(0)} ⋯ f_{σ(m-1)}`. -/
def standardPolynomial {A : Type*} [Ring A] (m : ℕ) (f : Fin m → A) : A :=
  ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • (List.ofFn fun i : Fin m => f (σ i)).prod

theorem standardPolynomial_def {A : Type*} [Ring A] (m : ℕ) (f : Fin m → A) :
    standardPolynomial m f =
      ∑ σ : Equiv.Perm (Fin m),
        (Equiv.Perm.sign σ : ℤ) • (List.ofFn fun i : Fin m => f (σ i)).prod := by
  rfl

@[simp]
theorem standardPolynomial_zero {A : Type*} [Ring A] (f : Fin 0 → A) :
    standardPolynomial 0 f = 1 := by
  simp [standardPolynomial]

@[simp]
theorem standardPolynomial_one {A : Type*} [Ring A] (f : Fin 1 → A) :
    standardPolynomial 1 f = f 0 := by
  simp [standardPolynomial]

theorem standardPolynomial_two {A : Type*} [Ring A] (f : Fin 2 → A) :
    standardPolynomial 2 f = f 0 * f 1 - f 1 * f 0 := by
  rw [standardPolynomial_def]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · left
      ext i
      fin_cases i
      · exact congr_arg Fin.val h0
      · have h1 : σ 1 ≠ 0 := by
          intro h
          have := σ.injective (h.trans h0.symm)
          exact (show (1 : Fin 2) ≠ 0 by decide) this
        have hval : (σ 1).1 < 2 := (σ 1).2
        have hne : (σ 1).1 ≠ 0 := fun hv => h1 (Fin.ext hv)
        change (σ 1).1 = 1
        omega
    · right
      have h01 : σ 0 = 1 := by
        have hval : (σ 0).1 < 2 := (σ 0).2
        have hne : (σ 0).1 ≠ 0 := fun hv => h0 (Fin.ext hv)
        exact Fin.ext (by omega)
      ext i
      fin_cases i
      · change (σ 0).1 = (Equiv.swap (0 : Fin 2) 1 0).1
        simp [h01]
      · have h1 : σ 1 ≠ 1 := by
          intro h
          have := σ.injective (h.trans h01.symm)
          exact (show (1 : Fin 2) ≠ 0 by decide) this
        have hval : (σ 1).1 < 2 := (σ 1).2
        have hne : (σ 1).1 ≠ 1 := fun hv => h1 (Fin.ext hv)
        change (σ 1).1 = (Equiv.swap (0 : Fin 2) 1 1).1
        simp only [Equiv.swap_apply_right, Fin.val_zero]
        omega
  rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [List.ofFn_succ, sub_eq_add_neg]

theorem standardPolynomial_map {A B : Type*} [Ring A] [Ring B] (φ : A →+* B)
    (m : ℕ) (f : Fin m → A) :
    φ (standardPolynomial m f) = standardPolynomial m (φ ∘ f) := by
  simp only [standardPolynomial_def, map_sum, map_zsmul, map_list_prod, List.map_ofFn]
  rfl

theorem standardPolynomial_comp_perm {A : Type*} [Ring A] (m : ℕ) (f : Fin m → A)
    (τ : Equiv.Perm (Fin m)) :
    standardPolynomial m (f ∘ τ) = (Equiv.Perm.sign τ : ℤ) • standardPolynomial m f := by
  rw [standardPolynomial_def, standardPolynomial_def, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have hsign : (Equiv.Perm.sign (τ * σ) : ℤ) =
      (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ) := by
    simp [map_mul]
  have hτsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  change (Equiv.Perm.sign σ : ℤ) • (List.ofFn fun i : Fin m => f (τ (σ i))).prod =
    (Equiv.Perm.sign τ : ℤ) •
      (Equiv.Perm.sign (τ * σ) : ℤ) • (List.ofFn fun i : Fin m => f ((τ * σ) i)).prod
  rw [smul_smul, hsign, ← mul_assoc, hτsq, one_mul]
  rfl

/-- Expansion of `S_{m+1}` along the leading factor. -/
theorem standardPolynomial_succ {A : Type*} [Ring A] (m : ℕ) (f : Fin (m + 1) → A) :
    standardPolynomial (m + 1) f =
      ∑ i : Fin (m + 1),
        ((-1 : ℤ) ^ (i : ℕ)) • (f i * standardPolynomial m (f ∘ i.succAbove)) := by
  cases m with
  | zero =>
    simp [standardPolynomial_one, standardPolynomial_zero]
  | succ m =>
    rw [standardPolynomial_def]
    rw [Fintype.sum_equiv (Equiv.Perm.decomposeFin' (n := m)) _ (fun p =>
      (Equiv.Perm.sign (Equiv.Perm.decomposeFin'.symm p) : ℤ) •
        (List.ofFn fun k : Fin (m + 2) =>
          f (Equiv.Perm.decomposeFin'.symm p k)).prod)
      (fun σ => by simp)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [standardPolynomial_def, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Equiv.Perm.decomposeFin'_symm, Equiv.Perm.sign_decomposeFin'Symm,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_neg_one]
    rw [List.ofFn_succ, List.prod_cons, Equiv.Perm.decomposeFin'Symm_zero]
    have htail :
        (List.ofFn fun k : Fin (m + 1) =>
          f (Equiv.Perm.decomposeFin'Symm i σ k.succ)).prod =
          (List.ofFn fun k : Fin (m + 1) => (f ∘ i.succAbove) (σ k)).prod :=
      rfl
    rw [htail, mul_smul, ← mul_smul_comm]

/-- The standard polynomial vanishes whenever two arguments are equal, over any ring (including
characteristic 2). -/
theorem standardPolynomial_eq_zero_of_eq {A : Type*} [Ring A] {m : ℕ} {f : Fin m → A}
    {i j : Fin m} (hij : i ≠ j) (h : f i = f j) :
    standardPolynomial m f = 0 := by
  let τ : Equiv.Perm (Fin m) := Equiv.swap i j
  have hτ_sign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hij
  have hfτ : ∀ k : Fin m, f (τ k) = f k := fun k => by
    by_cases hki : k = i
    · subst hki; simp [τ, h]
    · by_cases hkj : k = j
      · subst hkj; simp [τ, h]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [standardPolynomial_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin m) => Equiv.Perm.sign σ = 1)]
  have hbij :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => ¬Equiv.Perm.sign σ = 1),
        (Equiv.Perm.sign σ : ℤ) • (List.ofFn fun k : Fin m => f (σ k)).prod =
      -(∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => Equiv.Perm.sign σ = 1),
        (Equiv.Perm.sign σ : ℤ) • (List.ofFn fun k : Fin m => f (σ k)).prod) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij (fun σ => τ * σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd h1 hσ
      · simp [map_mul, hτ_sign, hm1]
    · intro _ _ _ _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      refine ⟨τ * σ, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [map_mul, hτ_sign, hσ, mul_one]
        decide
      · simp [τ, ← mul_assoc]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · exact absurd h1 hσ
      · have hprod :
            (List.ofFn fun k : Fin m => f (τ (σ k))).prod =
              (List.ofFn fun k : Fin m => f (σ k)).prod := by
          congr 1
          exact List.ofFn_inj.mpr (funext fun k => hfτ (σ k))
        simp [map_mul, hτ_sign, hm1, hprod]
  rw [hbij, add_neg_cancel]

end StandardPolynomial

/-! #### Rosset's Exterior-Algebra Proof of the Amitsur–Levitzki Theorem -/

section AmitsurLevitzki

private def stdVec (K : Type*) [CommRing K] {d : ℕ} (k : Fin d) : Fin d → K :=
  Pi.single k (1 : K)

private lemma exterior_ι_single_commute_mul {K : Type*} [CommRing K] {d : ℕ}
    (i j k : Fin d) :
    ExteriorAlgebra.ι K (stdVec K k) *
        (ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K j)) =
      (ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K j)) *
        ExteriorAlgebra.ι K (stdVec K k) := by
  have h1 : ExteriorAlgebra.ι K (stdVec K k) * ExteriorAlgebra.ι K (stdVec K i) =
      -(ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K k)) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  have h2 : ExteriorAlgebra.ι K (stdVec K k) * ExteriorAlgebra.ι K (stdVec K j) =
      -(ExteriorAlgebra.ι K (stdVec K j) * ExteriorAlgebra.ι K (stdVec K k)) :=
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
  calc
    ExteriorAlgebra.ι K (stdVec K k) *
        (ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K j))
      = (ExteriorAlgebra.ι K (stdVec K k) * ExteriorAlgebra.ι K (stdVec K i)) *
          ExteriorAlgebra.ι K (stdVec K j) := (mul_assoc _ _ _).symm
    _ = -(ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K k)) *
          ExteriorAlgebra.ι K (stdVec K j) := by rw [h1]
    _ = -(ExteriorAlgebra.ι K (stdVec K i) *
          (ExteriorAlgebra.ι K (stdVec K k) * ExteriorAlgebra.ι K (stdVec K j))) := by
          rw [neg_mul, mul_assoc]
    _ = -(ExteriorAlgebra.ι K (stdVec K i) *
          -(ExteriorAlgebra.ι K (stdVec K j) * ExteriorAlgebra.ι K (stdVec K k))) := by rw [h2]
    _ = (ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K j)) *
          ExteriorAlgebra.ι K (stdVec K k) := by rw [mul_neg, neg_neg, mul_assoc]

private lemma exterior_ι_single_mul_mem_center {K : Type*} [CommRing K] {d : ℕ}
    (i j : Fin d) :
    ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K j) ∈
      Subalgebra.center K (ExteriorAlgebra K (Fin d → K)) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  refine ExteriorAlgebra.induction (C := fun y =>
    y * (ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K j)) =
    (ExteriorAlgebra.ι K (stdVec K i) * ExteriorAlgebra.ι K (stdVec K j)) * y) ?_ ?_ ?_ ?_ y
  · intro c
    exact Algebra.commutes c _
  · intro v
    have hv : v = ∑ k : Fin d, v k • stdVec K k := by
      ext t
      simp [stdVec, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [exterior_ι_single_commute_mul]
  · intro a b ha hb
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  · intro a b ha hb
    rw [add_mul, mul_add, ha, hb]

private lemma exterior_ι_single_anticomm_odd_prod {K : Type*} [CommRing K] {d : ℕ}
    (s : Fin d) :
    ∀ (m : ℕ) (g : Fin m → Fin d),
      ExteriorAlgebra.ι K (stdVec K s) *
          (List.ofFn fun t : Fin m => ExteriorAlgebra.ι K (stdVec K (g t))).prod =
        (-1 : K) ^ m •
          ((List.ofFn fun t : Fin m => ExteriorAlgebra.ι K (stdVec K (g t))).prod *
            ExteriorAlgebra.ι K (stdVec K s))
  | 0, _ => by simp
  | m + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, ← mul_assoc]
    have hswap : ExteriorAlgebra.ι K (stdVec K s) * ExteriorAlgebra.ι K (stdVec K (g 0)) =
        -(ExteriorAlgebra.ι K (stdVec K (g 0)) * ExteriorAlgebra.ι K (stdVec K s)) :=
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    rw [hswap, neg_mul, mul_assoc,
      exterior_ι_single_anticomm_odd_prod s m (fun i => g i.succ),
      Algebra.mul_smul_comm, ← neg_smul, pow_succ', neg_one_mul, ← mul_assoc]

private lemma matrix_sum_smul_pow {K : Type*} [CommRing K] {n d : ℕ}
    (u : Fin d → ExteriorAlgebra K (Fin d → K))
    (A : Fin d → Matrix (Fin n) (Fin n) K) :
    ∀ m : ℕ,
      (∑ k : Fin d, u k • (A k).map (algebraMap K (ExteriorAlgebra K (Fin d → K)))) ^ m =
        ∑ f : Fin m → Fin d,
          (List.ofFn fun t : Fin m => u (f t)).prod •
            ((List.ofFn fun t : Fin m => A (f t)).prod).map
              (algebraMap K (ExteriorAlgebra K (Fin d → K)))
  | 0 => by
    simp only [pow_zero, Finset.univ_unique, Finset.sum_singleton, List.ofFn_zero, List.prod_nil,
      one_smul]
    ext i j
    simp [Matrix.one_apply]
  | m + 1 => by
    rw [pow_succ', matrix_sum_smul_pow u A m, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin d) _ _ fun p => ?_
    rcases p with ⟨k, f⟩
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.mul_sum, map_sum, map_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcomm : algebraMap K (ExteriorAlgebra K (Fin d → K)) (A k i r) *
        (List.ofFn fun t : Fin m => u (f t)).prod =
        (List.ofFn fun t : Fin m => u (f t)).prod *
          algebraMap K (ExteriorAlgebra K (Fin d → K)) (A k i r) :=
      Algebra.commutes _ _
    calc
      u k * algebraMap K (ExteriorAlgebra K (Fin d → K)) (A k i r) *
          ((List.ofFn fun t : Fin m => u (f t)).prod *
            algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin m => A (f t)).prod r j))
        = u k * (algebraMap K (ExteriorAlgebra K (Fin d → K)) (A k i r) *
            (List.ofFn fun t : Fin m => u (f t)).prod) *
            algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin m => A (f t)).prod r j) := by
            simp only [mul_assoc]
      _ = u k * ((List.ofFn fun t : Fin m => u (f t)).prod *
            algebraMap K (ExteriorAlgebra K (Fin d → K)) (A k i r)) *
            algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin m => A (f t)).prod r j) := by rw [hcomm]
      _ = u k * (List.ofFn fun t : Fin m => u (f t)).prod *
            (algebraMap K (ExteriorAlgebra K (Fin d → K)) (A k i r) *
              algebraMap K (ExteriorAlgebra K (Fin d → K))
                ((List.ofFn fun t : Fin m => A (f t)).prod r j)) := by
            simp only [mul_assoc]

private lemma trace_rosset_even_pow_eq_zero {K : Type*} [CommRing K] [Algebra ℚ K]
    {n d : ℕ} (A : Fin d → Matrix (Fin n) (Fin n) K) (k : ℕ) (hk : 1 ≤ k) :
    let u : Fin d → ExteriorAlgebra K (Fin d → K) := fun r => ExteriorAlgebra.ι K (stdVec K r)
    let M : Matrix (Fin n) (Fin n) (ExteriorAlgebra K (Fin d → K)) :=
      ∑ r : Fin d, u r • (A r).map (algebraMap K (ExteriorAlgebra K (Fin d → K)))
    (M ^ (2 * k)).trace = 0 := by
  intro u M
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h2k : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  have hAnticomm : ∀ i j : Fin n,
      M i j * (M ^ (2 * m + 1)) j i = -((M ^ (2 * m + 1)) j i * M i j) := by
    intro i j
    rw [matrix_sum_smul_pow u A (2 * m + 1)]
    simp only [M, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun f _ => ?_
    have hcomm1 : algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j) *
        (List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod =
        (List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod *
          algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j) :=
      Algebra.commutes _ _
    have hcomm2 : algebraMap K (ExteriorAlgebra K (Fin d → K))
        ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i) * u r =
        u r * algebraMap K (ExteriorAlgebra K (Fin d → K))
          ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i) :=
      Algebra.commutes _ _
    have hcomm3 : algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j) *
        algebraMap K (ExteriorAlgebra K (Fin d → K))
          ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i) =
        algebraMap K (ExteriorAlgebra K (Fin d → K))
          ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i) *
          algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j) := by
      rw [← map_mul, ← map_mul, mul_comm]
    have hanti := exterior_ι_single_anticomm_odd_prod (K := K) r (2 * m + 1) f
    have hpow : (-1 : K) ^ (2 * m + 1) = -1 := by
      simp [pow_add, pow_mul]
    rw [hpow, neg_one_smul] at hanti
    calc
      u r * algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j) *
          ((List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod *
            algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i))
        = u r * (algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j) *
            (List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod) *
            algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i) := by
            simp only [mul_assoc]
      _ = (u r * (List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod) *
            (algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j) *
              algebraMap K (ExteriorAlgebra K (Fin d → K))
                ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i)) := by
            rw [hcomm1]; simp only [mul_assoc]
      _ = -((List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod * u r *
            (algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i) *
              algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j))) := by
            rw [hanti, neg_mul, hcomm3]
      _ = -((List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod *
            (u r * algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i)) *
            algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j)) := by
            simp only [mul_assoc]
      _ = -((List.ofFn fun t : Fin (2 * m + 1) => u (f t)).prod *
            algebraMap K (ExteriorAlgebra K (Fin d → K))
              ((List.ofFn fun t : Fin (2 * m + 1) => A (f t)).prod j i) *
            (u r * algebraMap K (ExteriorAlgebra K (Fin d → K)) (A r i j))) := by
            rw [← hcomm2]; simp only [mul_assoc]
  have htr : (M ^ (2 * (m + 1))).trace = -((M ^ (2 * (m + 1))).trace) := by
    have hL : M ^ (2 * (m + 1)) = M * M ^ (2 * m + 1) := by rw [h2k, pow_succ']
    have hR : M ^ (2 * (m + 1)) = M ^ (2 * m + 1) * M := by rw [h2k, pow_succ]
    conv_lhs => rw [hL]
    conv_rhs => rw [hR]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact hAnticomm i j
  have h2tr : (2 : ℚ) • (M ^ (2 * (m + 1))).trace = 0 := by
    rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, Nat.cast_smul_eq_nsmul, two_smul]
    exact add_eq_zero_iff_eq_neg.mpr htr
  have hinv := congr_arg (fun x => (2 : ℚ)⁻¹ • x) h2tr
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul,
    smul_zero] using hinv

private lemma pow_eq_zero_of_trace_pow_eq_zero {Z : Type*} [CommRing Z] [Algebra ℚ Z]
    {n : ℕ} (B : Matrix (Fin n) (Fin n) Z)
    (htr : ∀ k : ℕ, 1 ≤ k → (B ^ k).trace = 0) :
    B ^ n = 0 := by
  have : IsAddTorsionFree Z :=
    ⟨fun k hk a b _ hkn => by
      have hq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
      have hsmul : (k : ℚ) • a = (k : ℚ) • b := by
        simpa only [Nat.cast_smul_eq_nsmul] using hkn
      have hinv := congr_arg ((k : ℚ)⁻¹ • ·) hsmul
      simpa only [smul_smul, inv_mul_cancel₀ hq, one_smul] using hinv⟩
  have hchar : B.charpoly = (0 : Matrix (Fin n) (Fin n) Z).charpoly :=
    Matrix.charpoly_eq_of_trace_pow_eq rfl fun j hj _ => by
      rw [htr j hj, zero_pow (Nat.ne_of_gt hj), Matrix.trace_zero]
  have hch := Matrix.aeval_self_charpoly B
  rw [hchar, Matrix.charpoly_zero, Fintype.card_fin, map_pow, Polynomial.aeval_X] at hch
  exact hch

private lemma orderEmbedding_fin_eq_refl {d : ℕ} (e : Fin d ↪o Fin d) :
    e = RelEmbedding.refl (· ≤ ·) := by
  ext i
  have hle : ∀ j : Fin d, j ≤ e j := fun j => e.strictMono.id_le j
  have hsum : ∑ j : Fin d, (e j).1 = ∑ j : Fin d, j.1 :=
    Fintype.sum_bijective e ((Finite.injective_iff_bijective).mp e.injective) _ _ fun _ => rfl
  have hle_nat : ∀ j ∈ (Finset.univ : Finset (Fin d)), j.1 ≤ (e j).1 := fun j _ => hle j
  exact ((Finset.sum_eq_sum_iff_of_le hle_nat).mp hsum.symm i (Finset.mem_univ i)).symm

private lemma smul_ιMulti_pi_single_eq_zero_iff {K : Type*} [CommRing K] {d : ℕ} (c : K) :
    c • ExteriorAlgebra.ιMulti K d (stdVec K) = 0 ↔ c = 0 := by
  constructor
  · intro hc
    let b : Module.Basis (Fin d) K (Fin d → K) := Pi.basisFun K (Fin d)
    have hb_eq : b.ExteriorAlgebra Finset.univ =
        ExteriorAlgebra.ιMulti K d (stdVec K) := by
      rw [ExteriorAlgebra.basis_apply_ofCard (s_card := Finset.card_fin d)]
      change ExteriorAlgebra.ιMulti K d
        (b ∘ (Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (Finset.card_fin d)))) = _
      have hemb : Set.powersetCard.ofFinEmbEquiv.symm
          (Set.powersetCard.ofCard (Finset.card_fin d)) = RelEmbedding.refl (· ≤ ·) :=
        orderEmbedding_fin_eq_refl _
      rw [hemb]
      congr 1
      ext i j
      simp [b, stdVec, Pi.basisFun_apply]
    rw [← hb_eq] at hc
    have hrepr := congr_arg (fun x => b.ExteriorAlgebra.repr x Finset.univ) hc
    simpa only [map_smul, map_zero, Module.Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, Finsupp.zero_apply] using hrepr
  · rintro rfl
    exact zero_smul K _

private lemma amitsurLevitzki_of_algebra_rat {K : Type*} [CommRing K] [Algebra ℚ K]
    (n : ℕ) (A : Fin (2 * n) → Matrix (Fin n) (Fin n) K) :
    standardPolynomial (2 * n) A = 0 := by
  by_cases hn : n = 0
  · subst hn
    exact Subsingleton.elim _ _
  let E := ExteriorAlgebra K (Fin (2 * n) → K)
  let Z := Subalgebra.center K E
  let u : Fin (2 * n) → E := fun k => ExteriorAlgebra.ι K (stdVec K k)
  let M : Matrix (Fin n) (Fin n) E :=
    ∑ k : Fin (2 * n), u k • (A k).map (algebraMap K E)
  let B : Matrix (Fin n) (Fin n) Z :=
    ∑ k₁ : Fin (2 * n), ∑ k₂ : Fin (2 * n),
      (⟨u k₁ * u k₂, exterior_ι_single_mul_mem_center k₁ k₂⟩ : Z) •
        (A k₁ * A k₂).map (algebraMap K Z)
  have hBmap : B.map Z.val = M * M := by
    rw [show M * M = ∑ k₁ : Fin (2 * n), ∑ k₂ : Fin (2 * n),
        (u k₁ • (A k₁).map (algebraMap K E)) * (u k₂ • (A k₂).map (algebraMap K E)) by
      dsimp only [M]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]]
    refine Matrix.ext fun i j => ?_
    simp only [B, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum,
      map_mul, Matrix.mul_apply, Finset.mul_sum]
    simp only [Subalgebra.coe_val, Subalgebra.coe_algebraMap]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcomm : algebraMap K E (A k₁ i r) * u k₂ = u k₂ * algebraMap K E (A k₁ i r) :=
      Algebra.commutes _ _
    calc
      u k₁ * u k₂ * (algebraMap K E (A k₁ i r) * algebraMap K E (A k₂ r j))
        = u k₁ * (u k₂ * algebraMap K E (A k₁ i r)) * algebraMap K E (A k₂ r j) := by
          simp only [mul_assoc]
      _ = u k₁ * (algebraMap K E (A k₁ i r) * u k₂) * algebraMap K E (A k₂ r j) := by
          rw [← hcomm]
      _ = u k₁ * algebraMap K E (A k₁ i r) * (u k₂ * algebraMap K E (A k₂ r j)) := by
          simp only [mul_assoc]
  have hBpow : ∀ k : ℕ, (B ^ k).map Z.val = M ^ (2 * k) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_zero]
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      have hmap_mul : (B ^ (k + 1)).map Z.val = (B ^ k).map Z.val * B.map Z.val := by
        have hm := map_mul Z.val.toRingHom.mapMatrix (B ^ k) B
        rw [pow_succ]
        exact hm
      rw [hmap_mul, ih, hBmap, ← pow_two, ← pow_add, show 2 * k + 2 = 2 * (k + 1) by omega]
  have htrB : ∀ k : ℕ, 1 ≤ k → (B ^ k).trace = 0 := by
    intro k hk
    apply Subtype.ext
    have h1 : Z.val (B ^ k).trace = ((B ^ k).map Z.val).trace := by
      simp [Matrix.trace]
    rw [show ((B ^ k).trace : E) = Z.val (B ^ k).trace from rfl, h1, hBpow k]
    exact trace_rosset_even_pow_eq_zero A k hk
  let : Algebra ℚ Z := Algebra.compHom Z (algebraMap ℚ K)
  have hBn : B ^ n = 0 := pow_eq_zero_of_trace_pow_eq_zero B htrB
  have hM2n : M ^ (2 * n) = 0 := by
    rw [← hBpow n, hBn]
    ext i j
    simp
  have hexpand :
      M ^ (2 * n) =
        ExteriorAlgebra.ιMulti K (2 * n) (stdVec K) •
          (standardPolynomial (2 * n) A).map (algebraMap K E) := by
    rw [matrix_sum_smul_pow u A (2 * n)]
    have hfilt :
        ∑ f : Fin (2 * n) → Fin (2 * n),
          (List.ofFn fun t : Fin (2 * n) => u (f t)).prod •
            ((List.ofFn fun t : Fin (2 * n) => A (f t)).prod).map (algebraMap K E) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * n) → Fin (2 * n) => Function.Injective f),
          (List.ofFn fun t : Fin (2 * n) => u (f t)).prod •
            ((List.ofFn fun t : Fin (2 * n) => A (f t)).prod).map (algebraMap K E) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hf => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hzero : (List.ofFn fun t : Fin (2 * n) => u (f t)).prod = 0 := by
        change ExteriorAlgebra.ιMulti K (2 * n) (stdVec K ∘ f) = 0
        exact ExteriorAlgebra.ιMulti_eq_zero_of_not_inj fun hinj => hf hinj.of_comp
      rw [hzero, zero_smul]
    rw [hfilt]
    let ω : E := ExteriorAlgebra.ιMulti K (2 * n) (stdVec K)
    have hperm :
        ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * n) → Fin (2 * n) => Function.Injective f),
          (List.ofFn fun t : Fin (2 * n) => u (f t)).prod •
            ((List.ofFn fun t : Fin (2 * n) => A (f t)).prod).map (algebraMap K E) =
        ∑ σ : Equiv.Perm (Fin (2 * n)),
          ((Equiv.Perm.sign σ : ℤ) • ω) •
            ((List.ofFn fun t : Fin (2 * n) => A (σ t)).prod).map (algebraMap K E) := by
      symm
      refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin (2 * n)) => (σ : Fin (2 * n) → Fin (2 * n)))
        ?_ ?_ ?_ ?_
      · intro σ _
        simp [σ.injective]
      · intro _ _ _ _ hEq
        exact DFunLike.coe_injective hEq
      · intro f hf
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), Finset.mem_coe.mpr
          (Finset.mem_univ _), rfl⟩
      · intro σ _
        have hι : (List.ofFn fun t : Fin (2 * n) => u (σ t)).prod =
            (Equiv.Perm.sign σ : ℤ) • ω := by
          change ExteriorAlgebra.ιMulti K (2 * n) (stdVec K ∘ σ) = _
          exact (ExteriorAlgebra.ιMulti K (2 * n)).map_perm (stdVec K) σ
        rw [hι]
    rw [hperm]
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      standardPolynomial_def, map_sum, map_zsmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change ((Equiv.Perm.sign σ : ℤ) • ω) *
        algebraMap K E ((List.ofFn fun t : Fin (2 * n) => A (σ t)).prod i j) =
      ω * ((Equiv.Perm.sign σ : ℤ) •
        algebraMap K E ((List.ofFn fun t : Fin (2 * n) => A (σ t)).prod i j))
    rw [smul_mul_assoc, mul_smul_comm]
  ext i j
  have hij := congr_fun (congr_fun (hM2n.symm.trans hexpand) i) j
  simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at hij
  rw [← Algebra.commutes, ← Algebra.smul_def] at hij
  exact (smul_ιMulti_pi_single_eq_zero_iff (standardPolynomial (2 * n) A i j)).mp hij.symm

/-- **Amitsur–Levitzki theorem**: for every commutative ring `R`, `n : ℕ`, and `2n` matrices
`A_0, …, A_{2n-1} ∈ M_n(R)`, the standard polynomial `S_{2n}(A_0, …, A_{2n-1})` vanishes. -/
theorem amitsurLevitzki_matrixRing_vanishes {R : Type*} [CommRing R] (n : ℕ)
    (A : Fin (2 * n) → Matrix (Fin n) (Fin n) R) :
    standardPolynomial (2 * n) A = 0 := by
  let ι := Fin (2 * n) × Fin n × Fin n
  let Gℤ : Fin (2 * n) → Matrix (Fin n) (Fin n) (MvPolynomial ι ℤ) :=
    fun k i j => MvPolynomial.X (k, i, j)
  let Gℚ : Fin (2 * n) → Matrix (Fin n) (Fin n) (MvPolynomial ι ℚ) :=
    fun k i j => MvPolynomial.X (k, i, j)
  have hℚ : standardPolynomial (2 * n) Gℚ = 0 := amitsurLevitzki_of_algebra_rat n Gℚ
  let φ : MvPolynomial ι ℤ →+* MvPolynomial ι ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hφ_inj : Function.Injective φ := MvPolynomial.map_injective _ Int.cast_injective
  have hℤ : standardPolynomial (2 * n) Gℤ = 0 := by
    have hmap : φ.mapMatrix (standardPolynomial (2 * n) Gℤ) = 0 := by
      rw [standardPolynomial_map]
      have hcomp : φ.mapMatrix ∘ Gℤ = Gℚ := by
        funext k
        refine Matrix.ext fun i j => ?_
        change φ (Gℤ k i j) = Gℚ k i j
        simp [φ, Gℤ, Gℚ]
      rw [hcomp, hℚ]
    refine Matrix.ext fun i j => ?_
    have hij := congr_fun (congr_fun hmap i) j
    change φ (standardPolynomial (2 * n) Gℤ i j) = 0 at hij
    rw [← map_zero φ] at hij
    exact hφ_inj hij
  let ev : MvPolynomial ι ℤ →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) (fun p => A p.1 p.2.1 p.2.2)
  have hev : ev.mapMatrix ∘ Gℤ = A := by
    funext k
    refine Matrix.ext fun i j => ?_
    change ev (Gℤ k i j) = A k i j
    simp [ev, Gℤ]
  have hres := standardPolynomial_map ev.mapMatrix (2 * n) Gℤ
  rw [hev, hℤ, map_zero] at hres
  exact hres.symm

/-- **Amitsur–Levitzki theorem over arbitrary finite index types**: for every commutative ring `R`,
finite index type `[Fintype ι] [DecidableEq ι]`, and `2 * Fintype.card ι` matrices in
`Matrix ι ι R`, the standard polynomial `S_{2 |ι|}` vanishes. -/
theorem amitsurLevitzki_fintype_matrixRing_vanishes {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin (2 * Fintype.card ι) → Matrix ι ι R) :
    standardPolynomial (2 * Fintype.card ι) A = 0 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : Matrix ι ι R ≃+* Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R :=
    Matrix.reindexRingEquiv R e
  have hmap : Φ.toRingHom (standardPolynomial (2 * Fintype.card ι) A) = 0 := by
    rw [standardPolynomial_map]
    exact amitsurLevitzki_matrixRing_vanishes (Fintype.card ι) (Φ.toRingHom ∘ A)
  rw [← map_zero Φ.toRingHom] at hmap
  exact Φ.injective hmap

end AmitsurLevitzki

/-! #### Staircase-Matrix Sharpness Witness and General Multilinear Sharpness -/

section StaircaseSharpness

/-- The `k`-th staircase matrix unit in `M_n(R)`:
`E_{0,0}, E_{0,1}, E_{1,1}, E_{1,2}, …, E_{n-1,n-1}`, given by `E_{⌊k/2⌋, ⌊(k+1)/2⌋}` for
`k < m < 2n`. -/
def staircaseMatrix (R : Type*) [Semiring R] {n m : ℕ} (hm : m < 2 * n) (k : Fin m) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.single ⟨k.1 / 2, by omega⟩ ⟨(k.1 + 1) / 2, by omega⟩ (1 : R)

@[simp]
theorem staircaseMatrix_apply (R : Type*) [Semiring R] {n m : ℕ} (hm : m < 2 * n) (k : Fin m)
    (i j : Fin n) :
    staircaseMatrix R hm k i j =
      if i = ⟨k.1 / 2, by omega⟩ ∧ j = ⟨(k.1 + 1) / 2, by omega⟩ then 1 else 0 := by
  simp only [staircaseMatrix, Matrix.single_apply]
  exact if_congr (and_congr eq_comm eq_comm) rfl rfl

private lemma list_prod_single_one_eq_zero_or_single {R : Type*} [Semiring R] {n : ℕ} :
    ∀ (l : List (Fin n × Fin n)) (h : l ≠ []),
      ((l.map fun p => Matrix.single p.1 p.2 (1 : R)).prod =
          Matrix.single (l.head h).1 (l.getLast h).2 (1 : R) ∧
        l.IsChain (fun p q => p.2 = q.1)) ∨
      (l.map fun p => Matrix.single p.1 p.2 (1 : R)).prod = 0
  | [], h => absurd rfl h
  | [p], _ => Or.inl ⟨by simp, List.isChain_singleton p⟩
  | p :: q :: rest, _ => by
    have hne : q :: rest ≠ [] := List.cons_ne_nil _ _
    rcases list_prod_single_one_eq_zero_or_single (R := R) (q :: rest) hne with
      ⟨hprod, hch⟩ | hzero
    · rw [List.map_cons, List.prod_cons]
      rw [show (List.map (fun p => Matrix.single p.1 p.2 (1 : R)) (q :: rest)).prod =
          Matrix.single q.1 ((q :: rest).getLast hne).2 (1 : R) from hprod]
      by_cases hpq : p.2 = q.1
      · left
        refine ⟨?_, ?_⟩
        · rw [hpq, Matrix.single_mul_single_same, one_mul]
          rfl
        · exact List.isChain_cons_cons.mpr ⟨hpq, hch⟩
      · right
        exact Matrix.single_mul_single_of_ne (1 : R) p.1 p.2 q.1 hpq (1 : R)
    · right
      rw [List.map_cons, List.prod_cons]
      rw [show (List.map (fun p => Matrix.single p.1 p.2 (1 : R)) (q :: rest)).prod = 0 from hzero,
        mul_zero]

private lemma staircase_step_lt {a b : ℕ} (hab : a ≠ b) (h : (a + 1) / 2 = b / 2) : a < b := by
  omega

private lemma perm_eq_one_of_strictMono {m : ℕ} (σ : Equiv.Perm (Fin m)) (h : StrictMono σ) :
    σ = 1 := by
  let hemb : Fin m ↪o Fin m := OrderEmbedding.ofStrictMono σ h
  have hrefl := orderEmbedding_fin_eq_refl hemb
  ext i
  exact congr_arg Fin.val (congr_arg (fun e : Fin m ↪o Fin m => e i) hrefl)

/-- Any non-identity permutation of the staircase matrices has zero product. -/
theorem staircaseMatrix_prod_eq_zero_of_ne_one (R : Type*) [Semiring R] {n m : ℕ}
    (hm : m < 2 * n) {σ : Equiv.Perm (Fin m)} (hσ : σ ≠ 1) :
    (List.ofFn fun i : Fin m => staircaseMatrix R hm (σ i)).prod = 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    exact absurd (Subsingleton.elim σ 1) hσ
  let p : Fin m → Fin n × Fin n := fun k => (⟨k.1 / 2, by omega⟩, ⟨(k.1 + 1) / 2, by omega⟩)
  let l : List (Fin n × Fin n) := List.ofFn fun i : Fin m => p (σ i)
  have hl_ne : l ≠ [] := by
    simp [l, List.ofFn_eq_nil_iff, hm0]
  have hmap : (List.ofFn fun i : Fin m => staircaseMatrix R hm (σ i)) =
      l.map (fun q => Matrix.single q.1 q.2 (1 : R)) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap]
  rcases list_prod_single_one_eq_zero_or_single (R := R) l hl_ne with ⟨_, hch⟩ | hzero
  · exfalso
    apply hσ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    apply perm_eq_one_of_strictMono
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hchain := List.isChain_iff_getElem.mp hch i.1 (by simp [l])
    simp only [l, List.getElem_ofFn, p] at hchain
    have hEq : ((σ i.castSucc).1 + 1) / 2 = (σ i.succ).1 / 2 := congr_arg Fin.val hchain
    have hne : (σ i.castSucc).1 ≠ (σ i.succ).1 := by
      intro hval
      exact (Fin.castSucc_lt_succ (i := i)).ne (σ.injective (Fin.ext hval))
    exact staircase_step_lt hne hEq
  · exact hzero

/-- The identity-ordered product of the first `m` staircase matrices (`1 ≤ m < 2n`) equals the
single matrix unit `E_{0, ⌊m/2⌋}`. -/
theorem staircaseMatrix_prod_one (R : Type*) [Semiring R] {n m : ℕ} (hm0 : 1 ≤ m) (hm : m < 2 * n) :
    (List.ofFn fun i : Fin m => staircaseMatrix R hm i).prod =
      Matrix.single ⟨0, by omega⟩ ⟨m / 2, by omega⟩ (1 : R) := by
  have haux : ∀ (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m),
      (List.ofFn fun i : Fin k => staircaseMatrix R hm ⟨i.1, by omega⟩).prod =
        Matrix.single ⟨0, by omega⟩ ⟨k / 2, by omega⟩ (1 : R) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkm
      by_cases hk0 : k = 0
      · subst hk0
        simp [staircaseMatrix, List.ofFn_succ]
      · rw [List.ofFn_succ', List.prod_concat]
        have hprev := ih (by omega) (by omega)
        simp only [Fin.val_castSucc] at hprev ⊢
        rw [hprev]
        simp only [staircaseMatrix, Fin.val_last]
        rw [Matrix.single_mul_single_same, one_mul]
  simpa using haux m hm0 (le_refl m)

/-- **Staircase sharpness of the standard polynomial**: for every nontrivial ring `R`, `n ≥ 1`, and
`1 ≤ m < 2n`, the standard polynomial `S_m` does not vanish on the `m`-tuple of staircase matrices
in `M_n(R)`. -/
theorem standardPolynomial_staircase_ne_zero (R : Type*) [Ring R] [Nontrivial R]
    {n m : ℕ} (hm0 : 1 ≤ m) (hm : m < 2 * n) :
    standardPolynomial m (staircaseMatrix R hm) ≠ 0 := by
  rw [standardPolynomial_def, Finset.sum_eq_single (1 : Equiv.Perm (Fin m))]
  · simp only [map_one, Units.val_one, one_zsmul, Equiv.Perm.one_apply,
      staircaseMatrix_prod_one R hm0 hm]
    intro h0
    have h1 := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨m / 2, by omega⟩
    simp only [Matrix.single_apply_same, Matrix.zero_apply] at h1
    exact one_ne_zero h1
  · intro σ _ hσ
    rw [staircaseMatrix_prod_eq_zero_of_ne_one R hm hσ, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **General multilinear sharpness for matrix rings**: over any semiring `R` and any `n ≥ 1`, no
nonzero multilinear polynomial of degree `1 ≤ m < 2n` vanishes identically on `M_n(R)`. -/
theorem exists_multilinear_ne_zero_of_lt_two_mul (R : Type*) [Semiring R] {n m : ℕ}
    (hm0 : 1 ≤ m) (hm : m < 2 * n) (c : Equiv.Perm (Fin m) → R)
    (hc : ∃ τ : Equiv.Perm (Fin m), c τ ≠ 0) :
    ∃ A : Fin m → Matrix (Fin n) (Fin n) R,
      ∑ σ : Equiv.Perm (Fin m), c σ • (List.ofFn fun i : Fin m => A (σ i)).prod ≠ 0 := by
  obtain ⟨τ, hτ⟩ := hc
  refine ⟨fun i => staircaseMatrix R hm (τ⁻¹ i), ?_⟩
  rw [Finset.sum_eq_single τ]
  · have hprod :
        (List.ofFn fun i : Fin m => staircaseMatrix R hm (τ⁻¹ (τ i))).prod =
          Matrix.single ⟨0, by omega⟩ ⟨m / 2, by omega⟩ (1 : R) := by
      simpa only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply] using
        staircaseMatrix_prod_one R hm0 hm
    rw [hprod]
    intro h0
    have h1 := congr_fun (congr_fun h0 ⟨0, by omega⟩) ⟨m / 2, by omega⟩
    simp only [Matrix.smul_apply, Matrix.single_apply_same, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h1
    exact hτ h1
  · intro σ _ hσ
    have hne : τ⁻¹ * σ ≠ 1 := fun h => hσ (by
      have := congr_arg (τ * ·) h
      simpa [← mul_assoc] using this)
    have hprod :
        (List.ofFn fun i : Fin m => staircaseMatrix R hm (τ⁻¹ (σ i))).prod = 0 := by
      simpa only [← Equiv.Perm.mul_apply] using
        staircaseMatrix_prod_eq_zero_of_ne_one R hm hne
    rw [hprod, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Exact degree threshold for the Amitsur–Levitzki identity**: over any nontrivial commutative
ring `R` and finite index type `ι`, the standard polynomial `S_m` vanishes identically on
`Matrix ι ι R` if and only if `2 * Fintype.card ι ≤ m`. -/
theorem amitsurLevitzki_iff_two_mul_card_le (R : Type*) [CommRing R] [Nontrivial R]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    (∀ A : Fin m → Matrix ι ι R, standardPolynomial m A = 0) ↔ 2 * Fintype.card ι ≤ m := by
  constructor
  · intro hvan
    by_cases hcard : Fintype.card ι = 0
    · omega
    have hpos : 0 < Fintype.card ι := Nat.pos_of_ne_zero hcard
    have hne : Nonempty ι := Fintype.card_pos_iff.mp hpos
    by_contra hlt
    have hm : m < 2 * Fintype.card ι := Nat.lt_of_not_ge hlt
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · have h0 := hvan Fin.elim0
      rw [standardPolynomial_zero] at h0
      exact one_ne_zero h0
    · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      let Φ : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) R ≃+* Matrix ι ι R :=
        Matrix.reindexRingEquiv R e
      have hstair := standardPolynomial_staircase_ne_zero R hm0 hm
      have hA := hvan (Φ.toRingHom ∘ staircaseMatrix R hm)
      rw [← standardPolynomial_map Φ.toRingHom m (staircaseMatrix R hm)] at hA
      rw [← map_zero Φ.toRingHom] at hA
      exact hstair (Φ.injective hA)
  · intro hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    intro A
    induction k with
    | zero => exact amitsurLevitzki_fintype_matrixRing_vanishes A
    | succ k ih =>
      change standardPolynomial ((2 * Fintype.card ι + k) + 1) A = 0
      rw [standardPolynomial_succ]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ih (A ∘ i.succAbove), mul_zero, smul_zero]

end StaircaseSharpness

/-! ### 4. Concrete Low-Dimensional and Non-`Fin` Witnesses -/

section ConcreteWitnesses

/-- Concrete witness (`n = 1`): `S_2(A_0, A_1) = 0` on `1 × 1` matrices over any commutative ring
`R` (reflecting commutativity of `M_1(R)`). -/
theorem standardPolynomial_two_matrix_fin_one_eq_zero {R : Type*} [CommRing R]
    (A : Fin 2 → Matrix (Fin 1) (Fin 1) R) :
    standardPolynomial 2 A = 0 :=
  amitsurLevitzki_matrixRing_vanishes 1 A

/-- Concrete sharpness witness (`n = 1, m = 1`): `S_1(E_{0,0}) ≠ 0` in `M_1(ℤ)`. -/
theorem standardPolynomial_one_staircase_fin_one_ne_zero :
    standardPolynomial 1 (staircaseMatrix ℤ (n := 1) (m := 1) (by omega)) ≠ 0 :=
  standardPolynomial_staircase_ne_zero ℤ (n := 1) (m := 1) (by omega) (by omega)

/-- Concrete witness (`n = 2`): the Amitsur–Levitzki identity `S_4(A_0, A_1, A_2, A_3) = 0` on
`2 × 2` matrices over any commutative ring `R`. -/
theorem standardPolynomial_four_matrix_fin_two_eq_zero {R : Type*} [CommRing R]
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) R) :
    standardPolynomial 4 A = 0 :=
  amitsurLevitzki_matrixRing_vanishes 2 A

/-- Concrete sharpness witness (`n = 2, m = 3`):
`S_3(E_{0,0}, E_{0,1}, E_{1,1}) ≠ 0` in `M_2(ℤ)`. -/
theorem standardPolynomial_three_staircase_fin_two_ne_zero :
    standardPolynomial 3 (staircaseMatrix ℤ (n := 2) (m := 3) (by omega)) ≠ 0 :=
  standardPolynomial_staircase_ne_zero ℤ (n := 2) (m := 3) (by omega) (by omega)

/-- Concrete structural permanence witness: `M_2(ℚ)` is a simple left Noetherian left Artinian
ring. -/
theorem matrix_fin_two_rat_structural_witness :
    IsSimpleRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsNoetherianRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsArtinianRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  ⟨isSimpleRing_matrix_divisionRing ℚ (Fin 2),
    (isNoetherianRing_matrix_iff ℚ (Fin 2)).mpr inferInstance,
    (isArtinianRing_matrix_iff ℚ (Fin 2)).mpr inferInstance⟩

/-- Concrete non-`Fin` matrix witness on `Matrix Bool Bool ℚ`: it is simple, left Noetherian, and
left Artinian, its center is ring-isomorphic to `Subring.center ℚ`, `S_4` vanishes identically on
it, and `S_3` does not vanish identically on it. -/
theorem matrix_bool_rat_witness :
    IsSimpleRing (Matrix Bool Bool ℚ) ∧
      IsNoetherianRing (Matrix Bool Bool ℚ) ∧
      IsArtinianRing (Matrix Bool Bool ℚ) ∧
      Nonempty (Subring.center (Matrix Bool Bool ℚ) ≃+* Subring.center ℚ) ∧
      (∀ A : Fin 4 → Matrix Bool Bool ℚ, standardPolynomial 4 A = 0) ∧
      (∃ A : Fin 3 → Matrix Bool Bool ℚ, standardPolynomial 3 A ≠ 0) := by
  refine ⟨isSimpleRing_matrix_divisionRing ℚ Bool,
    (isNoetherianRing_matrix_iff ℚ Bool).mpr inferInstance,
    (isArtinianRing_matrix_iff ℚ Bool).mpr inferInstance,
    ⟨matrixCenterRingEquiv ℚ Bool false⟩, ?_, ?_⟩
  · exact fun A => amitsurLevitzki_fintype_matrixRing_vanishes (ι := Bool) A
  · by_contra hvan
    push Not at hvan
    have hle := (amitsurLevitzki_iff_two_mul_card_le ℚ Bool 3).mp hvan
    norm_num at hle

end ConcreteWitnesses

end RingTheory.DiscDivisionMatrix
