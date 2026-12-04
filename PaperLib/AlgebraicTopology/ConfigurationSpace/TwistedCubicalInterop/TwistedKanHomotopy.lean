module

public import PaperLib.AlgebraicTopology.Homotopy.CubicalKanHomotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Comparison.Homotopy
public import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Zero.Comparison
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.LocalCoefficient.Constant
import TauCeti.AlgebraicTopology.LocalCoefficient.Contractible
import TauCeti.AlgebraicTopology.LocalCoefficient.Representation
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Cubical.LocalCoefficients.Constant
import TauCeti.AlgebraicTopology.Singular.Twisted.Coefficients
import TauCeti.AlgebraicTopology.Singular.Twisted.Coinvariants
import TauCeti.AlgebraicTopology.Singular.Twisted.Equivalence
import TauCeti.AlgebraicTopology.Singular.Twisted.TotallyDisconnected

/-!
# Local Coefficient Cubical Chain and Kan Homotopy Bridge

Bridges TauCeti's cubical chains with local coefficients (`TwistedCubicalChain`,
`NormalizedTwistedCubicalChain`, `normalizedTwistedCubicalChainComplex`), TauCeti's twisted
singular homology comparison (`twistedCubicalSingularHomotopyEquiv`), and Kan cubical sets
(`singularCubicalSet`, `EdgeRel`, `combPiZero`).

* `twistedCubicalChainConstantModuleEquiv`, `twistedCubicalChain_trivialCoeff_iso`,
  `normalizedTwistedCubicalChainTrivialEquiv`, and
  `normalizedTwistedCubicalChainComplexTrivialIso`: constant-coefficient trivializations with
  `@[simp, grind =]` evaluation and intertwining with boundary, degeneracy, map, coefficient map,
  and augmentation.
* `normalizedTwistedCubical_homologyIso`: canonical isomorphism
  `L.normalizedTwistedCubicalChainComplex.homology n ≅ L.twistedHomology n` with explicit
  `twistedSingularHomotopy`/`normalizedTwistedCubicalHomotopy` relations, naturality, degree-`0`
  colimit compatibility, and recovery of singular homology.
* `edgeRel_singularCubicalSet_iff_joined`, `edgeRelPiZeroHZeroIso`, and
  `edgeRel_piZero_hZero_equiv`: `EdgeRel` vs `Joined`, coinvariant invariance,
  `H₀` vs `combPiZero →₀ M`, and non-vacuity witnesses on `TopCat.of Bool` and `TopCat.of PUnit`
  over `ℤ` using standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory

universe u v w

namespace AlgebraicTopology.CubicalKanChainInterop

open TauCeti TauCeti.LocalCoefficientSystem AlgebraicTopology.KanCubicalSet

/-! ## Section 1: Constant-coefficient cubical chains and trivialization -/

section ConstantChains

/-- Equivalence identifying cubical `n`-chains with constant coefficients `M` with finitely
supported `M`-valued functions on singular `n`-cubes. -/
def twistedCubicalChainConstantModuleEquiv (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{w} R) (n : ℕ) :
    ((constantFunctor (R := R) X).obj M).TwistedCubicalChain n ≃ₗ[R] (SingularCube X n →₀ M) :=
  DirectSum.congrLinearEquiv (fun c : SingularCube X n ↦
      (eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk (c 0)))).toLinearEquiv) ≪≫ₗ
    (@finsuppLEquivDirectSum R M _ _ _ (SingularCube X n) (Classical.decEq _)).symm

private lemma twistedCubicalChain_constantModule_equiv_ofCube_raw
    (R : Type u) [Ring R] (X : TopCat.{v}) (M : ModuleCat.{w} R) {n : ℕ}
    (c : SingularCube X n)
    (a : ((constantFunctor (R := R) X).obj M).obj (FundamentalGroupoid.mk (c 0))) :
    twistedCubicalChainConstantModuleEquiv R X M n
        (TwistedCubicalChain.ofCube ((constantFunctor (R := R) X).obj M) c a) =
      Finsupp.single c
        ((eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk (c 0)))).hom.hom a) := by
  rw [twistedCubicalChainConstantModuleEquiv, TwistedCubicalChain.ofCube_eq_lof,
    LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
  exact @finsuppLEquivDirectSum_symm_lof R M _ _ _ (SingularCube X n) (Classical.decEq _) c _

@[simp, grind =]
theorem twistedCubicalChain_constantModule_equiv_ofCube (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{w} R) {n : ℕ} (c : SingularCube X n) (a : M) :
    twistedCubicalChainConstantModuleEquiv R X M n
        (DFunLike.coe (F := M →ₗ[R] _) (α := M)
          (TwistedCubicalChain.ofCube ((constantFunctor (R := R) X).obj M) c) a) =
      Finsupp.single c a :=
  (twistedCubicalChain_constantModule_equiv_ofCube_raw R X M c a).trans rfl

@[simp, grind =]
theorem twistedCubicalChain_constantModule_equiv_ofSubcube (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{w} R) {m n : ℕ} (c : SingularCube X n)
    (ι : C(Fin m → unitInterval, Fin n → unitInterval)) (a : M) :
    twistedCubicalChainConstantModuleEquiv R X M m
        (DFunLike.coe (F := M →ₗ[R] _) (α := M)
          (TwistedCubicalChain.ofSubcube ((constantFunctor (R := R) X).obj M) c ι) a) =
      Finsupp.single (c.comp ι) a := by
  let a' : ((constantFunctor (R := R) X).obj M).obj (FundamentalGroupoid.mk (c 0)) := a
  have hsub := congrArg (twistedCubicalChainConstantModuleEquiv R X M m)
    (TwistedCubicalChain.ofSubcube_apply (L := (constantFunctor (R := R) X).obj M) c ι a')
  refine hsub.trans ((twistedCubicalChain_constantModule_equiv_ofCube_raw R X M (c.comp ι) _).trans
    (congrArg (Finsupp.single (c.comp ι)) ?_))
  rw [constantFunctor_obj_map]; rfl

@[simp, grind =]
theorem twistedCubicalChain_constantModule_equiv_symm_single (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{w} R) {n : ℕ} (c : SingularCube X n) (a : M) :
    (twistedCubicalChainConstantModuleEquiv R X M n).symm (Finsupp.single c a) =
      DFunLike.coe (F := M →ₗ[R] _) (α := M)
        (TwistedCubicalChain.ofCube ((constantFunctor (R := R) X).obj M) c) a :=
  (twistedCubicalChainConstantModuleEquiv R X M n).symm_apply_eq.mpr
    (twistedCubicalChain_constantModule_equiv_ofCube R X M c a).symm

theorem twistedCubicalChain_constantModule_equiv_comp_ofCube (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{w} R) {n : ℕ} (c : SingularCube X n) :
    (twistedCubicalChainConstantModuleEquiv R X M n).toLinearMap ∘ₗ
        TwistedCubicalChain.ofCube ((constantFunctor (R := R) X).obj M) c =
      Finsupp.lsingle c := by
  refine LinearMap.ext fun a ↦
    (twistedCubicalChain_constantModule_equiv_ofCube_raw R X M c a).trans ?_
  let a₀ : M := a; change Finsupp.single c a₀ = (Finsupp.lsingle (M := M) c) a₀
  exact (Finsupp.lsingle_apply c a₀).symm

/-- Naturality of `twistedCubicalChainConstantModuleEquiv` in coefficient morphisms. -/
theorem twistedCubicalChain_constantModule_equiv_coefficientMap (R : Type u) [Ring R]
    (X : TopCat.{v}) {M N : ModuleCat.{w} R} (φ : M ⟶ N) (n : ℕ) :
    (twistedCubicalChainConstantModuleEquiv R X N n).toLinearMap ∘ₗ
        TwistedCubicalChain.coefficientMap ((constantFunctor (R := R) X).map φ) n =
      Finsupp.mapRange.linearMap φ.hom ∘ₗ
        (twistedCubicalChainConstantModuleEquiv R X M n).toLinearMap := by
  refine TwistedCubicalChain.hom_ext fun c ↦ LinearMap.ext fun a ↦ ?_
  have h1 := congrArg (twistedCubicalChainConstantModuleEquiv R X N n)
    (TwistedCubicalChain.coefficientMap_ofCube ((constantFunctor (R := R) X).map φ) c a)
  have hφ :
      (eqToIso (constantFunctor_obj_obj X N (FundamentalGroupoid.mk (c 0)))).hom.hom
          ((((constantFunctor (R := R) X).map φ).app (FundamentalGroupoid.mk (c 0))).hom a) =
        φ.hom ((eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk (c 0)))).hom.hom a) :=
    ConcreteCategory.congr_hom (constantFunctor_map_app X φ (FundamentalGroupoid.mk (c 0))) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [h1, twistedCubicalChain_constantModule_equiv_ofCube_raw, hφ,
    twistedCubicalChain_constantModule_equiv_ofCube_raw, Finsupp.mapRange.linearMap_apply]
  exact Finsupp.mapRange_single.symm

/-- Naturality of `twistedCubicalChainConstantModuleEquiv` in continuous maps. -/
theorem twistedCubicalChain_constantModule_equiv_map (R : Type u) [Ring R] {X Y : TopCat.{v}}
    (f : C(X, Y)) (M : ModuleCat.{w} R) (n : ℕ) :
    (twistedCubicalChainConstantModuleEquiv R Y M n).toLinearMap ∘ₗ
        TwistedCubicalChain.map f ((constantFunctor (R := R) Y).obj M) n =
      Finsupp.lmapDomain M R (ContinuousMap.comp f) ∘ₗ
        (twistedCubicalChainConstantModuleEquiv R X M n).toLinearMap ∘ₗ
        TwistedCubicalChain.coefficientMap (pullbackConstantIso f M).hom n := by
  refine TwistedCubicalChain.hom_ext fun c ↦ LinearMap.ext fun a ↦ ?_
  let a₁ : ((constantFunctor (R := R) Y).obj M).obj (FundamentalGroupoid.mk ((f.comp c) 0)) := a
  have hL := twistedCubicalChain_constantModule_equiv_ofCube_raw R Y M (f.comp c) a₁
  have ha :
      (eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk (c 0)))).hom.hom
          (((pullbackConstantIso f M).hom.app (FundamentalGroupoid.mk (c 0))).hom a) =
        (eqToIso (constantFunctor_obj_obj Y M (FundamentalGroupoid.mk ((f.comp c) 0)))).hom.hom
          a₁ :=
    ConcreteCategory.congr_hom (pullbackConstantIso_hom_app f M _) a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TwistedCubicalChain.map_ofCube,
    TwistedCubicalChain.coefficientMap_ofCube]
  change twistedCubicalChainConstantModuleEquiv R Y M n
      (TwistedCubicalChain.ofCube ((constantFunctor (R := R) Y).obj M) (f.comp c) a₁) = _
  rw [hL, twistedCubicalChain_constantModule_equiv_ofCube_raw, ha, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- Constant cocone on `(constantFunctor X).obj M` with vertex `M` and identity legs. -/
@[expose, simps pt ι_app]
def constantFunctorCocone (R : Type u) [Ring R] (X : TopCat.{v}) (M : ModuleCat.{w} R) :
    Limits.Cocone ((constantFunctor (R := R) X).obj M) where
  pt := M
  ι := { app _ := 𝟙 M, naturality _ _ _ := rfl }

/-- On degree-`0` chains with constant coefficients `M`, `TwistedCubicalChain.augment` into
`constantFunctorCocone` computes the sum of coefficients over singular `0`-cubes. -/
theorem twistedCubicalChain_constantModule_equiv_augment (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{w} R) (x : ((constantFunctor (R := R) X).obj M).TwistedCubicalChain 0) :
    TwistedCubicalChain.augment (constantFunctorCocone R X M) x =
      (twistedCubicalChainConstantModuleEquiv R X M 0 x).sum fun _ m ↦ m := by
  induction x using TwistedCubicalChain.induction_on with
  | zero => simp only [map_zero, Finsupp.sum_zero_index]; rfl
  | ofCube c a =>
    rw [TwistedCubicalChain.augment_ofCube, twistedCubicalChain_constantModule_equiv_ofCube_raw,
      Finsupp.sum_single_index]
    · rfl
    · rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    exact (Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)).symm

/-- Canonical $R$-linear equivalence identifying twisted cubical `n`-chains with trivial
rank-one coefficients `ModuleCat.of R R` with ordinary `CubicalChain X R n`. -/
@[nolint defsWithUnderscore]
def twistedCubicalChain_trivialCoeff_iso (R : Type u) [Ring R] (X : TopCat.{v}) (n : ℕ) :
    ((constantFunctor (R := R) X).obj (ModuleCat.of R R)).TwistedCubicalChain n ≃ₗ[R]
      CubicalChain X R n :=
  twistedCubicalChainConstantEquiv R X n

theorem twistedCubicalChain_trivialCoeff_iso_eq_constantModule (R : Type u) [Ring R]
    (X : TopCat.{v})
    (n : ℕ) :
    twistedCubicalChain_trivialCoeff_iso R X n =
      twistedCubicalChainConstantModuleEquiv R X (ModuleCat.of R R) n := by
  refine LinearEquiv.ext fun x ↦ ?_
  induction x using TwistedCubicalChain.induction_on with
  | zero => simp
  | ofCube c a =>
    rw [twistedCubicalChain_trivialCoeff_iso, twistedCubicalChainConstantEquiv_ofCube,
      twistedCubicalChain_constantModule_equiv_ofCube_raw]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

@[simp, grind =]
theorem twistedCubicalChain_trivialCoeff_iso_ofCube (R : Type u) [Ring R] (X : TopCat.{v}) {n : ℕ}
    (c : SingularCube X n) (a : R) :
    twistedCubicalChain_trivialCoeff_iso R X n
        (DFunLike.coe (F := R →ₗ[R] _) (α := R)
          (TwistedCubicalChain.ofCube ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) c)
          a) = Finsupp.single c a := by
  rw [twistedCubicalChain_trivialCoeff_iso_eq_constantModule]
  exact twistedCubicalChain_constantModule_equiv_ofCube R X (ModuleCat.of R R) c a

@[simp, grind =]
theorem twistedCubicalChain_trivialCoeff_iso_ofSubcube (R : Type u) [Ring R] (X : TopCat.{v})
    {m n : ℕ} (c : SingularCube X n) (ι : C(Fin m → unitInterval, Fin n → unitInterval)) (a : R) :
    twistedCubicalChain_trivialCoeff_iso R X m
        (DFunLike.coe (F := R →ₗ[R] _) (α := R)
          (TwistedCubicalChain.ofSubcube
            ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) c ι) a) =
      Finsupp.single (c.comp ι) a := by
  rw [twistedCubicalChain_trivialCoeff_iso_eq_constantModule]
  exact twistedCubicalChain_constantModule_equiv_ofSubcube R X (ModuleCat.of R R) c ι a

@[simp, grind =]
theorem twistedCubicalChain_trivialCoeff_iso_symm_single (R : Type u) [Ring R] (X : TopCat.{v})
    {n : ℕ} (c : SingularCube X n) (a : R) :
    (twistedCubicalChain_trivialCoeff_iso R X n).symm (Finsupp.single c a) =
      DFunLike.coe (F := R →ₗ[R] _) (α := R)
        (TwistedCubicalChain.ofCube ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) c) a :=
  (twistedCubicalChain_trivialCoeff_iso R X n).symm_apply_eq.mpr
    (twistedCubicalChain_trivialCoeff_iso_ofCube R X c a).symm

theorem twistedCubicalChain_trivialCoeff_iso_comp_ofCube (R : Type u) [Ring R] (X : TopCat.{v})
    {n : ℕ} (c : SingularCube X n) :
    (twistedCubicalChain_trivialCoeff_iso R X n).toLinearMap ∘ₗ
        TwistedCubicalChain.ofCube ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) c =
      Finsupp.lsingle c := by
  rw [twistedCubicalChain_trivialCoeff_iso_eq_constantModule]
  exact twistedCubicalChain_constantModule_equiv_comp_ofCube R X (ModuleCat.of R R) c

/-- `twistedCubicalChain_trivialCoeff_iso` intertwines `TwistedCubicalChain.boundary` and
`CubicalChain.boundary`. -/
theorem twistedCubicalChain_trivialCoeff_iso_boundary (R : Type u) [Ring R] (X : TopCat.{v})
    (n : ℕ) :
    (twistedCubicalChain_trivialCoeff_iso R X n).toLinearMap ∘ₗ
        TwistedCubicalChain.boundary ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) n =
      CubicalChain.boundary X R n ∘ₗ
        (twistedCubicalChain_trivialCoeff_iso R X (n + 1)).toLinearMap := by
  rw [twistedCubicalChain_trivialCoeff_iso]; exact twistedCubicalChainConstantEquiv_boundary n

theorem twistedCubicalChain_trivialCoeff_iso_symm_boundary (R : Type u) [Ring R] (X : TopCat.{v})
    (n : ℕ) :
    (twistedCubicalChain_trivialCoeff_iso R X n).symm.toLinearMap ∘ₗ CubicalChain.boundary X R n =
      TwistedCubicalChain.boundary ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) n ∘ₗ
        (twistedCubicalChain_trivialCoeff_iso R X (n + 1)).symm.toLinearMap := by
  refine LinearMap.ext fun x ↦ (twistedCubicalChain_trivialCoeff_iso R X n).injective ?_
  have hb := LinearMap.congr_fun (twistedCubicalChain_trivialCoeff_iso_boundary R X n)
    ((twistedCubicalChain_trivialCoeff_iso R X (n + 1)).symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hb ⊢
  exact hb.symm

/-- `twistedCubicalChain_trivialCoeff_iso` identifies `TwistedCubicalChain.degenerate` with
`CubicalChain.degenerate`. -/
theorem twistedCubicalChain_trivialCoeff_iso_degenerate (R : Type u) [Ring R] (X : TopCat.{v})
    (n : ℕ) :
    (TwistedCubicalChain.degenerate ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) n).map
        (twistedCubicalChain_trivialCoeff_iso R X n).toLinearMap =
          CubicalChain.degenerate X R n := by
  rw [twistedCubicalChain_trivialCoeff_iso]; exact twistedCubicalChainConstantEquiv_degenerate n

theorem twistedCubicalChain_trivialCoeff_iso_mem_degenerate_iff (R : Type u) [Ring R]
    (X : TopCat.{v}) {n : ℕ}
    (x : ((constantFunctor (R := R) X).obj (ModuleCat.of R R)).TwistedCubicalChain n) :
    x ∈ TwistedCubicalChain.degenerate ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) n ↔
      twistedCubicalChain_trivialCoeff_iso R X n x ∈ CubicalChain.degenerate X R n := by
  rw [← twistedCubicalChain_trivialCoeff_iso_degenerate R X n, Submodule.mem_map]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩,
    fun ⟨y, hy, hyx⟩ ↦ (twistedCubicalChain_trivialCoeff_iso R X n).injective hyx ▸ hy⟩

/-- `twistedCubicalChain_trivialCoeff_iso` intertwines `TwistedCubicalChain.map` and
`CubicalChain.map`. -/
theorem twistedCubicalChain_trivialCoeff_iso_map (R : Type u) [Ring R] {X Y : TopCat.{v}}
    (f : C(X, Y)) (n : ℕ) :
    (twistedCubicalChain_trivialCoeff_iso R Y n).toLinearMap ∘ₗ
        TwistedCubicalChain.map f ((constantFunctor (R := R) Y).obj (ModuleCat.of R R)) n =
      CubicalChain.map R f n ∘ₗ (twistedCubicalChain_trivialCoeff_iso R X n).toLinearMap ∘ₗ
        TwistedCubicalChain.coefficientMap (pullbackConstantIso f (ModuleCat.of R R)).hom n := by
  have hmap : CubicalChain.map R f n =
      Finsupp.lmapDomain (ModuleCat.of R R) R (ContinuousMap.comp f) := by
    refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext fun a ↦ ?_; simp [CubicalChain.map_single]
  rw [hmap, twistedCubicalChain_trivialCoeff_iso_eq_constantModule,
    twistedCubicalChain_trivialCoeff_iso_eq_constantModule]
  exact twistedCubicalChain_constantModule_equiv_map R f (ModuleCat.of R R) n

/-- Induced $R$-linear equivalence on normalized cubical chains with trivial rank-one
coefficients. -/
def normalizedTwistedCubicalChainTrivialEquiv (R : Type u) [Ring R] (X : TopCat.{v})
    (n : ℕ) :
    ((constantFunctor (R := R) X).obj (ModuleCat.of R R)).NormalizedTwistedCubicalChain n ≃ₗ[R]
      NormalizedCubicalChain X R n :=
  normalizedTwistedCubicalChainConstantEquiv R X n

@[simp, grind =]
theorem normalizedTwistedCubicalChain_trivialCoeff_equiv_mk (R : Type u) [Ring R] (X : TopCat.{v})
    {n : ℕ} (x : ((constantFunctor (R := R) X).obj (ModuleCat.of R R)).TwistedCubicalChain n) :
    normalizedTwistedCubicalChainTrivialEquiv R X n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (twistedCubicalChain_trivialCoeff_iso R X n x) := by
  rw [normalizedTwistedCubicalChainTrivialEquiv, twistedCubicalChain_trivialCoeff_iso]
  exact normalizedTwistedCubicalChainConstantEquiv_mk x

@[simp, grind =]
theorem normalizedTwistedCubicalChain_trivialCoeff_equiv_ofCube (R : Type u) [Ring R]
    (X : TopCat.{v}) {n : ℕ} (c : SingularCube X n) (a : R) :
    normalizedTwistedCubicalChainTrivialEquiv R X n
        (DFunLike.coe (F := R →ₗ[R] _) (α := R)
          (NormalizedTwistedCubicalChain.ofCube
            ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) c) a) =
      a • NormalizedCubicalChain.ofCube X R c := by
  let a' : ((constantFunctor (R := R) X).obj (ModuleCat.of R R)).obj
      (FundamentalGroupoid.mk (c 0)) := a
  have hmk := congrArg (normalizedTwistedCubicalChainTrivialEquiv R X n)
    (NormalizedTwistedCubicalChain.ofCube_apply (L := (constantFunctor (R := R) X).obj
      (ModuleCat.of R R)) c a')
  refine hmk.trans ?_
  rw [normalizedTwistedCubicalChain_trivialCoeff_equiv_mk,
    twistedCubicalChain_trivialCoeff_iso_eq_constantModule,
    twistedCubicalChain_constantModule_equiv_ofCube_raw, NormalizedCubicalChain.ofCube_def,
    ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]; rfl

@[simp, grind =]
theorem normalizedTwistedCubicalChain_trivialCoeff_equiv_symm_ofCube (R : Type u) [Ring R]
    (X : TopCat.{v}) {n : ℕ} (c : SingularCube X n) :
    (normalizedTwistedCubicalChainTrivialEquiv R X n).symm
        (NormalizedCubicalChain.ofCube X R c) =
      DFunLike.coe (F := R →ₗ[R] _) (α := R)
        (NormalizedTwistedCubicalChain.ofCube
          ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) c) (1 : R) := by
  apply (normalizedTwistedCubicalChainTrivialEquiv R X n).injective
  rw [LinearEquiv.apply_symm_apply, normalizedTwistedCubicalChain_trivialCoeff_equiv_ofCube,
    one_smul]

theorem normalizedTwistedCubicalChain_trivialCoeff_equiv_boundary (R : Type u) [Ring R]
    (X : TopCat.{v}) (n : ℕ) :
    (normalizedTwistedCubicalChainTrivialEquiv R X n).toLinearMap ∘ₗ
        NormalizedTwistedCubicalChain.boundary
          ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) n =
      NormalizedCubicalChain.boundary X R n ∘ₗ
        (normalizedTwistedCubicalChainTrivialEquiv R X (n + 1)).toLinearMap := by
  rw [normalizedTwistedCubicalChainTrivialEquiv,
    normalizedTwistedCubicalChainTrivialEquiv]
  exact normalizedTwistedCubicalChainConstantEquiv_boundary n

theorem normalizedTwistedCubicalChain_trivialCoeff_equiv_map (R : Type u) [Ring R]
    {X Y : TopCat.{v}} (f : C(X, Y)) (n : ℕ) :
    (normalizedTwistedCubicalChainTrivialEquiv R Y n).toLinearMap ∘ₗ
        NormalizedTwistedCubicalChain.map f ((constantFunctor (R := R) Y).obj (ModuleCat.of R R))
          n =
      NormalizedCubicalChain.map R f n ∘ₗ
        (normalizedTwistedCubicalChainTrivialEquiv R X n).toLinearMap ∘ₗ
        NormalizedTwistedCubicalChain.coefficientMap (pullbackConstantIso f (ModuleCat.of R R)).hom
          n := by
  rw [normalizedTwistedCubicalChainTrivialEquiv,
    normalizedTwistedCubicalChainTrivialEquiv]
  exact normalizedTwistedCubicalChainConstantEquiv_naturality f n

/-- Canonical chain-complex isomorphism identifying the normalized twisted cubical chain complex
with trivial rank-one coefficients with `(normalizedCubicalChainComplex R).obj X`. -/
def normalizedTwistedCubicalChainComplexTrivialIso (R : Type u) [Ring R] (X : TopCat.{u}) :
    ((constantFunctor (R := R) X).obj (ModuleCat.of R R)).normalizedTwistedCubicalChainComplex ≅
      (normalizedCubicalChainComplex R).obj X :=
  normalizedTwistedCubicalChainComplexConstantIso R X

@[simp]
theorem normalizedTwistedCubicalChainComplex_trivialCoeff_iso_hom_f (R : Type u) [Ring R]
    (X : TopCat.{u}) (n : ℕ) :
    (normalizedTwistedCubicalChainComplexTrivialIso R X).hom.f n =
      ModuleCat.ofHom (normalizedTwistedCubicalChainTrivialEquiv R X n).toLinearMap := by
  rw [normalizedTwistedCubicalChainComplexTrivialIso,
    normalizedTwistedCubicalChainComplexConstantIso_hom_f,
    normalizedTwistedCubicalChainTrivialEquiv]

@[simp]
theorem normalizedTwistedCubicalChainComplex_trivialCoeff_iso_inv_f (R : Type u) [Ring R]
    (X : TopCat.{u}) (n : ℕ) :
    (normalizedTwistedCubicalChainComplexTrivialIso R X).inv.f n =
      ModuleCat.ofHom
        (normalizedTwistedCubicalChainTrivialEquiv R X n).symm.toLinearMap := by
  rw [normalizedTwistedCubicalChainComplexTrivialIso,
    normalizedTwistedCubicalChainComplexConstantIso_inv_f,
    normalizedTwistedCubicalChainTrivialEquiv]

@[reassoc]
theorem normalizedTwistedCubicalChainComplex_trivialCoeff_iso_hom_naturality (R : Type u) [Ring R]
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    normalizedTwistedCubicalChainComplexMap f.hom
          ((constantFunctor (R := R) Y).obj (ModuleCat.of R R)) ≫
        (normalizedTwistedCubicalChainComplexTrivialIso R Y).hom =
      normalizedTwistedCubicalChainComplexCoefficientMap
          (pullbackConstantIso f.hom (ModuleCat.of R R)).hom ≫
        (normalizedTwistedCubicalChainComplexTrivialIso R X).hom ≫
        (normalizedCubicalChainComplex R).map f := by
  rw [normalizedTwistedCubicalChainComplexTrivialIso,
    normalizedTwistedCubicalChainComplexTrivialIso]
  exact normalizedTwistedCubicalChainComplexConstantIso_hom_naturality f

/-- Induced homology isomorphism from `normalizedTwistedCubicalChainComplexTrivialIso`. -/
def normalizedTwistedCubicalChainComplexTrivialHomologyIso (R : Type u) [Ring R]
    (X : TopCat.{u}) (n : ℕ) :
    ((constantFunctor (R := R) X).obj
        (ModuleCat.of R R)).normalizedTwistedCubicalChainComplex.homology n ≅
      ((normalizedCubicalChainComplex R).obj X).homology n :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) _ n).mapIso
    (normalizedTwistedCubicalChainComplexTrivialIso R X)

end ConstantChains

/-! ## Section 2: Normalized twisted cubical vs simplicial twisted homology -/

section HomologyIso

/-- Canonical isomorphism between normalized twisted cubical homology and simplicial twisted
homology, induced by `twistedCubicalSingularHomotopyEquiv L`. -/
@[nolint defsWithUnderscore]
def normalizedTwistedCubical_homologyIso {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    L.normalizedTwistedCubicalChainComplex.homology n ≅ L.twistedHomology n :=
  (twistedCubicalSingularHomotopyEquiv L).toHomologyIso n

@[simp]
theorem normalizedTwistedCubical_homologyIso_hom {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    (normalizedTwistedCubical_homologyIso L n).hom =
      HomologicalComplex.homologyMap (twistedCubicalToSingularMap L) n := by
  rw [normalizedTwistedCubical_homologyIso]
  exact congrArg (HomologicalComplex.homologyMap · n) (twistedCubicalSingularHomotopyEquiv_hom L)

@[simp]
theorem normalizedTwistedCubical_homologyIso_inv {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    (normalizedTwistedCubical_homologyIso L n).inv =
      HomologicalComplex.homologyMap (twistedSingularToCubicalMap L) n := by
  rw [normalizedTwistedCubical_homologyIso]
  exact congrArg (HomologicalComplex.homologyMap · n) (twistedCubicalSingularHomotopyEquiv_inv L)

theorem twistedCubicalToSingular_comp_homotopy_hom {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    (twistedCubicalToSingularCompHomotopy L).hom n (n + 1) =
      ModuleCat.ofHom (normalizedTwistedCubicalHomotopy L n) :=
  twistedCubicalToSingularCompHomotopy_hom L n

theorem twistedSingularToCubical_comp_homotopy_hom {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    (twistedSingularToCubicalCompHomotopy L).hom n (n + 1) = twistedSingularHomotopy L n :=
  twistedSingularToCubicalCompHomotopy_hom L n

/-- Explicit degree-`0` chain-homotopy relation on `NormalizedTwistedCubicalChain`. -/
theorem twistedCubicalToSingular_comp_chain_zero {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (x : L.NormalizedTwistedCubicalChain 0) :
    (twistedSingularToCubical L 0).hom (normalizedTwistedCubicalToSingular L 0 x) - x =
      NormalizedTwistedCubicalChain.boundary L 0 (normalizedTwistedCubicalHomotopy L 0 x) := by
  have hc := (twistedCubicalToSingularCompHomotopy L).comm_zero_apply x
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, twistedCubicalToSingularMap_f,
    twistedSingularToCubicalMap_f, twistedCubicalToSingularCompHomotopy_hom,
    normalizedTwistedCubicalChainComplex_d, ModuleCat.hom_id] at hc
  exact sub_eq_iff_eq_add.mpr hc

/-- Explicit positive-degree chain-homotopy relation on `NormalizedTwistedCubicalChain`. -/
theorem twistedCubicalToSingular_comp_chain_succ {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ)
    (x : L.NormalizedTwistedCubicalChain (n + 1)) :
    (twistedSingularToCubical L (n + 1)).hom (normalizedTwistedCubicalToSingular L (n + 1) x) -
        x =
      normalizedTwistedCubicalHomotopy L n (NormalizedTwistedCubicalChain.boundary L n x) +
        NormalizedTwistedCubicalChain.boundary L (n + 1)
          (normalizedTwistedCubicalHomotopy L (n + 1) x) := by
  have hc := (twistedCubicalToSingularCompHomotopy L).comm_succ_apply n x
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, twistedCubicalToSingularMap_f,
    twistedSingularToCubicalMap_f, twistedCubicalToSingularCompHomotopy_hom,
    normalizedTwistedCubicalChainComplex_d, ModuleCat.hom_id] at hc
  exact sub_eq_iff_eq_add.mpr hc

/-- Explicit degree-`0` chain-homotopy relation on `(twistedChainComplex L).X 0`. -/
theorem twistedSingularToCubical_comp_chain_zero {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (x : (twistedChainComplex L).X 0) :
    normalizedTwistedCubicalToSingular L 0 ((twistedSingularToCubical L 0).hom x) - x =
      (twistedChainComplex L).d 1 0 ((twistedSingularHomotopy L 0).hom x) := by
  have hc := (twistedSingularToCubicalCompHomotopy L).comm_zero_apply x
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, twistedCubicalToSingularMap_f,
    twistedSingularToCubicalMap_f, twistedSingularToCubicalCompHomotopy_hom,
    ModuleCat.hom_id] at hc
  exact sub_eq_iff_eq_add.mpr hc

/-- Explicit positive-degree chain-homotopy relation on `(twistedChainComplex L).X (n + 1)`. -/
theorem twistedSingularToCubical_comp_chain_succ {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) (x : (twistedChainComplex L).X (n + 1)) :
    normalizedTwistedCubicalToSingular L (n + 1) ((twistedSingularToCubical L (n + 1)).hom x) -
        x =
      (twistedSingularHomotopy L n).hom (((twistedChainComplex L).d (n + 1) n).hom x) +
        ((twistedChainComplex L).d (n + 2) (n + 1)).hom
          ((twistedSingularHomotopy L (n + 1)).hom x) := by
  have hc := (twistedSingularToCubicalCompHomotopy L).comm_succ_apply n x
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, twistedCubicalToSingularMap_f,
    twistedSingularToCubicalMap_f, twistedSingularToCubicalCompHomotopy_hom,
    ModuleCat.hom_id] at hc
  exact sub_eq_iff_eq_add.mpr hc

theorem exists_homotopy_normalizedTwistedCubical_comp {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) :
    ∃ H : Homotopy (twistedCubicalToSingularMap L ≫ twistedSingularToCubicalMap L)
        (𝟙 L.normalizedTwistedCubicalChainComplex),
      ∀ n : ℕ, H.hom n (n + 1) = ModuleCat.ofHom (normalizedTwistedCubicalHomotopy L n) :=
  ⟨twistedCubicalToSingularCompHomotopy L, twistedCubicalToSingularCompHomotopy_hom L⟩

theorem exists_homotopy_twistedSingular_comp {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, v} R X) :
    ∃ H : Homotopy (twistedSingularToCubicalMap L ≫ twistedCubicalToSingularMap L)
        (𝟙 (twistedChainComplex L)),
      ∀ n : ℕ, H.hom n (n + 1) = twistedSingularHomotopy L n :=
  ⟨twistedSingularToCubicalCompHomotopy L, twistedSingularToCubicalCompHomotopy_hom L⟩

theorem homologyMap_twistedCubicalToSingular_comp_singularToCubical {R : Type u} [Ring R]
    {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    HomologicalComplex.homologyMap (twistedCubicalToSingularMap L) n ≫
        HomologicalComplex.homologyMap (twistedSingularToCubicalMap L) n =
      𝟙 (L.normalizedTwistedCubicalChainComplex.homology n) := by
  rw [← HomologicalComplex.homologyMap_comp]
  exact ((twistedCubicalToSingularCompHomotopy L).homologyMap_eq n).trans
    (HomologicalComplex.homologyMap_id _ n)

theorem homologyMap_twistedSingularToCubical_comp_cubicalToSingular {R : Type u} [Ring R]
    {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    HomologicalComplex.homologyMap (twistedSingularToCubicalMap L) n ≫
        HomologicalComplex.homologyMap (twistedCubicalToSingularMap L) n =
      𝟙 (L.twistedHomology n) := by
  rw [← HomologicalComplex.homologyMap_comp]
  exact ((twistedSingularToCubicalCompHomotopy L).homologyMap_eq n).trans
    (HomologicalComplex.homologyMap_id _ n)

/-- Naturality of `normalizedTwistedCubical_homologyIso` in coefficient morphisms `η : L ⟶ K`. -/
@[reassoc]
theorem normalizedTwistedCubical_homologyIso_hom_naturality_coeff {R : Type u} [Ring R]
    {X : TopCat.{v}} {L K : LocalCoefficientSystem.{u, v, v} R X} (η : L ⟶ K) (n : ℕ) :
    HomologicalComplex.homologyMap (normalizedTwistedCubicalChainComplexCoefficientMap η) n ≫
        (normalizedTwistedCubical_homologyIso K n).hom =
      (normalizedTwistedCubical_homologyIso L n).hom ≫ twistedHomologyCoefficientMap η n := by
  simp only [normalizedTwistedCubical_homologyIso_hom, twistedHomologyCoefficientMap,
    ← HomologicalComplex.homologyMap_comp, twistedCubicalToSingularMap_coefficientMap_naturality]

@[reassoc]
theorem normalizedTwistedCubical_homologyIso_inv_naturality_coeff {R : Type u} [Ring R]
    {X : TopCat.{v}} {L K : LocalCoefficientSystem.{u, v, v} R X} (η : L ⟶ K) (n : ℕ) :
    twistedHomologyCoefficientMap η n ≫ (normalizedTwistedCubical_homologyIso K n).inv =
      (normalizedTwistedCubical_homologyIso L n).inv ≫
        HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexCoefficientMap η) n := by
  simp only [normalizedTwistedCubical_homologyIso_inv, twistedHomologyCoefficientMap,
    ← HomologicalComplex.homologyMap_comp, twistedSingularToCubicalMap_coefficientMap_naturality]

/-- Naturality of `normalizedTwistedCubical_homologyIso` in continuous maps `f : X ⟶ Y`. -/
@[reassoc]
theorem normalizedTwistedCubical_homologyIso_hom_naturality_map {R : Type u} [Ring R]
    {X Y : TopCat.{v}} (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, v} R Y) (n : ℕ) :
    HomologicalComplex.homologyMap (normalizedTwistedCubicalChainComplexMap f.hom L) n ≫
        (normalizedTwistedCubical_homologyIso L n).hom =
      (normalizedTwistedCubical_homologyIso ((pullback f.hom).obj L) n).hom ≫
        twistedHomologyMap f L n := by
  simp only [normalizedTwistedCubical_homologyIso_hom, twistedHomologyMap,
    ← HomologicalComplex.homologyMap_comp, twistedCubicalToSingularMap_naturality]

@[reassoc]
theorem normalizedTwistedCubical_homologyIso_inv_naturality_map {R : Type u} [Ring R]
    {X Y : TopCat.{v}} (f : X ⟶ Y) (L : LocalCoefficientSystem.{u, v, v} R Y) (n : ℕ) :
    twistedHomologyMap f L n ≫ (normalizedTwistedCubical_homologyIso L n).inv =
      (normalizedTwistedCubical_homologyIso ((pullback f.hom).obj L) n).inv ≫
        HomologicalComplex.homologyMap (normalizedTwistedCubicalChainComplexMap f.hom L) n := by
  simp only [normalizedTwistedCubical_homologyIso_inv, twistedHomologyMap,
    ← HomologicalComplex.homologyMap_comp, twistedSingularToCubicalMap_naturality]

/-- Degree-`0` compatibility with `normalizedTwistedCubicalHomology₀IsoColimit` and
`twistedHomology₀IsoColimit`. -/
@[reassoc]
theorem normalizedTwistedCubical_homologyIso_zero_comp_twistedHomology₀IsoColimit_hom
    {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, v} R X) :
    (normalizedTwistedCubical_homologyIso L 0).hom ≫ (twistedHomology₀IsoColimit L).hom =
      (normalizedTwistedCubicalHomology₀IsoColimit L).hom := by
  rw [normalizedTwistedCubical_homologyIso_hom]
  exact homologyMap_twistedCubicalToSingularMap_comp_isoColimit_hom L

@[reassoc]
theorem normalizedTwistedCubical_homologyIso_zero_inv_comp_normalizedTwistedCubicalHomology₀_hom
    {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, v} R X) :
    (normalizedTwistedCubical_homologyIso L 0).inv ≫
        (normalizedTwistedCubicalHomology₀IsoColimit L).hom =
      (twistedHomology₀IsoColimit L).hom := by
  rw [normalizedTwistedCubical_homologyIso_inv]
  exact homologyMap_twistedSingularToCubicalMap_comp_isoColimit_hom L

@[reassoc]
theorem ιNormalizedTwistedCubicalHomology₀_comp_homologyIso_zero_hom
    {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, v} R X) (x : X) :
    ιNormalizedTwistedCubicalHomology₀ L x ≫ (normalizedTwistedCubical_homologyIso L 0).hom =
      ιTwistedHomology₀ L x := by
  rw [normalizedTwistedCubical_homologyIso_hom]
  exact ιNormalizedTwistedCubicalHomology₀_comp_homologyMap_twistedCubicalToSingularMap L x

@[reassoc]
theorem ιTwistedHomology₀_comp_homologyIso_zero_inv
    {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, v} R X) (x : X) :
    ιTwistedHomology₀ L x ≫ (normalizedTwistedCubical_homologyIso L 0).inv =
      ιNormalizedTwistedCubicalHomology₀ L x := by
  rw [normalizedTwistedCubical_homologyIso_inv]
  exact ιTwistedHomology₀_comp_homologyMap_twistedSingularToCubicalMap L x

/-- Recovery of ordinary singular homology for constant coefficients `(constantFunctor X).obj M`
via `twistedHomologyConstantIso`. -/
def normalizedTwistedCubicalConstantSingularHomologyIso (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{v} R) (n : ℕ) :
    ((constantFunctor (R := R) X).obj M).normalizedTwistedCubicalChainComplex.homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) n).obj M).obj X :=
  normalizedTwistedCubical_homologyIso ((constantFunctor (R := R) X).obj M) n ≪≫
    twistedHomologyConstantIso X M n

@[reassoc]
theorem normalizedTwistedCubical_constant_singularHomologyIso_hom_naturality_module (R : Type u)
    [Ring R] (X : TopCat.{v}) {M N : ModuleCat.{v} R} (φ : M ⟶ N) (n : ℕ) :
    HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexCoefficientMap
            ((constantFunctor (R := R) X).map φ)) n ≫
        (normalizedTwistedCubicalConstantSingularHomologyIso R X N n).hom =
      (normalizedTwistedCubicalConstantSingularHomologyIso R X M n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) n).map φ).app X := by
  rw [normalizedTwistedCubicalConstantSingularHomologyIso,
    normalizedTwistedCubicalConstantSingularHomologyIso]
  simp only [Iso.trans_hom, normalizedTwistedCubical_homologyIso_hom_naturality_coeff_assoc,
    twistedHomologyConstantIso_hom_naturality, Category.assoc]

@[reassoc]
theorem normalizedTwistedCubical_constant_singularHomologyIso_hom_naturality_space (R : Type u)
    [Ring R] {X Y : TopCat.{v}} (f : X ⟶ Y) (M : ModuleCat.{v} R) (n : ℕ) :
    HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexMap f.hom ((constantFunctor (R := R) Y).obj M)) n ≫
        (normalizedTwistedCubicalConstantSingularHomologyIso R Y M n).hom =
      HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexCoefficientMap
            (pullbackConstantIso f.hom M).hom) n ≫
        (normalizedTwistedCubicalConstantSingularHomologyIso R X M n).hom ≫
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) n).obj M).map f := by
  rw [normalizedTwistedCubicalConstantSingularHomologyIso,
    normalizedTwistedCubicalConstantSingularHomologyIso]
  simp only [Iso.trans_hom, normalizedTwistedCubical_homologyIso_hom_naturality_map_assoc,
    twistedHomologyConstantIso_hom_space_naturality,
    ← normalizedTwistedCubical_homologyIso_hom_naturality_coeff_assoc, Category.assoc]

/-- Recovering ordinary singular homology of `(normalizedCubicalChainComplex R).obj X`. -/
def normalizedCubicalSingularHomologyIso (R : Type u) [Ring R] (X : TopCat.{u}) (n : ℕ) :
    ((normalizedCubicalChainComplex R).obj X).homology n ≅
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} R) n).obj
        (ModuleCat.of R R)).obj X :=
  (normalizedTwistedCubicalChainComplexTrivialHomologyIso R X n).symm ≪≫
    normalizedTwistedCubicalConstantSingularHomologyIso R X (ModuleCat.of R R) n

/-- Over a contractible space, `normalizedTwistedCubical_homologyIso` trivializes local
coefficients via `isoConstantOfHomotopy`. -/
theorem normalizedTwistedCubical_homologyIso_of_contraction {R : Type u} [Ring R] {X : TopCat.{v}}
    {x : X} (H : (ContinuousMap.id X).Homotopy (ContinuousMap.const X x))
    (L : LocalCoefficientSystem.{u, v, v} R X) (n : ℕ) :
    Nonempty
      (L.normalizedTwistedCubicalChainComplex.homology n ≅
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{v} R) n).obj
          (L.obj (FundamentalGroupoid.mk x))).obj X) := by
  let e := isoConstantOfHomotopy H L
  let isoC : L.normalizedTwistedCubicalChainComplex ≅
      ((constantFunctor (R := R) X).obj
        (L.obj (FundamentalGroupoid.mk x))).normalizedTwistedCubicalChainComplex :=
    { hom := normalizedTwistedCubicalChainComplexCoefficientMap e.hom
      inv := normalizedTwistedCubicalChainComplexCoefficientMap e.inv
      hom_inv_id := by
        rw [← normalizedTwistedCubicalChainComplexCoefficientMap_comp, e.hom_inv_id,
          normalizedTwistedCubicalChainComplexCoefficientMap_id]
      inv_hom_id := by
        rw [← normalizedTwistedCubicalChainComplexCoefficientMap_comp, e.inv_hom_id,
          normalizedTwistedCubicalChainComplexCoefficientMap_id] }
  exact ⟨(HomologicalComplex.homologyFunctor (ModuleCat.{v} R) _ n).mapIso isoC ≪≫
    normalizedTwistedCubicalConstantSingularHomologyIso R X (L.obj (FundamentalGroupoid.mk x)) n⟩

end HomologyIso

/-! ## Section 3: Combinatorial `π₀`, `EdgeRel`, and zeroth homology -/

section PiZeroHomology

private def unitIntervalToNegOneOne : C(unitInterval, Set.Icc (-1 : ℝ) 1) :=
  ⟨fun t ↦ ⟨2 * (t : ℝ) - 1, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩, by fun_prop⟩

private def negOneOneToUnitInterval : C(Set.Icc (-1 : ℝ) 1, unitInterval) :=
  ⟨fun s ↦ ⟨((s : ℝ) + 1) / 2, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩, by fun_prop⟩

private def evalZeroCube {X : Type u} [TopologicalSpace X] (c : (singularCubicalSet X).obj 0) : X :=
  let c' : C(UnitCube 0, X) := c; c' (fun i ↦ i.elim0)

private def constZeroCube (X : Type u) [TopologicalSpace X] (x : X) :
    (singularCubicalSet X).obj 0 := ContinuousMap.const (UnitCube 0) x

private lemma constZeroCube_evalZeroCube {X : Type u} [TopologicalSpace X]
    (c : (singularCubicalSet X).obj 0) : constZeroCube X (evalZeroCube c) = c := by
  let c' : C(UnitCube 0, X) := c
  exact ContinuousMap.ext fun _ ↦ congrArg c' (funext fun i ↦ i.elim0)

private lemma singularCubicalSet_face_zero_eval {X : Type u} [TopologicalSpace X]
    (ε : CubeSign) (e : (singularCubicalSet X).obj 1) :
    evalZeroCube ((singularCubicalSet X).face 0 ε e) =
      (let e' : C(UnitCube 1, X) := e
       e' (fun _ ↦ ⟨signReal ε, signReal_mem_Icc ε⟩)) := by
  let e' : C(UnitCube 1, X) := e
  refine congrArg e' (funext fun j ↦ ?_); fin_cases j
  exact cubeInsert_apply_self 0 ε (fun i ↦ i.elim0)

private def pathOfEdge {X : Type u} [TopologicalSpace X] (e : (singularCubicalSet X).obj 1) :
    Path (evalZeroCube ((singularCubicalSet X).face 0 .neg e))
      (evalZeroCube ((singularCubicalSet X).face 0 .pos e)) where
  toFun t := let e' : C(UnitCube 1, X) := e; e' (fun _ ↦ unitIntervalToNegOneOne t)
  continuous_toFun := (e : C(UnitCube 1, X)).continuous.comp
    (continuous_pi fun _ ↦ unitIntervalToNegOneOne.continuous)
  source' := by
    rw [singularCubicalSet_face_zero_eval]; let e' : C(UnitCube 1, X) := e
    exact congrArg e' (funext fun _ ↦ Subtype.ext (by
      change 2 * ((0 : unitInterval) : ℝ) - 1 = signReal .neg; rw [signReal_neg]; norm_num))
  target' := by
    rw [singularCubicalSet_face_zero_eval]; let e' : C(UnitCube 1, X) := e
    exact congrArg e' (funext fun _ ↦ Subtype.ext (by
      change 2 * ((1 : unitInterval) : ℝ) - 1 = signReal .pos; rw [signReal_pos]; norm_num))

private def edgeOfPath {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    (singularCubicalSet X).obj 1 :=
  (⟨fun u ↦ γ (negOneOneToUnitInterval (u 0)),
    γ.continuous.comp (negOneOneToUnitInterval.continuous.comp (continuous_apply 0))⟩ :
    C(UnitCube 1, X))

private lemma edgeOfPath_face_neg {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    (singularCubicalSet X).face 0 .neg (edgeOfPath γ) = constZeroCube X x := by
  rw [← constZeroCube_evalZeroCube ((singularCubicalSet X).face 0 .neg (edgeOfPath γ)),
    singularCubicalSet_face_zero_eval]
  have hz : negOneOneToUnitInterval ⟨signReal .neg, signReal_mem_Icc .neg⟩ = 0 :=
    Subtype.ext (by change (signReal .neg + 1) / 2 = 0; rw [signReal_neg]; norm_num)
  change constZeroCube X (γ (negOneOneToUnitInterval ⟨signReal .neg, signReal_mem_Icc .neg⟩)) = _
  rw [hz, γ.source]

private lemma edgeOfPath_face_pos {X : Type u} [TopologicalSpace X] {x y : X} (γ : Path x y) :
    (singularCubicalSet X).face 0 .pos (edgeOfPath γ) = constZeroCube X y := by
  rw [← constZeroCube_evalZeroCube ((singularCubicalSet X).face 0 .pos (edgeOfPath γ)),
    singularCubicalSet_face_zero_eval]
  have ho : negOneOneToUnitInterval ⟨signReal .pos, signReal_mem_Icc .pos⟩ = 1 :=
    Subtype.ext (by change (signReal .pos + 1) / 2 = 1; rw [signReal_pos]; norm_num)
  change constZeroCube X (γ (negOneOneToUnitInterval ⟨signReal .pos, signReal_mem_Icc .pos⟩)) = _
  rw [ho, γ.target]

/-- `EdgeRel (singularCubicalSet X)` holds between two singular `0`-cubes iff their target points
are path-joined in `X`. -/
theorem edgeRel_singularCubicalSet_iff_joined {X : Type u} [TopologicalSpace X]
    (c₀ c₁ : C(UnitCube 0, X)) :
    EdgeRel (singularCubicalSet X) c₀ c₁ ↔
      Joined (c₀ (fun i ↦ i.elim0)) (c₁ (fun i ↦ i.elim0)) := by
  constructor
  · rintro ⟨e, rfl, rfl⟩; let e' : (singularCubicalSet X).obj 1 := e; exact ⟨pathOfEdge e'⟩
  · rintro ⟨γ⟩
    exact ⟨edgeOfPath γ, (edgeOfPath_face_neg γ).trans (constZeroCube_evalZeroCube c₀),
      (edgeOfPath_face_pos γ).trans (constZeroCube_evalZeroCube c₁)⟩

theorem equivalence_edgeRel_singularCubicalSet (X : Type u) [TopologicalSpace X] :
    Equivalence (EdgeRel (singularCubicalSet X)) where
  refl c := (edgeRel_singularCubicalSet_iff_joined c c).mpr (Joined.refl _)
  symm h := (edgeRel_singularCubicalSet_iff_joined _ _).mpr
    ((edgeRel_singularCubicalSet_iff_joined _ _).mp h).symm
  trans h₁ h₂ := (edgeRel_singularCubicalSet_iff_joined _ _).mpr
    (((edgeRel_singularCubicalSet_iff_joined _ _).mp h₁).trans
      ((edgeRel_singularCubicalSet_iff_joined _ _).mp h₂))

theorem toCombPiZero_singularCubicalSet_eq_iff_joined {X : Type u} [TopologicalSpace X]
    (c₀ c₁ : C(UnitCube 0, X)) :
    toCombPiZero (singularCubicalSet X) c₀ = toCombPiZero (singularCubicalSet X) c₁ ↔
      Joined (c₀ (fun i ↦ i.elim0)) (c₁ (fun i ↦ i.elim0)) := by
  rw [← edgeRel_singularCubicalSet_iff_joined]
  exact Quot.eq.trans (Equivalence.eqvGen_iff (equivalence_edgeRel_singularCubicalSet X))

/-- Canonical bijection between `combPiZero (singularCubicalSet X)` and `ZerothHomotopy X`. -/
def combPiZeroSingularEquivZerothHomotopy (X : Type u) [TopologicalSpace X] :
    combPiZero (singularCubicalSet X) ≃ ZerothHomotopy X where
  toFun := Quot.lift (fun c ↦ ZerothHomotopy.mk (evalZeroCube c)) fun c₀ c₁ h ↦ by
    let c₀' : C(UnitCube 0, X) := c₀; let c₁' : C(UnitCube 0, X) := c₁
    exact Quotient.sound ((edgeRel_singularCubicalSet_iff_joined c₀' c₁').mp h)
  invFun := Quotient.lift (fun x ↦ toCombPiZero (singularCubicalSet X) (constZeroCube X x))
    fun _ _ h ↦ (toCombPiZero_singularCubicalSet_eq_iff_joined _ _).mpr h
  left_inv q := by
    induction q using Quot.ind with
    | _ c => exact congrArg (toCombPiZero (singularCubicalSet X)) (constZeroCube_evalZeroCube c)
  right_inv q := by induction q using Quotient.ind with | _ _ => rfl

@[simp]
theorem combPiZero_singularCubicalSet_equiv_zerothHomotopy_toCombPiZero (X : Type u)
    [TopologicalSpace X] (c : C(UnitCube 0, X)) :
    combPiZeroSingularEquivZerothHomotopy X (toCombPiZero (singularCubicalSet X) c) =
      ZerothHomotopy.mk (c (fun i ↦ i.elim0)) := by
  rw [combPiZeroSingularEquivZerothHomotopy]; rfl

@[simp]
theorem combPiZero_singularCubicalSet_equiv_zerothHomotopy_symm_mk (X : Type u)
    [TopologicalSpace X] (x : X) :
    (combPiZeroSingularEquivZerothHomotopy X).symm (ZerothHomotopy.mk x) =
      toCombPiZero (singularCubicalSet X) (ContinuousMap.const (UnitCube 0) x) := by
  rw [combPiZeroSingularEquivZerothHomotopy]; rfl

/-- Coinvariant invariance of `ιNormalizedTwistedCubicalHomology₀ L` along an edge (`1`-cube)
in `singularCubicalSet X`. -/
theorem ιNormalizedTwistedCubicalHomology₀_invariant_of_edge {R : Type u} [Ring R]
    {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)
    (e : C(UnitCube 1, X)) {c₀ c₁ : C(UnitCube 0, X)}
    (h₀ : (singularCubicalSet X).face 0 .neg e = c₀)
    (h₁ : (singularCubicalSet X).face 0 .pos e = c₁) :
    ∃ p : FundamentalGroupoid.mk (c₀ (fun i ↦ i.elim0)) ⟶
        FundamentalGroupoid.mk (c₁ (fun i ↦ i.elim0)),
      L.map p ≫ ιNormalizedTwistedCubicalHomology₀ L (c₁ (fun i ↦ i.elim0)) =
        ιNormalizedTwistedCubicalHomology₀ L (c₀ (fun i ↦ i.elim0)) := by
  subst h₀ h₁; let e' : (singularCubicalSet X).obj 1 := e
  exact ⟨Path.Homotopic.Quotient.mk (pathOfEdge e'), map_ιNormalizedTwistedCubicalHomology₀ L _⟩

/-- Coinvariant invariance of `ιNormalizedTwistedCubicalHomology₀ L` along `EdgeRel`. -/
theorem ιNormalizedTwistedCubicalHomology₀_invariant_of_edgeRel {R : Type u} [Ring R]
    {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, max v w} R X)
    {c₀ c₁ : C(UnitCube 0, X)} (h : EdgeRel (singularCubicalSet X) c₀ c₁) :
    ∃ p : FundamentalGroupoid.mk (c₀ (fun i ↦ i.elim0)) ⟶
        FundamentalGroupoid.mk (c₁ (fun i ↦ i.elim0)),
      L.map p ≫ ιNormalizedTwistedCubicalHomology₀ L (c₁ (fun i ↦ i.elim0)) =
        ιNormalizedTwistedCubicalHomology₀ L (c₀ (fun i ↦ i.elim0)) := by
  obtain ⟨e, he₀, he₁⟩ := h; exact ιNormalizedTwistedCubicalHomology₀_invariant_of_edge L e he₀ he₁

theorem ιNormalizedTwistedCubicalHomology₀_constant_eq_of_edgeRel {R : Type u} [Ring R]
    {X : TopCat.{v}} (M : ModuleCat.{max v w} R) {c₀ c₁ : C(UnitCube 0, X)}
    (h : EdgeRel (singularCubicalSet X) c₀ c₁) :
    ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M)
        (c₀ (fun i ↦ i.elim0)) =
      ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M)
        (c₁ (fun i ↦ i.elim0)) := by
  obtain ⟨p, hp⟩ := ιNormalizedTwistedCubicalHomology₀_invariant_of_edgeRel
    ((constantFunctor (R := R) X).obj M) h
  simp only [constantFunctor_obj_map] at hp
  exact (Category.id_comp _).symm.trans hp.symm

private def piZeroFinsuppCocone (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) : Limits.Cocone ((constantFunctor (R := R) X).obj M) where
  pt := ModuleCat.of R (combPiZero (singularCubicalSet X) →₀ M)
  ι :=
    { app x := ModuleCat.ofHom
        (Finsupp.lsingle (toCombPiZero (singularCubicalSet X) (constZeroCube X x.as)))
      naturality x y p := by
        have hp : Joined x.as y.as := by
          induction p using Path.Homotopic.Quotient.ind with | _ γ => exact ⟨γ⟩
        have hq := (toCombPiZero_singularCubicalSet_eq_iff_joined (constZeroCube X x.as)
          (constZeroCube X y.as)).mpr hp
        dsimp only [Functor.const_obj_obj, constantFunctor_obj_map, Functor.const_obj_map]
        rw [hq]; simp }

private def toPiZeroFinsuppHom (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) :
    ((constantFunctor (R := R) X).obj M).normalizedTwistedCubicalChainComplex.homology 0 ⟶
      ModuleCat.of R (combPiZero (singularCubicalSet X) →₀ M) :=
  (isColimitNormalizedTwistedCubicalHomology₀Cocone
    ((constantFunctor (R := R) X).obj M)).desc (piZeroFinsuppCocone R X M)

private def piZeroToHZeroFiber (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) (q : combPiZero (singularCubicalSet X)) :
    M →ₗ[R]
      ((constantFunctor (R := R) X).obj M).normalizedTwistedCubicalChainComplex.homology 0 :=
  Quot.lift
    (fun c : (singularCubicalSet X).obj 0 ↦
      (ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M)
        (evalZeroCube c)).hom)
    (fun c₀ c₁ h ↦ by
      let c₀' : C(UnitCube 0, X) := c₀; let c₁' : C(UnitCube 0, X) := c₁
      exact ModuleCat.hom_ext_iff.mp
        (ιNormalizedTwistedCubicalHomology₀_constant_eq_of_edgeRel (c₀ := c₀') (c₁ := c₁') M h))
    q

private def fromPiZeroFinsuppHom (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) :
    ModuleCat.of R (combPiZero (singularCubicalSet X) →₀ M) ⟶
      ((constantFunctor (R := R) X).obj M).normalizedTwistedCubicalChainComplex.homology 0 :=
  ModuleCat.ofHom (Finsupp.lsum ℕ (piZeroToHZeroFiber R X M))

private lemma ι_comp_toPiZeroFinsuppHom_apply (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) (x : X)
    (a : ((constantFunctor (R := R) X).obj M).obj (FundamentalGroupoid.mk x)) :
    toPiZeroFinsuppHom R X M
        (ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M) x a) =
      Finsupp.single (toCombPiZero (singularCubicalSet X) (constZeroCube X x))
        ((eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk x))).hom.hom a) := by
  have hfac := ConcreteCategory.congr_hom
    ((isColimitNormalizedTwistedCubicalHomology₀Cocone
      ((constantFunctor (R := R) X).obj M)).fac (piZeroFinsuppCocone R X M)
      (FundamentalGroupoid.mk x)) a
  refine hfac.trans ?_
  change (Finsupp.lsingle (toCombPiZero (singularCubicalSet X) (constZeroCube X x)))
      ((eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk x))).hom.hom a) = _
  exact Finsupp.lsingle_apply _ _

private lemma fromPiZeroFinsuppHom_single (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) (c : (singularCubicalSet X).obj 0) (a : M) :
    fromPiZeroFinsuppHom R X M (Finsupp.single (toCombPiZero (singularCubicalSet X) c) a) =
      ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M)
        (evalZeroCube c) a := by
  change (Finsupp.lsum ℕ (piZeroToHZeroFiber R X M))
      (Finsupp.single (toCombPiZero (singularCubicalSet X) c) a) = _
  rw [Finsupp.lsum_single]; rfl

/-- Canonical isomorphism in `ModuleCat R` identifying zeroth normalized cubical homology with
constant coefficients `M` and `combPiZero (singularCubicalSet X) →₀ M`. -/
def edgeRelPiZeroHZeroIso (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) :
    ((constantFunctor (R := R) X).obj M).normalizedTwistedCubicalChainComplex.homology 0 ≅
      ModuleCat.of R (combPiZero (singularCubicalSet X) →₀ M) where
  hom := toPiZeroFinsuppHom R X M
  inv := fromPiZeroFinsuppHom R X M
  hom_inv_id := by
    apply normalizedTwistedCubicalHomology₀_hom_ext; intro x
    refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
    change fromPiZeroFinsuppHom R X M (toPiZeroFinsuppHom R X M
      (ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M) x a)) =
      ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M) x a
    rw [ι_comp_toPiZeroFinsuppHom_apply R X M x a]
    exact fromPiZeroFinsuppHom_single R X M (constZeroCube X x) _
  inv_hom_id := by
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun q ↦ LinearMap.ext fun a ↦ ?_)
    induction q using Quot.ind with
    | _ c =>
      let a' : ((constantFunctor (R := R) X).obj M).obj
          (FundamentalGroupoid.mk (evalZeroCube c)) := a
      change toPiZeroFinsuppHom R X M (fromPiZeroFinsuppHom R X M
        (Finsupp.single (toCombPiZero (singularCubicalSet X) c) a)) =
        Finsupp.single (toCombPiZero (singularCubicalSet X) c) a
      rw [fromPiZeroFinsuppHom_single R X M c a]
      change toPiZeroFinsuppHom R X M
          (ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M)
            (evalZeroCube c) a') = _
      rw [ι_comp_toPiZeroFinsuppHom_apply R X M (evalZeroCube c) a', constZeroCube_evalZeroCube]
      rfl

/-- Canonical $R$-linear equivalence identifying zeroth normalized cubical homology with constant
coefficients `M` and `combPiZero (singularCubicalSet X) →₀ M`. -/
@[nolint defsWithUnderscore]
def edgeRel_piZero_hZero_equiv (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) :
    ((constantFunctor (R := R) X).obj M).normalizedTwistedCubicalChainComplex.homology 0 ≃ₗ[R]
      (combPiZero (singularCubicalSet X) →₀ M) :=
  (edgeRelPiZeroHZeroIso R X M).toLinearEquiv

/-- Rank-one specialization of `edgeRel_piZero_hZero_equiv` for `M = ModuleCat.of R R`. -/
def edgeRelPiZeroHZeroRingEquiv (R : Type u) [Ring R] (X : TopCat.{u}) :
    ((constantFunctor (R := R) X).obj
        (ModuleCat.of R R)).normalizedTwistedCubicalChainComplex.homology 0 ≃ₗ[R]
      (combPiZero (singularCubicalSet X) →₀ R) :=
  edgeRel_piZero_hZero_equiv R X (ModuleCat.of R R)

@[reassoc (attr := simp)]
theorem ιNormalizedTwistedCubicalHomology₀_comp_edgeRel_piZero_hZero_iso_hom (R : Type u) [Ring R]
    (X : TopCat.{v}) (M : ModuleCat.{max v w} R) (x : X) :
    ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M) x ≫
        (edgeRelPiZeroHZeroIso R X M).hom =
      ModuleCat.ofHom
        (Finsupp.lsingle (toCombPiZero (singularCubicalSet X)
          (ContinuousMap.const (UnitCube 0) x))) := by
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  refine (ι_comp_toPiZeroFinsuppHom_apply R X M x a).trans ?_
  let a₀ : M := a; change Finsupp.single _ a₀ = (Finsupp.lsingle (M := M) _) a₀
  exact (Finsupp.lsingle_apply _ a₀).symm

@[simp]
theorem edgeRel_piZero_hZero_equiv_ι (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) (x : X) (a : M) :
    edgeRel_piZero_hZero_equiv R X M
        (ConcreteCategory.hom (X := M)
          (ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M) x) a) =
      Finsupp.single (toCombPiZero (singularCubicalSet X) (ContinuousMap.const (UnitCube 0) x)) a :=
  (ι_comp_toPiZeroFinsuppHom_apply R X M x a).trans rfl

@[simp]
theorem edgeRel_piZero_hZero_equiv_symm_single (R : Type u) [Ring R] (X : TopCat.{v})
    (M : ModuleCat.{max v w} R) (c : C(UnitCube 0, X)) (a : M) :
    (edgeRel_piZero_hZero_equiv R X M).symm
        (Finsupp.single (toCombPiZero (singularCubicalSet X) c) a) =
      ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M)
        (c (fun i ↦ i.elim0)) a := by
  let c' : (singularCubicalSet X).obj 0 := c
  change fromPiZeroFinsuppHom R X M (Finsupp.single (toCombPiZero (singularCubicalSet X) c') a) = _
  rw [fromPiZeroFinsuppHom_single R X M c' a]; rfl

@[simp]
theorem edgeRel_piZero_hZero_ring_equiv_ι (R : Type u) [Ring R] (X : TopCat.{u}) (x : X) (a : R) :
    edgeRelPiZeroHZeroRingEquiv R X
        (ConcreteCategory.hom (X := ModuleCat.of R R)
          (ιNormalizedTwistedCubicalHomology₀
            ((constantFunctor (R := R) X).obj (ModuleCat.of R R)) x) a) =
      Finsupp.single (toCombPiZero (singularCubicalSet X) (ContinuousMap.const (UnitCube 0) x)) a :=
  edgeRel_piZero_hZero_equiv_ι R X (ModuleCat.of R R) x a

@[simp]
theorem edgeRel_piZero_hZero_ring_equiv_symm_single (R : Type u) [Ring R] (X : TopCat.{u})
    (c : C(UnitCube 0, X)) (a : R) :
    (edgeRelPiZeroHZeroRingEquiv R X).symm
        (Finsupp.single (toCombPiZero (singularCubicalSet X) c) a) =
      ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj (ModuleCat.of R R))
        (c (fun i ↦ i.elim0)) a :=
  edgeRel_piZero_hZero_equiv_symm_single R X (ModuleCat.of R R) c a

/-- Naturality of `edgeRelPiZeroHZeroIso` in coefficient morphisms `φ : M ⟶ N`. -/
@[reassoc]
theorem edgeRel_piZero_hZero_iso_hom_naturality_module (R : Type u) [Ring R] (X : TopCat.{v})
    {M N : ModuleCat.{max v w} R} (φ : M ⟶ N) :
    HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexCoefficientMap
            ((constantFunctor (R := R) X).map φ)) 0 ≫
        (edgeRelPiZeroHZeroIso R X N).hom =
      (edgeRelPiZeroHZeroIso R X M).hom ≫ ModuleCat.ofHom (Finsupp.mapRange.linearMap φ.hom)
        := by
  apply normalizedTwistedCubicalHomology₀_hom_ext; intro x
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  have hL := ConcreteCategory.congr_hom
    (ιNormalizedTwistedCubicalHomology₀_coefficientMap
      ((constantFunctor (R := R) X).obj M) ((constantFunctor (R := R) X).map φ) x) a
  have hφ :
      (eqToIso (constantFunctor_obj_obj X N (FundamentalGroupoid.mk x))).hom.hom
          ((((constantFunctor (R := R) X).map φ).app (FundamentalGroupoid.mk x)).hom a) =
        φ.hom ((eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk x))).hom.hom a) :=
    ConcreteCategory.congr_hom (constantFunctor_map_app X φ (FundamentalGroupoid.mk x)) a
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hL ⊢
  change (edgeRelPiZeroHZeroIso R X N).hom _ = Finsupp.mapRange.linearMap φ.hom
    (toPiZeroFinsuppHom R X M
      (ιNormalizedTwistedCubicalHomology₀ ((constantFunctor (R := R) X).obj M) x a))
  rw [hL, edgeRelPiZeroHZeroIso, ι_comp_toPiZeroFinsuppHom_apply R X M x a]
  dsimp only; rw [ι_comp_toPiZeroFinsuppHom_apply, hφ, Finsupp.mapRange.linearMap_apply]
  exact Finsupp.mapRange_single.symm

theorem edgeRel_piZero_hZero_equiv_naturality_module (R : Type u) [Ring R] (X : TopCat.{v})
    {M N : ModuleCat.{max v w} R} (φ : M ⟶ N)
    (z : ((constantFunctor (R := R) X).obj M).normalizedTwistedCubicalChainComplex.homology 0) :
    edgeRel_piZero_hZero_equiv R X N
        (HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexCoefficientMap
            ((constantFunctor (R := R) X).map φ)) 0 z) =
      Finsupp.mapRange.linearMap φ.hom (edgeRel_piZero_hZero_equiv R X M z) :=
  ConcreteCategory.congr_hom (edgeRel_piZero_hZero_iso_hom_naturality_module R X φ) z

private lemma pOpcycles_ofCube_const {R : Type u} [Ring R] {X : TopCat.{v}}
    (L : LocalCoefficientSystem.{u, v, max v w} R X) (x : X)
    (a : L.obj (FundamentalGroupoid.mk x)) :
    (L.normalizedTwistedCubicalChainComplex.pOpcycles 0 ≫
        L.normalizedTwistedCubicalChainComplex.isoHomologyι₀.inv)
        (NormalizedTwistedCubicalChain.ofCube L (ContinuousMap.const _ x) a) =
      ιNormalizedTwistedCubicalHomology₀ L x a :=
  pOpcycles_comp_isoHomologyι₀_inv_ofCube L (ContinuousMap.const _ x) a

private lemma homologyMap_ιNormalizedTwistedCubicalHomology₀_const {R : Type u} [Ring R]
    {X Y : TopCat.{v}} (f : C(X, Y)) (L : LocalCoefficientSystem.{u, v, max v w} R Y) (x : X)
    (a : ((pullback f).obj L).obj (FundamentalGroupoid.mk x)) :
    HomologicalComplex.homologyMap (normalizedTwistedCubicalChainComplexMap f L) 0
        (ιNormalizedTwistedCubicalHomology₀ ((pullback f).obj L) x a) =
      ιNormalizedTwistedCubicalHomology₀ L (f x) a := by
  have h₁ := ConcreteCategory.congr_hom
    (ChainComplex.pOpcycles_comp_isoHomologyι₀_inv_comp_homologyMap
      (normalizedTwistedCubicalChainComplexMap f L))
    (NormalizedTwistedCubicalChain.ofCube _ (ContinuousMap.const _ x) a)
  have h₂ : ((normalizedTwistedCubicalChainComplexMap f L).f 0)
        (NormalizedTwistedCubicalChain.ofCube _ (ContinuousMap.const _ x) a) =
      NormalizedTwistedCubicalChain.ofCube L (ContinuousMap.const _ (f x)) a :=
    (ConcreteCategory.congr_hom (normalizedTwistedCubicalChainComplexMap_f f L 0) _).trans
      (NormalizedTwistedCubicalChain.map_ofCube (ContinuousMap.const _ x) a)
  rw [← pOpcycles_ofCube_const ((pullback f).obj L) x a]
  refine (Eq.symm (ConcreteCategory.comp_apply
    (((pullback f).obj L).normalizedTwistedCubicalChainComplex.pOpcycles 0 ≫
      ((pullback f).obj L).normalizedTwistedCubicalChainComplex.isoHomologyι₀.inv)
    (HomologicalComplex.homologyMap (normalizedTwistedCubicalChainComplexMap f L) 0) _)).trans
    (h₁.trans ?_)
  refine (ConcreteCategory.comp_apply
    ((normalizedTwistedCubicalChainComplexMap f L).f 0)
    (L.normalizedTwistedCubicalChainComplex.pOpcycles 0 ≫
      L.normalizedTwistedCubicalChainComplex.isoHomologyι₀.inv) _).trans ?_
  rw [h₂]; exact pOpcycles_ofCube_const L (f x) a

/-- Naturality of `edgeRelPiZeroHZeroIso` in continuous maps `f : X ⟶ Y`. -/
@[reassoc]
theorem edgeRel_piZero_hZero_iso_hom_naturality_space (R : Type u) [Ring R] {X Y : TopCat.{v}}
    (f : X ⟶ Y) (M : ModuleCat.{max v w} R) :
    HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexMap f.hom ((constantFunctor (R := R) Y).obj M)) 0 ≫
        (edgeRelPiZeroHZeroIso R Y M).hom =
      HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexCoefficientMap
            (pullbackConstantIso f.hom M).hom) 0 ≫
        (edgeRelPiZeroHZeroIso R X M).hom ≫
        ModuleCat.ofHom (Finsupp.lmapDomain M R (combPiZeroMap (singularMap f.hom))) := by
  apply normalizedTwistedCubicalHomology₀_hom_ext; intro x
  refine ModuleCat.hom_ext (LinearMap.ext fun a ↦ ?_)
  have hR1 := ConcreteCategory.congr_hom
    (ιNormalizedTwistedCubicalHomology₀_coefficientMap
      ((pullback f.hom).obj ((constantFunctor (R := R) Y).obj M))
      (pullbackConstantIso f.hom M).hom x) a
  have ha :
      (eqToIso (constantFunctor_obj_obj X M (FundamentalGroupoid.mk x))).hom.hom
          (((pullbackConstantIso f.hom M).hom.app (FundamentalGroupoid.mk x)).hom a) =
        (eqToIso (constantFunctor_obj_obj Y M (FundamentalGroupoid.mk (f x)))).hom.hom a :=
    ConcreteCategory.congr_hom (pullbackConstantIso_hom_app f.hom M _) a
  have hmap₀ : (singularMap f.hom).app 0 (constZeroCube X x) = constZeroCube Y (f x) := rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom] at hR1 ⊢
  change toPiZeroFinsuppHom R Y M _ = Finsupp.lmapDomain M R (combPiZeroMap (singularMap f.hom))
    (toPiZeroFinsuppHom R X M _)
  rw [homologyMap_ιNormalizedTwistedCubicalHomology₀_const, hR1,
    ι_comp_toPiZeroFinsuppHom_apply R Y M (f x) a,
    ι_comp_toPiZeroFinsuppHom_apply R X M x _, ha, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, combPiZeroMap_mk, hmap₀]

theorem edgeRel_piZero_hZero_equiv_naturality_space (R : Type u) [Ring R] {X Y : TopCat.{v}}
    (f : X ⟶ Y) (M : ModuleCat.{max v w} R)
    (z : ((pullback f.hom).obj
      ((constantFunctor (R := R) Y).obj M)).normalizedTwistedCubicalChainComplex.homology 0) :
    edgeRel_piZero_hZero_equiv R Y M
        (HomologicalComplex.homologyMap
          (normalizedTwistedCubicalChainComplexMap f.hom ((constantFunctor (R := R) Y).obj M))
          0 z) =
      Finsupp.lmapDomain M R (combPiZeroMap (singularMap f.hom))
        (edgeRel_piZero_hZero_equiv R X M
          (HomologicalComplex.homologyMap
            (normalizedTwistedCubicalChainComplexCoefficientMap
              (pullbackConstantIso f.hom M).hom) 0 z)) :=
  ConcreteCategory.congr_hom (edgeRel_piZero_hZero_iso_hom_naturality_space R f M) z

private lemma subsingleton_combPiZero_of_pathConnected (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : Subsingleton (combPiZero (singularCubicalSet X)) where
  allEq q₁ q₂ := by
    induction q₁ using Quot.ind with
    | _ c₁ =>
      induction q₂ using Quot.ind with
      | _ c₂ =>
        exact (toCombPiZero_singularCubicalSet_eq_iff_joined c₁ c₂).mpr
          (PathConnectedSpace.joined _ _)

/-- On a path-connected space, `edgeRelPiZeroHZeroIso` collapses `combPiZero` to a singleton
and recovers `ModuleCat.of R R`. -/
theorem edgeRel_piZero_hZero_iso_pathConnected_trivial (R : Type u) [Ring R] (X : TopCat.{u})
    [PathConnectedSpace X] (x : X) :
    Nonempty
      (((constantFunctor (R := R) X).obj
          (ModuleCat.of R R)).normalizedTwistedCubicalChainComplex.homology 0 ≅
        ModuleCat.of R R) := by
  have : Subsingleton (combPiZero (singularCubicalSet X)) :=
    subsingleton_combPiZero_of_pathConnected X
  let q₀ := toCombPiZero (singularCubicalSet X) (constZeroCube X x)
  let hlin : (combPiZero (singularCubicalSet X) →₀ R) ≃ₗ[R] R :=
    { toFun f := f q₀, map_add' _ _ := rfl, map_smul' _ _ := rfl
      invFun r := Finsupp.single q₀ r
      left_inv f := by ext q; rw [Subsingleton.elim q q₀, Finsupp.single_eq_same]
      right_inv r := Finsupp.single_eq_same }
  exact ⟨edgeRelPiZeroHZeroIso R X (ModuleCat.of R R) ≪≫ hlin.toModuleIso⟩

end PiZeroHomology

/-! ## Section 4: Concrete non-vacuity witnesses on `Bool` and `PUnit` -/

section Witnesses

private lemma joined_eq_of_totallyDisconnected {X : Type u} [TopologicalSpace X]
    [TotallyDisconnectedSpace X] {x y : X} (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  exact (isConnected_range γ.continuous).isPreconnected.subsingleton
    ⟨0, γ.source⟩ ⟨1, γ.target⟩

/-- On `TopCat.of Bool`, combinatorial `π₀` of `singularCubicalSet` is equivalent to `Bool`. -/
def combPiZeroSingularBoolEquiv :
    combPiZero (singularCubicalSet (TopCat.of Bool)) ≃ Bool :=
  (combPiZeroSingularEquivZerothHomotopy (TopCat.of Bool)).trans
    { toFun := Quotient.lift id fun _ _ h ↦ joined_eq_of_totallyDisconnected h
      invFun := ZerothHomotopy.mk
      left_inv q := by induction q using Quotient.ind with | _ _ => rfl
      right_inv _ := rfl }

/-- `singularCubicalSet (TopCat.of Bool)` has two distinct combinatorial path components. -/
theorem toCombPiZero_singularCubicalSet_bool_false_ne_true :
    toCombPiZero (singularCubicalSet (TopCat.of Bool)) (ContinuousMap.const (UnitCube 0) false) ≠
      toCombPiZero (singularCubicalSet (TopCat.of Bool))
        (ContinuousMap.const (UnitCube 0) true) := by
  intro h
  exact Bool.false_ne_true (joined_eq_of_totallyDisconnected
    ((toCombPiZero_singularCubicalSet_eq_iff_joined _ _).mp h))

/-- Non-vacuity witness on `TopCat.of Bool`: `edgeRel_piZero_hZero_equiv` separates the two
canonical `H₀` generators into distinct `Finsupp.single` elements. -/
theorem edgeRel_piZero_hZero_equiv_bool_witness :
    let L := (constantFunctor (R := ℤ) (TopCat.of Bool)).obj (ModuleCat.of ℤ ℤ)
    let g₀ := ConcreteCategory.hom (X := ModuleCat.of ℤ ℤ)
      (ιNormalizedTwistedCubicalHomology₀ L false) (1 : ℤ)
    let g₁ := ConcreteCategory.hom (X := ModuleCat.of ℤ ℤ)
      (ιNormalizedTwistedCubicalHomology₀ L true) (1 : ℤ)
    edgeRel_piZero_hZero_equiv ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) g₀ =
        Finsupp.single (toCombPiZero (singularCubicalSet (TopCat.of Bool))
          (ContinuousMap.const (UnitCube 0) false)) (1 : ℤ) ∧
      edgeRel_piZero_hZero_equiv ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) g₁ =
        Finsupp.single (toCombPiZero (singularCubicalSet (TopCat.of Bool))
          (ContinuousMap.const (UnitCube 0) true)) (1 : ℤ) ∧
      edgeRel_piZero_hZero_equiv ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) g₀ ≠
        edgeRel_piZero_hZero_equiv ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) g₁ ∧
      g₀ ≠ g₁ := by
  intro L g₀ g₁
  have e₀ := edgeRel_piZero_hZero_equiv_ι ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) false 1
  have e₁ := edgeRel_piZero_hZero_equiv_ι ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) true 1
  have hne : edgeRel_piZero_hZero_equiv ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) g₀ ≠
      edgeRel_piZero_hZero_equiv ℤ (TopCat.of Bool) (ModuleCat.of ℤ ℤ) g₁ := by
    rw [e₀, e₁]
    exact fun heq ↦ toCombPiZero_singularCubicalSet_bool_false_ne_true
      ((Finsupp.single_left_inj (one_ne_zero : (1 : ℤ) ≠ 0)).mp heq)
  exact ⟨e₀, e₁, hne, fun hg ↦ hne (congrArg _ hg)⟩

/-- Non-vacuity witness on `TopCat.of PUnit` over `ℤ` for `twistedCubicalChain_trivialCoeff_iso`
and `normalizedTwistedCubicalChainTrivialEquiv`. -/
theorem twistedCubicalChain_trivialCoeff_iso_pUnit_witness :
    let c₀ : SingularCube (TopCat.of PUnit.{1}) 0 := ContinuousMap.const _ PUnit.unit
    let L := (constantFunctor (R := ℤ) (TopCat.of PUnit.{1})).obj (ModuleCat.of ℤ ℤ)
    twistedCubicalChain_trivialCoeff_iso ℤ (TopCat.of PUnit.{1}) 0
          (DFunLike.coe (F := ℤ →ₗ[ℤ] _) (α := ℤ) (TwistedCubicalChain.ofCube L c₀) (1 : ℤ)) =
        Finsupp.single c₀ (1 : ℤ) ∧
      Finsupp.single c₀ (1 : ℤ) ≠ 0 ∧
      normalizedTwistedCubicalChainTrivialEquiv ℤ (TopCat.of PUnit.{1}) 0
          (DFunLike.coe (F := ℤ →ₗ[ℤ] _) (α := ℤ)
            (NormalizedTwistedCubicalChain.ofCube L c₀) (1 : ℤ)) =
        NormalizedCubicalChain.ofCube (TopCat.of PUnit.{1}) ℤ c₀ ∧
      NormalizedCubicalChain.ofCube (TopCat.of PUnit.{1}) ℤ c₀ ≠ 0 := by
  intro c₀ L
  refine ⟨twistedCubicalChain_trivialCoeff_iso_ofCube ℤ (TopCat.of PUnit.{1}) c₀ 1,
    Finsupp.single_ne_zero.mpr one_ne_zero,
    (normalizedTwistedCubicalChain_trivialCoeff_equiv_ofCube
      ℤ (TopCat.of PUnit.{1}) c₀ 1).trans (one_smul _ _), ?_⟩
  rw [NormalizedCubicalChain.ofCube_def, ne_eq, Submodule.Quotient.mk_eq_zero,
    CubicalChain.degenerate_zero]
  exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- Non-vacuity witness on `TopCat.of PUnit` over `ℤ` for `normalizedTwistedCubical_homologyIso` in
degree `0`. -/
theorem normalizedTwistedCubical_homologyIso_pUnit_zero_witness :
    let L := (constantFunctor (R := ℤ) (TopCat.of PUnit.{1})).obj (ModuleCat.of ℤ ℤ)
    let x₀ := ConcreteCategory.hom (X := ModuleCat.of ℤ ℤ)
      (ιNormalizedTwistedCubicalHomology₀ L PUnit.unit) (1 : ℤ)
    (normalizedTwistedCubical_homologyIso L 0).hom x₀ =
        ConcreteCategory.hom (X := ModuleCat.of ℤ ℤ) (ιTwistedHomology₀ L PUnit.unit) (1 : ℤ) ∧
      x₀ ≠ 0 ∧
      ConcreteCategory.hom (X := ModuleCat.of ℤ ℤ) (ιTwistedHomology₀ L PUnit.unit) (1 : ℤ) ≠ 0 ∧
      Nonempty (L.normalizedTwistedCubicalChainComplex.homology 0 ≅ ModuleCat.of ℤ ℤ) := by
  intro L x₀
  have him : (normalizedTwistedCubical_homologyIso L 0).hom x₀ =
      ConcreteCategory.hom (X := ModuleCat.of ℤ ℤ) (ιTwistedHomology₀ L PUnit.unit) (1 : ℤ) :=
    ConcreteCategory.congr_hom
      (ιNormalizedTwistedCubicalHomology₀_comp_homologyIso_zero_hom L PUnit.unit) (1 : ℤ)
  have hx₀ : x₀ ≠ 0 := by
    intro hx
    have h1 := edgeRel_piZero_hZero_equiv_ι ℤ (TopCat.of PUnit.{1}) (ModuleCat.of ℤ ℤ)
      PUnit.unit (1 : ℤ)
    change edgeRel_piZero_hZero_equiv ℤ (TopCat.of PUnit.{1}) (ModuleCat.of ℤ ℤ) x₀ = _ at h1
    rw [hx, map_zero] at h1
    exact (Finsupp.single_ne_zero.mpr (one_ne_zero : (1 : ℤ) ≠ 0)) h1.symm
  have hy₀ : ConcreteCategory.hom (X := ModuleCat.of ℤ ℤ)
      (ιTwistedHomology₀ L PUnit.unit) (1 : ℤ) ≠ 0 := by
    intro hy; rw [← him] at hy
    have hinv := congrArg (normalizedTwistedCubical_homologyIso L 0).inv hy
    rw [← CategoryTheory.ConcreteCategory.comp_apply, Iso.hom_inv_id, CategoryTheory.id_apply,
      map_zero] at hinv
    exact hx₀ hinv
  exact ⟨him, hx₀, hy₀, edgeRel_piZero_hZero_iso_pathConnected_trivial ℤ (TopCat.of PUnit.{1})
    PUnit.unit⟩

/-- Positive-degree vanishing witness on `TopCat.of PUnit` over `ℤ`. -/
theorem normalizedTwistedCubical_homologyIso_pUnit_succ_isZero (n : ℕ) :
    Limits.IsZero
      (((constantFunctor (R := ℤ) (TopCat.of PUnit.{1})).obj
        (ModuleCat.of ℤ ℤ)).normalizedTwistedCubicalChainComplex.homology (n + 1)) :=
  Limits.IsZero.of_iso
    (isZero_singularHomologyFunctor_of_contractibleSpace (R := ModuleCat.of ℤ ℤ)
      (TopCat.of PUnit.{1}) (Nat.succ_ne_zero n))
    (normalizedTwistedCubicalConstantSingularHomologyIso ℤ (TopCat.of PUnit.{1})
      (ModuleCat.of ℤ ℤ) (n + 1))

end Witnesses

end AlgebraicTopology.CubicalKanChainInterop

end
