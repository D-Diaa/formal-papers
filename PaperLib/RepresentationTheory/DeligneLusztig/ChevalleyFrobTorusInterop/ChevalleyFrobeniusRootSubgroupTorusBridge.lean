module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Scheme
public import TauCeti.Algebra.CharP.Frobenius.Fixed
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Borel
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.SimplyConnected
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Frobenius
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom

import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Center
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Gauss
import TauCeti.Algebra.AlgebraicGroup.Chevalley.OrderedProduct
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Comparison
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Generation
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Borel
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Root
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Generation
import TauCeti.Algebra.AlgebraicGroup.Chevalley.HomExt
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Frobenius
import TauCeti.Algebra.AlgebraicGroup.Frobenius.Points
import TauCeti.Algebra.AlgebraicGroup.Frobenius.FixedPoints
import TauCeti.Algebra.AlgebraicGroup.Frobenius.GeneralLinear
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Frobenius
import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Quotient
import TauCeti.Algebra.CharP.ArtinSchreier
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Algebra.CharP.Two
import TauCeti.Algebra.CharP.Invertible
import TauCeti.Algebra.CharP.Unipotent
import TauCeti.Algebra.CharP.Frobenius.Nilpotent
import TauCeti.Algebra.Group.End
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Algebra.Group.Subgroup.Normalizer
import TauCeti.Algebra.Algebra.Hom
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Finite.PowAddSelf
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.FieldTheory.Finite.Basic

/-!
# Chevalley Frobenius, Root-Subgroup, and Torus Bridge

This module establishes the scheme-theoretic and point-level Frobenius bridge between a
`TauCeti.DynkinType.ChevalleyDatum`, its all-root subgroup morphisms, its split torus, and the
centralizer kernel of the root-to-toral parametrization, proved entirely under standard Lean
axioms.

## Main results

* **Root-toral & scheme-point equivariance**: `chevalleyFrobenius_rootToral_intertwine_simp`,
  `chevalleyFrobenius_torus_comp_powEnd`, scheme-valued equivariance for `D.rootSubgroup γ`,
  `chevalleyRootSubgroupToToral`, `D.torus`, `AdditiveGroup.frobeniusHom`, `SplitTorus.powEnd`,
  and `powRingHom`, and simple-root scheme extensionality
  (`chevalleyFrobenius_rootSubgroup_scheme_hom_ext`).
* **Frobenius fixed subgroups**: `chevalleyFrobeniusFixedSubgroup`, iterated fixed-locus,
  entrywise, and quotient-point (`iterateFrobeniusPoints`) characterizations, exact identification
  with `frobeniusFixedSubring A p k`-points, divisibility/gcd laws, and root-torus closure.
* **Chevalley structural compatibility**: coroots, Steinberg Weyl elements,
  `simpleReflectionTorusParameter`, `borelSubgroup`, `weylSubgroup`, and Gauss factorization.
* **Lang–Steinberg & Artin–Schreier**: cocycle coset equivalence, Artin–Schreier root formulas
  (including invertible-`2` cocycle rigidity), and torus Lang–Steinberg surjectivity via
  `D.isCharacterMap_frobenius`.
* **Root-to-toral character kernel & witnesses**: `chevalleyRootToToral_characterKernel_exact`,
  `t.scChevalleyDatum ht` specialization, scheme commutation detection, Frobenius stability, and
  non-degenerate positive/negative witnesses.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv Multiplicative

namespace RepresentationTheory.ChevalleyAffineWeylInterop

open TauCeti TauCeti.DynkinType TauCeti.UniversalEnvelopingAlgebra

noncomputable section

universe u v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ## Section 1: Root-Toral Intertwining and Scheme-Point Equivariance -/

private theorem chevalleyFrobenius_rootToral_mulEquiv_aux
    (A : Type v) [CommRing A] (γ : Fin t.numRoots)
    (q : HopfAlgebra.points (R := ℤ) (H := AdditiveGroup.coordinateHopfAlgebra ℤ)
      (CommAlgCat.of ℤ A)) :
    (D.pointsPresentation A).mulEquiv
        ((CommHopfAlgCat.Hom.mapPointsFunctor
          (chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice
            D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
            D.basis D.coordinateWeight γ)).app (CommAlgCat.of ℤ A) q) =
      D.rootSubgroupPoints γ A (AdditiveGroup.gaPointsMulEquiv q) := by
  apply Subtype.ext
  have hcoe := GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply
    (A := CommAlgCat.of ℤ A) (D.pointsPresentation A)
    ((CommHopfAlgCat.Hom.mapPointsFunctor
      (chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
        D.basis D.coordinateWeight γ)).app (CommAlgCat.of ℤ A) q)
  have hmp := (CommHopfAlgCat.mapPointsFunctor_eq_quotientPointsHom_of_mkQuotient_comp _
    (chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
      D.basis D.coordinateWeight γ)
    _ (mkQuotient_comp_chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
      D.basis D.coordinateWeight γ)
    (CommAlgCat.of ℤ A) q).symm
  rw [hcoe, hmp, D.coe_rootSubgroupPoints,
    ← kostantRootSubgroupMatrix_eq_matrix_chevalleyRootSubgroup D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator D.basis γ A q]
  have hmap := CommHopfAlgCat.Hom.mapPointsFunctor_app_apply
    (kostantRootSubgroupCoordinateMap (t.chevalleySystem ht) (t.lieBasis ht).h
      D.representation D.lattice
      (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
        D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
      γ (isNilpotent_apply_ι_chevalleySystem D.representation
        D.isNilpotent_representation_rootGenerator γ) D.basis)
    (CommAlgCat.of ℤ A) q
  exact (congrArg (GeneralLinear.pointsMulEquiv D.dim) hmap).trans
    ((GeneralLinear.pointsMulEquiv_apply D.dim _).trans
      (pointsMulEquiv_kostantRootSubgroupCoordinateMap (t.chevalleySystem ht) (t.lieBasis ht).h
        D.representation D.lattice _ γ _ D.basis A q))

/-- Intertwining `D.frobenius` with the integral points presentation and the factored all-root
coordinate morphism. -/
theorem chevalleyFrobenius_rootToral_intertwine_simp
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots)
    (q : HopfAlgebra.points (R := ℤ) (H := AdditiveGroup.coordinateHopfAlgebra ℤ)
      (CommAlgCat.of ℤ A)) :
    D.frobenius p k A
        ((D.pointsPresentation A).mulEquiv
          ((CommHopfAlgCat.Hom.mapPointsFunctor
            (chevalleyRootSubgroupToralCoordinateMap D.representation D.lattice
              D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
              D.basis D.coordinateWeight γ)).app (CommAlgCat.of ℤ A) q)) =
      D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd
          (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv q) ^ p ^ k)) := by
  rw [chevalleyFrobenius_rootToral_mulEquiv_aux]
  simpa only [_root_.ofAdd_toAdd] using
    D.frobenius_rootSubgroupPoints p k A γ (Multiplicative.toAdd (AdditiveGroup.gaPointsMulEquiv q))

/-- Precomposing a scheme-valued `𝔾ₐ`-point by the iterated Frobenius of `A` raises its additive
parameter to the `p ^ k`-th power. -/
theorem chevalleyFrobenius_schemePointsMulEquiv_additive_iterateFrobenius
    (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p]
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    AdditiveGroup.schemePointsMulEquiv A
        ((Spec.map (CommRingCat.ofHom (iterateFrobenius A p k).toIntAlgHom.toRingHom)).asOver
            (Spec (CommRingCat.of ℤ)) ≫ q) =
      Multiplicative.ofAdd
        (Multiplicative.toAdd (AdditiveGroup.schemePointsMulEquiv A q) ^ p ^ k) := by
  simpa only [RingHom.toIntAlgHom_apply, iterateFrobenius_def] using
    AdditiveGroup.schemePointsMulEquiv_mapValue (R := ℤ) A (iterateFrobenius A p k).toIntAlgHom q

/-- Scheme-valued point equivariance for `D.rootSubgroup γ`. -/
theorem chevalleyFrobenius_schemePointsMulEquiv_rootSubgroup
    (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots)
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    GeneralLinear.schemePointsMulEquiv D.dim A
        ((Spec.map (CommRingCat.ofHom (iterateFrobenius A p k).toIntAlgHom.toRingHom)).asOver
            (Spec (CommRingCat.of ℤ)) ≫
          q ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom) =
      (D.frobenius p k A (D.rootSubgroupPoints γ A (AdditiveGroup.schemePointsMulEquiv A q)) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) := by
  rw [← Category.assoc, D.schemePointsMulEquiv_rootSubgroup,
    ← AdditiveGroup.schemePointsMulEquiv_apply,
    chevalleyFrobenius_schemePointsMulEquiv_additive_iterateFrobenius]
  simpa only [_root_.ofAdd_toAdd] using
    congrArg (fun x : D.points A => (x : Matrix.GeneralLinearGroup (Fin D.dim) A))
      (D.frobenius_rootSubgroupPoints p k A γ
        (Multiplicative.toAdd (AdditiveGroup.schemePointsMulEquiv A q))).symm

/-- Scheme-valued point equivariance for `D.rootSubgroup γ` expressed via parameter powering. -/
theorem chevalleyFrobenius_schemePointsMulEquiv_rootSubgroup_pow
    (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots)
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    GeneralLinear.schemePointsMulEquiv D.dim A
        ((Spec.map (CommRingCat.ofHom (iterateFrobenius A p k).toIntAlgHom.toRingHom)).asOver
            (Spec (CommRingCat.of ℤ)) ≫
          q ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom) =
      (D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd
          (Multiplicative.toAdd (AdditiveGroup.schemePointsMulEquiv A q) ^ p ^ k)) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) := by
  rw [chevalleyFrobenius_schemePointsMulEquiv_rootSubgroup]
  simpa only [_root_.ofAdd_toAdd] using
    congrArg (fun x : D.points A => (x : Matrix.GeneralLinearGroup (Fin D.dim) A))
      (D.frobenius_rootSubgroupPoints p k A γ
        (Multiplicative.toAdd (AdditiveGroup.schemePointsMulEquiv A q)))

/-- Scheme-valued point equivariance for `chevalleyRootSubgroupToToral`. -/
theorem chevalleyFrobenius_schemePointsMulEquiv_chevalleyRootSubgroupToToral
    {V : Type} [AddCommGroup V] [Module ℚ V]
    (ρ : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ V)
    (M : AddSubgroup V)
    (hM : ∀ u ∈ UniversalEnvelopingAlgebra.kostantForm
      (t.lieBasis ht).rootGenerator (t.lieBasis ht).h, ∀ v ∈ M, ρ u v ∈ M)
    (hnil : ∀ i, IsNilpotent
      (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator i))))
    {n : ℕ} (b : Module.Basis (Fin n) ℤ M) (χ : Fin n → Fin t.rank → ℤ)
    (γ : Fin t.numRoots) (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p]
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    GeneralLinear.schemePointsMulEquiv n A
        ((Spec.map (CommRingCat.ofHom (iterateFrobenius A p k).toIntAlgHom.toRingHom)).asOver
            (Spec (CommRingCat.of ℤ)) ≫
          q ≫ (chevalleyRootSubgroupToToral ρ M hM hnil b χ γ).hom.hom ≫
            (kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
              ρ M hM hnil b χ).hom.hom) =
      Matrix.GeneralLinearGroup.map (iterateFrobenius A p k)
        (GeneralLinear.schemePointsMulEquiv n A
          (q ≫ (chevalleyRootSubgroupToToral ρ M hM hnil b χ γ).hom.hom ≫
            (kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
              ρ M hM hnil b χ).hom.hom)) := by
  have hmap := GeneralLinear.schemePointsMulEquiv_mapValue (R := ℤ) n A
    (iterateFrobenius A p k).toIntAlgHom
    (q ≫ (chevalleyRootSubgroupToToral ρ M hM hnil b χ γ).hom.hom ≫
      (kostantToralGroupSchemeι (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        ρ M hM hnil b χ).hom.hom)
  rw [hmap]; rfl

/-- The simply connected root subgroup `(t.scChevalleyDatum ht).rootSubgroup γ` is a closed
immersion commuting with Frobenius on scheme-valued points. -/
theorem chevalleyFrobenius_scRootSubgroup_closedImmersion_equivariance
    (t : DynkinType) (ht : t.Valid) (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p]
    (γ : Fin t.numRoots)
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    IsClosedImmersion ((t.scChevalleyDatum ht).rootSubgroup γ).hom.hom.left ∧
      GeneralLinear.schemePointsMulEquiv (t.scChevalleyDatum ht).dim A
          ((Spec.map (CommRingCat.ofHom (iterateFrobenius A p k).toIntAlgHom.toRingHom)).asOver
              (Spec (CommRingCat.of ℤ)) ≫
            q ≫ ((t.scChevalleyDatum ht).rootSubgroup γ).hom.hom ≫
              (t.scChevalleyDatum ht).groupSchemeι.hom.hom) =
        ((t.scChevalleyDatum ht).frobenius p k A
          ((t.scChevalleyDatum ht).rootSubgroupPoints γ A (AdditiveGroup.schemePointsMulEquiv A q))
            :
          Matrix.GeneralLinearGroup (Fin (t.scChevalleyDatum ht).dim) A) :=
  ⟨t.isClosedImmersion_rootSubgroup_scChevalleyDatum ht γ,
    chevalleyFrobenius_schemePointsMulEquiv_rootSubgroup (t.scChevalleyDatum ht) p k A γ q⟩

/-- Scheme-valued point equivariance for `D.torus` and `SplitTorus.powEnd`. -/
theorem chevalleyFrobenius_torus_comp_powEnd
    (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p]
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (SplitTorus.groupScheme ℤ (Fin t.rank)).X) :
    ((Spec.map (CommRingCat.ofHom (iterateFrobenius A p k).toIntAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of ℤ))) ≫ q ≫ D.torus.hom.hom =
      q ≫ (SplitTorus.powEnd ℤ (Fin t.rank) ((p ^ k : ℕ) : ℤ)).hom.hom ≫ D.torus.hom.hom := by
  rw [← Category.assoc, SplitTorus.mapValue_iterateFrobenius_eq_comp_powEnd p k q, Category.assoc]

/-- Scheme-valued point equivariance for `D.torus` and `SplitTorus.powEnd` inside `GLₙ(A)`. -/
theorem chevalleyFrobenius_schemePointsMulEquiv_torus_powEnd
    (p k : ℕ) (A : Type) [CommRing A] [ExpChar A p]
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (SplitTorus.groupScheme ℤ (Fin t.rank)).X) :
    GeneralLinear.schemePointsMulEquiv D.dim A
        (q ≫ (SplitTorus.powEnd ℤ (Fin t.rank) ((p ^ k : ℕ) : ℤ)).hom.hom ≫
          D.torus.hom.hom ≫ D.groupSchemeι.hom.hom) =
      (D.frobenius p k A (D.torusPoints A (SplitTorus.schemePointsMulEquiv (R := ℤ) (A := A) q)) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) := by
  have hι : D.torus.hom.hom ≫ D.groupSchemeι.hom.hom =
      (GeneralLinear.weightTorus (R := ℤ) D.coordinateWeight).hom.hom :=
    congrArg (fun f => f.hom.hom) D.torus_comp_groupSchemeι
  rw [hι, ← Category.assoc, GeneralLinear.schemePointsMulEquiv_weightTorus]
  apply Units.ext; ext i j
  rw [D.coe_frobenius, D.coe_torusPoints, kostantTorusMatrix_apply,
    Matrix.GeneralLinearGroup.map_apply, diagGL_apply, diagGL_apply]
  split_ifs with hij
  · subst hij
    simp only [SplitTorus.schemePointsMulEquiv_powEnd, iterateFrobenius_def, torusCharacter_def]
    rw [← Units.val_pow_eq_pow_val]; congr 1; rw [← Finset.prod_pow]; congr 1; ext r
    rw [← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  · simp

/-- Evaluating `AdditiveGroup.frobeniusHom R p` applies `powRingHom A p hA` on parameters. -/
theorem chevalleyFrobenius_additiveGroup_frobeniusHom_powRingHom_eval
    {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [ExpChar R p]
    (A : Type u) [CommRing A] [Algebra R A] (hA : (p : A) = 0)
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (AdditiveGroup.groupScheme R).X) :
    AdditiveGroup.schemePointsMulEquiv A (q ≫ (AdditiveGroup.frobeniusHom R p).hom.hom) =
      Multiplicative.ofAdd
        (powRingHom A p hA (Multiplicative.toAdd (AdditiveGroup.schemePointsMulEquiv A q))) := by
  rw [powRingHom_apply, ← AdditiveGroup.toAdd_schemePointsMulEquiv_comp_frobeniusHom,
    _root_.ofAdd_toAdd]

/-- Any `R`-algebra endomorphism `φ` acting as `powRingHom A p hA` matches
`AdditiveGroup.frobeniusHom R p` on scheme-valued points. -/
theorem chevalleyFrobenius_additiveGroup_frobeniusHom_powRingHom
    {R : Type u} [CommRing R] (p : ℕ) [Fact p.Prime] [ExpChar R p]
    (A : Type u) [CommRing A] [Algebra R A] (hA : (p : A) = 0)
    (φ : A →ₐ[R] A) (hφ : φ.toRingHom = powRingHom A p hA)
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of R)) ⟶
      (AdditiveGroup.groupScheme R).X) :
    (Spec.map (CommRingCat.ofHom φ.toRingHom)).asOver (Spec (CommRingCat.of R)) ≫ q =
      q ≫ (AdditiveGroup.frobeniusHom R p).hom.hom := by
  apply EquivLike.injective (AdditiveGroup.schemePointsMulEquiv (R := R) A)
  rw [AdditiveGroup.schemePointsMulEquiv_mapValue A φ q,
    chevalleyFrobenius_additiveGroup_frobeniusHom_powRingHom_eval p A hA q]
  congr 1; exact congrFun (congrArg DFunLike.coe hφ) _

/-- Scheme-valued point equivariance for `D.rootSubgroup γ` along `powRingHom A p hA`. -/
theorem chevalleyFrobenius_rootSubgroup_powRingHom
    (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [ExpChar A p] (hA : (p : A) = 0)
    (γ : Fin t.numRoots)
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X) :
    GeneralLinear.schemePointsMulEquiv D.dim A
        ((Spec.map (CommRingCat.ofHom (powRingHom A p hA).toIntAlgHom.toRingHom)).asOver
            (Spec (CommRingCat.of ℤ)) ≫
          q ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom) =
      (D.frobenius p 1 A (D.rootSubgroupPoints γ A (AdditiveGroup.schemePointsMulEquiv A q)) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) := by
  have h1 := GeneralLinear.schemePointsMulEquiv_mapValue (R := ℤ) D.dim A
    (powRingHom A p hA).toIntAlgHom (q ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom)
  have h2 := GeneralLinear.schemePointsMulEquiv_mapValue (R := ℤ) D.dim A
    (iterateFrobenius A p 1).toIntAlgHom (q ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom)
  have hring : (powRingHom A p hA).toIntAlgHom.toRingHom =
      (iterateFrobenius A p 1).toIntAlgHom.toRingHom := by
    ext x; simp [powRingHom_apply, frobenius_def]
  rw [h1, hring, ← h2]; exact chevalleyFrobenius_schemePointsMulEquiv_rootSubgroup D p 1 A γ q

/-- Scheme-valued point equivariance for `D.torus` and `SplitTorus.powEnd` along `powRingHom`. -/
theorem chevalleyFrobenius_torus_powRingHom
    (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [ExpChar A p] (hA : (p : A) = 0)
    (q : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (SplitTorus.groupScheme ℤ (Fin t.rank)).X) :
    ((Spec.map (CommRingCat.ofHom (powRingHom A p hA).toIntAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of ℤ))) ≫ q ≫ D.torus.hom.hom =
      q ≫ (SplitTorus.powEnd ℤ (Fin t.rank) (p : ℤ)).hom.hom ≫ D.torus.hom.hom := by
  have hspec : (Spec.map (CommRingCat.ofHom
        (powRingHom A p hA).toIntAlgHom.toRingHom)).asOver (Spec (CommRingCat.of ℤ)) =
      (Spec.map (CommRingCat.ofHom (frobenius A p).toIntAlgHom.toRingHom)).asOver
        (Spec (CommRingCat.of ℤ)) := by
    apply Over.OverMorphism.ext; simp only [OverClass.asOverHom_left]
    congr 2; ext x; simp [powRingHom_apply, frobenius_def]
  rw [hspec, ← Category.assoc, SplitTorus.mapValue_frobenius_eq_comp_powEnd p q, Category.assoc]

/-- Along a ring surjection with nilpotent kernel `ker f ^ N = 0` split by `s`, `D.frobenius p n`
factors through `S`-points whenever `N ≤ p ^ n`. -/
theorem chevalleyFrobenius_eq_comp_of_ker_pow_eq_zero
    (p n : ℕ) {R : Type u} {S : Type v} [CommRing R] [CommRing S] [ExpChar R p] [ExpChar S p]
    (f : R →+* S) (s : S →+* R) (hs : f.comp s = RingHom.id S)
    {N : ℕ} (hN : RingHom.ker f ^ N = 0) (hn : N ≤ p ^ n) :
    D.frobenius p n R =
      ((D.pointsPresentation S).map (D.pointsPresentation R) s).comp
        ((D.frobenius p n S).comp
          ((D.pointsPresentation R).map (D.pointsPresentation S) f)) := by
  rw [D.frobenius_def, D.frobenius_def,
    RingHom.iterateFrobenius_eq_of_ker_pow_eq_zero p f s hs hN hn,
    ← GeneralLinear.IntegralPointsPresentation.map_comp,
    ← GeneralLinear.IntegralPointsPresentation.map_comp]

/-- Any two morphisms out of `D.groupScheme` to an affine group scheme over `ℤ` agreeing on all
simple and negative-simple root subgroups agree on every `D.rootSubgroup γ`, `D.torus`, and
globally on `D.groupScheme`. -/
theorem chevalleyFrobenius_rootSubgroup_scheme_hom_ext
    {Y : _root_.CommHopfAlgCat.{0} ℤ}
    (f g : D.groupScheme ⟶ (hopfSpec (CommRingCat.of ℤ)).obj (Opposite.op Y))
    (hpos : ∀ i, D.rootSubgroup (t.simpleIndex ht i) ≫ f =
      D.rootSubgroup (t.simpleIndex ht i) ≫ g)
    (hneg : ∀ i, D.rootSubgroup ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) ≫ f =
      D.rootSubgroup ((t.simplyConnectedRootDatum ht).reflectionPerm
        (t.simpleIndex ht i) (t.simpleIndex ht i)) ≫ g) :
    (∀ γ, D.rootSubgroup γ ≫ f = D.rootSubgroup γ ≫ g) ∧ D.torus ≫ f = D.torus ≫ g ∧ f = g := by
  have hfg := D.groupScheme_hom_ext_of_simpleRoot f g hpos hneg
  exact ⟨fun γ => congrArg (D.rootSubgroup γ ≫ ·) hfg, congrArg (D.torus ≫ ·) hfg, hfg⟩

/-! ## Section 2: Frobenius Fixed Subgroup and Fixed-Subring Identification -/

/-- The subgroup of `D.points A` fixed by `D.frobenius p k A`. -/
def chevalleyFrobeniusFixedSubgroup (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    Subgroup (D.points A) :=
  (D.frobenius p k A).eqLocus (MonoidHom.id (D.points A))

/-- Definitional unfolding of `chevalleyFrobeniusFixedSubgroup` as an equalizer locus. -/
theorem chevalleyFrobeniusFixedSubgroup_def (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    chevalleyFrobeniusFixedSubgroup D p k A =
      (D.frobenius p k A).eqLocus (MonoidHom.id (D.points A)) := by rfl

/-- Membership in `chevalleyFrobeniusFixedSubgroup` is `D.frobenius p k A g = g`. -/
@[simp, grind =]
theorem mem_chevalleyFrobeniusFixedSubgroup_iff
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (g : D.points A) :
    g ∈ chevalleyFrobeniusFixedSubgroup D p k A ↔ D.frobenius p k A g = g := by
  rw [chevalleyFrobeniusFixedSubgroup_def]; exact MonoidHom.mem_eqLocus

/-- The zeroth Frobenius fixes every point of `D.points A`. -/
@[simp]
theorem chevalleyFrobeniusFixedSubgroup_zero (p : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    chevalleyFrobeniusFixedSubgroup D p 0 A = ⊤ := by ext g; simp

/-- The fixed locus of the `m`-th power of `D.frobenius p k A` is
`chevalleyFrobeniusFixedSubgroup D p (k * m) A`. -/
theorem chevalleyFrobenius_iterated_fixedPoints_subgrp
    (p k m : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    ((show _root_.Monoid.End (D.points A) from D.frobenius p k A) ^ m).eqLocus
        (MonoidHom.id (D.points A)) =
      chevalleyFrobeniusFixedSubgroup D p (k * m) A := by
  rw [TauCeti.Monoid.End.pow_eq_of_add_eq_comp (fun n => D.frobenius p n A)
    (D.frobenius_zero p A) (fun a b => D.frobenius_add p a A b) k m,
    chevalleyFrobeniusFixedSubgroup_def]

/-- Entrywise characterization: `g ∈ chevalleyFrobeniusFixedSubgroup D p k A` iff every matrix
entry lies in `frobeniusFixedSubring A p k`. -/
theorem mem_chevalleyFrobeniusFixedSubgroup_iff_entries
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (g : D.points A) :
    g ∈ chevalleyFrobeniusFixedSubgroup D p k A ↔
      ∀ i j : Fin D.dim,
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) i j ∈
          frobeniusFixedSubring A p k := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff, ← SetLike.coe_eq_coe, D.coe_frobenius,
    Matrix.GeneralLinearGroup.map_iterateFrobenius_eq_self_iff]

/-- Quotient-point Frobenius action and fixed-subgroup characterization via
`Bialgebra.iterateFrobeniusPoints`. -/
theorem chevalleyFrobenius_quotientPoints_iterateFrobeniusPoints_eq_self_iff
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (q : HopfAlgebra.points (R := ℤ) (H := CommHopfAlgCat.quotient
      (GeneralLinear.coordinateHopfAlgebra ℤ D.dim)
      (UniversalEnvelopingAlgebra.kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator
        (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
        D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight))
      (CommAlgCat.of ℤ A)) :
    (D.frobenius p k A ((D.pointsPresentation A).mulEquiv q) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) =
      GeneralLinear.pointsMulEquiv D.dim (WithConv.toConv
        ((iterateFrobenius A p k).toIntAlgHom.comp
          (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) _
            (CommAlgCat.of ℤ A) q).ofConv)) ∧
    (((D.pointsPresentation A).mulEquiv q : D.points A) ∈
        chevalleyFrobeniusFixedSubgroup D p k A ↔
      ∀ h : GeneralLinear.coordinateHopfAlgebra ℤ D.dim,
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) _
          (CommAlgCat.of ℤ A) q).ofConv h ^ p ^ k =
          (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) _
            (CommAlgCat.of ℤ A) q).ofConv h) := by
  let I := UniversalEnvelopingAlgebra.kostantToralDefiningIdeal (t.lieBasis ht).rootGenerator
    (t.lieBasis ht).h D.representation D.lattice D.representation_mem_lattice
    D.isNilpotent_representation_rootGenerator D.basis D.coordinateWeight
  let qp := CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra ℤ D.dim) I
    (CommAlgCat.of ℤ A) q
  have hcoe : (D.frobenius p k A ((D.pointsPresentation A).mulEquiv q) :
        Matrix.GeneralLinearGroup (Fin D.dim) A) =
      GeneralLinear.pointsMulEquiv D.dim (Bialgebra.iterateFrobeniusPoints p k qp) := by
    rw [D.coe_frobenius, GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply,
      ← GeneralLinear.pointsMulEquiv_iterateFrobeniusPoints]
  refine ⟨?_, ?_⟩
  · rw [hcoe, Bialgebra.iterateFrobeniusPoints_apply]
  · rw [mem_chevalleyFrobeniusFixedSubgroup_iff, ← SetLike.coe_eq_coe, hcoe,
      GeneralLinear.IntegralPointsPresentation.coe_mulEquiv_apply,
      (GeneralLinear.pointsMulEquiv (R := ℤ) (A := A) D.dim).injective.eq_iff,
      Bialgebra.iterateFrobeniusPoints_eq_self_iff]

/-- Exact identification of `chevalleyFrobeniusFixedSubgroup` with the points valued in
`frobeniusFixedSubring A p k`. -/
theorem chevalleyFrobeniusFixedSubgroup_eq_range_fixedSubring
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    chevalleyFrobeniusFixedSubgroup D p k A =
      ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map (D.pointsPresentation A)
        (frobeniusFixedSubring A p k).subtype).range := by
  let I := UniversalEnvelopingAlgebra.kostantToralDefiningIdeal
    (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
    D.basis D.coordinateWeight
  let e := GeneralLinear.frobeniusFixedMulEquivOfCoeEq D.dim p k I A (D.frobenius p k A)
    (D.points_def A) (D.points_def ↥(frobeniusFixedSubring A p k)) (D.coe_frobenius p k A)
  ext g; constructor
  · intro hg
    refine ⟨e.symm ⟨g, hg⟩, Subtype.ext ?_⟩
    rw [GeneralLinear.IntegralPointsPresentation.coe_map]
    exact GeneralLinear.coe_frobeniusFixedMulEquivOfCoeEq_symm_apply D.dim p k I A
      (D.frobenius p k A) (D.points_def A) (D.points_def ↥(frobeniusFixedSubring A p k))
      (D.coe_frobenius p k A) ⟨g, hg⟩
  · rintro ⟨h, rfl⟩
    rw [mem_chevalleyFrobeniusFixedSubgroup_iff_entries]; intro i j
    rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply, Subring.coe_subtype]
    exact SetLike.coe_mem _

/-- Fixed subgroups grow along divisibility of the Frobenius exponent. -/
theorem chevalleyFrobeniusFixedSubgroup_le_of_dvd
    (p : ℕ) {m k : ℕ} (hmk : m ∣ k) (A : Type v) [CommRing A] [ExpChar A p] :
    chevalleyFrobeniusFixedSubgroup D p m A ≤ chevalleyFrobeniusFixedSubgroup D p k A := by
  obtain ⟨c, rfl⟩ := hmk; intro g hg
  rw [← chevalleyFrobenius_iterated_fixedPoints_subgrp D p m c A]
  exact fixedSubgroup_le_fixedSubgroup_pow (D.frobenius p m A) c hg

/-- Intersection of Frobenius-fixed subgroups at `m` and `n` equals the fixed subgroup at
`m.gcd n`. -/
@[simp]
theorem chevalleyFrobeniusFixedSubgroup_inf
    (p m n : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    chevalleyFrobeniusFixedSubgroup D p m A ⊓ chevalleyFrobeniusFixedSubgroup D p n A =
      chevalleyFrobeniusFixedSubgroup D p (m.gcd n) A := by
  ext g
  simp only [Subgroup.mem_inf, mem_chevalleyFrobeniusFixedSubgroup_iff_entries]
  have hinf := frobeniusFixedSubring_inf (A := A) (p := p) m n
  refine ⟨fun ⟨hm, hn⟩ i j => hinf ▸ ⟨hm i j, hn i j⟩,
    fun h => ⟨fun i j => frobeniusFixedSubring_le_of_dvd (Nat.gcd_dvd_left m n) (h i j),
      fun i j => frobeniusFixedSubring_le_of_dvd (Nat.gcd_dvd_right m n) (h i j)⟩⟩

/-- Over a finite field `K` of cardinality `p ^ k` inside a field `A`, `K`-points land in
`chevalleyFrobeniusFixedSubgroup D p k A`. -/
theorem chevalleyFrobenius_finiteField_rationalPoints_le_fixedSubgroup
    (p k : ℕ) (K : Type u) (A : Type v) [Field K] [Field A] [Algebra K A]
    [ExpChar K p] [ExpChar A p] (hcard : Nat.card K = p ^ k) (g : D.points K) :
    ((D.pointsPresentation K).map (D.pointsPresentation A) (algebraMap K A)) g ∈
      chevalleyFrobeniusFixedSubgroup D p k A := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff_entries]; intro i j
  rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply, mem_frobeniusFixedSubring, ← map_pow]
  let _ : Finite K :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (expChar_ne_zero K p))
  let _ : Fintype K := Fintype.ofFinite K
  have hfc : Fintype.card K = p ^ k := by simpa [Nat.card_eq_fintype_card] using hcard
  congr 1; simpa only [hfc] using FiniteField.pow_card
    (((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) i j)

/-- Over a finite field `K` inside `A` with `Nat.card K = p ^ k`, membership in
`chevalleyFrobeniusFixedSubgroup D p k A` means matrix entries lie in `range (algebraMap K A)`. -/
theorem chevalleyFrobenius_finiteField_rationalPoints_iff
    (p k : ℕ) (K : Type u) (A : Type v) [Field K] [Field A] [Algebra K A]
    [ExpChar K p] [ExpChar A p] (hcard : Nat.card K = p ^ k) (g : D.points A) :
    g ∈ chevalleyFrobeniusFixedSubgroup D p k A ↔
      ∀ i j : Fin D.dim,
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) i j ∈
          Set.range (algebraMap K A) := by
  let _ : Finite K :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (expChar_ne_zero K p))
  let _ : Fintype K := Fintype.ofFinite K
  have hfc : Fintype.card K = p ^ k := by simpa [Nat.card_eq_fintype_card] using hcard
  simp only [mem_chevalleyFrobeniusFixedSubgroup_iff_entries, mem_frobeniusFixedSubring, ← hfc,
    TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]

/-- A root subgroup point `x_γ(u)` is fixed by Frobenius whenever `u ∈ frobeniusFixedSubring A p k`.
-/
theorem chevalleyFrobenius_rootSubgroupPoints_mem_fixedSubgroup_of_mem
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (γ : Fin t.numRoots) {u : A} (hu : u ∈ frobeniusFixedSubring A p k) :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd u) ∈
      chevalleyFrobeniusFixedSubgroup D p k A := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff, D.frobenius_rootSubgroupPoints,
    mem_frobeniusFixedSubring.mp hu]

/-- When `D.rootSubgroupPoints γ A` is injective, `x_γ(u)` is Frobenius-fixed iff
`u ∈ frobeniusFixedSubring A p k`. -/
theorem chevalleyFrobenius_rootSubgroupPoints_mem_fixedSubgroup_iff
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (γ : Fin t.numRoots) (hinj : Function.Injective (D.rootSubgroupPoints γ A)) (u : A) :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd u) ∈
        chevalleyFrobeniusFixedSubgroup D p k A ↔
      u ∈ frobeniusFixedSubring A p k := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff, D.frobenius_rootSubgroupPoints,
    mem_frobeniusFixedSubring]
  exact ⟨fun h => congrArg Multiplicative.toAdd (hinj h),
    fun h => congrArg (fun a => D.rootSubgroupPoints γ A (Multiplicative.ofAdd a)) h⟩

/-- An ordered product of positive root points of `t.scChevalleyDatum ht` is Frobenius-fixed iff
every parameter lies in `frobeniusFixedSubring A p k`. -/
theorem chevalleyFrobenius_sc_orderedProduct_mem_fixedSubgroup_iff
    (t : DynkinType) (ht : t.Valid) (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hpos : ∀ γ ∈ l, γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (u : Fin t.numRoots → A) :
    (l.map fun γ => (t.scChevalleyDatum ht).rootSubgroupPoints γ A
        (Multiplicative.ofAdd (u γ))).prod ∈
        chevalleyFrobeniusFixedSubgroup (t.scChevalleyDatum ht) p k A ↔
      ∀ γ ∈ l, u γ ∈ frobeniusFixedSubring A p k := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff, map_list_prod]
  simp only [List.map_map, Function.comp_def, ChevalleyDatum.frobenius_rootSubgroupPoints]
  constructor
  · intro h γ hγ; rw [mem_frobeniusFixedSubring]
    exact (list_prod_map_scChevalleyDatum_rootSubgroupPoints_inj t ht A hl hpos).mp h γ hγ
  · intro h; congr 1; apply List.map_congr_left; intro γ hγ
    rw [mem_frobeniusFixedSubring.mp (h γ hγ)]

/-- A torus point `D.torusPoints A s` is Frobenius-fixed iff every coordinate unit lies in
`frobeniusFixedSubring A p k`. -/
theorem chevalleyFrobenius_torusPoints_mem_fixedSubgroup_iff
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (s : Fin t.rank → Aˣ) :
    D.torusPoints A s ∈ chevalleyFrobeniusFixedSubgroup D p k A ↔
      ∀ i : Fin t.rank, (s i : A) ∈ frobeniusFixedSubring A p k := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff, D.frobenius_torusPoints,
    (D.torusPoints_injective A).eq_iff]
  simp only [funext_iff, Pi.pow_apply, Units.ext_iff, Units.val_pow_eq_pow_val,
    mem_frobeniusFixedSubring]

private noncomputable def chevalleyFrobenius_liftFixedUnits
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] {ι : Type*}
    (s : ι → Aˣ) (hs : ∀ i, (s i : A) ∈ frobeniusFixedSubring A p k) :
    ι → (frobeniusFixedSubring A p k)ˣ := fun i =>
  ⟨⟨(s i : A), hs i⟩,
   ⟨((s i)⁻¹ : Aˣ), by
     rw [mem_frobeniusFixedSubring]
     have h1 : (((s i)⁻¹ : Aˣ) ^ p ^ k : Aˣ) = (s i)⁻¹ := by
       rw [inv_pow]
       exact congrArg Inv.inv (Units.ext (by simpa using mem_frobeniusFixedSubring.mp (hs i)))
     simpa using congrArg Units.val h1⟩,
   Subtype.ext (s i).val_inv, Subtype.ext (s i).inv_val⟩

/-- The image of the `frobeniusFixedSubring`-points of the torus equals the Frobenius-fixed
points of `(D.torusPoints A).range`. -/
theorem chevalleyFrobenius_torus_fixed_eq_map_fixedSubring
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.torusPoints A).range ⊓ chevalleyFrobeniusFixedSubgroup D p k A =
      ((D.torusPoints ↥(frobeniusFixedSubring A p k)).range).map
        ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map
          (D.pointsPresentation A) (frobeniusFixedSubring A p k).subtype) := by
  ext g; constructor
  · rintro ⟨⟨s, rfl⟩, hg⟩
    let u := chevalleyFrobenius_liftFixedUnits p k A s
      ((chevalleyFrobenius_torusPoints_mem_fixedSubgroup_iff D p k A s).mp hg)
    refine ⟨D.torusPoints ↥(frobeniusFixedSubring A p k) u, ⟨u, rfl⟩, ?_⟩
    rw [D.map_torusPoints]; congr 1
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; rw [D.map_torusPoints]
    exact ⟨⟨_, rfl⟩, (chevalleyFrobenius_torusPoints_mem_fixedSubgroup_iff D p k A _).mpr
      fun i => SetLike.coe_mem _⟩

/-- Mapping `D.rootTorusSubgroup` over `frobeniusFixedSubring A p k` into `D.points A` lands
inside `D.rootTorusSubgroup A ⊓ chevalleyFrobeniusFixedSubgroup D p k A`. -/
theorem rootTorusSubgroup_fixedSubring_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.rootTorusSubgroup ↥(frobeniusFixedSubring A p k)).map
        ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map
          (D.pointsPresentation A) (frobeniusFixedSubring A p k).subtype) ≤
      D.rootTorusSubgroup A ⊓ chevalleyFrobeniusFixedSubgroup D p k A := by
  rw [Subgroup.map_le_iff_le_comap, D.rootTorusSubgroup_le_iff]
  refine ⟨fun γ u => ?_, fun s => ?_⟩
  · rw [Subgroup.mem_comap, ← _root_.ofAdd_toAdd u, D.map_rootSubgroupPoints]
    exact ⟨D.rootSubgroupPoints_mem_rootTorusSubgroup γ A _,
      chevalleyFrobenius_rootSubgroupPoints_mem_fixedSubgroup_of_mem D p k A γ
        (SetLike.coe_mem _)⟩
  · rw [Subgroup.mem_comap, D.map_torusPoints]
    exact ⟨D.torusPoints_mem_rootTorusSubgroup A _,
      (chevalleyFrobenius_torusPoints_mem_fixedSubgroup_iff D p k A _).mpr
        fun i => SetLike.coe_mem _⟩

/-- Exact closure description of the root-torus subgroup over `frobeniusFixedSubring A p k` mapped
into `D.points A`. -/
theorem rootTorusSubgroup_fixedSubring_map_eq_closure
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.rootTorusSubgroup ↥(frobeniusFixedSubring A p k)).map
        ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map
          (D.pointsPresentation A) (frobeniusFixedSubring A p k).subtype) =
      Subgroup.closure
        ((⋃ γ : Fin t.numRoots, D.rootSubgroupPoints γ A ''
            (Multiplicative.ofAdd '' (frobeniusFixedSubring A p k : Set A))) ∪
          (D.torusPoints A ''
            {s : Fin t.rank → Aˣ | ∀ i, (s i : A) ∈ frobeniusFixedSubring A p k})) := by
  rw [D.rootTorusSubgroup_def, MonoidHom.map_closure]; congr 1; ext g; constructor
  · rintro ⟨_, (hγ | ⟨s, rfl⟩), rfl⟩
    · obtain ⟨γ, u, rfl⟩ := Set.mem_iUnion.mp hγ
      rw [← _root_.ofAdd_toAdd u, D.map_rootSubgroupPoints]
      exact Or.inl (Set.mem_iUnion.mpr ⟨γ, _, ⟨_, (u.toAdd).2, rfl⟩, rfl⟩)
    · rw [D.map_torusPoints]; exact Or.inr ⟨_, fun i => SetLike.coe_mem _, rfl⟩
  · rintro (hg | ⟨s, hs, rfl⟩)
    · obtain ⟨γ, _, ⟨a, ha, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hg
      refine ⟨D.rootSubgroupPoints γ ↥(frobeniusFixedSubring A p k)
        (Multiplicative.ofAdd ⟨a, ha⟩), Or.inl (Set.mem_iUnion.mpr ⟨γ, _, rfl⟩), ?_⟩
      rw [D.map_rootSubgroupPoints]; rfl
    · let u := chevalleyFrobenius_liftFixedUnits p k A s hs
      refine ⟨D.torusPoints ↥(frobeniusFixedSubring A p k) u, Or.inr ⟨u, rfl⟩, ?_⟩
      rw [D.map_torusPoints]; congr 1

/-- `D.frobenius p k A` preserves `D.rootTorusSubgroup A`. -/
theorem chevalleyFrobenius_rootTorusSubgroup_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.rootTorusSubgroup A).map (D.frobenius p k A) ≤ D.rootTorusSubgroup A := by
  rw [Subgroup.map_le_iff_le_comap, D.rootTorusSubgroup_le_iff]
  refine ⟨fun γ u => ?_, fun s => ?_⟩
  · rw [Subgroup.mem_comap, ← _root_.ofAdd_toAdd u, D.frobenius_rootSubgroupPoints]
    exact D.rootSubgroupPoints_mem_rootTorusSubgroup γ A _
  · rw [Subgroup.mem_comap, D.frobenius_torusPoints]
    exact D.torusPoints_mem_rootTorusSubgroup A _

/-- Over a reduced ring, any torus point whose `p ^ k`-th power is `1` equals `1`. -/
theorem chevalleyFrobenius_torus_pow_eq_one_of_isReduced
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] [IsReduced A]
    (s : Fin t.rank → Aˣ) (hs : D.torusPoints A s ^ p ^ k = 1) :
    D.torusPoints A s = 1 := by
  have h1 : D.torusPoints A (s ^ p ^ k) = D.torusPoints A 1 := by rw [map_pow, hs, map_one]
  have hs' := D.torusPoints_injective A h1
  suffices h : s = 1 by rw [h, map_one]
  funext i; apply Units.ext
  have hpow : (s i : A) ^ p ^ k = 1 := by simpa using congrArg Units.val (congrFun hs' i)
  exact sub_eq_zero.mp (IsNilpotent.eq_zero
    (TauCeti.isNilpotent_sub_one_of_pow_expChar_pow_eq_one (p := p) (n := k) hpow))

/-! ## Section 3: Compatibility with Coroots, Weyl Elements, Borel, and Weyl Subgroups -/

/-- `D.frobenius` raises the parameter of every simple coroot to its `p ^ k`-th power. -/
theorem chevalleyFrobenius_simpleCorootPoints
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (i : Fin t.rank) (s : Aˣ) :
    D.frobenius p k A (D.simpleCorootPoints i A s) =
      D.simpleCorootPoints i A (s ^ p ^ k) := by
  rw [D.simpleCorootPoints_eq_torusPoints, D.frobenius_torusPoints,
    ← map_pow (D.simpleCorootParameter i A), D.simpleCorootPoints_eq_torusPoints]

/-- `D.frobenius` raises the parameter of every coroot to its `p ^ k`-th power. -/
theorem chevalleyFrobenius_corootPoints
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots) (s : Aˣ) :
    D.frobenius p k A (D.corootPoints γ A s) = D.corootPoints γ A (s ^ p ^ k) := by
  rw [D.corootPoints_apply, D.frobenius_torusPoints, D.corootPoints_apply]
  congr 1; rw [← map_pow (D.fullWeightTorusRestriction A)]; congr 1; funext i
  rw [Pi.pow_apply, ← zpow_natCast (s ^ _), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- `D.frobenius` raises the unit parameter of every Steinberg Weyl element `n_γ(s)` to its
`p ^ k`-th power. -/
theorem chevalleyFrobenius_weylElement
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots) (s : Aˣ) :
    D.frobenius p k A (D.weylElement γ A s) = D.weylElement γ A (s ^ p ^ k) := by
  apply Subtype.ext
  rw [D.coe_frobenius, D.map_weylElement (iterateFrobenius A p k) γ s,
    map_iterateFrobenius_unit_eq_pow]

/-- Every pinned Weyl representative `n_γ(1)` is fixed by `D.frobenius p k A`. -/
theorem chevalleyFrobenius_weylElement_one_mem_fixedSubgroup
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots) :
    D.weylElement γ A 1 ∈ chevalleyFrobeniusFixedSubgroup D p k A := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff, chevalleyFrobenius_weylElement, one_pow]

/-- Frobenius commutes with the simple reflection action on actual torus parameters. -/
theorem chevalleyFrobenius_simpleReflectionTorusParameter
    (p k : ℕ) (A : Type v) [CommRing A] (i : Fin t.rank) (s : Fin t.rank → Aˣ) :
    D.simpleReflectionTorusParameter i A (s ^ p ^ k) =
      (D.simpleReflectionTorusParameter i A s) ^ p ^ k :=
  (D.simpleReflectionTorusParameter i A).map_pow s (p ^ k)

/-- Conjugation by a pinned simple Weyl representative commutes with `D.frobenius`. -/
theorem chevalleyFrobenius_torusPoints_simpleReflectionTorusParameter
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (i : Fin t.rank) (s : Fin t.rank → Aˣ) :
    D.frobenius p k A (D.torusPoints A (D.simpleReflectionTorusParameter i A s)) =
      D.torusPoints A (D.simpleReflectionTorusParameter i A (s ^ p ^ k)) := by
  rw [D.frobenius_torusPoints, chevalleyFrobenius_simpleReflectionTorusParameter]

/-- `D.frobenius` preserves `n_i(1)^2 = h_i(-1)`. -/
theorem chevalleyFrobenius_weylElement_mul_self
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (i : Fin t.rank) :
    D.frobenius p k A (D.weylElement (t.simpleIndex ht i) A 1 *
        D.weylElement (t.simpleIndex ht i) A 1) =
      D.simpleCorootPoints i A (-1) := by
  rw [D.weylElement_mul_self, chevalleyFrobenius_simpleCorootPoints]
  exact congrArg (D.simpleCorootPoints i A)
    (Units.ext ((neg_pow_expChar_pow (p := p) (n := k) (1 : A)).trans (by simp)))

/-- Compatibility of `D.frobenius` with `h_i(s) = n_i(s) * n_i(1)⁻¹`. -/
theorem chevalleyFrobenius_simpleCorootPoints_weyl_decomp
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (i : Fin t.rank) (s : Aˣ) :
    D.frobenius p k A (D.simpleCorootPoints i A s) =
      D.weylElement (t.simpleIndex ht i) A (s ^ p ^ k) *
        (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ := by
  rw [D.simpleCorootPoints_eq_weylElement_mul_inv, map_mul, map_inv,
    chevalleyFrobenius_weylElement, chevalleyFrobenius_weylElement, one_pow]

/-- `D.frobenius` preserves `D.positivePoints A`. -/
theorem chevalleyFrobenius_positivePoints_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.positivePoints A).map (D.frobenius p k A) ≤ D.positivePoints A := by
  rw [D.frobenius_def]; exact D.map_positivePoints_le (iterateFrobenius A p k)

/-- `D.frobenius` preserves `D.borelSubgroup A`. -/
theorem chevalleyFrobenius_borelSubgroup_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.borelSubgroup A).map (D.frobenius p k A) ≤ D.borelSubgroup A := by
  rw [D.frobenius_def]; exact D.map_borelSubgroup_le A (iterateFrobenius A p k)

/-- The positive Borel subgroup over `frobeniusFixedSubring A p k` maps into
`D.borelSubgroup A ⊓ chevalleyFrobeniusFixedSubgroup D p k A`. -/
theorem chevalleyFrobenius_borelSubgroup_fixedSubring_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.borelSubgroup ↥(frobeniusFixedSubring A p k)).map
        ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map
          (D.pointsPresentation A) (frobeniusFixedSubring A p k).subtype) ≤
      D.borelSubgroup A ⊓ chevalleyFrobeniusFixedSubgroup D p k A := by
  refine le_inf (D.map_borelSubgroup_le _ (frobeniusFixedSubring A p k).subtype) ?_
  rintro _ ⟨g, _, rfl⟩
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff_entries]; intro i j
  rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply, Subring.coe_subtype]
  exact SetLike.coe_mem _

/-- `D.frobenius` preserves `D.weylSubgroup A`. -/
theorem chevalleyFrobenius_weylSubgroup_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.weylSubgroup A).map (D.frobenius p k A) ≤ D.weylSubgroup A := by
  rw [D.weylSubgroup_def, ← MonoidHom.closure_range_comp_union_image, Subgroup.closure_le]
  rintro _ (⟨s, rfl⟩ | ⟨_, ⟨i, rfl⟩, rfl⟩)
  · exact (D.frobenius_torusPoints p k A s).symm ▸ Subgroup.subset_closure (Or.inl ⟨_, rfl⟩)
  · rw [chevalleyFrobenius_weylElement, one_pow]
    exact Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)

/-- The Weyl subgroup over `frobeniusFixedSubring A p k` maps into
`D.weylSubgroup A ⊓ chevalleyFrobeniusFixedSubgroup D p k A`. -/
theorem chevalleyFrobenius_weylSubgroup_fixedSubring_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (D.weylSubgroup ↥(frobeniusFixedSubring A p k)).map
        ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map
          (D.pointsPresentation A) (frobeniusFixedSubring A p k).subtype) ≤
      D.weylSubgroup A ⊓ chevalleyFrobeniusFixedSubgroup D p k A := by
  refine le_inf ?_ ?_
  · rw [Subgroup.map_le_iff_le_comap, D.weylSubgroup_def, Subgroup.closure_le]
    rintro _ (⟨s, rfl⟩ | ⟨i, rfl⟩)
    · change _ ∈ D.weylSubgroup A; rw [D.map_torusPoints]; exact D.torusPoints_mem_weylSubgroup A _
    · change _ ∈ D.weylSubgroup A
      have hmap : ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map
            (D.pointsPresentation A) (frobeniusFixedSubring A p k).subtype)
          (D.weylElement (t.simpleIndex ht i) ↥(frobeniusFixedSubring A p k) 1) =
          D.weylElement (t.simpleIndex ht i) A 1 := Subtype.ext <| by
        rw [GeneralLinear.IntegralPointsPresentation.coe_map,
          D.map_weylElement (frobeniusFixedSubring A p k).subtype, map_one]
      rw [hmap]; exact D.weylElement_mem_weylSubgroup A i
  · rintro _ ⟨g, _, rfl⟩
    rw [mem_chevalleyFrobeniusFixedSubgroup_iff_entries]; intro i j
    rw [GeneralLinear.IntegralPointsPresentation.coe_map_apply, Subring.coe_subtype]
    exact SetLike.coe_mem _

/-- Over any field, `D.frobenius` preserves `D.borelSubgroup K ⊓ D.weylSubgroup K`. -/
theorem chevalleyFrobenius_borel_inf_weyl_map_le
    (p k : ℕ) (K : Type v) [Field K] [ExpChar K p] :
    (D.borelSubgroup K ⊓ D.weylSubgroup K).map (D.frobenius p k K) ≤
      (D.torusPoints K).range := by
  rw [D.borelSubgroup_inf_weylSubgroup_eq_range_torusPoints]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s ^ p ^ k, (D.frobenius_torusPoints p k K s).symm⟩

/-- Over any infinite field, `D.frobenius` preserves
`D.borelSubgroup K ⊓ Subgroup.centralizer (Set.range (D.torusPoints K))`. -/
theorem chevalleyFrobenius_borel_inf_centralizer_torus_map_le
    (p k : ℕ) (K : Type v) [Field K] [Infinite K] [ExpChar K p] :
    (D.borelSubgroup K ⊓ Subgroup.centralizer (Set.range (D.torusPoints K))).map
        (D.frobenius p k K) ≤
      (D.torusPoints K).range := by
  rw [D.borelSubgroup_inf_centralizer_range_torusPoints]
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s ^ p ^ k, (D.frobenius_torusPoints p k K s).symm⟩

/-- Over any field, Weyl conjugation of a root subgroup commutes with `D.frobenius p k K` up to
the Weyl permutation of roots. -/
theorem chevalleyFrobenius_weylSubgroup_conj_rootSubgroup_map_le
    (p k : ℕ) (K : Type v) [Field K] [ExpChar K p] (g : D.weylSubgroup K) (γ : Fin t.numRoots) :
    ((D.rootSubgroupPoints γ K).range.map (MulAut.conj (g : D.points K)).toMonoidHom).map
        (D.frobenius p k K) ≤
      (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).weylGroupToPerm
        (D.weylProjection K g) γ) K).range := by
  rw [D.map_range_rootSubgroupPoints_conj K g γ]
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  rw [← _root_.ofAdd_toAdd u, D.frobenius_rootSubgroupPoints]; exact ⟨_, rfl⟩

/-- Every Frobenius-twisted simple Weyl element normalizes `(D.torusPoints A).range`. -/
theorem chevalleyFrobenius_weylElement_normalizes_torus
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (i : Fin t.rank) :
    D.frobenius p k A (D.weylElement (t.simpleIndex ht i) A 1) ∈
      Subgroup.normalizer (D.torusPoints A).range := by
  rw [chevalleyFrobenius_weylElement, one_pow]
  refine MonoidHom.mem_normalizer_range_of_surjective (D.torusPoints A)
    (σ := D.simpleReflectionTorusParameter i A) (fun s => ⟨_,
      D.simpleReflectionTorusParameter_simpleReflectionTorusParameter i A s⟩)
    (fun s => by simpa using D.weylElement_conj_torusPoints i A s)

/-- Compatibility of `D.frobenius` with the opposite-root Gauss factorization. -/
theorem chevalleyFrobenius_gauss_factorization
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (α : Fin t.numRoots) (r s : A) (u : Aˣ) (hu : (u : A) = 1 + r * s) :
    D.frobenius p k A
        (D.rootSubgroupPoints α A (Multiplicative.ofAdd r) *
          D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm α α) A
            (Multiplicative.ofAdd s)) =
      D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm α α) A
          (Multiplicative.ofAdd (s ^ p ^ k * ((u⁻¹ ^ p ^ k : Aˣ) : A))) *
        D.torusPoints A (D.fullWeightTorusRestriction A
          (fun i => (u ^ p ^ k) ^ (t.simplyConnectedRootDatum ht).coroot α i)) *
        D.rootSubgroupPoints α A (Multiplicative.ofAdd (r ^ p ^ k * ((u⁻¹ ^ p ^ k : Aˣ) : A))) := by
  rw [D.rootSubgroupPoints_mul_opposite_eq_gauss α A r s u hu]
  simp only [map_mul, D.frobenius_rootSubgroupPoints, D.frobenius_torusPoints, mul_pow,
    Units.val_pow_eq_pow_val]
  congr 2; congr 1; rw [← map_pow (D.fullWeightTorusRestriction A)]; congr 1; funext i
  rw [Pi.pow_apply, ← zpow_natCast (u ^ _), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- Uniqueness of `D.frobenius` on root subgroups and Weyl elements from simple generators. -/
theorem chevalleyFrobenius_eq_of_simple
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (f : D.points A →* D.points A)
    (hpos : ∀ i u,
      f (D.rootSubgroupPoints (t.simpleIndex ht i) A (Multiplicative.ofAdd u)) =
        D.rootSubgroupPoints (t.simpleIndex ht i) A (Multiplicative.ofAdd (u ^ p ^ k)))
    (hneg : ∀ i u,
      f (D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) A (Multiplicative.ofAdd u)) =
        D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
          (t.simpleIndex ht i) (t.simpleIndex ht i)) A (Multiplicative.ofAdd (u ^ p ^ k))) :
    (∀ γ u, f (D.rootSubgroupPoints γ A (Multiplicative.ofAdd u)) =
        D.frobenius p k A (D.rootSubgroupPoints γ A (Multiplicative.ofAdd u))) ∧
      (∀ γ s, f (D.weylElement γ A s) = D.frobenius p k A (D.weylElement γ A s)) := by
  refine ⟨fun γ u => ?_, fun γ s => ?_⟩
  · rw [D.frobenius_rootSubgroupPoints]
    exact D.map_rootSubgroupPoints_of_simple D (iterateFrobenius A p k) f hpos hneg γ u
  · rw [chevalleyFrobenius_weylElement, ← map_iterateFrobenius_unit_eq_pow A p k s]
    exact D.map_weylElement_of_simple D (iterateFrobenius A p k) f hpos hneg γ s

/-- Any homomorphism out of `D.rootTorusSubgroup A` matching Frobenius on simple roots and the
torus agrees globally with the restriction of `D.frobenius p k A`. -/
theorem chevalleyFrobenius_rootTorusSubgroup_restrict_eq_of_simple
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (f : D.rootTorusSubgroup A →* D.points A)
    (hpos : ∀ i u,
      f ⟨D.rootSubgroupPoints (t.simpleIndex ht i) A u,
          D.rootSubgroupPoints_mem_rootTorusSubgroup _ A u⟩ =
        D.rootSubgroupPoints (t.simpleIndex ht i) A
          (Multiplicative.ofAdd (Multiplicative.toAdd u ^ p ^ k)))
    (hneg : ∀ i u,
      f ⟨D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)) A u,
          D.rootSubgroupPoints_mem_rootTorusSubgroup _ A u⟩ =
        D.rootSubgroupPoints ((t.simplyConnectedRootDatum ht).reflectionPerm
            (t.simpleIndex ht i) (t.simpleIndex ht i)) A
          (Multiplicative.ofAdd (Multiplicative.toAdd u ^ p ^ k)))
    (htorus : ∀ s,
      f ⟨D.torusPoints A s, D.torusPoints_mem_rootTorusSubgroup A s⟩ =
        D.torusPoints A (s ^ p ^ k)) :
    f = (D.frobenius p k A).comp (D.rootTorusSubgroup A).subtype := by
  apply D.rootTorusSubgroup_hom_ext f ((D.frobenius p k A).comp (D.rootTorusSubgroup A).subtype)
  · intro i u; simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, _root_.ofAdd_toAdd] using
      (hpos i u).trans (D.frobenius_rootSubgroupPoints p k A _ _).symm
  · intro i u; simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, _root_.ofAdd_toAdd] using
      (hneg i u).trans (D.frobenius_rootSubgroupPoints p k A _ _).symm
  · intro s; exact (htorus s).trans (D.frobenius_torusPoints p k A s).symm

/-! ## Section 4: Lang–Steinberg Cocycle, Artin–Schreier Root Formula, and Torus Surjectivity -/

/-- Fiber equivalence for the Lang–Steinberg cocycle `g ↦ g * (D.frobenius p k A g)⁻¹`. -/
theorem chevalleyFrobenius_langMap_eq_iff
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (g₁ g₂ : D.points A) :
    g₁ * (D.frobenius p k A g₁)⁻¹ = g₂ * (D.frobenius p k A g₂)⁻¹ ↔
      g₂⁻¹ * g₁ ∈ chevalleyFrobeniusFixedSubgroup D p k A := by
  rw [mem_chevalleyFrobeniusFixedSubgroup_iff, map_mul, map_inv]
  constructor <;> intro h
  · calc (D.frobenius p k A g₂)⁻¹ * D.frobenius p k A g₁
      _ = g₂⁻¹ * (g₂ * (D.frobenius p k A g₂)⁻¹) * D.frobenius p k A g₁ := by group
      _ = g₂⁻¹ * g₁ := by rw [← h]; group
  · calc g₁ * (D.frobenius p k A g₁)⁻¹
      _ = g₂ * (g₂⁻¹ * g₁) * (D.frobenius p k A g₁)⁻¹ := by group
      _ = g₂ * (D.frobenius p k A g₂)⁻¹ := by rw [← h]; group

/-- The Lang–Steinberg map sends `g` to `1` iff `g ∈ chevalleyFrobeniusFixedSubgroup D p k A`. -/
theorem chevalleyFrobenius_langMap_eq_one_iff
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (g : D.points A) :
    g * (D.frobenius p k A g)⁻¹ = 1 ↔ g ∈ chevalleyFrobeniusFixedSubgroup D p k A := by
  simpa using chevalleyFrobenius_langMap_eq_iff D p k A g 1

/-- Left-coset equivalence between `D.points A ⧸ chevalleyFrobeniusFixedSubgroup D p k A` and
the image of `g ↦ g * (D.frobenius p k A g)⁻¹`. -/
def chevalleyFrobeniusLangMapQuotientEquiv
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    D.points A ⧸ chevalleyFrobeniusFixedSubgroup D p k A ≃
      Set.range (fun g : D.points A => g * (D.frobenius p k A g)⁻¹) :=
  Equiv.ofBijective
    (Quotient.lift
      (fun g : D.points A => (⟨g * (D.frobenius p k A g)⁻¹, g, rfl⟩ :
        Set.range (fun x : D.points A => x * (D.frobenius p k A x)⁻¹)))
      (fun g₁ g₂ h => by
        refine Subtype.ext ((chevalleyFrobenius_langMap_eq_iff D p k A g₁ g₂).mpr ?_)
        simpa using (chevalleyFrobeniusFixedSubgroup D p k A).inv_mem
          (QuotientGroup.leftRel_apply.mp h)))
    ⟨by
      rintro ⟨g₁⟩ ⟨g₂⟩ h; apply Quotient.sound
      change (QuotientGroup.leftRel (chevalleyFrobeniusFixedSubgroup D p k A)) g₁ g₂
      rw [QuotientGroup.leftRel_apply]
      have h2 := (chevalleyFrobenius_langMap_eq_iff D p k A g₁ g₂).mp (congrArg Subtype.val h)
      simpa using (chevalleyFrobeniusFixedSubgroup D p k A).inv_mem h2,
     by rintro ⟨_, g, rfl⟩; exact ⟨Quotient.mk'' g, rfl⟩⟩

/-- Artin–Schreier root formula: on every root subgroup, the Lang–Steinberg cocycle evaluated at
`x_γ(-u)` equals `x_γ(u ^ p ^ k - u)`. -/
theorem chevalleyFrobenius_artinSchreier_rootSubgroup_mul_inv
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots) (u : A) :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-u)) *
        (D.frobenius p k A (D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-u))))⁻¹ =
      D.rootSubgroupPoints γ A (Multiplicative.ofAdd (u ^ p ^ k - u)) := by
  rw [D.frobenius_rootSubgroupPoints, ← map_inv, ← ofAdd_neg, ← map_mul, ← ofAdd_add,
    neg_pow_expChar_pow, neg_neg, add_comm, ← sub_eq_add_neg]

/-- Any root `u` of `X ^ (p ^ k) - X - C a` gives a Lang–Steinberg preimage `x_γ(-u)` for
`x_γ(a)`. -/
theorem chevalleyFrobenius_artinSchreier_polynomial_root
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] (γ : Fin t.numRoots) {a u : A}
    (hu : (Polynomial.X ^ p ^ k - Polynomial.X - Polynomial.C a).eval u = 0) :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-u)) *
        (D.frobenius p k A (D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-u))))⁻¹ =
      D.rootSubgroupPoints γ A (Multiplicative.ofAdd a) := by
  rw [chevalleyFrobenius_artinSchreier_rootSubgroup_mul_inv]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hu
  rw [hu]

/-- Translation of an Artin–Schreier preimage by `w ∈ R` shifts the root parameter by
`w ^ p - w`. -/
theorem chevalleyFrobenius_artinSchreier_translate
    (p : ℕ) {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [ExpChar A p]
    (γ : Fin t.numRoots) (y : A) (w : R) :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-(y - algebraMap R A w))) *
        (D.frobenius p 1 A
          (D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-(y - algebraMap R A w)))))⁻¹ =
      D.rootSubgroupPoints γ A
        (Multiplicative.ofAdd ((y ^ p - y) - algebraMap R A (w ^ p - w))) := by
  rw [chevalleyFrobenius_artinSchreier_rootSubgroup_mul_inv, pow_one,
    sub_algebraMap_pow_sub_self_eq]

/-- In characteristic `2`, `x_γ(u)` has Lang–Steinberg image `x_γ(u ^ 2 + u)`. -/
theorem chevalleyFrobenius_artinSchreier_charTwo
    (A : Type v) [CommRing A] [CharP A 2] (γ : Fin t.numRoots) (u : A) :
    D.rootSubgroupPoints γ A (Multiplicative.ofAdd u) *
        (D.frobenius 2 1 A (D.rootSubgroupPoints γ A (Multiplicative.ofAdd u)))⁻¹ =
      D.rootSubgroupPoints γ A (Multiplicative.ofAdd (u ^ 2 + u)) := by
  have hneg : -u = u := (add_eq_zero_iff_eq_of_charTwo A).mp (neg_add_cancel u)
  have h1 := chevalleyFrobenius_artinSchreier_rootSubgroup_mul_inv D 2 1 A γ (-u)
  simpa only [neg_neg, pow_one, hneg, sub_eq_add_neg] using h1

/-- When `2` is invertible and `D.rootSubgroupPoints γ A` is injective, `x_γ(-u) = x_γ(u)`
forces `u = 0` and trivializes the Artin–Schreier cocycle `x_γ(-u) * (F(x_γ(-u)))⁻¹ = 1`. -/
theorem chevalleyFrobenius_artinSchreier_neg_eq_self_of_invertible_two
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] [Invertible (2 : A)] (γ : Fin t.numRoots)
    (hinj : Function.Injective (D.rootSubgroupPoints γ A)) {u : A}
    (h : D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-u)) =
      D.rootSubgroupPoints γ A (Multiplicative.ofAdd u)) :
    u = 0 ∧
      D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-u)) *
          (D.frobenius p k A (D.rootSubgroupPoints γ A (Multiplicative.ofAdd (-u))))⁻¹ =
        1 := by
  have hu : u = 0 :=
    TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := A) (M := A)
      (congrArg Multiplicative.toAdd (hinj h)).symm
  refine ⟨hu, ?_⟩
  rw [chevalleyFrobenius_artinSchreier_rootSubgroup_mul_inv, hu,
    zero_pow (pow_ne_zero k (expChar_ne_zero A p)), sub_self, ofAdd_zero, map_one]

/-- Over an algebraically closed field with `2 ≤ p ^ k`, every root-subgroup element lies in the
Lang–Steinberg image of that root subgroup. -/
theorem chevalleyFrobenius_artinSchreier_rootSubgroup_surjective
    (p k : ℕ) (K : Type v) [Field K] [IsAlgClosed K] [ExpChar K p]
    (hk : 2 ≤ p ^ k) (γ : Fin t.numRoots) (a : K) :
    ∃ u : K,
      let x := D.rootSubgroupPoints γ K (Multiplicative.ofAdd (-u))
      D.rootSubgroupPoints γ K (Multiplicative.ofAdd a) = x * (D.frobenius p k K x)⁻¹ := by
  let f : Polynomial K := Polynomial.X ^ p ^ k - Polynomial.X - Polynomial.C a
  have hsub : (Polynomial.X + Polynomial.C a : Polynomial K).natDegree < p ^ k := by
    have hd1 : (Polynomial.X + Polynomial.C a : Polynomial K).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp [Polynomial.natDegree_X,
        Polynomial.natDegree_C])
    omega
  have hdeg_lt : (Polynomial.X + Polynomial.C a : Polynomial K).degree < (p ^ k : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hsub)
  have hf_sub : f = Polynomial.X ^ p ^ k - (Polynomial.X + Polynomial.C a) := by simp only [f]; ring
  have hmonic : Polynomial.IsMonicOfDegree f (p ^ k) := by
    rw [hf_sub]
    refine ⟨?_, Polynomial.monic_X_pow_sub hdeg_lt⟩
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hsub),
      Polynomial.natDegree_X_pow]
  have hdeg : f.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.monic.ne_zero, hmonic.natDegree_eq]
    exact_mod_cast (by omega : p ^ k ≠ 0)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root f hdeg
  exact ⟨u, (chevalleyFrobenius_artinSchreier_polynomial_root D p k K γ hu).symm⟩

/-- Over a quadratic finite field `K` of cardinality `2 ^ (2 * n)` in characteristic `2`, every
`c ∈ frobeniusFixedSubring K 2 n` lies in the `2 ^ n`-Lang–Steinberg image on root subgroups. -/
theorem chevalleyFrobenius_artinSchreier_quadraticFiniteField
    (n : ℕ) (K : Type v) [Field K] [CharP K 2]
    (hK : Nat.card K = (2 ^ n) ^ 2) (γ : Fin t.numRoots)
    {c : K} (hc : c ∈ frobeniusFixedSubring K 2 n) :
    ∃ b : K,
      let x := D.rootSubgroupPoints γ K (Multiplicative.ofAdd b)
      D.rootSubgroupPoints γ K (Multiplicative.ofAdd c) = x * (D.frobenius 2 n K x)⁻¹ := by
  let _ : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  obtain ⟨b, hb⟩ := TauCeti.FiniteField.exists_pow_add_self_eq (p := 2) hK
    (mem_frobeniusFixedSubring.mp hc)
  refine ⟨b, ?_⟩
  have hneg : -b = b := (add_eq_zero_iff_eq_of_charTwo K).mp (neg_add_cancel b)
  have hmul := chevalleyFrobenius_artinSchreier_rootSubgroup_mul_inv D 2 n K γ (-b)
  rw [hneg, sub_eq_add_neg, hneg, hb] at hmul; exact hmul.symm

/-- Over a ring with divisible units and `2 ≤ p ^ k`, the Lang–Steinberg map on the actual torus
is surjective via `D.isCharacterMap_frobenius`. -/
theorem chevalleyFrobenius_torus_langSteinberg_surjective
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] [RootableBy Aˣ ℕ]
    (hk : 2 ≤ p ^ k) (s : Fin t.rank → Aˣ) :
    ∃ u : Fin t.rank → Aˣ,
      D.torusPoints A s = D.torusPoints A u * (D.frobenius p k A (D.torusPoints A u))⁻¹ := by
  have hinj : Function.Injective ⇑(1 - ((p ^ k : ℕ) • (1 : Module.End ℤ (Fin t.rank → ℤ)))) := by
    refine injective_one_sub_of_pow_eq_smul_one (n := 1) (m := ((p ^ k : ℕ) : ℤ)) ?_ (by omega)
    rw [pow_one, natCast_zsmul]
  exact (D.isCharacterMap_frobenius p k A).exists_eq_mul_inv hinj s

/-- Over a ring with divisible units, `D.frobenius p k A` maps `(D.torusPoints A).range` onto
itself via `D.isCharacterMap_frobenius`. -/
theorem chevalleyFrobenius_torus_map_range_eq
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] [RootableBy Aˣ ℕ] :
    (D.torusPoints A).range.map (D.frobenius p k A) = (D.torusPoints A).range := by
  have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p (expChar_pos A p)
  have hinj : Function.Injective ⇑((p ^ k : ℕ) • (1 : Module.End ℤ (Fin t.rank → ℤ))) := by
    intro x y hxy
    have hsub : ((p ^ k : ℕ) : ℤ) • (x - y) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact (natCast_zsmul _ _).trans (hxy.trans (natCast_zsmul _ _).symm)
    exact (smul_eq_zero.mp hsub).elim (fun h0 => absurd h0 (by omega)) sub_eq_zero.mp
  exact (D.isCharacterMap_frobenius p k A).map_range_eq hinj

/-- Over a finite field `K` of cardinality `p ^ (k * 2)`, `D.frobenius p k K` is an involution. -/
theorem chevalleyFrobenius_involutive_of_card_sq
    (p k : ℕ) [Fact p.Prime] (K : Type v) [Field K] [CharP K p]
    (hK : Nat.card K = p ^ (k * 2)) : Function.Involutive (D.frobenius p k K) := by
  intro g; apply Subtype.ext; ext i j
  rw [D.coe_frobenius_apply, D.coe_frobenius_apply, ← iterateFrobenius_def, ← iterateFrobenius_def]
  exact TauCeti.FiniteField.iterateFrobenius_involutive (K := K) (p := p) (n := k) hK _

/-- For an entry fixed by `2 * k`-fold Frobenius, applying the `p ^ k`-th power twice returns the
entry. -/
theorem chevalleyFrobenius_entry_pow_pow_eq_self
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (g : chevalleyFrobeniusFixedSubgroup D p (2 * k) A) (i j : Fin D.dim) :
    ((((g : D.points A) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) i j ^ p ^ k) ^ p ^ k =
      (((g : D.points A) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) i j := by
  have hg := (mem_chevalleyFrobeniusFixedSubgroup_iff_entries D p (2 * k) A g).mp g.2 i j
  rw [mem_frobeniusFixedSubring] at hg
  have hpow : (p ^ k) ^ 2 = p ^ (2 * k) := by rw [← pow_mul, mul_comm]
  exact TauCeti.pow_pow_eq_self_of_pow_sq_eq_self (q := p ^ k) (hpow.symm ▸ hg)

/-! ## Section 5: Root-to-Toral Character Kernel, Scheme Detection, and Frobenius Stability -/

private theorem chevalleyRootToToral_ker_eq_torusAnnihilator (A : Type v) [CommRing A] :
    (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker =
      torusAnnihilator (R := A) (Submodule.span ℤ (Set.range D.coordinateRoot)) := by
  ext s; rw [MonoidHom.mem_ker, mem_torusAnnihilator_span_iff]
  simp only [funext_iff, torusCharacterHom_apply, Pi.one_apply]

/-- **Root-to-toral character kernel exactness**: when all root parametrizations are injective,
the intersection of `(D.torusPoints A).range` with `Subgroup.centralizer (D.rootTorusSubgroup A)`
equals the torus image of `(TauCeti.torusCharacterHom D.coordinateRoot).ker`. -/
theorem chevalleyRootToToral_characterKernel_exact
    (A : Type v) [CommRing A] (hinj : ∀ γ, Function.Injective (D.rootSubgroupPoints γ A)) :
    (D.torusPoints A).range ⊓
        Subgroup.centralizer (D.rootTorusSubgroup A : Set (D.points A)) =
      (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker.map (D.torusPoints A) := by
  rw [chevalleyRootToToral_ker_eq_torusAnnihilator D A,
    D.map_torusAnnihilator_eq_range_inf_centralizer_rootTorusSubgroup hinj]

/-- Unconditional specialization of `chevalleyRootToToral_characterKernel_exact` to the simply
connected Chevalley datum `t.scChevalleyDatum ht`. -/
theorem chevalleyRootToToral_scCharacterKernel_exact
    (t : DynkinType) (ht : t.Valid) (A : Type v) [CommRing A] :
    ((t.scChevalleyDatum ht).torusPoints A).range ⊓ Subgroup.centralizer
        ((t.scChevalleyDatum ht).rootTorusSubgroup A : Set ((t.scChevalleyDatum ht).points A)) =
      (TauCeti.torusCharacterHom (R := A) (t.simplyConnectedRootDatum ht).root).ker.map
        ((t.scChevalleyDatum ht).torusPoints A) := by
  have h := chevalleyRootToToral_characterKernel_exact (t.scChevalleyDatum ht) A
    (fun γ => t.scChevalleyDatum_rootSubgroupPoints_injective ht γ A)
  rw [funext (t.scChevalleyDatum_coordinateRoot ht)] at h; exact h

/-- Pointwise equivalence linking character kernel membership, centrality against
`D.rootTorusSubgroup A`, scheme-valued commutation with `D.rootSubgroup γ`, and vanishing of
every root character `torusCharacter s (D.coordinateRoot γ) = 1`. -/
theorem mem_chevalleyRootToToral_characterKernel_iff
    (A : Type) [CommRing A] (hinj : ∀ γ, Function.Injective (D.rootSubgroupPoints γ A))
    (p : (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℤ)) ⟶
      (AdditiveGroup.groupScheme ℤ).X)
    (hp : AdditiveGroup.schemePointsMulEquiv A p = Multiplicative.ofAdd (1 : A))
    (s : Fin t.rank → Aˣ) :
    (D.torusPoints A s ∈
        (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker.map (D.torusPoints A) ↔
      D.torusPoints A s ∈ Subgroup.centralizer (D.rootTorusSubgroup A : Set (D.points A))) ∧
    (D.torusPoints A s ∈ Subgroup.centralizer (D.rootTorusSubgroup A : Set (D.points A)) ↔
      ∀ γ : Fin t.numRoots,
        Commute (D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A)
          (GeneralLinear.schemePointsMulEquiv D.dim A
            (p ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom))) ∧
    ((∀ γ : Fin t.numRoots,
        Commute (D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A)
          (GeneralLinear.schemePointsMulEquiv D.dim A
            (p ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom))) ↔
      ∀ γ : Fin t.numRoots, torusCharacter s (D.coordinateRoot γ) = 1) := by
  have hcent := D.torusPoints_mem_centralizer_rootTorusSubgroup_iff hinj s
  have hker : D.torusPoints A s ∈
        (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker.map (D.torusPoints A) ↔
      D.torusPoints A s ∈ Subgroup.centralizer (D.rootTorusSubgroup A : Set (D.points A)) := by
    rw [← chevalleyRootToToral_characterKernel_exact D A hinj]
    exact ⟨fun h => h.2, fun h => ⟨⟨s, rfl⟩, h⟩⟩
  have hsch (γ : Fin t.numRoots) :
      Commute (D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A)
        (GeneralLinear.schemePointsMulEquiv D.dim A
          (p ≫ (D.rootSubgroup γ).hom.hom ≫ D.groupSchemeι.hom.hom)) ↔
      torusCharacter s (D.coordinateRoot γ) = 1 := by
    rw [D.schemePointsMulEquiv_rootSubgroup, ← AdditiveGroup.schemePointsMulEquiv_apply, hp]
    have hc : Commute (D.torusPoints A s : Matrix.GeneralLinearGroup (Fin D.dim) A)
          (D.rootSubgroupPoints γ A (Multiplicative.ofAdd 1) :
            Matrix.GeneralLinearGroup (Fin D.dim) A) ↔
        Commute (D.torusPoints A s) (D.rootSubgroupPoints γ A (Multiplicative.ofAdd 1)) := by
      simp only [Commute, SemiconjBy, ← Subgroup.coe_mul, SetLike.coe_eq_coe]
    rw [hc, D.commute_torusPoints_rootSubgroupPoints_ofAdd_one_iff γ (hinj γ) s]
  exact ⟨hker, hcent.trans (forall_congr' hsch).symm, forall_congr' hsch⟩

/-- `D.frobenius p k A` stabilizes
`(TauCeti.torusCharacterHom D.coordinateRoot).ker.map (D.torusPoints A)`. -/
theorem chevalleyFrobenius_characterKernel_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    ((TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker.map (D.torusPoints A)).map
        (D.frobenius p k A) ≤
      (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker.map (D.torusPoints A) := by
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  rw [D.frobenius_torusPoints]
  exact ⟨s ^ p ^ k, (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker.pow_mem hs _, rfl⟩

/-- `D.frobenius p k A` stabilizes
`(D.torusPoints A).range ⊓ Subgroup.centralizer (D.rootTorusSubgroup A)`. -/
theorem chevalleyFrobenius_centralizer_rootTorusSubgroup_map_le
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]
    (hinj : ∀ γ, Function.Injective (D.rootSubgroupPoints γ A)) :
    ((D.torusPoints A).range ⊓
        Subgroup.centralizer (D.rootTorusSubgroup A : Set (D.points A))).map
        (D.frobenius p k A) ≤
      (D.torusPoints A).range ⊓
        Subgroup.centralizer (D.rootTorusSubgroup A : Set (D.points A)) := by
  rw [chevalleyRootToToral_characterKernel_exact D A hinj]
  exact chevalleyFrobenius_characterKernel_map_le D p k A

/-- Fixed points of the character kernel coincide with the character kernel over
`frobeniusFixedSubring A p k` mapped into `D.points A`. -/
theorem chevalleyFrobenius_characterKernel_fixed_eq_map_fixedSubring
    (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p] :
    (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker.map (D.torusPoints A) ⊓
        chevalleyFrobeniusFixedSubgroup D p k A =
      ((TauCeti.torusCharacterHom (R := ↥(frobeniusFixedSubring A p k))
          D.coordinateRoot).ker.map
        (D.torusPoints ↥(frobeniusFixedSubring A p k))).map
        ((D.pointsPresentation ↥(frobeniusFixedSubring A p k)).map
          (D.pointsPresentation A) (frobeniusFixedSubring A p k).subtype) := by
  ext g; constructor
  · rintro ⟨⟨s, hs, rfl⟩, hg⟩
    let u := chevalleyFrobenius_liftFixedUnits p k A s
      ((chevalleyFrobenius_torusPoints_mem_fixedSubgroup_iff D p k A s).mp hg)
    have hu_ker : u ∈ (TauCeti.torusCharacterHom
        (R := ↥(frobeniusFixedSubring A p k)) D.coordinateRoot).ker := by
      rw [MonoidHom.mem_ker]; funext γ
      have hchar : torusCharacter s (D.coordinateRoot γ) = 1 := by
        simpa only [torusCharacterHom_apply,
          Pi.one_apply] using congrFun (MonoidHom.mem_ker.mp hs) γ
      have hmap : Units.map ((frobeniusFixedSubring A p k).subtype :
            ↥(frobeniusFixedSubring A p k) →* A)
          (torusCharacter u (D.coordinateRoot γ)) = torusCharacter s (D.coordinateRoot γ) := by
        rw [map_torusCharacter (frobeniusFixedSubring A p k).subtype]; rfl
      rw [hchar] at hmap
      simpa only [torusCharacterHom_apply, Pi.one_apply] using
        Units.map_injective (Subring.subtype_injective _) hmap
    refine ⟨D.torusPoints ↥(frobeniusFixedSubring A p k) u, ⟨u, hu_ker, rfl⟩, ?_⟩
    rw [D.map_torusPoints]; congr 1
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rw [D.map_torusPoints]
    have hu' : (fun i => Units.map (frobeniusFixedSubring A p k).subtype.toMonoidHom (u i)) ∈
        (TauCeti.torusCharacterHom (R := A) D.coordinateRoot).ker := by
      rw [MonoidHom.mem_ker]; funext γ
      have hγ := congrFun (MonoidHom.mem_ker.mp hu) γ
      rw [torusCharacterHom_apply] at hγ ⊢
      simpa [← map_torusCharacter] using congrArg
        (Units.map (frobeniusFixedSubring A p k).subtype.toMonoidHom) hγ
    exact ⟨⟨_, hu', rfl⟩, (chevalleyFrobenius_torusPoints_mem_fixedSubgroup_iff D p k A _).mpr
      fun i => SetLike.coe_mem _⟩

/-! ## Section 6: Positive and Negative Witnesses -/

/-- Non-degenerate witness over `Polynomial (ZMod 3)` for type `A₂`: `x_{α₀}(1)` is nontrivial
and Frobenius-fixed, while `x_{α₀}(X)` lies in `D.rootTorusSubgroup` and is not fixed. -/
theorem exists_chevalleyFrobenius_fixed_and_nonfixed_witness :
    let ht : (DynkinType.A 2).Valid := DynkinType.valid_A.mpr (by decide)
    let D := (DynkinType.A 2).scChevalleyDatum ht
    ∃ gfix gnon : D.points (Polynomial (ZMod 3)),
      gfix ≠ 1 ∧ gfix ∈ D.rootTorusSubgroup (Polynomial (ZMod 3)) ∧
      gfix ∈ chevalleyFrobeniusFixedSubgroup D 3 1 (Polynomial (ZMod 3)) ∧
      gnon ∈ D.rootTorusSubgroup (Polynomial (ZMod 3)) ∧
      gnon ∉ chevalleyFrobeniusFixedSubgroup D 3 1 (Polynomial (ZMod 3)) := by
  let ht : (DynkinType.A 2).Valid := DynkinType.valid_A.mpr (by decide)
  let D := (DynkinType.A 2).scChevalleyDatum ht
  let γ : Fin (DynkinType.A 2).numRoots := (DynkinType.A 2).simpleIndex ht ⟨0, by decide⟩
  let gfix := D.rootSubgroupPoints γ (Polynomial (ZMod 3)) (Multiplicative.ofAdd 1)
  let gnon := D.rootSubgroupPoints γ (Polynomial (ZMod 3)) (Multiplicative.ofAdd Polynomial.X)
  refine ⟨gfix, gnon, D.rootSubgroupPoints_ofAdd_one_ne_one (Polynomial (ZMod 3)) γ,
    D.rootSubgroupPoints_mem_rootTorusSubgroup γ _ _,
    chevalleyFrobenius_rootSubgroupPoints_mem_fixedSubgroup_of_mem D 3 1
      (Polynomial (ZMod 3)) γ (Subring.one_mem _),
    D.rootSubgroupPoints_mem_rootTorusSubgroup γ _ _, ?_⟩
  rw [chevalleyFrobenius_rootSubgroupPoints_mem_fixedSubgroup_iff D 3 1 (Polynomial (ZMod 3)) γ
      ((DynkinType.A 2).scChevalleyDatum_rootSubgroupPoints_injective ht γ _),
    mem_frobeniusFixedSubring, pow_one]
  intro hdeg
  have hnd := congrArg Polynomial.natDegree hdeg
  rw [Polynomial.natDegree_X_pow] at hnd; simp at hnd

/-- Non-degenerate witness over `ZMod 5` for type `A₁`: the torus parameter `-1` gives a
nontrivial element of the character kernel and centralizes `D.rootTorusSubgroup (ZMod 5)`,
whereas the torus parameter `2` does not. -/
theorem exists_chevalleyRootToToral_centralizer_witness :
    let ht : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl
    let D := (DynkinType.A 1).scChevalleyDatum ht
    let sNeg : Fin (DynkinType.A 1).rank → (ZMod 5)ˣ := fun _ => -1
    let sTwo : Fin (DynkinType.A 1).rank → (ZMod 5)ˣ := fun _ => ZMod.unitOfCoprime 2 (by decide)
    D.torusPoints (ZMod 5) sNeg ≠ 1 ∧
    sNeg ∈ (TauCeti.torusCharacterHom (R := ZMod 5) D.coordinateRoot).ker ∧
    D.torusPoints (ZMod 5) sNeg ∈ (D.torusPoints (ZMod 5)).range ⊓
      Subgroup.centralizer (D.rootTorusSubgroup (ZMod 5) : Set (D.points (ZMod 5))) ∧
    sTwo ∉ (TauCeti.torusCharacterHom (R := ZMod 5) D.coordinateRoot).ker ∧
    D.torusPoints (ZMod 5) sTwo ∉
      Subgroup.centralizer (D.rootTorusSubgroup (ZMod 5) : Set (D.points (ZMod 5))) := by
  let ht : (DynkinType.A 1).Valid := DynkinType.valid_A.mpr le_rfl
  let D := (DynkinType.A 1).scChevalleyDatum ht
  let sNeg : Fin (DynkinType.A 1).rank → (ZMod 5)ˣ := fun _ => -1
  let sTwo : Fin (DynkinType.A 1).rank → (ZMod 5)ˣ := fun _ => ZMod.unitOfCoprime 2 (by decide)
  let i0 : Fin (DynkinType.A 1).rank := ⟨0, by decide⟩
  have hsub : Subsingleton (Fin (DynkinType.A 1).rank) :=
    ⟨fun a b => Fin.ext (by
      have ha : a.val < 1 := a.isLt; have hb : b.val < 1 := b.isLt; omega)⟩
  have hNegMem : sNeg ∈ (TauCeti.torusCharacterHom (R := ZMod 5) D.coordinateRoot).ker := by
    rw [MonoidHom.mem_ker]; funext γ
    rw [torusCharacterHom_apply, Pi.one_apply, scChevalleyDatum_coordinateRoot, torusCharacter_def,
      Finset.prod_eq_single i0 (fun b _ hb => absurd (Subsingleton.elim b _) hb)
        (fun h => absurd (Finset.mem_univ _) h)]
    let γ0 := (DynkinType.A 1).simpleIndex ht i0
    let γ1 := ((DynkinType.A 1).simplyConnectedRootDatum ht).reflectionPerm γ0 γ0
    have hne : γ1 ≠ γ0 := by
      intro heq
      have hval := congrArg (fun r => ((DynkinType.A 1).simplyConnectedRootDatum ht).root r i0) heq
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, Pi.neg_apply,
        root_simpleIndex, cartanMatrix_A] at hval
      simp only [CartanMatrix.A] at hval; change (-2 : ℤ) = 2 at hval; omega
    have hcase : γ = γ0 ∨ γ = γ1 := by
      have h0 : γ.val < 2 := γ.isLt; have h1 : γ0.val < 2 := γ0.isLt
      have h2 : γ1.val < 2 := γ1.isLt; have hne' : γ1.val ≠ γ0.val := fun h => hne (Fin.ext h)
      by_cases h : γ = γ0
      · exact Or.inl h
      · right; apply Fin.ext; have : γ.val ≠ γ0.val := fun hc => h (Fin.ext hc); omega
    have heven : Even (((DynkinType.A 1).simplyConnectedRootDatum ht).root γ i0) := by
      rcases hcase with rfl | rfl
      · rw [root_simpleIndex, cartanMatrix_A]; exact ⟨1, by decide⟩
      · rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, Pi.neg_apply,
          root_simpleIndex, cartanMatrix_A]; exact ⟨-1, by decide⟩
    obtain ⟨m, hm⟩ := heven; rw [hm, ← two_mul, zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]
  have hTwoNot : sTwo ∉ (TauCeti.torusCharacterHom (R := ZMod 5) D.coordinateRoot).ker := by
    intro hker
    have h0 := congrFun (MonoidHom.mem_ker.mp hker) ((DynkinType.A 1).simpleIndex ht i0)
    rw [torusCharacterHom_apply, Pi.one_apply, scChevalleyDatum_coordinateRoot,
      root_simpleIndex, cartanMatrix_A, torusCharacter_def,
      Finset.prod_eq_single i0 (fun b _ hb => absurd (Subsingleton.elim b _) hb)
        (fun h => absurd (Finset.mem_univ _) h)] at h0
    have hval := congrArg Units.val h0; simp only [sTwo, CartanMatrix.A, i0, Units.val_one] at hval
    exact absurd hval (by decide)
  refine ⟨?_, hNegMem, ?_, hTwoNot, ?_⟩
  · intro h1; have hne : ((-1 : (ZMod 5)ˣ) : ZMod 5) ≠ (1 : ZMod 5) := by decide
    have hs := D.torusPoints_injective (ZMod 5) (h1.trans (D.torusPoints (ZMod 5)).map_one.symm)
    exact hne (congrArg Units.val (congrFun hs i0))
  · rw [chevalleyRootToToral_characterKernel_exact D (ZMod 5)
      (fun γ => (DynkinType.A 1).scChevalleyDatum_rootSubgroupPoints_injective ht γ (ZMod 5))]
    exact ⟨sNeg, hNegMem, rfl⟩
  · intro hcent
    have hmem : D.torusPoints (ZMod 5) sTwo ∈ (D.torusPoints (ZMod 5)).range ⊓
        Subgroup.centralizer (D.rootTorusSubgroup (ZMod 5) : Set (D.points (ZMod 5))) :=
      ⟨⟨sTwo, rfl⟩, hcent⟩
    rw [chevalleyRootToToral_characterKernel_exact D (ZMod 5)
      (fun γ => (DynkinType.A 1).scChevalleyDatum_rootSubgroupPoints_injective ht γ (ZMod 5))]
      at hmem
    obtain ⟨s', hs', heq⟩ := hmem
    rw [← (D.torusPoints_injective (ZMod 5) heq)] at hTwoNot; exact hTwoNot hs'

end

end RepresentationTheory.ChevalleyAffineWeylInterop
