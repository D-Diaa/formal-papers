module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.Geometry.Manifold.Smoothable
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.EvenUnimodular
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeE.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.LowDimTopology.Plumbing.E8

import Mathlib.Topology.Instances.Irrational
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.SmallRankUnimodular

/-!
# Classification of Closed Simply Connected 4-Manifolds (Freedman and Donaldson)

This module develops the theory of integral intersection forms on closed oriented topological
`4`-manifolds and the stabilized Kirby–Siebenmann triangulation obstruction under standard Lean
axioms, states the open Smooth `4`-Dimensional Poincaré Conjecture as a pure `Prop` definition,
proves base-case witnesses and hypothesis-sharpness counterexamples under standard Lean axioms,
and registers the canonical published `megatheorem` pillars of Donaldson (1983, 1987) and Freedman
(1982) together with their `@[megatheorem_corollary]` consequences.

## Main definitions

- `PaperLib.LinearMap.BilinForm.descendTorsionFree`,
  `PaperLib.LinearMap.BilinForm.descendTorsionFreeIsometryEquiv`:
  torsion-free quotient descent of an integral bilinear form on `A ⧸ Submodule.torsion ℤ A`.
- `PaperLib.LinearMap.BilinForm.IsPosDefOnInt`, `PaperLib.LinearMap.BilinForm.IsNegDefOnInt`,
  `PaperLib.LinearMap.BilinForm.IsDefiniteOnInt`, `PaperLib.LinearMap.BilinForm.IsEvenInt`,
  `PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal`,
  `PaperLib.LinearMap.BilinForm.IsStandardNegDiagonal`,
  `PaperLib.LinearMap.BilinForm.IsStandardDefiniteDiagonal`: definiteness, parity, and standard
  diagonal predicates on `ℤ`-bilinear forms.
- `PaperLib.HomologicalOrientation.intersectionForm`,
  `PaperLib.HomologicalOrientation.torsionFreeIntersectionForm`: canonical cup-product intersection
  form `Q_M(α, β) = ⟨α ⌣ β, [M]⟩` and its torsion-free descent.
- `PaperLib.LowDimTopology.FourManifold.SmoothFourDimensionalPoincareConjecture`: the open Smooth
  `4`-Dimensional Poincaré Conjecture stated strictly as a `Prop` definition.
- `PaperLib.LowDimTopology.FourManifold.hyperbolicPlaneForm`: the indefinite even unimodular
  hyperbolic plane form `H`.
- `PaperLib.LowDimTopology.FourManifold.HasVanishingKirbySiebenmann`: vanishing of the
  Kirby–Siebenmann obstruction of a topological space `M`, encoded via smoothability of the
  stabilized `5`-manifold `M × ℝ`.

## Main results

- **Algebraic API & lattice bridges**:
  `PaperLib.LinearMap.BilinForm.isStandardPosDiagonal_iff_exists_basis`,
  `PaperLib.LinearMap.BilinForm.not_isStandardDefiniteDiagonal_of_isEvenInt_nontrivial`,
  `PaperLib.IntegralLattice.integralForm_isPosDefOnInt_iff`,
  `PaperLib.IntegralLattice.integralForm_isNegDefOnInt_iff`,
  `PaperLib.IntegralLattice.integralForm_isEvenInt_iff`,
  `PaperLib.IntegralLattice.integralForm_isStandardPosDiagonal_iff`, and
  `PaperLib.HomologicalOrientation.intersectionForm_eq_or_eq_neg_of_chartedSpace`.
- **Kirby–Siebenmann API (standard Lean axioms)** (in `PaperLib.LowDimTopology.FourManifold`):
  `hasVanishingKirbySiebenmann_iff`, `HasVanishingKirbySiebenmann.of_homeomorph`,
  `hasVanishingKirbySiebenmann_congr`, `hasVanishingKirbySiebenmann_of_isManifold`, and
  `hasVanishingKirbySiebenmann_of_isSmoothable`.
- **Base cases & sharpness counterexamples (standard Lean axioms)**
  (in `PaperLib.LowDimTopology.FourManifold`):
  `nonempty_diffeomorph_sphere_four_self`, `subsingleton_integralCohomology_two_sphere_four`,
  `isStandardPosDiagonal_intersectionForm_sphere_four`, `isEvenInt_intersectionForm_sphere_four`,
  `isStandardPosDiagonal_unitLattice`,
  `isStandardPosDiagonal_of_isPosDef_isUnimodular_finrank_le_five`,
  `not_isStandardPosDiagonal_typeE₈RootLattice`, `not_isStandardNegDiagonal_e8Plumbing`,
  `hyperbolicPlaneForm_not_isDefiniteOnInt`,
  `nontrivial_integralCohomology_two_complexProjectiveSpace_two`,
  `isEmpty_homeomorph_complexProjectiveSpace_two_sphere_four`, and
  `isEmpty_homeomorph_euclideanSpace_four_sphere_four`.
- **Canonical megatheorems & corollaries** (in `PaperLib.LowDimTopology.FourManifold`):
  `freedman_classification_homeomorph`, `donaldson_diagonalizability`,
  `freedman_classification_iff_kirbySiebenmann`, `freedman_classification_of_isSmoothable`,
  `freedman_kirbySiebenmann_iff_of_isEven`, `freedman_classification_even`,
  `freedman_classification_atMostTwo`, `donaldson_diagonalizability_negDef`,
  `donaldson_diagonalizability_definite`, `donaldson_not_isEven_of_definite_nontrivial`,
  `freedman_poincare_homeomorph`, and
  `smoothFourDimensionalPoincareConjecture_iff_subsingleton_integralCohomology_two`.

## Implementation notes

- Corresponds 1-to-1.
- All algebraic bilinear-form and `PaperLib.IntegralLattice` declarations are universe-polymorphic
  (`Type*`). The `4`-manifold intersection-form declarations and megatheorems fix `M : Type`
  (universe `0`) because upstream `TauCeti.TopCat.integralCohomology`, `TauCeti.TopCat.integralCup`,
  and `TauCeti.HomologicalOrientation.evalFundamentalClass` are pinned to `TopCat.{0}` / `Type 0`,
  and `TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4` places `M` in the universe
  of `EuclideanSpace ℝ (Fin 4)`.
- Closedness of a topological `4`-manifold is encoded via `[TopologicalSpace M] [T2Space M]
  [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]`, which automatically implies
  second-countability and metrizability (finitely many charts homeomorphic to open subsets of `ℝ⁴`
  cover `M`) and empty boundary.

## References

- M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. **17**
  (1982), no. 3, 357–453. DOI: `10.4310/jdg/1214437136`.
- M. H. Freedman and F. Quinn, *Topology of 4-Manifolds*, Princeton Mathematical Series **39**,
  Princeton University Press, Princeton, NJ, 1990. ISBN: `978-0-691-08577-7`.
- R. C. Kirby and L. C. Siebenmann, *Foundational Essays on Topological Manifolds, Smoothings,
  and Triangulations*, Annals of Mathematics Studies **88**, Princeton University Press,
  Princeton, NJ, 1977. ISBN: `978-0-691-08191-5`.
- S. K. Donaldson, *An application of gauge theory to four-dimensional topology*,
  J. Differential Geom. **18** (1983), no. 2, 279–315. DOI: `10.4310/jdg/1214437665`.
- S. K. Donaldson, *The orientation of Yang–Mills moduli spaces and 4-manifold topology*,
  J. Differential Geom. **26** (1987), no. 3, 397–428. DOI: `10.4310/jdg/1214441485`.
- S. K. Donaldson and P. B. Kronheimer, *The Geometry of Four-Manifolds*, Clarendon Press,
  Oxford, 1990. DOI: `10.1093/oso/9780198535539.001.0001`.
- R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics **20**, American Mathematical Society, Providence, RI, 1999.
  DOI: `10.1090/gsm/020`.
-/

public section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace PaperLib

/-! ## Integral Bilinear Forms and Torsion-Free Descent -/

namespace LinearMap.BilinForm

open _root_.LinearMap (BilinForm)
open _root_.LinearMap.BilinForm

section IntBilinForm

variable {A A₁ A₂ : Type*} [AddCommGroup A] [Module ℤ A]
  [AddCommGroup A₁] [Module ℤ A₁] [AddCommGroup A₂] [Module ℤ A₂]

private theorem apply_eq_zero_of_mem_torsion_left (B : BilinForm ℤ A) {x : A}
    (hx : x ∈ Submodule.torsion ℤ A) (y : A) : B x y = 0 := by
  obtain ⟨⟨c, hc⟩, hcx⟩ := hx
  have hcx' : c • x = 0 := (int_smul_eq_zsmul ‹Module ℤ A› c x).symm.trans hcx
  have h0 : c * B x y = 0 := by
    calc c * B x y = B (c • x) y := by rw [map_zsmul, _root_.LinearMap.smul_apply]; rfl
      _ = 0 := by rw [hcx', map_zero, _root_.LinearMap.zero_apply]
  exact (mul_eq_zero.mp h0).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hc)

private theorem apply_eq_zero_of_mem_torsion_right (B : BilinForm ℤ A) (x : A) {y : A}
    (hy : y ∈ Submodule.torsion ℤ A) : B x y = 0 := by
  obtain ⟨⟨c, hc⟩, hcy⟩ := hy
  have hcy' : c • y = 0 := (int_smul_eq_zsmul ‹Module ℤ A› c y).symm.trans hcy
  have h0 : c * B x y = 0 := by
    calc c * B x y = B x (c • y) := by rw [map_zsmul]; rfl
      _ = 0 := by rw [hcy', map_zero]
  exact (mul_eq_zero.mp h0).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp hc)

private def descendTorsionFreeRight (B : BilinForm ℤ A) :
    A →ₗ[ℤ] (A ⧸ Submodule.torsion ℤ A) →ₗ[ℤ] ℤ where
  toFun x := (Submodule.torsion ℤ A).liftQ (B x) fun _ hy ↦
    apply_eq_zero_of_mem_torsion_right B x hy
  map_add' x₁ x₂ := by
    ext q; induction q using Submodule.Quotient.induction_on with
    | H y => change B (x₁ + x₂) y = B x₁ y + B x₂ y; simp
  map_smul' c x := by
    ext q; induction q using Submodule.Quotient.induction_on with
    | H y =>
      change B (‹Module ℤ A›.smul c x) y = c * B x y
      exact (_root_.LinearMap.congr_fun (B.map_smul c x) y).trans (by simp)

/-- The canonical descent of an integral bilinear form `B : LinearMap.BilinForm ℤ A` to the
torsion-free quotient `A ⧸ Submodule.torsion ℤ A`. -/
def descendTorsionFree (B : BilinForm ℤ A) :
    BilinForm ℤ (A ⧸ Submodule.torsion ℤ A) :=
  (Submodule.torsion ℤ A).liftQ (descendTorsionFreeRight B) fun x hx ↦
    _root_.LinearMap.mem_ker.mpr <| by
      ext q; induction q using Submodule.Quotient.induction_on with
      | H y => exact apply_eq_zero_of_mem_torsion_left B hx y

/-- Evaluation of `descendTorsionFree B` on quotient classes recovers `B`. -/
@[simp, grind =]
theorem descendTorsionFree_mk (B : BilinForm ℤ A) (x y : A) :
    descendTorsionFree B (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y := (rfl)

/-- Symmetry of an integral bilinear form descends to its torsion-free quotient. -/
theorem IsSymm.descendTorsionFree {B : BilinForm ℤ A} (hB : B.IsSymm) :
    (descendTorsionFree B).IsSymm := ⟨fun x y ↦ by
  induction x using Submodule.Quotient.induction_on with
  | H x => induction y using Submodule.Quotient.induction_on with
    | H y => rw [descendTorsionFree_mk, descendTorsionFree_mk]; exact hB.eq x y⟩

/-- Negation commutes with torsion-free descent of an integral bilinear form. -/
@[simp]
theorem descendTorsionFree_neg (B : BilinForm ℤ A) :
    descendTorsionFree (-B) = -descendTorsionFree B := by
  ext x y; induction x using Submodule.Quotient.induction_on with
  | H x => induction y using Submodule.Quotient.induction_on with | H y => simp

/-- On a torsion-free `ℤ`-module, an integral bilinear form is canonically isometric to its
torsion-free quotient descent. -/
noncomputable def descendTorsionFreeIsometryEquiv
    (B : BilinForm ℤ A) [Module.IsTorsionFree ℤ A] :
    B.IsometryEquiv (descendTorsionFree B) :=
  have hbij : Function.Bijective (Submodule.torsion ℤ A).mkQ.toAddMonoidHom :=
    ⟨fun x y hxy ↦ by
      have hsub := (Submodule.Quotient.eq (Submodule.torsion ℤ A)).mp hxy
      rw [Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance, Submodule.mem_bot] at hsub
      exact sub_eq_zero.mp hsub, Submodule.Quotient.mk_surjective _⟩
  let eA := AddEquiv.ofBijective (Submodule.torsion ℤ A).mkQ.toAddMonoidHom hbij
  { toFun := Submodule.Quotient.mk, invFun := eA.symm
    left_inv := eA.left_inv, right_inv := eA.right_inv, map_add' := fun _ _ ↦ rfl
    map_smul' := fun c x ↦
      (congrArg Submodule.Quotient.mk (int_smul_eq_zsmul ‹Module ℤ A› c x)).trans
        (map_zsmul (Submodule.torsion ℤ A).mkQ.toAddMonoidHom c x)
    map_app' := fun x y ↦ descendTorsionFree_mk B x y }

/-- Evaluation of `descendTorsionFreeIsometryEquiv B` sends `x` to `Submodule.Quotient.mk x`. -/
@[simp]
theorem descendTorsionFreeIsometryEquiv_apply
    (B : BilinForm ℤ A) [Module.IsTorsionFree ℤ A] (x : A) :
    descendTorsionFreeIsometryEquiv B x = Submodule.Quotient.mk x := (rfl)

/-- An integral bilinear form `B` is positive definite if `B x x > 0` for every nonzero `x`. -/
def IsPosDefOnInt (B : BilinForm ℤ A) : Prop := ∀ x : A, x ≠ 0 → 0 < B x x

/-- Definitional characterization of `IsPosDefOnInt`. -/
@[grind =]
theorem isPosDefOnInt_iff (B : BilinForm ℤ A) :
    IsPosDefOnInt B ↔ ∀ x : A, x ≠ 0 → 0 < B x x := Iff.rfl

/-- An integral bilinear form `B` is negative definite if `B x x < 0` for every nonzero `x`. -/
def IsNegDefOnInt (B : BilinForm ℤ A) : Prop := ∀ x : A, x ≠ 0 → B x x < 0

/-- Definitional characterization of `IsNegDefOnInt`. -/
@[grind =]
theorem isNegDefOnInt_iff (B : BilinForm ℤ A) :
    IsNegDefOnInt B ↔ ∀ x : A, x ≠ 0 → B x x < 0 := Iff.rfl

/-- An integral bilinear form `B` is definite if it is positive definite or negative definite. -/
def IsDefiniteOnInt (B : BilinForm ℤ A) : Prop := IsPosDefOnInt B ∨ IsNegDefOnInt B

/-- Definitional characterization of `IsDefiniteOnInt`. -/
@[simp, grind =]
theorem isDefiniteOnInt_iff (B : BilinForm ℤ A) :
    IsDefiniteOnInt B ↔ IsPosDefOnInt B ∨ IsNegDefOnInt B := Iff.rfl

/-- An integral bilinear form `B` is even if `B x x` is an even integer for every `x`. -/
def IsEvenInt (B : BilinForm ℤ A) : Prop := ∀ x : A, Even (B x x)

/-- Definitional characterization of `IsEvenInt`. -/
@[grind =]
theorem isEvenInt_iff (B : BilinForm ℤ A) :
    IsEvenInt B ↔ ∀ x : A, Even (B x x) := Iff.rfl

/-- An integral bilinear form `B` is standard positive diagonal if it is isometric to the
standard unit lattice `I_n` for some `n : ℕ`. -/
def IsStandardPosDiagonal (B : BilinForm ℤ A) : Prop :=
  ∃ n : ℕ, Nonempty (B.IsometryEquiv (TauCeti.IntegralLattice.unitLattice (Fin n)).integralForm)

/-- Definitional unfolding of `IsStandardPosDiagonal`. -/
theorem isStandardPosDiagonal_def (B : BilinForm ℤ A) :
    IsStandardPosDiagonal B =
      ∃ n : ℕ,
        Nonempty (B.IsometryEquiv (TauCeti.IntegralLattice.unitLattice (Fin n)).integralForm) :=
  (rfl)

/-- An integral bilinear form `B` is standard negative diagonal if `-B` is standard positive
diagonal. -/
def IsStandardNegDiagonal (B : BilinForm ℤ A) : Prop := IsStandardPosDiagonal (-B)

/-- Definitional unfolding of `IsStandardNegDiagonal`. -/
theorem isStandardNegDiagonal_def (B : BilinForm ℤ A) :
    IsStandardNegDiagonal B = IsStandardPosDiagonal (-B) := (rfl)

/-- An integral bilinear form `B` is standard definite diagonal if it is standard positive diagonal
or standard negative diagonal. -/
def IsStandardDefiniteDiagonal (B : BilinForm ℤ A) : Prop :=
  IsStandardPosDiagonal B ∨ IsStandardNegDiagonal B

/-- Definitional unfolding of `IsStandardDefiniteDiagonal`. -/
theorem isStandardDefiniteDiagonal_def (B : BilinForm ℤ A) :
    IsStandardDefiniteDiagonal B = (IsStandardPosDiagonal B ∨ IsStandardNegDiagonal B) := (rfl)

private theorem unitLattice_integralForm_basis (n : ℕ) (i j : Fin n) :
    (TauCeti.IntegralLattice.unitLattice (Fin n)).integralForm
        (TauCeti.IntegralLattice.unitLatticeBasis (Fin n) i)
        (TauCeti.IntegralLattice.unitLatticeBasis (Fin n) j) =
      if i = j then 1 else 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [TauCeti.IntegralLattice.integralForm_cast,
    TauCeti.IntegralLattice.coe_unitLatticeBasis_apply,
    TauCeti.IntegralLattice.coe_unitLatticeBasis_apply,
    TauCeti.IntegralLattice.unitLattice_form_apply]
  by_cases hij : i = j
  · subst hij; simp [Pi.basisFun_apply, Pi.single_apply]
  · simp [hij, Ne.symm hij, Pi.basisFun_apply, Pi.single_apply]

/-- An integral bilinear form is standard positive diagonal if and only if the underlying
`ℤ`-module admits a finite orthonormal basis. -/
theorem isStandardPosDiagonal_iff_exists_basis (B : BilinForm ℤ A) :
    IsStandardPosDiagonal B ↔
      ∃ (n : ℕ) (b : Module.Basis (Fin n) ℤ A),
        ∀ i j, B (b i) (b j) = if i = j then 1 else 0 := by
  constructor
  · rintro ⟨n, ⟨e⟩⟩
    refine ⟨n, (TauCeti.IntegralLattice.unitLatticeBasis (Fin n)).map e.toLinearEquiv.symm,
      fun i j ↦ ?_⟩
    have hmap := e.map_app
      (e.toLinearEquiv.symm (TauCeti.IntegralLattice.unitLatticeBasis (Fin n) j))
      (e.toLinearEquiv.symm (TauCeti.IntegralLattice.unitLatticeBasis (Fin n) i))
    simp only [Module.Basis.map_apply, ← IsometryEquiv.coe_toLinearEquiv,
      LinearEquiv.apply_symm_apply] at hmap ⊢
    rw [← hmap, unitLattice_integralForm_basis]
  · rintro ⟨n, b, hb⟩
    let eLin : A ≃ₗ[ℤ] TauCeti.IntegralLattice.unitLattice (Fin n) :=
      b.equiv (TauCeti.IntegralLattice.unitLatticeBasis (Fin n)) (Equiv.refl (Fin n))
    have hcomp :
        (TauCeti.IntegralLattice.unitLattice (Fin n)).integralForm.comp
          eLin.toLinearMap eLin.toLinearMap = B := by
      apply BilinForm.ext_basis b
      intro i j
      simp only [BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, eLin,
        Module.Basis.equiv_apply, Equiv.refl_apply, unitLattice_integralForm_basis, hb]
    exact ⟨n, ⟨{ toLinearEquiv := eLin
                 map_app' := fun x y ↦ DFunLike.congr_fun (DFunLike.congr_fun hcomp x) y }⟩⟩

/-- Negating an integral bilinear form swaps positive definiteness and negative definiteness. -/
theorem isNegDefOnInt_neg_iff (B : BilinForm ℤ A) :
    IsNegDefOnInt (-B) ↔ IsPosDefOnInt B := by
  simp [isNegDefOnInt_iff, isPosDefOnInt_iff, _root_.LinearMap.neg_apply]

/-- Negating an integral bilinear form swaps negative definiteness and positive definiteness. -/
theorem isPosDefOnInt_neg_iff (B : BilinForm ℤ A) :
    IsPosDefOnInt (-B) ↔ IsNegDefOnInt B := by
  simp [isPosDefOnInt_iff, isNegDefOnInt_iff, _root_.LinearMap.neg_apply]

/-- Definiteness of an integral bilinear form is invariant under negation. -/
theorem isDefiniteOnInt_neg_iff (B : BilinForm ℤ A) :
    IsDefiniteOnInt (-B) ↔ IsDefiniteOnInt B := by
  rw [isDefiniteOnInt_iff, isDefiniteOnInt_iff, isPosDefOnInt_neg_iff, isNegDefOnInt_neg_iff,
    or_comm]

/-- Evenness of an integral bilinear form is invariant under negation. -/
theorem isEvenInt_neg_iff (B : BilinForm ℤ A) : IsEvenInt (-B) ↔ IsEvenInt B := by
  simp [isEvenInt_iff, _root_.LinearMap.neg_apply, even_neg]

/-- `-B` is standard positive diagonal iff `B` is standard negative diagonal. -/
theorem isStandardPosDiagonal_neg_iff (B : BilinForm ℤ A) :
    IsStandardPosDiagonal (-B) ↔ IsStandardNegDiagonal B := Iff.rfl

/-- `-B` is standard negative diagonal iff `B` is standard positive diagonal. -/
theorem isStandardNegDiagonal_neg_iff (B : BilinForm ℤ A) :
    IsStandardNegDiagonal (-B) ↔ IsStandardPosDiagonal B := by
  rw [isStandardNegDiagonal_def, neg_neg]

/-- Negating both sides of a bilinear-form isometry yields an isometry of the negated forms. -/
def IsometryEquiv.neg {B₁ : BilinForm ℤ A₁} {B₂ : BilinForm ℤ A₂}
    (e : B₁.IsometryEquiv B₂) : (-B₁).IsometryEquiv (-B₂) where
  toLinearEquiv := e.toLinearEquiv
  map_app' x y := by simp only [_root_.LinearMap.neg_apply]; exact congrArg Neg.neg (e.map_app y x)

/-- Underlying map of `IsometryEquiv.neg e` coincides with `e`. -/
@[simp]
theorem IsometryEquiv.neg_apply {B₁ : BilinForm ℤ A₁} {B₂ : BilinForm ℤ A₂}
    (e : B₁.IsometryEquiv B₂) (x : A₁) : IsometryEquiv.neg e x = e x := (rfl)

section IsometryInvariance

variable {B₁ : BilinForm ℤ A₁} {B₂ : BilinForm ℤ A₂}

/-- Positive definiteness is invariant under isometry of integral bilinear forms. -/
theorem IsometryEquiv.isPosDefOnInt_iff (e : B₁.IsometryEquiv B₂) :
    IsPosDefOnInt B₁ ↔ IsPosDefOnInt B₂ := by
  refine ⟨fun h y hy ↦ ?_, fun h x hx ↦ ?_⟩
  · simpa [← e.map_app (e.symm y) (e.symm y)] using
      h (e.symm y) fun h0 ↦ hy (by simpa using congrArg e h0)
  · simpa [e.map_app x x] using h (e x) fun h0 ↦ hx (by simpa using congrArg e.symm h0)

/-- Negative definiteness is invariant under isometry of integral bilinear forms. -/
theorem IsometryEquiv.isNegDefOnInt_iff (e : B₁.IsometryEquiv B₂) :
    IsNegDefOnInt B₁ ↔ IsNegDefOnInt B₂ := by
  rw [← isPosDefOnInt_neg_iff, ← isPosDefOnInt_neg_iff]
  exact IsometryEquiv.isPosDefOnInt_iff (IsometryEquiv.neg e)

/-- Definiteness is invariant under isometry of integral bilinear forms. -/
theorem IsometryEquiv.isDefiniteOnInt_iff (e : B₁.IsometryEquiv B₂) :
    IsDefiniteOnInt B₁ ↔ IsDefiniteOnInt B₂ :=
  or_congr (IsometryEquiv.isPosDefOnInt_iff e) (IsometryEquiv.isNegDefOnInt_iff e)

/-- Evenness is invariant under isometry of integral bilinear forms. -/
theorem IsometryEquiv.isEvenInt_iff (e : B₁.IsometryEquiv B₂) :
    IsEvenInt B₁ ↔ IsEvenInt B₂ :=
  ⟨fun h y ↦ by simpa [← e.map_app (e.symm y) (e.symm y)] using h (e.symm y),
    fun h x ↦ by simpa [e.map_app x x] using h (e x)⟩

/-- Standard positive diagonalizability is invariant under isometry of integral bilinear forms. -/
theorem IsometryEquiv.isStandardPosDiagonal_iff (e : B₁.IsometryEquiv B₂) :
    IsStandardPosDiagonal B₁ ↔ IsStandardPosDiagonal B₂ :=
  ⟨fun ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.symm.trans f⟩⟩, fun ⟨n, ⟨f⟩⟩ ↦ ⟨n, ⟨e.trans f⟩⟩⟩

/-- Standard negative diagonalizability is invariant under isometry of integral bilinear forms. -/
theorem IsometryEquiv.isStandardNegDiagonal_iff (e : B₁.IsometryEquiv B₂) :
    IsStandardNegDiagonal B₁ ↔ IsStandardNegDiagonal B₂ :=
  IsometryEquiv.isStandardPosDiagonal_iff (IsometryEquiv.neg e)

/-- Standard definite diagonalizability is invariant under isometry of integral bilinear forms. -/
theorem IsometryEquiv.isStandardDefiniteDiagonal_iff (e : B₁.IsometryEquiv B₂) :
    IsStandardDefiniteDiagonal B₁ ↔ IsStandardDefiniteDiagonal B₂ :=
  or_congr (IsometryEquiv.isStandardPosDiagonal_iff e) (IsometryEquiv.isStandardNegDiagonal_iff e)

end IsometryInvariance

/-- Every integral bilinear form on a subsingleton module is standard positive diagonal (rank
`0`). -/
theorem isStandardPosDiagonal_of_subsingleton [Subsingleton A] (B : BilinForm ℤ A) :
    IsStandardPosDiagonal B :=
  (isStandardPosDiagonal_iff_exists_basis B).mpr
    ⟨0, Module.Basis.empty A, fun i ↦ Fin.elim0 i⟩

/-- A nontrivial even integral bilinear form can never be standard definite diagonal, since a
standard diagonal form of positive rank attains `±1`. -/
theorem not_isStandardDefiniteDiagonal_of_isEvenInt_nontrivial [Nontrivial A]
    {B : BilinForm ℤ A} (hEven : IsEvenInt B) :
    ¬ IsStandardDefiniteDiagonal B := by
  have not_pos : ∀ {B' : BilinForm ℤ A}, IsEvenInt B' → ¬ IsStandardPosDiagonal B' := by
    intro B' hE hDiag
    obtain ⟨n, b, hb⟩ := (isStandardPosDiagonal_iff_exists_basis B').mp hDiag
    have hn : 0 < n := by
      by_contra h0; obtain rfl : n = 0 := by omega
      obtain ⟨x, hx⟩ := exists_ne (0 : A); exact hx (by rw [← b.sum_repr x]; simp)
    have h1 : B' (b ⟨0, hn⟩) (b ⟨0, hn⟩) = 1 := by simpa using hb ⟨0, hn⟩ ⟨0, hn⟩
    obtain ⟨k, hk⟩ := h1 ▸ hE (b ⟨0, hn⟩); omega
  rintro (hPos | hNeg)
  · exact not_pos hEven hPos
  · exact not_pos ((isEvenInt_neg_iff B).mpr hEven) hNeg

end IntBilinForm

end LinearMap.BilinForm

/-! ## Bridge to `TauCeti.IntegralLattice` -/

namespace IntegralLattice

open TauCeti (IntegralLattice)
open TauCeti.IntegralLattice

section Bridge

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V)

/-- Every integral lattice carrier is torsion-free over `ℤ`. -/
theorem isTorsionFree_carrier : Module.IsTorsionFree ℤ L := by
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a x hax ↦ ?_
  have hv : a • (x : V) = 0 := congrArg Subtype.val hax
  rw [← Int.cast_smul_eq_zsmul ℚ] at hv
  exact (smul_eq_zero.mp hv).imp Int.cast_eq_zero.mp Subtype.ext

private theorem exists_pos_sq_mul_form {v : V} (hv : v ≠ 0) :
    ∃ (x : L) (q : ℚ), x ≠ 0 ∧ 0 < q ∧ (L.integralForm x x : ℚ) = q * L.form v v := by
  obtain ⟨c, hc0, hcv⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ L.carrier
    (Submodule.IsFullLattice.span_eq_top (A := ℚ) (M := L.carrier)) v
  have hx0 : (⟨c • v, hcv⟩ : L) ≠ 0 := fun hx ↦ by
    have hv0 : c • v = 0 := congrArg Subtype.val hx
    rw [← Int.cast_smul_eq_zsmul ℚ] at hv0
    exact hv ((smul_eq_zero.mp hv0).resolve_left (Int.cast_ne_zero.mpr hc0))
  refine ⟨⟨c • v, hcv⟩, (c : ℚ) ^ 2, hx0, sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hc0), ?_⟩
  rw [L.integralForm_cast]
  change L.form (c • v) (c • v) = (c : ℚ) ^ 2 * L.form v v
  rw [← Int.cast_smul_eq_zsmul ℚ c v]
  simp only [map_smul, _root_.LinearMap.smul_apply, smul_eq_mul]; ring

/-- `L.integralForm` is positive definite over `ℤ` iff `L` is positive definite. -/
theorem integralForm_isPosDefOnInt_iff :
    PaperLib.LinearMap.BilinForm.IsPosDefOnInt L.integralForm ↔ L.IsPosDef := by
  rw [PaperLib.LinearMap.BilinForm.isPosDefOnInt_iff, L.isPosDef_iff]
  refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ Int.cast_pos.mp
    (by rw [L.integralForm_cast]; exact h x fun h0 ↦ hx (Subtype.ext h0))⟩
  obtain ⟨x, q, hx0, hq, hscale⟩ := exists_pos_sq_mul_form L hv
  exact pos_of_mul_pos_right (hscale ▸ Int.cast_pos.mpr (h x hx0)) hq.le

/-- `L.integralForm` is negative definite over `ℤ` iff `L` is negative definite. -/
theorem integralForm_isNegDefOnInt_iff :
    PaperLib.LinearMap.BilinForm.IsNegDefOnInt L.integralForm ↔ L.IsNegDef := by
  rw [PaperLib.LinearMap.BilinForm.isNegDefOnInt_iff, L.isNegDef_iff]
  refine ⟨fun h v hv ↦ ?_, fun h x hx ↦ Int.cast_lt_zero.mp
    (by rw [L.integralForm_cast]; exact h x fun h0 ↦ hx (Subtype.ext h0))⟩
  obtain ⟨x, q, hx0, hq, hscale⟩ := exists_pos_sq_mul_form L hv
  exact neg_of_mul_neg_right (hscale ▸ Int.cast_lt_zero.mpr (h x hx0)) hq.le

/-- `L.integralForm` is even over `ℤ` iff `L` is an even integral lattice. -/
theorem integralForm_isEvenInt_iff :
    PaperLib.LinearMap.BilinForm.IsEvenInt L.integralForm ↔ L.IsEven := by
  rw [PaperLib.LinearMap.BilinForm.isEvenInt_iff, L.isEven_iff_forall_norm]
  exact forall_congr' fun x ↦ by rw [← L.integralNorm_apply, L.even_integralNorm_iff]

/-- `L.integralForm` is standard positive diagonal iff `L` is isometric to a unit lattice `I_n`. -/
theorem integralForm_isStandardPosDiagonal_iff :
    PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal L.integralForm ↔
      ∃ n : ℕ, Nonempty (IntegralLattice.Isometry L (unitLattice (Fin n))) :=
  ⟨fun ⟨n, ⟨e⟩⟩ ↦ ⟨n, ⟨Isometry.ofCarrierEquiv e.toLinearEquiv fun x y ↦ e.map_app y x⟩⟩,
    fun ⟨n, ⟨e⟩⟩ ↦ ⟨n, ⟨{ toLinearEquiv := e.carrierEquiv
                          map_app' := fun x y ↦ e.carrierEquiv_map_integralForm x y }⟩⟩⟩

end Bridge

end IntegralLattice

/-! ## Canonical 4-Manifold Intersection Form -/

namespace HomologicalOrientation

section IntersectionForm

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- **The integral intersection form of a closed oriented topological `4`-manifold.**
For a homological orientation `o` of `M`, the pairing `Q_M(α, β) = ⟨α ⌣ β, [M]⟩` on
`H²(M; ℤ)`. -/
noncomputable def intersectionForm
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    _root_.LinearMap.BilinForm ℤ ((TopCat.of M).integralCohomology 2) :=
  _root_.LinearMap.mk₂ ℤ
    (fun α β ↦ o.evalFundamentalClass (finrank_euclideanSpace_fin (n := 4)) (ModuleCat.of ℤ ℤ)
      (ContinuousMap.id M) ((TopCat.of M).integralCup 2 2 4 rfl α β))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- Evaluation formula for `intersectionForm o α β`. -/
@[simp]
theorem intersectionForm_apply
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (α β : (TopCat.of M).integralCohomology 2) :
    intersectionForm o α β =
      o.evalFundamentalClass (finrank_euclideanSpace_fin (n := 4)) (ModuleCat.of ℤ ℤ)
        (ContinuousMap.id M) ((TopCat.of M).integralCup 2 2 4 rfl α β) := (rfl)

/-- The intersection form of a closed oriented `4`-manifold is symmetric, by graded commutativity
of the integral cup product in degree `2`. -/
theorem intersectionForm_isSymm
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    (intersectionForm o).IsSymm := ⟨fun α β ↦ by
  rw [intersectionForm_apply, intersectionForm_apply,
    (TopCat.of M).integralCup_gradedComm (p := 2) (q := 2) (n := 4) rfl rfl α β]
  have hsign : (-1 : ℤ) ^ (2 * 2) = 1 := by norm_num
  rw [hsign, one_zsmul]⟩

/-- Reversing the homological orientation negates the intersection form. -/
@[simp]
theorem intersectionForm_neg
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    intersectionForm (-o) = -intersectionForm o := by
  ext α β; simp [intersectionForm_apply, o.evalFundamentalClass_neg]

/-- The torsion-free intersection form on `H²(M; ℤ) / Tors(H²(M; ℤ))`. -/
noncomputable def torsionFreeIntersectionForm
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    _root_.LinearMap.BilinForm ℤ
      ((TopCat.of M).integralCohomology 2 ⧸
        Submodule.torsion ℤ ((TopCat.of M).integralCohomology 2)) :=
  PaperLib.LinearMap.BilinForm.descendTorsionFree (intersectionForm o)

/-- Definitional characterization of `torsionFreeIntersectionForm o`. -/
theorem torsionFreeIntersectionForm_def
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    torsionFreeIntersectionForm o =
      PaperLib.LinearMap.BilinForm.descendTorsionFree (intersectionForm o) := (rfl)

/-- Evaluation of `torsionFreeIntersectionForm o` on quotient classes recovers
`intersectionForm o`. -/
@[simp, grind =]
theorem torsionFreeIntersectionForm_mk
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (α β : (TopCat.of M).integralCohomology 2) :
    torsionFreeIntersectionForm o (Submodule.Quotient.mk α) (Submodule.Quotient.mk β) =
      intersectionForm o α β := (rfl)

/-- The torsion-free intersection form of a closed oriented `4`-manifold is symmetric. -/
theorem torsionFreeIntersectionForm_isSymm
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    (torsionFreeIntersectionForm o).IsSymm :=
  PaperLib.LinearMap.BilinForm.IsSymm.descendTorsionFree (intersectionForm_isSymm o)

/-- Reversing the homological orientation negates the torsion-free intersection form. -/
@[simp]
theorem torsionFreeIntersectionForm_neg
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4) :
    torsionFreeIntersectionForm (-o) = -torsionFreeIntersectionForm o := by
  rw [torsionFreeIntersectionForm_def, intersectionForm_neg,
    PaperLib.LinearMap.BilinForm.descendTorsionFree_neg, torsionFreeIntersectionForm_def]

end IntersectionForm

/-- **Atlas-independence of the `4`-manifold intersection form (up to orientation sign).**
For any compact connected Hausdorff space `M` equipped with two `4`-manifold atlases `c₁` and `c₂`
and corresponding homological orientations `o₁` and `o₂`, the resulting intersection forms agree up
to sign: `Q_{o₂} = Q_{o₁}` or `Q_{o₂} = -Q_{o₁}`. -/
theorem intersectionForm_eq_or_eq_neg_of_chartedSpace
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (c₁ c₂ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) M)
    (o₁ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₁ 4)
    (o₂ : @TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) _ _ _ _ _ c₂ 4) :
    @intersectionForm M _ _ _ c₂ o₂ = @intersectionForm M _ _ _ c₁ o₁ ∨
      @intersectionForm M _ _ _ c₂ o₂ = -@intersectionForm M _ _ _ c₁ o₁ := by
  let E := EuclideanSpace ℝ (Fin 4)
  have hd : Module.finrank ℝ E = 4 := finrank_euclideanSpace_fin (n := 4)
  let e₁ := @TauCeti.HomologicalOrientation.fundamentalClassEquiv M E _ _ _ _ _ c₁ 4 o₁ hd _ _
  let e₂ := @TauCeti.HomologicalOrientation.fundamentalClassEquiv M E _ _ _ _ _ c₂ 4 o₂ hd _ _
  let φ : ℤ ≃ₗ[ℤ] ℤ := e₂.trans e₁.symm
  have hmul : φ.symm 1 * φ 1 = 1 := by
    have h1 := φ.symm_apply_apply (1 : ℤ)
    have hlin : φ.symm (φ 1) = φ 1 • φ.symm 1 := by simpa using φ.symm.map_smul (φ 1) (1 : ℤ)
    rw [hlin, smul_eq_mul, mul_comm] at h1; exact h1
  have hfund : @TauCeti.HomologicalOrientation.fundamentalClass M E _ _ _ _ _ c₂ 4 o₂ hd _ =
      φ 1 • @TauCeti.HomologicalOrientation.fundamentalClass M E _ _ _ _ _ c₁ 4 o₁ hd _ := by
    have h1 : e₂ 1 = e₁ (φ 1) := by simp [φ]
    have he₁ := @TauCeti.HomologicalOrientation.fundamentalClassEquiv_apply M E _ _ _ _ _ c₁ 4 o₁
      hd _ _ (φ 1)
    have he₂ : e₂ 1 = @TauCeti.HomologicalOrientation.fundamentalClass M E _ _ _ _ _ c₂ 4 o₂
        hd _ := by
      rw [@TauCeti.HomologicalOrientation.fundamentalClassEquiv_apply M E _ _ _ _ _ c₂ 4 o₂
        hd _ _ 1, one_zsmul]
    rw [← he₂, h1, he₁]
  have hmap : @TauCeti.HomologicalOrientation.mapFundamentalClass M E _ _ _ _ _ c₂ 4 o₂ hd _ M _
        (ContinuousMap.id M) =
      φ 1 • @TauCeti.HomologicalOrientation.mapFundamentalClass M E _ _ _ _ _ c₁ 4 o₁ hd _ M _
        (ContinuousMap.id M) := by
    rw [@TauCeti.HomologicalOrientation.mapFundamentalClass_id M E _ _ _ _ _ c₂ 4 o₂,
      @TauCeti.HomologicalOrientation.mapFundamentalClass_id M E _ _ _ _ _ c₁ 4 o₁]; exact hfund
  have heval : ∀ (α β : (TopCat.of M).integralCohomology 2),
      @intersectionForm M _ _ _ c₂ o₂ α β =
        φ 1 * @intersectionForm M _ _ _ c₁ o₁ α β := fun α β ↦ by
    rw [@intersectionForm_apply M _ _ _ c₂ o₂, @intersectionForm_apply M _ _ _ c₁ o₁,
      @TauCeti.HomologicalOrientation.evalFundamentalClass_apply M E _ _ _ _ _ c₂ _ 4 o₂,
      @TauCeti.HomologicalOrientation.evalFundamentalClass_apply M E _ _ _ _ _ c₁ _ 4 o₁,
      hmap, map_zsmul]; rfl
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with ⟨_, hφ⟩ | ⟨_, hφ⟩
  · left; ext α β; rw [heval α β, hφ, one_mul]
  · right; ext α β; rw [heval α β, hφ, neg_one_mul]; rfl

end HomologicalOrientation

/-! ## Open Conjecture: Smooth 4-Dimensional Poincaré Conjecture -/

namespace LowDimTopology.FourManifold

open TauCeti

/-- **The Smooth `4`-Dimensional Poincaré Conjecture** (open problem; strictly a `Prop` definition,
never a `megatheorem`): every closed simply connected smooth `4`-manifold homeomorphic to the
standard `4`-sphere `S⁴` is smoothly diffeomorphic to `S⁴`. -/
def SmoothFourDimensionalPoincareConjecture : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M],
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
      Nonempty (M ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

/-- Definitional unfolding of `SmoothFourDimensionalPoincareConjecture`. -/
theorem smoothFourDimensionalPoincareConjecture_def :
    SmoothFourDimensionalPoincareConjecture =
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M],
        Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
          Nonempty (M ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := (rfl)

/-- Characterization of `SmoothFourDimensionalPoincareConjecture`. -/
theorem smoothFourDimensionalPoincareConjecture_iff :
    SmoothFourDimensionalPoincareConjecture ↔
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M],
        Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
          Nonempty (M ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := Iff.rfl

/-- Base-case witness under standard Lean axioms: the standard smooth `4`-sphere satisfies the
conclusion of the Smooth `4`-Dimensional Poincaré Conjecture via the identity diffeomorphism. -/
theorem nonempty_diffeomorph_sphere_four_self :
    Nonempty
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  ⟨Diffeomorph.refl (𝓡 4) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∞⟩

/-! ## Base-Case Witnesses and Sharpness Counterexamples (Standard Lean Axioms) -/

section StandardAxiomsWitnesses

private noncomputable def integralCohomologyTwoEquivOfHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    (TopCat.of Y).integralCohomology 2 ≃ₗ[ℤ] (TopCat.of X).integralCohomology 2 :=
  ((singularCohomologyFunctor (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) 2).mapIso
    (TopCat.isoOfHomeo e).op).toLinearEquiv

/-- The second integral singular cohomology of the `4`-sphere `S⁴` is trivial. -/
theorem subsingleton_integralCohomology_two_sphere_four :
    Subsingleton
      ((TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).integralCohomology 2) := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have : Module.Free ℤ R := Module.Free.of_equiv ULift.moduleEquiv.symm
  have : Module.Projective ℤ R := Module.Projective.of_free
  have : ∀ n : ℕ, Projective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj R).obj
        (TopCat.sphere.{0} 4)) := fun n ↦ by
    have := ModuleCat.free_singularHomology_sphere R 4 n
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  let eUCT := (TopCat.sphere.{0} 4).singularKroneckerEquivOfProjectiveHomology
    R (ModuleCat.of ℤ ℤ) 2
  have : Subsingleton
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj R).obj
        (TopCat.sphere.{0} 4) ⟶ ModuleCat.of ℤ ℤ) :=
    ⟨(isZero_singularHomologyFunctor_topCatSphere_of_ne R (n := 4) (q := 1) (by omega)).eq_of_src⟩
  have : Subsingleton ((TopCat.sphere.{0} 4).integralCohomology 2) := eUCT.toEquiv.subsingleton
  let eHomeo : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₜ TopCat.sphere.{0} 4 :=
    (sphereHomeomorphOfFinrankEq
      (finrank_euclideanSpace_fin.trans (finrank_euclideanSpace_ulift_fin.{0} 5).symm)).trans
      (diskBoundaryHomeomorph 5).symm
  exact (integralCohomologyTwoEquivOfHomeomorph eHomeo).symm.toEquiv.subsingleton

/-- For any homological orientation of `S⁴`, its intersection form is standard positive diagonal. -/
theorem isStandardPosDiagonal_intersectionForm_sphere_four
    (o : TauCeti.HomologicalOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (EuclideanSpace ℝ (Fin 4)) 4) :
    PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal
      (PaperLib.HomologicalOrientation.intersectionForm o) := by
  have := subsingleton_integralCohomology_two_sphere_four
  exact PaperLib.LinearMap.BilinForm.isStandardPosDiagonal_of_subsingleton _

/-- For any homological orientation of `S⁴`, its intersection form is even. -/
theorem isEvenInt_intersectionForm_sphere_four
    (o : TauCeti.HomologicalOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
      (EuclideanSpace ℝ (Fin 4)) 4) :
    PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o) := fun x ↦ by
  have := subsingleton_integralCohomology_two_sphere_four
  rw [Subsingleton.elim x 0, map_zero]; exact Even.zero

/-- The integral form of every standard unit lattice `I_n` is standard positive diagonal. -/
theorem isStandardPosDiagonal_unitLattice (n : ℕ) :
    PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal
      (TauCeti.IntegralLattice.unitLattice (Fin n)).integralForm :=
  ⟨n, ⟨_root_.LinearMap.BilinForm.IsometryEquiv.refl _⟩⟩

/-- Algebraic base case of diagonalizability under standard Lean axioms: every positive definite
unimodular integral lattice of rank at most `5` has standard positive diagonal integral form. -/
theorem isStandardPosDiagonal_of_isPosDef_isUnimodular_finrank_le_five
    {V : Type*} [AddCommGroup V] [Module ℚ V] (L : TauCeti.IntegralLattice V)
    (hPos : L.IsPosDef) (hU : L.IsUnimodular) (hrank : Module.finrank ℤ L ≤ 5) :
    PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal L.integralForm := by
  obtain ⟨e⟩ := hPos.nonempty_isometry_unitLattice_of_isUnimodular_of_finrank_le_five hU hrank
  exact (PaperLib.IntegralLattice.integralForm_isStandardPosDiagonal_iff L).mpr
    ⟨Module.finrank ℤ L, ⟨e.symm⟩⟩

private theorem nontrivial_typeE₈RootLattice :
    Nontrivial TauCeti.IntegralLattice.typeE₈RootLattice := by
  have hmem : TauCeti.IntegralLattice.typeE₈SimpleRoot 0 ∈
      TauCeti.IntegralLattice.typeE₈RootLattice.carrier :=
    (TauCeti.IntegralLattice.mem_typeE₈RootLattice_carrier_iff _).mpr fun i ↦
      ⟨if i = 0 then 1 else 0, by simp [TauCeti.IntegralLattice.typeE₈SimpleRoot_apply]⟩
  refine ⟨⟨_, hmem⟩, 0, fun h ↦ ?_⟩
  have h0 : TauCeti.IntegralLattice.typeE₈SimpleRoot 0 0 = 0 :=
    congrFun (congrArg Subtype.val h) 0
  simp [TauCeti.IntegralLattice.typeE₈SimpleRoot_apply] at h0

/-- Sharpness witness for Donaldson's theorem: the positive definite unimodular `E₈` root lattice
is not standard positive diagonal. -/
theorem not_isStandardPosDiagonal_typeE₈RootLattice :
    ¬ PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal
        TauCeti.IntegralLattice.typeE₈RootLattice.integralForm := by
  have := nontrivial_typeE₈RootLattice
  exact fun hPos ↦
    PaperLib.LinearMap.BilinForm.not_isStandardDefiniteDiagonal_of_isEvenInt_nontrivial
      ((PaperLib.IntegralLattice.integralForm_isEvenInt_iff _).mpr
        TauCeti.IntegralLattice.isEven_typeE₈RootLattice) (Or.inl hPos)

/-- Sharpness witness for negative-definite diagonalizability: the negative-definite `E₈` plumbing
intersection form is not standard negative diagonal. -/
theorem not_isStandardNegDiagonal_e8Plumbing :
    ¬ PaperLib.LinearMap.BilinForm.IsStandardNegDiagonal e8Plumbing.intersectionForm := by
  have hEven : PaperLib.LinearMap.BilinForm.IsEvenInt e8Plumbing.intersectionForm := fun x ↦ by
    rw [e8Plumbing_intersectionForm_self]
    exact ⟨-(∑ i : Fin 8, x i ^ 2) +
      (x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 5 * x 6 + x 2 * x 7),
      by ring⟩
  exact fun hNeg ↦
    PaperLib.LinearMap.BilinForm.not_isStandardDefiniteDiagonal_of_isEvenInt_nontrivial
      hEven (Or.inr hNeg)

/-- The hyperbolic plane bilinear form `H = [[0, 1], [1, 0]]` on `Fin 2 → ℤ`, the intersection form
of `S² × S²`. -/
def hyperbolicPlaneForm : _root_.LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  _root_.LinearMap.mk₂ ℤ (fun x y ↦ x 0 * y 1 + x 1 * y 0)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- Evaluation formula for `hyperbolicPlaneForm x y`. -/
@[simp, grind =]
theorem hyperbolicPlaneForm_apply (x y : Fin 2 → ℤ) :
    hyperbolicPlaneForm x y = x 0 * y 1 + x 1 * y 0 := (rfl)

/-- The hyperbolic plane bilinear form is symmetric. -/
theorem hyperbolicPlaneForm_isSymm : hyperbolicPlaneForm.IsSymm :=
  ⟨fun x y ↦ by simp only [hyperbolicPlaneForm_apply]; ring⟩

/-- The hyperbolic plane bilinear form is even. -/
theorem hyperbolicPlaneForm_isEvenInt :
    PaperLib.LinearMap.BilinForm.IsEvenInt hyperbolicPlaneForm :=
  fun x ↦ ⟨x 0 * x 1, by simp only [hyperbolicPlaneForm_apply]; ring⟩

/-- The hyperbolic plane bilinear form is unimodular: its induced map into the dual
`(Fin 2 → ℤ) →ₗ[ℤ] ℤ` is bijective. -/
theorem hyperbolicPlaneForm_bijective : Function.Bijective hyperbolicPlaneForm := by
  refine ⟨fun x y hxy ↦ funext fun i ↦ ?_, fun f ↦ ?_⟩
  · fin_cases i
    · have h1 := _root_.LinearMap.congr_fun hxy ![0, 1]
      simpa using h1
    · have h0 := _root_.LinearMap.congr_fun hxy ![1, 0]
      simpa using h0
  · refine ⟨![f ![0, 1], f ![1, 0]], _root_.LinearMap.ext fun y ↦ ?_⟩
    have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    conv_rhs => rw [hy, map_add, map_smul, map_smul]
    simp; ring

/-- Sharpness witness for definiteness in Donaldson's theorem: the hyperbolic plane `H` is
indefinite. -/
theorem hyperbolicPlaneForm_not_isDefiniteOnInt :
    ¬ PaperLib.LinearMap.BilinForm.IsDefiniteOnInt hyperbolicPlaneForm := by
  let v : Fin 2 → ℤ := ![1, 0]
  have hv : v ≠ 0 := fun h ↦ by have h0 : v 0 = 0 := congrFun h 0; simp [v] at h0
  have hvv : hyperbolicPlaneForm v v = 0 := by simp [v]
  rintro (hPos | hNeg) <;> [have := hPos v hv; have := hNeg v hv] <;> omega

/-- The hyperbolic plane form is not standard definite diagonal. -/
theorem hyperbolicPlaneForm_not_isStandardDefiniteDiagonal :
    ¬ PaperLib.LinearMap.BilinForm.IsStandardDefiniteDiagonal hyperbolicPlaneForm :=
  PaperLib.LinearMap.BilinForm.not_isStandardDefiniteDiagonal_of_isEvenInt_nontrivial
    hyperbolicPlaneForm_isEvenInt

/-- Positive and negative `[Nontrivial]` witnesses for `IsPosDefOnInt`, `IsNegDefOnInt`,
`IsDefiniteOnInt`, `IsEvenInt`, `IsStandardPosDiagonal`, and `IsStandardNegDiagonal` on `ℤ`:
`LinearMap.mul ℤ ℤ` is positive definite, odd, and standard positive diagonal, while
`-LinearMap.mul ℤ ℤ` is not positive definite, negative definite, and standard negative
diagonal. -/
private theorem mul_int_and_neg_mul_int_witnesses :
    let B : _root_.LinearMap.BilinForm ℤ ℤ := _root_.LinearMap.mul ℤ ℤ
    PaperLib.LinearMap.BilinForm.IsPosDefOnInt B ∧
      ¬ PaperLib.LinearMap.BilinForm.IsNegDefOnInt B ∧
      PaperLib.LinearMap.BilinForm.IsDefiniteOnInt B ∧
      ¬ PaperLib.LinearMap.BilinForm.IsEvenInt B ∧
      PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal B ∧
      ¬ PaperLib.LinearMap.BilinForm.IsStandardNegDiagonal B ∧
      ¬ PaperLib.LinearMap.BilinForm.IsPosDefOnInt (-B) ∧
      PaperLib.LinearMap.BilinForm.IsNegDefOnInt (-B) ∧
      PaperLib.LinearMap.BilinForm.IsStandardNegDiagonal (-B) := by
  let B : _root_.LinearMap.BilinForm ℤ ℤ := _root_.LinearMap.mul ℤ ℤ
  have hpos : PaperLib.LinearMap.BilinForm.IsPosDefOnInt B := fun x hx ↦ by
    change 0 < x * x; exact mul_self_pos.mpr hx
  have hnotNeg : ¬ PaperLib.LinearMap.BilinForm.IsNegDefOnInt B := fun h ↦ by
    have h1 := h 1 one_ne_zero
    change (1 : ℤ) * 1 < 0 at h1; omega
  have hnotEven : ¬ PaperLib.LinearMap.BilinForm.IsEvenInt B := fun h ↦ by
    obtain ⟨k, hk⟩ := h 1
    change (1 : ℤ) * 1 = k + k at hk; omega
  have hstdPos : PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal B :=
    (PaperLib.LinearMap.BilinForm.isStandardPosDiagonal_iff_exists_basis B).mpr
      ⟨1, Module.Basis.singleton (Fin 1) ℤ, fun i j ↦ by
        fin_cases i; fin_cases j; simp [B]⟩
  have hnotStdNeg : ¬ PaperLib.LinearMap.BilinForm.IsStandardNegDiagonal B := fun h ↦ by
    obtain ⟨n, b, hb⟩ :=
      (PaperLib.LinearMap.BilinForm.isStandardPosDiagonal_iff_exists_basis (-B)).mp h
    have hn : 0 < n := by
      by_contra h0; obtain rfl : n = 0 := by omega
      have h1 : (1 : ℤ) = 0 := by rw [← b.sum_repr 1]; simp
      exact one_ne_zero h1
    have h0 := hb ⟨0, hn⟩ ⟨0, hn⟩
    simp only [↓reduceIte, _root_.LinearMap.neg_apply, B, _root_.LinearMap.mul_apply'] at h0
    nlinarith [mul_self_nonneg (b ⟨0, hn⟩)]
  exact ⟨hpos, hnotNeg, Or.inl hpos, hnotEven, hstdPos, hnotStdNeg,
    mt (PaperLib.LinearMap.BilinForm.isPosDefOnInt_neg_iff B).mp hnotNeg,
    (PaperLib.LinearMap.BilinForm.isNegDefOnInt_neg_iff B).mpr hpos,
    (PaperLib.LinearMap.BilinForm.isStandardNegDiagonal_neg_iff B).mpr hstdPos⟩

/-- The second integral singular cohomology of the complex projective plane `ℂℙ²` is nontrivial. -/
theorem nontrivial_integralCohomology_two_complexProjectiveSpace_two :
    Nontrivial ((TopCat.of (ComplexProjectiveSpace 2)).integralCohomology 2) := by
  let R : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have : Module.Free ℤ R := Module.Free.of_equiv ULift.moduleEquiv.symm
  have : Module.Projective ℤ R := Module.Projective.of_free
  let e := ComplexProjectiveSpace.singularCohomologyEquiv (n := 2) (i := 1)
    R (ModuleCat.of ℤ ℤ) (by omega)
  let f : R ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom ULift.moduleEquiv.toLinearMap
  have : Nontrivial (R ⟶ ModuleCat.of ℤ ℤ) :=
    ⟨f, 0, fun h ↦ one_ne_zero (congrArg (fun g : R ⟶ ModuleCat.of ℤ ℤ ↦ g ⟨1⟩) h)⟩
  exact e.toEquiv.nontrivial

/-- Sharpness witness for Freedman's `4`-dimensional topological Poincaré theorem: dropping
`Subsingleton (H²(M; ℤ))` fails, as `ℂℙ²` is not homeomorphic to `S⁴`. -/
theorem isEmpty_homeomorph_complexProjectiveSpace_two_sphere_four :
    IsEmpty (ComplexProjectiveSpace 2 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have := subsingleton_integralCohomology_two_sphere_four
  exact not_subsingleton_iff_nontrivial.mpr
    nontrivial_integralCohomology_two_complexProjectiveSpace_two
    (integralCohomologyTwoEquivOfHomeomorph e).symm.toEquiv.subsingleton

/-- Sharpness witness for Freedman's `4`-dimensional topological Poincaré theorem: dropping
compactness fails, as `ℝ⁴` is not homeomorphic to `S⁴`. -/
theorem isEmpty_homeomorph_euclideanSpace_four_sphere_four :
    IsEmpty (EuclideanSpace ℝ (Fin 4) ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  refine ⟨fun e ↦ ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin 4)) := ⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have h0 : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 = 0 := congrFun (congrArg _ h) 0
    simp at h0⟩
  exact not_compactSpace_iff.mpr inferInstance e.symm.compactSpace

/- Joint-hypothesis non-vacuity witness under standard Lean axioms for
`donaldson_diagonalizability`, `freedman_classification_even`, and
`freedman_classification_atMostTwo` on `S⁴`. -/
example :
    ∃ (o : TauCeti.HomologicalOrientation (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
        (EuclideanSpace ℝ (Fin 4)) 4),
      SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
      PaperLib.LinearMap.BilinForm.IsPosDefOnInt
        (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) ∧
      PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal
        (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) ∧
      PaperLib.LinearMap.BilinForm.IsEvenInt
        (PaperLib.HomologicalOrientation.intersectionForm o) ∧
      Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o).IsometryEquiv
        (PaperLib.HomologicalOrientation.intersectionForm (-o))) ∧
      Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  have hsc : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 4) (by norm_num)
  obtain ⟨o⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (E := EuclideanSpace ℝ (Fin 4))
    (finrank_euclideanSpace_fin (n := 4))
  have hsub := subsingleton_integralCohomology_two_sphere_four
  have hpos : PaperLib.LinearMap.BilinForm.IsPosDefOnInt
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) := fun x hx ↦ by
    have h0 : x = 0 := by
      induction x using Submodule.Quotient.induction_on with
      | H a => rw [Subsingleton.elim a 0]; rfl
    exact absurd h0 hx
  have hstd : PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) := by
    let S4 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
    have : Subsingleton ((TopCat.of S4).integralCohomology 2 ⧸
        Submodule.torsion ℤ ((TopCat.of S4).integralCohomology 2)) :=
      ⟨fun x y ↦ by
        induction x using Submodule.Quotient.induction_on with
        | H a => induction y using Submodule.Quotient.induction_on with
          | H b => rw [Subsingleton.elim a b]⟩
    exact PaperLib.LinearMap.BilinForm.isStandardPosDiagonal_of_subsingleton _
  let eIso : (PaperLib.HomologicalOrientation.intersectionForm o).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm (-o)) :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subsingleton.elim 0 x, right_inv := fun y ↦ Subsingleton.elim 0 y
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      map_app' := fun x y ↦ by rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp }
  exact ⟨o, hsc, hpos, hstd, isEvenInt_intersectionForm_sphere_four o, ⟨eIso⟩,
    ⟨Homeomorph.refl _⟩⟩

end StandardAxiomsWitnesses

/-! ## Kirby–Siebenmann Obstruction and Unified Freedman Classification -/

section KirbySiebenmann

/-- Vanishing of the Kirby–Siebenmann triangulation obstruction of a topological space `M`,
characterized via smoothability of the stabilized `5`-manifold `M × ℝ`.

For a closed topological `4`-manifold `M`, the Kirby–Siebenmann product structure and
classification theorems (Kirby–Siebenmann, 1977, Essay IV, Theorem 10.1) together with
Hirsch–Mazur smoothing theory (`π_k(PL/O) = 0` for `k ≤ 6`, so every PL `5`-manifold is
smoothable) show that `ks(M) = 0 ∈ H⁴(M; ℤ/2ℤ)` if and only if `M × ℝ` admits a compatible
`C^∞` smooth structure modelled on `ℝ⁵`.

References:
- R. C. Kirby and L. C. Siebenmann, *Foundational Essays on Topological Manifolds, Smoothings,
  and Triangulations*, Annals of Mathematics Studies **88**, Princeton University Press,
  Princeton, NJ, 1977, Essay IV, Theorem 10.1. ISBN: `978-0-691-08191-5`.
- M. H. Freedman and F. Quinn, *Topology of 4-Manifolds*, Princeton Mathematical Series **39**,
  Princeton University Press, Princeton, NJ, 1990, §10.2B. ISBN: `978-0-691-08577-7`. -/
def HasVanishingKirbySiebenmann (M : Type*) [TopologicalSpace M] : Prop :=
  TauCeti.IsSmoothable (𝓡 5) (M × ℝ)

/-- Unfolding characterization of `HasVanishingKirbySiebenmann`. -/
theorem hasVanishingKirbySiebenmann_iff {M : Type*} [TopologicalSpace M] :
    HasVanishingKirbySiebenmann M ↔ TauCeti.IsSmoothable (𝓡 5) (M × ℝ) :=
  Iff.rfl

/-- Vanishing of the Kirby–Siebenmann obstruction pulls back along a homeomorphism. -/
theorem HasVanishingKirbySiebenmann.of_homeomorph {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N]
    (h : HasVanishingKirbySiebenmann M) (e : N ≃ₜ M) :
    HasVanishingKirbySiebenmann N :=
  TauCeti.IsSmoothable.of_homeomorph h (e.prodCongr (Homeomorph.refl ℝ))

/-- Vanishing of the Kirby–Siebenmann obstruction is invariant under homeomorphism. -/
theorem hasVanishingKirbySiebenmann_congr {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (e : N ≃ₜ M) :
    HasVanishingKirbySiebenmann N ↔ HasVanishingKirbySiebenmann M :=
  ⟨fun h ↦ h.of_homeomorph e.symm, fun h ↦ h.of_homeomorph e⟩

private noncomputable def euclideanFourProdRealEquiv :
    (EuclideanSpace ℝ (Fin 4) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
  let e : (EuclideanSpace ℝ (Fin 4) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 5) :=
    { toFun := fun p ↦ (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![p.1 0, p.1 1, p.1 2, p.1 3, p.2]
      invFun := fun v ↦ ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![v 0, v 1, v 2, v 3], v 4)
      map_add' := fun p q ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c p ↦ by
        ext i; fin_cases i <;> simp
      left_inv := fun ⟨x, t⟩ ↦ by
        ext i
        · fin_cases i <;> simp
        · simp
      right_inv := fun v ↦ by
        ext i; fin_cases i <;> simp }
  e.toContinuousLinearEquiv

private noncomputable def euclideanFourProdRealDiffeomorph :
    ModelProd (EuclideanSpace ℝ (Fin 4)) ℝ ≃ₘ^∞⟮(𝓡 4).prod 𝓘(ℝ, ℝ), 𝓡 5⟯
      EuclideanSpace ℝ (Fin 5) :=
  let f := euclideanFourProdRealEquiv
  { f.toHomeomorph with
    contMDiff_toFun := contMDiff_iff.mpr ⟨f.continuous, fun _ _ ↦ by
      simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, PartialEquiv.refl_coe, Homeomorph.coe_toEquiv,
        ContinuousLinearEquiv.coe_toHomeomorph, modelWithCorners_prod_toPartialEquiv,
        PartialEquiv.refl_prod_refl, PartialEquiv.refl_trans, CompTriple.comp_eq,
        PartialEquiv.refl_target, PartialEquiv.refl_source, Set.preimage_univ,
        Std.le_refl, inf_of_le_left]
      exact f.contDiff.contDiffOn⟩
    contMDiff_invFun := contMDiff_iff.mpr ⟨f.symm.continuous, fun _ _ ↦ by
      simp only [extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
        OpenPartialHomeomorph.refl_partialEquiv, modelWithCorners_prod_toPartialEquiv,
        modelWithCornersSelf_partialEquiv, PartialEquiv.refl_prod_refl,
        PartialEquiv.refl_trans, PartialEquiv.refl_coe, Homeomorph.coe_symm_toEquiv,
        ContinuousLinearEquiv.coe_symm_toHomeomorph, PartialEquiv.trans_refl,
        PartialEquiv.refl_symm, CompTriple.comp_eq, PartialEquiv.refl_target,
        PartialEquiv.refl_source, Set.preimage_univ, Std.le_refl, inf_of_le_left]
      exact f.symm.contDiff.contDiffOn⟩ }

/-- Every smooth `4`-manifold `M` has vanishing Kirby–Siebenmann obstruction: the product
`M × ℝ` inherits a canonical smooth structure modelled on `ℝ⁴ × ℝ ≃ ℝ⁵`. -/
theorem hasVanishingKirbySiebenmann_of_isManifold {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] :
    HasVanishingKirbySiebenmann M := by
  let Φ := euclideanFourProdRealDiffeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 5)) (ModelProd (EuclideanSpace ℝ (Fin 4)) ℝ) :=
    Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  exact TauCeti.isSmoothable_iff.mpr
    ⟨ChartedSpace.comp (EuclideanSpace ℝ (Fin 5)) (ModelProd (EuclideanSpace ℝ (Fin 4)) ℝ) (M × ℝ),
      Φ.isManifold_chartedSpaceComp (M × ℝ)⟩

/-- Every smoothable topological `4`-manifold has vanishing Kirby–Siebenmann obstruction. -/
theorem hasVanishingKirbySiebenmann_of_isSmoothable {M : Type*} [TopologicalSpace M]
    (h : TauCeti.IsSmoothable (𝓡 4) M) : HasVanishingKirbySiebenmann M := by
  obtain ⟨_, _⟩ := TauCeti.isSmoothable_iff.mp h
  exact hasVanishingKirbySiebenmann_of_isManifold

/- Standard-axioms base-case and nontriviality witnesses for `HasVanishingKirbySiebenmann`:
`S⁴` has vanishing Kirby–Siebenmann obstruction, whereas `ℚ × ℝ` is not locally connected and
hence cannot carry a smooth `5`-manifold atlas. -/
private theorem hasVanishingKirbySiebenmann_sphere_four :
    HasVanishingKirbySiebenmann (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  hasVanishingKirbySiebenmann_of_isManifold

private theorem not_hasVanishingKirbySiebenmann_rat : ¬ HasVanishingKirbySiebenmann ℚ := by
  intro h
  obtain ⟨_, _⟩ := TauCeti.isSmoothable_iff.mp h
  let p : ℚ × ℝ := (0, 0)
  let e := chartAt (EuclideanSpace ℝ (Fin 5)) p
  have hp : p ∈ e.source := mem_chart_source _ p
  have hep : e p ∈ e.target := e.map_source hp
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) hep
  let B : Set (EuclideanSpace ℝ (Fin 5)) := Metric.ball (e p) r
  have hBconn := (convex_ball (e p) r).isPreconnected
  have hUconn := hBconn.image e.symm (e.continuousOn_symm.mono hball)
  have hUopen : IsOpen (e.symm '' B) := by
    have heq : e.symm '' B = e.source ∩ e ⁻¹' B := e.symm_image_eq_source_inter_preimage hball
    rw [heq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hpU : p ∈ e.symm '' B := ⟨e p, Metric.mem_ball_self hr, e.left_inv hp⟩
  have hVconn := hUconn.image Prod.fst continuous_fst.continuousOn
  have h0V : (0 : ℚ) ∈ Prod.fst '' (e.symm '' B) := ⟨p, hpU, rfl⟩
  have hcast : Continuous ((↑) : ℚ → ℝ) :=
    (isometry_iff_dist_eq.mpr fun x y ↦ (Rat.dist_eq x y).symm).continuous
  have hVsub : Prod.fst '' (e.symm '' B) ⊆ {(0 : ℚ)} := by
    intro q hq
    by_contra hq0
    have hsep : ∀ a b : ℚ, a ∈ Prod.fst '' (e.symm '' B) →
        b ∈ Prod.fst '' (e.symm '' B) → a < b → False := by
      intro a b ha hb hab
      obtain ⟨x, hxirr, hax, hxb⟩ := exists_irrational_btwn (Rat.cast_lt.mpr hab)
      have hcov : Prod.fst '' (e.symm '' B) ⊆
          ((↑) : ℚ → ℝ) ⁻¹' Set.Iio x ∪ ((↑) : ℚ → ℝ) ⁻¹' Set.Ioi x := by
        intro t _
        rcases lt_trichotomy (t : ℝ) x with hlt | heq | hgt
        · exact Or.inl hlt
        · exact False.elim (hxirr.ne_rat t heq.symm)
        · exact Or.inr hgt
      obtain ⟨t, _, ht1, ht2⟩ := hVconn _ _
        (isOpen_Iio.preimage hcast) (isOpen_Ioi.preimage hcast) hcov
        ⟨a, ha, hax⟩ ⟨b, hb, hxb⟩
      exact lt_asymm (Set.mem_Iio.mp (Set.mem_preimage.mp ht1))
        (Set.mem_Ioi.mp (Set.mem_preimage.mp ht2))
    rcases lt_or_gt_of_ne hq0 with hlt | hgt
    · exact hsep q 0 hq h0V hlt
    · exact hsep 0 q h0V hq hgt
  have hVopen : IsOpen (Prod.fst '' (e.symm '' B)) := isOpenMap_fst _ hUopen
  have hsing : IsOpen ({(0 : ℚ)} : Set ℚ) := by
    rwa [Set.Subset.antisymm hVsub (Set.singleton_subset_iff.mpr h0V)] at hVopen
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hsing 0 rfl
  obtain ⟨q, hq0, hqδ⟩ := exists_rat_btwn hδ
  have hqmem : q ∈ Metric.ball (0 : ℚ) δ := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]
    exact hqδ
  have hqeq : q = 0 := hδball hqmem
  rw [hqeq, Rat.cast_zero] at hq0
  exact lt_irrefl _ hq0

/- Degenerate boundary-case soundness checks under standard Lean axioms: `Empty` is not simply
connected, `PUnit` cannot carry a `4`-manifold atlas, and `Bool × S⁴` is disconnected. -/
example :
    ¬ SimplyConnectedSpace Empty ∧
    IsEmpty (ChartedSpace (EuclideanSpace ℝ (Fin 4)) PUnit) ∧
    ¬ SimplyConnectedSpace (Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  refine ⟨fun h ↦ ?_, ⟨fun _ ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨x⟩ := (inferInstance : PathConnectedSpace Empty).nonempty
    exact x.elim
  · let e := chartAt (EuclideanSpace ℝ (Fin 4)) PUnit.unit
    have h0 : e PUnit.unit ∈ e.target := e.map_source (mem_chart_source _ PUnit.unit)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e PUnit.unit) h0
    let x : EuclideanSpace ℝ (Fin 4) := e PUnit.unit + EuclideanSpace.single 0 (r / 2)
    have hx : x ∈ e.target := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    have hEq : x = e PUnit.unit := by
      have := e.right_inv hx
      rw [Subsingleton.elim (e.symm x) PUnit.unit] at this
      exact this.symm
    have hsingle : EuclideanSpace.single (0 : Fin 4) (r / 2) = 0 := by
      have := congrArg (· - e PUnit.unit) hEq
      simpa [x] using this
    have hzero : r / 2 = 0 := by
      have := congrFun (congrArg (WithLp.equiv 2 (Fin 4 → ℝ)) hsingle) 0
      simpa using this
    linarith
  · have hconn :=
      (isPreconnected_univ (α := Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)).image
        Prod.fst continuous_fst.continuousOn
    have huniv : Prod.fst ''
        (Set.univ : Set (Bool × Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)) = Set.univ :=
      Set.eq_univ_of_forall fun b ↦ ⟨(b, ⟨EuclideanSpace.single 0 1, by simp⟩), trivial, rfl⟩
    rw [huniv] at hconn
    obtain ⟨b, _, hb1, hb2⟩ := hconn {true} {false} (isOpen_discrete _) (isOpen_discrete _)
      (fun b _ ↦ by cases b <;> simp) ⟨true, trivial, rfl⟩ ⟨false, trivial, rfl⟩
    exact Bool.false_ne_true (hb2.symm.trans hb1)

end KirbySiebenmann

section UnifiedFreedmanMegatheorem

/-- **Freedman's Topological Classification Theorem with Kirby–Siebenmann Invariant.**
Let `(M₁, o₁)` and `(M₂, o₂)` be closed simply connected oriented topological `4`-manifolds with
isometric integral intersection forms `Q_{M₁, o₁} ≅ Q_{M₂, o₂}`. If either `Q_{M₁, o₁}` is even
or `M₁` and `M₂` have the same Kirby–Siebenmann triangulation obstruction (`M₁ × ℝ` is smoothable
as a `5`-manifold if and only if `M₂ × ℝ` is smoothable), then `M₁` and `M₂` are homeomorphic.

For even intersection forms, the Kirby–Siebenmann obstruction is uniquely determined by the
Rokhlin congruence `ks(M) ≡ σ(M) / 8 (mod 2)`, so the intersection form alone determines the
homeomorphism type; for odd intersection forms, there are at most two homeomorphism types,
distinguished by `ks(M) ∈ H⁴(M; ℤ/2ℤ) ≅ ℤ/2ℤ`.

`M₁ M₂ : Type` are fixed at universe `0` because `TauCeti.TopCat.integralCohomology` and
`TauCeti.HomologicalOrientation.evalFundamentalClass` live at universe `0`. Closedness
(`[T2Space] [CompactSpace] [ChartedSpace (EuclideanSpace ℝ (Fin 4))]`) automatically implies
second-countability, metrizability, and empty boundary.

References:
- M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. **17**
  (1982), no. 3, 357–453, Theorem 1.5. DOI: `10.4310/jdg/1214437136`.
- M. H. Freedman and F. Quinn, *Topology of 4-Manifolds*, Princeton Mathematical Series **39**,
  Princeton University Press, Princeton, NJ, 1990, Theorem 10.1 and §10.2B.
  ISBN: `978-0-691-08577-7`.
- R. C. Kirby and L. C. Siebenmann, *Foundational Essays on Topological Manifolds, Smoothings,
  and Triangulations*, Annals of Mathematics Studies **88**, Princeton University Press,
  Princeton, NJ, 1977, Essay IV, Theorem 10.1. ISBN: `978-0-691-08191-5`. -/
megatheorem freedman_classification_homeomorph
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [SimplyConnectedSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [SimplyConnectedSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂]
    (o₁ : TauCeti.HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : TauCeti.HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (hiso : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm o₂)))
    (hks : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o₁) ∨
      (HasVanishingKirbySiebenmann M₁ ↔ HasVanishingKirbySiebenmann M₂)) :
    Nonempty (M₁ ≃ₜ M₂)

/-- **Kirby–Siebenmann characterization of homeomorphism for isometric intersection forms**:
two closed simply connected oriented topological `4`-manifolds with isometric intersection forms
are homeomorphic if and only if they have the same Kirby–Siebenmann obstruction. -/
@[megatheorem_corollary]
theorem freedman_classification_iff_kirbySiebenmann
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [SimplyConnectedSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [SimplyConnectedSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂]
    (o₁ : TauCeti.HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : TauCeti.HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (hiso : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm o₂))) :
    Nonempty (M₁ ≃ₜ M₂) ↔
      (HasVanishingKirbySiebenmann M₁ ↔ HasVanishingKirbySiebenmann M₂) :=
  ⟨fun ⟨e⟩ ↦ hasVanishingKirbySiebenmann_congr e,
    fun hks ↦ freedman_classification_homeomorph o₁ o₂ hiso (Or.inr hks)⟩

/-- **Freedman's classification for smoothable `4`-manifolds**: two closed simply connected
oriented smoothable `4`-manifolds with isometric intersection forms (whether even or odd) are
homeomorphic. -/
@[megatheorem_corollary]
theorem freedman_classification_of_isSmoothable
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [SimplyConnectedSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [SimplyConnectedSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂]
    (o₁ : TauCeti.HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : TauCeti.HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (hiso : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm o₂)))
    (h₁ : TauCeti.IsSmoothable (𝓡 4) M₁) (h₂ : TauCeti.IsSmoothable (𝓡 4) M₂) :
    Nonempty (M₁ ≃ₜ M₂) :=
  freedman_classification_homeomorph o₁ o₂ hiso
    (Or.inr ⟨fun _ ↦ hasVanishingKirbySiebenmann_of_isSmoothable h₂,
      fun _ ↦ hasVanishingKirbySiebenmann_of_isSmoothable h₁⟩)

/-- **Kirby–Siebenmann determination for even forms**: closed simply connected oriented
topological `4`-manifolds with isometric even intersection forms have the same Kirby–Siebenmann
obstruction. -/
@[megatheorem_corollary]
theorem freedman_kirbySiebenmann_iff_of_isEven
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [SimplyConnectedSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [SimplyConnectedSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂]
    (o₁ : TauCeti.HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : TauCeti.HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o₁))
    (hiso : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm o₂))) :
    HasVanishingKirbySiebenmann M₁ ↔ HasVanishingKirbySiebenmann M₂ :=
  (freedman_classification_iff_kirbySiebenmann o₁ o₂ hiso).mp
    (freedman_classification_homeomorph o₁ o₂ hiso (Or.inl heven))

end UnifiedFreedmanMegatheorem

/-! ## Canonical Megatheorems and Reduced Classification Statements -/

section CanonicalMegatheorems

/-- **Donaldson's Diagonalizability Theorem.**
If a closed connected oriented smooth `4`-manifold `(M, o)` has positive definite torsion-free
intersection form on `H²(M; ℤ) / Tors(H²(M; ℤ))`, then its torsion-free intersection form is
isometric to the standard positive diagonal form `I_n` for some `n : ℕ`.

`M : Type` is fixed at universe `0` because `TauCeti.TopCat.integralCohomology` and
`TauCeti.HomologicalOrientation.evalFundamentalClass` live at universe `0`.

References:
- S. K. Donaldson, *An application of gauge theory to four-dimensional topology*,
  J. Differential Geom. **18** (1983), no. 2, 279–315, Theorem A.
  DOI: `10.4310/jdg/1214437665`.
- S. K. Donaldson, *The orientation of Yang–Mills moduli spaces and 4-manifold topology*,
  J. Differential Geom. **26** (1987), no. 3, 397–428, Theorem 1.
  DOI: `10.4310/jdg/1214441485`. -/
megatheorem donaldson_diagonalizability
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (hpos : PaperLib.LinearMap.BilinForm.IsPosDefOnInt
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o)) :
    PaperLib.LinearMap.BilinForm.IsStandardPosDiagonal
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o)

/-- **Freedman's Classification Theorem for Even Forms.**
Two closed simply connected oriented topological `4`-manifolds with isometric even intersection
forms are homeomorphic. Proved directly from
`PaperLib.LowDimTopology.FourManifold.freedman_classification_homeomorph`.

Reference:
- M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. **17**
  (1982), no. 3, 357–453, Theorem 1.5. DOI: `10.4310/jdg/1214437136`. -/
@[megatheorem_corollary]
theorem freedman_classification_even
    {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁]
    [SimplyConnectedSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂]
    [SimplyConnectedSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂]
    (o₁ : TauCeti.HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : TauCeti.HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm o₁))
    (hiso : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm o₂))) :
    Nonempty (M₁ ≃ₜ M₂) :=
  freedman_classification_homeomorph o₁ o₂ hiso (Or.inl heven)

/-- **Freedman's At-Most-Two Homeomorphism Types Theorem.**
For any given unimodular symmetric bilinear form, there are at most two homeomorphism types of
closed simply connected oriented topological `4`-manifolds realizing it. Proved by the pigeonhole
principle on `PaperLib.LowDimTopology.FourManifold.HasVanishingKirbySiebenmann` and
`PaperLib.LowDimTopology.FourManifold.freedman_classification_homeomorph`.

Reference:
- M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. **17**
  (1982), no. 3, 357–453, Theorem 1.5. DOI: `10.4310/jdg/1214437136`. -/
@[megatheorem_corollary]
theorem freedman_classification_atMostTwo
    {M₁ M₂ M₃ : Type}
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [SimplyConnectedSpace M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₁]
    [TopologicalSpace M₂] [T2Space M₂] [CompactSpace M₂] [SimplyConnectedSpace M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₂]
    [TopologicalSpace M₃] [T2Space M₃] [CompactSpace M₃] [SimplyConnectedSpace M₃]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M₃]
    (o₁ : TauCeti.HomologicalOrientation M₁ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₂ : TauCeti.HomologicalOrientation M₂ (EuclideanSpace ℝ (Fin 4)) 4)
    (o₃ : TauCeti.HomologicalOrientation M₃ (EuclideanSpace ℝ (Fin 4)) 4)
    (h₁₂ : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm o₂)))
    (h₁₃ : Nonempty ((PaperLib.HomologicalOrientation.intersectionForm o₁).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm o₃))) :
    Nonempty (M₁ ≃ₜ M₂) ∨ Nonempty (M₁ ≃ₜ M₃) ∨ Nonempty (M₂ ≃ₜ M₃) := by
  by_cases h1 : HasVanishingKirbySiebenmann M₁
  · by_cases h2 : HasVanishingKirbySiebenmann M₂
    · exact Or.inl (freedman_classification_homeomorph o₁ o₂ h₁₂
        (Or.inr ⟨fun _ ↦ h2, fun _ ↦ h1⟩))
    · by_cases h3 : HasVanishingKirbySiebenmann M₃
      · exact Or.inr (Or.inl (freedman_classification_homeomorph o₁ o₃ h₁₃
          (Or.inr ⟨fun _ ↦ h3, fun _ ↦ h1⟩)))
      · obtain ⟨e₁₂⟩ := h₁₂
        obtain ⟨e₁₃⟩ := h₁₃
        exact Or.inr (Or.inr (freedman_classification_homeomorph o₂ o₃
          ⟨e₁₂.symm.trans e₁₃⟩ (Or.inr ⟨fun hm2 ↦ absurd hm2 h2, fun hm3 ↦ absurd hm3 h3⟩)))
  · by_cases h2 : HasVanishingKirbySiebenmann M₂
    · by_cases h3 : HasVanishingKirbySiebenmann M₃
      · obtain ⟨e₁₂⟩ := h₁₂
        obtain ⟨e₁₃⟩ := h₁₃
        exact Or.inr (Or.inr (freedman_classification_homeomorph o₂ o₃
          ⟨e₁₂.symm.trans e₁₃⟩ (Or.inr ⟨fun _ ↦ h3, fun _ ↦ h2⟩)))
      · exact Or.inr (Or.inl (freedman_classification_homeomorph o₁ o₃ h₁₃
          (Or.inr ⟨fun hm1 ↦ absurd hm1 h1, fun hm3 ↦ absurd hm3 h3⟩)))
    · exact Or.inl (freedman_classification_homeomorph o₁ o₂ h₁₂
        (Or.inr ⟨fun hm1 ↦ absurd hm1 h1, fun hm2 ↦ absurd hm2 h2⟩))

end CanonicalMegatheorems

/-! ## Corollaries of Donaldson's and Freedman's Theorems -/

section DonaldsonCorollaries

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- **Negative-definite Donaldson diagonalizability**: reversing orientation shows that a negative
definite torsion-free intersection form of a closed connected oriented smooth `4`-manifold is
standard negative diagonal. -/
@[megatheorem_corollary]
theorem donaldson_diagonalizability_negDef
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (hneg : PaperLib.LinearMap.BilinForm.IsNegDefOnInt
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o)) :
    PaperLib.LinearMap.BilinForm.IsStandardNegDiagonal
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) := by
  have hdiag := donaldson_diagonalizability (-o) <| by
    rwa [PaperLib.HomologicalOrientation.torsionFreeIntersectionForm_neg,
      PaperLib.LinearMap.BilinForm.isPosDefOnInt_neg_iff]
  rwa [PaperLib.HomologicalOrientation.torsionFreeIntersectionForm_neg,
    PaperLib.LinearMap.BilinForm.isStandardPosDiagonal_neg_iff] at hdiag

/-- **Definite Donaldson diagonalizability**: every closed connected oriented smooth `4`-manifold
with definite torsion-free intersection form has standard definite diagonal torsion-free
intersection form. -/
@[megatheorem_corollary]
theorem donaldson_diagonalizability_definite
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (hdef : PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o)) :
    PaperLib.LinearMap.BilinForm.IsStandardDefiniteDiagonal
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) :=
  hdef.imp (donaldson_diagonalizability o) (donaldson_diagonalizability_negDef o)

/-- **Donaldson's obstruction to smooth even definite `4`-manifolds**: no closed connected oriented
smooth `4`-manifold has a nontrivial even definite torsion-free intersection form. -/
@[megatheorem_corollary]
theorem donaldson_not_isEven_of_definite_nontrivial
    (o : TauCeti.HomologicalOrientation M (EuclideanSpace ℝ (Fin 4)) 4)
    (hnt : Nontrivial ((TopCat.of M).integralCohomology 2 ⧸
      Submodule.torsion ℤ ((TopCat.of M).integralCohomology 2)))
    (hdef : PaperLib.LinearMap.BilinForm.IsDefiniteOnInt
      (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o)) :
    ¬ PaperLib.LinearMap.BilinForm.IsEvenInt
        (PaperLib.HomologicalOrientation.torsionFreeIntersectionForm o) := fun heven ↦ by
  have := hnt
  exact PaperLib.LinearMap.BilinForm.not_isStandardDefiniteDiagonal_of_isEvenInt_nontrivial heven
    (donaldson_diagonalizability_definite o hdef)

end DonaldsonCorollaries

section FreedmanDonaldsonCorollaries

/-- **Freedman's `4`-Dimensional Topological Poincaré Theorem.**
Every closed simply connected topological `4`-manifold `M` with trivial `H²(M; ℤ)` is homeomorphic
to the standard `4`-sphere `S⁴`. -/
@[megatheorem_corollary]
theorem freedman_poincare_homeomorph
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (hsub : Subsingleton ((TopCat.of M).integralCohomology 2)) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    simplyConnectedSpace_sphere_euclideanSpace (n := 4) (by norm_num)
  obtain ⟨oM⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := M) (E := EuclideanSpace ℝ (Fin 4)) (finrank_euclideanSpace_fin (n := 4))
  obtain ⟨oS⟩ := TauCeti.HomologicalOrientation.nonempty_of_simplyConnectedSpace
    (M := Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) (E := EuclideanSpace ℝ (Fin 4))
    (finrank_euclideanSpace_fin (n := 4))
  have := subsingleton_integralCohomology_two_sphere_four
  have heven : PaperLib.LinearMap.BilinForm.IsEvenInt
      (PaperLib.HomologicalOrientation.intersectionForm oM) := fun x ↦ by
    rw [Subsingleton.elim x 0, map_zero]; exact Even.zero
  let eIso : (PaperLib.HomologicalOrientation.intersectionForm oM).IsometryEquiv
      (PaperLib.HomologicalOrientation.intersectionForm oS) :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0
      left_inv := fun x ↦ Subsingleton.elim 0 x, right_inv := fun y ↦ Subsingleton.elim 0 y
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp
      map_app' := fun x y ↦ by rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp }
  exact freedman_classification_even oM oS heven ⟨eIso⟩

/-- **Cohomological reformulation of the Smooth `4`-Dimensional Poincaré Conjecture** via
Freedman's `4`-dimensional topological Poincaré theorem. -/
@[megatheorem_corollary]
theorem smoothFourDimensionalPoincareConjecture_iff_subsingleton_integralCohomology_two :
    SmoothFourDimensionalPoincareConjecture ↔
      ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M],
        Subsingleton ((TopCat.of M).integralCohomology 2) →
          Nonempty (M ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  ⟨fun hSPC M _ _ _ _ _ _ hSub ↦ hSPC M (freedman_poincare_homeomorph hSub),
    fun hSub M _ _ _ _ _ _ ⟨e⟩ ↦ by
      have := subsingleton_integralCohomology_two_sphere_four
      exact hSub M (integralCohomologyTwoEquivOfHomeomorph e).symm.toEquiv.subsingleton⟩

end FreedmanDonaldsonCorollaries

end LowDimTopology.FourManifold

end PaperLib
