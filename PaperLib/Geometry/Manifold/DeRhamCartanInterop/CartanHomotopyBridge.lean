module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.Algebra
public import PaperLib.Geometry.Manifold.Bivector
public import PaperLib.Geometry.Manifold.CartanCalculus

import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Interior
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.ModelChart

/-!
# Cartan Magic Formula, Cochain Homotopy, Graded-Commutative Cup Product, and Bivector Contraction

This module bridges the de Rham cohomology infrastructure (`TauCeti.Geometry.Manifold.DeRham`)
with smooth Cartan calculus (`PaperLib.Geometry.Manifold.CartanCalculus`) and smooth alternating
biderivations / bivector fields (`PaperLib.Geometry.Manifold.Bivector`).

## Main results

1. **Cartan magic formula and exactness on closed forms**:
   - `cartanMagic_lieDeriv_exact_on_closed`: for every `k : ℕ`, smooth vector field `X`, and closed
     `k`-form `φ ∈ closedForms I M k`, we have `SmoothForm.lieDeriv X φ ∈ exactForms I M k`.
   - `lieDeriv_mem_closedForms`, `lieDeriv_mem_exactForms`, `lieDeriv_iterated_mem_exactForms`,
     `lieDeriv_bracket_mem_exactForms_of_closed`, and `lieDeriv_wedge_closed_mem_exactForms`.
2. **Cohomology descent and genuine Cartan cochain homotopy**:
   - `lieDerivOnClosed`, `lieDerivCohomology`, `lieDerivCochainMap`, and the explicit cochain
     homotopy `cartanMagicHomotopy I M X : Homotopy (lieDerivCochainMap I M X) 0`.
   - `homologyMap_lieDerivCochainMap_eq_zero`, `lieDeriv_induces_zero_on_deRhamCohomology`,
     `lieDerivCohomology_apply_eq_zero`, and `deRhamCohomology_mk_lieDeriv_eq_zero`.
3. **Graded-commutative de Rham cup product**:
   - `deRhamCohomologyCast` and `deRhamCupProduct` with full cast and class API.
   - `deRhamCupProduct_gradedCommutative`, `deRhamAlgebra_of_mul_gradedCommutative`,
     `deRhamCupProduct_self_eq_zero_of_odd`, `deRhamCupProduct_assoc`,
     `deRhamCupProduct_const_left`, `deRhamCupProduct_const_right`, and
     `deRhamCupProduct_eq_zero_of_finrank_lt`.
4. **Bivector sharp contraction, graded derivation, and second-order BV Leibniz identity**:
   - `sharpVectorField`, `bivectorPairing`, `sharpContraction`, `interior_wedge_gradedDerivation`,
     and `bivector_contraction_gradedDerivation`.
   - `bivectorDoubleContraction`, `bivectorDoubleContraction_skew`,
     `bivectorDoubleContraction_self`, `bivectorDoubleContraction_wedge_one_one`,
     `bivectorDoubleContraction_wedge_mextDeriv`, and `bivectorDoubleContraction_wedge_leibniz`.
   - `cartanMagic_sharpVectorField_exact_on_closed` and `schoutenJacobiator_eq_zero_iff_isPoisson`.
5. **Non-vacuity witnesses**:
   - Explicit nonzero closed forms, nonzero Poisson bivector `wedgeBiderivation`, and non-degenerate
     instantiations on `ℝ` and `EuclideanSpace ℝ (Fin 2)`.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Manifold TauCeti
open scoped ContDiff DirectSum Manifold Topology

namespace DifferentialGeometry.DeRhamCartanInterop

/-! ### 1. Cartan magic formula exactness and closed/exact stability -/

section CartanExactness

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **Cartan's magic formula on closed forms**: for any degree `k`, smooth vector field `X`, and
closed `k`-form `φ`, the Lie derivative `L_X φ` is exact. In degree `0`, `L_X φ = 0 ∈ ⊥`; in
positive degree `k + 1`, `L_X φ = d(ι_X φ)`. -/
theorem cartanMagic_lieDeriv_exact_on_closed {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    SmoothForm.lieDeriv X φ ∈ exactForms I M k := by
  have hd : mextDerivₗ I (F := ℝ) k φ = 0 :=
    (mem_closedForms_iff_mextDerivₗ_eq_zero I φ).mp hφ
  cases k with
  | zero =>
    rw [SmoothForm.lieDeriv_zero_eq_interior_mextDeriv, hd, SmoothForm.interior_zero,
      exactForms_zero]
    exact Submodule.zero_mem ⊥
  | succ k =>
    rw [SmoothForm.lieDeriv_eq_interior_mextDeriv_add, hd, SmoothForm.interior_zero, zero_add,
      exactForms_succ]
    exact LinearMap.mem_range_self (mextDerivₗ I (F := ℝ) k) (φ.interior X)

/-- The Lie derivative of a closed smooth form is closed. -/
theorem lieDeriv_mem_closedForms {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    SmoothForm.lieDeriv X φ ∈ closedForms I M k :=
  exactForms_le_closedForms I k (cartanMagic_lieDeriv_exact_on_closed I X hφ)

/-- The Lie derivative of an exact smooth form is exact. -/
theorem lieDeriv_mem_exactForms {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ exactForms I M k) :
    SmoothForm.lieDeriv X φ ∈ exactForms I M k :=
  cartanMagic_lieDeriv_exact_on_closed I X (exactForms_le_closedForms I k hφ)

/-- Every positive iterate `(L_X)^(n + 1) φ` of a closed form `φ` is exact. -/
theorem lieDeriv_iterated_mem_exactForms {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) (n : ℕ) :
    ((SmoothForm.lieDeriv (I := I) (M := M) (F := ℝ) (k := k) X) ^ (n + 1)) φ ∈
      exactForms I M k := by
  induction n with
  | zero =>
    rw [Nat.zero_add, pow_one]
    exact cartanMagic_lieDeriv_exact_on_closed I X hφ
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact lieDeriv_mem_exactForms I X ih

/-- The Lie derivative of a closed form along the Lie bracket `[X, Y]` of two smooth vector fields
is exact. -/
theorem lieDeriv_bracket_mem_exactForms_of_closed [FiniteDimensional ℝ E] {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    SmoothForm.lieDeriv ((LieAlgebroid.tangent I M).bracket X Y) φ ∈ exactForms I M k :=
  cartanMagic_lieDeriv_exact_on_closed I ((LieAlgebroid.tangent I M).bracket X Y) hφ

/-- On a finite-dimensional manifold, the commutator `L_X (L_Y φ) - L_Y (L_X φ)` of Lie derivatives
on a closed form is exact. -/
theorem lieDeriv_commutator_mem_exactForms_of_closed [FiniteDimensional ℝ E] {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    SmoothForm.lieDeriv X (SmoothForm.lieDeriv Y φ) -
      SmoothForm.lieDeriv Y (SmoothForm.lieDeriv X φ) ∈ exactForms I M k := by
  rw [SmoothForm.lieDeriv_lieDeriv_sub]
  exact lieDeriv_bracket_mem_exactForms_of_closed I X Y hφ

/-- The Lie derivative of the wedge product of two closed forms is exact. -/
theorem lieDeriv_wedge_closed_mem_exactForms {k l : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} {ψ : SmoothForm I M ℝ l}
    (hφ : φ ∈ closedForms I M k) (hψ : ψ ∈ closedForms I M l) :
    SmoothForm.lieDeriv X (SmoothForm.wedge φ ψ) ∈ exactForms I M (k + l) :=
  cartanMagic_lieDeriv_exact_on_closed I X (SmoothForm.wedge_mem_closedForms hφ hψ)

end CartanExactness

/-! ### 2. Cochain endomorphism, Cartan homotopy, and vanishing on de Rham cohomology -/

section CartanHomotopy

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Interior product with a smooth vector field `X`, bundled as an `ℝ`-linear map from smooth
`(k + 1)`-forms to smooth `k`-forms. -/
def interiorLinearMap (k : ℕ) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k where
  toFun φ := φ.interior X
  map_add' φ ψ := SmoothForm.interior_add φ ψ X
  map_smul' c φ := SmoothForm.interior_smul c φ X

/-- Evaluation formula for `interiorLinearMap`. -/
@[simp, grind =] theorem interiorLinearMap_apply (k : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M ℝ (k + 1)) :
    interiorLinearMap I M k X φ = φ.interior X := by rfl

/-- Restriction of `SmoothForm.lieDeriv X` to the submodule of closed `k`-forms. -/
def lieDerivOnClosed (k : ℕ) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    closedForms I M k →ₗ[ℝ] closedForms I M k :=
  (SmoothForm.lieDeriv (I := I) (M := M) (F := ℝ) (k := k) X).restrict
    fun _ hφ ↦ lieDeriv_mem_closedForms I X hφ

/-- Coercion of `lieDerivOnClosed` back to `SmoothForm`. -/
@[simp, grind =] theorem coe_lieDerivOnClosed_apply (k : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : closedForms I M k) :
    (lieDerivOnClosed I M k X φ : SmoothForm I M ℝ k) = SmoothForm.lieDeriv X φ.1 := by rfl

/-- The Lie derivative along `X` as a cochain endomorphism of `deRhamComplex I M`, using
commutativity `d ∘ L_X = L_X ∘ d`. -/
def lieDerivCochainMap (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    deRhamComplex I M ⟶ deRhamComplex I M where
  f k :=
    (deRhamComplexXIso I (M := M) k).hom ≫
      ModuleCat.ofHom (SmoothForm.lieDeriv (I := I) (M := M) (F := ℝ) (k := k) X) ≫
      (deRhamComplexXIso I (M := M) k).inv
  comm' k l hkl := by
    change k + 1 = l at hkl
    subst hkl
    have hd : (deRhamComplex I M).d k (k + 1) =
        (deRhamComplexXIso I (M := M) k).hom ≫
          ModuleCat.ofHom (mextDerivₗ I (F := ℝ) k) ≫
          (deRhamComplexXIso I (M := M) (k + 1)).inv := by
      simpa only [Category.assoc] using (Iso.eq_comp_inv _).mpr (deRhamComplex_d I (M := M) k)
    rw [hd]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    congr 1
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine ModuleCat.hom_ext <| LinearMap.ext fun φ ↦ ?_
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
    exact SmoothForm.mextDerivₗ_lieDeriv X φ

/-- Degreewise action of `lieDerivCochainMap I M X` via `deRhamComplexXIso`. -/
@[simp, grind =] theorem lieDerivCochainMap_f_apply
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) (x : (deRhamComplex I M).X k) :
    (lieDerivCochainMap I M X).f k x =
      (deRhamComplexXIso I (M := M) k).inv
        (SmoothForm.lieDeriv X ((deRhamComplexXIso I (M := M) k).hom x)) := by rfl

private def cartanHomotopyMap (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ i j : ℕ, (deRhamComplex I M).X i ⟶ (deRhamComplex I M).X j
  | k + 1, j =>
      if h : k = j then
        (deRhamComplexXIso I (M := M) (k + 1)).hom ≫
          ModuleCat.ofHom (interiorLinearMap I M k X) ≫
          (deRhamComplexXIso I (M := M) k).inv ≫
          eqToHom (congrArg (deRhamComplex I M).X h)
      else 0
  | 0, _ => 0

private lemma cartanHomotopyMap_succ_self (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (k : ℕ) :
    cartanHomotopyMap I M X (k + 1) k =
      (deRhamComplexXIso I (M := M) (k + 1)).hom ≫
        ModuleCat.ofHom (interiorLinearMap I M k X) ≫
        (deRhamComplexXIso I (M := M) k).inv := by
  simp [cartanHomotopyMap]

/-- **Cartan's magic cochain homotopy**: the degree `-1` interior-product operator `ι_X` furnishes
an explicit cochain homotopy between `lieDerivCochainMap I M X` and `0` on `deRhamComplex I M`. -/
def cartanMagicHomotopy (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Homotopy (lieDerivCochainMap I M X) 0 where
  hom := cartanHomotopyMap I M X
  zero i j hij := by
    cases i with
    | zero => rfl
    | succ k =>
      have hkj : k ≠ j := fun h ↦ hij (by change j + 1 = k + 1; omega)
      simp [cartanHomotopyMap, hkj]
  comm i := by
    cases i with
    | zero =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel 0 1 by simp),
        prevD_eq_zero _ 0 (by simp), add_zero, HomologicalComplex.zero_f_apply, add_zero,
        cartanHomotopyMap_succ_self]
      ext x
      rw [lieDerivCochainMap_f_apply, ModuleCat.comp_apply, deRhamComplex_d_apply,
        ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
        ConcreteCategory.hom_ofHom, interiorLinearMap_apply]
      congr 1
      exact SmoothForm.lieDeriv_zero_eq_interior_mextDeriv X
        ((deRhamComplexXIso I (M := M) 0).hom x)
    | succ k =>
      rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (k + 1) (k + 2) by simp),
        prevD_eq _ (show (ComplexShape.up ℕ).Rel k (k + 1) by simp),
        HomologicalComplex.zero_f_apply, add_zero,
        cartanHomotopyMap_succ_self, cartanHomotopyMap_succ_self]
      ext x
      rw [lieDerivCochainMap_f_apply, ModuleCat.hom_add, LinearMap.add_apply,
        ModuleCat.comp_apply, ModuleCat.comp_apply, deRhamComplex_d_apply,
        ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_apply,
        ConcreteCategory.hom_ofHom, interiorLinearMap_apply,
        ModuleCat.comp_apply, ModuleCat.comp_apply, ConcreteCategory.hom_ofHom,
        interiorLinearMap_apply, deRhamComplex_d_apply, Iso.inv_hom_id_apply, ← map_add]
      congr 1
      exact SmoothForm.lieDeriv_eq_interior_mextDeriv_add X
        ((deRhamComplexXIso I (M := M) (k + 1)).hom x)

/-- Because `lieDerivCochainMap I M X` is null-homotopic via `cartanMagicHomotopy I M X`, its
induced map on categorical de Rham cohomology vanishes in every degree. -/
theorem homologyMap_lieDerivCochainMap_eq_zero
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (k : ℕ) :
    HomologicalComplex.homologyMap (lieDerivCochainMap I M X) k = 0 := by
  rw [(cartanMagicHomotopy I M X).homologyMap_eq k, HomologicalComplex.homologyMap_zero]

/-- The linear endomorphism induced by the Lie derivative `L_X` on `deRhamCohomology I M k`. -/
def lieDerivCohomology (k : ℕ) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I M k :=
  (HomologicalComplex.homologyMap (lieDerivCochainMap I M X) k).hom

/-- On cohomology classes of closed forms, `lieDerivCohomology` acts via `lieDerivOnClosed`. -/
@[simp, grind =] theorem lieDerivCohomology_mk (k : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : closedForms I M k) :
    lieDerivCohomology I M k X (deRhamCohomology.mk I k φ) =
      deRhamCohomology.mk I k (lieDerivOnClosed I M k X φ) := by
  rw [lieDerivCohomology, deRhamCohomology.mk_eq_moduleCatHomologyClass]
  refine (deRhamComplex I M).homologyMap_moduleCatHomologyClass
    (CochainComplex.next ℕ k) _ _ (lieDerivCochainMap I M X) _ _ (lieDerivOnClosed I M k X)
    (fun ψ ↦ ?_) φ
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
    Submodule.subtype_apply, lieDerivCochainMap_f_apply, coe_lieDerivOnClosed_apply]
  change (deRhamComplexXIso I (M := M) k).inv
      (SmoothForm.lieDeriv X
        ((deRhamComplexXIso I (M := M) k).hom ((deRhamComplexXIso I (M := M) k).inv ψ.1))) =
    (deRhamComplexXIso I (M := M) k).inv (SmoothForm.lieDeriv X ψ.1)
  rw [Iso.inv_hom_id_apply]

/-- **Cartan homotopy invariance of de Rham cohomology**: every smooth vector field `X` induces
the zero endomorphism on `deRhamCohomology I M k`. -/
theorem lieDeriv_induces_zero_on_deRhamCohomology (k : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    lieDerivCohomology I M k X = 0 := by
  rw [lieDerivCohomology, homologyMap_lieDerivCochainMap_eq_zero, ModuleCat.hom_zero]

/-- Pointwise vanishing of `lieDerivCohomology I M k X` on every de Rham cohomology class. -/
theorem lieDerivCohomology_apply_eq_zero (k : ℕ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (a : deRhamCohomology I M k) :
    lieDerivCohomology I M k X a = 0 := by
  rw [lieDeriv_induces_zero_on_deRhamCohomology, LinearMap.zero_apply]

/-- The cohomology class of the Lie derivative `L_X φ` of any closed form `φ` is zero. -/
theorem deRhamCohomology_mk_lieDeriv_eq_zero {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    deRhamCohomology.mk I k ⟨SmoothForm.lieDeriv X φ, lieDeriv_mem_closedForms I X hφ⟩ = 0 :=
  (deRhamCohomology.mk_eq_zero_iff I k _).mpr (cartanMagic_lieDeriv_exact_on_closed I X hφ)

end CartanHomotopy

/-! ### 3. Graded-commutative de Rham cup product -/

section DeRhamCupProduct

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- Canonical `ℝ`-linear equivalence transporting de Rham cohomology along a degree equality
`h : k = l`. -/
def deRhamCohomologyCast {k l : ℕ} (h : k = l) :
    deRhamCohomology I M k ≃ₗ[ℝ] deRhamCohomology I M l := by
  subst h
  exact LinearEquiv.refl ℝ _

/-- Degree-transport along `rfl` is the identity. -/
theorem deRhamCohomologyCast_rfl {k : ℕ} (a : deRhamCohomology I M k) :
    deRhamCohomologyCast I M (rfl : k = k) a = a := by rfl

/-- Degree-transport along any self-equality `h : k = k` is the identity. -/
@[simp, grind =] theorem deRhamCohomologyCast_self {k : ℕ} (h : k = k)
    (a : deRhamCohomology I M k) : deRhamCohomologyCast I M h a = a := by rfl

/-- The inverse of `deRhamCohomologyCast I M h` is `deRhamCohomologyCast I M h.symm`. -/
@[simp, grind =] theorem deRhamCohomologyCast_symm {k l : ℕ} (h : k = l) :
    (deRhamCohomologyCast I M h).symm = deRhamCohomologyCast I M h.symm := by
  subst h; rfl

/-- Composition of degree-transports is degree-transport along `h₁.trans h₂`. -/
@[simp, grind =] theorem deRhamCohomologyCast_trans {k l m : ℕ} (h₁ : k = l) (h₂ : l = m)
    (a : deRhamCohomology I M k) :
    deRhamCohomologyCast I M h₂ (deRhamCohomologyCast I M h₁ a) =
      deRhamCohomologyCast I M (h₁.trans h₂) a := by
  subst h₁; subst h₂; rfl

/-- Action of `deRhamCohomologyCast` on cohomology classes represented by forms agreeing under
`Fin.cast`. -/
theorem deRhamCohomologyCast_mk {k l : ℕ} (h : k = l)
    (φ : closedForms I M k) (ψ : closedForms I M l)
    (hφψ : ∀ x (v : Fin k → TangentSpace I x), φ.1.1 x v = ψ.1.1 x (v ∘ Fin.cast h.symm)) :
    deRhamCohomologyCast I M h (deRhamCohomology.mk I k φ) = deRhamCohomology.mk I l ψ := by
  subst h
  have hEq : φ = ψ := Subtype.ext <| Subtype.ext <| funext fun x ↦ by
    ext v; simpa using hφψ x v
  rw [deRhamCohomologyCast_rfl, hEq]

private theorem eq_deRhamCohomologyCast_of_gradedMonoid_eq {k l : ℕ} (h : k = l)
    {a : deRhamCohomology I M k} {b : deRhamCohomology I M l}
    (hab : GradedMonoid.mk k a = GradedMonoid.mk l b) :
    a = deRhamCohomologyCast I M h.symm b := by
  subst h
  simpa only [deRhamCohomologyCast_rfl] using eq_of_heq (Sigma.mk.inj hab).2

/-- The bilinear cup product `⌣ : H^k_dR(M) × H^l_dR(M) → H^{k + l}_dR(M)` induced by the
exterior wedge product of closed differential forms. -/
def deRhamCupProduct (k l : ℕ) :
    deRhamCohomology I M k →ₗ[ℝ] deRhamCohomology I M l →ₗ[ℝ] deRhamCohomology I M (k + l) :=
  deRhamCohomology.wedge I M k l

/-- Unapplied definitional identification of `deRhamCupProduct` with `deRhamCohomology.wedge`. -/
theorem deRhamCupProduct_def (k l : ℕ) :
    deRhamCupProduct I M k l = deRhamCohomology.wedge I M k l := by rfl

/-- On cohomology classes of closed forms, `deRhamCupProduct` is represented by
`SmoothForm.wedge`. -/
@[simp, grind =] theorem deRhamCupProduct_mk (k l : ℕ)
    (φ : closedForms I M k) (ψ : closedForms I M l) :
    deRhamCupProduct I M k l (deRhamCohomology.mk I k φ) (deRhamCohomology.mk I l ψ) =
      deRhamCohomology.mk I (k + l) ⟨_, SmoothForm.wedge_mem_closedForms φ.2 ψ.2⟩ :=
  deRhamCohomology.wedge_mk φ ψ

/-- **Graded commutativity of the de Rham cup product**:
`a ⌣ b = (-1)^(k * l) • cast(b ⌣ a)`. -/
theorem deRhamCupProduct_gradedCommutative (k l : ℕ)
    (a : deRhamCohomology I M k) (b : deRhamCohomology I M l) :
    deRhamCupProduct I M k l a b =
      (-1 : ℝ) ^ (k * l) •
        deRhamCohomologyCast I M (Nat.add_comm l k) (deRhamCupProduct I M l k b a) := by
  have h := eq_deRhamCohomologyCast_of_gradedMonoid_eq I M (Nat.add_comm k l)
    (deRhamCohomology.wedge_comm a b)
  simpa only [deRhamCupProduct_def, map_smul] using h

/-- Graded commutativity in the graded direct-sum de Rham algebra `deRhamAlgebra I M`. -/
theorem deRhamAlgebra_of_mul_gradedCommutative (k l : ℕ)
    (a : deRhamCohomology I M k) (b : deRhamCohomology I M l) :
    DirectSum.of (deRhamCohomology I M) k a * DirectSum.of (deRhamCohomology I M) l b =
      (-1 : ℝ) ^ (k * l) •
        (DirectSum.of (deRhamCohomology I M) l b * DirectSum.of (deRhamCohomology I M) k a) :=
  deRhamAlgebra.of_mul_of_comm a b

/-- The cup square `a ⌣ a` of any odd-degree de Rham cohomology class vanishes. -/
theorem deRhamCupProduct_self_eq_zero_of_odd {k : ℕ} (hk : Odd k)
    (a : deRhamCohomology I M k) :
    deRhamCupProduct I M k k a a = 0 := by
  have hcomm := deRhamCupProduct_gradedCommutative I M k k a a
  rw [deRhamCohomologyCast_self, (hk.mul hk).neg_one_pow, neg_one_smul] at hcomm
  have hadd : deRhamCupProduct I M k k a a + deRhamCupProduct I M k k a a = 0 := by
    nth_rw 1 [hcomm]
    exact neg_add_cancel _
  have htwo : (2 : ℝ) • deRhamCupProduct I M k k a a = 0 := by
    rw [two_smul, hadd]
  exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Associativity of the de Rham cup product up to canonical degree transport. -/
theorem deRhamCupProduct_assoc (k l m : ℕ)
    (a : deRhamCohomology I M k) (b : deRhamCohomology I M l) (c : deRhamCohomology I M m) :
    deRhamCupProduct I M (k + l) m (deRhamCupProduct I M k l a b) c =
      deRhamCohomologyCast I M (Nat.add_assoc k l m).symm
        (deRhamCupProduct I M k (l + m) a (deRhamCupProduct I M l m b c)) := by
  simpa only [deRhamCupProduct_def] using
    eq_deRhamCohomologyCast_of_gradedMonoid_eq I M (Nat.add_assoc k l m)
      (deRhamCohomology.wedge_assoc a b c)

/-- Cup product on the left with a constant degree-zero class acts by scalar multiplication. -/
theorem deRhamCupProduct_const_left (k : ℕ) (r : ℝ) (a : deRhamCohomology I M k) :
    deRhamCupProduct I M 0 k (deRhamCohomology.const I M r) a =
      deRhamCohomologyCast I M (Nat.zero_add k).symm (r • a) := by
  simpa only [deRhamCupProduct_def] using
    eq_deRhamCohomologyCast_of_gradedMonoid_eq I M (Nat.zero_add k)
      (deRhamCohomology.const_wedge r a)

/-- Cup product on the right with a constant degree-zero class acts by scalar multiplication. -/
@[simp, grind =] theorem deRhamCupProduct_const_right (k : ℕ)
    (a : deRhamCohomology I M k) (r : ℝ) :
    deRhamCupProduct I M k 0 a (deRhamCohomology.const I M r) = r • a :=
  deRhamCohomology.wedge_const a r

/-- Above the dimension of the model space, every de Rham cup product vanishes. -/
theorem deRhamCupProduct_eq_zero_of_finrank_lt [FiniteDimensional ℝ E] {k l : ℕ}
    (hkl : Module.finrank ℝ E < k + l)
    (a : deRhamCohomology I M k) (b : deRhamCohomology I M l) :
    deRhamCupProduct I M k l a b = 0 := by
  have : Subsingleton (deRhamCohomology I M (k + l)) :=
    subsingleton_deRhamCohomology_of_finrank_lt I M hkl
  exact Subsingleton.elim _ _

end DeRhamCupProduct

/-! ### 4. Bivector contraction, graded derivation, and second-order BV Leibniz identity -/

section GradedInteriorAndDoubleContraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Canonical `ℝ`-linear equivalence transporting `SmoothForm I M ℝ k` along `h : k = l`. -/
def smoothFormCast {k l : ℕ} (h : k = l) :
    SmoothForm I M ℝ k ≃ₗ[ℝ] SmoothForm I M ℝ l := by
  subst h
  exact LinearEquiv.refl ℝ _

/-- Degree-transport of smooth forms along `rfl` is the identity. -/
@[simp, grind =] theorem smoothFormCast_rfl {k : ℕ} (φ : SmoothForm I M ℝ k) :
    smoothFormCast (rfl : k = k) φ = φ := by rfl

/-- Pointwise evaluation formula for `smoothFormCast`. -/
@[grind =] theorem smoothFormCast_apply_eval {k l : ℕ} (h : k = l)
    (φ : SmoothForm I M ℝ k) (x : M) (v : Fin l → TangentSpace I x) :
    (smoothFormCast h φ).1 x v = φ.1 x (v ∘ Fin.cast h) := by
  subst h; rfl

/-- Composition of `smoothFormCast` transports is transport along `h₁.trans h₂`. -/
@[simp, grind =] theorem smoothFormCast_trans {k l m : ℕ} (h₁ : k = l) (h₂ : l = m)
    (φ : SmoothForm I M ℝ k) :
    smoothFormCast h₂ (smoothFormCast h₁ φ) = smoothFormCast (h₁.trans h₂) φ := by
  subst h₁; subst h₂; rfl

/-- Interior product commutes with `smoothFormCast`. -/
theorem interior_smoothFormCast {k l : ℕ} (h : k = l) (φ : SmoothForm I M ℝ (k + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (smoothFormCast (congrArg (· + 1) h) φ).interior X = smoothFormCast h (φ.interior X) := by
  subst h; rfl

/-- **Graded derivation rule for interior product**: for `φ` of degree `k + 1` and `ψ` of degree
`l + 1`, `ι_X (φ ∧ ψ) = cast(ι_X φ ∧ ψ) + (-1)^(k + 1) • (φ ∧ ι_X ψ)`. -/
theorem interior_wedge_gradedDerivation {k l : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ (k + 1)) (ψ : SmoothForm I M ℝ (l + 1)) :
    (SmoothForm.wedge φ ψ).interior X =
      smoothFormCast (show k + (l + 1) = k + 1 + l by omega)
        (SmoothForm.wedge (φ.interior X) ψ) +
        (-1 : ℝ) ^ (k + 1) • SmoothForm.wedge φ (ψ.interior X) := by
  apply Subtype.ext
  funext x
  ext v
  have hraw := RoughForm.interior_wedge_apply (I := I) (X := fun y ↦ X y) φ.1 ψ.1 x v
  simpa only [SmoothForm.coe_interior, SmoothForm.coe_wedge,
    SmoothForm.add_toRoughForm, SmoothForm.smul_toRoughForm,
    Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, smoothFormCast_apply_eval] using hraw

/-- Double contraction `φ ↦ ι_Y (ι_X φ)` along two smooth vector fields `X, Y`, bundled as an
`ℝ`-linear operator of degree `-2`. -/
def bivectorDoubleContraction {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    SmoothForm I M ℝ (k + 2) →ₗ[ℝ] SmoothForm I M ℝ k where
  toFun φ := (φ.interior X).interior Y
  map_add' φ ψ := by rw [SmoothForm.interior_add, SmoothForm.interior_add]
  map_smul' c φ := by rw [SmoothForm.interior_smul, SmoothForm.interior_smul]; rfl

/-- Evaluation formula for `bivectorDoubleContraction`. -/
@[simp, grind =] theorem bivectorDoubleContraction_apply {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (φ : SmoothForm I M ℝ (k + 2)) :
    bivectorDoubleContraction X Y φ = (φ.interior X).interior Y := by rfl

/-- Skew-symmetry of `bivectorDoubleContraction` in the two vector-field arguments. -/
theorem bivectorDoubleContraction_skew {k : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    bivectorDoubleContraction (I := I) (M := M) (k := k) Y X =
      -bivectorDoubleContraction X Y :=
  LinearMap.ext fun φ ↦ SmoothForm.interior_swap φ X Y

/-- Repeated double contraction along the same vector field vanishes. -/
@[simp, grind =] theorem bivectorDoubleContraction_self {k : ℕ}
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    bivectorDoubleContraction (I := I) (M := M) (k := k) X X = 0 :=
  LinearMap.ext fun φ ↦ SmoothForm.interior_self φ X

/-- Action of `bivectorDoubleContraction X Y` on the wedge `α ∧ β` of two smooth `1`-forms. -/
theorem bivectorDoubleContraction_wedge_one_one
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α β : SmoothForm I M ℝ 1) :
    bivectorDoubleContraction (k := 0) X Y (SmoothForm.wedge α β) =
      SmoothForm.ofFunction
        (SmoothForm.evalVectorField α X * SmoothForm.evalVectorField β Y -
          SmoothForm.evalVectorField α Y * SmoothForm.evalVectorField β X) := by
  apply Subtype.ext
  funext x
  ext v
  have hv : Matrix.vecCons (X x) (Matrix.vecCons (Y x) v) = ![X x, Y x] := by
    ext i
    fin_cases i <;> rfl
  rw [bivectorDoubleContraction_apply, SmoothForm.interior_apply, SmoothForm.interior_apply,
    hv, SmoothForm.wedge_apply_one_one, SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_apply_apply_vec, SmoothForm.degreeOneEquiv_apply_apply_vec,
    SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- **Second-order graded Leibniz / Batalin–Vilkovisky identity** for double contraction on
wedge products:
`ι_Y ι_X (φ ∧ ψ) = cast(ι_Y ι_X φ ∧ ψ) + (φ ∧ ι_Y ι_X ψ)`
`+ (-1)^(k + 1) • cast(ι_X φ ∧ ι_Y ψ - ι_Y φ ∧ ι_X ψ)`. -/
theorem bivectorDoubleContraction_wedge_leibniz {k l : ℕ}
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (φ : SmoothForm I M ℝ (k + 2)) (ψ : SmoothForm I M ℝ (l + 2)) :
    bivectorDoubleContraction (k := k + 2 + l) X Y (SmoothForm.wedge φ ψ) =
      smoothFormCast (show k + (l + 2) = k + 2 + l by omega)
        (SmoothForm.wedge (bivectorDoubleContraction X Y φ) ψ) +
      SmoothForm.wedge φ (bivectorDoubleContraction X Y ψ) +
      (-1 : ℝ) ^ (k + 1) •
        smoothFormCast (show (k + 1) + (l + 1) = k + 2 + l by omega)
          (SmoothForm.wedge (φ.interior X) (ψ.interior Y) -
            SmoothForm.wedge (φ.interior Y) (ψ.interior X)) := by
  have h1 : (SmoothForm.wedge φ ψ).interior X =
      smoothFormCast (show (k + 1) + (l + 2) = (k + 2 + l) + 1 by omega)
        (SmoothForm.wedge (φ.interior X) ψ) +
      (-1 : ℝ) ^ (k + 2) • SmoothForm.wedge φ (ψ.interior X) :=
    interior_wedge_gradedDerivation X φ ψ
  have h2a :
      (smoothFormCast (show (k + 1) + (l + 2) = (k + 2 + l) + 1 by omega)
        (SmoothForm.wedge (φ.interior X) ψ)).interior Y =
      smoothFormCast (show k + (l + 2) = k + 2 + l by omega)
        (SmoothForm.wedge ((φ.interior X).interior Y) ψ) +
      (-1 : ℝ) ^ (k + 1) •
        smoothFormCast (show (k + 1) + (l + 1) = k + 2 + l by omega)
          (SmoothForm.wedge (φ.interior X) (ψ.interior Y)) := by
    have hcast := interior_smoothFormCast (h := show (k + 1) + (l + 1) = k + 2 + l by omega)
      (SmoothForm.wedge (φ.interior X) ψ) Y
    rw [hcast, interior_wedge_gradedDerivation Y (φ.interior X) ψ, map_add, map_smul,
      smoothFormCast_trans]
  have h2b :
      (SmoothForm.wedge φ (ψ.interior X)).interior Y =
      smoothFormCast (show (k + 1) + (l + 1) = k + 2 + l by omega)
        (SmoothForm.wedge (φ.interior Y) (ψ.interior X)) +
      (-1 : ℝ) ^ (k + 2) • SmoothForm.wedge φ ((ψ.interior X).interior Y) :=
    interior_wedge_gradedDerivation Y φ (ψ.interior X)
  have hsq : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ (k + 2) = 1 := by
    rw [← pow_add, show (k + 2) + (k + 2) = 2 * (k + 2) by omega, pow_mul]
    norm_num
  have hsign : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by
    rw [pow_succ]; ring
  rw [bivectorDoubleContraction_apply, h1, SmoothForm.interior_add, SmoothForm.interior_smul,
    h2a, h2b, smul_add, smul_smul, hsq, one_smul, map_sub, smul_sub, hsign, neg_smul]
  simp only [bivectorDoubleContraction_apply]
  abel

end GradedInteriorAndDoubleContraction

section DoubleContractionExact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On the wedge `df ∧ dg` of exact differentials, `bivectorDoubleContraction X Y` recovers
`LinearMap.wedgeBiderivation (vectorFieldDerivation Y) (vectorFieldDerivation X) f g`. -/
theorem bivectorDoubleContraction_wedge_mextDeriv
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (f g : C^∞⟮I, M; ℝ⟯) :
    bivectorDoubleContraction (k := 0) X Y
      (SmoothForm.wedge (mextDerivₗ I 0 (SmoothForm.ofFunction f))
        (mextDerivₗ I 0 (SmoothForm.ofFunction g))) =
      SmoothForm.ofFunction
        (LinearMap.wedgeBiderivation (vectorFieldDerivation Y) (vectorFieldDerivation X) f g) := by
  rw [bivectorDoubleContraction_wedge_one_one]
  congr 1
  ext x
  rw [ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.evalVectorField_apply, SmoothForm.evalVectorField_apply,
    SmoothForm.evalVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, LinearMap.wedgeBiderivation_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

end DoubleContractionExact

section AlgebraicSchouten

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An alternating `R`-biderivation `Λ` on a commutative `R`-algebra `A` is a Poisson bracket if
and only if its Schouten–Jacobiator derivation `hΛ.schoutenJacobiator f g` vanishes for all
`f, g : A`. -/
theorem schoutenJacobiator_eq_zero_iff_isPoisson
    {Λ : A →ₗ[R] A →ₗ[R] A} (hΛ : Λ.IsAlternatingBiderivation) :
    (∀ f g : A, hΛ.schoutenJacobiator f g = 0) ↔ Λ.IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  constructor
  · intro hS
    refine ⟨hΛ, fun f g h ↦ ?_⟩
    have h0 := congrArg (fun D : Derivation R A A ↦ D h) (hS f g)
    simpa only [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      zero_apply] using h0
  · intro hP f g
    ext h
    simpa only [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
      zero_apply] using hP.2 f g h

end AlgebraicSchouten

section BivectorSharpContraction

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}

/-- Smooth vector field `Λ♯(α)` obtained by applying the sharp bundle section `hΛ.sharpSection`
pointwise to a smooth real `1`-form `α`. -/
def sharpVectorField (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x ↦ hΛ.sharpSection x (SmoothForm.degreeOneEquiv α x), fun z ↦
    ((hΛ.sharpSection.contMDiff z).clm_bundle_apply
      (E₁ := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
      (E₂ := TangentSpace I)
      ((SmoothForm.degreeOneEquiv α).contMDiff z))⟩

/-- Pointwise evaluation formula `sharpVectorField hΛ α x = hΛ.sharpAt x (degreeOneEquiv α x)`. -/
@[simp, grind =] theorem sharpVectorField_apply (hΛ : Λ.IsAlternatingBiderivation)
    (α : SmoothForm I M ℝ 1) (x : M) :
    sharpVectorField hΛ α x = hΛ.sharpAt x (SmoothForm.degreeOneEquiv α x) := by
  exact hΛ.sharpSection_apply x (SmoothForm.degreeOneEquiv α x)

/-- On an exact `1`-form `df`, `sharpVectorField hΛ (df)` equals the smooth vector field
associated to the Hamiltonian derivation `g ↦ Λ f g`. -/
@[simp, grind =] theorem sharpVectorField_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f : C^∞⟮I, M; ℝ⟯) :
    sharpVectorField hΛ (mextDerivₗ I 0 (SmoothForm.ofFunction f)) =
      derivationEquivSmoothVectorField (hΛ.rightDerivation f) := by
  ext x
  rw [sharpVectorField_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    hΛ.sharpAt_mvfderiv, Derivation.derivationEquivSmoothVectorField_apply_apply]

/-- `sharpVectorField` sends `0` to `0`. -/
@[simp, grind =] theorem sharpVectorField_zero (hΛ : Λ.IsAlternatingBiderivation) :
    sharpVectorField hΛ (0 : SmoothForm I M ℝ 1) = 0 := by
  ext x
  rw [sharpVectorField_apply, map_zero, ContMDiffSection.coe_zero, Pi.zero_apply, map_zero,
    ContMDiffSection.coe_zero, Pi.zero_apply]

/-- Additivity of `sharpVectorField` in the `1`-form argument. -/
@[simp, grind =] theorem sharpVectorField_add (hΛ : Λ.IsAlternatingBiderivation)
    (α β : SmoothForm I M ℝ 1) :
    sharpVectorField hΛ (α + β) = sharpVectorField hΛ α + sharpVectorField hΛ β := by
  ext x
  rw [sharpVectorField_apply, map_add, ContMDiffSection.coe_add, Pi.add_apply, map_add,
    ContMDiffSection.coe_add, Pi.add_apply, sharpVectorField_apply, sharpVectorField_apply]

/-- Negation law for `sharpVectorField`. -/
@[simp, grind =] theorem sharpVectorField_neg (hΛ : Λ.IsAlternatingBiderivation)
    (α : SmoothForm I M ℝ 1) :
    sharpVectorField hΛ (-α) = -sharpVectorField hΛ α := by
  ext x
  rw [sharpVectorField_apply, map_neg, ContMDiffSection.coe_neg, Pi.neg_apply, map_neg,
    ContMDiffSection.coe_neg, Pi.neg_apply, sharpVectorField_apply]

/-- Subtraction law for `sharpVectorField`. -/
@[simp, grind =] theorem sharpVectorField_sub (hΛ : Λ.IsAlternatingBiderivation)
    (α β : SmoothForm I M ℝ 1) :
    sharpVectorField hΛ (α - β) = sharpVectorField hΛ α - sharpVectorField hΛ β := by
  rw [sub_eq_add_neg, sharpVectorField_add, sharpVectorField_neg, sub_eq_add_neg]

/-- `ℝ`-linearity of `sharpVectorField` in the `1`-form argument. -/
@[simp, grind =] theorem sharpVectorField_smul (hΛ : Λ.IsAlternatingBiderivation)
    (c : ℝ) (α : SmoothForm I M ℝ 1) :
    sharpVectorField hΛ (c • α) = c • sharpVectorField hΛ α := by
  ext x
  rw [sharpVectorField_apply, map_smul, ContMDiffSection.coe_smul, Pi.smul_apply, map_smul,
    ContMDiffSection.coe_smul, Pi.smul_apply, sharpVectorField_apply]

/-- `C^∞⟮I, M; ℝ⟯`-linearity of `sharpVectorField` in the `1`-form argument. -/
@[simp, grind =] theorem sharpVectorField_smul_contMDiffMap (hΛ : Λ.IsAlternatingBiderivation)
    (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M ℝ 1) :
    sharpVectorField hΛ (f • α) = f • sharpVectorField hΛ α := by
  ext x
  rw [sharpVectorField_apply, SmoothForm.degreeOneEquiv_smul_contMDiffMap,
    ContMDiffSection.smul_apply, map_smul, ContMDiffSection.smul_apply, sharpVectorField_apply]

/-- Smooth bivector pairing `Λ(α, β) = β(Λ♯(α))` of two smooth real `1`-forms `α, β`. -/
def bivectorPairing (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    C^∞⟮I, M; ℝ⟯ :=
  SmoothForm.evalVectorField β (sharpVectorField hΛ α)

/-- Pointwise evaluation formula `bivectorPairing hΛ α β x = hΛ.bivectorAt x (α_x) (β_x)`. -/
@[simp, grind =] theorem bivectorPairing_apply (hΛ : Λ.IsAlternatingBiderivation)
    (α β : SmoothForm I M ℝ 1) (x : M) :
    bivectorPairing hΛ α β x =
      hΛ.bivectorAt x (SmoothForm.degreeOneEquiv α x) (SmoothForm.degreeOneEquiv β x) := by
  rw [bivectorPairing, SmoothForm.evalVectorField_apply, sharpVectorField_apply,
    hΛ.bivectorAt_apply]

/-- Skew-symmetry `Λ(α, β) = -Λ(β, α)` of `bivectorPairing`. -/
theorem bivectorPairing_skew (hΛ : Λ.IsAlternatingBiderivation)
    (α β : SmoothForm I M ℝ 1) :
    bivectorPairing hΛ α β = -bivectorPairing hΛ β α := by
  ext x
  rw [bivectorPairing_apply, ContMDiffMap.coe_neg, Pi.neg_apply, bivectorPairing_apply,
    hΛ.bivectorAt_skew]

/-- Diagonal vanishing `Λ(α, α) = 0` of `bivectorPairing`. -/
@[simp, grind =] theorem bivectorPairing_self (hΛ : Λ.IsAlternatingBiderivation)
    (α : SmoothForm I M ℝ 1) :
    bivectorPairing hΛ α α = 0 := by
  ext x
  rw [bivectorPairing_apply, ContMDiffMap.coe_zero, Pi.zero_apply, hΛ.bivectorAt_self]

/-- Evaluating `bivectorPairing hΛ` on exact differentials `(df, dg)` recovers `Λ f g`. -/
@[simp, grind =] theorem bivectorPairing_mextDeriv_ofFunction
    (hΛ : Λ.IsAlternatingBiderivation) (f g : C^∞⟮I, M; ℝ⟯) :
    bivectorPairing hΛ (mextDerivₗ I 0 (SmoothForm.ofFunction f))
      (mextDerivₗ I 0 (SmoothForm.ofFunction g)) = Λ f g := by
  ext x
  rw [bivectorPairing_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    SmoothForm.degreeOneEquiv_mextDeriv_ofFunction, hΛ.bivectorAt_mvfderiv]

/-- Contraction operator `ι_{Λ♯(α)} : Ω^{k + 1}(M) →ₗ[ℝ] Ω^k(M)` along the sharp vector field
associated to a bivector `hΛ` and `1`-form `α`. -/
def sharpContraction {k : ℕ} (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) :
    SmoothForm I M ℝ (k + 1) →ₗ[ℝ] SmoothForm I M ℝ k :=
  interiorLinearMap I M k (sharpVectorField hΛ α)

/-- Evaluation formula for `sharpContraction`. -/
@[simp, grind =] theorem sharpContraction_apply {k : ℕ} (hΛ : Λ.IsAlternatingBiderivation)
    (α : SmoothForm I M ℝ 1) (φ : SmoothForm I M ℝ (k + 1)) :
    sharpContraction hΛ α φ = φ.interior (sharpVectorField hΛ α) := by rfl

/-- Repeated sharp contraction along the same `1`-form vanishes. -/
theorem sharpContraction_comp_self {k : ℕ} (hΛ : Λ.IsAlternatingBiderivation)
    (α : SmoothForm I M ℝ 1) (φ : SmoothForm I M ℝ (k + 2)) :
    sharpContraction hΛ α (sharpContraction hΛ α φ) = 0 :=
  SmoothForm.interior_self φ (sharpVectorField hΛ α)

/-- On a `1`-form `β`, `sharpContraction hΛ α β` is the `0`-form corresponding to
`bivectorPairing hΛ α β`. -/
theorem sharpContraction_one_eq_ofFunction_bivectorPairing
    (hΛ : Λ.IsAlternatingBiderivation) (α β : SmoothForm I M ℝ 1) :
    sharpContraction hΛ α β = SmoothForm.ofFunction (bivectorPairing hΛ α β) := by
  apply Subtype.ext
  funext x
  ext v
  have hv : Matrix.vecCons (sharpVectorField hΛ α x) v = ![sharpVectorField hΛ α x] := by
    ext i; fin_cases i; rfl
  rw [sharpContraction_apply, SmoothForm.interior_apply, hv, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, bivectorPairing_apply, hΛ.bivectorAt_apply,
    ← sharpVectorField_apply, SmoothForm.degreeOneEquiv_apply_apply_vec]

/-- **Bivector contraction graded derivation**: contraction by the sharp vector field `Λ♯(α)` of an
alternating biderivation `hΛ` is a graded derivation of degree `-1` on the exterior algebra of
smooth differential forms. -/
theorem bivector_contraction_gradedDerivation {k l : ℕ}
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1)
    (φ : SmoothForm I M ℝ (k + 1)) (ψ : SmoothForm I M ℝ (l + 1)) :
    sharpContraction (k := k + 1 + l) hΛ α (SmoothForm.wedge φ ψ) =
      smoothFormCast (show k + (l + 1) = k + 1 + l by omega)
        (SmoothForm.wedge (sharpContraction hΛ α φ) ψ) +
        (-1 : ℝ) ^ (k + 1) • SmoothForm.wedge φ (sharpContraction hΛ α ψ) :=
  interior_wedge_gradedDerivation (sharpVectorField hΛ α) φ ψ

/-- The Lie derivative along any bivector sharp vector field `Λ♯(α)` sends closed forms to exact
forms. -/
theorem cartanMagic_sharpVectorField_exact_on_closed {k : ℕ}
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1)
    {φ : SmoothForm I M ℝ k} (hφ : φ ∈ closedForms I M k) :
    SmoothForm.lieDeriv (sharpVectorField hΛ α) φ ∈ exactForms I M k :=
  cartanMagic_lieDeriv_exact_on_closed I (sharpVectorField hΛ α) hφ

/-- Every bivector sharp vector field `Λ♯(α)` induces the zero endomorphism on de Rham
cohomology. -/
theorem lieDerivCohomology_sharpVectorField_eq_zero (k : ℕ)
    (hΛ : Λ.IsAlternatingBiderivation) (α : SmoothForm I M ℝ 1) :
    lieDerivCohomology I M k (sharpVectorField hΛ α) = 0 :=
  lieDeriv_induces_zero_on_deRhamCohomology I M k (sharpVectorField hΛ α)

end BivectorSharpContraction

/-! ### 5. Concrete non-vacuity witnesses on `ℝ` and `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitnesses

/-- The coordinate `1`-form `dx` on `ℝ`, realized as the exterior derivative of the identity
function. -/
def realCoordOneForm : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, ℝ) 0 (SmoothForm.ofFunction ContMDiffMap.id)

/-- `realCoordOneForm` is closed and nonzero on `ℝ`, and its degree-zero unit cohomology class is
nonzero with self-cup-product equal to itself. -/
theorem witness_real_closedForms_and_cupProduct :
    realCoordOneForm ∈ closedForms 𝓘(ℝ, ℝ) ℝ 1 ∧
      realCoordOneForm ≠ 0 ∧
      deRhamCohomology.const 𝓘(ℝ, ℝ) ℝ 1 ≠ 0 ∧
      deRhamCupProduct 𝓘(ℝ, ℝ) ℝ 0 0
        (deRhamCohomology.const 𝓘(ℝ, ℝ) ℝ 1) (deRhamCohomology.const 𝓘(ℝ, ℝ) ℝ 1) =
        deRhamCohomology.const 𝓘(ℝ, ℝ) ℝ 1 := by
  refine ⟨mextDerivₗ_mem_closedForms 𝓘(ℝ, ℝ) 0 _, ?_, ?_, ?_⟩
  · intro h0
    let v₁ : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (1 : ℝ)
    have hval := congrArg (fun η : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1 ↦ η.1 (0 : ℝ) ![v₁]) h0
    have hcoeid : (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) = (id : ℝ → ℝ) := rfl
    have hid : realCoordOneForm.1 (0 : ℝ) ![v₁] = 1 := by
      rw [realCoordOneForm, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
        mextDeriv_ofFunction_apply, hcoeid, mfderiv_id]
      rfl
    have h0eval : (0 : SmoothForm 𝓘(ℝ, ℝ) ℝ ℝ 1).1 (0 : ℝ) ![v₁] = 0 := rfl
    rw [hid, h0eval] at hval
    exact one_ne_zero hval
  · intro h0
    have hinj := deRhamCohomology.const_injective (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    have h1 : (1 : ℝ) = 0 := hinj (by rw [h0, map_zero])
    exact one_ne_zero h1
  · rw [deRhamCupProduct_const_right, one_smul]

/-- Coordinate smooth function `p ↦ p i` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclid2CoordFun (i : Fin 2) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
  ⟨EuclideanSpace.proj i, (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).contDiff.contMDiff⟩

/-- Coordinate `1`-form `dx_i` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclid2CoordOneForm (i : Fin 2) :
    SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1 :=
  mextDerivₗ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 0 (SmoothForm.ofFunction (euclid2CoordFun i))

private def euclid2CoordTangent (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  EuclideanSpace.single i (1 : ℝ)

/-- Constant unit coordinate vector field `∂_i` on `EuclideanSpace ℝ (Fin 2)`. -/
def euclid2CoordVectorField (i : Fin 2) :
    Cₛ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)); EuclideanSpace ℝ (Fin 2),
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) → Type _)⟯ :=
  ⟨constVectorField (EuclideanSpace.single i (1 : ℝ)),
    contMDiff_constVectorField (EuclideanSpace.single i (1 : ℝ))⟩

private lemma euclid2CoordFun_mvfderiv (i : Fin 2) (p : EuclideanSpace ℝ (Fin 2))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (euclid2CoordFun i) p v =
      EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i v := by
  have hf : (euclid2CoordFun i : EuclideanSpace ℝ (Fin 2) → ℝ) =
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i : EuclideanSpace ℝ (Fin 2) → ℝ) := rfl
  rw [mvfderiv_apply_eq_mfderiv_apply, hf, mfderiv_eq_fderiv,
    ContinuousLinearMap.fderiv]
  rfl

private lemma euclid2CoordDerivation_apply (i j : Fin 2) :
    vectorFieldDerivation (euclid2CoordVectorField i) (euclid2CoordFun j) =
      if i = j then 1 else 0 := by
  ext p
  rw [ContMDiffSection.vectorFieldDerivation_apply_apply, euclid2CoordFun_mvfderiv,
    show (euclid2CoordVectorField i) p = constVectorField (EuclideanSpace.single i (1 : ℝ)) p
      from rfl, constVectorField_apply]
  change (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) j = _
  by_cases hij : i = j
  · subst hij
    simp [EuclideanSpace.single]
  · simp [hij, EuclideanSpace.single, Ne.symm hij]

/-- Standard symplectic/Poisson bivector `∂_0 ∧ ∂_1` on `EuclideanSpace ℝ (Fin 2)` constructed via
`LinearMap.wedgeBiderivation`. -/
def euclid2StandardBivector :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ :=
  LinearMap.wedgeBiderivation
    (vectorFieldDerivation (euclid2CoordVectorField 1))
    (vectorFieldDerivation (euclid2CoordVectorField 0))

/-- `euclid2StandardBivector` is an alternating biderivation on `C^∞(ℝ²)`. -/
theorem isAlternatingBiderivation_euclid2StandardBivector :
    euclid2StandardBivector.IsAlternatingBiderivation :=
  LinearMap.isAlternatingBiderivation_wedgeBiderivation _ _

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: the `2`-form `dx_0 ∧ dx_1` is
closed and nonzero, the standard bivector `euclid2StandardBivector` is nonzero with
`bivectorPairing (dx_0, dx_1) = 1`, `bivectorDoubleContraction ∂_0 ∂_1 (dx_0 ∧ dx_1) = 1`, and
`sharpContraction (dx_0) (dx_0 ∧ dx_1)` is nonzero. -/
theorem witness_euclid2_bivector_and_forms :
    let η := SmoothForm.wedge (euclid2CoordOneForm 0) (euclid2CoordOneForm 1)
    let hΛ := isAlternatingBiderivation_euclid2StandardBivector
    η ∈ closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 ∧
      η ≠ 0 ∧
      euclid2StandardBivector ≠ 0 ∧
      bivectorPairing hΛ (euclid2CoordOneForm 0) (euclid2CoordOneForm 1) = 1 ∧
      bivectorDoubleContraction (k := 0) (euclid2CoordVectorField 0)
        (euclid2CoordVectorField 1) η = SmoothForm.ofFunction 1 ∧
      sharpContraction (k := 1) hΛ (euclid2CoordOneForm 0) η ≠ 0 ∧
      SmoothForm.lieDeriv (sharpVectorField hΛ (euclid2CoordOneForm 0)) η ∈
        exactForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 := by
  intro η hΛ
  have hηclosed :
      η ∈ closedForms 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 :=
    SmoothForm.wedge_mem_closedForms (mextDerivₗ_mem_closedForms _ 0 _)
      (mextDerivₗ_mem_closedForms _ 0 _)
  have hpair : bivectorPairing hΛ (euclid2CoordOneForm 0) (euclid2CoordOneForm 1) = 1 := by
    rw [euclid2CoordOneForm, euclid2CoordOneForm, bivectorPairing_mextDeriv_ofFunction,
      euclid2StandardBivector, LinearMap.wedgeBiderivation_apply,
      euclid2CoordDerivation_apply 0 0, euclid2CoordDerivation_apply 1 1,
      euclid2CoordDerivation_apply 1 0, euclid2CoordDerivation_apply 0 1]
    simp
  have hdbl :
      bivectorDoubleContraction (k := 0) (euclid2CoordVectorField 0)
        (euclid2CoordVectorField 1) η = SmoothForm.ofFunction 1 := by
    rw [show η = SmoothForm.wedge (euclid2CoordOneForm 0) (euclid2CoordOneForm 1) from rfl,
      euclid2CoordOneForm, euclid2CoordOneForm, bivectorDoubleContraction_wedge_mextDeriv,
      LinearMap.wedgeBiderivation_apply, euclid2CoordDerivation_apply 0 0,
      euclid2CoordDerivation_apply 1 1, euclid2CoordDerivation_apply 1 0,
      euclid2CoordDerivation_apply 0 1]
    simp
  have hηne : η ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hdbl
    have hv := congrArg (fun ζ : SmoothForm _ _ ℝ 0 ↦ ζ.1 0 0) hdbl
    have h0eval : (0 : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) ℝ 0).1 0 0 = 0 := rfl
    have h1eval : (SmoothForm.ofFunction (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
        (M := EuclideanSpace ℝ (Fin 2)) (1 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
          EuclideanSpace ℝ (Fin 2); ℝ⟯)).1 0 0 = 1 := by
      rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]; rfl
    rw [h0eval, h1eval] at hv
    exact zero_ne_one hv
  have hΛne : euclid2StandardBivector ≠ 0 := by
    intro h0
    have h1 : bivectorPairing hΛ (euclid2CoordOneForm 0) (euclid2CoordOneForm 1) = 0 := by
      rw [euclid2CoordOneForm, euclid2CoordOneForm, bivectorPairing_mextDeriv_ofFunction, h0]
      rfl
    rw [hpair] at h1
    have hv := congrArg (fun f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), EuclideanSpace ℝ (Fin 2); ℝ⟯ ↦
      f 0) h1
    exact one_ne_zero hv
  have hsharpne : sharpContraction (k := 1) hΛ (euclid2CoordOneForm 0) η ≠ 0 := by
    intro h0
    have hgrad := bivector_contraction_gradedDerivation hΛ (euclid2CoordOneForm 0)
      (euclid2CoordOneForm 0) (euclid2CoordOneForm 1)
    rw [show SmoothForm.wedge (euclid2CoordOneForm 0) (euclid2CoordOneForm 1) = η from rfl,
      h0, sharpContraction_one_eq_ofFunction_bivectorPairing, bivectorPairing_self,
      sharpContraction_one_eq_ofFunction_bivectorPairing, hpair] at hgrad
    have hzero : SmoothForm.ofFunction (0 : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
        EuclideanSpace ℝ (Fin 2); ℝ⟯) = 0 := by
      apply Subtype.ext; funext x; ext v
      simp [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    rw [hzero, map_zero, LinearMap.zero_apply, map_zero] at hgrad
    have hgrad' : (0 : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ 1) =
        -(SmoothForm.wedge (euclid2CoordOneForm 0) (SmoothForm.ofFunction 1)) := by
      simpa only [zero_add, pow_one, neg_one_smul] using hgrad
    let e₀ : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (0 : EuclideanSpace ℝ (Fin 2)) :=
      euclid2CoordTangent 0 0
    have hv := congrArg (fun ζ : SmoothForm _ _ ℝ 1 ↦
      ζ.1 (0 : EuclideanSpace ℝ (Fin 2)) ![e₀]) hgrad'
    have hdx0 : (euclid2CoordOneForm 0).1 (0 : EuclideanSpace ℝ (Fin 2)) ![e₀] = 1 := by
      rw [euclid2CoordOneForm, mextDerivₗ_apply, SmoothForm.coe_ofFunction,
        mextDeriv_ofFunction_apply, ← mvfderiv_apply_eq_mfderiv_apply,
        euclid2CoordFun_mvfderiv]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 = 1
      simp [EuclideanSpace.single]
    have h0eval : (0 : SmoothForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 2)) ℝ 1).1 (0 : EuclideanSpace ℝ (Fin 2)) ![e₀] = 0 := rfl
    have hv' : (0 : ℝ) = -1 := by
      rw [h0eval] at hv
      simpa only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        SmoothForm.wedge_apply_zero_right, SmoothForm.coe_ofFunction,
        RoughForm.ofFunction_apply, ContMDiffMap.coe_one, Pi.one_apply, mul_one,
        hdx0] using hv
    linarith
  exact ⟨hηclosed, hηne, hΛne, hpair, hdbl, hsharpne,
    cartanMagic_sharpVectorField_exact_on_closed hΛ (euclid2CoordOneForm 0) hηclosed⟩

end ConcreteWitnesses

end DifferentialGeometry.DeRhamCartanInterop
