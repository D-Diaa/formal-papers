/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.TorusBundle
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Topology.Homotopy.Lifting
import all PaperLib.Geometry.Complex.KahlerRicci.Models

/-!
# Morphisms, Lifting, Representations, Isogenies, and Endomorphism Rings of Complex Tori

Foundational theory of holomorphic homomorphisms, endomorphisms, automorphisms, analytic and
rational representations, isogenies, and Gaussian product tori for complex tori
`AddAction.orbitRel.Quotient Γ V` (`V / Γ`), built directly on `Mathlib`, `TauCeti`, and
`PaperLib.Geometry.Complex.TorusBundle`.

## Main definitions

* `PaperLib.AlgebraicGeometry.ComplexTorusHom`, `PaperLib.AlgebraicGeometry.ComplexTorusEnd`,
  `PaperLib.AlgebraicGeometry.ComplexTorusAut`,
  `PaperLib.AlgebraicGeometry.ComplexTorusAut.toDiffeomorph`,
  `PaperLib.AlgebraicGeometry.ComplexTorusHom.ofContinuousLinearMap`,
  `PaperLib.AlgebraicGeometry.ComplexTorusHom.ofLinearMap`: holomorphic torus morphisms.
* `PaperLib.AlgebraicGeometry.ComplexTorusHom.liftLinearMap`,
  `PaperLib.AlgebraicGeometry.ComplexTorusHom.equivLinearMap`,
  `PaperLib.AlgebraicGeometry.ComplexTorusEnd.ringEquivLinearMap`,
  `PaperLib.AlgebraicGeometry.ComplexTorusAut.mulEquivLinearEquiv`: `ℂ`-linear lifting.
* `PaperLib.AlgebraicGeometry.analyticRep`, `PaperLib.AlgebraicGeometry.rationalRep`,
  `PaperLib.AlgebraicGeometry.ComplexTorusHom.ratEndAlgEquiv`,
  `PaperLib.AlgebraicGeometry.AreIsogenous`: representations, `ℚ`-endomorphisms, and isogeny.
* `PaperLib.AlgebraicGeometry.gaussianPiLattice`, `PaperLib.AlgebraicGeometry.GaussianPiTorus`,
  `PaperLib.AlgebraicGeometry.complexTorusEndGaussianEquiv`,
  `PaperLib.AlgebraicGeometry.complexTorusAutGaussianEquiv`,
  `PaperLib.AlgebraicGeometry.complexTorusEndGaussianPiEquiv`,
  `PaperLib.AlgebraicGeometry.complexTorusAutGaussianPiEquiv`: Gaussian product torus.

## Main results

* `PaperLib.AlgebraicGeometry.existsUnique_linearMap_of_contMDiff_map_zero`,
  `PaperLib.AlgebraicGeometry.ComplexTorusHom.liftLinearMap_unique`: unique `ℂ`-linear lifting.
* `PaperLib.AlgebraicGeometry.rationalRep_apply_coe`,
  `PaperLib.AlgebraicGeometry.finrank_complexTorusEnd_le`: `ℤ`-freeness and rank bound
  `finrank ℤ (ComplexTorusEnd Γ) ≤ 2 * (finrank ℂ V) ^ 2`.
* `PaperLib.AlgebraicGeometry.ComplexTorusHom.isTorusIsogeny_iff_bijective_liftLinearMap`,
  `PaperLib.AlgebraicGeometry.ComplexTorusHom.exists_isogeny_quasiInverse`,
  `PaperLib.AlgebraicGeometry.areIsogenous_finrank_end_eq`: isogeny criterion, quasi-inverse,
  and `ℤ`-rank invariance under isogeny.
* `PaperLib.AlgebraicGeometry.natCard_complexTorusAutGaussian`,
  `PaperLib.AlgebraicGeometry.finrank_complexTorusEnd_gaussianPi`: automorphism cardinality `4` on
  `PaperLib.Geometry.Complex.GaussianComplexTorus` and maximal `ℤ`-rank `2 * n ^ 2` on
  `GaussianPiTorus n`.

## References

* Ch. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, Ch. 1,
  §§1.1–1.3.
-/

public section

open Function Set
open scoped ContDiff Manifold TensorProduct

namespace PaperLib.AlgebraicGeometry

noncomputable section

/-! ### Part 1: Complex torus morphisms, endomorphisms, and automorphisms -/

/-- A holomorphic group homomorphism between complex tori `V / Γ` and `V' / Γ'`, bundling an
additive group homomorphism with `C^∞` complex differentiability
(`ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V') ∞`). -/
structure ComplexTorusHom {V V' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [LocallyCompactSpace V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
    (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    (Γ' : Submodule ℤ V') [DiscreteTopology Γ'] where
  /-- The underlying additive group homomorphism between the quotient tori. -/
  toAddMonoidHom : AddAction.orbitRel.Quotient Γ V →+ AddAction.orbitRel.Quotient Γ' V'
  /-- Holomorphicity (`C^∞` complex differentiability) of the underlying map. -/
  contMDiff_toFun : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V') ∞ toAddMonoidHom

namespace ComplexTorusHom

section

variable {V V' V'' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [LocallyCompactSpace V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
  [NormedAddCommGroup V''] [NormedSpace ℂ V''] [LocallyCompactSpace V'']
  {Γ : Submodule ℤ V} [DiscreteTopology Γ]
  {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']
  {Γ'' : Submodule ℤ V''} [DiscreteTopology Γ'']

/-- Projection to `toAddMonoidHom` is injective. -/
theorem toAddMonoidHom_injective : Injective (toAddMonoidHom : ComplexTorusHom Γ Γ' → _)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : FunLike (ComplexTorusHom Γ Γ')
    (AddAction.orbitRel.Quotient Γ V) (AddAction.orbitRel.Quotient Γ' V') where
  coe f := f.toAddMonoidHom
  coe_injective _ _ h := toAddMonoidHom_injective (DFunLike.coe_injective h)

/-- Two complex torus morphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : ComplexTorusHom Γ Γ'} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

instance : AddMonoidHomClass (ComplexTorusHom Γ Γ')
    (AddAction.orbitRel.Quotient Γ V) (AddAction.orbitRel.Quotient Γ' V') where
  map_add f := f.toAddMonoidHom.map_add
  map_zero f := f.toAddMonoidHom.map_zero

@[simp] theorem coe_toAddMonoidHom (f : ComplexTorusHom Γ Γ') : ⇑f.toAddMonoidHom = f := rfl

/-- Underlying holomorphic regularity of a complex torus morphism. -/
theorem contMDiff (f : ComplexTorusHom Γ Γ') : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V') ∞ f := f.contMDiff_toFun

/-- A complex torus morphism is continuous. -/
@[continuity, fun_prop]
theorem continuous (f : ComplexTorusHom Γ Γ') : Continuous f := f.contMDiff_toFun.continuous

variable (Γ) in
/-- The identity morphism on a complex torus `V / Γ`. -/
@[expose] def id : ComplexTorusHom Γ Γ := ⟨AddMonoidHom.id _, contMDiff_id⟩

@[simp] theorem id_apply (x : AddAction.orbitRel.Quotient Γ V) : ComplexTorusHom.id Γ x = x := rfl
@[simp] theorem toAddMonoidHom_id : (ComplexTorusHom.id Γ).toAddMonoidHom = AddMonoidHom.id _ := rfl

/-- Composition of two complex torus morphisms `g ∘ f`. -/
@[expose] def comp (g : ComplexTorusHom Γ' Γ'') (f : ComplexTorusHom Γ Γ') :
    ComplexTorusHom Γ Γ'' :=
  ⟨g.toAddMonoidHom.comp f.toAddMonoidHom, g.contMDiff_toFun.comp f.contMDiff_toFun⟩

@[simp] theorem comp_apply (g : ComplexTorusHom Γ' Γ'') (f : ComplexTorusHom Γ Γ')
    (x : AddAction.orbitRel.Quotient Γ V) : g.comp f x = g (f x) := rfl
@[simp] theorem toAddMonoidHom_comp (g : ComplexTorusHom Γ' Γ'') (f : ComplexTorusHom Γ Γ') :
    (g.comp f).toAddMonoidHom = g.toAddMonoidHom.comp f.toAddMonoidHom := rfl
@[simp] theorem comp_id (f : ComplexTorusHom Γ Γ') : f.comp (ComplexTorusHom.id Γ) = f := rfl
@[simp] theorem id_comp (f : ComplexTorusHom Γ Γ') : (ComplexTorusHom.id Γ').comp f = f := rfl

/-- Composition of complex torus morphisms is associative. -/
theorem comp_assoc {V₃ : Type*} [NormedAddCommGroup V₃] [NormedSpace ℂ V₃]
    [LocallyCompactSpace V₃] {Γ₃ : Submodule ℤ V₃} [DiscreteTopology Γ₃]
    (h : ComplexTorusHom Γ'' Γ₃) (g : ComplexTorusHom Γ' Γ'')
    (f : ComplexTorusHom Γ Γ') : (h.comp g).comp f = h.comp (g.comp f) := rfl

instance : Zero (ComplexTorusHom Γ Γ') := ⟨⟨0, contMDiff_const⟩⟩
instance : Add (ComplexTorusHom Γ Γ') :=
  ⟨fun f g ↦ ⟨f.toAddMonoidHom + g.toAddMonoidHom, f.contMDiff_toFun.add g.contMDiff_toFun⟩⟩
instance : Neg (ComplexTorusHom Γ Γ') :=
  ⟨fun f ↦ ⟨-f.toAddMonoidHom, f.contMDiff_toFun.neg⟩⟩
instance : Sub (ComplexTorusHom Γ Γ') :=
  ⟨fun f g ↦ ⟨f.toAddMonoidHom - g.toAddMonoidHom, f.contMDiff_toFun.sub g.contMDiff_toFun⟩⟩

/-- Pointwise `AddCommMonoid` structure on complex torus morphisms. -/
instance instAddCommMonoid : AddCommMonoid (ComplexTorusHom Γ Γ') where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul n f :=
    { toAddMonoidHom := n • f.toAddMonoidHom
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V') ∞ fun x ↦ n • f x
        simp_rw [← natCast_zsmul]
        exact (TauCeti.contMDiff_zsmul (I := 𝓘(ℂ, V')) (n := ∞) (n : ℤ)).comp f.contMDiff_toFun }
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ n _ := ext fun _ ↦ succ_nsmul _ n
  add_comm _ _ := ext fun _ ↦ add_comm _ _

/-- Pointwise `AddCommGroup` structure on complex torus morphisms. -/
instance instAddCommGroup : AddCommGroup (ComplexTorusHom Γ Γ') where
  __ := instAddCommMonoid
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  zsmul k f :=
    ⟨k • f.toAddMonoidHom,
      (TauCeti.contMDiff_zsmul (I := 𝓘(ℂ, V')) (n := ∞) k).comp f.contMDiff_toFun⟩
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n f := ext fun x ↦ SubNegMonoid.zsmul_succ' n (f x)
  zsmul_neg' n f := ext fun x ↦ SubNegMonoid.zsmul_neg' n (f x)

@[simp] theorem zero_apply (x : AddAction.orbitRel.Quotient Γ V) :
    (0 : ComplexTorusHom Γ Γ') x = 0 := rfl
@[simp] theorem add_apply (f g : ComplexTorusHom Γ Γ') (x : AddAction.orbitRel.Quotient Γ V) :
    (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : ComplexTorusHom Γ Γ') (x : AddAction.orbitRel.Quotient Γ V) :
    (-f) x = -(f x) := rfl
@[simp] theorem sub_apply (f g : ComplexTorusHom Γ Γ') (x : AddAction.orbitRel.Quotient Γ V) :
    (f - g) x = f x - g x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (f : ComplexTorusHom Γ Γ')
    (x : AddAction.orbitRel.Quotient Γ V) : (n • f) x = n • f x := rfl
@[simp] theorem zsmul_apply (k : ℤ) (f : ComplexTorusHom Γ Γ')
    (x : AddAction.orbitRel.Quotient Γ V) : (k • f) x = k • f x := rfl
@[simp] theorem comp_zero (g : ComplexTorusHom Γ' Γ'') :
    g.comp (0 : ComplexTorusHom Γ Γ') = 0 := ext fun _ ↦ map_zero g
@[simp] theorem zero_comp (f : ComplexTorusHom Γ Γ') :
    (0 : ComplexTorusHom Γ' Γ'').comp f = 0 := ext fun _ ↦ rfl

/-- Composition distributes on the left over addition of complex torus morphisms. -/
theorem comp_add (g : ComplexTorusHom Γ' Γ'') (f₁ f₂ : ComplexTorusHom Γ Γ') :
    g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ := ext fun x ↦ map_add g (f₁ x) (f₂ x)

/-- Composition distributes on the right over addition of complex torus morphisms. -/
theorem add_comp (g₁ g₂ : ComplexTorusHom Γ' Γ'') (f : ComplexTorusHom Γ Γ') :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := ext fun _ ↦ rfl

/-- Construct a complex torus morphism `V / Γ → V' / Γ'` from a continuous `ℂ`-linear map
`A : V →L[ℂ] V'` satisfying `A(Γ) ≤ Γ'`. -/
def ofContinuousLinearMap (A : V →L[ℂ] V')
    (hA : Γ ≤ Γ'.comap (A.toLinearMap.restrictScalars ℤ)) : ComplexTorusHom Γ Γ' where
  toAddMonoidHom := Γ.orbitRelQuotientMap Γ' (A.toLinearMap.restrictScalars ℤ) hA
  contMDiff_toFun :=
    Γ.contMDiff_orbitRelQuotientMap Γ' (A.toLinearMap.restrictScalars ℤ) hA A.contDiff

@[simp] theorem ofContinuousLinearMap_mk (A : V →L[ℂ] V')
    (hA : Γ ≤ Γ'.comap (A.toLinearMap.restrictScalars ℤ)) (x : V) :
    ofContinuousLinearMap A hA (Quotient.mk (AddAction.orbitRel Γ V) x) =
      Quotient.mk (AddAction.orbitRel Γ' V') (A x) :=
  Γ.orbitRelQuotientMap_mk Γ' (A.toLinearMap.restrictScalars ℤ) hA x

end

end ComplexTorusHom

/-- Construct a complex torus morphism `V / Γ → V' / Γ'` from any `ℂ`-linear map `A : V →ₗ[ℂ] V'`
out of a finite-dimensional space `V` satisfying `A(Γ) ≤ Γ'`. -/
def ComplexTorusHom.ofLinearMap {V V' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']
    (A : V →ₗ[ℂ] V') (hA : Γ ≤ Γ'.comap (A.restrictScalars ℤ)) : ComplexTorusHom Γ Γ' :=
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  ComplexTorusHom.ofContinuousLinearMap A.toContinuousLinearMap hA

@[simp] theorem ComplexTorusHom.ofLinearMap_mk {V V' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']
    (A : V →ₗ[ℂ] V') (hA : Γ ≤ Γ'.comap (A.restrictScalars ℤ)) (x : V) :
    ComplexTorusHom.ofLinearMap A hA (Quotient.mk (AddAction.orbitRel Γ V) x) =
      Quotient.mk (AddAction.orbitRel Γ' V') (A x) :=
  ComplexTorusHom.ofContinuousLinearMap_mk _ hA x

/-- Endomorphisms of the complex torus `V / Γ`. -/
abbrev ComplexTorusEnd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [LocallyCompactSpace V] (Γ : Submodule ℤ V) [DiscreteTopology Γ] :=
  ComplexTorusHom Γ Γ

namespace ComplexTorusEnd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [LocallyCompactSpace V]
  {Γ : Submodule ℤ V} [DiscreteTopology Γ]

instance : One (ComplexTorusEnd Γ) := ⟨ComplexTorusHom.id Γ⟩
instance : Mul (ComplexTorusEnd Γ) := ⟨fun f g ↦ f.comp g⟩

/-- Monoid structure on `ComplexTorusEnd Γ` under composition. -/
instance instMonoid : Monoid (ComplexTorusEnd Γ) where
  mul_assoc := ComplexTorusHom.comp_assoc
  one_mul := ComplexTorusHom.id_comp
  mul_one := ComplexTorusHom.comp_id

/-- Semiring structure on `ComplexTorusEnd Γ`. -/
instance instSemiring : Semiring (ComplexTorusEnd Γ) :=
  fast_instance%
    { ComplexTorusEnd.instMonoid, ComplexTorusHom.instAddCommMonoid with
      zero_mul := ComplexTorusHom.zero_comp
      mul_zero := ComplexTorusHom.comp_zero
      left_distrib := ComplexTorusHom.comp_add
      right_distrib := ComplexTorusHom.add_comp
      natCast := fun n ↦ n • (1 : ComplexTorusEnd Γ)
      natCast_zero := zero_smul ℕ (1 : ComplexTorusEnd Γ)
      natCast_succ := fun n ↦ AddMonoid.nsmul_succ n (1 : ComplexTorusEnd Γ) }

/-- Ring structure on `ComplexTorusEnd Γ` with pointwise addition and composition multiplication.
-/
instance instRing : Ring (ComplexTorusEnd Γ) :=
  fast_instance%
    { ComplexTorusEnd.instSemiring, ComplexTorusHom.instAddCommGroup with
      intCast := fun z ↦ z • (1 : ComplexTorusEnd Γ)
      intCast_ofNat := natCast_zsmul (1 : ComplexTorusEnd Γ)
      intCast_negSucc := negSucc_zsmul (1 : ComplexTorusEnd Γ) }

/-- The unit of `ComplexTorusEnd Γ` is the identity morphism. -/
theorem one_def : (1 : ComplexTorusEnd Γ) = ComplexTorusHom.id Γ := rfl
/-- Multiplication in `ComplexTorusEnd Γ` is composition. -/
theorem mul_def (f g : ComplexTorusEnd Γ) : f * g = f.comp g := rfl
@[simp] theorem one_apply (x : AddAction.orbitRel.Quotient Γ V) :
    (1 : ComplexTorusEnd Γ) x = x := rfl
@[simp] theorem mul_apply (f g : ComplexTorusEnd Γ) (x : AddAction.orbitRel.Quotient Γ V) :
    (f * g) x = f (g x) := rfl
@[simp] theorem natCast_apply (n : ℕ) (x : AddAction.orbitRel.Quotient Γ V) :
    ((n : ComplexTorusEnd Γ) x) = n • x := rfl
@[simp] theorem intCast_apply (z : ℤ) (x : AddAction.orbitRel.Quotient Γ V) :
    ((z : ComplexTorusEnd Γ) x) = z • x := rfl

end ComplexTorusEnd

/-- Automorphisms of the complex torus `V / Γ`, i.e., units of `ComplexTorusEnd Γ`. -/
abbrev ComplexTorusAut {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [LocallyCompactSpace V] (Γ : Submodule ℤ V) [DiscreteTopology Γ] :=
  (ComplexTorusEnd Γ)ˣ

namespace ComplexTorusAut

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [LocallyCompactSpace V]
  {Γ : Submodule ℤ V} [DiscreteTopology Γ]

/-- View a complex torus automorphism as a holomorphic self-diffeomorphism (`C^∞` over `ℂ`) of the
quotient manifold `V / Γ`. -/
@[expose] def toDiffeomorph (φ : ComplexTorusAut Γ) :
    AddAction.orbitRel.Quotient Γ V ≃ₘ^∞⟮𝓘(ℂ, V), 𝓘(ℂ, V)⟯
      AddAction.orbitRel.Quotient Γ V where
  toFun := (φ : ComplexTorusEnd Γ)
  invFun := ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ)
  left_inv x := by
    change (((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ) * (φ : ComplexTorusEnd Γ)) x = x
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, ComplexTorusEnd.one_apply]
  right_inv x := by
    change ((φ : ComplexTorusEnd Γ) * ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ)) x = x
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, ComplexTorusEnd.one_apply]
  contMDiff_toFun := (φ : ComplexTorusEnd Γ).contMDiff_toFun
  contMDiff_invFun := ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ).contMDiff_toFun

@[simp] theorem coe_toDiffeomorph (φ : ComplexTorusAut Γ) :
    ⇑(toDiffeomorph φ) = (φ : ComplexTorusEnd Γ) := rfl
@[simp] theorem coe_toDiffeomorph_symm (φ : ComplexTorusAut Γ) :
    ⇑(toDiffeomorph φ).symm = ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ) := rfl

end

/-- The injective group homomorphism sending an automorphism of `V / Γ` to its underlying
biholomorphic self-diffeomorphism. -/
@[expose] def toDiffeomorphHom {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [LocallyCompactSpace V] (Γ : Submodule ℤ V) [DiscreteTopology Γ] :
    ComplexTorusAut Γ →*
      (AddAction.orbitRel.Quotient Γ V ≃ₘ^∞⟮𝓘(ℂ, V), 𝓘(ℂ, V)⟯
        AddAction.orbitRel.Quotient Γ V) where
  toFun := toDiffeomorph
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

@[simp] theorem toDiffeomorphHom_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [LocallyCompactSpace V] {Γ : Submodule ℤ V} [DiscreteTopology Γ] (φ : ComplexTorusAut Γ) :
    toDiffeomorphHom Γ φ = toDiffeomorph φ := rfl

/-- Forgetful homomorphism `toDiffeomorphHom Γ` is injective. -/
theorem toDiffeomorphHom_injective {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [LocallyCompactSpace V] {Γ : Submodule ℤ V} [DiscreteTopology Γ] :
    Injective (toDiffeomorphHom Γ) := fun _ _ h ↦ by ext x; exact DFunLike.congr_fun h x

end ComplexTorusAut

/-! ### Part 2: Unique lifting and analytic / rational representations -/

section SubtypeInstances

/-- Pointwise `AddCommGroup` structure on `ℂ`-linear maps sending `Γ` into `Γ'`. -/
scoped instance instAddCommGroupSubtypeLatticePreserving
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (Γ : Submodule ℤ V) (Γ' : Submodule ℤ V') :
    AddCommGroup {A : V →ₗ[ℂ] V' // Γ ≤ Γ'.comap (A.restrictScalars ℤ)} where
  zero := ⟨0, fun _ _ ↦ by simp⟩
  add A B := ⟨A.1 + B.1, fun _ hx ↦ Γ'.add_mem (A.2 hx) (B.2 hx)⟩
  neg A := ⟨-A.1, fun _ hx ↦ Γ'.neg_mem (A.2 hx)⟩
  sub A B := ⟨A.1 - B.1, fun _ hx ↦ Γ'.sub_mem (A.2 hx) (B.2 hx)⟩
  nsmul n A := ⟨n • A.1, fun _ hx ↦ Γ'.nsmul_mem (A.2 hx) n⟩
  zsmul k A := ⟨k • A.1, fun _ hx ↦ Γ'.smul_mem k (A.2 hx)⟩
  add_assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  zero_add _ := Subtype.ext (zero_add _)
  add_zero _ := Subtype.ext (add_zero _)
  nsmul_zero _ := Subtype.ext (zero_nsmul _)
  nsmul_succ n _ := Subtype.ext (succ_nsmul _ n)
  neg_add_cancel _ := Subtype.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := Subtype.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := Subtype.ext (zero_zsmul _)
  zsmul_succ' n _ := Subtype.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := Subtype.ext (SubNegMonoid.zsmul_neg' n _)
  add_comm _ _ := Subtype.ext (add_comm _ _)

/-- `ℤ`-module structure on `ℂ`-linear maps sending `Γ` into `Γ'`. -/
scoped instance instModuleIntSubtypeLatticePreserving
    {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (Γ : Submodule ℤ V) (Γ' : Submodule ℤ V') :
    Module ℤ {A : V →ₗ[ℂ] V' // Γ ≤ Γ'.comap (A.restrictScalars ℤ)} where
  one_smul _ := Subtype.ext (one_zsmul _); mul_smul k₁ k₂ _ := Subtype.ext (mul_zsmul _ k₁ k₂)
  smul_zero k := Subtype.ext (zsmul_zero k); smul_add k _ _ := Subtype.ext (zsmul_add _ _ k)
  add_smul k₁ k₂ _ := Subtype.ext (add_zsmul _ k₁ k₂); zero_smul _ := Subtype.ext (zero_zsmul _)

/-- Subring structure on `ℂ`-linear endomorphisms of `V` preserving `Γ`. -/
scoped instance instRingSubtypeLatticePreserving
    {V : Type*} [AddCommGroup V] [Module ℂ V] (Γ : Submodule ℤ V) :
    Ring {A : Module.End ℂ V // Γ ≤ Γ.comap (A.restrictScalars ℤ)} :=
  fast_instance%
    { instAddCommGroupSubtypeLatticePreserving Γ Γ with
      one := ⟨1, fun _ hx ↦ hx⟩
      mul := fun A B ↦ ⟨A.1 * B.1, fun _ hx ↦ A.2 (B.2 hx)⟩
      mul_assoc := fun _ _ _ ↦ Subtype.ext (mul_assoc _ _ _)
      one_mul := fun _ ↦ Subtype.ext (one_mul _)
      mul_one := fun _ ↦ Subtype.ext (mul_one _)
      zero_mul := fun _ ↦ Subtype.ext (zero_mul _)
      mul_zero := fun _ ↦ Subtype.ext (mul_zero _)
      left_distrib := fun _ _ _ ↦ Subtype.ext (left_distrib _ _ _)
      right_distrib := fun _ _ _ ↦ Subtype.ext (right_distrib _ _ _)
      natCast := fun n ↦ ⟨n • (1 : Module.End ℂ V), fun _ hx ↦ Γ.nsmul_mem hx n⟩
      natCast_zero := Subtype.ext (zero_smul ℕ (1 : Module.End ℂ V))
      natCast_succ := fun n ↦ Subtype.ext (AddMonoid.nsmul_succ n (1 : Module.End ℂ V))
      intCast := fun z ↦ ⟨z • (1 : Module.End ℂ V), fun _ hx ↦ Γ.smul_mem z hx⟩
      intCast_ofNat := fun n ↦ Subtype.ext (natCast_zsmul (1 : Module.End ℂ V) n)
      intCast_negSucc := fun n ↦ Subtype.ext (negSucc_zsmul (1 : Module.End ℂ V) n) }

/-- Subgroup structure on `ℂ`-linear automorphisms of `V` stabilizing `Γ`. -/
scoped instance instGroupSubtypeLatticeStabilizer
    {V : Type*} [AddCommGroup V] [Module ℂ V] (Γ : Submodule ℤ V) :
    Group {e : V ≃ₗ[ℂ] V // Γ.map (e.toLinearMap.restrictScalars ℤ) = Γ} where
  one := ⟨1, Submodule.map_id Γ⟩
  mul e₁ e₂ := ⟨e₁ * e₂, by
    change Γ.map ((e₁.1.toLinearMap.restrictScalars ℤ).comp
      (e₂.1.toLinearMap.restrictScalars ℤ)) = Γ
    rw [Submodule.map_comp, e₂.2, e₁.2]⟩
  inv e := ⟨e.1.symm, (Submodule.map_symm_eq_iff (e.1.restrictScalars ℤ)).2 e.2⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)

end SubtypeInstances

section Lifting

variable {V V' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
  {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
  {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']

/-- **Unique linear lifting of holomorphic maps preserving zero**: every holomorphic map
`f : V / Γ → V' / Γ'` with `f 0 = 0` lifts to a unique `ℂ`-linear map `A : V →ₗ[ℂ] V'`
satisfying `Γ ≤ Γ'.comap (A.restrictScalars ℤ)` and
`f ∘ Quotient.mk _ = Quotient.mk _ ∘ A`. -/
theorem existsUnique_linearMap_of_contMDiff_map_zero
    (f : AddAction.orbitRel.Quotient Γ V → AddAction.orbitRel.Quotient Γ' V')
    (hf : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V') ∞ f) (hf0 : f 0 = 0) :
    ∃! A : V →ₗ[ℂ] V', Γ ≤ Γ'.comap (A.restrictScalars ℤ) ∧
      f ∘ Quotient.mk (AddAction.orbitRel Γ V) =
        Quotient.mk (AddAction.orbitRel Γ' V') ∘ A := by
  let mk : V → AddAction.orbitRel.Quotient Γ V := Quotient.mk (AddAction.orbitRel Γ V)
  let mk' : V' → AddAction.orbitRel.Quotient Γ' V' := Quotient.mk (AddAction.orbitRel Γ' V')
  have hmk0 : mk' 0 = f (mk 0) := by
    change Quotient.mk (AddAction.orbitRel Γ' V') 0 = f (Quotient.mk (AddAction.orbitRel Γ V) 0)
    rw [Γ.orbitRelQuotient_mk_zero, Γ'.orbitRelQuotient_mk_zero, hf0]
  have hcov : IsCoveringMap mk' :=
    (AddSubgroup.isAddQuotientCoveringMap_quotientMk Γ'.toAddSubgroup).isCoveringMap
  obtain ⟨F, ⟨hF0, hF_lifts⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨f ∘ mk, hf.continuous.comp continuous_quotient_mk'⟩ 0 0 hmk0
  have hFπ (z : V) : mk' (F z) = f (mk z) := congrFun hF_lifts z
  have hπ' := TauCeti.isLocalDiffeomorph_addQuotientMk (G := Γ') (M := V') (I := 𝓘(ℂ, V')) (n := ∞)
  have hF_cmd : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V') ∞ F := by
    refine ContMDiff.of_comp_isLocalDiffeomorph hπ' F.continuous ?_
    rw [show mk' ∘ F = f ∘ mk from funext hFπ]
    exact hf.comp TauCeti.isLocalDiffeomorph_addQuotientMk.contMDiff
  have hF_cd : ContDiff ℂ ∞ F := contMDiff_iff_contDiff.mp hF_cmd
  have hF_diff : Differentiable ℂ F := hF_cd.differentiable (by simp)
  have hmem {z w : V} (hzw : z - w ∈ Γ) : F z - F w ∈ Γ' := by
    rw [← Γ'.orbitRelQuotient_mk_eq_mk_iff]
    change mk' (F z) = mk' (F w)
    rw [hFπ, hFπ]
    exact congrArg f (Γ.orbitRelQuotient_mk_eq_mk_iff.mpr hzw)
  have hper (γ : V) (hγ : γ ∈ Γ) (z : V) : F (z + γ) = F z + F γ := by
    have hconst := isPreconnected_univ.constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ'›)
      (f := fun x ↦ F (x + γ) - F x) (by fun_prop)
      (fun x _ ↦ hmem (by simpa using hγ)) (mem_univ z) (mem_univ 0)
    rw [zero_add, hF0, sub_zero] at hconst; exact eq_add_of_sub_eq' hconst
  have hDF_diff : Differentiable ℂ (fderiv ℂ F) :=
    (hF_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hDF_per (z γ : V) (hγ : γ ∈ Γ) : fderiv ℂ F (z + γ) = fderiv ℂ F z := by
    have h1 : HasFDerivAt (fun x ↦ F (x + γ)) (fderiv ℂ F (z + γ)) z := by
      change HasFDerivAt (⇑F ∘ fun x ↦ x + γ) (fderiv ℂ F (z + γ)) z
      simpa using (hF_diff (z + γ)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const γ)
    have h2 : HasFDerivAt (fun x ↦ F x + F γ) (fderiv ℂ F z) z := by
      simpa using (hF_diff z).hasFDerivAt.add_const (F γ)
    rw [← funext (hper γ hγ)] at h2; exact h1.unique h2
  have hbdd : Bornology.IsBounded (Set.range (fderiv ℂ F)) :=
    (IsZLattice.isCompact_range_of_periodic Γ (fderiv ℂ F) hDF_diff.continuous hDF_per).isBounded
  let A₀ : V →L[ℂ] V' := fderiv ℂ F 0
  have hF_eq (z : V) : F z = A₀ z := by
    have hconst := is_const_of_fderiv_eq_zero (f := fun x ↦ F x - A₀ x)
      (hF_diff.sub A₀.differentiable) (fun x ↦ ?_) z 0
    · rw [hF0, map_zero, sub_zero] at hconst; exact sub_eq_zero.mp hconst
    · have hx : HasFDerivAt (fun y ↦ F y - A₀ y) (fderiv ℂ F x - A₀) x :=
        (hF_diff x).hasFDerivAt.sub A₀.hasFDerivAt
      rw [hx.fderiv, hDF_diff.apply_eq_apply_of_bounded hbdd x 0, sub_self]
  let A : V →ₗ[ℂ] V' := A₀.toLinearMap
  refine ⟨A, ⟨fun γ hγ ↦ ?_, funext fun z ↦ ?_⟩, ?_⟩
  · have h := hmem (z := γ) (w := 0) (by simpa using hγ)
    rw [hF0, sub_zero, hF_eq] at h; exact h
  · change f (mk z) = mk' (A₀ z); rw [← hFπ, hF_eq]
  · intro B ⟨_, hB⟩
    have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
    have hBA_diff (z : V) : B z - A z ∈ Γ' := by
      rw [← Γ'.orbitRelQuotient_mk_eq_mk_iff]
      have hzB : mk' (B z) = f (mk z) := (congrFun hB z).symm
      have hzA : mk' (A z) = f (mk z) := by
        change mk' (A₀ z) = f (mk z); rw [← hF_eq, hFπ]
      exact hzB.trans hzA.symm
    ext z
    have hz := isPreconnected_univ.constant_of_mapsTo
      (isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ'›)
      ((B.continuous_of_finiteDimensional).sub (A.continuous_of_finiteDimensional)).continuousOn
      (fun w _ ↦ hBA_diff w) (mem_univ z) (mem_univ 0)
    simp only [Pi.sub_apply, map_zero, sub_zero] at hz; exact sub_eq_zero.mp hz

/-- The unique `ℂ`-linear lift `V →ₗ[ℂ] V'` of a complex torus morphism `f : V / Γ → V' / Γ'`. -/
@[expose] def ComplexTorusHom.liftLinearMap (f : ComplexTorusHom Γ Γ') : V →ₗ[ℂ] V' :=
  (existsUnique_linearMap_of_contMDiff_map_zero f f.contMDiff_toFun (map_zero f)).choose

/-- The `ℂ`-linear lift of `f : V / Γ → V' / Γ'` maps `Γ` into `Γ'`. -/
theorem ComplexTorusHom.liftLinearMap_mem_comap (f : ComplexTorusHom Γ Γ') :
    Γ ≤ Γ'.comap (f.liftLinearMap.restrictScalars ℤ) :=
  (existsUnique_linearMap_of_contMDiff_map_zero f f.contMDiff_toFun (map_zero f)).choose_spec.1.1

@[simp] theorem ComplexTorusHom.liftLinearMap_mk (f : ComplexTorusHom Γ Γ') (x : V) :
    Quotient.mk (AddAction.orbitRel Γ' V') (f.liftLinearMap x) =
      f (Quotient.mk (AddAction.orbitRel Γ V) x) :=
  (congrFun (existsUnique_linearMap_of_contMDiff_map_zero
    f f.contMDiff_toFun (map_zero f)).choose_spec.1.2 x).symm

/-- Uniqueness of the `ℂ`-linear lift of a complex torus morphism. -/
theorem ComplexTorusHom.liftLinearMap_unique (f : ComplexTorusHom Γ Γ')
    {A : V →ₗ[ℂ] V'} (hA_mem : Γ ≤ Γ'.comap (A.restrictScalars ℤ))
    (hA : f ∘ Quotient.mk (AddAction.orbitRel Γ V) =
      Quotient.mk (AddAction.orbitRel Γ' V') ∘ A) :
    A = f.liftLinearMap :=
  (existsUnique_linearMap_of_contMDiff_map_zero
    f f.contMDiff_toFun (map_zero f)).choose_spec.2 A ⟨hA_mem, hA⟩

@[simp] theorem ComplexTorusHom.liftLinearMap_ofLinearMap
    (A : V →ₗ[ℂ] V') (hA : Γ ≤ Γ'.comap (A.restrictScalars ℤ)) :
    (ComplexTorusHom.ofLinearMap A hA).liftLinearMap = A :=
  (ComplexTorusHom.liftLinearMap_unique _ hA
    (funext fun x ↦ ComplexTorusHom.ofLinearMap_mk A hA x)).symm

@[simp] theorem ComplexTorusHom.ofLinearMap_liftLinearMap (f : ComplexTorusHom Γ Γ') :
    ComplexTorusHom.ofLinearMap f.liftLinearMap f.liftLinearMap_mem_comap = f := by
  ext x; induction x using Quotient.inductionOn with | h z => simp

/-- `ℤ`-linear equivalence identifying `ComplexTorusHom Γ Γ'` with the `ℂ`-linear maps
`A : V →ₗ[ℂ] V'` satisfying `A(Γ) ≤ Γ'`. -/
@[expose] def ComplexTorusHom.equivLinearMap :
    ComplexTorusHom Γ Γ' ≃ₗ[ℤ]
      {A : V →ₗ[ℂ] V' // Γ ≤ Γ'.comap (A.restrictScalars ℤ)} where
  toFun f := ⟨ComplexTorusHom.liftLinearMap f, ComplexTorusHom.liftLinearMap_mem_comap f⟩
  invFun A := ComplexTorusHom.ofLinearMap A.1 A.2
  left_inv := ComplexTorusHom.ofLinearMap_liftLinearMap
  right_inv A := Subtype.ext (ComplexTorusHom.liftLinearMap_ofLinearMap A.1 A.2)
  map_add' f g := Subtype.ext <| by
    change (f + g).liftLinearMap = f.liftLinearMap + g.liftLinearMap
    symm
    refine ComplexTorusHom.liftLinearMap_unique (f + g) (fun _ hx ↦
      Γ'.add_mem (ComplexTorusHom.liftLinearMap_mem_comap f hx)
        (ComplexTorusHom.liftLinearMap_mem_comap g hx)) ?_
    ext x; simp
  map_smul' k f := Subtype.ext <| by
    change (k • f).liftLinearMap = k • f.liftLinearMap
    symm
    refine ComplexTorusHom.liftLinearMap_unique (k • f) (fun _ hx ↦
      Γ'.smul_mem k (ComplexTorusHom.liftLinearMap_mem_comap f hx)) ?_
    ext x
    rw [Function.comp_apply, Function.comp_apply, ComplexTorusHom.zsmul_apply,
      ← f.liftLinearMap_mk, ← Γ'.coe_orbitRelQuotientMkHom, ← map_zsmul,
      Γ'.coe_orbitRelQuotientMkHom]
    rfl

@[simp] theorem ComplexTorusHom.equivLinearMap_apply (f : ComplexTorusHom Γ Γ') :
    (ComplexTorusHom.equivLinearMap f : V →ₗ[ℂ] V') = ComplexTorusHom.liftLinearMap f := rfl

@[simp] theorem ComplexTorusHom.equivLinearMap_symm_apply
    (A : {A : V →ₗ[ℂ] V' // Γ ≤ Γ'.comap (A.restrictScalars ℤ)}) :
    ComplexTorusHom.equivLinearMap.symm A = ComplexTorusHom.ofLinearMap A.1 A.2 := rfl

/-- Ring isomorphism identifying `ComplexTorusEnd Γ` with the `ℂ`-linear endomorphisms
`A : Module.End ℂ V` satisfying `A(Γ) ≤ Γ`. -/
@[expose] def ComplexTorusEnd.ringEquivLinearMap :
    ComplexTorusEnd Γ ≃+* {A : Module.End ℂ V // Γ ≤ Γ.comap (A.restrictScalars ℤ)} where
  __ := ComplexTorusHom.equivLinearMap (V := V) (V' := V) (Γ := Γ) (Γ' := Γ)
  map_mul' f g := Subtype.ext <| by
    change (f.comp g).liftLinearMap = f.liftLinearMap * g.liftLinearMap
    symm
    refine ComplexTorusHom.liftLinearMap_unique (f.comp g)
      (fun _ hx ↦ f.liftLinearMap_mem_comap (g.liftLinearMap_mem_comap hx)) ?_
    ext x; simp

@[simp] theorem ComplexTorusEnd.ringEquivLinearMap_apply (f : ComplexTorusEnd Γ) :
    (ComplexTorusEnd.ringEquivLinearMap f : Module.End ℂ V) = f.liftLinearMap := rfl

@[simp] theorem ComplexTorusEnd.ringEquivLinearMap_symm_apply
    (A : {A : Module.End ℂ V // Γ ≤ Γ.comap (A.restrictScalars ℤ)}) :
    ComplexTorusEnd.ringEquivLinearMap.symm A = ComplexTorusHom.ofLinearMap A.1 A.2 := rfl

/-- Group isomorphism identifying `ComplexTorusAut Γ` with the group of `ℂ`-linear
automorphisms `e : V ≃ₗ[ℂ] V` stabilizing `Γ` (`Γ.map e = Γ`). -/
@[expose] def ComplexTorusAut.mulEquivLinearEquiv :
    ComplexTorusAut Γ ≃* {e : V ≃ₗ[ℂ] V // Γ.map (e.toLinearMap.restrictScalars ℤ) = Γ} where
  toFun φ :=
    have hmul_inv : ∀ x : V, (φ : ComplexTorusEnd Γ).liftLinearMap
        (((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ).liftLinearMap x) = x := fun x ↦ by
      have hm := congrArg (fun u : {A : Module.End ℂ V // _} ↦ u.1 x)
        (ComplexTorusEnd.ringEquivLinearMap.map_mul
          (φ : ComplexTorusEnd Γ) ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ))
      simp only [← Units.val_mul, mul_inv_cancel, Units.val_one, map_one] at hm
      exact hm.symm
    have hinv_mul : ∀ x : V, ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ).liftLinearMap
        ((φ : ComplexTorusEnd Γ).liftLinearMap x) = x := fun x ↦ by
      have hm := congrArg (fun u : {A : Module.End ℂ V // _} ↦ u.1 x)
        (ComplexTorusEnd.ringEquivLinearMap.map_mul
          ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ) φ)
      simp only [← Units.val_mul, inv_mul_cancel, Units.val_one, map_one] at hm
      exact hm.symm
    ⟨{ toLinearMap := (φ : ComplexTorusEnd Γ).liftLinearMap
       invFun := ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ).liftLinearMap
       left_inv := hinv_mul
       right_inv := hmul_inv },
      le_antisymm (Submodule.map_le_iff_le_comap.2 (φ : ComplexTorusEnd Γ).liftLinearMap_mem_comap)
        fun x hx ↦ ⟨((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ).liftLinearMap x,
          ((φ⁻¹ : ComplexTorusAut Γ) : ComplexTorusEnd Γ).liftLinearMap_mem_comap hx, hmul_inv x⟩⟩
  invFun e :=
    { val := ComplexTorusHom.ofLinearMap e.1.toLinearMap (Submodule.map_le_iff_le_comap.1 e.2.le)
      inv := ComplexTorusHom.ofLinearMap e.1.symm.toLinearMap
        (Submodule.map_le_iff_le_comap.1
          ((Submodule.map_symm_eq_iff (e.1.restrictScalars ℤ)).2 (by simpa using e.2)).le)
      val_inv := by
        ext x; induction x using Quotient.inductionOn; simp [ComplexTorusEnd.mul_def]
      inv_val := by
        ext x; induction x using Quotient.inductionOn; simp [ComplexTorusEnd.mul_def] }
  left_inv φ := Units.ext <| by ext x; induction x using Quotient.inductionOn; simp
  right_inv e := Subtype.ext <| LinearEquiv.ext fun x ↦ by
    change (ComplexTorusHom.ofLinearMap e.1.toLinearMap _).liftLinearMap x = e.1 x
    rw [ComplexTorusHom.liftLinearMap_ofLinearMap]; rfl
  map_mul' φ ψ := Subtype.ext <| LinearEquiv.ext fun x ↦ congrArg
    (fun u : {A : Module.End ℂ V // _} ↦ u.1 x)
    (ComplexTorusEnd.ringEquivLinearMap.map_mul (φ : ComplexTorusEnd Γ) ψ)

@[simp] theorem ComplexTorusAut.mulEquivLinearEquiv_apply_toLinearMap (φ : ComplexTorusAut Γ) :
    ((ComplexTorusAut.mulEquivLinearEquiv φ : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) =
      (φ : ComplexTorusEnd Γ).liftLinearMap := rfl

end Lifting

section Representations

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- The **analytic representation** `τ_a : ComplexTorusEnd Γ →+* Module.End ℂ V`, sending each
endomorphism of `V / Γ` to its unique `ℂ`-linear lift on `V`. -/
@[expose] def analyticRep : ComplexTorusEnd Γ →+* Module.End ℂ V where
  toFun f := f.liftLinearMap
  map_one' := congrArg Subtype.val (ComplexTorusEnd.ringEquivLinearMap (Γ := Γ)).map_one
  map_mul' f g := congrArg Subtype.val ((ComplexTorusEnd.ringEquivLinearMap (Γ := Γ)).map_mul f g)
  map_zero' := congrArg Subtype.val (ComplexTorusEnd.ringEquivLinearMap (Γ := Γ)).map_zero
  map_add' f g := congrArg Subtype.val ((ComplexTorusEnd.ringEquivLinearMap (Γ := Γ)).map_add f g)

@[simp] theorem analyticRep_apply (f : ComplexTorusEnd Γ) :
    analyticRep Γ f = f.liftLinearMap := rfl

/-- The analytic representation `analyticRep Γ` is injective. -/
theorem analyticRep_injective : Injective (analyticRep Γ) := fun _ _ h ↦
  (ComplexTorusEnd.ringEquivLinearMap (Γ := Γ)).injective (Subtype.ext h)

/-- The **rational representation** `τ_r : ComplexTorusEnd Γ →+* Module.End ℤ Γ`, sending each
endomorphism of `V / Γ` to the restriction of its analytic representation to `Γ`. -/
@[expose] def rationalRep : ComplexTorusEnd Γ →+* Module.End ℤ Γ where
  toFun f := ((analyticRep Γ f).restrictScalars ℤ).restrict fun _ hx ↦
    f.liftLinearMap_mem_comap hx
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext <| by
    change (analyticRep Γ 1) _ = _; rw [map_one]; rfl
  map_mul' f g := LinearMap.ext fun x ↦ Subtype.ext <| by
    change analyticRep Γ (f * g) x = analyticRep Γ f (analyticRep Γ g x); rw [map_mul]; rfl
  map_zero' := LinearMap.ext fun _ ↦ Subtype.ext <| by
    change (analyticRep Γ 0) _ = 0; rw [map_zero]; rfl
  map_add' f g := LinearMap.ext fun x ↦ Subtype.ext <| by
    change analyticRep Γ (f + g) x = analyticRep Γ f x + analyticRep Γ g x; rw [map_add]; rfl

/-- Compatibility of the rational and analytic representations:
`((rationalRep Γ f x : Γ) : V) = analyticRep Γ f (x : V)`. -/
@[simp] theorem rationalRep_apply_coe (f : ComplexTorusEnd Γ) (x : Γ) :
    ((rationalRep Γ f x : Γ) : V) = analyticRep Γ f (x : V) := rfl

/-- The rational representation `rationalRep Γ` is injective, because `Γ` spans `V` over `ℝ`. -/
theorem rationalRep_injective : Injective (rationalRep Γ) := fun f g h ↦ by
  apply analyticRep_injective Γ
  ext v
  have hv : v ∈ Submodule.span ℝ (Γ : Set V) := by
    rw [IsZLattice.span_top (K := ℝ) (L := Γ)]; exact Submodule.mem_top
  refine Submodule.span_induction (p := fun w _ ↦ analyticRep Γ f w = analyticRep Γ g w)
    (fun x hx ↦ ?_) (by simp) (fun _ _ _ _ hx hy ↦ by rw [map_add, map_add, hx, hy])
    (fun r x _ hx ↦ by
      change (analyticRep Γ f).restrictScalars ℝ (r • x) =
        (analyticRep Γ g).restrictScalars ℝ (r • x)
      simp only [map_smul]; exact congrArg (r • ·) hx) hv
  simpa using congrArg (fun φ : Module.End ℤ Γ ↦ ((φ ⟨x, hx⟩ : Γ) : V)) h

private def rationalRepIntLinearMap : ComplexTorusEnd Γ →ₗ[ℤ] Module.End ℤ Γ where
  toFun := rationalRep Γ
  map_add' := map_add (rationalRep Γ)
  map_smul' k f := by
    change rationalRep Γ ((k : ComplexTorusEnd Γ) * f) = k • rationalRep Γ f
    rw [map_mul, map_intCast, Algebra.smul_def]; rfl

/-- `ComplexTorusEnd Γ` is a finitely generated `ℤ`-module. -/
instance instModuleFiniteComplexTorusEnd : Module.Finite ℤ (ComplexTorusEnd Γ) := by
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  let φ := rationalRepIntLinearMap Γ
  have : IsNoetherian ℤ (Module.End ℤ Γ) := isNoetherian_of_isNoetherianRing_of_finite _ _
  have : Module.Finite ℤ (LinearMap.range φ) :=
    Module.Finite.iff_fg.2 (IsNoetherian.noetherian (LinearMap.range φ))
  exact Module.Finite.equiv (LinearEquiv.ofInjective φ (rationalRep_injective Γ)).symm

/-- `ComplexTorusEnd Γ` is `ℤ`-torsion-free. -/
instance instIsTorsionFreeComplexTorusEnd : Module.IsTorsionFree ℤ (ComplexTorusEnd Γ) := by
  refine ⟨fun k hk f g hfg ↦ ?_⟩
  apply analyticRep_injective Γ
  have h1 : (k : ComplexTorusEnd Γ) * f = (k : ComplexTorusEnd Γ) * g := by
    simpa [Algebra.smul_def] using hfg
  have h2 := congrArg (analyticRep Γ) h1
  simp only [map_mul, map_intCast] at h2
  have h3 : (k : ℂ) • analyticRep Γ f = (k : ℂ) • analyticRep Γ g := by
    change ((k : ℤ) • (1 : Module.End ℂ V)) * analyticRep Γ f =
      ((k : ℤ) • (1 : Module.End ℂ V)) * analyticRep Γ g at h2
    simpa [smul_mul_assoc, one_mul, Int.cast_smul_eq_zsmul] using h2
  exact smul_right_injective (Module.End ℂ V) (Int.cast_ne_zero.mpr hk.ne_zero) h3

/-- `ComplexTorusEnd Γ` is a free `ℤ`-module. -/
instance instModuleFreeComplexTorusEnd : Module.Free ℤ (ComplexTorusEnd Γ) :=
  Module.free_of_finite_type_torsion_free'

/-- The endomorphism ring of a complex torus `V / Γ` has `ℤ`-rank at most `2 * (dim_ℂ V)^2`. -/
theorem finrank_complexTorusEnd_le :
    Module.finrank ℤ (ComplexTorusEnd Γ) ≤ 2 * (Module.finrank ℂ V) ^ 2 := by
  classical
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  let ι := Module.Free.ChooseBasisIndex ℤ (ComplexTorusEnd Γ)
  let b : Module.Basis ι ℤ (ComplexTorusEnd Γ) := Module.Free.chooseBasis ℤ (ComplexTorusEnd Γ)
  let κ := Module.Free.ChooseBasisIndex ℤ Γ
  let e : Module.Basis κ ℤ Γ := Module.Free.chooseBasis ℤ Γ
  let eR : Module.Basis κ ℝ V := e.ofZLatticeBasis ℝ Γ
  let M : ι → (κ × κ → ℤ) :=
    fun i p ↦ LinearMap.toMatrixAlgEquiv e (rationalRep Γ (b i)) p.1 p.2
  have hM_indep : LinearIndependent ℤ M := by
    let ψ : Module.End ℤ Γ →ₗ[ℤ] (κ × κ → ℤ) :=
      { toFun := fun T p ↦ LinearMap.toMatrixAlgEquiv e T p.1 p.2
        map_add' := fun _ _ ↦ by ext p; simp
        map_smul' := fun k T ↦ by ext p; rw [map_smul]; rfl }
    have hψ : Injective ψ := fun _ _ h ↦
      (LinearMap.toMatrixAlgEquiv e).injective (Matrix.ext fun i j ↦ congrFun h (i, j))
    exact (b.linearIndependent.map' (rationalRepIntLinearMap Γ)
      (LinearMap.ker_eq_bot.2 (rationalRep_injective Γ))).map' ψ (LinearMap.ker_eq_bot.2 hψ)
  have hM_real : LinearIndependent ℝ (fun i ↦ algebraMap ℤ ℝ ∘ M i) :=
    linearIndependent_algebraMap_comp_iff.2 hM_indep
  let Φ : Module.End ℂ V →ₗ[ℝ] (κ × κ → ℝ) :=
    { toFun := fun T p ↦ LinearMap.toMatrix eR eR (T.restrictScalars ℝ) p.1 p.2
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp }
  have hΦ_eq (i : ι) : Φ (analyticRep Γ (b i)) = algebraMap ℤ ℝ ∘ M i := by
    ext ⟨j, k⟩
    simp only [Φ, M, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, eq_intCast]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply, LinearMap.restrictScalars_apply]
    have hk : analyticRep Γ (b i) (eR k) = ((rationalRep Γ (b i) (e k) : Γ) : V) := by simp [eR]
    rw [hk]
    exact e.ofZLatticeBasis_repr_apply ℝ Γ (rationalRep Γ (b i) (e k)) j
  have hA_indep : LinearIndependent ℝ (fun i ↦ analyticRep Γ (b i)) := by
    refine LinearIndependent.of_comp Φ ?_
    convert hM_real using 1
    ext i p; exact congrFun (hΦ_eq i) p
  have hcard : Fintype.card ι ≤ Module.finrank ℝ (Module.End ℂ V) :=
    hA_indep.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, sq]
  rw [finrank_real_of_complex (Module.End ℂ V), Module.finrank_linearMap] at hcard
  exact hcard

end Representations

/-! ### Part 3: Isogenies, quasi-inverses, and rank invariance -/

section Isogenies

variable {V V' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℝ V']
  {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
  {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']

/-- **Analytic characterization of torus isogenies**: a complex torus morphism
`f : V / Γ → V' / Γ'` is a torus isogeny (surjective with finite kernel) if and only if its
`ℂ`-linear lift `f.liftLinearMap : V →ₗ[ℂ] V'` is bijective. -/
theorem ComplexTorusHom.isTorusIsogeny_iff_bijective_liftLinearMap (f : ComplexTorusHom Γ Γ') :
    TauCeti.IsTorusIsogeny f.toAddMonoidHom ↔ Function.Bijective f.liftLinearMap := by
  let A := f.liftLinearMap
  have hmk : ∀ x : V, f (Quotient.mk (AddAction.orbitRel Γ V) x) =
      Quotient.mk (AddAction.orbitRel Γ' V') (A x) := fun x ↦ (f.liftLinearMap_mk x).symm
  constructor
  · rintro ⟨hsurj, hfin⟩
    have hsurjA : Surjective A := by
      have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
      have : FiniteDimensional ℂ V' := .of_restrictScalars_finite ℝ ℂ V'
      have hcov : ⋃ γ' : Γ', (fun y : V' ↦ (γ' : V') + y) '' (LinearMap.range A : Set V') =
          Set.univ := by
        ext y; simp only [mem_iUnion, mem_image, SetLike.mem_coe, mem_univ, iff_true]
        obtain ⟨q, hq⟩ := hsurj (Quotient.mk (AddAction.orbitRel Γ' V') y)
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
        rw [coe_toAddMonoidHom, hmk, Γ'.orbitRelQuotient_mk_eq_mk_iff] at hq
        exact ⟨⟨y - A x, by simpa [neg_sub] using Γ'.neg_mem hq⟩, A x, ⟨x, rfl⟩,
          sub_add_cancel y (A x)⟩
      have hclosed : ∀ γ' : Γ',
          IsClosed ((fun y : V' ↦ (γ' : V') + y) '' (LinearMap.range A : Set V')) := fun γ' ↦
        (Homeomorph.addLeft (γ' : V')).isClosed_image.2 (Submodule.isClosed_of_finiteDimensional _)
      have : Countable Γ' := Countable.of_moduleFinite (R := ℤ)
      obtain ⟨γ', hne⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcov
      let T := Homeomorph.addLeft (γ' : V')
      have hne_range : (interior ((LinearMap.range A).restrictScalars ℝ : Set V')).Nonempty := by
        rw [show (fun y : V' ↦ (γ' : V') + y) '' (LinearMap.range A : Set V') =
            T '' ((LinearMap.range A).restrictScalars ℝ : Set V') from rfl,
          ← T.image_interior] at hne
        exact hne.of_image
      have htop : (LinearMap.range A).restrictScalars ℝ = ⊤ :=
        ((LinearMap.range A).restrictScalars ℝ).eq_top_of_nonempty_interior' hne_range
      intro y
      exact show y ∈ (LinearMap.range A).restrictScalars ℝ from htop.symm ▸ Submodule.mem_top
    have hinjA : Injective A := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      have : Finite f.toAddMonoidHom.ker := hfin
      have : DiscreteTopology f.toAddMonoidHom.ker := inferInstance
      have hg_mem : ∀ w : LinearMap.ker A,
          Quotient.mk (AddAction.orbitRel Γ V) w.1 ∈ (f.toAddMonoidHom.ker : Set _) := fun w ↦ by
        change f (Quotient.mk (AddAction.orbitRel Γ V) w.1) = 0
        rw [hmk, LinearMap.mem_ker.1 w.2, Γ'.orbitRelQuotient_mk_zero]
      have hmemΓ : ∀ w : LinearMap.ker A, (w : V) ∈ Γ := fun w ↦ by
        have hw := isPreconnected_univ.constant_of_mapsTo
          (isDiscrete_iff_discreteTopology.2 ‹DiscreteTopology f.toAddMonoidHom.ker›)
          (continuous_quotient_mk'.comp continuous_subtype_val).continuousOn
          (fun z _ ↦ hg_mem z) (mem_univ w) (mem_univ 0)
        change Quotient.mk (AddAction.orbitRel Γ V) w.1 =
          Quotient.mk (AddAction.orbitRel Γ V) (0 : V) at hw
        rwa [Γ.orbitRelQuotient_mk_zero, Γ.orbitRelQuotient_mk_eq_zero_iff] at hw
      exact isPreconnected_univ.constant_of_mapsTo
        (isDiscrete_iff_discreteTopology.2 ‹DiscreteTopology Γ›)
        continuous_subtype_val.continuousOn (fun z _ ↦ hmemΓ z) (mem_univ ⟨v, hv⟩) (mem_univ 0)
    exact ⟨hinjA, hsurjA⟩
  · intro hbij
    refine ⟨?_, ?_⟩
    · intro q'
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q'
      obtain ⟨x, rfl⟩ := hbij.2 y
      exact ⟨Quotient.mk (AddAction.orbitRel Γ V) x, hmk x⟩
    · have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
      have : FiniteDimensional ℂ V' := .of_restrictScalars_finite ℝ ℂ V'
      let e : V ≃L[ℂ] V' := (LinearEquiv.ofBijective A hbij).toContinuousLinearEquiv
      have hcomp : IsCompact (f.toAddMonoidHom.ker : Set (AddAction.orbitRel.Quotient Γ V)) :=
        (isClosed_singleton.preimage f.continuous).isCompact
      have hdisc : DiscreteTopology f.toAddMonoidHom.ker := by
        rw [discreteTopology_iff_isOpen_singleton_zero]
        obtain ⟨W, hWopen, hWpre⟩ := isOpen_induced_iff.1 (isOpen_discrete ({(0 : Γ')} : Set Γ'))
        have hW0 : (0 : V') ∈ W := show (0 : Γ') ∈ Subtype.val ⁻¹' W from hWpre.symm ▸ rfl
        let U : Set V := e ⁻¹' W
        let mk : V → AddAction.orbitRel.Quotient Γ V := Quotient.mk (AddAction.orbitRel Γ V)
        refine ⟨(mk '' U), AddAction.isOpenQuotientMap_quotientMk.isOpenMap U
          (hWopen.preimage e.continuous), ?_⟩
        ext ⟨q, hq⟩
        simp only [mem_preimage, mem_singleton_iff, Subtype.ext_iff, ZeroMemClass.coe_zero]
        constructor
        · rintro ⟨v, hvU, rfl⟩
          have hv' : e v ∈ Γ' := by
            rw [← Γ'.orbitRelQuotient_mk_eq_zero_iff]
            change Quotient.mk (AddAction.orbitRel Γ' V') (A v) = 0; rw [← hmk v]; exact hq
          have hvΓ' : (⟨e v, hv'⟩ : Γ') ∈ Subtype.val ⁻¹' W := hvU
          rw [hWpre] at hvΓ'
          change Quotient.mk (AddAction.orbitRel Γ V) v = 0
          rw [e.map_eq_zero_iff.mp (congrArg Subtype.val hvΓ'), Γ.orbitRelQuotient_mk_zero]
        · intro hq0
          refine ⟨0, by simpa [U] using hW0, ?_⟩
          change Quotient.mk (AddAction.orbitRel Γ V) 0 = q
          rw [hq0, Γ.orbitRelQuotient_mk_zero]
      exact hcomp.finite (isDiscrete_iff_discreteTopology.2 hdisc)

/-- If `f : V / Γ → V' / Γ'` is a torus isogeny, then `V` and `V'` have equal complex dimension. -/
theorem ComplexTorusHom.IsTorusIsogeny.finrank_eq {f : ComplexTorusHom Γ Γ'}
    (hf : TauCeti.IsTorusIsogeny f.toAddMonoidHom) :
    Module.finrank ℂ V = Module.finrank ℂ V' :=
  (LinearEquiv.ofBijective f.liftLinearMap
    ((ComplexTorusHom.isTorusIsogeny_iff_bijective_liftLinearMap f).1 hf)).finrank_eq

/-- **Existence of quasi-inverse for complex torus isogenies**: for any torus isogeny
`f : V / Γ → V' / Γ'`, there exist a positive integer `d > 0` and a morphism
`g : V' / Γ' → V / Γ` such that `g.comp f = (d : ℤ) • id` and `f.comp g = (d : ℤ) • id`. -/
theorem ComplexTorusHom.exists_isogeny_quasiInverse (f : ComplexTorusHom Γ Γ')
    (hf : TauCeti.IsTorusIsogeny f.toAddMonoidHom) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : ComplexTorusHom Γ' Γ,
      g.comp f = (d : ℤ) • ComplexTorusHom.id Γ ∧
      f.comp g = (d : ℤ) • ComplexTorusHom.id Γ' := by
  have hbij := (ComplexTorusHom.isTorusIsogeny_iff_bijective_liftLinearMap f).1 hf
  let e : V ≃ₗ[ℂ] V' := LinearEquiv.ofBijective f.liftLinearMap hbij
  let Γ₀ : Submodule ℤ V' := Γ.map ((e.restrictScalars ℤ : V ≃ₗ[ℤ] V') : V →ₗ[ℤ] V')
  have hle : Γ₀ ≤ Γ' := Submodule.map_le_iff_le_comap.2 f.liftLinearMap_mem_comap
  let c : AddAction.orbitRel.Quotient Γ V ≃+ AddAction.orbitRel.Quotient Γ₀ V' :=
    Γ.orbitRelQuotientCongr Γ₀ (e.restrictScalars ℤ) rfl
  let q := Γ₀.orbitRelQuotientMap Γ' LinearMap.id (by simpa using hle)
  have hfac : f.toAddMonoidHom = q.comp c.toAddMonoidHom := by
    ext x; induction x using Quotient.inductionOn with | h v =>
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    change f (Quotient.mk (AddAction.orbitRel Γ V) v) =
      q (c (Quotient.mk (AddAction.orbitRel Γ V) v))
    dsimp only [c, q]; rw [Γ.orbitRelQuotientCongr_mk, Γ₀.orbitRelQuotientMap_mk]
    exact (f.liftLinearMap_mk v).symm
  have hfin_q : Finite q.ker := by
    have : Finite f.toAddMonoidHom.ker := hf.2
    refine Finite.of_equiv f.toAddMonoidHom.ker
      { toFun := fun x ↦ ⟨c x.1, by
          let z : AddAction.orbitRel.Quotient Γ V := x.1
          have hz : f.toAddMonoidHom z = 0 := x.2; rw [hfac] at hz; exact hz⟩
        invFun := fun y ↦ ⟨c.symm y.1, by
          rw [hfac, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
            c.apply_symm_apply]; exact y.2⟩
        left_inv := fun x ↦ Subtype.ext (c.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (c.apply_symm_apply y.1) }
  let H := (Γ₀.comap Γ'.subtype).toAddSubgroup
  have : Finite (Γ' ⧸ H) :=
    (Equiv.finite_iff (TauCeti.orbitRelQuotientMapIdKerEquiv hle).toEquiv).1 hfin_q
  let d : ℕ := Nat.card (Γ' ⧸ H)
  have hd_mem : ∀ γ' ∈ Γ', (d : ℤ) • γ' ∈ Γ₀ := fun γ' hγ' ↦ by
    have hmul := H.nsmul_index_mem ⟨γ', hγ'⟩
    change d • (⟨γ', hγ'⟩ : Γ') ∈ Γ₀.comap Γ'.subtype at hmul
    simpa [Submodule.mem_comap, natCast_zsmul] using hmul
  let B : V' →ₗ[ℂ] V := (d : ℤ) • e.symm.toLinearMap
  have hB : Γ' ≤ Γ.comap (B.restrictScalars ℤ) := fun γ' hγ' ↦ by
    obtain ⟨γ, hγ, hγeq⟩ := hd_mem γ' hγ'
    have hγeq' : e γ = (d : ℤ) • γ' := hγeq
    have hval : B γ' = γ := by
      change (d : ℤ) • e.symm γ' = γ; rw [← map_zsmul e.symm, ← hγeq', e.symm_apply_apply]
    simpa [Submodule.mem_comap, hval] using hγ
  refine ⟨d, Nat.card_pos, ComplexTorusHom.ofLinearMap B hB, ?_, ?_⟩
  · ext x; induction x using Quotient.inductionOn with | h v =>
    rw [ComplexTorusHom.comp_apply, ComplexTorusHom.zsmul_apply, ComplexTorusHom.id_apply,
      ← f.liftLinearMap_mk v]
    change ComplexTorusHom.ofLinearMap B hB (Quotient.mk (AddAction.orbitRel Γ' V') (e v)) = _
    rw [ComplexTorusHom.ofLinearMap_mk, show B (e v) = (d : ℤ) • v by simp [B],
      ← Γ.coe_orbitRelQuotientMkHom, map_zsmul]
  · ext x; induction x using Quotient.inductionOn with | h w =>
    rw [ComplexTorusHom.comp_apply, ComplexTorusHom.zsmul_apply, ComplexTorusHom.id_apply,
      ComplexTorusHom.ofLinearMap_mk, ← f.liftLinearMap_mk,
      show f.liftLinearMap (B w) = (d : ℤ) • w by change e ((d : ℤ) • e.symm w) = _; simp,
      ← Γ'.coe_orbitRelQuotientMkHom, map_zsmul]

section RatEnd

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [LocallyCompactSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [LocallyCompactSpace V₂]
  {L₁ : Submodule ℤ V₁} [DiscreteTopology L₁]
  {L₂ : Submodule ℤ V₂} [DiscreteTopology L₂]

private def ratEndLinearOfQuasiInverse
    (f : ComplexTorusHom L₁ L₂) (g : ComplexTorusHom L₂ L₁) (d : ℕ) :
    (ℚ ⊗[ℤ] ComplexTorusEnd L₁) →ₗ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd L₂) :=
  let φ₀ : ComplexTorusEnd L₁ →ₗ[ℤ] ComplexTorusEnd L₂ :=
    { toFun := fun u ↦ f.comp (u.comp g)
      map_add' := fun _ _ ↦ by ext x; simp [map_add]
      map_smul' := fun k u ↦ by
        ext x; rw [Algebra.smul_def]
        change f (((k : ComplexTorusEnd L₁) * u) (g x)) =
          ((k : ComplexTorusEnd L₂) * (f.comp (u.comp g))) x
        rw [ComplexTorusEnd.mul_apply, ComplexTorusEnd.intCast_apply, map_zsmul,
          ComplexTorusEnd.mul_apply, ComplexTorusEnd.intCast_apply]; rfl }
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun q ↦
        { toFun := fun u ↦ (q / (d : ℚ)) ⊗ₜ[ℤ] (φ₀ u)
          map_add' := fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add]
          map_smul' := fun _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul]; rfl }
      map_add' := fun _ _ ↦ by ext u; simp [add_div, TensorProduct.add_tmul]
      map_smul' := fun r q ↦ by
        ext u
        change ((r * q) / (d : ℚ)) ⊗ₜ[ℤ] φ₀ u = r • ((q / (d : ℚ)) ⊗ₜ[ℤ] φ₀ u)
        rw [mul_div_assoc, ← smul_eq_mul, TensorProduct.smul_tmul'] }

private lemma ratEndLinearOfQuasiInverse_tmul
    (f : ComplexTorusHom L₁ L₂) (g : ComplexTorusHom L₂ L₁) (d : ℕ)
    (q : ℚ) (u : ComplexTorusEnd L₁) :
    ratEndLinearOfQuasiInverse f g d (q ⊗ₜ[ℤ] u) =
      (q / (d : ℚ)) ⊗ₜ[ℤ] (f.comp (u.comp g)) := by
  dsimp only [ratEndLinearOfQuasiInverse]
  rw [TensorProduct.AlgebraTensorModule.lift_tmul]; rfl

/-- Construct the `ℚ`-algebra homomorphism
`(ℚ ⊗[ℤ] ComplexTorusEnd L₁) →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd L₂)` from a quasi-inverse pair. -/
def ComplexTorusHom.ratEndHomOfQuasiInverse
    (f : ComplexTorusHom L₁ L₂) (g : ComplexTorusHom L₂ L₁) {d : ℕ} (hd : 0 < d)
    (hgf : g.comp f = (d : ℤ) • ComplexTorusHom.id L₁)
    (hfg : f.comp g = (d : ℤ) • ComplexTorusHom.id L₂) :
    (ℚ ⊗[ℤ] ComplexTorusEnd L₁) →ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd L₂) :=
  let L := ratEndLinearOfQuasiInverse f g d
  have hL := ratEndLinearOfQuasiInverse_tmul f g d
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hfg_eq : f.comp g = (d : ComplexTorusEnd L₂) := by
    ext x
    rw [ComplexTorusEnd.natCast_apply, ← natCast_zsmul, ← ComplexTorusHom.id_apply x,
      ← ComplexTorusHom.zsmul_apply, ← hfg]; rfl
  have h1_eq : f.comp ((1 : ComplexTorusEnd L₁).comp g) = (d : ℤ) • (1 : ComplexTorusEnd L₂) := by
    rw [Algebra.smul_def, mul_one, eq_intCast, Int.cast_natCast]
    change f.comp ((ComplexTorusHom.id L₁).comp g) = (d : ComplexTorusEnd L₂)
    rw [ComplexTorusHom.id_comp, hfg_eq]
  have hmul : ∀ u v : ComplexTorusEnd L₁,
      f.comp (u.comp g) * f.comp (v.comp g) = (d : ComplexTorusEnd L₂) * f.comp ((u * v).comp g) :=
    fun u v ↦ by
      ext x
      rw [ComplexTorusEnd.mul_apply, ComplexTorusEnd.mul_apply]
      change f (u ((g.comp f) (v (g x)))) = (d : ComplexTorusEnd L₂) (f (u (v (g x))))
      rw [hgf, ComplexTorusHom.zsmul_apply, ComplexTorusHom.id_apply,
        natCast_zsmul, map_nsmul, map_nsmul, ComplexTorusEnd.natCast_apply]
  { toFun := L
    map_zero' := L.map_zero
    map_add' := L.map_add
    map_one' := by
      change L ((1 : ℚ) ⊗ₜ[ℤ] (1 : ComplexTorusEnd L₁)) = 1
      rw [hL, h1_eq, ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast,
        show (d : ℚ) * (1 / (d : ℚ)) = 1 by field_simp]
      rfl
    map_mul' := fun x y ↦ by
      refine TensorProduct.inductionOn x (fun q₁ u₁ ↦ ?_)
        (fun _ _ hx₁ hx₂ ↦ by rw [add_mul, L.map_add, L.map_add, hx₁, hx₂, add_mul])
      refine TensorProduct.inductionOn y (fun q₂ u₂ ↦ ?_)
        (fun _ _ hy₁ hy₂ ↦ by rw [mul_add, L.map_add, L.map_add, hy₁, hy₂, mul_add])
      rw [Algebra.TensorProduct.tmul_mul_tmul, hL, hL, hL, Algebra.TensorProduct.tmul_mul_tmul,
        hmul u₁ u₂, show (d : ComplexTorusEnd L₂) * f.comp ((u₁ * u₂).comp g) =
          (d : ℤ) • f.comp ((u₁ * u₂).comp g) by
            rw [Algebra.smul_def, eq_intCast, Int.cast_natCast],
        ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast,
        show (d : ℚ) * (q₁ / (d : ℚ) * (q₂ / (d : ℚ))) = (q₁ * q₂) / (d : ℚ) by field_simp]
    commutes' := fun r ↦ by
      change L (r ⊗ₜ[ℤ] (1 : ComplexTorusEnd L₁)) = _
      rw [hL, h1_eq, ← TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast,
        show (d : ℚ) * (r / (d : ℚ)) = r by field_simp]
      rfl }

@[simp] theorem ComplexTorusHom.ratEndHomOfQuasiInverse_tmul
    (f : ComplexTorusHom L₁ L₂) (g : ComplexTorusHom L₂ L₁) {d : ℕ} (hd : 0 < d)
    (hgf : g.comp f = (d : ℤ) • ComplexTorusHom.id L₁)
    (hfg : f.comp g = (d : ℤ) • ComplexTorusHom.id L₂) (q : ℚ) (u : ComplexTorusEnd L₁) :
    ComplexTorusHom.ratEndHomOfQuasiInverse f g hd hgf hfg (q ⊗ₜ[ℤ] u) =
      (q / (d : ℚ)) ⊗ₜ[ℤ] (f.comp (u.comp g)) :=
  ratEndLinearOfQuasiInverse_tmul f g d q u

private lemma comp_conj_comp_eq_sq_smul
    (a : ComplexTorusHom L₁ L₂) (b : ComplexTorusHom L₂ L₁) {d : ℕ}
    (hab : a.comp b = (d : ℤ) • ComplexTorusHom.id L₂) (v : ComplexTorusEnd L₂) :
    a.comp ((b.comp (v.comp a)).comp b) = ((d : ℤ) ^ 2) • v := by
  rw [Algebra.smul_def, eq_intCast, Int.cast_pow, Int.cast_natCast, ← Nat.cast_pow]
  ext x
  have hx1 : a (b x) = d • x := by
    rw [← ComplexTorusHom.comp_apply, hab, ComplexTorusHom.zsmul_apply,
      ComplexTorusHom.id_apply, natCast_zsmul]
  rw [ComplexTorusHom.comp_apply, ComplexTorusHom.comp_apply, ComplexTorusHom.comp_apply,
    ComplexTorusHom.comp_apply, hx1, map_nsmul, map_nsmul, map_nsmul,
    ← ComplexTorusHom.comp_apply a b, hab, ComplexTorusHom.zsmul_apply,
    ComplexTorusHom.id_apply, natCast_zsmul, ← mul_nsmul', ← Nat.pow_two,
    ComplexTorusEnd.mul_apply, ComplexTorusEnd.natCast_apply]

end RatEnd

/-- Given a torus isogeny `f : V / Γ → V' / Γ'`, conjugation by `f` and a quasi-inverse induces a
`ℚ`-algebra isomorphism `ℚ ⊗[ℤ] ComplexTorusEnd Γ ≃ₐ[ℚ] ℚ ⊗[ℤ] ComplexTorusEnd Γ'`. -/
def ComplexTorusHom.ratEndAlgEquiv (f : ComplexTorusHom Γ Γ')
    (hf : TauCeti.IsTorusIsogeny f.toAddMonoidHom) :
    (ℚ ⊗[ℤ] ComplexTorusEnd Γ) ≃ₐ[ℚ] (ℚ ⊗[ℤ] ComplexTorusEnd Γ') :=
  let hq := ComplexTorusHom.exists_isogeny_quasiInverse f hf
  let d := hq.choose
  have hd : 0 < d := hq.choose_spec.1
  let g := hq.choose_spec.2.choose
  have hgf : g.comp f = (d : ℤ) • ComplexTorusHom.id Γ := hq.choose_spec.2.choose_spec.1
  have hfg : f.comp g = (d : ℤ) • ComplexTorusHom.id Γ' := hq.choose_spec.2.choose_spec.2
  let Φ := ComplexTorusHom.ratEndHomOfQuasiInverse f g hd hgf hfg
  let Ψ := ComplexTorusHom.ratEndHomOfQuasiInverse g f hd hfg hgf
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  AlgEquiv.ofAlgHom Φ Ψ
    (Algebra.TensorProduct.ext' fun q v ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply]; change Φ (Ψ (q ⊗ₜ[ℤ] v)) = q ⊗ₜ[ℤ] v
      rw [ComplexTorusHom.ratEndHomOfQuasiInverse_tmul,
        ComplexTorusHom.ratEndHomOfQuasiInverse_tmul, comp_conj_comp_eq_sq_smul f g hfg,
        ← TensorProduct.smul_tmul]
      exact congrArg (· ⊗ₜ[ℤ] v) (by rw [zsmul_eq_mul]; push_cast; field_simp))
    (Algebra.TensorProduct.ext' fun q u ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply]; change Ψ (Φ (q ⊗ₜ[ℤ] u)) = q ⊗ₜ[ℤ] u
      rw [ComplexTorusHom.ratEndHomOfQuasiInverse_tmul,
        ComplexTorusHom.ratEndHomOfQuasiInverse_tmul, comp_conj_comp_eq_sq_smul g f hgf,
        ← TensorProduct.smul_tmul]
      exact congrArg (· ⊗ₜ[ℤ] u) (by rw [zsmul_eq_mul]; push_cast; field_simp))

end Isogenies

/-! ### Part 4: Isogeny equivalence and rank invariance -/

section IsogenyEquivalence

variable {V V' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℝ V']

/-- Two complex tori `V / Γ` and `V' / Γ'` are **isogenous** if there exists a complex torus
morphism `f : V / Γ → V' / Γ'` that is a torus isogeny (`TauCeti.IsTorusIsogeny`). -/
@[expose] def AreIsogenous (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    (Γ' : Submodule ℤ V') [DiscreteTopology Γ'] : Prop :=
  ∃ f : ComplexTorusHom Γ Γ', TauCeti.IsTorusIsogeny f.toAddMonoidHom

/-- Unfolding of `AreIsogenous`. -/
theorem areIsogenous_def (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    (Γ' : Submodule ℤ V') [DiscreteTopology Γ'] :
    AreIsogenous Γ Γ' =
      (∃ f : ComplexTorusHom Γ Γ', TauCeti.IsTorusIsogeny f.toAddMonoidHom) := rfl

theorem areIsogenous_iff (Γ : Submodule ℤ V) [DiscreteTopology Γ]
    (Γ' : Submodule ℤ V') [DiscreteTopology Γ'] :
    AreIsogenous Γ Γ' ↔
      ∃ f : ComplexTorusHom Γ Γ', TauCeti.IsTorusIsogeny f.toAddMonoidHom := Iff.rfl

/-- Every complex torus is isogenous to itself. -/
theorem AreIsogenous.refl (Γ : Submodule ℤ V) [DiscreteTopology Γ] : AreIsogenous Γ Γ :=
  ⟨ComplexTorusHom.id Γ, TauCeti.isTorusIsogeny_id _⟩

/-- Isogeny of complex tori is symmetric. -/
theorem AreIsogenous.symm {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {Γ' : Submodule ℤ V'} [DiscreteTopology Γ'] [IsZLattice ℝ Γ']
    (h : AreIsogenous Γ Γ') : AreIsogenous Γ' Γ := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨d, hd, g, hgf, hfg⟩ := ComplexTorusHom.exists_isogeny_quasiInverse f hf
  refine ⟨g, ?_, ?_⟩
  · have hns : Surjective (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient Γ V) d) :=
      (TauCeti.isTorusIsogeny_nsmul Γ hd.ne').1
    have hcomp : g.toAddMonoidHom.comp f.toAddMonoidHom =
        nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient Γ V) d := by
      ext x; change g (f x) = d • x
      rw [← ComplexTorusHom.comp_apply, hgf, ComplexTorusHom.zsmul_apply,
        ComplexTorusHom.id_apply, natCast_zsmul]
    rw [← hcomp, AddMonoidHom.coe_comp] at hns; exact hns.of_comp
  · have hfin : Finite (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient Γ' V') d).ker :=
      (TauCeti.isTorusIsogeny_nsmul Γ' hd.ne').2
    have hcomp : f.toAddMonoidHom.comp g.toAddMonoidHom =
        nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient Γ' V') d := by
      ext x; change f (g x) = d • x
      rw [← ComplexTorusHom.comp_apply, hfg, ComplexTorusHom.zsmul_apply,
        ComplexTorusHom.id_apply, natCast_zsmul]
    refine Finite.of_injective
      (fun x : g.toAddMonoidHom.ker ↦
        (⟨x.1, by
          rw [← hcomp, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
          have hx : g.toAddMonoidHom x.1 = 0 := x.2; rw [hx, map_zero]⟩ :
          (nsmulAddMonoidHom (α := AddAction.orbitRel.Quotient Γ' V') d).ker))
      fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)

/-- Isogeny of complex tori is transitive. -/
theorem AreIsogenous.trans {V'' : Type*} [NormedAddCommGroup V''] [NormedSpace ℂ V'']
    [FiniteDimensional ℝ V''] {Γ : Submodule ℤ V} [DiscreteTopology Γ]
    {Γ' : Submodule ℤ V'} [DiscreteTopology Γ'] {Γ'' : Submodule ℤ V''} [DiscreteTopology Γ'']
    (h₁ : AreIsogenous Γ Γ') (h₂ : AreIsogenous Γ' Γ'') : AreIsogenous Γ Γ'' := by
  obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂; exact ⟨f₂.comp f₁, hf₂.comp hf₁⟩

private theorem finrank_rat_tensor_eq (M : Type*) [AddCommGroup M] [Module ℤ M]
    [Module.Free ℤ M] [Module.Finite ℤ M] :
    Module.finrank ℚ (ℚ ⊗[ℤ] M) = Module.finrank ℤ M := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  rw [Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis (b.baseChange ℚ)]

/-- Isogenous complex tori have endomorphism rings of equal `ℤ`-rank. -/
theorem areIsogenous_finrank_end_eq {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {Γ' : Submodule ℤ V'} [DiscreteTopology Γ'] [IsZLattice ℝ Γ']
    (h : AreIsogenous Γ Γ') :
    Module.finrank ℤ (ComplexTorusEnd Γ) = Module.finrank ℤ (ComplexTorusEnd Γ') := by
  obtain ⟨f, hf⟩ := h
  have h1 := (ComplexTorusHom.ratEndAlgEquiv f hf).toLinearEquiv.finrank_eq
  rwa [finrank_rat_tensor_eq, finrank_rat_tensor_eq] at h1

end IsogenyEquivalence

/-! ### Part 5: Gaussian torus and Gaussian product tori -/

section GaussianAndProductTori
open PaperLib.Geometry.Complex (gaussianLattice)

private lemma mem_gaussianLattice_iff (z : ℂ) :
    z ∈ gaussianLattice ↔ ∃ a : GaussianInt, (a : ℂ) = z := by
  have hdef : gaussianLattice = Submodule.span ℤ {(1 : ℂ), Complex.I} := rfl
  rw [hdef]
  constructor
  · intro hz
    refine Submodule.span_induction (p := fun w _ ↦ ∃ a : GaussianInt, (a : ℂ) = w)
      (fun w hw ↦ ?_) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]⟩)
      (fun k _ _ ⟨a, ha⟩ ↦ ⟨k • a, by simp [ha, zsmul_eq_mul]⟩) hz
    rcases hw with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def]⟩
  · rintro ⟨a, rfl⟩
    have h1 : (1 : ℂ) ∈ Submodule.span ℤ {(1 : ℂ), Complex.I} := Submodule.subset_span (by simp)
    have hI : Complex.I ∈ Submodule.span ℤ {(1 : ℂ), Complex.I} := Submodule.subset_span (by simp)
    simpa [GaussianInt.toComplex_def, zsmul_eq_mul] using
      Submodule.add_mem _ (Submodule.smul_mem _ a.re h1) (Submodule.smul_mem _ a.im hI)

private noncomputable def toGaussianInt {z : ℂ} (hz : z ∈ gaussianLattice) : GaussianInt :=
  ((mem_gaussianLattice_iff z).1 hz).choose

private lemma toGaussianInt_spec {z : ℂ} (hz : z ∈ gaussianLattice) :
    (toGaussianInt hz : ℂ) = z :=
  ((mem_gaussianLattice_iff z).1 hz).choose_spec

/-- The product Gaussian lattice `(ℤ + ℤ i)^n ⊆ ℂ^n`. -/
@[expose] def gaussianPiLattice (n : ℕ) : Submodule ℤ (Fin n → ℂ) :=
  Submodule.pi Set.univ fun _ ↦ gaussianLattice

/-- Definitional unfolding of `gaussianPiLattice`. -/
theorem gaussianPiLattice_def (n : ℕ) :
    gaussianPiLattice n = Submodule.pi Set.univ fun _ ↦ gaussianLattice := rfl

theorem mem_gaussianPiLattice_iff {n : ℕ} {x : Fin n → ℂ} :
    x ∈ gaussianPiLattice n ↔ ∀ i, x i ∈ gaussianLattice := by
  rw [gaussianPiLattice_def, Submodule.mem_pi]; simp

/-- The product Gaussian lattice `gaussianPiLattice n` has discrete topology. -/
instance instDiscreteTopologyGaussianPiLattice (n : ℕ) :
    DiscreteTopology (gaussianPiLattice n) := by
  refine DiscreteTopology.of_continuous_injective
    (f := fun x : gaussianPiLattice n ↦ fun i : Fin n ↦
      (⟨x.1 i, mem_gaussianPiLattice_iff.1 x.2 i⟩ : gaussianLattice))
    (continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _)
    fun _ _ h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

/-- The product Gaussian lattice `gaussianPiLattice n` is a full-rank `ℤ`-lattice in `ℂ^n`. -/
instance instIsZLatticeGaussianPiLattice (n : ℕ) :
    IsZLattice ℝ (gaussianPiLattice n) where
  span_top := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : x = ∑ i : Fin n, Pi.single i (x i) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hxi : x i ∈ Submodule.span ℝ (gaussianLattice : Set ℂ) := by
      rw [IsZLattice.span_top (K := ℝ) (L := gaussianLattice)]; exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun w _ ↦ Pi.single i w ∈ Submodule.span ℝ (gaussianPiLattice n : Set (Fin n → ℂ)))
      (fun w hw ↦ Submodule.subset_span (mem_gaussianPiLattice_iff.2 fun j ↦ ?_))
      (by simp)
      (fun _ _ _ _ hu hv ↦ by simpa [Pi.single_add] using Submodule.add_mem _ hu hv)
      (fun r u _ hu ↦ by
        change Pi.single i (r • u) ∈ Submodule.span ℝ (gaussianPiLattice n : Set (Fin n → ℂ))
        rw [Pi.single_smul]; exact Submodule.smul_mem _ r hu) hxi
    by_cases hij : j = i
    · subst hij; simpa using hw
    · simp [hij]

/-- The `n`-fold product Gaussian complex torus `ℂ^n / (ℤ + ℤ i)^n`. -/
abbrev GaussianPiTorus (n : ℕ) :=
  AddAction.orbitRel.Quotient (gaussianPiLattice n) (Fin n → ℂ)

private def mulGaussianIntEnd (a : GaussianInt) :
    {A : Module.End ℂ ℂ //
      gaussianLattice ≤ gaussianLattice.comap (A.restrictScalars ℤ)} :=
  ⟨(a : ℂ) • LinearMap.id, fun z hz ↦ by
    obtain ⟨b, rfl⟩ := (mem_gaussianLattice_iff z).1 hz
    rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    exact (mem_gaussianLattice_iff _).2 ⟨a * b, by simp [GaussianInt.toComplex_mul]⟩⟩

private lemma apply_one_mem_gaussianLattice
    (A : {A : Module.End ℂ ℂ //
      gaussianLattice ≤ gaussianLattice.comap (A.restrictScalars ℤ)}) :
    A.1 1 ∈ gaussianLattice :=
  A.2 ((mem_gaussianLattice_iff 1).2 ⟨1, by simp⟩)

private def endSubtypeGaussianEquiv :
    {A : Module.End ℂ ℂ //
      gaussianLattice ≤ gaussianLattice.comap (A.restrictScalars ℤ)} ≃+*
      GaussianInt where
  toFun A := toGaussianInt (apply_one_mem_gaussianLattice A)
  invFun := mulGaussianIntEnd
  left_inv A := Subtype.ext <| LinearMap.ext fun z ↦ by
    change ((toGaussianInt (apply_one_mem_gaussianLattice A) : ℂ) • LinearMap.id) z = A.1 z
    rw [LinearMap.smul_apply, LinearMap.id_apply, toGaussianInt_spec, smul_eq_mul, mul_comm,
      ← smul_eq_mul, ← map_smul A.1, smul_eq_mul, mul_one]
  right_inv a := GaussianInt.toComplex_injective <| by
    have ha := toGaussianInt_spec (apply_one_mem_gaussianLattice (mulGaussianIntEnd a))
    simpa [mulGaussianIntEnd] using ha
  map_mul' A B := GaussianInt.toComplex_injective <| by
    rw [GaussianInt.toComplex_mul, toGaussianInt_spec, toGaussianInt_spec, toGaussianInt_spec]
    change A.1 (B.1 1) = A.1 1 * B.1 1
    rw [show A.1 (B.1 1) = A.1 (B.1 1 • 1) by simp, map_smul, smul_eq_mul, mul_comm]
  map_add' A B := GaussianInt.toComplex_injective <| by
    rw [GaussianInt.toComplex_add, toGaussianInt_spec, toGaussianInt_spec, toGaussianInt_spec]; rfl

/-- Ring isomorphism `ComplexTorusEnd gaussianLattice ≃+* GaussianInt`. -/
def complexTorusEndGaussianEquiv :
    ComplexTorusEnd gaussianLattice ≃+* GaussianInt :=
  (ComplexTorusEnd.ringEquivLinearMap (Γ := gaussianLattice)).trans endSubtypeGaussianEquiv

@[simp] theorem complexTorusEndGaussianEquiv_apply (f : ComplexTorusEnd gaussianLattice) :
    ((complexTorusEndGaussianEquiv f : GaussianInt) : ℂ) = analyticRep _ f 1 :=
  toGaussianInt_spec (apply_one_mem_gaussianLattice _)

@[simp] theorem complexTorusEndGaussianEquiv_symm_apply (a : GaussianInt) (z : ℂ) :
    ((complexTorusEndGaussianEquiv.symm a : ComplexTorusEnd gaussianLattice)
      (Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) z)) =
      Quotient.mk (AddAction.orbitRel gaussianLattice ℂ) ((a : ℂ) * z) := by
  rw [complexTorusEndGaussianEquiv, RingEquiv.symm_trans_apply]
  change (ComplexTorusEnd.ringEquivLinearMap.symm (mulGaussianIntEnd a)) _ = _
  rw [ComplexTorusEnd.ringEquivLinearMap_symm_apply, ComplexTorusHom.ofLinearMap_mk]
  simp [mulGaussianIntEnd]

/-- Group isomorphism `ComplexTorusAut gaussianLattice ≃* GaussianIntˣ`. -/
def complexTorusAutGaussianEquiv :
    ComplexTorusAut gaussianLattice ≃* GaussianIntˣ :=
  Units.mapEquiv complexTorusEndGaussianEquiv

private def gaussianIntUnit : Fin 4 → GaussianIntˣ
  | 0 => 1
  | 1 => -1
  | 2 => ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩
  | 3 => ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> simp, by ext <;> simp⟩

private def gaussianIntUnitsEquivFin4 : GaussianIntˣ ≃ Fin 4 where
  toFun u := if u.1 = 1 then 0 else if u.1 = -1 then 1 else if u.1 = ⟨0, 1⟩ then 2 else 3
  invFun := gaussianIntUnit
  left_inv u := by
    have hnorm : u.1.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u.1).2 u.isUnit
    have hsq : u.1.re ^ 2 + u.1.im ^ 2 = 1 := by
      have hn : u.1.norm = u.1.re ^ 2 + u.1.im ^ 2 := by simp [Zsqrtd.norm, sq]
      omega
    have hcases : u.1 = 1 ∨ u.1 = -1 ∨ u.1 = ⟨0, 1⟩ ∨ u.1 = ⟨0, -1⟩ := by
      have hre : -1 ≤ u.1.re ∧ u.1.re ≤ 1 := ⟨by nlinarith [sq_nonneg u.1.im],
        by nlinarith [sq_nonneg u.1.im]⟩
      have him : -1 ≤ u.1.im ∧ u.1.im ≤ 1 := ⟨by nlinarith [sq_nonneg u.1.re],
        by nlinarith [sq_nonneg u.1.re]⟩
      rcases (by omega : u.1.re = -1 ∨ u.1.re = 0 ∨ u.1.re = 1) with hr | hr | hr <;>
        rcases (by omega : u.1.im = -1 ∨ u.1.im = 0 ∨ u.1.im = 1) with hi | hi | hi <;>
        first
        | (exfalso; rw [hr, hi] at hsq; norm_num at hsq; done)
        | exact Or.inl (Zsqrtd.ext hr hi)
        | exact Or.inr (Or.inl (Zsqrtd.ext hr hi))
        | exact Or.inr (Or.inr (Or.inl (Zsqrtd.ext hr hi)))
        | exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext hr hi)))
    rcases hcases with h | h | h | h <;> exact Units.ext (by
      change (gaussianIntUnit (if u.1 = 1 then 0 else if u.1 = -1 then 1
        else if u.1 = ⟨0, 1⟩ then 2 else 3)).1 = u.1
      rw [h]; decide)
  right_inv i := by fin_cases i <;> decide

/-- The automorphism group of `GaussianComplexTorus` has cardinality `4` (`{±1, ±i}`). -/
theorem natCard_complexTorusAutGaussian :
    Nat.card (ComplexTorusAut gaussianLattice) = 4 := by
  rw [Nat.card_congr complexTorusAutGaussianEquiv.toEquiv,
    Nat.card_congr gaussianIntUnitsEquivFin4, Nat.card_fin]

private lemma single_one_mem_gaussianPiLattice {n : ℕ} (j : Fin n) :
    Pi.single j (1 : ℂ) ∈ gaussianPiLattice n :=
  mem_gaussianPiLattice_iff.2 fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simpa using (mem_gaussianLattice_iff 1).2 ⟨1, by simp⟩
    · simp [hkj]

private lemma toMatrixAlgEquiv_mem_gaussianLattice {n : ℕ}
    (A : {A : Module.End ℂ (Fin n → ℂ) //
      gaussianPiLattice n ≤ (gaussianPiLattice n).comap (A.restrictScalars ℤ)})
    (i j : Fin n) :
    LinearMap.toMatrixAlgEquiv' A.1 i j ∈ gaussianLattice := by
  rw [LinearMap.toMatrixAlgEquiv'_apply]
  exact mem_gaussianPiLattice_iff.1 (A.2 (single_one_mem_gaussianPiLattice j)) i

private lemma toMatrixAlgEquiv_spec {n : ℕ}
    (A : {A : Module.End ℂ (Fin n → ℂ) //
      gaussianPiLattice n ≤ (gaussianPiLattice n).comap (A.restrictScalars ℤ)})
    (i j : Fin n) :
    (toGaussianInt (toMatrixAlgEquiv_mem_gaussianLattice A i j) : ℂ) =
      LinearMap.toMatrixAlgEquiv' A.1 i j :=
  toGaussianInt_spec (toMatrixAlgEquiv_mem_gaussianLattice A i j)

private def ofMatrixGaussianInt {n : ℕ} (M : Matrix (Fin n) (Fin n) GaussianInt) :
    {A : Module.End ℂ (Fin n → ℂ) //
      gaussianPiLattice n ≤ (gaussianPiLattice n).comap (A.restrictScalars ℤ)} :=
  ⟨Matrix.toLinAlgEquiv' (M.map GaussianInt.toComplex), fun x hx ↦ by
    rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, mem_gaussianPiLattice_iff]
    intro i; rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec]
    refine gaussianLattice.sum_mem fun j _ ↦ ?_
    obtain ⟨b, hb⟩ := (mem_gaussianLattice_iff (x j)).1 (mem_gaussianPiLattice_iff.1 hx j)
    change M.map GaussianInt.toComplex i j * x j ∈ gaussianLattice
    rw [Matrix.map_apply, ← hb, ← GaussianInt.toComplex_mul]
    exact (mem_gaussianLattice_iff _).2 ⟨M i j * b, rfl⟩⟩

private def endSubtypeGaussianPiEquiv (n : ℕ) :
    {A : Module.End ℂ (Fin n → ℂ) //
      gaussianPiLattice n ≤ (gaussianPiLattice n).comap (A.restrictScalars ℤ)} ≃+*
      Matrix (Fin n) (Fin n) GaussianInt where
  toFun A := Matrix.of fun i j ↦ toGaussianInt (toMatrixAlgEquiv_mem_gaussianLattice A i j)
  invFun := ofMatrixGaussianInt
  left_inv A := Subtype.ext <| by
    apply LinearMap.toMatrixAlgEquiv'.injective
    change LinearMap.toMatrixAlgEquiv' (Matrix.toLinAlgEquiv' _) = LinearMap.toMatrixAlgEquiv' A.1
    rw [LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv']
    ext i j; simpa [Matrix.map_apply] using toMatrixAlgEquiv_spec A i j
  right_inv M := by
    ext1 i j; apply GaussianInt.toComplex_injective
    simpa [ofMatrixGaussianInt, LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv'] using
      toMatrixAlgEquiv_spec (ofMatrixGaussianInt M) i j
  map_mul' A B := by
    ext1 i j; apply GaussianInt.toComplex_injective
    rw [Matrix.mul_apply, map_sum]
    change (toGaussianInt (toMatrixAlgEquiv_mem_gaussianLattice (A * B) i j) : ℂ) = _
    rw [toMatrixAlgEquiv_spec]
    change LinearMap.toMatrixAlgEquiv' (A.1 * B.1) i j = _
    rw [map_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [GaussianInt.toComplex_mul]
    exact congrArg₂ (· * ·) (toMatrixAlgEquiv_spec A i k).symm (toMatrixAlgEquiv_spec B k j).symm
  map_add' A B := by
    ext1 i j; apply GaussianInt.toComplex_injective
    rw [Matrix.add_apply, GaussianInt.toComplex_add]
    change (toGaussianInt (toMatrixAlgEquiv_mem_gaussianLattice (A + B) i j) : ℂ) = _
    rw [toMatrixAlgEquiv_spec]
    change LinearMap.toMatrixAlgEquiv' (A.1 + B.1) i j = _
    rw [map_add, Matrix.add_apply]
    exact congrArg₂ (· + ·) (toMatrixAlgEquiv_spec A i j).symm (toMatrixAlgEquiv_spec B i j).symm

/-- Ring isomorphism
`ComplexTorusEnd (gaussianPiLattice n) ≃+* Matrix (Fin n) (Fin n) GaussianInt`. -/
def complexTorusEndGaussianPiEquiv (n : ℕ) :
    ComplexTorusEnd (gaussianPiLattice n) ≃+* Matrix (Fin n) (Fin n) GaussianInt :=
  (ComplexTorusEnd.ringEquivLinearMap (Γ := gaussianPiLattice n)).trans
    (endSubtypeGaussianPiEquiv n)

@[simp] theorem complexTorusEndGaussianPiEquiv_apply {n : ℕ}
    (f : ComplexTorusEnd (gaussianPiLattice n)) (i j : Fin n) :
    ((complexTorusEndGaussianPiEquiv n f i j : GaussianInt) : ℂ) =
      LinearMap.toMatrixAlgEquiv' (analyticRep _ f) i j := toMatrixAlgEquiv_spec _ i j

@[simp] theorem complexTorusEndGaussianPiEquiv_symm_apply {n : ℕ}
    (M : Matrix (Fin n) (Fin n) GaussianInt) (x : Fin n → ℂ) :
    ((complexTorusEndGaussianPiEquiv n).symm M)
        (Quotient.mk (AddAction.orbitRel (gaussianPiLattice n) (Fin n → ℂ)) x) =
      Quotient.mk (AddAction.orbitRel (gaussianPiLattice n) (Fin n → ℂ))
        ((M.map GaussianInt.toComplex).mulVec x) := by
  rw [complexTorusEndGaussianPiEquiv, RingEquiv.symm_trans_apply]
  change (ComplexTorusEnd.ringEquivLinearMap.symm (ofMatrixGaussianInt M)) _ = _
  rw [ComplexTorusEnd.ringEquivLinearMap_symm_apply, ComplexTorusHom.ofLinearMap_mk]; rfl

/-- Group isomorphism
`ComplexTorusAut (gaussianPiLattice n) ≃* Matrix.GeneralLinearGroup (Fin n) GaussianInt`. -/
def complexTorusAutGaussianPiEquiv (n : ℕ) :
    ComplexTorusAut (gaussianPiLattice n) ≃* Matrix.GeneralLinearGroup (Fin n) GaussianInt :=
  Units.mapEquiv (complexTorusEndGaussianPiEquiv n)

/-- The endomorphism ring of the `n`-fold Gaussian product torus `GaussianPiTorus n` achieves
the maximal `ℤ`-rank `2 * n ^ 2`. -/
theorem finrank_complexTorusEnd_gaussianPi (n : ℕ) :
    Module.finrank ℤ (ComplexTorusEnd (gaussianPiLattice n)) = 2 * n ^ 2 := by
  let e₁ : ComplexTorusEnd (gaussianPiLattice n) ≃ₗ[ℤ] Matrix (Fin n) (Fin n) GaussianInt :=
    { toFun := complexTorusEndGaussianPiEquiv n, invFun := (complexTorusEndGaussianPiEquiv n).symm
      left_inv := (complexTorusEndGaussianPiEquiv n).left_inv
      right_inv := (complexTorusEndGaussianPiEquiv n).right_inv
      map_add' := map_add (complexTorusEndGaussianPiEquiv n)
      map_smul' := fun k f ↦ by
        change complexTorusEndGaussianPiEquiv n ((k : ComplexTorusEnd (gaussianPiLattice n)) * f) =
          k • complexTorusEndGaussianPiEquiv n f
        rw [map_mul, map_intCast, ← zsmul_eq_mul] }
  let e₂ : Matrix (Fin n) (Fin n) GaussianInt ≃ₗ[ℤ] (Fin n × Fin n → ℤ × ℤ) :=
    { toFun := fun M p ↦ ((M p.1 p.2).re, (M p.1 p.2).im)
      invFun := fun f ↦ Matrix.of fun i j ↦ ⟨(f (i, j)).1, (f (i, j)).2⟩
      left_inv := fun _ ↦ Matrix.ext fun _ _ ↦ Zsqrtd.ext rfl rfl
      right_inv := fun _ ↦ funext fun _ ↦ Prod.ext rfl rfl
      map_add' := fun _ _ ↦ funext fun _ ↦ Prod.ext rfl rfl
      map_smul' := fun _ _ ↦ funext fun _ ↦ Prod.ext (by simp [zsmul_eq_mul])
        (by simp [zsmul_eq_mul]) }
  rw [(e₁.trans e₂).finrank_eq, Module.finrank_pi_fintype, Module.finrank_prod,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    smul_eq_mul]; ring

end GaussianAndProductTori
end
end PaperLib.AlgebraicGeometry
