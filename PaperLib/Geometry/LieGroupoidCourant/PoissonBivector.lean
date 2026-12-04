module

public import PaperLib.Geometry.Manifold.Bivector
public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import PaperLib.Geometry.Manifold.PoissonManifold.CotangentAlgebroid
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
public import TauCeti.Geometry.Symplectic.ExistsCompatible

import Mathlib.LinearAlgebra.Quotient.Bilinear
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Topology.VectorBundle.Dual

/-!
# Smooth Bivector Fields, Schouten–Nijenhuis Torsion, and Smooth Poisson Manifolds

This module develops smooth bivector fields, alternating biderivations, Schouten–Nijenhuis
self-bracket torsion, canonical smooth Poisson manifolds, morphisms, products, symplectic
realizations, leafwise symplectic forms, and unconditional evenness of pointwise Poisson rank.
All results are proved under standard Lean axioms.

## Main declarations

* `Manifold.SmoothBivector`: smooth skew-adjoint bundle morphisms `π♯ : T^* M → T M`, module
  structures, `bivectorAt`, `vectorFieldOfOneForm`, `biderivation`, `isAlternatingBiderivation`,
  and `Manifold.smoothBivectorLinearEquiv`.
* `Manifold.SmoothBivector.schoutenTorsion`, `Manifold.SmoothBivector.koszulBracket`,
  `Manifold.SmoothBivector.schoutenTorsion_eq_zero_iff`, `Manifold.nonPoissonSmoothBivector`.
* `Manifold.PoissonManifold`, `Manifold.PoissonManifold.Hom`, `Manifold.PoissonManifold.prod`,
  `Manifold.PoissonManifold.ofSymplectic`, `Manifold.PoissonManifold.ofPoissonBracket`,
  `Manifold.poissonManifoldEquivBracket`.
* `Manifold.PoissonManifold.rankAt`, `Manifold.PoissonManifold.IsRegularPoisson`,
  `Manifold.PoissonManifold.leafSymplecticFormAt`, `Manifold.PoissonManifold.even_rankAt`.
-/

public section

noncomputable section

open FiberBundle Filter Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

/-! ### 1. Smooth Bivector Fields, Alternating Biderivations, and Schouten–Nijenhuis Torsion -/

namespace Manifold

section SmoothBivectorBasic
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A smooth bivector field `π` on a `C^∞` real manifold `M`, represented as a smooth section
`π♯` of `Hom(T^* M, T M)` that is fiberwise skew-adjoint (`β (π♯_x α) = -α (π♯_x β)`). -/
@[ext]
structure SmoothBivector where
  /-- Smooth cotangent-to-tangent bundle homomorphism `π♯ : T^* M → T M`. -/
  sharp : Cₛ^∞⟮I; (E →L[ℝ] ℝ) →L[ℝ] E,
    fun x : M ↦ (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] TangentSpace I x⟯
  /-- Pointwise skew-adjointness `β (π♯_x α) = -α (π♯_x β)` on `T^*_x M`. -/
  sharp_skew : ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ), β (sharp x α) = -α (sharp x β)

end SmoothBivectorBasic

namespace SmoothBivector

section ModuleAndBiderivation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Diagonal vanishing `α (π♯_x α) = 0` of a smooth bivector field at `x : M`. -/
@[simp, grind =] theorem apply_sharp_self (π : SmoothBivector I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) : α (π.sharp x α) = 0 := by
  have h := π.sharp_skew x α α; linarith

/-- Zero smooth bivector field on `M`. -/
instance instZero : Zero (SmoothBivector I M) :=
  ⟨⟨0, fun _ _ _ ↦ by simp⟩⟩

@[simp, grind =] theorem zero_sharp : (0 : SmoothBivector I M).sharp = 0 := by rfl

/-- Pointwise addition of smooth bivector fields on `M`. -/
instance instAdd : Add (SmoothBivector I M) := ⟨fun π₁ π₂ ↦ ⟨π₁.sharp + π₂.sharp, fun x α β ↦ by
  simp only [ContMDiffSection.coe_add, Pi.add_apply, add_apply, map_add,
    π₁.sharp_skew x α β, π₂.sharp_skew x α β, neg_add]⟩⟩

@[simp, grind =] theorem add_sharp (π₁ π₂ : SmoothBivector I M) :
    (π₁ + π₂).sharp = π₁.sharp + π₂.sharp := by rfl

/-- Pointwise negation of a smooth bivector field on `M`. -/
instance instNeg : Neg (SmoothBivector I M) := ⟨fun π ↦ ⟨-π.sharp, fun x α β ↦ by
  simp only [ContMDiffSection.coe_neg, Pi.neg_apply, neg_apply, map_neg,
    π.sharp_skew x α β, neg_neg]⟩⟩

@[simp, grind =] theorem neg_sharp (π : SmoothBivector I M) : (-π).sharp = -π.sharp := by rfl

/-- Pointwise subtraction of smooth bivector fields on `M`. -/
instance instSub : Sub (SmoothBivector I M) := ⟨fun π₁ π₂ ↦ ⟨π₁.sharp - π₂.sharp, fun x α β ↦ by
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, map_sub,
    π₁.sharp_skew x α β, π₂.sharp_skew x α β]; ring⟩⟩

@[simp, grind =] theorem sub_sharp (π₁ π₂ : SmoothBivector I M) :
    (π₁ - π₂).sharp = π₁.sharp - π₂.sharp := by rfl

/-- Scalar multiplication of smooth bivector fields by real numbers. -/
instance instSMulReal : SMul ℝ (SmoothBivector I M) := ⟨fun c π ↦ ⟨c • π.sharp, fun x α β ↦ by
  simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_apply, map_smul,
    smul_eq_mul, π.sharp_skew x α β, mul_neg]⟩⟩

@[simp, grind =] theorem smul_real_sharp (c : ℝ) (π : SmoothBivector I M) :
    (c • π).sharp = c • π.sharp := by rfl

/-- Scalar multiplication of smooth bivector fields by smooth functions `f : C^∞⟮I, M; ℝ⟯`. -/
instance instSMulContMDiffMap : SMul C^∞⟮I, M; ℝ⟯ (SmoothBivector I M) :=
  ⟨fun f π ↦ ⟨f • π.sharp, fun x α β ↦ by
    simp only [ContMDiffSection.smul_apply, smul_apply, map_smul, smul_eq_mul,
      π.sharp_skew x α β, mul_neg]⟩⟩

@[simp, grind =] theorem smul_contMDiffMap_sharp (f : C^∞⟮I, M; ℝ⟯) (π : SmoothBivector I M) :
    (f • π).sharp = f • π.sharp := by rfl

/-- Additive commutative group structure on `SmoothBivector I M`. -/
instance instAddCommGroup : AddCommGroup (SmoothBivector I M) where
  add_assoc a b c := SmoothBivector.ext <| add_assoc a.sharp b.sharp c.sharp
  zero_add a := SmoothBivector.ext <| zero_add a.sharp
  add_zero a := SmoothBivector.ext <| add_zero a.sharp
  neg_add_cancel a := SmoothBivector.ext <| neg_add_cancel a.sharp
  sub_eq_add_neg a b := SmoothBivector.ext <| sub_eq_add_neg a.sharp b.sharp
  add_comm a b := SmoothBivector.ext <| add_comm a.sharp b.sharp
  nsmul := nsmulRec; zsmul := zsmulRec

/-- `ℝ`-module structure on `SmoothBivector I M`. -/
instance instModuleReal : Module ℝ (SmoothBivector I M) where
  one_smul a := SmoothBivector.ext <| one_smul ℝ a.sharp
  mul_smul r s a := SmoothBivector.ext <| mul_smul r s a.sharp
  smul_zero r := SmoothBivector.ext <| smul_zero r
  smul_add r a b := SmoothBivector.ext <| smul_add r a.sharp b.sharp
  add_smul r s a := SmoothBivector.ext <| add_smul r s a.sharp
  zero_smul a := SmoothBivector.ext <| zero_smul ℝ a.sharp

/-- `C^∞⟮I, M; ℝ⟯`-module structure on `SmoothBivector I M`. -/
instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ (SmoothBivector I M) where
  one_smul a := SmoothBivector.ext <| one_smul C^∞⟮I, M; ℝ⟯ a.sharp
  mul_smul f g a := SmoothBivector.ext <| mul_smul f g a.sharp
  smul_zero f := SmoothBivector.ext <| smul_zero f
  smul_add f a b := SmoothBivector.ext <| smul_add f a.sharp b.sharp
  add_smul f g a := SmoothBivector.ext <| add_smul f g a.sharp
  zero_smul a := SmoothBivector.ext <| zero_smul C^∞⟮I, M; ℝ⟯ a.sharp

/-- Scalar-tower compatibility of `ℝ` and `C^∞⟮I, M; ℝ⟯` on `SmoothBivector I M`. -/
instance instIsScalarTower : IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (SmoothBivector I M) :=
  ⟨fun c f π ↦ SmoothBivector.ext <| smul_assoc c f π.sharp⟩

/-- Pointwise continuous bilinear bivector `π_x(α, β) = β(π♯_x α)` on `T^*_x M`. -/
def bivectorAt (π : SmoothBivector I M) (x : M) :
    (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ :=
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt (F := E) (E := TangentSpace I) (b := x))
  let pre : (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (e.symm : E →L[ℝ] TangentSpace I x).precomp ℝ
  ((pre.precomp ℝ).comp
    ((ContinuousLinearMap.apply ℝ ℝ).comp (e : TangentSpace I x →L[ℝ] E))).comp (π.sharp x)

@[simp, grind =] theorem bivectorAt_apply (π : SmoothBivector I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    π.bivectorAt x α β = β (π.sharp x α) := by
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
      (mem_baseSet_trivializationAt (F := E) (E := TangentSpace I) (b := x))
  change β (e.symm (e (π.sharp x α))) = β (π.sharp x α)
  rw [e.symm_apply_apply]

/-- Skew-symmetry `π_x(α, β) = -π_x(β, α)` of `SmoothBivector.bivectorAt`. -/
theorem bivectorAt_skew (π : SmoothBivector I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    π.bivectorAt x α β = -π.bivectorAt x β α := by
  rw [bivectorAt_apply, bivectorAt_apply, π.sharp_skew]

@[grind =] theorem bivectorAt_self (π : SmoothBivector I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    π.bivectorAt x α α = 0 := by
  rw [bivectorAt_apply, π.apply_sharp_self]

/-- `C^∞⟮I, M; ℝ⟯`-linear one-form anchor sending `α : SmoothForm I M ℝ 1` to `π♯(α)`. -/
def vectorFieldOfOneForm (π : SmoothBivector I M) :
    SmoothForm I M ℝ 1 →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ where
  toFun α :=
    { toFun x := π.sharp x (SmoothForm.degreeOneEquiv α x)
      contMDiff_toFun :=
        π.sharp.contMDiff.clm_bundle_apply (SmoothForm.degreeOneEquiv α).contMDiff }
  map_add' α β := by ext x; simp [map_add]
  map_smul' f α := by ext x; simp [SmoothForm.degreeOneEquiv_smul_contMDiffMap]

@[simp, grind =] theorem vectorFieldOfOneForm_apply (π : SmoothBivector I M)
    (α : SmoothForm I M ℝ 1) (x : M) :
    π.vectorFieldOfOneForm α x = π.sharp x (SmoothForm.degreeOneEquiv α x) := by rfl

@[grind =] theorem vectorFieldOfOneForm_mextDeriv_ofFunction (π : SmoothBivector I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    π.vectorFieldOfOneForm (mextDerivₗ I 0 (SmoothForm.ofFunction f)) x =
      π.sharp x (mvfderiv I f x) := by
  rw [vectorFieldOfOneForm_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction]

@[simp, grind =] theorem vectorFieldOfOneForm_zero :
    (0 : SmoothBivector I M).vectorFieldOfOneForm = 0 := by ext α x; simp

@[simp, grind =] theorem vectorFieldOfOneForm_add (π₁ π₂ : SmoothBivector I M) :
    (π₁ + π₂).vectorFieldOfOneForm = π₁.vectorFieldOfOneForm + π₂.vectorFieldOfOneForm := by
  ext α x; simp

@[simp, grind =] theorem vectorFieldOfOneForm_neg (π : SmoothBivector I M) :
    (-π).vectorFieldOfOneForm = -π.vectorFieldOfOneForm := by ext α x; simp

@[simp, grind =] theorem vectorFieldOfOneForm_smul (c : ℝ) (π : SmoothBivector I M) :
    (c • π).vectorFieldOfOneForm = c • π.vectorFieldOfOneForm := by ext α x; simp

/-- Induced `ℝ`-bilinear bracket `{f, g}_π(x) = dg_x(π♯_x(df_x))` on `C^∞⟮I, M; ℝ⟯`. -/
def biderivation (π : SmoothBivector I M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun f :=
    { toFun g := SmoothForm.evalVectorField (SmoothForm.extDerivDerivation g)
        (π.vectorFieldOfOneForm (SmoothForm.extDerivDerivation f))
      map_add' g₁ g₂ := by rw [map_add, SmoothForm.evalVectorField_add_left]
      map_smul' c g := by
        rw [SmoothForm.extDerivDerivation.map_smul_of_tower c,
          SmoothForm.evalVectorField_smul_left, RingHom.id_apply] }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ by
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      SmoothForm.evalVectorField_add_right]
  map_smul' c f := LinearMap.ext fun g ↦ by
    simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
      SmoothForm.extDerivDerivation.map_smul_of_tower c,
      π.vectorFieldOfOneForm.map_smul_of_tower c, SmoothForm.evalVectorField_smul_right]

@[simp, grind =] theorem biderivation_apply (π : SmoothBivector I M) (f g : C^∞⟮I, M; ℝ⟯)
    (x : M) : π.biderivation f g x = mvfderiv I g x (π.sharp x (mvfderiv I f x)) := by
  change SmoothForm.evalVectorField (SmoothForm.extDerivDerivation g)
    (π.vectorFieldOfOneForm (SmoothForm.extDerivDerivation f)) x = _
  rw [SmoothForm.evalVectorField_apply, SmoothForm.extDerivDerivation_apply,
    SmoothForm.extDerivDerivation_apply, SmoothForm.degreeOneEquiv_mextDeriv_ofFunction,
    vectorFieldOfOneForm_mextDeriv_ofFunction]

@[simp, grind =] theorem biderivation_zero :
    (0 : SmoothBivector I M).biderivation = 0 := by ext f g x; simp; rfl

@[simp, grind =] theorem biderivation_add (π₁ π₂ : SmoothBivector I M) :
    (π₁ + π₂).biderivation = π₁.biderivation + π₂.biderivation := by ext f g x; simp [map_add]

@[simp, grind =] theorem biderivation_neg (π : SmoothBivector I M) :
    (-π).biderivation = -π.biderivation := by ext f g x; simp [map_neg]

@[simp, grind =] theorem biderivation_sub (π₁ π₂ : SmoothBivector I M) :
    (π₁ - π₂).biderivation = π₁.biderivation - π₂.biderivation := by ext f g x; simp [map_sub]

@[simp, grind =] theorem biderivation_smul (c : ℝ) (π : SmoothBivector I M) :
    (c • π).biderivation = c • π.biderivation := by ext f g x; simp [map_smul]

/-- For every smooth bivector field `π`, `π.biderivation` is an alternating `ℝ`-biderivation on
`C^∞⟮I, M; ℝ⟯`. -/
theorem isAlternatingBiderivation (π : SmoothBivector I M) :
    π.biderivation.IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_⟩
  · ext x
    rw [biderivation_apply, π.apply_sharp_self, ContMDiffMap.coe_zero, Pi.zero_apply]
  · ext x
    rw [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul, Pi.add_apply,
      Pi.mul_apply, Pi.mul_apply, biderivation_apply, biderivation_apply, biderivation_apply,
      ContMDiffMap.coe_mul, mvfderiv_mul (g.contMDiff.mdifferentiableAt (by simp))
        (h.contMDiff.mdifferentiableAt (by simp)),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    ring

/-- Schouten–Nijenhuis self-bracket torsion `[π, π]_SN` of a smooth bivector field `π` on triples
of smooth functions, normalized as `2({f, {g, h}_π}_π + {g, {h, f}_π}_π + {h, {f, g}_π}_π)`. -/
def schoutenTorsion (π : SmoothBivector I M) :
    C^∞⟮I, M; ℝ⟯ [⋀^Fin 3]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun v := 2 • π.isAlternatingBiderivation.schoutenJacobiator (v 0) (v 1) (v 2)
  map_update_add' := fun [dec : DecidableEq (Fin 3)] v i f₁ f₂ ↦ by
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply, map_add,
        LinearMap.add_apply, smul_add]
      abel
    · simp only [Fin.mk_one, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply, map_add,
        LinearMap.add_apply, smul_add]
      abel
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), map_add, smul_add]
  map_update_smul' := fun [dec : DecidableEq (Fin 3)] v i c f ↦ by
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply, map_smul,
        LinearMap.smul_apply, smul_add, smul_comm (2 : ℕ) c, RingHom.id_apply]
    · simp only [Fin.mk_one, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
        LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply, map_smul,
        LinearMap.smul_apply, smul_add, smul_comm (2 : ℕ) c, RingHom.id_apply]
    · simp only [Fin.reduceFinMk, Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
        Derivation.map_smul, smul_comm (2 : ℕ) c, RingHom.id_apply]
  map_eq_zero_of_eq' v i j h hne := by
    have diag : ∀ a b : C^∞⟮I, M; ℝ⟯,
        π.isAlternatingBiderivation.schoutenJacobiator a a b = 0 := fun a b ↦ by
      rw [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply,
        π.isAlternatingBiderivation.apply_self, map_zero, add_zero,
        π.isAlternatingBiderivation.skew b a, map_neg, add_neg_cancel]
    fin_cases i <;> fin_cases j <;> simp at hne <;> dsimp at h
    · rw [h, diag, smul_zero]
    · rw [π.isAlternatingBiderivation.schoutenJacobiator_cyclic,
        π.isAlternatingBiderivation.schoutenJacobiator_cyclic, ← h, diag, smul_zero]
    · rw [← h, diag, smul_zero]
    · rw [π.isAlternatingBiderivation.schoutenJacobiator_cyclic, h, diag, smul_zero]
    · rw [π.isAlternatingBiderivation.schoutenJacobiator_cyclic,
        π.isAlternatingBiderivation.schoutenJacobiator_cyclic, h, diag, smul_zero]
    · rw [π.isAlternatingBiderivation.schoutenJacobiator_cyclic, ← h, diag, smul_zero]

@[simp, grind =] theorem schoutenTorsion_apply (π : SmoothBivector I M)
    (v : Fin 3 → C^∞⟮I, M; ℝ⟯) :
    π.schoutenTorsion v =
      2 • (π.biderivation (v 0) (π.biderivation (v 1) (v 2)) +
        π.biderivation (v 1) (π.biderivation (v 2) (v 0)) +
        π.biderivation (v 2) (π.biderivation (v 0) (v 1))) :=
  congrArg (2 • ·) (π.isAlternatingBiderivation.schoutenJacobiator_apply (v 0) (v 1) (v 2))

@[simp, grind =] theorem schoutenTorsion_zero :
    (0 : SmoothBivector I M).schoutenTorsion = 0 := by ext v x; simp

/-- Quadratic homogeneity `[c • π, c • π]_SN = c^2 • [π, π]_SN` of the Schouten–Nijenhuis
self-bracket torsion. -/
theorem schoutenTorsion_smul (c : ℝ) (π : SmoothBivector I M) :
    (c • π).schoutenTorsion = (c ^ 2) • π.schoutenTorsion := by
  ext v x
  rw [smul_apply, schoutenTorsion_apply, schoutenTorsion_apply]
  simp only [biderivation_smul, LinearMap.smul_apply, map_smul, ContMDiffMap.coe_smul,
    ContMDiffMap.coe_nsmul, ContMDiffMap.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

@[simp, grind =] theorem schoutenTorsion_neg (π : SmoothBivector I M) :
    (-π).schoutenTorsion = π.schoutenTorsion := by
  rw [← neg_one_smul ℝ π, schoutenTorsion_smul]
  norm_num

/-- **Schouten–Nijenhuis characterization of Poisson bivectors**: `π.schoutenTorsion = 0` if and
only if the induced bracket `π.biderivation` is a Poisson bracket on `C^∞⟮I, M; ℝ⟯`. -/
theorem schoutenTorsion_eq_zero_iff (π : SmoothBivector I M) :
    π.schoutenTorsion = 0 ↔ π.biderivation.IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  refine ⟨fun h ↦ ⟨π.isAlternatingBiderivation, fun f g k ↦ ?_⟩, fun ⟨_, hjac⟩ ↦ ?_⟩
  · ext x
    have hx := congr(($h ![f, g, k]) x)
    rw [schoutenTorsion_apply, zero_apply] at hx
    dsimp at hx ⊢
    rw [nsmul_eq_mul, Nat.cast_ofNat] at hx
    linarith
  · ext v x
    simp [schoutenTorsion_apply, hjac (v 0) (v 1) (v 2)]

/-- Skew-symmetric Koszul-type bracket `[α, β]_π = L_{π♯(α)} β - ι_{π♯(β)} dα` on smooth
one-forms associated to an arbitrary smooth bivector field `π`. -/
def koszulBracket (π : SmoothBivector I M) :
    SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 →ₗ[ℝ] SmoothForm I M ℝ 1 where
  toFun α :=
    { toFun β := SmoothForm.lieDeriv (π.vectorFieldOfOneForm α) β -
        (mextDerivₗ I 1 α).interior (π.vectorFieldOfOneForm β)
      map_add' β₁ β₂ := by simp only [map_add, SmoothForm.interior_add_field]; abel
      map_smul' c β := by
        rw [map_smul, π.vectorFieldOfOneForm.map_smul_of_tower c,
          SmoothForm.interior_smul_field, RingHom.id_apply, smul_sub] }
  map_add' α₁ α₂ := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add,
      SmoothForm.lieDeriv_add_field, SmoothForm.interior_add]
    abel
  map_smul' c α := LinearMap.ext fun β ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      LinearMap.map_smul_of_tower, SmoothForm.lieDeriv_smul_field, map_smul,
      SmoothForm.interior_smul, smul_sub]

theorem koszulBracket_def (π : SmoothBivector I M) (α β : SmoothForm I M ℝ 1) :
    π.koszulBracket α β = SmoothForm.lieDeriv (π.vectorFieldOfOneForm α) β -
      (mextDerivₗ I 1 α).interior (π.vectorFieldOfOneForm β) := by rfl

/-- Diagonal vanishing `[α, α]_π = 0` of the Koszul bracket of any smooth bivector field `π`. -/
@[simp, grind =] theorem koszulBracket_self (π : SmoothBivector I M) (α : SmoothForm I M ℝ 1) :
    π.koszulBracket α α = 0 := by
  rw [koszulBracket_def, SmoothForm.lieDeriv_eq_interior_mextDeriv_add, sub_eq_zero]
  have hzero : α.interior (π.vectorFieldOfOneForm α) = 0 := by
    ext x v
    rw [SmoothForm.interior_apply, show Matrix.vecCons (π.vectorFieldOfOneForm α x) v =
      ![π.vectorFieldOfOneForm α x] from funext fun i ↦ by fin_cases i; rfl,
      ← SmoothForm.degreeOneEquiv_apply_apply_vec, vectorFieldOfOneForm_apply,
      π.apply_sharp_self]
    rfl
  rw [hzero, map_zero, add_zero]

/-- Skew-symmetry `[α, β]_π = -[β, α]_π` of the Koszul bracket of any smooth bivector field. -/
theorem koszulBracket_skew (π : SmoothBivector I M) (α β : SmoothForm I M ℝ 1) :
    π.koszulBracket α β = -π.koszulBracket β α := by
  have h := π.koszulBracket_self (α + β)
  simp only [map_add, LinearMap.add_apply, koszulBracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

end ModuleAndBiderivation

section BiderivationEquiv
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- On a Hausdorff finite-dimensional boundaryless manifold, the sharp section reconstructed from
`π.biderivation` coincides with `π.sharp`. -/
@[simp, grind =] theorem sharpAt_isAlternatingBiderivation (π : SmoothBivector I M) (x : M) :
    π.isAlternatingBiderivation.sharpAt x = π.sharp x := by
  symm
  refine π.isAlternatingBiderivation.eq_sharpAt_of_mvfderiv x (π.sharp x) fun f ↦ ?_
  apply tangentToPointDerivation_injective x
  ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    Derivation.mvfderiv_vectorField, π.isAlternatingBiderivation.rightDerivation_apply,
    biderivation_apply]

/-- Reconstructing `sharpSection` from `π.isAlternatingBiderivation` recovers `π.sharp`. -/
@[simp, grind =] theorem sharpSection_isAlternatingBiderivation (π : SmoothBivector I M) :
    π.isAlternatingBiderivation.sharpSection = π.sharp := by
  ext x α
  rw [LinearMap.IsAlternatingBiderivation.sharpSection_apply, sharpAt_isAlternatingBiderivation]

/-- Smooth bivector field associated to an alternating `ℝ`-biderivation `Λ` on `C^∞⟮I, M; ℝ⟯`. -/
def ofAlternatingBiderivation {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hΛ : Λ.IsAlternatingBiderivation) : SmoothBivector I M where
  sharp := hΛ.sharpSection
  sharp_skew x α β := by
    rw [hΛ.sharpSection_apply, hΛ.sharpSection_apply]
    exact hΛ.sharpAt_skew x α β

@[simp, grind =] theorem ofAlternatingBiderivation_sharp
    {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hΛ : Λ.IsAlternatingBiderivation) :
    (ofAlternatingBiderivation (I := I) hΛ).sharp = hΛ.sharpSection := by rfl

@[simp, grind =] theorem biderivation_ofAlternatingBiderivation
    {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hΛ : Λ.IsAlternatingBiderivation) :
    (ofAlternatingBiderivation (I := I) hΛ).biderivation = Λ := by
  ext f g x
  rw [biderivation_apply, ofAlternatingBiderivation_sharp, hΛ.sharpSection_apply,
    hΛ.sharpAt_mvfderiv, Derivation.mvfderiv_vectorField, hΛ.rightDerivation_apply]

@[simp, grind =] theorem ofAlternatingBiderivation_isAlternatingBiderivation
    (π : SmoothBivector I M) :
    ofAlternatingBiderivation π.isAlternatingBiderivation = π :=
  SmoothBivector.ext π.sharpSection_isAlternatingBiderivation

end BiderivationEquiv

end SmoothBivector

section AlternatingBiderivationSubmodule
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M]

/-- Submodule of alternating `ℝ`-biderivations inside `ℝ`-bilinear maps on `C^∞⟮I, M; ℝ⟯`. -/
def alternatingBiderivationSubmodule :
    Submodule ℝ (C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) where
  carrier := {Λ | Λ.IsAlternatingBiderivation}
  zero_mem' := LinearMap.isAlternatingBiderivation_zero
  add_mem' {Λ₁ Λ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq, LinearMap.isAlternatingBiderivation_iff] at h₁ h₂ ⊢
    refine ⟨fun f ↦ by simp [h₁.1 f, h₂.1 f], fun f g h ↦ ?_⟩
    simp only [LinearMap.add_apply, h₁.2 f g h, h₂.2 f g h]; ring
  smul_mem' c {Λ} hΛ := by
    rw [Set.mem_ofPred_eq, LinearMap.isAlternatingBiderivation_iff] at hΛ ⊢
    refine ⟨fun f ↦ by simp [hΛ.1 f], fun f g h ↦ ?_⟩
    simp only [LinearMap.smul_apply, hΛ.2 f g h, smul_add, smul_mul_assoc, mul_smul_comm]

@[simp, grind =] theorem mem_alternatingBiderivationSubmodule_iff
    {Λ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯} :
    Λ ∈ alternatingBiderivationSubmodule I M ↔ Λ.IsAlternatingBiderivation := by rfl

end AlternatingBiderivationSubmodule

section SmoothBivectorEquivAndWitness
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Canonical `ℝ`-linear isomorphism between `SmoothBivector I M` and the subtype of alternating
`ℝ`-biderivations on `C^∞⟮I, M; ℝ⟯`. -/
def smoothBivectorLinearEquiv :
    SmoothBivector I M ≃ₗ[ℝ] ↥(alternatingBiderivationSubmodule I M) where
  toFun π := ⟨π.biderivation, (mem_alternatingBiderivationSubmodule_iff I M).mpr
    π.isAlternatingBiderivation⟩
  map_add' π₁ π₂ := Subtype.ext (SmoothBivector.biderivation_add π₁ π₂)
  map_smul' c π := Subtype.ext (SmoothBivector.biderivation_smul c π)
  invFun Λ := SmoothBivector.ofAlternatingBiderivation
    ((mem_alternatingBiderivationSubmodule_iff I M).mp Λ.2)
  left_inv π := π.ofAlternatingBiderivation_isAlternatingBiderivation
  right_inv Λ := Subtype.ext (SmoothBivector.biderivation_ofAlternatingBiderivation
    ((mem_alternatingBiderivationSubmodule_iff I M).mp Λ.2))

@[simp, grind =] theorem smoothBivectorLinearEquiv_apply (π : SmoothBivector I M) :
    ((smoothBivectorLinearEquiv I M π : ↥(alternatingBiderivationSubmodule I M)) :
      C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯) = π.biderivation := by rfl

@[simp, grind =] theorem smoothBivectorLinearEquiv_symm_apply
    (Λ : ↥(alternatingBiderivationSubmodule I M)) :
    (smoothBivectorLinearEquiv I M).symm Λ =
      SmoothBivector.ofAlternatingBiderivation
        ((mem_alternatingBiderivationSubmodule_iff I M).mp Λ.2) := by rfl

/-- Explicit non-integrable smooth bivector `∂_{x₀} ∧ (∂_{x₁} + x₀ ∂_{x₂})` on
`EuclideanSpace ℝ (Fin 3)` whose Schouten–Nijenhuis self-bracket torsion is nonzero. -/
def nonPoissonSmoothBivector :
    SmoothBivector 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let D₀ := lineDerivation ℝ (b 0)
  let D₁ := lineDerivation ℝ (b 1) + b.smoothCoord 0 • lineDerivation ℝ (b 2)
  SmoothBivector.ofAlternatingBiderivation
    (LinearMap.isAlternatingBiderivation_wedgeBiderivation D₁ D₀)

theorem nonPoissonSmoothBivector_def :
    nonPoissonSmoothBivector =
      let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      SmoothBivector.ofAlternatingBiderivation
        (LinearMap.isAlternatingBiderivation_wedgeBiderivation
          (lineDerivation ℝ (b 1) + b.smoothCoord 0 • lineDerivation ℝ (b 2))
          (lineDerivation ℝ (b 0))) := by rfl

/-- Exact evaluation `[π, π]_{SN}(x₀, x₁, x₂)(p) = 2` for `nonPoissonSmoothBivector` on `ℝ³`. -/
theorem schoutenTorsion_nonPoissonSmoothBivector_apply (p : EuclideanSpace ℝ (Fin 3)) :
    nonPoissonSmoothBivector.schoutenTorsion
      ![(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 0,
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 1,
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 2] p = 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hb := b.lineDerivation_smoothCoord
  have hB : nonPoissonSmoothBivector.biderivation =
      LinearMap.wedgeBiderivation
        (lineDerivation ℝ (b 1) + b.smoothCoord 0 • lineDerivation ℝ (b 2))
        (lineDerivation ℝ (b 0)) := by
    rw [nonPoissonSmoothBivector_def]
    exact SmoothBivector.biderivation_ofAlternatingBiderivation _
  have h01 : nonPoissonSmoothBivector.biderivation (b.smoothCoord 0) (b.smoothCoord 1) = 1 := by
    rw [hB, LinearMap.wedgeBiderivation_apply]
    simp only [add_apply, smul_apply, hb, ↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, smul_eq_mul]
    ring
  have h12 : nonPoissonSmoothBivector.biderivation (b.smoothCoord 1) (b.smoothCoord 2) = 0 := by
    rw [hB, LinearMap.wedgeBiderivation_apply]
    simp only [add_apply, smul_apply, hb, ↓reduceIte, Fin.isValue, one_ne_zero,
      show (2 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 1 by decide, smul_eq_mul]
    ring
  have h20 : nonPoissonSmoothBivector.biderivation (b.smoothCoord 2) (b.smoothCoord 0) =
      -b.smoothCoord 0 := by
    rw [hB, LinearMap.wedgeBiderivation_apply]
    simp only [add_apply, smul_apply, hb, ↓reduceIte, Fin.isValue, Fin.zero_ne_one,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, smul_eq_mul]
    ring
  have h10 : nonPoissonSmoothBivector.biderivation (b.smoothCoord 1) (b.smoothCoord 0) = -1 := by
    rw [nonPoissonSmoothBivector.isAlternatingBiderivation.skew, h01]
  rw [SmoothBivector.schoutenTorsion_apply]
  dsimp [b] at h01 h12 h20 h10 ⊢
  simp only [h12, h20, h01, h10, map_zero, map_neg,
    nonPoissonSmoothBivector.isAlternatingBiderivation.apply_one_right,
    ContMDiffMap.coe_one, ContMDiffMap.coe_zero, Pi.one_apply, Pi.zero_apply,
    neg_neg, zero_add, add_zero, nsmul_eq_mul]
  norm_num

/-- The smooth bivector `nonPoissonSmoothBivector` on `ℝ³` has `schoutenTorsion ≠ 0`. -/
theorem schoutenTorsion_nonPoissonSmoothBivector_ne_zero :
    nonPoissonSmoothBivector.schoutenTorsion ≠ 0 := fun h0 ↦ by
  have hval := congr(($h0
    ![(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 0,
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 1,
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.smoothCoord 2]) 0)
  rw [schoutenTorsion_nonPoissonSmoothBivector_apply, zero_apply] at hval
  norm_num at hval

/-- The induced bracket of `nonPoissonSmoothBivector` on `ℝ³` is not a Poisson bracket. -/
theorem not_isPoissonBracket_nonPoissonSmoothBivector :
    ¬ nonPoissonSmoothBivector.biderivation.IsPoissonBracket := by
  rw [← nonPoissonSmoothBivector.schoutenTorsion_eq_zero_iff]
  exact schoutenTorsion_nonPoissonSmoothBivector_ne_zero

end SmoothBivectorEquivAndWitness

/-! ### 2. Canonical `PoissonManifold`, Morphisms, Products, and Symplectic Realization -/

section PoissonManifoldCarrier
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Canonical smooth Poisson manifold structure on a `C^∞` real manifold `M`: a smooth bivector
field `bivector` whose Schouten–Nijenhuis self-bracket torsion vanishes. -/
@[ext]
structure PoissonManifold where
  /-- Underlying smooth bivector field `π` on `M`. -/
  bivector : SmoothBivector I M
  /-- Integrability law `[π, π]_SN = 0`. -/
  schoutenTorsion_eq_zero : bivector.schoutenTorsion = 0

end PoissonManifoldCarrier

namespace PoissonManifold

section BasicAPI
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Trivial (zero) Poisson manifold structure on any smooth manifold `M`. -/
instance instZero : Zero (PoissonManifold I M) :=
  ⟨⟨0, SmoothBivector.schoutenTorsion_zero⟩⟩

@[simp, grind =] theorem zero_bivector : (0 : PoissonManifold I M).bivector = 0 := by rfl

/-- Underlying `ℝ`-bilinear Poisson bracket `{f, g}_P` on `C^∞⟮I, M; ℝ⟯`. -/
def bracket (P : PoissonManifold I M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  P.bivector.biderivation

theorem bracket_def (P : PoissonManifold I M) : P.bracket = P.bivector.biderivation := by rfl

@[simp, grind =] theorem bracket_apply (P : PoissonManifold I M) (f g : C^∞⟮I, M; ℝ⟯) (x : M) :
    P.bracket f g x = mvfderiv I g x (P.bivector.sharp x (mvfderiv I f x)) :=
  P.bivector.biderivation_apply f g x

@[simp, grind =] theorem zero_bracket : (0 : PoissonManifold I M).bracket = 0 := by
  rw [bracket_def, zero_bivector, SmoothBivector.biderivation_zero]

/-- The bracket `P.bracket` of any `PoissonManifold` is an algebraic Poisson bracket on
`C^∞⟮I, M; ℝ⟯`. -/
theorem isPoissonBracket (P : PoissonManifold I M) : P.bracket.IsPoissonBracket :=
  (P.bivector.schoutenTorsion_eq_zero_iff).mp P.schoutenTorsion_eq_zero

/-- Underlying algebraic `ℝ`-bilinear bivector form `(α, β) ↦ β(π♯_x α)` on `T^*_x M`. -/
def bivectorBilinAt (P : PoissonManifold I M) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x →L[ℝ] ℝ) where
  toFun α :=
    { toFun β := β (P.bivector.sharp x α)
      map_add' _ _ := by simp
      map_smul' _ _ := by simp }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul]

@[simp, grind =] theorem bivectorBilinAt_apply (P : PoissonManifold I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    P.bivectorBilinAt x α β = β (P.bivector.sharp x α) := by rfl

theorem isAlt_bivectorBilinAt (P : PoissonManifold I M) (x : M) :
    (P.bivectorBilinAt x).IsAlt :=
  fun α ↦ P.bivector.apply_sharp_self x α

end BasicAPI

section Morphisms
variable {E H M E' H' N E'' H'' K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {L : ModelWithCorners ℝ E'' H''} [TopologicalSpace K] [ChartedSpace H'' K] [IsManifold L ∞ K]

/-- A smooth morphism `φ : (M, P) → (N, Q)` between Poisson manifolds, pulling back the Poisson
bracket of `Q` to that of `P`. -/
@[ext]
structure Hom (P : PoissonManifold I M) (Q : PoissonManifold J N) where
  /-- Underlying `C^∞` map `M → N`. -/
  toContMDiffMap : C^∞⟮I, M; J, N⟯
  /-- Pullback compatibility `{f ∘ φ, g ∘ φ}_P = {f, g}_Q ∘ φ`. -/
  isPoissonSmoothMap : LinearMap.IsPoissonSmoothMap Q.bracket P.bracket toContMDiffMap

namespace Hom

/-- Coercion of a Poisson manifold morphism to a function `M → N`. -/
instance instFunLike {P : PoissonManifold I M} {Q : PoissonManifold J N} :
    FunLike (P.Hom Q) M N where
  coe φ := φ.toContMDiffMap
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

@[simp, grind =] theorem coe_toContMDiffMap {P : PoissonManifold I M} {Q : PoissonManifold J N}
    (φ : P.Hom Q) : (φ.toContMDiffMap : M → N) = φ := by rfl

/-- Bracket pullback identity `P.bracket (f.comp φ) (g.comp φ) = (Q.bracket f g).comp φ`. -/
theorem map_bracket {P : PoissonManifold I M} {Q : PoissonManifold J N} (φ : P.Hom Q)
    (f g : C^∞⟮J, N; ℝ⟯) :
    P.bracket (f.comp φ.toContMDiffMap) (g.comp φ.toContMDiffMap) =
      (Q.bracket f g).comp φ.toContMDiffMap :=
  (LinearMap.isPoissonSmoothMap_iff Q.bracket P.bracket φ.toContMDiffMap).mp
    φ.isPoissonSmoothMap f g

/-- Identity morphism on a Poisson manifold `P`. -/
def id (P : PoissonManifold I M) : P.Hom P where
  toContMDiffMap := ContMDiffMap.id
  isPoissonSmoothMap := LinearMap.isPoissonSmoothMap_id P.bracket

@[simp, grind =] theorem toContMDiffMap_id (P : PoissonManifold I M) :
    (Hom.id P).toContMDiffMap = ContMDiffMap.id := by rfl

@[simp, grind =] theorem coe_id (P : PoissonManifold I M) :
    (Hom.id P : M → M) = _root_.id := by rfl

/-- Composition `ψ.comp φ : P.Hom R` of Poisson manifold morphisms `φ : P.Hom Q` and
`ψ : Q.Hom R`. -/
def comp {P : PoissonManifold I M} {Q : PoissonManifold J N} {R : PoissonManifold L K}
    (ψ : Q.Hom R) (φ : P.Hom Q) : P.Hom R where
  toContMDiffMap := ψ.toContMDiffMap.comp φ.toContMDiffMap
  isPoissonSmoothMap := LinearMap.IsPoissonSmoothMap.comp ψ.isPoissonSmoothMap φ.isPoissonSmoothMap

@[simp, grind =] theorem toContMDiffMap_comp {P : PoissonManifold I M} {Q : PoissonManifold J N}
    {R : PoissonManifold L K} (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ).toContMDiffMap = ψ.toContMDiffMap.comp φ.toContMDiffMap := by rfl

@[simp, grind =] theorem coe_comp {P : PoissonManifold I M} {Q : PoissonManifold J N}
    {R : PoissonManifold L K} (ψ : Q.Hom R) (φ : P.Hom Q) :
    (ψ.comp φ : M → K) = ψ ∘ φ := by rfl

end Hom

end Morphisms

section FiniteDimAPI
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Constructor building a `PoissonManifold I M` from an algebraic Poisson bracket `B` on
`C^∞⟮I, M; ℝ⟯`. -/
def ofPoissonBracket {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) : PoissonManifold I M where
  bivector := SmoothBivector.ofAlternatingBiderivation hB.isAlternatingBiderivation
  schoutenTorsion_eq_zero := by
    rw [SmoothBivector.schoutenTorsion_eq_zero_iff,
      SmoothBivector.biderivation_ofAlternatingBiderivation]
    exact hB

@[simp, grind =] theorem bivector_ofPoissonBracket
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯} (hB : B.IsPoissonBracket) :
    (ofPoissonBracket (I := I) hB).bivector =
      SmoothBivector.ofAlternatingBiderivation hB.isAlternatingBiderivation := by rfl

@[simp, grind =] theorem bracket_ofPoissonBracket
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯} (hB : B.IsPoissonBracket) :
    (ofPoissonBracket (I := I) hB).bracket = B :=
  SmoothBivector.biderivation_ofAlternatingBiderivation hB.isAlternatingBiderivation

@[simp, grind =] theorem ofPoissonBracket_isPoissonBracket (P : PoissonManifold I M) :
    ofPoissonBracket P.isPoissonBracket = P :=
  PoissonManifold.ext P.bivector.ofAlternatingBiderivation_isAlternatingBiderivation

@[simp, grind =] theorem sharpAt_isPoissonBracket (P : PoissonManifold I M) (x : M) :
    P.isPoissonBracket.sharpAt x = P.bivector.sharp x := by
  symm
  refine P.isPoissonBracket.eq_sharpAt_of_mvfderiv x (P.bivector.sharp x) fun f ↦ ?_
  apply tangentToPointDerivation_injective x
  ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    P.isPoissonBracket.mvfderiv_hamiltonianVectorField, P.bracket_apply]

@[simp, grind =] theorem sharpSection_isPoissonBracket (P : PoissonManifold I M) :
    P.isPoissonBracket.sharpSection = P.bivector.sharp := by
  ext x α
  rw [P.isPoissonBracket.sharpSection_apply, sharpAt_isPoissonBracket]

theorem sharp_mem_characteristicDist (P : PoissonManifold I M) (x : M)
    (α : TangentSpace I x →L[ℝ] ℝ) :
    P.bivector.sharp x α ∈ P.isPoissonBracket.characteristicDist x := by
  rw [P.isPoissonBracket.mem_characteristicDist_iff]
  exact ⟨α, DFunLike.congr_fun (P.sharpAt_isPoissonBracket x) α⟩

@[grind =] theorem characteristicDist_ofPoissonBracket
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (x : M) :
    (ofPoissonBracket (I := I) hB).isPoissonBracket.characteristicDist x =
      hB.characteristicDist x := by
  have h1 : ∀ {B₁ B₂ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
      (h₁ : B₁.IsPoissonBracket) (h₂ : B₂.IsPoissonBracket), B₁ = B₂ →
      h₁.characteristicDist x = h₂.characteristicDist x := by
    rintro B₁ B₂ h₁ h₂ rfl; rfl
  exact h1 _ _ (bracket_ofPoissonBracket hB)

@[grind =] theorem poissonCenter_ofPoissonBracket
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) :
    (ofPoissonBracket (I := I) hB).isPoissonBracket.poissonCenter = hB.poissonCenter := by
  have h1 : ∀ {B₁ B₂ : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
      (h₁ : B₁.IsPoissonBracket) (h₂ : B₂.IsPoissonBracket), B₁ = B₂ →
      h₁.poissonCenter = h₂.poissonCenter := by
    rintro B₁ B₂ h₁ h₂ rfl; rfl
  exact h1 _ _ (bracket_ofPoissonBracket hB)

/-- Hamiltonian vector field operator `f ↦ X_f` on a Poisson manifold `P`. -/
def hamiltonianVectorField (P : PoissonManifold I M) :
    C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  P.isPoissonBracket.hamiltonianVectorField

theorem hamiltonianVectorField_def (P : PoissonManifold I M) :
    P.hamiltonianVectorField = P.isPoissonBracket.hamiltonianVectorField := by rfl

@[simp, grind =] theorem hamiltonianVectorField_apply (P : PoissonManifold I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    P.hamiltonianVectorField f x = P.bivector.sharp x (mvfderiv I f x) := by
  rw [hamiltonianVectorField_def, ← P.isPoissonBracket.sharpAt_mvfderiv, sharpAt_isPoissonBracket]

@[simp, grind =] theorem hamiltonianVectorField_ofPoissonBracket
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) :
    (ofPoissonBracket (I := I) hB).hamiltonianVectorField = hB.hamiltonianVectorField := by
  ext f x
  apply tangentToPointDerivation_injective x
  ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply,
    hB.mvfderiv_hamiltonianVectorField, hamiltonianVectorField_apply, ← bracket_apply,
    bracket_ofPoissonBracket]

/-- Cotangent Lie algebroid `T^*_π M` of a Poisson manifold `P`. -/
def cotangentLieAlgebroid (P : PoissonManifold I M) :
    LieAlgebroid I (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) :=
  P.isPoissonBracket.cotangentLieAlgebroid

theorem cotangentLieAlgebroid_def (P : PoissonManifold I M) :
    P.cotangentLieAlgebroid = P.isPoissonBracket.cotangentLieAlgebroid := by rfl

@[simp, grind =] theorem cotangentLieAlgebroid_anchor (P : PoissonManifold I M) :
    P.cotangentLieAlgebroid.anchor = P.bivector.sharp :=
  P.isPoissonBracket.cotangentLieAlgebroid_anchor.trans P.sharpSection_isPoissonBracket

@[simp, grind =] theorem cotangentLieAlgebroid_bracket_degreeOneEquiv (P : PoissonManifold I M)
    (α β : SmoothForm I M ℝ 1) :
    P.cotangentLieAlgebroid.bracket (SmoothForm.degreeOneEquiv α) (SmoothForm.degreeOneEquiv β) =
      SmoothForm.degreeOneEquiv (P.isPoissonBracket.oneFormKoszulBracket α β) :=
  P.isPoissonBracket.cotangentLieAlgebroid_bracket_degreeOneEquiv α β

@[simp, grind =] theorem oneFormField_isPoissonBracket (P : PoissonManifold I M) :
    P.isPoissonBracket.oneFormField = P.bivector.vectorFieldOfOneForm := by
  ext α x
  rw [P.isPoissonBracket.oneFormField_apply, P.bivector.vectorFieldOfOneForm_apply,
    sharpAt_isPoissonBracket]

@[simp, grind =] theorem oneFormKoszulBracket_isPoissonBracket (P : PoissonManifold I M) :
    P.isPoissonBracket.oneFormKoszulBracket = P.bivector.koszulBracket := by
  ext α β : 2
  apply Subtype.ext
  have h1 := P.isPoissonBracket.oneFormKoszulBracket_eq_mlieDerivForm_sub_interior α β
  rw [oneFormField_isPoissonBracket] at h1
  have h2 : (P.bivector.koszulBracket α β).1 =
      mlieDerivForm (P.bivector.vectorFieldOfOneForm α) β.1 -
        (mextDeriv α.1).interior (P.bivector.vectorFieldOfOneForm β) := by
    rw [P.bivector.koszulBracket_def, Submodule.coe_sub, SmoothForm.coe_lieDeriv,
      SmoothForm.coe_interior, mextDerivₗ_apply]
  exact h1.trans h2.symm

/-- Symplectic Poisson manifold constructor associated to a smooth symplectic two-form `σ`. -/
def ofSymplectic (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) : PoissonManifold I M :=
  ofPoissonBracket (σ.isPoissonBracket_symplecticPoissonBracket hσ.isClosed hσ.isNondegenerate)

theorem ofSymplectic_def (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    ofSymplectic σ hσ =
      ofPoissonBracket
        (σ.isPoissonBracket_symplecticPoissonBracket hσ.isClosed hσ.isNondegenerate) := by rfl

@[simp, grind =] theorem bracket_ofSymplectic (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) :
    (ofSymplectic σ hσ).bracket = σ.symplecticPoissonBracket hσ.isNondegenerate :=
  bracket_ofPoissonBracket _

/-- At every point `x : M`, the characteristic distribution of a symplectic Poisson manifold
`(M, σ)` equals the full tangent space `TangentSpace I x`. -/
theorem characteristicDist_ofSymplectic (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic) (x : M) :
    (ofSymplectic σ hσ).isPoissonBracket.characteristicDist x = ⊤ := by
  rw [ofSymplectic_def, characteristicDist_ofPoissonBracket, eq_top_iff]
  intro v _
  obtain ⟨f, -, hdf⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (-σ.flat x v)
  rw [(σ.isPoissonBracket_symplecticPoissonBracket hσ.isClosed
    hσ.isNondegenerate).mem_characteristicDist_iff_exists_hamiltonianVectorField]
  refine ⟨f, ?_⟩
  rw [σ.hamiltonianVectorField_symplecticPoissonBracket hσ.isClosed hσ.isNondegenerate f x]
  apply (hσ.isNondegenerate.isInvertible_flat x).injective
  rw [map_neg, hσ.isNondegenerate.flat_hamiltonianVectorField, hdf, neg_neg]

end FiniteDimAPI

section FiniteDimMorphisms
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [BoundarylessManifold J N]

/-- Pointwise sharp-map criterion for a smooth map `φ : M → N` to be a Poisson morphism. -/
theorem isPoissonSmoothMap_iff_sharp {P : PoissonManifold I M} {Q : PoissonManifold J N}
    (φ : C^∞⟮I, M; J, N⟯) :
    LinearMap.IsPoissonSmoothMap Q.bracket P.bracket φ ↔
      ∀ (x : M) (α : TangentSpace J (φ x) →L[ℝ] ℝ),
        mfderiv I J φ x (P.bivector.sharp x (α.comp (mfderiv I J φ x))) =
          Q.bivector.sharp (φ x) α := by
  rw [Q.isPoissonBracket.isPoissonSmoothMap_iff_sharpAt P.isPoissonBracket φ]
  simp only [sharpAt_isPoissonBracket]

/-- Hamiltonian-vector-field criterion for a smooth map `φ : M → N` to be a Poisson morphism. -/
theorem isPoissonSmoothMap_iff_hamiltonianVectorField {P : PoissonManifold I M}
    {Q : PoissonManifold J N} (φ : C^∞⟮I, M; J, N⟯) :
    LinearMap.IsPoissonSmoothMap Q.bracket P.bracket φ ↔
      ∀ (f : C^∞⟮J, N; ℝ⟯) (x : M),
        mfderiv I J φ x (P.hamiltonianVectorField (f.comp φ) x) =
          Q.hamiltonianVectorField f (φ x) := by
  rw [Q.isPoissonBracket.isPoissonSmoothMap_iff_mfderiv_hamiltonianVectorField
    P.isPoissonBracket φ, P.hamiltonianVectorField_def, Q.hamiltonianVectorField_def]

end FiniteDimMorphisms

end PoissonManifold

section BracketEquivAndProduct

/-- Canonical bijection between `PoissonManifold I M` and algebraic Poisson brackets on
`C^∞⟮I, M; ℝ⟯` over a Hausdorff finite-dimensional boundaryless manifold. -/
def poissonManifoldEquivBracket {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M] :
    PoissonManifold I M ≃
      {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ // B.IsPoissonBracket} where
  toFun P := ⟨P.bracket, P.isPoissonBracket⟩
  invFun B := PoissonManifold.ofPoissonBracket B.2
  left_inv P := P.ofPoissonBracket_isPoissonBracket
  right_inv B := Subtype.ext (PoissonManifold.bracket_ofPoissonBracket B.2)

@[simp, grind =] theorem poissonManifoldEquivBracket_apply {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] (P : PoissonManifold I M) :
    (poissonManifoldEquivBracket I M P).1 = P.bracket := by rfl

@[simp, grind =] theorem poissonManifoldEquivBracket_symm_apply {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
    (B : {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ // B.IsPoissonBracket}) :
    (poissonManifoldEquivBracket I M).symm B = PoissonManifold.ofPoissonBracket B.2 := by rfl

section ProductBivector
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

private def prodSharpAt (π₁ : SmoothBivector I M) (π₂ : SmoothBivector J N) (p : M × N) :
    (TangentSpace (I.prod J) p →L[ℝ] ℝ) →L[ℝ] TangentSpace (I.prod J) p :=
  let e := Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  let ι₁ : TangentSpace I p.1 →L[ℝ] TangentSpace (I.prod J) p :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  let ι₂ : TangentSpace J p.2 →L[ℝ] TangentSpace (I.prod J) p :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  e.symm.toContinuousLinearMap.comp
    (((π₁.sharp p.1).comp (ι₁.precomp ℝ)).prod
      ((π₂.sharp p.2).comp (ι₂.precomp ℝ)))

private theorem prodSharpAt_apply (π₁ : SmoothBivector I M) (π₂ : SmoothBivector J N) (p : M × N)
    (α : TangentSpace (I.prod J) p →L[ℝ] ℝ) :
    prodSharpAt π₁ π₂ p α =
      (Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm
        (π₁.sharp p.1 (α.comp ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ _ _))),
         π₂.sharp p.2 (α.comp ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ _ _)))) := by rfl

open Bundle in
private theorem contMDiff_prodSharpAt (π₁ : SmoothBivector I M) (π₂ : SmoothBivector J N) :
    ContMDiff (I.prod J)
      ((I.prod J).prod 𝓘(ℝ, ((E × E') →L[ℝ] ℝ) →L[ℝ] (E × E'))) ∞
      (fun p : M × N ↦ TotalSpace.mk' (((E × E') →L[ℝ] ℝ) →L[ℝ] (E × E'))
        (E := fun q : M × N ↦
          (TangentSpace (I.prod J) q →L[ℝ] ℝ) →L[ℝ] TangentSpace (I.prod J) q)
        p (prodSharpAt π₁ π₂ p)) := by
  intro p₀
  rw [contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_id, ?_⟩
  have h₁ := (contMDiffAt_hom_bundle _).mp (π₁.sharp.contMDiff p₀.1) |>.2
  have h₂ := (contMDiffAt_hom_bundle _).mp (π₂.sharp.contMDiff p₀.2) |>.2
  let pre₁ : ((E × E') →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.inl ℝ E E').precomp ℝ
  let pre₂ : ((E × E') →L[ℝ] ℝ) →L[ℝ] (E' →L[ℝ] ℝ) :=
    (ContinuousLinearMap.inr ℝ E E').precomp ℝ
  let lift₁ : ((E →L[ℝ] ℝ) →L[ℝ] E) →L[ℝ] (((E × E') →L[ℝ] ℝ) →L[ℝ] (E × E')) :=
    ((ContinuousLinearMap.compL ℝ ((E × E') →L[ℝ] ℝ) E (E × E')
      (ContinuousLinearMap.inl ℝ E E')).comp (pre₁.precomp E))
  let lift₂ : ((E' →L[ℝ] ℝ) →L[ℝ] E') →L[ℝ] (((E × E') →L[ℝ] ℝ) →L[ℝ] (E × E')) :=
    ((ContinuousLinearMap.compL ℝ ((E × E') →L[ℝ] ℝ) E' (E × E')
      (ContinuousLinearMap.inr ℝ E E')).comp (pre₂.precomp E'))
  let combine : (((E →L[ℝ] ℝ) →L[ℝ] E) × ((E' →L[ℝ] ℝ) →L[ℝ] E')) →L[ℝ]
      (((E × E') →L[ℝ] ℝ) →L[ℝ] (E × E')) :=
    lift₁.comp (ContinuousLinearMap.fst ℝ _ _) + lift₂.comp (ContinuousLinearMap.snd ℝ _ _)
  have hsmooth : CMDiffAt ∞ (fun p : M × N ↦ combine
      (ContinuousLinearMap.inCoordinates (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ)
        E (TangentSpace I) p₀.1 p.1 p₀.1 p.1 (π₁.sharp p.1),
       ContinuousLinearMap.inCoordinates (E' →L[ℝ] ℝ) (fun y ↦ TangentSpace J y →L[ℝ] ℝ)
        E' (TangentSpace J) p₀.2 p.2 p₀.2 p.2 (π₂.sharp p.2))) p₀ :=
    combine.contMDiff.contMDiffAt.comp p₀
      ((h₁.comp p₀ contMDiffAt_fst).prodMk_space (h₂.comp p₀ contMDiffAt_snd))
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ModelProd H H') p₀).open_source.mem_nhds
    (mem_chart_source (ModelProd H H') p₀)] with q hq
  have hq₁ : q.1 ∈ (chartAt H p₀.1).source :=
    ((mem_prod.mp (by simpa [prodChartedSpace_chartAt] using hq)).1)
  have hq₂ : q.2 ∈ (chartAt H' p₀.2).source :=
    ((mem_prod.mp (by simpa [prodChartedSpace_chartAt] using hq)).2)
  have hmem : q ∈ (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀).baseSet := by
    simpa using hq
  have hmem₁ : q.1 ∈ (trivializationAt E (TangentSpace I) p₀.1).baseSet := by simpa using hq₁
  have hmem₂ : q.2 ∈ (trivializationAt E' (TangentSpace J) p₀.2).baseSet := by simpa using hq₂
  have hdual_prod (ψ : (E × E') →L[ℝ] ℝ) :
      (trivializationAt ((E × E') →L[ℝ] ℝ) (fun b ↦ TangentSpace (I.prod J) b →L[ℝ] ℝ) p₀).symmL
        ℝ q ψ = ψ.comp ((trivializationAt (E × E') (TangentSpace (I.prod J)) p₀
          ).continuousLinearMapAt ℝ q) := by
    have hmem' : q ∈ (trivializationAt ((E × E') →L[ℝ] ℝ)
        (fun b ↦ TangentSpace (I.prod J) b →L[ℝ] ℝ) p₀).baseSet := by
      simpa [hom_trivializationAt_baseSet, Trivial.eq_trivialization] using hmem
    ext w; rw [Trivialization.symmL_apply _ hmem']
    conv_lhs =>
      rw [← (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀
        ).symmL_continuousLinearMapAt (R := ℝ) hmem w, Trivialization.symmL_apply _ hmem]
    exact dual_trivializationAt_symm_apply (TangentSpace (I.prod J)) p₀ hmem ψ _
  have hdual₁ (ψ : E →L[ℝ] ℝ) :
      (trivializationAt (E →L[ℝ] ℝ) (fun x ↦ TangentSpace I x →L[ℝ] ℝ) p₀.1).symmL ℝ q.1 ψ =
        ψ.comp ((trivializationAt E (TangentSpace I) p₀.1).continuousLinearMapAt ℝ q.1) := by
    have hmem₁' : q.1 ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun x ↦ TangentSpace I x →L[ℝ] ℝ) p₀.1).baseSet := by
      simpa [hom_trivializationAt_baseSet, Trivial.eq_trivialization] using hmem₁
    ext w; rw [Trivialization.symmL_apply _ hmem₁']
    conv_lhs =>
      rw [← (trivializationAt E (TangentSpace I) p₀.1).symmL_continuousLinearMapAt
        (R := ℝ) hmem₁ w, Trivialization.symmL_apply _ hmem₁]
    exact dual_trivializationAt_symm_apply (TangentSpace I) p₀.1 hmem₁ ψ _
  have hdual₂ (ψ : E' →L[ℝ] ℝ) :
      (trivializationAt (E' →L[ℝ] ℝ) (fun y ↦ TangentSpace J y →L[ℝ] ℝ) p₀.2).symmL ℝ q.2 ψ =
        ψ.comp ((trivializationAt E' (TangentSpace J) p₀.2).continuousLinearMapAt ℝ q.2) := by
    have hmem₂' : q.2 ∈ (trivializationAt (E' →L[ℝ] ℝ)
        (fun y ↦ TangentSpace J y →L[ℝ] ℝ) p₀.2).baseSet := by
      simpa [hom_trivializationAt_baseSet, Trivial.eq_trivialization] using hmem₂
    ext w; rw [Trivialization.symmL_apply _ hmem₂']
    conv_lhs =>
      rw [← (trivializationAt E' (TangentSpace J) p₀.2).symmL_continuousLinearMapAt
        (R := ℝ) hmem₂ w, Trivialization.symmL_apply _ hmem₂]
    exact dual_trivializationAt_symm_apply (TangentSpace J) p₀.2 hmem₂ ψ _
  ext φ : 1
  have hsymm (v : E × E') :
      (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀).symmL ℝ q v =
        (Manifold.tangentSpaceProdEquiv q).symm
          ((trivializationAt E (TangentSpace I) p₀.1).symmL ℝ q.1 v.1,
           (trivializationAt E' (TangentSpace J) p₀.2).symmL ℝ q.2 v.2) :=
    (Manifold.tangentSpaceProdEquiv q).injective
      ((Manifold.tangentSpaceProdEquiv_symmL_trivializationAt hq v).trans
        ((Manifold.tangentSpaceProdEquiv q).apply_symm_apply _).symm)
  have hclm (u₁ : TangentSpace I q.1) (u₂ : TangentSpace J q.2) :
      (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀).continuousLinearMapAt ℝ q
        ((Manifold.tangentSpaceProdEquiv q).symm (u₁, u₂)) =
      ((trivializationAt E (TangentSpace I) p₀.1).continuousLinearMapAt ℝ q.1 u₁,
       (trivializationAt E' (TangentSpace J) p₀.2).continuousLinearMapAt ℝ q.2 u₂) := by
    have hstep := hsymm
      ((trivializationAt E (TangentSpace I) p₀.1).continuousLinearMapAt ℝ q.1 u₁,
       (trivializationAt E' (TangentSpace J) p₀.2).continuousLinearMapAt ℝ q.2 u₂)
    rw [(trivializationAt E (TangentSpace I) p₀.1).symmL_continuousLinearMapAt hmem₁,
      (trivializationAt E' (TangentSpace J) p₀.2).symmL_continuousLinearMapAt hmem₂] at hstep
    rw [← hstep,
      (trivializationAt (E × E') (TangentSpace (I.prod J)) p₀).continuousLinearMapAt_symmL hmem]
  simp only [ContinuousLinearMap.inCoordinates, combine, lift₁, lift₂, pre₁, pre₂, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
  rw [hdual_prod φ, hdual₁ _, hdual₂ _, prodSharpAt_apply]
  have hφ₁ : (φ.comp ((trivializationAt (E × E') (TangentSpace (I.prod J)) p₀
        ).continuousLinearMapAt ℝ q)).comp
      ((Manifold.tangentSpaceProdEquiv q).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ _ _)) =
      (φ.comp (ContinuousLinearMap.inl ℝ E E')).comp
        ((trivializationAt E (TangentSpace I) p₀.1).continuousLinearMapAt ℝ q.1) := by
    ext u₁; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.inl_apply, hclm u₁ 0, map_zero]
  have hφ₂ : (φ.comp ((trivializationAt (E × E') (TangentSpace (I.prod J)) p₀
        ).continuousLinearMapAt ℝ q)).comp
      ((Manifold.tangentSpaceProdEquiv q).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ _ _)) =
      (φ.comp (ContinuousLinearMap.inr ℝ E E')).comp
        ((trivializationAt E' (TangentSpace J) p₀.2).continuousLinearMapAt ℝ q.2) := by
    ext u₂; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.inr_apply, hclm 0 u₂, map_zero]
  rw [hφ₁, hφ₂, hclm]; ext <;> simp

/-- Direct-sum smooth bivector field `π₁.prod π₂` on the product manifold `M × N`. -/
def SmoothBivector.prod (π₁ : SmoothBivector I M) (π₂ : SmoothBivector J N) :
    SmoothBivector (I.prod J) (M × N) where
  sharp := ⟨prodSharpAt π₁ π₂, contMDiff_prodSharpAt π₁ π₂⟩
  sharp_skew p α β := by
    let e := Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
    let ι₁ : TangentSpace I p.1 →L[ℝ] TangentSpace (I.prod J) p :=
      e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
    let ι₂ : TangentSpace J p.2 →L[ℝ] TangentSpace (I.prod J) p :=
      e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
    have hsplit (γ : TangentSpace (I.prod J) p →L[ℝ] ℝ) (u₁ : TangentSpace I p.1)
        (u₂ : TangentSpace J p.2) :
        γ (e.symm (u₁, u₂)) = (γ.comp ι₁) u₁ + (γ.comp ι₂) u₂ := by
      have heq : (u₁, u₂) = (u₁, 0) + (0, u₂) := by ext <;> simp
      rw [heq, map_add, map_add]; rfl
    change β (prodSharpAt π₁ π₂ p α) = -α (prodSharpAt π₁ π₂ p β)
    rw [prodSharpAt_apply, prodSharpAt_apply, hsplit β, hsplit α, π₁.sharp_skew, π₂.sharp_skew]
    ring

@[simp, grind =] theorem SmoothBivector.prod_sharp_apply (π₁ : SmoothBivector I M)
    (π₂ : SmoothBivector J N) (p : M × N) (α : TangentSpace (I.prod J) p →L[ℝ] ℝ) :
    (π₁.prod π₂).sharp p α =
      (Manifold.tangentSpaceProdEquiv (I := I) (J := J) p).symm
        (π₁.sharp p.1 (α.comp ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ _ _))),
         π₂.sharp p.2 (α.comp ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ _ _)))) :=
  prodSharpAt_apply π₁ π₂ p α

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private lemma mfderiv_fst_symm (p : M × N) (v : TangentSpace I p.1 × TangentSpace J p.2) :
    mfderiv (I.prod J) I Prod.fst p ((Manifold.tangentSpaceProdEquiv p).symm v) = v.1 := by
  simp [mfderiv_fst, Manifold.tangentSpaceProdEquiv_symm_apply]; rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private lemma mfderiv_snd_symm (p : M × N) (v : TangentSpace I p.1 × TangentSpace J p.2) :
    mfderiv (I.prod J) J Prod.snd p ((Manifold.tangentSpaceProdEquiv p).symm v) = v.2 := by
  simp [mfderiv_snd, Manifold.tangentSpaceProdEquiv_symm_apply]; rfl

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private lemma mvfderiv_fst_comp_inl (p : M × N) (α : TangentSpace I p.1 →L[ℝ] ℝ) :
    (α.comp (mfderiv (I.prod J) I Prod.fst p)).comp
      ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ _ _)) = α := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.inl_apply, mfderiv_fst_symm]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private lemma mvfderiv_fst_comp_inr (p : M × N) (α : TangentSpace I p.1 →L[ℝ] ℝ) :
    (α.comp (mfderiv (I.prod J) I Prod.fst p)).comp
      ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ _ _)) = 0 := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.inr_apply, zero_apply, mfderiv_fst_symm, map_zero]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private lemma mvfderiv_snd_comp_inl (p : M × N) (β : TangentSpace J p.2 →L[ℝ] ℝ) :
    (β.comp (mfderiv (I.prod J) J Prod.snd p)).comp
      ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ _ _)) = 0 := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.inl_apply, zero_apply, mfderiv_snd_symm, map_zero]

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
private lemma mvfderiv_snd_comp_inr (p : M × N) (β : TangentSpace J p.2 →L[ℝ] ℝ) :
    (β.comp (mfderiv (I.prod J) J Prod.snd p)).comp
      ((Manifold.tangentSpaceProdEquiv p).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ _ _)) = β := by
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.inr_apply, mfderiv_snd_symm]

private theorem prod_biderivation_fst_fst (π₁ : SmoothBivector I M) (π₂ : SmoothBivector J N)
    (f g : C^∞⟮I, M; ℝ⟯) :
    (π₁.prod π₂).biderivation (f.comp (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯))
      (g.comp (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯)) =
      (π₁.biderivation f g).comp (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯) := by
  ext p; let fstMap : C^∞⟮I.prod J, M × N; I, M⟯ := ContMDiffMap.fst
  have hfst : fstMap p = p.1 := rfl
  have hd (h : C^∞⟮I, M; ℝ⟯) : mvfderiv (I.prod J) (h.comp fstMap) p =
      (mvfderiv I h p.1).comp (mfderiv (I.prod J) I Prod.fst p) :=
    mvfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp))
      (fstMap.contMDiff.mdifferentiableAt (by simp))
  rw [ContMDiffMap.comp_apply, hfst, SmoothBivector.biderivation_apply,
    SmoothBivector.biderivation_apply, hd f, hd g, SmoothBivector.prod_sharp_apply,
    mvfderiv_fst_comp_inl, mvfderiv_fst_comp_inr, map_zero, ContinuousLinearMap.comp_apply,
    mfderiv_fst_symm]

private theorem prod_biderivation_snd_snd (π₁ : SmoothBivector I M) (π₂ : SmoothBivector J N)
    (f g : C^∞⟮J, N; ℝ⟯) :
    (π₁.prod π₂).biderivation (f.comp (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯))
      (g.comp (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯)) =
      (π₂.biderivation f g).comp (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯) := by
  ext p; let sndMap : C^∞⟮I.prod J, M × N; J, N⟯ := ContMDiffMap.snd
  have hsnd : sndMap p = p.2 := rfl
  have hd (h : C^∞⟮J, N; ℝ⟯) : mvfderiv (I.prod J) (h.comp sndMap) p =
      (mvfderiv J h p.2).comp (mfderiv (I.prod J) J Prod.snd p) :=
    mvfderiv_comp p (h.contMDiff.mdifferentiableAt (by simp))
      (sndMap.contMDiff.mdifferentiableAt (by simp))
  rw [ContMDiffMap.comp_apply, hsnd, SmoothBivector.biderivation_apply,
    SmoothBivector.biderivation_apply, hd f, hd g, SmoothBivector.prod_sharp_apply,
    mvfderiv_snd_comp_inl, mvfderiv_snd_comp_inr, map_zero, ContinuousLinearMap.comp_apply,
    mfderiv_snd_symm]

private theorem prod_biderivation_fst_snd (π₁ : SmoothBivector I M) (π₂ : SmoothBivector J N)
    (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯) :
    (π₁.prod π₂).biderivation (f.comp (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯))
      (g.comp (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯)) = 0 := by
  ext p; let fstMap : C^∞⟮I.prod J, M × N; I, M⟯ := ContMDiffMap.fst
  let sndMap : C^∞⟮I.prod J, M × N; J, N⟯ := ContMDiffMap.snd
  have hf : mvfderiv (I.prod J) (f.comp fstMap) p =
      (mvfderiv I f p.1).comp (mfderiv (I.prod J) I Prod.fst p) :=
    mvfderiv_comp p (f.contMDiff.mdifferentiableAt (by simp))
      (fstMap.contMDiff.mdifferentiableAt (by simp))
  have hg : mvfderiv (I.prod J) (g.comp sndMap) p =
      (mvfderiv J g p.2).comp (mfderiv (I.prod J) J Prod.snd p) :=
    mvfderiv_comp p (g.contMDiff.mdifferentiableAt (by simp))
      (sndMap.contMDiff.mdifferentiableAt (by simp))
  rw [ContMDiffMap.coe_zero, Pi.zero_apply, SmoothBivector.biderivation_apply, hf, hg,
    SmoothBivector.prod_sharp_apply, mvfderiv_fst_comp_inr, map_zero,
    ContinuousLinearMap.comp_apply, mfderiv_snd_symm, map_zero]

section ProductPoisson
variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
  [FiniteDimensional ℝ E'] [T2Space N] [BoundarylessManifold J N]

omit [BoundarylessManifold I M] [BoundarylessManifold J N] in
private lemma exists_sum_fst_snd_mvfderiv_eq (p : M × N)
    (α : TangentSpace (I.prod J) p →L[ℝ] ℝ) :
    ∃ (f₁ : C^∞⟮I, M; ℝ⟯) (f₂ : C^∞⟮J, N; ℝ⟯),
      mvfderiv (I.prod J) (f₁.comp (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯) +
        f₂.comp (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯)) p = α := by
  let e := Manifold.tangentSpaceProdEquiv (I := I) (J := J) p
  let fstMap : C^∞⟮I.prod J, M × N; I, M⟯ := ContMDiffMap.fst
  let sndMap : C^∞⟮I.prod J, M × N; J, N⟯ := ContMDiffMap.snd
  let L₁ : TangentSpace I p.1 →L[ℝ] ℝ :=
    α.comp (e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (TangentSpace I p.1) (TangentSpace J p.2)))
  let L₂ : TangentSpace J p.2 →L[ℝ] ℝ :=
    α.comp (e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (TangentSpace I p.1) (TangentSpace J p.2)))
  obtain ⟨f₁, -, hf₁⟩ := exists_contMDiffMap_mvfderiv_eq (I := I) p.1 (0 : ℝ) L₁
  obtain ⟨f₂, -, hf₂⟩ := exists_contMDiffMap_mvfderiv_eq (I := J) p.2 (0 : ℝ) L₂
  refine ⟨f₁, f₂, ?_⟩
  ext w
  have hd₁ : mvfderiv (I.prod J) (f₁.comp fstMap) p =
      (mvfderiv I f₁ p.1).comp (mfderiv (I.prod J) I Prod.fst p) :=
    mvfderiv_comp p (f₁.contMDiff.mdifferentiableAt (by simp))
      (fstMap.contMDiff.mdifferentiableAt (by simp))
  have hd₂ : mvfderiv (I.prod J) (f₂.comp sndMap) p =
      (mvfderiv J f₂ p.2).comp (mfderiv (I.prod J) J Prod.snd p) :=
    mvfderiv_comp p (f₂.contMDiff.mdifferentiableAt (by simp))
      (sndMap.contMDiff.mdifferentiableAt (by simp))
  have hw₁ : mfderiv (I.prod J) I Prod.fst p w = (e w).1 := by
    rw [← e.symm_apply_apply w, mfderiv_fst_symm, e.apply_symm_apply]
  have hw₂ : mfderiv (I.prod J) J Prod.snd p w = (e w).2 := by
    rw [← e.symm_apply_apply w, mfderiv_snd_symm, e.apply_symm_apply]
  rw [ContMDiffMap.coe_add, mvfderiv_add
      ((f₁.comp fstMap).contMDiff.mdifferentiableAt (by simp))
      ((f₂.comp sndMap).contMDiff.mdifferentiableAt (by simp)),
    add_apply, hd₁, hd₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hw₁, hw₂, hf₁, hf₂]
  dsimp only [L₁, L₂]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe]
  have hw : w = e.symm ((e w).1, 0) + e.symm (0, (e w).2) := by
    apply e.injective; rw [map_add, e.apply_symm_apply, e.apply_symm_apply]; ext <;> simp
  conv_rhs => rw [hw, map_add]

/-- Product Poisson manifold structure `P.prod Q` on `M × N`. -/
def PoissonManifold.prod (P : PoissonManifold I M) (Q : PoissonManifold J N) :
    PoissonManifold (I.prod J) (M × N) where
  bivector := P.bivector.prod Q.bivector
  schoutenTorsion_eq_zero := by
    rw [SmoothBivector.schoutenTorsion_eq_zero_iff,
      LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
    refine ⟨(P.bivector.prod Q.bivector).isAlternatingBiderivation, fun F G K ↦ ?_⟩
    ext p
    obtain ⟨f₁, f₂, hf⟩ := exists_sum_fst_snd_mvfderiv_eq p (mvfderiv (I.prod J) F p)
    obtain ⟨g₁, g₂, hg⟩ := exists_sum_fst_snd_mvfderiv_eq p (mvfderiv (I.prod J) G p)
    obtain ⟨k₁, k₂, hk⟩ := exists_sum_fst_snd_mvfderiv_eq p (mvfderiv (I.prod J) K p)
    have hcongr :=
      (P.bivector.prod Q.bivector).isAlternatingBiderivation.schoutenJacobiator_congr_mvfderiv
        hf.symm hg.symm hk.symm
    rw [ContMDiffMap.coe_zero, Pi.zero_apply,
      ← (P.bivector.prod Q.bivector).isAlternatingBiderivation.schoutenJacobiator_apply, hcongr]
    have hsnd_fst : ∀ (u : C^∞⟮J, N; ℝ⟯) (v : C^∞⟮I, M; ℝ⟯),
        (P.bivector.prod Q.bivector).biderivation
          (u.comp (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯))
          (v.comp (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯)) = 0 := fun u v ↦ by
      rw [(P.bivector.prod Q.bivector).isAlternatingBiderivation.skew,
        prod_biderivation_fst_snd, neg_zero]
    simp only [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply, map_add,
      LinearMap.add_apply, prod_biderivation_fst_fst, prod_biderivation_snd_snd,
      prod_biderivation_fst_snd, hsnd_fst, add_zero, zero_add, ← PoissonManifold.bracket_def]
    have hP := congr($(P.isPoissonBracket.jacobi f₁ g₁ k₁) p.1)
    have hQ := congr($(Q.isPoissonBracket.jacobi f₂ g₂ k₂) p.2)
    have hfst : (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯) p = p.1 := rfl
    have hsnd : (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯) p = p.2 := rfl
    simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_zero, Pi.add_apply, Pi.zero_apply,
      ContMDiffMap.comp_apply, hfst, hsnd] at hP hQ ⊢
    linarith

@[simp, grind =] theorem PoissonManifold.prod_bivector (P : PoissonManifold I M)
    (Q : PoissonManifold J N) : (P.prod Q).bivector = P.bivector.prod Q.bivector := by rfl

/-- First projection `Prod.fst : M × N → M` bundled as a morphism of Poisson manifolds. -/
def PoissonManifold.fstHom (P : PoissonManifold I M) (Q : PoissonManifold J N) :
    (P.prod Q).Hom P where
  toContMDiffMap := ContMDiffMap.fst
  isPoissonSmoothMap := (LinearMap.isPoissonSmoothMap_iff _ _ _).mpr
    (prod_biderivation_fst_fst P.bivector Q.bivector)

@[simp, grind =] theorem PoissonManifold.coe_fstHom (P : PoissonManifold I M)
    (Q : PoissonManifold J N) : (P.fstHom Q : M × N → M) = Prod.fst := by rfl

/-- Second projection `Prod.snd : M × N → N` bundled as a morphism of Poisson manifolds. -/
def PoissonManifold.sndHom (P : PoissonManifold I M) (Q : PoissonManifold J N) :
    (P.prod Q).Hom Q where
  toContMDiffMap := ContMDiffMap.snd
  isPoissonSmoothMap := (LinearMap.isPoissonSmoothMap_iff _ _ _).mpr
    (prod_biderivation_snd_snd P.bivector Q.bivector)

@[simp, grind =] theorem PoissonManifold.coe_sndHom (P : PoissonManifold I M)
    (Q : PoissonManifold J N) : (P.sndHom Q : M × N → N) = Prod.snd := by rfl

/-- Pullbacks of functions from `M` and `N` Poisson-commute in `P.prod Q`. -/
theorem PoissonManifold.prod_bracket_fst_snd (P : PoissonManifold I M) (Q : PoissonManifold J N)
    (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯) :
    (P.prod Q).bracket
      (f.comp (ContMDiffMap.fst : C^∞⟮I.prod J, M × N; I, M⟯))
      (g.comp (ContMDiffMap.snd : C^∞⟮I.prod J, M × N; J, N⟯)) = 0 :=
  prod_biderivation_fst_snd P.bivector Q.bivector f g

end ProductPoisson

end ProductBivector

end BracketEquivAndProduct

/-! ### 3. Pointwise Rank, Leafwise Symplectic Form, and Even Rank Theorem -/

namespace PoissonManifold

section EvenRank
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Pointwise rank `rk_x(P) = finrank ℝ D_π(x)` of a Poisson manifold `P` at `x : M`. -/
def rankAt (P : PoissonManifold I M) (x : M) : ℕ :=
  Module.finrank ℝ (P.isPoissonBracket.characteristicDist x)

theorem rankAt_def (P : PoissonManifold I M) (x : M) :
    P.rankAt x = Module.finrank ℝ (P.isPoissonBracket.characteristicDist x) := by rfl

@[simp, grind =] theorem rankAt_ofPoissonBracket
    {B : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hB : B.IsPoissonBracket) (x : M) :
    (ofPoissonBracket (I := I) hB).rankAt x = Module.finrank ℝ (hB.characteristicDist x) := by
  rw [rankAt_def, characteristicDist_ofPoissonBracket]

@[simp, grind =] theorem rankAt_ofSymplectic (σ : SmoothTwoForm I M) (hσ : σ.IsSymplectic)
    (x : M) : (ofSymplectic σ hσ).rankAt x = Module.finrank ℝ (TangentSpace I x) := by
  rw [rankAt_def, characteristicDist_ofSymplectic, finrank_top]

/-- A Poisson manifold `P` is regular if all points of `M` have the same Poisson rank. -/
def IsRegularPoisson (P : PoissonManifold I M) : Prop :=
  ∃ r : ℕ, ∀ x : M, P.rankAt x = r

@[simp, grind =] theorem isRegularPoisson_iff (P : PoissonManifold I M) :
    P.IsRegularPoisson ↔ ∃ r : ℕ, ∀ x : M, P.rankAt x = r := by rfl

omit [T2Space M] [BoundarylessManifold I M] in
/-- The radical `LinearMap.ker (P.bivectorBilinAt x)` equals
`LinearMap.ker (P.bivector.sharp x).toLinearMap`. -/
theorem ker_bivectorBilinAt (P : PoissonManifold I M) (x : M) :
    LinearMap.ker (P.bivectorBilinAt x) = LinearMap.ker (P.bivector.sharp x).toLinearMap := by
  ext α
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun h ↦ ?_, fun h β ↦ ?_⟩
  · have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
    let b := Module.finBasis ℝ (TangentSpace I x)
    apply b.ext_elem; intro i
    simpa [bivectorBilinAt_apply] using h (b.coord i).toContinuousLinearMap
  · rw [bivectorBilinAt_apply, show P.bivector.sharp x α = 0 from h, map_zero, LinearMap.zero_apply]

private def quotCotangentEquivCharacteristicDist (P : PoissonManifold I M) (x : M) :
    ((TangentSpace I x →L[ℝ] ℝ) ⧸ LinearMap.ker (P.bivector.sharp x).toLinearMap) ≃ₗ[ℝ]
      P.isPoissonBracket.characteristicDist x :=
  have heq : LinearMap.range (P.bivector.sharp x).toLinearMap =
      P.isPoissonBracket.characteristicDist x := by
    ext v; rw [LinearMap.mem_range, P.isPoissonBracket.mem_characteristicDist_iff]; simp
  (LinearMap.quotKerEquivRange (P.bivector.sharp x).toLinearMap).trans
    (LinearEquiv.ofEq _ _ heq)

/-- Canonical leafwise symplectic form `ω_x` on `P.isPoissonBracket.characteristicDist x`,
obtained by descending `P.bivectorBilinAt x` to `T^*_x M / ker(π♯_x) ≃ₗ[ℝ] D_π(x)`. -/
def leafSymplecticFormAt (P : PoissonManifold I M) (x : M) :
    SymplecticForm (P.isPoissonBracket.characteristicDist x) :=
  let Q := (P.isAlt_bivectorBilinAt x).isRefl.liftQ₂ (P.bivectorBilinAt x)
    (LinearMap.ker (P.bivector.sharp x).toLinearMap) (P.ker_bivectorBilinAt x).ge
  let e := P.quotCotangentEquivCharacteristicDist x
  let B := Q.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  have hAlt : B.IsAlt := fun v ↦ by
    change Q (e.symm v) (e.symm v) = 0
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (e.symm v)
    rw [← hα]; exact P.isAlt_bivectorBilinAt x α
  { toBilinForm := B
    isAlt := hAlt
    nondegenerate := (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hAlt.isRefl).mpr <|
      LinearMap.separatingLeft_iff_linear_nontrivial.mpr fun v hv ↦ by
        apply e.symm.injective; rw [map_zero]
        obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ (e.symm v)
        rw [← hα, Submodule.Quotient.mk_eq_zero, ← P.ker_bivectorBilinAt x, LinearMap.mem_ker]
        ext β
        have hβ := DFunLike.congr_fun hv (e (Submodule.Quotient.mk β))
        simp only [B, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
          ← hα] at hβ; exact hβ }

/-- Evaluating `P.leafSymplecticFormAt x` on `(π♯_x α, π♯_x β)` returns `β(π♯_x α)`. -/
@[simp, grind =] theorem leafSymplecticFormAt_sharp (P : PoissonManifold I M) (x : M)
    (α β : TangentSpace I x →L[ℝ] ℝ) :
    (P.leafSymplecticFormAt x).toBilinForm
      ⟨P.bivector.sharp x α, P.sharp_mem_characteristicDist x α⟩
      ⟨P.bivector.sharp x β, P.sharp_mem_characteristicDist x β⟩ =
      β (P.bivector.sharp x α) := by
  let e := P.quotCotangentEquivCharacteristicDist x
  have he (γ : TangentSpace I x →L[ℝ] ℝ) : e (Submodule.Quotient.mk γ) =
      ⟨P.bivector.sharp x γ, P.sharp_mem_characteristicDist x γ⟩ := Subtype.ext rfl
  change ((P.isAlt_bivectorBilinAt x).isRefl.liftQ₂ (P.bivectorBilinAt x) _ _)
    (e.symm _) (e.symm _) = _
  rw [← he α, ← he β, e.symm_apply_apply, e.symm_apply_apply]
  exact P.bivectorBilinAt_apply x α β

/-- **Even Rank Theorem**: at every point `x : M` of a Hausdorff finite-dimensional boundaryless
Poisson manifold `P`, the pointwise Poisson rank `P.rankAt x` is even. -/
theorem even_rankAt (P : PoissonManifold I M) (x : M) : Even (P.rankAt x) := by
  have : FiniteDimensional ℝ (TangentSpace I x) := ‹FiniteDimensional ℝ E›
  rw [rankAt_def]; exact (P.leafSymplecticFormAt x).even_finrank

end EvenRank

end PoissonManifold

end Manifold
