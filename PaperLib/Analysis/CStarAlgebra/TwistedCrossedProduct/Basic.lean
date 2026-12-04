/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CStarAlgebra.TwistedGroupoid.Basic
public import PaperLib.Analysis.StarAlgebra.CStarSeminorm
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Finsupp.Defs
public import TauCeti.Analysis.CStarAlgebra.Action.Basic

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Topology.Algebra.NonUnitalStarAlgebra

/-!
# Discrete Twisted $C^*$-Crossed Products

Additive and multiplicative group $2$-cocycles, finitely supported twisted convolution
$*$-algebras, $C^*$-boundedness and universal discrete twisted crossed products
$A \rtimes_{\alpha,\omega} G$, twisted covariant and regular representations on $\ell^2(G, H)$,
reduced twisted crossed products $A \rtimes_{\alpha,\omega,r} G$, and noncommutative witnesses.

## Main declarations

- `CStarAlgebra.AddGroupTwoCocycle`, `CStarAlgebra.AddGroupTwoCocycle.toGroupTwoCocycle`,
  `CStarAlgebra.cstarActionOfDiscrete`.
- `CStarAlgebra.TwistedFinsuppAlgebra`, `CStarAlgebra.TwistedFinsuppAlgebra.single`,
  `CStarAlgebra.TwistedFinsuppAlgebra.l1Norm`,
  `CStarAlgebra.TwistedFinsuppAlgebra.instIsCStarBounded`.
- `CStarAlgebra.TwistedDiscreteCrossedProduct`, `CStarAlgebra.TwistedCovariantRep`,
  `CStarAlgebra.TwistedCovariantRep.rightRegularRep`,
  `CStarAlgebra.TwistedCovariantRep.leftRegularRep`,
  `CStarAlgebra.TwistedDiscreteCrossedProduct.of_injective_of_faithful`,
  `CStarAlgebra.reducedTwistedSubalgebra`, `CStarAlgebra.ReducedTwistedCrossedProduct`.
- `CStarAlgebra.exists_nontrivial_addGroupTwoCocycle_fin_two`,
  `CStarAlgebra.exists_noncommutative_twistedDiscreteCrossedProduct`,
  `CStarAlgebra.exists_nontrivial_covariance_twistedDiscreteCrossedProduct`.
-/

public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

/-! ### Section 1: Additive $2$-Cocycles and Discrete Actions -/

/-- Normalized $\mathbb{T}$-valued $2$-cocycle on a discrete additive group `G`. -/
@[ext] structure AddGroupTwoCocycle (G : Type*) [AddGroup G] where
  /-- Underlying map `G → G → Circle`. -/
  toFun : G → G → Circle
  /-- Associativity ($2$-cocycle) identity. -/
  cocycle' : ∀ g h k : G, toFun g h * toFun (g + h) k = toFun h k * toFun g (h + k)
  /-- Left unit normalization. -/
  zero_left' : ∀ g : G, toFun 0 g = 1
  /-- Right unit normalization. -/
  zero_right' : ∀ g : G, toFun g 0 = 1

namespace AddGroupTwoCocycle
variable {G : Type*} [AddGroup G]

/-- Function-like coercion for `AddGroupTwoCocycle`. -/
instance instFunLike : FunLike (AddGroupTwoCocycle G) G (G → Circle) where
  coe ω := ω.toFun
  coe_injective _ _ h := AddGroupTwoCocycle.ext h

@[simp, grind =] theorem coe_mk (f hc hl hr g h) :
    (⟨f, hc, hl, hr⟩ : AddGroupTwoCocycle G) g h = f g h := rfl
/-- The $2$-cocycle identity for `ω : AddGroupTwoCocycle G`. -/
theorem cocycle (ω : AddGroupTwoCocycle G) (g h k : G) :
    ω g h * ω (g + h) k = ω h k * ω g (h + k) := ω.cocycle' g h k
@[simp, grind =] theorem zero_left (ω : AddGroupTwoCocycle G) (g : G) : ω 0 g = 1 :=
  ω.zero_left' g
@[simp, grind =] theorem zero_right (ω : AddGroupTwoCocycle G) (g : G) : ω g 0 = 1 :=
  ω.zero_right' g
/-- Symmetry on opposite pairs: `ω g (-g) = ω (-g) g`. -/
theorem neg_add_eq (ω : AddGroupTwoCocycle G) (g : G) : ω g (-g) = ω (-g) g := by
  simpa using ω.cocycle g (-g) g
/-- Cocycle reduction for left translation by `-g`: `ω (-g) (g + h) = ω g (-g) * (ω g h)⁻¹`. -/
theorem neg_left_add (ω : AddGroupTwoCocycle G) (g h : G) :
    ω (-g) (g + h) = ω g (-g) * (ω g h)⁻¹ := by
  have hc := ω.cocycle (-g) g h
  rw [neg_add_cancel, zero_left, mul_one, ← ω.neg_add_eq g] at hc
  exact eq_mul_inv_of_mul_eq (mul_comm (ω (-g) (g + h)) (ω g h) ▸ hc.symm)

/-- Pointwise commutative group structure on `AddGroupTwoCocycle G`. -/
noncomputable instance instCommGroup : CommGroup (AddGroupTwoCocycle G) where
  one := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul a b := ⟨fun g h ↦ a g h * b g h, fun g h k ↦ by
    rw [mul_mul_mul_comm, a.cocycle, b.cocycle, ← mul_mul_mul_comm],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  inv a := ⟨fun g h ↦ (a g h)⁻¹, fun g h k ↦ by rw [← mul_inv, ← mul_inv, a.cocycle],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  div a b := ⟨fun g h ↦ a g h / b g h, fun g h k ↦ by
    rw [div_mul_div_comm, a.cocycle, b.cocycle, ← div_mul_div_comm],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  mul_assoc _ _ _ := AddGroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _)
  one_mul _ := AddGroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ one_mul _)
  mul_one _ := AddGroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ mul_one _)
  mul_comm _ _ := AddGroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ mul_comm _ _)
  inv_mul_cancel _ := AddGroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ inv_mul_cancel _)
  div_eq_mul_inv _ _ :=
    AddGroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ div_eq_mul_inv _ _)

@[simp, grind =] theorem one_apply (g h : G) : (1 : AddGroupTwoCocycle G) g h = 1 := rfl
@[simp, grind =] theorem mul_apply (ω₁ ω₂ : AddGroupTwoCocycle G) (g h : G) :
    (ω₁ * ω₂) g h = ω₁ g h * ω₂ g h := rfl
@[simp, grind =] theorem inv_apply (ω : AddGroupTwoCocycle G) (g h : G) :
    ω⁻¹ g h = (ω g h)⁻¹ := rfl
@[simp, grind =] theorem div_apply (ω₁ ω₂ : AddGroupTwoCocycle G) (g h : G) :
    (ω₁ / ω₂) g h = ω₁ g h / ω₂ g h := rfl

/-- Additive $2$-coboundary $\partial f(g, h) = f(g) f(h) f(g + h)^{-1}$ (`f 0 = 1`). -/
noncomputable def coboundary (f : G → Circle) (hf : f 0 = 1) : AddGroupTwoCocycle G where
  toFun g h := f g * f h * (f (g + h))⁻¹
  cocycle' g h k := by
    rw [add_assoc g h k]; simp only [mul_assoc, inv_mul_cancel_left]
    rw [mul_left_comm (f (h + k))⁻¹, inv_mul_cancel_left]; ac_rfl
  zero_left' g := by simp [hf]
  zero_right' g := by simp [hf]
@[simp, grind =] theorem coboundary_apply (f : G → Circle) (hf : f 0 = 1) (g h : G) :
    coboundary f hf g h = f g * f h * (f (g + h))⁻¹ := by rw [coboundary]; rfl

/-- An additive discrete group $2$-cocycle `ω` is a **coboundary** if
`ω g h = f g * f h * (f (g + h))⁻¹` for some `f : G → Circle`. -/
def IsCoboundary (ω : AddGroupTwoCocycle G) : Prop :=
  ∃ f : G → Circle, ∀ g h : G, ω g h = f g * f h * (f (g + h))⁻¹
theorem isCoboundary_def (ω : AddGroupTwoCocycle G) :
    ω.IsCoboundary = ∃ f : G → Circle, ∀ g h : G, ω g h = f g * f h * (f (g + h))⁻¹ := by
  rw [IsCoboundary]
@[grind =] theorem isCoboundary_iff {ω : AddGroupTwoCocycle G} :
    ω.IsCoboundary ↔ ∃ f : G → Circle, ∀ g h : G, ω g h = f g * f h * (f (g + h))⁻¹ := by
  rw [IsCoboundary]

/-- Two additive $2$-cocycles `ω₁, ω₂` are **cohomologous** if `ω₁ * ω₂⁻¹` is a coboundary. -/
def Cohomologous (ω₁ ω₂ : AddGroupTwoCocycle G) : Prop := (ω₁ * ω₂⁻¹).IsCoboundary
theorem cohomologous_def (ω₁ ω₂ : AddGroupTwoCocycle G) :
    ω₁.Cohomologous ω₂ = (ω₁ * ω₂⁻¹).IsCoboundary := by rw [Cohomologous]
/-- Explicit witness characterization of `AddGroupTwoCocycle.Cohomologous`. -/
@[grind =] theorem cohomologous_iff {ω₁ ω₂ : AddGroupTwoCocycle G} :
    ω₁.Cohomologous ω₂ ↔
      ∃ f : G → Circle, ∀ g h : G, ω₁ g h = f g * f h * (f (g + h))⁻¹ * ω₂ g h := by
  rw [Cohomologous, isCoboundary_iff]
  refine exists_congr fun f ↦ forall₂_congr fun g h ↦ ?_; simp only [mul_apply, inv_apply]
  exact ⟨fun h1 ↦ by rw [← h1, mul_assoc, inv_mul_cancel, mul_one],
    fun h1 ↦ by rw [h1, mul_assoc, mul_inv_cancel, mul_one]⟩
theorem cohomologous_refl (ω : AddGroupTwoCocycle G) : ω.Cohomologous ω :=
  cohomologous_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩
theorem cohomologous_symm {ω₁ ω₂ : AddGroupTwoCocycle G} (h : ω₁.Cohomologous ω₂) :
    ω₂.Cohomologous ω₁ := by
  obtain ⟨f, hf⟩ := cohomologous_iff.mp h
  refine cohomologous_iff.mpr ⟨fun g ↦ (f g)⁻¹, fun g h ↦ ?_⟩; dsimp only; rw [hf g h, inv_inv]
  symm; calc (f g)⁻¹ * (f h)⁻¹ * f (g + h) * (f g * f h * (f (g + h))⁻¹ * ω₂ g h)
      = ((f g)⁻¹ * f g) * ((f h)⁻¹ * f h) * (f (g + h) * (f (g + h))⁻¹) * ω₂ g h := by ac_rfl
    _ = ω₂ g h := by simp
theorem cohomologous_trans {ω₁ ω₂ ω₃ : AddGroupTwoCocycle G}
    (h₁₂ : ω₁.Cohomologous ω₂) (h₂₃ : ω₂.Cohomologous ω₃) : ω₁.Cohomologous ω₃ := by
  obtain ⟨f, hf⟩ := cohomologous_iff.mp h₁₂; obtain ⟨k, hk⟩ := cohomologous_iff.mp h₂₃
  exact cohomologous_iff.mpr ⟨fun g ↦ f g * k g, fun g h ↦ by
    dsimp only; rw [hf g h, hk g h, mul_inv]; ac_rfl⟩

/-- Transport a multiplicative $2$-cocycle on `Multiplicative G` to an additive $2$-cocycle. -/
def ofGroupTwoCocycle (ω : GroupTwoCocycle (Multiplicative G)) : AddGroupTwoCocycle G where
  toFun g h := ω (Multiplicative.ofAdd g) (Multiplicative.ofAdd h)
  cocycle' g h k :=
    ω.cocycle (Multiplicative.ofAdd g) (Multiplicative.ofAdd h) (Multiplicative.ofAdd k)
  zero_left' g := ω.one_left (Multiplicative.ofAdd g)
  zero_right' g := ω.one_right (Multiplicative.ofAdd g)
@[simp, grind =] theorem ofGroupTwoCocycle_apply (ω : GroupTwoCocycle (Multiplicative G))
    (g h : G) :
    ofGroupTwoCocycle ω g h = ω (Multiplicative.ofAdd g) (Multiplicative.ofAdd h) := by
  rw [ofGroupTwoCocycle]; rfl

/-- Canonical group isomorphism `AddGroupTwoCocycle G ≃* GroupTwoCocycle (Multiplicative G)`. -/
noncomputable def toGroupTwoCocycle :
    AddGroupTwoCocycle G ≃* GroupTwoCocycle (Multiplicative G) where
  toFun ω :=
    { toFun := fun g h ↦ ω (Multiplicative.toAdd g) (Multiplicative.toAdd h)
      cocycle' := fun g h k ↦
        ω.cocycle (Multiplicative.toAdd g) (Multiplicative.toAdd h) (Multiplicative.toAdd k)
      one_left' := fun g ↦ ω.zero_left (Multiplicative.toAdd g)
      one_right' := fun g ↦ ω.zero_right (Multiplicative.toAdd g) }
  invFun := ofGroupTwoCocycle
  left_inv _ := by ext g h; rw [ofGroupTwoCocycle]; rfl
  right_inv _ := by ext g h; rw [ofGroupTwoCocycle]; rfl
  map_mul' _ _ := GroupTwoCocycle.ext <| funext fun g ↦ funext fun h ↦ by
    change _ = ((_ * _) : GroupTwoCocycle (Multiplicative G)) g h
    rw [GroupTwoCocycle.mul_apply]; rfl
@[simp, grind =] theorem toGroupTwoCocycle_apply (ω : AddGroupTwoCocycle G)
    (g h : Multiplicative G) :
    toGroupTwoCocycle ω g h = ω (Multiplicative.toAdd g) (Multiplicative.toAdd h) := by
  rw [toGroupTwoCocycle]; rfl
@[simp, grind =] theorem toGroupTwoCocycle_symm_apply
    (ω : GroupTwoCocycle (Multiplicative G)) (g h : G) :
    toGroupTwoCocycle.symm ω g h = ω (Multiplicative.ofAdd g) (Multiplicative.ofAdd h) := by
  rw [toGroupTwoCocycle]; exact ofGroupTwoCocycle_apply ω g h
theorem toGroupTwoCocycle_symm_coe :
    ⇑(toGroupTwoCocycle (G := G)).symm = ofGroupTwoCocycle := by rw [toGroupTwoCocycle]; rfl
@[simp] theorem isCoboundary_toGroupTwoCocycle_iff (ω : AddGroupTwoCocycle G) :
    (toGroupTwoCocycle ω).IsCoboundary ↔ ω.IsCoboundary := by
  rw [isCoboundary_iff, GroupTwoCocycle.isCoboundary_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨fun g ↦ f (Multiplicative.ofAdd g), fun g h ↦ by
      simpa using hf (Multiplicative.ofAdd g) (Multiplicative.ofAdd h)⟩,
    fun ⟨f, hf⟩ ↦ ⟨fun g ↦ f (Multiplicative.toAdd g), fun g h ↦ by
      simpa using hf (Multiplicative.toAdd g) (Multiplicative.toAdd h)⟩⟩
@[simp] theorem cohomologous_toGroupTwoCocycle_iff (ω₁ ω₂ : AddGroupTwoCocycle G) :
    (toGroupTwoCocycle ω₁).Cohomologous (toGroupTwoCocycle ω₂) ↔ ω₁.Cohomologous ω₂ := by
  rw [GroupTwoCocycle.cohomologous_def, cohomologous_def, ← map_inv, ← map_mul,
    isCoboundary_toGroupTwoCocycle_iff]

end AddGroupTwoCocycle

/-- Construct a `TauCeti.CStarAction G A` from `α : G →* (A ≃⋆ₐ[ℂ] A)` when `G` is discrete. -/
def cstarActionOfDiscrete {G A : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [NonUnitalCStarAlgebra A] (α : G →* (A ≃⋆ₐ[ℂ] A)) : TauCeti.CStarAction G A where
  toMonoidHom := α
  continuous_orbit _ := continuous_of_discreteTopology
@[simp, grind =] theorem cstarActionOfDiscrete_apply {G A : Type*} [Group G]
    [TopologicalSpace G] [DiscreteTopology G] [NonUnitalCStarAlgebra A]
    (α : G →* (A ≃⋆ₐ[ℂ] A)) (g : G) : cstarActionOfDiscrete α g = α g := by
  rw [cstarActionOfDiscrete]; rfl
theorem cstarActionOfDiscrete_toMonoidHom {G A : Type*} [Group G] [TopologicalSpace G]
    [DiscreteTopology G] [NonUnitalCStarAlgebra A] (α : G →* (A ≃⋆ₐ[ℂ] A)) :
    (cstarActionOfDiscrete α).toMonoidHom = α := by rw [cstarActionOfDiscrete]

/-! ### Section 2: Finitely-Supported Discrete Twisted Convolution $*$-Algebra -/

/-- Finitely supported discrete twisted convolution $*$-algebra `C_c(G, A, α, ω)`. -/
@[ext] structure TwistedFinsuppAlgebra {G A : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G) where
  /-- Underlying finitely supported `A`-valued function on `G`. -/
  toFinsupp : G →₀ A

namespace TwistedFinsuppAlgebra

section NonUnital
variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}

/-- Construct a single-site generator `a u_g` in `TwistedFinsuppAlgebra α ω`. -/
noncomputable def single (g : G) (a : A) : TwistedFinsuppAlgebra α ω := ⟨Finsupp.single g a⟩
@[simp, grind =] theorem toFinsupp_single (g : G) (a : A) :
    (single (α := α) (ω := ω) g a).toFinsupp = Finsupp.single g a := by rw [single]

noncomputable instance instZero : Zero (TwistedFinsuppAlgebra α ω) := ⟨⟨0⟩⟩
noncomputable instance instInhabited : Inhabited (TwistedFinsuppAlgebra α ω) := ⟨0⟩
noncomputable instance instAdd : Add (TwistedFinsuppAlgebra α ω) :=
  ⟨fun f g ↦ ⟨f.toFinsupp + g.toFinsupp⟩⟩
noncomputable instance instNeg : Neg (TwistedFinsuppAlgebra α ω) := ⟨fun f ↦ ⟨-f.toFinsupp⟩⟩
noncomputable instance instSub : Sub (TwistedFinsuppAlgebra α ω) :=
  ⟨fun f g ↦ ⟨f.toFinsupp - g.toFinsupp⟩⟩
noncomputable instance instSMulNat : SMul ℕ (TwistedFinsuppAlgebra α ω) :=
  ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩
noncomputable instance instSMulInt : SMul ℤ (TwistedFinsuppAlgebra α ω) :=
  ⟨fun n f ↦ ⟨n • f.toFinsupp⟩⟩
noncomputable instance instSMulComplex : SMul ℂ (TwistedFinsuppAlgebra α ω) :=
  ⟨fun c f ↦ ⟨c • f.toFinsupp⟩⟩

@[simp, grind =] theorem toFinsupp_zero : (0 : TwistedFinsuppAlgebra α ω).toFinsupp = 0 := rfl
@[simp, grind =] theorem toFinsupp_add (f g : TwistedFinsuppAlgebra α ω) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp, grind =] theorem toFinsupp_neg (f : TwistedFinsuppAlgebra α ω) :
    (-f).toFinsupp = -f.toFinsupp := rfl
@[simp, grind =] theorem toFinsupp_sub (f g : TwistedFinsuppAlgebra α ω) :
    (f - g).toFinsupp = f.toFinsupp - g.toFinsupp := rfl
@[simp, grind =] theorem toFinsupp_smul (c : ℂ) (f : TwistedFinsuppAlgebra α ω) :
    (c • f).toFinsupp = c • f.toFinsupp := rfl

noncomputable instance instAddCommGroup : AddCommGroup (TwistedFinsuppAlgebra α ω) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ h ↦ TwistedFinsuppAlgebra.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instModule : Module ℂ (TwistedFinsuppAlgebra α ω) :=
  Function.Injective.module ℂ { toFun := toFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ TwistedFinsuppAlgebra.ext h) toFinsupp_smul

theorem single_zero (g : G) : single (α := α) (ω := ω) g 0 = 0 :=
  TwistedFinsuppAlgebra.ext (by rw [toFinsupp_single, Finsupp.single_zero, toFinsupp_zero])
theorem single_add (g : G) (a b : A) :
    single (α := α) (ω := ω) g (a + b) = single g a + single g b :=
  TwistedFinsuppAlgebra.ext (by simp [toFinsupp_single, Finsupp.single_add])
theorem single_smul (g : G) (c : ℂ) (a : A) :
    single (α := α) (ω := ω) g (c • a) = c • single g a :=
  TwistedFinsuppAlgebra.ext (by simp [toFinsupp_single, Finsupp.smul_single])

@[elab_as_elim]
private theorem induction_on {P : TwistedFinsuppAlgebra α ω → Prop}
    (f : TwistedFinsuppAlgebra α ω) (h0 : P 0)
    (hstep : ∀ (g : G) (a : A) (f' : TwistedFinsuppAlgebra α ω),
      g ∉ f'.toFinsupp.support → a ≠ 0 → P f' → P (single g a + f')) : P f := by
  rcases f with ⟨f⟩; exact Finsupp.induction f h0 fun g a u hgu ha hu ↦ hstep g a ⟨u⟩ hgu ha hu

noncomputable instance instMul : Mul (TwistedFinsuppAlgebra α ω) where
  mul f g := ⟨f.toFinsupp.sum fun x a ↦ g.toFinsupp.sum fun y b ↦
    Finsupp.single (x * y) (((ω x y : Circle) : ℂ) • (a * α x b))⟩
noncomputable instance instStar : Star (TwistedFinsuppAlgebra α ω) where
  star f := ⟨f.toFinsupp.sum fun x a ↦
    Finsupp.single x⁻¹ ((((ω x⁻¹ x)⁻¹ : Circle) : ℂ) • α x⁻¹ (star a))⟩

private lemma toFinsupp_mul (f g : TwistedFinsuppAlgebra α ω) :
    (f * g).toFinsupp = f.toFinsupp.sum fun x a ↦ g.toFinsupp.sum fun y b ↦
      Finsupp.single (x * y) (((ω x y : Circle) : ℂ) • (a * α x b)) := rfl
private lemma toFinsupp_star (f : TwistedFinsuppAlgebra α ω) :
    (star f).toFinsupp = f.toFinsupp.sum fun x a ↦
      Finsupp.single x⁻¹ ((((ω x⁻¹ x)⁻¹ : Circle) : ℂ) • α x⁻¹ (star a)) := rfl
private lemma zero_mul_aux (f : TwistedFinsuppAlgebra α ω) : 0 * f = 0 :=
  TwistedFinsuppAlgebra.ext (by rw [toFinsupp_mul, toFinsupp_zero]; simp)
private lemma mul_zero_aux (f : TwistedFinsuppAlgebra α ω) : f * 0 = 0 :=
  TwistedFinsuppAlgebra.ext (by rw [toFinsupp_mul, toFinsupp_zero]; simp)
private lemma star_zero_aux : star (0 : TwistedFinsuppAlgebra α ω) = 0 :=
  TwistedFinsuppAlgebra.ext (by rw [toFinsupp_star, toFinsupp_zero]; simp)
private lemma add_mul_aux (f g h : TwistedFinsuppAlgebra α ω) : (f + g) * h = f * h + g * h :=
  TwistedFinsuppAlgebra.ext <| by
    rw [toFinsupp_mul, toFinsupp_add, toFinsupp_add, toFinsupp_mul, toFinsupp_mul]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp [Finsupp.sum]) fun _ _ _ ↦ by
      rw [← Finsupp.sum_add]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul, smul_add, Finsupp.single_add]
private lemma mul_add_aux (f g h : TwistedFinsuppAlgebra α ω) : f * (g + h) = f * g + f * h :=
  TwistedFinsuppAlgebra.ext <| by
    rw [toFinsupp_mul, toFinsupp_add, toFinsupp_add, toFinsupp_mul, toFinsupp_mul,
      ← Finsupp.sum_add]
    exact Finset.sum_congr rfl fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp)
      fun _ _ _ ↦ by simp [map_add, mul_add, smul_add, Finsupp.single_add]
private lemma star_add_aux (f g : TwistedFinsuppAlgebra α ω) : star (f + g) = star f + star g :=
  TwistedFinsuppAlgebra.ext <| by
    rw [toFinsupp_star, toFinsupp_add, toFinsupp_add, toFinsupp_star, toFinsupp_star]
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
      simp [star_add, map_add, smul_add, Finsupp.single_add]

theorem single_mul_single (x y : G) (a b : A) :
    single (α := α) (ω := ω) x a * single y b =
      single (x * y) (((ω x y : Circle) : ℂ) • (a * α x b)) :=
  TwistedFinsuppAlgebra.ext (by
    rw [toFinsupp_mul, toFinsupp_single, toFinsupp_single, toFinsupp_single,
      Finsupp.sum_single_index (by simp [Finsupp.sum]), Finsupp.sum_single_index (by simp)])
theorem star_single (x : G) (a : A) :
    star (single (α := α) (ω := ω) x a) =
      single x⁻¹ ((((ω x⁻¹ x)⁻¹ : Circle) : ℂ) • α x⁻¹ (star a)) :=
  TwistedFinsuppAlgebra.ext <| by
    rw [toFinsupp_star, toFinsupp_single, toFinsupp_single, Finsupp.sum_single_index (by simp)]

private lemma mul_assoc_single (x y z : G) (a b c : A) :
    (single (α := α) (ω := ω) x a * single y b) * single z c =
      single x a * (single y b * single z c) := by
  rw [single_mul_single, single_mul_single, single_mul_single, single_mul_single, mul_assoc x y z]
  congr 1
  have hcoe : (((ω x y : Circle) : ℂ) * ((ω (x * y) z : Circle) : ℂ)) =
      ((ω y z : Circle) : ℂ) * ((ω x (y * z) : Circle) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, ω.cocycle x y z]
  rw [map_smul, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul,
    mul_comm (((ω (x * y) z : Circle) : ℂ)), mul_comm (((ω x (y * z) : Circle) : ℂ)), hcoe,
    mul_assoc a (α x b) (α (x * y) c), map_mul (α x), α.mul_apply x y c]

private lemma star_mul_single (x y : G) (a b : A) :
    star (single (α := α) (ω := ω) x a * single y b) = star (single y b) * star (single x a) := by
  rw [single_mul_single, star_single, star_single, star_single, single_mul_single, mul_inv_rev]
  congr 1
  have hinv : ω x⁻¹ (x * y) = ω x⁻¹ x * (ω x y)⁻¹ := by
    simpa only [ω.inv_mul_eq x] using ω.inv_left_mul x y
  have hcoc := ω.cocycle y⁻¹ x⁻¹ (x * y)
  rw [← mul_assoc x⁻¹ x y, inv_mul_cancel, one_mul, hinv] at hcoc
  have hcirc : (ω (y⁻¹ * x⁻¹) (x * y))⁻¹ * (ω x y)⁻¹ =
      ω y⁻¹ x⁻¹ * (ω y⁻¹ y)⁻¹ * (ω x⁻¹ x)⁻¹ := by
    apply eq_of_mul_inv_eq_one; simp only [mul_inv, inv_inv]
    rw [show (ω (y⁻¹ * x⁻¹) (x * y))⁻¹ * (ω x y)⁻¹ * ((ω y⁻¹ x⁻¹)⁻¹ * ω y⁻¹ y * ω x⁻¹ x) =
      (ω y⁻¹ x⁻¹ * ω (y⁻¹ * x⁻¹) (x * y))⁻¹ * (ω x⁻¹ x * (ω x y)⁻¹ * ω y⁻¹ y) by
        simp only [mul_inv]; ac_rfl, hcoc, inv_mul_cancel]
  have hcoe : ((((ω (y⁻¹ * x⁻¹) (x * y))⁻¹ : Circle) : ℂ) * (((ω x y)⁻¹ : Circle) : ℂ)) =
      ((ω y⁻¹ x⁻¹ : Circle) : ℂ) * (((ω y⁻¹ y)⁻¹ : Circle) : ℂ) *
        (((ω x⁻¹ x)⁻¹ : Circle) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← Circle.coe_mul, hcirc]
  have halg : α (y⁻¹ * x⁻¹) (star (a * α x b)) = α y⁻¹ (star b) * α y⁻¹ (α x⁻¹ (star a)) := by
    rw [star_mul, map_mul, ← StarHomClass.map_star (α x) b, α.mul_apply y⁻¹ x⁻¹ (α x (star b)),
      α.inv_apply_apply x (star b), α.mul_apply y⁻¹ x⁻¹ (star a)]
  rw [star_smul, Complex.star_def, ← Circle.coe_inv_eq_conj, map_smul, smul_smul, map_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  exact congrArg₂ (· • ·) hcoe halg

noncomputable instance instNonUnitalRing : NonUnitalRing (TwistedFinsuppAlgebra α ω) where
  zero_mul f := by exact zero_mul_aux f
  mul_zero f := by exact mul_zero_aux f
  left_distrib f g h := by exact mul_add_aux f g h
  right_distrib f g h := by exact add_mul_aux f g h
  mul_assoc f g h := by
    induction f using induction_on with
    | h0 => simp only [zero_mul_aux]
    | hstep x a _ _ _ ihf =>
      rw [add_mul_aux, add_mul_aux, add_mul_aux, ihf]; congr 1; clear ihf
      induction g using induction_on with
      | h0 => simp only [mul_zero_aux, zero_mul_aux]
      | hstep y b _ _ _ ihg =>
        rw [mul_add_aux, add_mul_aux, add_mul_aux, mul_add_aux, ihg]; congr 1; clear ihg
        induction h using induction_on with
        | h0 => simp only [mul_zero_aux]
        | hstep z c _ _ _ ihh =>
          rw [mul_add_aux, mul_add_aux, mul_add_aux, ihh, mul_assoc_single]

noncomputable instance instStarRing : StarRing (TwistedFinsuppAlgebra α ω) where
  star_add f g := by exact star_add_aux f g
  star_involutive f := by
    induction f using induction_on with
    | h0 => rw [star_zero_aux, star_zero_aux]
    | hstep x a _ _ _ ih =>
      rw [star_add_aux, star_add_aux, ih]; congr 1
      rw [star_single, star_single, inv_inv]; congr 1
      rw [star_smul, Complex.star_def, ← Circle.coe_inv_eq_conj, inv_inv, map_smul, smul_smul,
        ω.inv_mul_eq x, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul, map_star,
        α.apply_inv_apply, star_star]
  star_mul f g := by
    induction f using induction_on with
    | h0 => rw [zero_mul, star_zero_aux, mul_zero]
    | hstep x a _ _ _ ihf =>
      rw [add_mul, star_add_aux, star_add_aux, mul_add, ihf]; congr 1; clear ihf
      induction g using induction_on with
      | h0 => rw [mul_zero, star_zero_aux, zero_mul]
      | hstep y b _ _ _ ihg =>
        rw [mul_add, star_add_aux, star_add_aux, add_mul, ihg, star_mul_single]

instance instIsScalarTower :
    IsScalarTower ℂ (TwistedFinsuppAlgebra α ω) (TwistedFinsuppAlgebra α ω) where
  smul_assoc c f g := TwistedFinsuppAlgebra.ext <| by
    change (c • f * g).toFinsupp = (c • (f * g)).toFinsupp
    rw [toFinsupp_mul, toFinsupp_smul, toFinsupp_smul, toFinsupp_mul,
      Finsupp.sum_smul_index' (fun _ ↦ by simp [Finsupp.sum]), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only; rw [Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; simp [smul_mul_assoc, smul_comm c]

instance instSMulCommClass :
    SMulCommClass ℂ (TwistedFinsuppAlgebra α ω) (TwistedFinsuppAlgebra α ω) where
  smul_comm c f g := (TwistedFinsuppAlgebra.ext <| by
    change (f * (c • g)).toFinsupp = (c • (f * g)).toFinsupp
    rw [toFinsupp_mul, toFinsupp_smul, toFinsupp_smul, toFinsupp_mul, Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only; simp [map_smul, mul_smul_comm, smul_comm c]).symm

instance instStarModule : StarModule ℂ (TwistedFinsuppAlgebra α ω) where
  star_smul c f := TwistedFinsuppAlgebra.ext <| by
    rw [toFinsupp_star, toFinsupp_smul, toFinsupp_smul, toFinsupp_star,
      Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; dsimp only
    simp only [Finsupp.smul_single, star_smul, map_smul]; congr 1; rw [smul_comm (star c)]

theorem toFinsupp_star_apply (f : TwistedFinsuppAlgebra α ω) (g : G) :
    (star f).toFinsupp g = (((ω g g⁻¹)⁻¹ : Circle) : ℂ) • α g (star (f.toFinsupp g⁻¹)) := by
  classical
  induction f using induction_on with
  | h0 => simp
  | hstep x a _ _ _ ih =>
    rw [star_add, toFinsupp_add, Finsupp.add_apply, ih, star_single, toFinsupp_single,
      toFinsupp_add, toFinsupp_single, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases hgx : x⁻¹ = g
    · subst hgx; simp [← map_add, ← smul_add]
    · simp [hgx, show x ≠ g⁻¹ from fun h ↦ hgx (by simp [h])]

/-- Embed `A` into `TwistedFinsuppAlgebra α ω` as elements supported at `1 : G`. -/
noncomputable def singleOneHom (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G) :
    A →⋆ₙₐ[ℂ] TwistedFinsuppAlgebra α ω where
  toFun a := single (α := α) (ω := ω) (1 : G) a
  map_smul' := single_smul 1
  map_zero' := single_zero 1
  map_add' := single_add 1
  map_mul' a b := by
    rw [single_mul_single, mul_one, ω.one_left, Circle.coe_one, one_smul, α.one_apply]
  map_star' a := by
    rw [star_single, inv_one, ω.one_left, inv_one, Circle.coe_one, one_smul, α.one_apply]
@[simp, grind =] theorem singleOneHom_apply (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)
    (a : A) : singleOneHom α ω a = single (1 : G) a := by rw [singleOneHom]; rfl

/-- The discrete $\ell^1$-norm `∑ g ∈ f.toFinsupp.support, ‖f.toFinsupp g‖`. -/
noncomputable def l1Norm (f : TwistedFinsuppAlgebra α ω) : ℝ :=
  ∑ g ∈ f.toFinsupp.support, ‖f.toFinsupp g‖
theorem l1Norm_def (f : TwistedFinsuppAlgebra α ω) :
    f.l1Norm = ∑ g ∈ f.toFinsupp.support, ‖f.toFinsupp g‖ := by rw [l1Norm]
theorem l1Norm_nonneg (f : TwistedFinsuppAlgebra α ω) : 0 ≤ f.l1Norm := by
  rw [l1Norm]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
@[simp] theorem l1Norm_zero : (0 : TwistedFinsuppAlgebra α ω).l1Norm = 0 := by simp [l1Norm]
@[simp] theorem l1Norm_single (g : G) (a : A) :
    (single (α := α) (ω := ω) g a).l1Norm = ‖a‖ := by
  by_cases ha : a = 0
  · subst ha; simp [single_zero]
  · rw [l1Norm, toFinsupp_single, Finsupp.support_single g ha, Finset.sum_singleton,
      Finsupp.single_eq_same]

theorem l1Norm_add_le (f g : TwistedFinsuppAlgebra α ω) :
    (f + g).l1Norm ≤ f.l1Norm + g.l1Norm := by
  classical
  let s := f.toFinsupp.support ∪ g.toFinsupp.support
  have hsub (u : TwistedFinsuppAlgebra α ω) (hs : u.toFinsupp.support ⊆ s) :
      u.l1Norm = ∑ x ∈ s, ‖u.toFinsupp x‖ :=
    Finset.sum_subset hs fun _ _ hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, norm_zero]
  calc (f + g).l1Norm ≤ ∑ x ∈ s, ‖(f + g).toFinsupp x‖ := by
        rw [l1Norm]; exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_add
          fun _ _ _ ↦ norm_nonneg _
    _ ≤ ∑ x ∈ s, (‖f.toFinsupp x‖ + ‖g.toFinsupp x‖) :=
        Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _
    _ = f.l1Norm + g.l1Norm := by
        rw [Finset.sum_add_distrib, ← hsub f Finset.subset_union_left,
          ← hsub g Finset.subset_union_right]

theorem l1Norm_smul (c : ℂ) (f : TwistedFinsuppAlgebra α ω) :
    (c • f).l1Norm = ‖c‖ * f.l1Norm := by
  rw [l1Norm, l1Norm, Finset.mul_sum, toFinsupp_smul, Finset.sum_subset Finsupp.support_smul]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finsupp.coe_smul, Pi.smul_apply, norm_smul]
  · intro _ _ hx; simp [Finsupp.notMem_support_iff.mp hx]

private lemma l1Norm_single_add_of_notMem {g : G} {a : A} {f : TwistedFinsuppAlgebra α ω}
    (hg : g ∉ f.toFinsupp.support) : (single g a + f).l1Norm = ‖a‖ + f.l1Norm := by
  classical
  by_cases ha : a = 0
  · subst ha; simp [single_zero]
  · have hdisj : Disjoint (Finsupp.single g a).support f.toFinsupp.support :=
      (Finset.disjoint_singleton_left.mpr hg).mono_left (Finsupp.support_single g ha).le
    have hsup : (single g a + f).toFinsupp.support = insert g f.toFinsupp.support := by
      rw [toFinsupp_add, toFinsupp_single, Finsupp.support_add_eq hdisj,
        Finsupp.support_single g ha, Finset.singleton_union]
    rw [l1Norm, hsup, Finset.sum_insert hg, toFinsupp_add, toFinsupp_single, Finsupp.add_apply,
      Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hg, add_zero, l1Norm]
    congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (fun h ↦ hg (by subst h; exact hx)), zero_add]

theorem l1Norm_star (f : TwistedFinsuppAlgebra α ω) : (star f).l1Norm = f.l1Norm := by
  induction f using induction_on with
  | h0 => simp
  | hstep g a f' hg _ ih =>
    have hgn : g⁻¹ ∉ (star f').toFinsupp.support := fun hm ↦ Finsupp.mem_support_iff.mp hm <| by
      rw [toFinsupp_star_apply, inv_inv, Finsupp.notMem_support_iff.mp hg, star_zero, map_zero,
        smul_zero]
    rw [star_add, l1Norm_single_add_of_notMem hg, star_single, l1Norm_single_add_of_notMem hgn,
      ih, norm_smul, Circle.norm_coe, one_mul, StarAlgEquiv.norm_map, norm_star]

theorem l1Norm_mul_le (f g : TwistedFinsuppAlgebra α ω) :
    (f * g).l1Norm ≤ f.l1Norm * g.l1Norm := by
  induction f using induction_on with
  | h0 => simp
  | hstep x a _ hx _ ihf =>
    rw [add_mul, l1Norm_single_add_of_notMem hx, add_mul]
    refine (l1Norm_add_le _ _).trans (add_le_add ?_ ihf); clear ihf
    induction g using induction_on with
    | h0 => simp
    | hstep y b _ hy _ ihg =>
      rw [mul_add, l1Norm_single_add_of_notMem hy, mul_add]
      refine (l1Norm_add_le _ _).trans (add_le_add ?_ ihg)
      rw [single_mul_single, l1Norm_single, norm_smul, Circle.norm_coe, one_mul]
      exact (norm_mul_le a (α x b)).trans_eq (by rw [StarAlgEquiv.norm_map])

/-- Bound every $C^*$-seminorm on `single g a` by `‖a‖`. -/
theorem cstarSeminorm_single_le (p : CStarSeminorm (TwistedFinsuppAlgebra α ω)) (g : G) (a : A) :
    p (single g a) ≤ ‖a‖ := by
  have hcoe : (((ω g⁻¹ g : Circle) : ℂ) * (((ω g⁻¹ g)⁻¹ : Circle) : ℂ)) = 1 := by
    rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hmul : star (single (α := α) (ω := ω) g a) * single g a =
      single 1 (α g⁻¹ (star a * a)) := by
    rw [star_single, single_mul_single, inv_mul_cancel]; congr 1
    rw [smul_mul_assoc, smul_smul, hcoe, one_smul, ← map_mul]
  have h1 : p (single 1 (α g⁻¹ (star a * a))) ≤ ‖α g⁻¹ (star a * a)‖ := by
    simpa only [CStarSeminorm.comp_apply, singleOneHom_apply] using
      (p.comp (singleOneHom α ω)).apply_le_norm (α g⁻¹ (star a * a))
  refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg a) ?_
  calc p (single g a) * p (single g a) = p (star (single g a) * single g a) :=
        (p.map_star_mul_self _).symm
    _ ≤ ‖α g⁻¹ (star a * a)‖ := by rw [hmul]; exact h1
    _ = ‖a‖ * ‖a‖ := by rw [StarAlgEquiv.norm_map, CStarRing.norm_star_mul_self]

/-- Every $C^*$-seminorm on `TwistedFinsuppAlgebra α ω` is dominated by `l1Norm`. -/
theorem cstarSeminorm_le_l1Norm (p : CStarSeminorm (TwistedFinsuppAlgebra α ω))
    (f : TwistedFinsuppAlgebra α ω) : p f ≤ f.l1Norm := by
  induction f using induction_on with
  | h0 => simp [p.map_zero]
  | hstep g a _ hg _ ih =>
    rw [l1Norm_single_add_of_notMem hg]
    exact (p.map_add_le_add _ _).trans (add_le_add (cstarSeminorm_single_le p g a) ih)

/-- **Main $C^*$-boundedness theorem**: `TwistedFinsuppAlgebra α ω` is $C^*$-bounded. -/
instance instIsCStarBounded : StarAlgebra.IsCStarBounded (TwistedFinsuppAlgebra α ω) :=
  .of_le l1Norm cstarSeminorm_le_l1Norm

end NonUnital

section Unital
variable {G A : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra A]

section UnitalInst
variable {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}

noncomputable instance instOne : One (TwistedFinsuppAlgebra α ω) := ⟨single (1 : G) (1 : A)⟩
@[simp, grind =] theorem one_def_single :
    (1 : TwistedFinsuppAlgebra α ω) = single (1 : G) (1 : A) := rfl

noncomputable instance instRing : Ring (TwistedFinsuppAlgebra α ω) where
  one_mul f := by
    induction f using induction_on with
    | h0 => rw [mul_zero]
    | hstep _ _ _ _ _ ih =>
      rw [mul_add, ih, one_def_single, single_mul_single, one_mul, ω.one_left, Circle.coe_one,
        one_smul, α.one_apply, one_mul]
  mul_one f := by
    induction f using induction_on with
    | h0 => rw [zero_mul]
    | hstep _ _ _ _ _ ih =>
      rw [add_mul, ih, one_def_single, single_mul_single, mul_one, ω.one_right, Circle.coe_one,
        one_smul, map_one, mul_one]

noncomputable instance instAlgebra : Algebra ℂ (TwistedFinsuppAlgebra α ω) :=
  Algebra.ofModule' (fun _ _ ↦ by rw [smul_mul_assoc, one_mul])
    (fun _ _ ↦ by rw [mul_smul_comm, mul_one])

end UnitalInst

variable (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)

/-- Unital embedding `A →⋆ₐ[ℂ] TwistedFinsuppAlgebra α ω` when `A` is unital. -/
noncomputable def singleOneAlgHom : A →⋆ₐ[ℂ] TwistedFinsuppAlgebra α ω where
  __ := singleOneHom α ω
  map_one' := singleOneHom_apply α ω (1 : A)
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, one_def_single]
    exact (singleOneHom_apply α ω (c • 1)).trans (single_smul 1 c 1)
@[simp, grind =] theorem singleOneAlgHom_apply (a : A) :
    singleOneAlgHom α ω a = single (1 : G) a := by
  rw [singleOneAlgHom]; exact singleOneHom_apply α ω a

/-- The canonical unitary generator `u_g = single g 1` in `TwistedFinsuppAlgebra α ω`. -/
noncomputable def unitaryGenFinsupp (g : G) : TwistedFinsuppAlgebra α ω := single g (1 : A)
@[simp, grind =] theorem unitaryGenFinsupp_def (g : G) :
    unitaryGenFinsupp α ω g = single g (1 : A) := by rw [unitaryGenFinsupp]
theorem unitaryGenFinsupp_one :
    unitaryGenFinsupp α ω (1 : G) = 1 := by rw [unitaryGenFinsupp_def, one_def_single]
theorem unitaryGenFinsupp_mul (g h : G) :
    unitaryGenFinsupp α ω g * unitaryGenFinsupp α ω h =
      ((ω g h : Circle) : ℂ) • unitaryGenFinsupp α ω (g * h) := by
  rw [unitaryGenFinsupp_def, unitaryGenFinsupp_def, single_mul_single, map_one, mul_one,
    unitaryGenFinsupp_def, single_smul]
theorem star_unitaryGenFinsupp (g : G) :
    star (unitaryGenFinsupp α ω g) =
      (((ω g g⁻¹)⁻¹ : Circle) : ℂ) • unitaryGenFinsupp α ω g⁻¹ := by
  rw [unitaryGenFinsupp_def, star_single, star_one, map_one, unitaryGenFinsupp_def, single_smul]
  congr 2; rw [ω.inv_mul_eq]
theorem unitaryGenFinsupp_mem_unitary (g : G) :
    unitaryGenFinsupp α ω g ∈ unitary (TwistedFinsuppAlgebra α ω) := by
  rw [Unitary.mem_iff, star_unitaryGenFinsupp, smul_mul_assoc, mul_smul_comm,
    unitaryGenFinsupp_mul, unitaryGenFinsupp_mul, inv_mul_cancel, mul_inv_cancel,
    unitaryGenFinsupp_one]
  simp only [smul_smul, ← Circle.coe_mul, ← ω.inv_mul_eq g, inv_mul_cancel, Circle.coe_one,
    one_smul, and_self]

end Unital
end TwistedFinsuppAlgebra

/-! ### Section 3: Full Discrete Twisted Crossed Product -/

/-- The **full discrete twisted crossed product** $A \rtimes_{\alpha,\omega} G$, defined as the
universal enveloping $C^*$-algebra of `TwistedFinsuppAlgebra α ω`. -/
@[expose] def TwistedDiscreteCrossedProduct {G A : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G) : Type _ :=
  StarAlgebra.EnvelopingCStarAlgebra (TwistedFinsuppAlgebra α ω)

namespace TwistedDiscreteCrossedProduct

section NonUnital
variable {G A : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]

section Explicit
variable (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)

noncomputable instance instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (TwistedDiscreteCrossedProduct α ω) :=
  inferInstanceAs <|
    NonUnitalCStarAlgebra (StarAlgebra.EnvelopingCStarAlgebra (TwistedFinsuppAlgebra α ω))

/-- Canonical non-unital $*$-homomorphism into `TwistedDiscreteCrossedProduct α ω`. -/
noncomputable def of : TwistedFinsuppAlgebra α ω →⋆ₙₐ[ℂ] TwistedDiscreteCrossedProduct α ω :=
  StarAlgebra.toEnvelopingNonUnital (TwistedFinsuppAlgebra α ω)
theorem of_def :
    of α ω = StarAlgebra.toEnvelopingNonUnital (TwistedFinsuppAlgebra α ω) := by rw [of]

/-- Canonical non-unital $*$-homomorphism `inl : A →⋆ₙₐ[ℂ] TwistedDiscreteCrossedProduct α ω`. -/
noncomputable def inl : A →⋆ₙₐ[ℂ] TwistedDiscreteCrossedProduct α ω :=
  (of α ω).comp (TwistedFinsuppAlgebra.singleOneHom α ω)
theorem inl_def :
    inl α ω = (of α ω).comp (TwistedFinsuppAlgebra.singleOneHom α ω) := by rw [inl]
theorem inl_apply (a : A) :
    inl α ω a = of α ω (TwistedFinsuppAlgebra.single (1 : G) a) := by rw [inl]; simp

theorem norm_of_le_l1Norm (f : TwistedFinsuppAlgebra α ω) : ‖of α ω f‖ ≤ f.l1Norm := by
  change ‖StarAlgebra.toEnvelopingNonUnital (TwistedFinsuppAlgebra α ω) f‖ ≤ f.l1Norm
  rw [StarAlgebra.norm_toEnvelopingNonUnital]
  exact StarAlgebra.envelopingSeminorm_le_iff.mpr fun p ↦
    TwistedFinsuppAlgebra.cstarSeminorm_le_l1Norm p f

theorem denseRange_of : DenseRange (of α ω) :=
  StarAlgebra.denseRange_toEnvelopingNonUnital (A := TwistedFinsuppAlgebra α ω)

end Explicit

section Implicit
variable {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}

@[elab_as_elim]
theorem induction_on {motive : TwistedDiscreteCrossedProduct α ω → Prop}
    (x : TwistedDiscreteCrossedProduct α ω) (hclosed : IsClosed {x | motive x})
    (ih : ∀ f : TwistedFinsuppAlgebra α ω, motive (of α ω f)) : motive x := by
  rw [of] at ih; exact CStarSeminorm.completion_induction_on x hclosed ih

@[ext] theorem starAlgHom_ext {B : Type*} [NonUnitalCStarAlgebra B]
    {φ ψ : TwistedDiscreteCrossedProduct α ω →⋆ₙₐ[ℂ] B}
    (h : φ.comp (of α ω) = ψ.comp (of α ω)) : φ = ψ := by
  rw [of] at h; exact StarAlgebra.envelopingNonUnital_hom_ext h

/-- **Universal property (non-unital)**. -/
noncomputable def nonUnitalLiftEquiv {B : Type*} [NonUnitalCStarAlgebra B] :
    (TwistedDiscreteCrossedProduct α ω →⋆ₙₐ[ℂ] B) ≃ (TwistedFinsuppAlgebra α ω →⋆ₙₐ[ℂ] B) :=
  StarAlgebra.envelopingNonUnitalLiftEquiv
@[simp, grind =] theorem nonUnitalLiftEquiv_apply {B : Type*} [NonUnitalCStarAlgebra B]
    (g : TwistedDiscreteCrossedProduct α ω →⋆ₙₐ[ℂ] B) (f : TwistedFinsuppAlgebra α ω) :
    nonUnitalLiftEquiv g f = g (of α ω f) := by rw [nonUnitalLiftEquiv, of]; rfl
@[simp, grind =] theorem nonUnitalLiftEquiv_symm_apply {B : Type*} [NonUnitalCStarAlgebra B]
    (f : TwistedFinsuppAlgebra α ω →⋆ₙₐ[ℂ] B) (x : TwistedFinsuppAlgebra α ω) :
    nonUnitalLiftEquiv.symm f (of α ω x) = f x := by
  rw [nonUnitalLiftEquiv, of]; exact StarAlgebra.envelopingNonUnitalLiftEquiv_symm_apply f x
@[simp] theorem nonUnitalLiftEquiv_symm_comp {B : Type*} [NonUnitalCStarAlgebra B]
    (f : TwistedFinsuppAlgebra α ω →⋆ₙₐ[ℂ] B) :
    (nonUnitalLiftEquiv.symm f).comp (of α ω) = f := by
  rw [nonUnitalLiftEquiv, of]; exact StarAlgebra.envelopingNonUnitalLiftEquiv_symm_comp f

end Implicit
end NonUnital

section Unital
variable {G A : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra A]

section Explicit
variable (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)

noncomputable instance instCStarAlgebra : CStarAlgebra (TwistedDiscreteCrossedProduct α ω) :=
  inferInstanceAs <|
    CStarAlgebra (StarAlgebra.EnvelopingCStarAlgebra (TwistedFinsuppAlgebra α ω))

/-- Canonical unital $*$-homomorphism into `TwistedDiscreteCrossedProduct α ω`. -/
noncomputable def ofAlgHom : TwistedFinsuppAlgebra α ω →⋆ₐ[ℂ] TwistedDiscreteCrossedProduct α ω :=
  StarAlgebra.toEnveloping (TwistedFinsuppAlgebra α ω)
theorem ofAlgHom_def :
    ofAlgHom α ω = StarAlgebra.toEnveloping (TwistedFinsuppAlgebra α ω) := by rw [ofAlgHom]
theorem toNonUnitalStarAlgHom_ofAlgHom :
    (ofAlgHom α ω).toNonUnitalStarAlgHom = of α ω := by rw [ofAlgHom, of]; rfl
@[simp, grind =] theorem ofAlgHom_apply (x : TwistedFinsuppAlgebra α ω) :
    ofAlgHom α ω x = of α ω x := by rw [ofAlgHom, of]; rfl

/-- Canonical unital embedding `inlAlgHom : A →⋆ₐ[ℂ] TwistedDiscreteCrossedProduct α ω`. -/
noncomputable def inlAlgHom : A →⋆ₐ[ℂ] TwistedDiscreteCrossedProduct α ω :=
  (ofAlgHom α ω).comp (TwistedFinsuppAlgebra.singleOneAlgHom α ω)
theorem inlAlgHom_def :
    inlAlgHom α ω = (ofAlgHom α ω).comp (TwistedFinsuppAlgebra.singleOneAlgHom α ω) := by
  rw [inlAlgHom]
@[simp, grind =] theorem inlAlgHom_apply (a : A) : inlAlgHom α ω a = inl α ω a := by
  rw [inlAlgHom, StarAlgHom.comp_apply, TwistedFinsuppAlgebra.singleOneAlgHom_apply, inl_apply,
    ofAlgHom_apply]

end Explicit

section Implicit
variable {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}

@[ext] theorem unitalStarAlgHom_ext {B : Type*} [CStarAlgebra B]
    {φ ψ : TwistedDiscreteCrossedProduct α ω →⋆ₐ[ℂ] B}
    (h : φ.comp (ofAlgHom α ω) = ψ.comp (ofAlgHom α ω)) : φ = ψ := by
  rw [ofAlgHom] at h; exact StarAlgebra.enveloping_hom_ext h

/-- **Universal property (unital)**. -/
noncomputable def liftEquiv {B : Type*} [CStarAlgebra B] :
    (TwistedDiscreteCrossedProduct α ω →⋆ₐ[ℂ] B) ≃ (TwistedFinsuppAlgebra α ω →⋆ₐ[ℂ] B) :=
  StarAlgebra.envelopingLiftEquiv
@[simp, grind =] theorem liftEquiv_apply {B : Type*} [CStarAlgebra B]
    (g : TwistedDiscreteCrossedProduct α ω →⋆ₐ[ℂ] B) (f : TwistedFinsuppAlgebra α ω) :
    liftEquiv g f = g (ofAlgHom α ω f) := by rw [liftEquiv, ofAlgHom]; rfl
@[simp, grind =] theorem liftEquiv_symm_apply {B : Type*} [CStarAlgebra B]
    (f : TwistedFinsuppAlgebra α ω →⋆ₐ[ℂ] B) (x : TwistedFinsuppAlgebra α ω) :
    liftEquiv.symm f (of α ω x) = f x := by
  rw [← ofAlgHom_apply, liftEquiv, ofAlgHom]; exact StarAlgebra.envelopingLiftEquiv_symm_apply f x
@[simp] theorem liftEquiv_symm_comp {B : Type*} [CStarAlgebra B]
    (f : TwistedFinsuppAlgebra α ω →⋆ₐ[ℂ] B) :
    (liftEquiv.symm f).comp (ofAlgHom α ω) = f := by
  rw [liftEquiv, ofAlgHom]; exact StarAlgebra.envelopingLiftEquiv_symm_comp f

end Implicit

section Generators
variable (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)

/-- Canonical unitary generator `u_g` in `TwistedDiscreteCrossedProduct α ω` (unital `A`). -/
noncomputable def unitaryGen (g : G) : unitary (TwistedDiscreteCrossedProduct α ω) :=
  ⟨ofAlgHom α ω (TwistedFinsuppAlgebra.unitaryGenFinsupp α ω g), by
    have hm := TwistedFinsuppAlgebra.unitaryGenFinsupp_mem_unitary α ω g
    rw [Unitary.mem_iff] at hm ⊢
    refine ⟨?_, ?_⟩ <;> simp only [← map_star, ← map_mul, hm.1, hm.2, map_one]⟩
theorem unitaryGen_coe_eq (g : G) :
    (unitaryGen α ω g : TwistedDiscreteCrossedProduct α ω) =
      of α ω (TwistedFinsuppAlgebra.single g (1 : A)) := by
  change ofAlgHom α ω (TwistedFinsuppAlgebra.unitaryGenFinsupp α ω g) = _
  rw [TwistedFinsuppAlgebra.unitaryGenFinsupp_def, ofAlgHom_apply]
@[simp] theorem unitaryGen_one :
    (unitaryGen α ω (1 : G) : TwistedDiscreteCrossedProduct α ω) = 1 := by
  rw [unitaryGen_coe_eq, ← TwistedFinsuppAlgebra.one_def_single, ← ofAlgHom_apply, map_one]

/-- Projective multiplication law `u_g u_h = ω(g, h) u_{gh}`. -/
theorem unitaryGen_mul (g h : G) :
    (unitaryGen α ω g : TwistedDiscreteCrossedProduct α ω) * unitaryGen α ω h =
      ((ω g h : Circle) : ℂ) • (unitaryGen α ω (g * h) : TwistedDiscreteCrossedProduct α ω) := by
  rw [unitaryGen_coe_eq, unitaryGen_coe_eq, unitaryGen_coe_eq, ← map_mul, ← map_smul]
  exact congrArg (of α ω) (TwistedFinsuppAlgebra.unitaryGenFinsupp_mul α ω g h)

/-- Adjoint formula `u_g^* = ω(g, g⁻¹)⁻¹ u_{g⁻¹}`. -/
theorem star_unitaryGen (g : G) :
    star (unitaryGen α ω g : TwistedDiscreteCrossedProduct α ω) =
      (((ω g g⁻¹)⁻¹ : Circle) : ℂ) •
        (unitaryGen α ω g⁻¹ : TwistedDiscreteCrossedProduct α ω) := by
  rw [unitaryGen_coe_eq, unitaryGen_coe_eq, ← map_star, ← map_smul]
  exact congrArg (of α ω) (TwistedFinsuppAlgebra.star_unitaryGenFinsupp α ω g)

theorem of_single_eq (g : G) (a : A) :
    of α ω (TwistedFinsuppAlgebra.single g a) = inl α ω a * unitaryGen α ω g := by
  rw [inl_apply, unitaryGen_coe_eq, ← map_mul]; congr 1
  rw [TwistedFinsuppAlgebra.single_mul_single, one_mul, ω.one_left, Circle.coe_one, one_smul,
    α.one_apply, mul_one]
theorem unitaryGen_mul_inl (g : G) (a : A) :
    (unitaryGen α ω g : TwistedDiscreteCrossedProduct α ω) * inl α ω a =
      inl α ω (α g a) * unitaryGen α ω g := by
  rw [← of_single_eq, unitaryGen_coe_eq, inl_apply, ← map_mul]; congr 1
  rw [TwistedFinsuppAlgebra.single_mul_single, mul_one, ω.one_right, Circle.coe_one, one_smul,
    one_mul]
theorem inl_action_mul_unitaryGen (g : G) (a : A) :
    (unitaryGen α ω g : TwistedDiscreteCrossedProduct α ω) * inl α ω a *
        star (unitaryGen α ω g : TwistedDiscreteCrossedProduct α ω) = inl α ω (α g a) := by
  rw [unitaryGen_mul_inl, mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self, mul_one]

end Generators
end Unital
end TwistedDiscreteCrossedProduct

/-! ### Section 4: Covariant Representations, Regular Representations, and Reduced Algebra -/

/-- A **twisted covariant representation** of `(A, G, α, ω)` on a complex Hilbert space `H`. -/
@[ext] structure TwistedCovariantRep {G A : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- Coefficient non-unital $*$-representation of `A`. -/
  coeff : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)
  /-- Projective unitary representation of `G`. -/
  unitaryRep : G → unitary (H →L[ℂ] H)
  /-- Projective cocycle multiplication law `u_g u_h = ω(g, h) u_{gh}`. -/
  proj_mul : ∀ g h : G, (unitaryRep g : H →L[ℂ] H) * unitaryRep h =
    ((ω g h : Circle) : ℂ) • (unitaryRep (g * h) : H →L[ℂ] H)
  /-- Covariance relation `coeff (α_g(a)) = u_g * coeff a * star u_g`. -/
  covariance : ∀ (g : G) (a : A),
    coeff (α g a) = (unitaryRep g : H →L[ℂ] H) * coeff a * star (unitaryRep g : H →L[ℂ] H)

namespace TwistedCovariantRep

section Basic
variable {G A H : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

@[simp] theorem unitaryRep_one (ρ : TwistedCovariantRep α ω H) :
    (ρ.unitaryRep (1 : G) : H →L[ℂ] H) = 1 := by
  have h1 : (ρ.unitaryRep 1 : H →L[ℂ] H) * ρ.unitaryRep 1 = ρ.unitaryRep 1 := by
    simpa only [mul_one, ω.one_left, Circle.coe_one, one_smul] using ρ.proj_mul 1 1
  exact (Unitary.mul_right_inj (ρ.unitaryRep 1)).mp (h1.trans (mul_one _).symm)

theorem star_unitaryRep (ρ : TwistedCovariantRep α ω H) (g : G) :
    star (ρ.unitaryRep g : H →L[ℂ] H) =
      (((ω g g⁻¹)⁻¹ : Circle) : ℂ) • (ρ.unitaryRep g⁻¹ : H →L[ℂ] H) := by
  have h1 : (ρ.unitaryRep g : H →L[ℂ] H) *
      ((((ω g g⁻¹)⁻¹ : Circle) : ℂ) • (ρ.unitaryRep g⁻¹ : H →L[ℂ] H)) = 1 := by
    rw [mul_smul_comm, ρ.proj_mul, mul_inv_cancel, ρ.unitaryRep_one, smul_smul,
      ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  exact (Unitary.mul_right_inj (ρ.unitaryRep g)).mp
    ((Unitary.coe_mul_star_self (ρ.unitaryRep g)).trans h1.symm)

theorem unitaryRep_mul_coeff (ρ : TwistedCovariantRep α ω H) (g : G) (a : A) :
    (ρ.unitaryRep g : H →L[ℂ] H) * ρ.coeff a = ρ.coeff (α g a) * ρ.unitaryRep g := by
  rw [ρ.covariance, mul_assoc, mul_assoc, Unitary.coe_star_mul_self, mul_one]

/-- Integrated non-unital $*$-representation of `TwistedFinsuppAlgebra α ω` attached to `ρ`. -/
noncomputable def integratedFinsupp (ρ : TwistedCovariantRep α ω H) :
    TwistedFinsuppAlgebra α ω →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  let F (f : TwistedFinsuppAlgebra α ω) : H →L[ℂ] H :=
    f.toFinsupp.sum fun g a ↦ ρ.coeff a * (ρ.unitaryRep g : H →L[ℂ] H)
  have hsingle (g : G) (a : A) :
      F (TwistedFinsuppAlgebra.single g a) = ρ.coeff a * (ρ.unitaryRep g : H →L[ℂ] H) := by
    dsimp [F]; rw [TwistedFinsuppAlgebra.toFinsupp_single, Finsupp.sum_single_index (by simp)]
  have hadd (f g : TwistedFinsuppAlgebra α ω) : F (f + g) = F f + F g :=
    Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by simp [map_add, add_mul]
  { toFun := F
    map_smul' c f := by
      dsimp [F]; rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only; simp [map_smul]
    map_zero' := by simp [F]
    map_add' := hadd
    map_mul' f g := by
      induction f using TwistedFinsuppAlgebra.induction_on with
      | h0 => simp [F]
      | hstep x a _ _ _ ihf =>
        rw [add_mul, hadd, hadd, add_mul, ihf]; congr 1; clear ihf
        induction g using TwistedFinsuppAlgebra.induction_on with
        | h0 => simp [F]
        | hstep y b _ _ _ ihg =>
          rw [mul_add, hadd, hadd, mul_add, ihg]; congr 1
          rw [TwistedFinsuppAlgebra.single_mul_single, hsingle, hsingle, hsingle, map_smul,
            smul_mul_assoc, map_mul, mul_assoc (ρ.coeff a), mul_assoc (ρ.coeff a),
            ← mul_smul_comm, ← mul_smul_comm, ← ρ.proj_mul, ← mul_assoc (ρ.coeff (α x b)),
            ← ρ.unitaryRep_mul_coeff, mul_assoc]
    map_star' f := by
      induction f using TwistedFinsuppAlgebra.induction_on with
      | h0 => simp [F]
      | hstep x a _ _ _ ih =>
        rw [star_add, hadd, hadd, star_add, ih]; congr 1
        rw [TwistedFinsuppAlgebra.star_single, hsingle, hsingle, map_smul, smul_mul_assoc,
          star_mul, ← StarHomClass.map_star ρ.coeff, ρ.star_unitaryRep, ω.inv_mul_eq x,
          smul_mul_assoc, ρ.unitaryRep_mul_coeff] }

theorem integratedFinsupp_apply (ρ : TwistedCovariantRep α ω H)
    (f : TwistedFinsuppAlgebra α ω) :
    ρ.integratedFinsupp f =
      f.toFinsupp.sum fun g a ↦ ρ.coeff a * (ρ.unitaryRep g : H →L[ℂ] H) := by
  rw [integratedFinsupp]; rfl

@[simp] theorem integratedFinsupp_single (ρ : TwistedCovariantRep α ω H) (g : G) (a : A) :
    ρ.integratedFinsupp (TwistedFinsuppAlgebra.single g a) =
      ρ.coeff a * (ρ.unitaryRep g : H →L[ℂ] H) := by
  change (TwistedFinsuppAlgebra.single g a).toFinsupp.sum
    (fun s b ↦ ρ.coeff b * (ρ.unitaryRep s : H →L[ℂ] H)) = _
  rw [TwistedFinsuppAlgebra.toFinsupp_single, Finsupp.sum_single_index (by simp)]

/-- Integrated non-unital $*$-representation of `TwistedDiscreteCrossedProduct α ω`. -/
noncomputable def integrated (ρ : TwistedCovariantRep α ω H) :
    TwistedDiscreteCrossedProduct α ω →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  TwistedDiscreteCrossedProduct.nonUnitalLiftEquiv.symm ρ.integratedFinsupp
@[simp] theorem integrated_of (ρ : TwistedCovariantRep α ω H) (f : TwistedFinsuppAlgebra α ω) :
    ρ.integrated (TwistedDiscreteCrossedProduct.of α ω f) = ρ.integratedFinsupp f := by
  rw [integrated]; exact TwistedDiscreteCrossedProduct.nonUnitalLiftEquiv_symm_apply _ _
@[simp] theorem integrated_comp_of (ρ : TwistedCovariantRep α ω H) :
    ρ.integrated.comp (TwistedDiscreteCrossedProduct.of α ω) = ρ.integratedFinsupp := by
  rw [integrated]; exact TwistedDiscreteCrossedProduct.nonUnitalLiftEquiv_symm_comp _
@[simp] theorem integrated_inl (ρ : TwistedCovariantRep α ω H) (a : A) :
    ρ.integrated (TwistedDiscreteCrossedProduct.inl α ω a) = ρ.coeff a := by
  rw [TwistedDiscreteCrossedProduct.inl_apply, integrated_of, integratedFinsupp_single,
    ρ.unitaryRep_one, mul_one]

@[simp] theorem integrated_unitaryGen {A : Type*} [CStarAlgebra A]
    {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}
    (ρ : TwistedCovariantRep α ω H) (h1 : ρ.coeff 1 = 1) (g : G) :
    ρ.integrated (TwistedDiscreteCrossedProduct.unitaryGen α ω g :
        TwistedDiscreteCrossedProduct α ω) = (ρ.unitaryRep g : H →L[ℂ] H) := by
  rw [TwistedDiscreteCrossedProduct.unitaryGen_coe_eq, integrated_of, integratedFinsupp_single,
    h1, one_mul]

/-- Integrated unital $*$-representation when `A` and `ρ.coeff` are unital (`ρ.coeff 1 = 1`). -/
noncomputable def integratedAlgHom {A : Type*} [CStarAlgebra A]
    {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}
    (ρ : TwistedCovariantRep α ω H) (h1 : ρ.coeff 1 = 1) :
    TwistedDiscreteCrossedProduct α ω →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  have h1' : ρ.integrated 1 = 1 := by
    rw [← TwistedDiscreteCrossedProduct.unitaryGen_one α ω,
      TwistedDiscreteCrossedProduct.unitaryGen_coe_eq, integrated_of, integratedFinsupp_single,
      h1, ρ.unitaryRep_one, mul_one]
  { toFun := ρ.integrated
    map_one' := h1', map_mul' := map_mul ρ.integrated, map_zero' := map_zero ρ.integrated
    map_add' := map_add ρ.integrated, map_star' := map_star ρ.integrated
    commutes' c := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1', Algebra.algebraMap_eq_smul_one] }

theorem toNonUnitalStarAlgHom_integratedAlgHom {A : Type*} [CStarAlgebra A]
    {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}
    (ρ : TwistedCovariantRep α ω H) (h1 : ρ.coeff 1 = 1) :
    (ρ.integratedAlgHom h1).toNonUnitalStarAlgHom = ρ.integrated := by
  rw [integratedAlgHom]; rfl

@[simp] theorem integratedAlgHom_apply {A : Type*} [CStarAlgebra A]
    {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}
    (ρ : TwistedCovariantRep α ω H) (h1 : ρ.coeff 1 = 1)
    (x : TwistedDiscreteCrossedProduct α ω) :
    ρ.integratedAlgHom h1 x = ρ.integrated x := by
  rw [integratedAlgHom]; rfl

theorem integratedAlgHom_unitaryGen {A : Type*} [CStarAlgebra A]
    {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G}
    (ρ : TwistedCovariantRep α ω H) (h1 : ρ.coeff 1 = 1) (g : G) :
    ρ.integratedAlgHom h1 (TwistedDiscreteCrossedProduct.unitaryGen α ω g :
        TwistedDiscreteCrossedProduct α ω) = (ρ.unitaryRep g : H →L[ℂ] H) := by
  rw [integratedAlgHom_apply, ρ.integrated_unitaryGen h1 g]

end Basic

private noncomputable def lpHilbertWeightedShift {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (σ : G ≃ G) (u : G → Circle) :
    lp (fun _ : G ↦ H) 2 →ₗᵢ[ℂ] lp (fun _ : G ↦ H) 2 where
  toFun ξ := ⟨fun t ↦ ((u t : Circle) : ℂ) • ξ (σ t), by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    change Memℓp (fun t ↦ ((u t : Circle) : ℂ) • ξ (σ t)) 2; rw [memℓp_gen_iff hp]
    exact (σ.summable_iff.mpr ((lp.memℓp ξ).summable hp)).congr fun t ↦ by
      change ‖ξ (σ t)‖ ^ _ = ‖((u t : Circle) : ℂ) • ξ (σ t)‖ ^ _
      rw [norm_smul, Circle.norm_coe, one_mul]⟩
  map_add' _ _ := by ext t; exact smul_add _ _ _
  map_smul' c _ := by ext t; exact smul_comm _ c _
  norm_map' ξ := by
    have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    refine Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only; rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    change ∑' t, ‖((u t : Circle) : ℂ) • ξ (σ t)‖ ^ (2 : ENNReal).toReal = _
    simp_rw [norm_smul, Circle.norm_coe, one_mul]
    exact σ.tsum_eq fun t ↦ ‖ξ t‖ ^ (2 : ENNReal).toReal

private noncomputable def lpHilbertDiagCLM {G H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (φ : G → (H →L[ℂ] H)) (C : ℝ) (hC : 0 ≤ C)
    (hφ : ∀ t, ‖φ t‖ ≤ C) : lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2 :=
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hle (ξ : lp (fun _ : G ↦ H) 2) (t : G) :
      ‖φ t (ξ t)‖ ^ (2 : ENNReal).toReal ≤
        C ^ (2 : ENNReal).toReal * ‖ξ t‖ ^ (2 : ENNReal).toReal :=
    (Real.rpow_le_rpow (norm_nonneg _) (((φ t).le_opNorm (ξ t)).trans
      (mul_le_mul_of_nonneg_right (hφ t) (norm_nonneg _))) hp.le).trans_eq
      (Real.mul_rpow hC (norm_nonneg _))
  have hmem (ξ : lp (fun _ : G ↦ H) 2) : Memℓp (fun t ↦ φ t (ξ t)) 2 :=
    (memℓp_gen_iff hp).mpr <| Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hle ξ)
      (((lp.memℓp ξ).summable hp).mul_left _)
  LinearMap.mkContinuous
    { toFun ξ := ⟨fun t ↦ φ t (ξ t), hmem ξ⟩
      map_add' _ _ := by ext t; exact map_add (φ t) _ _
      map_smul' c _ := by ext t; exact map_smul (φ t) c _ }
    C fun ξ ↦ (Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)) hp).mp <| by
      rw [lp.norm_rpow_eq_tsum hp, Real.mul_rpow hC (norm_nonneg _), lp.norm_rpow_eq_tsum hp,
        ← tsum_mul_left]
      exact ((hmem ξ).summable hp).tsum_le_tsum (hle ξ) (((lp.memℓp ξ).summable hp).mul_left _)

private lemma lpHilbertWeightedShift_unitary {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : G → (lp (fun _ : G ↦ H) 2 →ₗᵢ[ℂ] lp (fun _ : G ↦ H) 2))
    (ω : GroupTwoCocycle G) (h1 : (L 1).toContinuousLinearMap = 1)
    (hmul : ∀ g h : G, (L g).toContinuousLinearMap * (L h).toContinuousLinearMap =
      ((ω g h : Circle) : ℂ) • (L (g * h)).toContinuousLinearMap) (g : G) :
    (L g).toContinuousLinearMap ∈ unitary (lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) := by
  set T := (((ω g g⁻¹)⁻¹ : Circle) : ℂ) • (L g⁻¹).toContinuousLinearMap
  have hmulR : (L g).toContinuousLinearMap * T = 1 := by
    rw [mul_smul_comm, hmul, mul_inv_cancel, h1, smul_smul, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one, one_smul]
  have hstar : star (L g).toContinuousLinearMap = T := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro y x
    calc ⟪T y, x⟫_ℂ = ⟪L g (T y), L g x⟫_ℂ := ((L g).inner_map_map _ _).symm
      _ = ⟪((L g).toContinuousLinearMap * T) y, (L g).toContinuousLinearMap x⟫_ℂ := rfl
      _ = ⟪y, (L g).toContinuousLinearMap x⟫_ℂ := by rw [hmulR]; rfl
  refine ⟨?_, by rw [hstar]; exact hmulR⟩
  rw [hstar, smul_mul_assoc, hmul, inv_mul_cancel, h1, smul_smul, ← Circle.coe_mul,
    ← ω.inv_mul_eq, inv_mul_cancel, Circle.coe_one, one_smul]

section RegularReps
variable {G A H : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def regularDiagCoeff (α : TauCeti.CStarAction G A)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (s : G → G) :
    A →⋆ₙₐ[ℂ] (lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) where
  toFun a := lpHilbertDiagCLM (fun t ↦ π (α (s t) a)) ‖a‖ (norm_nonneg a) fun t ↦
    (StarAlgebra.norm_starHom_le_norm π (α (s t) a)).trans_eq (StarAlgEquiv.norm_map _ _)
  map_smul' c a := by ext ξ t; simp [lpHilbertDiagCLM, lp.coeFn_smul]
  map_zero' := by ext ξ t; simp [lpHilbertDiagCLM]
  map_add' a b := by
    ext ξ t; change π (α (s t) (a + b)) (ξ t) = π (α (s t) a) (ξ t) + π (α (s t) b) (ξ t)
    rw [map_add, map_add, add_apply]
  map_mul' a b := by ext ξ t; simp [lpHilbertDiagCLM]
  map_star' a := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]; intro ξ η
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun t ↦ ?_
    change ⟪π (α (s t) (star a)) (ξ t), η t⟫_ℂ = ⟪ξ t, π (α (s t) a) (η t)⟫_ℂ
    rw [map_star, StarHomClass.map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

private noncomputable def mkRegularRep (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (s : G → G)
    (L : G → (lp (fun _ : G ↦ H) 2 →ₗᵢ[ℂ] lp (fun _ : G ↦ H) 2))
    (h1 : (L 1).toContinuousLinearMap = 1)
    (hmul : ∀ g h : G, (L g).toContinuousLinearMap * (L h).toContinuousLinearMap =
      ((ω g h : Circle) : ℂ) • (L (g * h)).toContinuousLinearMap)
    (hcomm : ∀ g a, regularDiagCoeff α π s (α g a) * (L g).toContinuousLinearMap =
      (L g).toContinuousLinearMap * regularDiagCoeff α π s a) :
    TwistedCovariantRep α ω (lp (fun _ : G ↦ H) 2) where
  coeff := regularDiagCoeff α π s
  unitaryRep u := ⟨(L u).toContinuousLinearMap, lpHilbertWeightedShift_unitary L ω h1 hmul u⟩
  proj_mul := hmul
  covariance g a := by
    have hu := Unitary.mul_star_self_of_mem (lpHilbertWeightedShift_unitary L ω h1 hmul g)
    rw [← mul_one (regularDiagCoeff α π s (α g a)), ← hu, ← mul_assoc, hcomm g a]

section RegularAPI
variable (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

/-- **Right regular twisted covariant representation** on $\ell^2(G, H)$. -/
noncomputable def rightRegularRep : TwistedCovariantRep α ω (lp (fun _ : G ↦ H) 2) :=
  mkRegularRep α ω π id (fun s ↦ lpHilbertWeightedShift (Equiv.mulRight s) (fun t ↦ ω t s))
    (by ext ξ t; change ((ω t 1 : Circle) : ℂ) • ξ (t * 1) = ξ t; simp)
    (fun g h ↦ by
      ext ξ t
      change ((ω t g : Circle) : ℂ) • (((ω (t * g) h : Circle) : ℂ) • ξ (t * g * h)) =
        ((ω g h : Circle) : ℂ) • (((ω t (g * h) : Circle) : ℂ) • ξ (t * (g * h)))
      rw [smul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul, ω.cocycle t g h, mul_assoc])
    fun g a ↦ by
      ext ξ t
      change π (α t (α g a)) (((ω t g : Circle) : ℂ) • ξ (t * g)) =
        ((ω t g : Circle) : ℂ) • π (α (t * g) a) (ξ (t * g))
      rw [map_smul, α.mul_apply]

@[simp] theorem rightRegularRep_coeff_apply (a : A) (ξ : lp (fun _ : G ↦ H) 2) (t : G) :
    ((rightRegularRep α ω π).coeff a ξ) t = π (α t a) (ξ t) := by
  rw [rightRegularRep, mkRegularRep]; rfl
@[simp] theorem rightRegularRep_unitaryRep_apply (s : G) (ξ : lp (fun _ : G ↦ H) 2) (t : G) :
    ((rightRegularRep α ω π).unitaryRep s :
      lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) ξ t =
      ((ω t s : Circle) : ℂ) • ξ (t * s) := by
  rw [rightRegularRep, mkRegularRep]; rfl

/-- **Left regular twisted covariant representation** on $\ell^2(G, H)$. -/
noncomputable def leftRegularRep : TwistedCovariantRep α ω (lp (fun _ : G ↦ H) 2) :=
  mkRegularRep α ω π Inv.inv
    (fun s ↦ lpHilbertWeightedShift (Equiv.mulLeft s⁻¹) (fun t ↦ ω s (s⁻¹ * t)))
    (by ext ξ t; change ((ω 1 (1⁻¹ * t) : Circle) : ℂ) • ξ (1⁻¹ * t) = ξ t; simp)
    (fun g h ↦ by
      ext ξ t
      change ((ω g (g⁻¹ * t) : Circle) : ℂ) •
          (((ω h (h⁻¹ * (g⁻¹ * t)) : Circle) : ℂ) • ξ (h⁻¹ * (g⁻¹ * t))) =
        ((ω g h : Circle) : ℂ) •
          (((ω (g * h) ((g * h)⁻¹ * t) : Circle) : ℂ) • ξ ((g * h)⁻¹ * t))
      have hcoc : ω g (g⁻¹ * t) * ω h ((g * h)⁻¹ * t) = ω g h * ω (g * h) ((g * h)⁻¹ * t) := by
        have hc := ω.cocycle g h ((g * h)⁻¹ * t)
        rw [show h * ((g * h)⁻¹ * t) = g⁻¹ * t by
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_left]] at hc
        rw [mul_comm (ω g (g⁻¹ * t)), ← hc]
      rw [show h⁻¹ * (g⁻¹ * t) = (g * h)⁻¹ * t by rw [mul_inv_rev, mul_assoc],
        smul_smul, smul_smul, ← Circle.coe_mul, ← Circle.coe_mul, hcoc])
    fun g a ↦ by
      ext ξ t
      change π (α t⁻¹ (α g a)) (((ω g (g⁻¹ * t) : Circle) : ℂ) • ξ (g⁻¹ * t)) =
        ((ω g (g⁻¹ * t) : Circle) : ℂ) • π (α (g⁻¹ * t)⁻¹ a) (ξ (g⁻¹ * t))
      rw [map_smul, ← α.mul_apply, mul_inv_rev, inv_inv]

@[simp] theorem leftRegularRep_coeff_apply (a : A) (ξ : lp (fun _ : G ↦ H) 2) (t : G) :
    ((leftRegularRep α ω π).coeff a ξ) t = π (α t⁻¹ a) (ξ t) := by
  rw [leftRegularRep, mkRegularRep]; rfl
@[simp] theorem leftRegularRep_unitaryRep_apply (s : G) (ξ : lp (fun _ : G ↦ H) 2) (t : G) :
    ((leftRegularRep α ω π).unitaryRep s :
      lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) ξ t =
      ((ω s (s⁻¹ * t) : Circle) : ℂ) • ξ (s⁻¹ * t) := by
  rw [leftRegularRep, mkRegularRep]; rfl

end RegularAPI

/-- Matrix entry extraction on `rightRegularRep`. -/
theorem rightRegularRep_integratedFinsupp_single_apply [DecidableEq G]
    (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (f : TwistedFinsuppAlgebra α ω) (g : G) (v : H) :
    ((rightRegularRep α ω π).integratedFinsupp f (lp.single 2 g v)) 1 = π (f.toFinsupp g) v := by
  induction f using TwistedFinsuppAlgebra.induction_on with
  | h0 => simp
  | hstep s a _ _ _ ih =>
    rw [map_add, add_apply, lp.coeFn_add, Pi.add_apply, ih, integratedFinsupp_single]
    change ((rightRegularRep α ω π).coeff a
      (((rightRegularRep α ω π).unitaryRep s :
        lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) (lp.single 2 g v))) 1 + _ = _
    rw [rightRegularRep_coeff_apply, rightRegularRep_unitaryRep_apply, α.one_apply, one_mul,
      ω.one_left, Circle.coe_one, one_smul, lp.single_apply, Pi.single_apply,
      TwistedFinsuppAlgebra.toFinsupp_add, TwistedFinsuppAlgebra.toFinsupp_single,
      Finsupp.add_apply, Finsupp.single_apply]
    by_cases hsg : s = g <;> simp [hsg, map_add]

theorem norm_coeff_le_norm_integratedFinsupp_rightRegular (α : TauCeti.CStarAction G A)
    (ω : GroupTwoCocycle G) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))
    (f : TwistedFinsuppAlgebra α ω) (g : G) :
    ‖π (f.toFinsupp g)‖ ≤ ‖(rightRegularRep α ω π).integratedFinsupp f‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have h0 := congrArg norm (rightRegularRep_integratedFinsupp_single_apply α ω π f g v)
  refine h0.symm.trans_le ((lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ 1).trans ?_)
  exact (((rightRegularRep α ω π).integratedFinsupp f).le_opNorm _).trans_eq
    (by rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)])

end RegularReps
end TwistedCovariantRep

section FaithfulnessAndReduced
variable {G A H : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma eq_zero_of_rightRegular_eq_zero {α : TauCeti.CStarAction G A}
    {ω : GroupTwoCocycle G} {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    {f : TwistedFinsuppAlgebra α ω}
    (hf : (TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp f = 0) : f = 0 := by
  ext g
  have hn : ‖π (f.toFinsupp g)‖ ≤ 0 :=
    (TwistedCovariantRep.norm_coeff_le_norm_integratedFinsupp_rightRegular α ω π f g).trans_eq
      (by rw [hf, norm_zero])
  exact hπ (by simpa [norm_eq_zero] using le_antisymm hn (norm_nonneg _))

theorem TwistedDiscreteCrossedProduct.of_injective_of_faithful (α : TauCeti.CStarAction G A)
    (ω : GroupTwoCocycle G) {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Injective (TwistedDiscreteCrossedProduct.of α ω) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  exact eq_zero_of_rightRegular_eq_zero hπ
    (by rw [← TwistedCovariantRep.integrated_of, hf, map_zero])

theorem TwistedDiscreteCrossedProduct.inl_injective_of_faithful (α : TauCeti.CStarAction G A)
    (ω : GroupTwoCocycle G) {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Injective (TwistedDiscreteCrossedProduct.inl α ω) := fun _ _ hab ↦ by
  have h1 := TwistedDiscreteCrossedProduct.of_injective_of_faithful α ω hπ hab
  simpa using congrArg (fun f : TwistedFinsuppAlgebra α ω ↦ f.toFinsupp (1 : G)) h1

/-- Norm-closed non-unital $*$-subalgebra of $\mathcal{B}(\ell^2(G, H))$ generated by the right
regular integrated representation of `TwistedFinsuppAlgebra α ω`. -/
noncomputable def reducedTwistedSubalgebra (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    NonUnitalStarSubalgebra ℂ (lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) :=
  ((TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp.range).topologicalClosure

theorem reducedTwistedSubalgebra_def (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    reducedTwistedSubalgebra α ω π =
      ((TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp.range).topologicalClosure := by
  rw [reducedTwistedSubalgebra]

instance isClosed_reducedTwistedSubalgebra (α : TauCeti.CStarAction G A)
    (ω : GroupTwoCocycle G) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    IsClosed (reducedTwistedSubalgebra α ω π :
      Set (lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2)) := by
  rw [reducedTwistedSubalgebra]; exact NonUnitalStarSubalgebra.isClosed_topologicalClosure _

/-- The **reduced discrete twisted crossed product** $A \rtimes_{\alpha,\omega,r} G$. -/
@[expose] def ReducedTwistedCrossedProduct (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) : Type _ := reducedTwistedSubalgebra α ω π

theorem mem_reducedTwistedSubalgebra_integratedFinsupp (α : TauCeti.CStarAction G A)
    (ω : GroupTwoCocycle G) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (f : TwistedFinsuppAlgebra α ω) :
    (TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp f ∈
      reducedTwistedSubalgebra α ω π := by
  rw [reducedTwistedSubalgebra]; exact NonUnitalStarSubalgebra.le_topologicalClosure _ ⟨f, rfl⟩

namespace ReducedTwistedCrossedProduct
section Explicit
variable (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H))

noncomputable instance instNonUnitalCStarAlgebra :
    NonUnitalCStarAlgebra (ReducedTwistedCrossedProduct α ω π) :=
  NonUnitalStarSubalgebra.nonUnitalCStarAlgebra (reducedTwistedSubalgebra α ω π)

/-- Faithful inclusion `ReducedTwistedCrossedProduct α ω π →⋆ₙₐ[ℂ] B(ℓ²(G, H))`. -/
noncomputable def val : ReducedTwistedCrossedProduct α ω π →⋆ₙₐ[ℂ]
    (lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) :=
  NonUnitalStarSubalgebraClass.subtype (reducedTwistedSubalgebra α ω π)
theorem val_def :
    val α ω π = NonUnitalStarSubalgebraClass.subtype (reducedTwistedSubalgebra α ω π) := by
  rw [val]
@[simp] theorem val_apply (x : ReducedTwistedCrossedProduct α ω π) :
    val α ω π x = x.1 := by rw [val]; rfl
theorem val_injective : Function.Injective (val α ω π) := by
  rw [val]; exact Subtype.val_injective

/-- Canonical non-unital $*$-homomorphism into `ReducedTwistedCrossedProduct α ω π`. -/
noncomputable def of : TwistedFinsuppAlgebra α ω →⋆ₙₐ[ℂ] ReducedTwistedCrossedProduct α ω π :=
  NonUnitalStarAlgHom.codRestrict
    (TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp
    (reducedTwistedSubalgebra α ω π)
    (mem_reducedTwistedSubalgebra_integratedFinsupp α ω π)
theorem of_def :
    of α ω π = NonUnitalStarAlgHom.codRestrict
      (TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp
      (reducedTwistedSubalgebra α ω π)
      (mem_reducedTwistedSubalgebra_integratedFinsupp α ω π) := by rw [of]
@[simp] theorem coe_of (f : TwistedFinsuppAlgebra α ω) :
    (of α ω π f).1 =
      (TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp f := by rw [of]; rfl
theorem val_of (f : TwistedFinsuppAlgebra α ω) :
    val α ω π (of α ω π f) =
      (TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp f := by rw [val, of]; rfl

theorem denseRange_of : DenseRange (of α ω π) := by
  intro x; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨_, ⟨f, rfl⟩, hy⟩ := Metric.mem_closure_iff.mp (x.2 : x.1 ∈ closure _) ε hε
  refine ⟨of α ω π f, ⟨f, rfl⟩, ?_⟩
  change dist x.1 (of α ω π f).1 < ε
  rwa [show (of α ω π f).1 = val α ω π (of α ω π f) from rfl, val_of]

/-- Canonical quotient $*$-homomorphism from the full to the reduced twisted crossed product. -/
noncomputable def toReduced :
    TwistedDiscreteCrossedProduct α ω →⋆ₙₐ[ℂ] ReducedTwistedCrossedProduct α ω π :=
  TwistedDiscreteCrossedProduct.nonUnitalLiftEquiv.symm (of α ω π)
theorem toReduced_def :
    toReduced α ω π = TwistedDiscreteCrossedProduct.nonUnitalLiftEquiv.symm (of α ω π) := by
  rw [toReduced]
@[simp] theorem toReduced_of (f : TwistedFinsuppAlgebra α ω) :
    toReduced α ω π (TwistedDiscreteCrossedProduct.of α ω f) = of α ω π f := by
  rw [toReduced]; exact TwistedDiscreteCrossedProduct.nonUnitalLiftEquiv_symm_apply _ _
@[simp] theorem toReduced_comp_of :
    (toReduced α ω π).comp (TwistedDiscreteCrossedProduct.of α ω) = of α ω π := by
  rw [toReduced]; exact TwistedDiscreteCrossedProduct.nonUnitalLiftEquiv_symm_comp _
theorem denseRange_toReduced : DenseRange (toReduced α ω π) :=
  (denseRange_of α ω π).mono <| by
    rintro x ⟨f, rfl⟩; exact ⟨TwistedDiscreteCrossedProduct.of α ω f, toReduced_of α ω π f⟩

end Explicit

theorem of_injective_of_faithful (α : TauCeti.CStarAction G A) (ω : GroupTwoCocycle G)
    {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) :
    Function.Injective (of α ω π) := by
  rw [injective_iff_map_eq_zero]; intro f hf
  exact eq_zero_of_rightRegular_eq_zero hπ (by rw [← val_of α ω π f, hf, map_zero])

/-- Canonical unital `CStarAlgebra` structure on `ReducedTwistedCrossedProduct α ω π` when `A`
is unital and `π 1 = 1`. -/
noncomputable abbrev cstarAlgebra {A : Type*} [CStarAlgebra A]
    {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G} {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (h1 : π 1 = 1) : CStarAlgebra (ReducedTwistedCrossedProduct α ω π) :=
  have hone : (1 : lp (fun _ : G ↦ H) 2 →L[ℂ] lp (fun _ : G ↦ H) 2) ∈
      reducedTwistedSubalgebra α ω π := by
    have heq : (TwistedCovariantRep.rightRegularRep α ω π).integratedFinsupp
        (TwistedFinsuppAlgebra.single (1 : G) (1 : A)) = 1 := by
      rw [TwistedCovariantRep.integratedFinsupp_single, TwistedCovariantRep.unitaryRep_one,
        mul_one]
      ext ξ t; simp [h1]
    exact heq ▸ NonUnitalStarSubalgebra.le_topologicalClosure _
      ⟨TwistedFinsuppAlgebra.single 1 1, rfl⟩
  let _ : One (ReducedTwistedCrossedProduct α ω π) := ⟨⟨1, hone⟩⟩
  let _ : Ring (ReducedTwistedCrossedProduct α ω π) :=
    { one_mul := fun x ↦ Subtype.ext (one_mul x.1), mul_one := fun x ↦ Subtype.ext (mul_one x.1) }
  let _ : NormedRing (ReducedTwistedCrossedProduct α ω π) :=
    { dist_eq := NormedAddCommGroup.dist_eq, norm_mul_le := norm_mul_le }
  let _ : Algebra ℂ (ReducedTwistedCrossedProduct α ω π) :=
    Algebra.ofModule' (fun _ _ ↦ by rw [smul_mul_assoc, one_mul])
      (fun _ _ ↦ by rw [mul_smul_comm, mul_one])
  let _ : NormedAlgebra ℂ (ReducedTwistedCrossedProduct α ω π) := { norm_smul_le := norm_smul_le }
  @CStarAlgebra.mk (ReducedTwistedCrossedProduct α ω π) inferInstance
    { star_involutive := star_involutive, star_mul := star_mul, star_add := star_add }
    inferInstance ⟨fun x ↦ CStarRing.norm_mul_self_le x⟩ inferInstance inferInstance

@[simp] theorem cstarAlgebra_one_val {A : Type*} [CStarAlgebra A]
    {α : TauCeti.CStarAction G A} {ω : GroupTwoCocycle G} {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)}
    (h1 : π 1 = 1) :
    (@One.one (ReducedTwistedCrossedProduct α ω π) (cstarAlgebra h1).toOne).1 = 1 := rfl

end ReducedTwistedCrossedProduct
end FaithfulnessAndReduced

/-! ### Section 5: Nontriviality and Noncommutative Witnesses -/

/-- Non-vacuity and non-triviality witness for `AddGroupTwoCocycle (Fin 2 → ℤ)`. -/
theorem exists_nontrivial_addGroupTwoCocycle_fin_two :
    let θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ))
    let ω := AddGroupTwoCocycle.ofGroupTwoCocycle (torusCocycle θ)
    ω ≠ 1 ∧ ¬ ω.IsCoboundary ∧ ¬ ω.Cohomologous 1 := by
  dsimp only; have h := exists_nontrivial_torusCocycle_fin_two
  set ωm := torusCocycle (Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ)))
  have hb :
      AddGroupTwoCocycle.toGroupTwoCocycle (AddGroupTwoCocycle.ofGroupTwoCocycle ωm) = ωm :=
    AddGroupTwoCocycle.toGroupTwoCocycle.apply_symm_apply ωm
  refine ⟨fun h1 ↦ h.1 ?_, fun hc ↦ h.2.1 ?_, fun hc ↦ h.2.2.1 ?_⟩
  · have h2 := congrArg AddGroupTwoCocycle.toGroupTwoCocycle h1; rwa [hb, map_one] at h2
  · rwa [← AddGroupTwoCocycle.isCoboundary_toGroupTwoCocycle_iff, hb] at hc
  · rw [← AddGroupTwoCocycle.cohomologous_toGroupTwoCocycle_iff, hb, map_one] at hc; exact hc

private noncomputable def scalarMulRep : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) where
  toFun c := c • (1 : ℂ →L[ℂ] ℂ)
  map_smul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul]; ring
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _
  map_mul' _ _ := ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul]; ring
  map_star' _ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro _ _; simp; ring

private lemma scalarMulRep_apply (c z : ℂ) : scalarMulRep c z = c * z := by
  simp [scalarMulRep, smul_eq_mul]

/-- Noncommutative discrete twisted crossed product witness on `ℂ` with `torusCocycle`. -/
theorem exists_noncommutative_twistedDiscreteCrossedProduct :
    let α : TauCeti.CStarAction (Multiplicative (Fin 2 → ℤ)) ℂ := cstarActionOfDiscrete 1
    let ω := torusCocycle (Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ)))
    let e₀ := torusLatticeGen (0 : Fin 2)
    let e₁ := torusLatticeGen (1 : Fin 2)
    (TwistedDiscreteCrossedProduct.unitaryGen α ω e₀ : TwistedDiscreteCrossedProduct α ω) *
        TwistedDiscreteCrossedProduct.unitaryGen α ω e₁ ≠
      (TwistedDiscreteCrossedProduct.unitaryGen α ω e₁ : TwistedDiscreteCrossedProduct α ω) *
        TwistedDiscreteCrossedProduct.unitaryGen α ω e₀ ∧
    ∃ π : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ), Function.Injective π ∧
      ReducedTwistedCrossedProduct.of α ω π (TwistedFinsuppAlgebra.unitaryGenFinsupp α ω e₀) *
        ReducedTwistedCrossedProduct.of α ω π
          (TwistedFinsuppAlgebra.unitaryGenFinsupp α ω e₁) ≠
      ReducedTwistedCrossedProduct.of α ω π (TwistedFinsuppAlgebra.unitaryGenFinsupp α ω e₁) *
        ReducedTwistedCrossedProduct.of α ω π
          (TwistedFinsuppAlgebra.unitaryGenFinsupp α ω e₀) := by
  dsimp only
  set α : TauCeti.CStarAction (Multiplicative (Fin 2 → ℤ)) ℂ := cstarActionOfDiscrete 1
  set ω := torusCocycle (Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ)))
  set e₀ := torusLatticeGen (0 : Fin 2); set e₁ := torusLatticeGen (1 : Fin 2)
  have hne : ω e₀ e₁ ≠ ω e₁ e₀ := fun heq ↦ by
    have hc := torusCocycle_commutator_gen
      (Matrix.isAlternating_ofStrictUpper (fun _ ↦ (1 / 2 : ℝ))) (0 : Fin 2) 1
    rw [Matrix.ofStrictUpper_apply_of_lt (fun _ ↦ (1 / 2 : ℝ)) ⟨(0, 1), by decide⟩] at hc
    exact Circle.exp_pi_ne_one <| by
      rw [← show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, ← hc, heq, mul_inv_cancel]
  have hinj : Function.Injective (scalarMulRep : ℂ →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ)) := fun _ _ h ↦ by
    simpa [scalarMulRep_apply] using congrArg (fun T : ℂ →L[ℂ] ℂ ↦ T 1) h
  let u := TwistedFinsuppAlgebra.unitaryGenFinsupp α ω
  let r := ReducedTwistedCrossedProduct.of α ω scalarMulRep
  have hred : r (u e₀) * r (u e₁) ≠ r (u e₁) * r (u e₀) := fun h ↦ by
    have hs : TwistedFinsuppAlgebra.single (α := α) (ω := ω) (e₀ * e₁)
        ((ω e₀ e₁ : ℂ) - (ω e₁ e₀ : ℂ)) = u e₀ * u e₁ - u e₁ * u e₀ := by
      dsimp only [u]; rw [TwistedFinsuppAlgebra.unitaryGenFinsupp_mul,
        TwistedFinsuppAlgebra.unitaryGenFinsupp_mul, mul_comm e₁ e₀,
        TwistedFinsuppAlgebra.unitaryGenFinsupp_def]
      exact TwistedFinsuppAlgebra.ext <| Finsupp.ext fun _ ↦ by
        simp [TwistedFinsuppAlgebra.single, Finsupp.single_apply, sub_eq_add_neg]
    have hf : r (TwistedFinsuppAlgebra.single (e₀ * e₁) ((ω e₀ e₁ : ℂ) - (ω e₁ e₀ : ℂ))) =
        0 := by rw [hs, map_sub, map_mul, map_mul, h, sub_self]
    have hc := congrArg (fun f : TwistedFinsuppAlgebra α ω ↦ f.toFinsupp (e₀ * e₁))
      (ReducedTwistedCrossedProduct.of_injective_of_faithful α ω hinj
        (hf.trans (map_zero _).symm))
    simp only [TwistedFinsuppAlgebra.toFinsupp_single, Finsupp.single_eq_same,
      TwistedFinsuppAlgebra.toFinsupp_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero] at hc
    exact hne (Subtype.ext hc)
  refine ⟨fun hf ↦ hred ?_, scalarMulRep, hinj, hred⟩
  have h0 := congrArg (ReducedTwistedCrossedProduct.toReduced α ω scalarMulRep) hf
  dsimp only [r, u]; rw [TwistedDiscreteCrossedProduct.unitaryGen_coe_eq,
    TwistedDiscreteCrossedProduct.unitaryGen_coe_eq, map_mul, map_mul,
    ReducedTwistedCrossedProduct.toReduced_of, ReducedTwistedCrossedProduct.toReduced_of] at h0
  rw [TwistedFinsuppAlgebra.unitaryGenFinsupp_def]; exact h0

/-- Non-trivial covariance witness for `TwistedDiscreteCrossedProduct` on `ZMod 2 → ℂ`. -/
theorem exists_nontrivial_covariance_twistedDiscreteCrossedProduct :
    let actHom : Multiplicative ℤ →* ((ZMod 2 → ℂ) ≃⋆ₐ[ℂ] (ZMod 2 → ℂ)) :=
      { toFun := fun g ↦
          { toFun := fun f i ↦ f (i + ((Multiplicative.toAdd g : ℤ) : ZMod 2))
            invFun := fun f i ↦ f (i - ((Multiplicative.toAdd g : ℤ) : ZMod 2))
            left_inv := fun _ ↦ funext fun _ ↦ by simp
            right_inv := fun _ ↦ funext fun _ ↦ by simp
            map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
        map_one' := StarAlgEquiv.ext fun _ ↦ funext fun _ ↦ by simp
        map_mul' := fun _ _ ↦ StarAlgEquiv.ext fun _ ↦ funext fun _ ↦ by simp [add_assoc] }
    let α := cstarActionOfDiscrete actHom
    let ω : GroupTwoCocycle (Multiplicative ℤ) := 1
    let g := Multiplicative.ofAdd (1 : ℤ)
    let f : ZMod 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
    (TwistedDiscreteCrossedProduct.unitaryGen α ω g : TwistedDiscreteCrossedProduct α ω) *
        TwistedDiscreteCrossedProduct.inl α ω f ≠
      TwistedDiscreteCrossedProduct.inl α ω f *
        TwistedDiscreteCrossedProduct.unitaryGen α ω g := by
  dsimp only; intro h
  rw [TwistedDiscreteCrossedProduct.unitaryGen_mul_inl,
    ← TwistedDiscreteCrossedProduct.of_single_eq,
    ← TwistedDiscreteCrossedProduct.of_single_eq] at h
  let ev : (ZMod 2 → ℂ) →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) := scalarMulRep.comp
    { toFun := fun v : ZMod 2 → ℂ ↦ v 0, map_smul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }
  have hev := congrArg (fun x : TwistedDiscreteCrossedProduct _ _ ↦
    ((TwistedCovariantRep.rightRegularRep _ _ ev).integrated x
      (lp.single 2 (Multiplicative.ofAdd (1 : ℤ)) (1 : ℂ))) 1) h
  simp only [TwistedCovariantRep.integrated_of,
    TwistedCovariantRep.rightRegularRep_integratedFinsupp_single_apply,
    TwistedFinsuppAlgebra.toFinsupp_single, NonUnitalStarAlgHom.comp_apply,
    cstarActionOfDiscrete_apply, ev, NonUnitalStarAlgHom.coe_mk, scalarMulRep_apply,
    mul_one] at hev
  norm_num at hev
end CStarAlgebra
