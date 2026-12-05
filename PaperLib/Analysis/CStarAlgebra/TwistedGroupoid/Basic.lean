/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.SmoothTorus
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.CStarAlgebra.lpSpace
public import Mathlib.CategoryTheory.SingleObj
public import TauCeti.Topology.CategoryTheory.Groupoid.Basic

/-!
# Twisted Groupoid $2$-Cocycles, $H^2(\mathbb{Z}^n, \mathbb{T})$, and Twisted Group $C^*$-Algebras

Continuous $\mathbb{T}$-valued $2$-cocycles on topological groupoids
(`TauCeti.IsTopologicalGroupoid`), discrete group $2$-cocycles and $H^2(G, \mathbb{T})$, the
explicit isomorphism $H^2(\mathbb{Z}^n, \mathbb{T}) \simeq \mathbb{T}^{n(n-1)/2}$, and reduced
twisted group $C^*$-algebras $C^*_r(G, \omega)$ on $\ell^2(G, \mathbb{C})$ with their faithful
canonical tracial state and cohomology invariance.

## Main declarations

- **Groupoid & group $2$-cocycles, $H^2(\mathbb{Z}^n, \mathbb{T})$**:
  `CStarAlgebra.GroupoidTwoCocycle`, `CStarAlgebra.GroupTwoCocycle`,
  `CStarAlgebra.GroupTwoCocycle.IsCoboundary`, `CStarAlgebra.GroupTwoCocycle.Cohomologous`,
  `CStarAlgebra.GroupTwoCohomology`, `CStarAlgebra.torusCocycle`, `CStarAlgebra.torusLatticeGen`,
  `CStarAlgebra.torusGroupTwoCohomologyEquiv`,
  `CStarAlgebra.exists_nontrivial_torusCocycle_fin_two`.
- **Reduced twisted group $C^*$-algebras**:
  `CStarAlgebra.lpWeightedEquivIso`, `CStarAlgebra.twistedLeftRegularCLM`,
  `CStarAlgebra.twistedGroupSubalgebra`, `CStarAlgebra.TwistedGroupCStar`,
  `CStarAlgebra.twistedLeftRegular`, `CStarAlgebra.groupDelta`, `CStarAlgebra.twistedGroupTrace`,
  `CStarAlgebra.twistedGroupTrace_isTracialState`, `CStarAlgebra.twistedGroupTrace_isFaithful`,
  `CStarAlgebra.twistedGroupCStar_equiv_of_cohomologous`.
-/

@[expose] public section

open CategoryTheory
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

/-! ### Section 1: Continuous 2-Cocycles on Topological Groupoids -/

section GroupoidTwoCocycle

/-- Continuous normalized $\mathbb{T}$-valued $2$-cocycle on a topological groupoid `C`, defined on
the subspace of composable pairs of total arrows `Quiver.Total C`. -/
@[ext]
structure GroupoidTwoCocycle (C : Type*) [Category C] [IsGroupoid C]
    [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)] where
  /-- Underlying map on composable pairs into `Circle`. -/
  toFun : {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} → Circle
  /-- Continuity on composable pairs. -/
  continuous_toFun : Continuous toFun
  /-- Associativity ($2$-cocycle) identity on composable triples. -/
  cocycle' : ∀ (a b c : Quiver.Total C) (hab : a.right = b.left) (hbc : b.right = c.left),
    toFun ⟨(a, b), hab⟩ * toFun ⟨(a.comp b hab, c), (Quiver.Total.comp_right a b hab).trans hbc⟩ =
      toFun ⟨(b, c), hbc⟩ *
        toFun ⟨(a, b.comp c hbc), hab.trans (Quiver.Total.comp_left b c hbc).symm⟩
  /-- Left unit normalization. -/
  unit_left' : ∀ a : Quiver.Total C, toFun ⟨(⟨a.left, a.left, 𝟙 a.left⟩, a), rfl⟩ = 1
  /-- Right unit normalization. -/
  unit_right' : ∀ a : Quiver.Total C, toFun ⟨(a, ⟨a.right, a.right, 𝟙 a.right⟩), rfl⟩ = 1

namespace GroupoidTwoCocycle

variable {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]

/-- Function-like coercion for `GroupoidTwoCocycle`. -/
instance instFunLike :
    FunLike (GroupoidTwoCocycle C)
      {p : Quiver.Total C × Quiver.Total C // p.1.right = p.2.left} Circle where
  coe ω := ω.toFun
  coe_injective _ _ h := GroupoidTwoCocycle.ext h

@[simp, grind =] theorem coe_mk (f hc hcoc hl hr p) :
    (⟨f, hc, hcoc, hl, hr⟩ : GroupoidTwoCocycle C) p = f p := rfl

/-- Continuity of a `GroupoidTwoCocycle`. -/
protected theorem continuous (ω : GroupoidTwoCocycle C) : Continuous ω := ω.continuous_toFun

/-- The $2$-cocycle identity for `ω : GroupoidTwoCocycle C`. -/
theorem cocycle (ω : GroupoidTwoCocycle C) (a b c : Quiver.Total C)
    (hab : a.right = b.left) (hbc : b.right = c.left) :
    ω ⟨(a, b), hab⟩ * ω ⟨(a.comp b hab, c), (Quiver.Total.comp_right a b hab).trans hbc⟩ =
      ω ⟨(b, c), hbc⟩ *
        ω ⟨(a, b.comp c hbc), hab.trans (Quiver.Total.comp_left b c hbc).symm⟩ :=
  ω.cocycle' a b c hab hbc

@[simp] theorem unit_left (ω : GroupoidTwoCocycle C) (a : Quiver.Total C) :
    ω ⟨(⟨a.left, a.left, 𝟙 a.left⟩, a), rfl⟩ = 1 := ω.unit_left' a

@[simp] theorem unit_right (ω : GroupoidTwoCocycle C) (a : Quiver.Total C) :
    ω ⟨(a, ⟨a.right, a.right, 𝟙 a.right⟩), rfl⟩ = 1 := ω.unit_right' a

/-- Pointwise commutative group structure on continuous $2$-cocycles of a topological groupoid. -/
noncomputable instance instCommGroup : CommGroup (GroupoidTwoCocycle C) where
  one := ⟨fun _ ↦ 1, continuous_const, fun _ _ _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul ω₁ ω₂ := ⟨fun p ↦ ω₁ p * ω₂ p, ω₁.continuous.mul ω₂.continuous, fun a b c hab hbc ↦ by
    rw [mul_mul_mul_comm, ω₁.cocycle, ω₂.cocycle, ← mul_mul_mul_comm],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  inv ω := ⟨fun p ↦ (ω p)⁻¹, ω.continuous.inv, fun a b c hab hbc ↦ by
    rw [← mul_inv, ← mul_inv, ω.cocycle], fun _ ↦ by simp, fun _ ↦ by simp⟩
  div ω₁ ω₂ := ⟨fun p ↦ ω₁ p / ω₂ p, ω₁.continuous.div' ω₂.continuous, fun a b c hab hbc ↦ by
    rw [div_mul_div_comm, ω₁.cocycle, ω₂.cocycle, ← div_mul_div_comm],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  mul_assoc _ _ _ := GroupoidTwoCocycle.ext (funext fun _ ↦ mul_assoc _ _ _)
  one_mul _ := GroupoidTwoCocycle.ext (funext fun _ ↦ one_mul _)
  mul_one _ := GroupoidTwoCocycle.ext (funext fun _ ↦ mul_one _)
  mul_comm _ _ := GroupoidTwoCocycle.ext (funext fun _ ↦ mul_comm _ _)
  inv_mul_cancel _ := GroupoidTwoCocycle.ext (funext fun _ ↦ inv_mul_cancel _)
  div_eq_mul_inv _ _ := GroupoidTwoCocycle.ext (funext fun _ ↦ div_eq_mul_inv _ _)

@[simp, grind =] theorem one_apply (p) : (1 : GroupoidTwoCocycle C) p = 1 := rfl

@[simp, grind =] theorem mul_apply (ω₁ ω₂ : GroupoidTwoCocycle C) (p) :
    (ω₁ * ω₂) p = ω₁ p * ω₂ p := rfl

@[simp, grind =] theorem inv_apply (ω : GroupoidTwoCocycle C) (p) : ω⁻¹ p = (ω p)⁻¹ := rfl

@[simp, grind =] theorem div_apply (ω₁ ω₂ : GroupoidTwoCocycle C) (p) :
    (ω₁ / ω₂) p = ω₁ p / ω₂ p := rfl

end GroupoidTwoCocycle
end GroupoidTwoCocycle

/-! ### Section 2: Discrete Group 2-Cocycles and Cohomology $H^2(G, \mathbb{T})$ -/

section GroupTwoCocycle

/-- Normalized $\mathbb{T}$-valued $2$-cocycle on a discrete group `G`, satisfying
$\omega(g, h) \omega(gh, k) = \omega(h, k) \omega(g, hk)$ and $\omega(1, g) = \omega(g, 1) = 1$. -/
@[ext]
structure GroupTwoCocycle (G : Type*) [Group G] where
  /-- Underlying map `G → G → Circle`. -/
  toFun : G → G → Circle
  /-- Associativity ($2$-cocycle) identity. -/
  cocycle' : ∀ g h k : G, toFun g h * toFun (g * h) k = toFun h k * toFun g (h * k)
  /-- Left unit normalization. -/
  one_left' : ∀ g : G, toFun 1 g = 1
  /-- Right unit normalization. -/
  one_right' : ∀ g : G, toFun g 1 = 1

namespace GroupTwoCocycle

variable {G : Type*} [Group G]

/-- Function-like coercion for `GroupTwoCocycle`. -/
instance instFunLike : FunLike (GroupTwoCocycle G) G (G → Circle) where
  coe ω := ω.toFun
  coe_injective _ _ h := GroupTwoCocycle.ext h

@[simp, grind =] theorem coe_mk (f hc hl hr g h) :
    (⟨f, hc, hl, hr⟩ : GroupTwoCocycle G) g h = f g h := rfl

/-- The $2$-cocycle identity for `ω : GroupTwoCocycle G`. -/
theorem cocycle (ω : GroupTwoCocycle G) (g h k : G) :
    ω g h * ω (g * h) k = ω h k * ω g (h * k) := ω.cocycle' g h k

@[simp, grind =] theorem one_left (ω : GroupTwoCocycle G) (g : G) : ω 1 g = 1 := ω.one_left' g

@[simp, grind =] theorem one_right (ω : GroupTwoCocycle G) (g : G) : ω g 1 = 1 := ω.one_right' g

/-- Symmetry of a normalized $2$-cocycle on inverse pairs: `ω g g⁻¹ = ω g⁻¹ g`. -/
theorem inv_mul_eq (ω : GroupTwoCocycle G) (g : G) : ω g g⁻¹ = ω g⁻¹ g := by
  simpa using ω.cocycle g g⁻¹ g

/-- Cocycle reduction for left translation by `g⁻¹`: `ω g⁻¹ (g * h) = ω g g⁻¹ * (ω g h)⁻¹`. -/
theorem inv_left_mul (ω : GroupTwoCocycle G) (g h : G) :
    ω g⁻¹ (g * h) = ω g g⁻¹ * (ω g h)⁻¹ := by
  have hc := ω.cocycle g⁻¹ g h
  rw [inv_mul_cancel, one_left, mul_one, ← ω.inv_mul_eq g] at hc
  exact eq_mul_inv_of_mul_eq (mul_comm (ω g⁻¹ (g * h)) (ω g h) ▸ hc.symm)

/-- Pointwise commutative group structure on `GroupTwoCocycle G`. -/
noncomputable instance instCommGroup : CommGroup (GroupTwoCocycle G) where
  one := ⟨fun _ _ ↦ 1, fun _ _ _ ↦ by simp, fun _ ↦ rfl, fun _ ↦ rfl⟩
  mul ω₁ ω₂ := ⟨fun g h ↦ ω₁ g h * ω₂ g h, fun g h k ↦ by
    rw [mul_mul_mul_comm, ω₁.cocycle, ω₂.cocycle, ← mul_mul_mul_comm],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  inv ω := ⟨fun g h ↦ (ω g h)⁻¹, fun g h k ↦ by rw [← mul_inv, ← mul_inv, ω.cocycle],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  div ω₁ ω₂ := ⟨fun g h ↦ ω₁ g h / ω₂ g h, fun g h k ↦ by
    rw [div_mul_div_comm, ω₁.cocycle, ω₂.cocycle, ← div_mul_div_comm],
    fun _ ↦ by simp, fun _ ↦ by simp⟩
  mul_assoc _ _ _ := GroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _)
  one_mul _ := GroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ one_mul _)
  mul_one _ := GroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ mul_one _)
  mul_comm _ _ := GroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ mul_comm _ _)
  inv_mul_cancel _ := GroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ inv_mul_cancel _)
  div_eq_mul_inv _ _ := GroupTwoCocycle.ext (funext fun _ ↦ funext fun _ ↦ div_eq_mul_inv _ _)

@[simp, grind =] theorem one_apply (g h : G) : (1 : GroupTwoCocycle G) g h = 1 := rfl

@[simp, grind =] theorem mul_apply (ω₁ ω₂ : GroupTwoCocycle G) (g h : G) :
    (ω₁ * ω₂) g h = ω₁ g h * ω₂ g h := rfl

@[simp, grind =] theorem inv_apply (ω : GroupTwoCocycle G) (g h : G) : ω⁻¹ g h = (ω g h)⁻¹ := rfl

@[simp, grind =] theorem div_apply (ω₁ ω₂ : GroupTwoCocycle G) (g h : G) :
    (ω₁ / ω₂) g h = ω₁ g h / ω₂ g h := rfl

/-- The $2$-coboundary $\partial f(g, h) = f(g) f(h) f(gh)^{-1}$ for `f : G → Circle` with
`f 1 = 1`. -/
noncomputable def coboundary (f : G → Circle) (hf : f 1 = 1) : GroupTwoCocycle G where
  toFun g h := f g * f h * (f (g * h))⁻¹
  cocycle' g h k := by
    rw [mul_assoc g h k]
    have h1 : (f (g * h))⁻¹ * f (g * h) = 1 := inv_mul_cancel _
    have h2 : (f (h * k))⁻¹ * f (h * k) = 1 := inv_mul_cancel _
    calc f g * f h * (f (g * h))⁻¹ * (f (g * h) * f k * (f (g * (h * k)))⁻¹)
        = f g * f h * ((f (g * h))⁻¹ * f (g * h)) * f k * (f (g * (h * k)))⁻¹ := by ac_rfl
      _ = f h * f k * ((f (h * k))⁻¹ * f (h * k)) * f g * (f (g * (h * k)))⁻¹ := by
            rw [h1, h2, mul_one, mul_one]; ac_rfl
      _ = _ := by ac_rfl
  one_left' g := by simp [hf]
  one_right' g := by simp [hf]

@[simp, grind =] theorem coboundary_apply (f : G → Circle) (hf : f 1 = 1) (g h : G) :
    coboundary f hf g h = f g * f h * (f (g * h))⁻¹ := rfl

/-- A discrete group $2$-cocycle `ω` is a **coboundary** if `ω g h = f g * f h * (f (g * h))⁻¹`
for some `f : G → Circle`. -/
def IsCoboundary (ω : GroupTwoCocycle G) : Prop :=
  ∃ f : G → Circle, ∀ g h : G, ω g h = f g * f h * (f (g * h))⁻¹

/-- Definitional unfolding of `GroupTwoCocycle.IsCoboundary`. -/
theorem isCoboundary_def (ω : GroupTwoCocycle G) :
    ω.IsCoboundary = ∃ f : G → Circle, ∀ g h : G, ω g h = f g * f h * (f (g * h))⁻¹ := rfl

@[grind =] theorem isCoboundary_iff {ω : GroupTwoCocycle G} :
    ω.IsCoboundary ↔ ∃ f : G → Circle, ∀ g h : G, ω g h = f g * f h * (f (g * h))⁻¹ := Iff.rfl

/-- Any witness `f` of `ω.IsCoboundary` satisfies `f 1 = 1`. -/
theorem map_one_eq_one_of_isCoboundary {ω : GroupTwoCocycle G} {f : G → Circle}
    (hf : ∀ g h : G, ω g h = f g * f h * (f (g * h))⁻¹) : f 1 = 1 := by
  have h1 := hf 1 1; simp only [one_left, mul_one, mul_inv_cancel_right] at h1; exact h1.symm

/-- Two discrete group $2$-cocycles `ω₁, ω₂` are **cohomologous** if `ω₁ * ω₂⁻¹` is a coboundary. -/
def Cohomologous (ω₁ ω₂ : GroupTwoCocycle G) : Prop := (ω₁ * ω₂⁻¹).IsCoboundary

/-- Definitional unfolding of `GroupTwoCocycle.Cohomologous`. -/
theorem cohomologous_def (ω₁ ω₂ : GroupTwoCocycle G) :
    ω₁.Cohomologous ω₂ = (ω₁ * ω₂⁻¹).IsCoboundary := rfl

/-- Explicit witness characterization of `GroupTwoCocycle.Cohomologous`. -/
@[grind =] theorem cohomologous_iff {ω₁ ω₂ : GroupTwoCocycle G} :
    ω₁.Cohomologous ω₂ ↔
      ∃ f : G → Circle, ∀ g h : G, ω₁ g h = f g * f h * (f (g * h))⁻¹ * ω₂ g h := by
  refine exists_congr fun f ↦ forall₂_congr fun g h ↦ ?_; simp only [mul_apply, inv_apply]
  exact ⟨fun h1 ↦ by rw [← h1, mul_assoc, inv_mul_cancel, mul_one],
    fun h1 ↦ by rw [h1, mul_assoc, mul_inv_cancel, mul_one]⟩

/-- Reflexivity of `GroupTwoCocycle.Cohomologous`. -/
theorem cohomologous_refl (ω : GroupTwoCocycle G) : ω.Cohomologous ω :=
  cohomologous_iff.mpr ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩

/-- Symmetry of `GroupTwoCocycle.Cohomologous`. -/
theorem cohomologous_symm {ω₁ ω₂ : GroupTwoCocycle G} (h : ω₁.Cohomologous ω₂) :
    ω₂.Cohomologous ω₁ := by
  obtain ⟨f, hf⟩ := cohomologous_iff.mp h
  refine cohomologous_iff.mpr ⟨fun g ↦ (f g)⁻¹, fun g h ↦ ?_⟩; dsimp only; rw [hf g h, inv_inv]
  calc ω₂ g h = ((f g)⁻¹ * f g) * ((f h)⁻¹ * f h) * (f (g * h) * (f (g * h))⁻¹) * ω₂ g h := by simp
    _ = _ := by ac_rfl

/-- Transitivity of `GroupTwoCocycle.Cohomologous`. -/
theorem cohomologous_trans {ω₁ ω₂ ω₃ : GroupTwoCocycle G}
    (h₁₂ : ω₁.Cohomologous ω₂) (h₂₃ : ω₂.Cohomologous ω₃) : ω₁.Cohomologous ω₃ := by
  obtain ⟨f, hf⟩ := cohomologous_iff.mp h₁₂; obtain ⟨k, hk⟩ := cohomologous_iff.mp h₂₃
  exact cohomologous_iff.mpr ⟨fun g ↦ f g * k g, fun g h ↦ by
    dsimp only; rw [hf g h, hk g h, mul_inv]; ac_rfl⟩

/-- Setoid on `GroupTwoCocycle H` given by `Cohomologous`. -/
def cohomologousSetoid (H : Type*) [Group H] : Setoid (GroupTwoCocycle H) :=
  ⟨Cohomologous, ⟨cohomologous_refl, cohomologous_symm, cohomologous_trans⟩⟩

/-- Second cohomology group $H^2(H, \mathbb{T})$ of a discrete group `H`. -/
def _root_.CStarAlgebra.GroupTwoCohomology (H : Type*) [Group H] : Type _ :=
  Quotient (cohomologousSetoid H)

/-- Canonical quotient map `GroupTwoCocycle G → GroupTwoCohomology G`. -/
def toCohomology (ω : GroupTwoCocycle G) : GroupTwoCohomology G :=
  Quotient.mk (cohomologousSetoid G) ω

/-- Equality in `GroupTwoCohomology G` is cohomology equivalence. -/
theorem toCohomology_eq_iff {ω₁ ω₂ : GroupTwoCocycle G} :
    toCohomology ω₁ = toCohomology ω₂ ↔ ω₁.Cohomologous ω₂ :=
  Quotient.eq (r := cohomologousSetoid G)

/-- Commutative group structure on $H^2(G, \mathbb{T})$. -/
noncomputable instance instCommGroupCohomology : CommGroup (GroupTwoCohomology G) where
  one := toCohomology 1
  mul := Quotient.lift₂ (fun ω₁ ω₂ ↦ toCohomology (ω₁ * ω₂)) fun _ _ _ _ ha hb ↦ by
    obtain ⟨f, hf⟩ := cohomologous_iff.mp ha; obtain ⟨k, hk⟩ := cohomologous_iff.mp hb
    exact toCohomology_eq_iff.mpr (cohomologous_iff.mpr ⟨fun g ↦ f g * k g, fun g h ↦ by
      simp only [mul_apply, hf g h, hk g h, mul_inv]; ac_rfl⟩)
  inv := Quotient.lift (fun ω ↦ toCohomology ω⁻¹) fun _ _ hab ↦ by
    obtain ⟨f, hf⟩ := cohomologous_iff.mp hab
    exact toCohomology_eq_iff.mpr (cohomologous_iff.mpr ⟨fun g ↦ (f g)⁻¹, fun g h ↦ by
      simp only [inv_apply, hf g h, mul_inv, inv_inv]⟩)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun _ _ _ ↦ congrArg toCohomology (mul_assoc _ _ _)
  one_mul a := Quotient.inductionOn a fun _ ↦ congrArg toCohomology (one_mul _)
  mul_one a := Quotient.inductionOn a fun _ ↦ congrArg toCohomology (mul_one _)
  mul_comm a b := Quotient.inductionOn₂ a b fun _ _ ↦ congrArg toCohomology (mul_comm _ _)
  inv_mul_cancel a := Quotient.inductionOn a fun _ ↦ congrArg toCohomology (inv_mul_cancel _)

@[simp] theorem toCohomology_one : toCohomology (1 : GroupTwoCocycle G) = 1 := rfl

@[simp] theorem toCohomology_mul (ω₁ ω₂ : GroupTwoCocycle G) :
    toCohomology (ω₁ * ω₂) = toCohomology ω₁ * toCohomology ω₂ := rfl

@[simp] theorem toCohomology_inv (ω : GroupTwoCocycle G) :
    toCohomology ω⁻¹ = (toCohomology ω)⁻¹ := rfl

/-- A discrete group $2$-cocycle induces a continuous $2$-cocycle on the discrete one-object
topological groupoid `SingleObj G`. -/
def toGroupoidTwoCocycle (ω : GroupTwoCocycle G)
    [TopologicalSpace (SingleObj G)] [TopologicalSpace (Quiver.Total (SingleObj G))]
    [DiscreteTopology (Quiver.Total (SingleObj G))] :
    GroupoidTwoCocycle (SingleObj G) where
  toFun p := ω p.1.2.hom p.1.1.hom
  continuous_toFun := continuous_of_discreteTopology
  cocycle' a b c hab hbc := by
    rcases a with ⟨⟨⟩, ⟨⟩, f⟩; rcases b with ⟨⟨⟩, ⟨⟩, g⟩; rcases c with ⟨⟨⟩, ⟨⟩, h⟩
    have hc1 := Quiver.Total.mk_comp_mk (C := SingleObj G) f g
    have hc2 := Quiver.Total.mk_comp_mk (C := SingleObj G) g h
    change ω g f * ω h ((Quiver.Total.comp ⟨_, _, f⟩ ⟨_, _, g⟩ hab)).hom =
      ω h g * ω ((Quiver.Total.comp ⟨_, _, g⟩ ⟨_, _, h⟩ hbc)).hom f
    rw [hc1, hc2]; exact (ω.cocycle h g f).symm
  unit_left' a := by rcases a with ⟨⟨⟩, ⟨⟩, f⟩; exact ω.one_right f
  unit_right' a := by rcases a with ⟨⟨⟩, ⟨⟩, f⟩; exact ω.one_left f

@[simp, grind =] theorem toGroupoidTwoCocycle_apply (ω : GroupTwoCocycle G)
    [TopologicalSpace (SingleObj G)] [TopologicalSpace (Quiver.Total (SingleObj G))]
    [DiscreteTopology (Quiver.Total (SingleObj G))] (p) :
    ω.toGroupoidTwoCocycle p = ω p.1.2.hom p.1.1.hom := rfl

end GroupTwoCocycle

/-- The canonical Moyal $2$-cocycle $\omega_\theta(x, y) = \exp(\pi i \langle x, y \rangle_\theta)$
on `Multiplicative (Fin n → ℤ)` attached to a real matrix `θ`. -/
noncomputable def torusCocycle {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ) :
    GroupTwoCocycle (Multiplicative (Fin n → ℤ)) where
  toFun x y := Circle.exp (Real.pi * skewForm θ (Multiplicative.toAdd x) (Multiplicative.toAdd y))
  cocycle' x y z := by
    rw [← Circle.exp_add, ← Circle.exp_add, toAdd_mul, toAdd_mul, skewForm_add_left,
      skewForm_add_right]
    congr 1; ring
  one_left' x := by simp [skewForm_zero_left]
  one_right' x := by simp [skewForm_zero_right]

@[simp, grind =] theorem torusCocycle_apply {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (x y : Multiplicative (Fin n → ℤ)) :
    torusCocycle θ x y =
      Circle.exp (Real.pi * skewForm θ (Multiplicative.toAdd x) (Multiplicative.toAdd y)) := rfl

/-- Complex coercion of `torusCocycle` coincides with `moyalPhase`. -/
theorem coe_torusCocycle_eq_moyalPhase {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (x y : Multiplicative (Fin n → ℤ)) :
    ((torusCocycle θ x y : Circle) : ℂ) =
      moyalPhase θ (Multiplicative.toAdd x) (Multiplicative.toAdd y) := by
  rw [torusCocycle_apply, Circle.coe_exp, moyalPhase_def]; congr 1; push_cast; ring

/-- Negating the skew matrix inverts the torus $2$-cocycle pointwise. -/
theorem torusCocycle_neg {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℝ)
    (x y : Multiplicative (Fin n → ℤ)) :
    torusCocycle (-θ) x y = (torusCocycle θ x y)⁻¹ := by
  rw [torusCocycle_apply, torusCocycle_apply, ← Circle.exp_neg]
  congr 1
  have hsf : skewForm (-θ) (Multiplicative.toAdd x) (Multiplicative.toAdd y) =
      -skewForm θ (Multiplicative.toAdd x) (Multiplicative.toAdd y) := by
    change ∑ a : Fin n, ∑ b : Fin n, (Multiplicative.toAdd x a : ℝ) *
        (((-θ) a b - (-θ) b a) / 2) * (Multiplicative.toAdd y b : ℝ) =
      -(∑ a : Fin n, ∑ b : Fin n, (Multiplicative.toAdd x a : ℝ) *
        ((θ a b - θ b a) / 2) * (Multiplicative.toAdd y b : ℝ))
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.neg_apply]; ring
  rw [hsf, mul_neg]

/-- The canonical $j$-th basis generator $e_j \in \mathrm{Multiplicative}(\mathrm{Fin}\,n \to
\mathbb{Z})$. -/
def torusLatticeGen {n : ℕ} (j : Fin n) : Multiplicative (Fin n → ℤ) :=
  Multiplicative.ofAdd (Pi.single j (1 : ℤ))

/-- Additive image of `torusLatticeGen j` is the standard basis vector `Pi.single j 1`. -/
@[simp] theorem toAdd_torusLatticeGen {n : ℕ} (j : Fin n) :
    Multiplicative.toAdd (torusLatticeGen j) = Pi.single j (1 : ℤ) := rfl

/-- Evaluating `torusCocycle` on basis generators `(e_i, e_j)` yields `Circle.exp (π * θ i j)`
when `θ` is alternating. -/
theorem torusCocycle_gen {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (i j : Fin n) :
    torusCocycle θ (torusLatticeGen i) (torusLatticeGen j) = Circle.exp (Real.pi * θ i j) := by
  rw [torusCocycle_apply, torusLatticeGen, torusLatticeGen, toAdd_ofAdd, toAdd_ofAdd,
    skewForm_eq_of_isAlternating hθ]
  congr 1
  rw [Finset.sum_eq_single i (fun a _ hai ↦ Finset.sum_eq_zero fun _ _ ↦ by
    simp [Pi.single_eq_of_ne hai]) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single j (fun _ _ hbj ↦ by simp [Pi.single_eq_of_ne hbj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp

/-- Antisymmetrizer of `torusCocycle` on basis generators equals `Circle.exp (2 * π * θ i j)`. -/
theorem torusCocycle_commutator_gen {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ} (hθ : θ.IsAlternating)
    (i j : Fin n) :
    torusCocycle θ (torusLatticeGen i) (torusLatticeGen j) *
        (torusCocycle θ (torusLatticeGen j) (torusLatticeGen i))⁻¹ =
      Circle.exp (2 * Real.pi * θ i j) := by
  rw [torusCocycle_gen hθ, torusCocycle_gen hθ, ← Circle.exp_neg, ← Circle.exp_add,
    hθ.apply_symm j i]
  congr 1; ring

private lemma list_prod_zpow_add {E : Type*} [Group E] :
    ∀ {n : ℕ} (s : Fin n → E), (∀ i j, Commute (s i) (s j)) → ∀ k l : Fin n → ℤ,
      (List.ofFn fun j : Fin n ↦ s j ^ (k j + l j)).prod =
        (List.ofFn fun j : Fin n ↦ s j ^ k j).prod * (List.ofFn fun j : Fin n ↦ s j ^ l j).prod
  | 0, _, _, _, _ => by simp
  | n + 1, s, hcomm, k, l => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, zpow_add,
      list_prod_zpow_add (fun i ↦ s i.succ) (fun i j ↦ hcomm i.succ j.succ) _ _]
    have hc : Commute (s 0 ^ l 0) (List.ofFn fun i : Fin n ↦ s i.succ ^ k i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx ↦ by
        rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact (hcomm 0 i.succ).zpow_zpow _ _
    rw [mul_assoc (s 0 ^ k 0), ← mul_assoc (s 0 ^ l 0), hc.eq, mul_assoc, ← mul_assoc]

/-- Converting a list product in `Multiplicative A` to an additive list sum. -/
theorem toAdd_list_prod_eq {A : Type*} [AddMonoid A] (l : List (Multiplicative A)) :
    Multiplicative.toAdd l.prod = (l.map Multiplicative.toAdd).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => rw [List.prod_cons, toAdd_mul, ih, List.map_cons, List.sum_cons]

/-- The ordered product $\prod_j e_j^{k_j}$ equals `Multiplicative.ofAdd k`. -/
theorem list_prod_torusLatticeGen {n : ℕ} (k : Fin n → ℤ) :
    (List.ofFn fun j : Fin n ↦ torusLatticeGen j ^ k j).prod = Multiplicative.ofAdd k := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_list_prod_eq, List.map_ofFn, List.sum_ofFn, toAdd_ofAdd]
  ext i; simp [torusLatticeGen, Pi.single_apply]

private structure CentralExt {G : Type*} [Group G] (ω : GroupTwoCocycle G) where
  fst : Circle
  snd : G

private noncomputable instance instGroupCentralExt {G : Type*} [Group G] (ω : GroupTwoCocycle G) :
    Group (CentralExt ω) where
  one := ⟨1, 1⟩
  mul a b := ⟨a.fst * b.fst * ω a.snd b.snd, a.snd * b.snd⟩
  inv a := ⟨a.fst⁻¹ * (ω a.snd a.snd⁻¹)⁻¹, a.snd⁻¹⟩
  mul_assoc a b c := congrArg₂ CentralExt.mk (by
    change a.fst * b.fst * ω a.snd b.snd * c.fst * ω (a.snd * b.snd) c.snd =
      a.fst * (b.fst * c.fst * ω b.snd c.snd) * ω a.snd (b.snd * c.snd)
    calc a.fst * b.fst * ω a.snd b.snd * c.fst * ω (a.snd * b.snd) c.snd
        = a.fst * b.fst * c.fst * (ω a.snd b.snd * ω (a.snd * b.snd) c.snd) := by ac_rfl
      _ = a.fst * b.fst * c.fst * (ω b.snd c.snd * ω a.snd (b.snd * c.snd)) := by rw [ω.cocycle]
      _ = _ := by ac_rfl) (mul_assoc _ _ _)
  one_mul a := congrArg₂ CentralExt.mk (by change 1 * a.fst * ω 1 a.snd = a.fst; simp) (one_mul _)
  mul_one a := congrArg₂ CentralExt.mk (by change a.fst * 1 * ω a.snd 1 = a.fst; simp) (mul_one _)
  inv_mul_cancel a := congrArg₂ CentralExt.mk (by
    change a.fst⁻¹ * (ω a.snd a.snd⁻¹)⁻¹ * a.fst * ω a.snd⁻¹ a.snd = 1
    rw [← ω.inv_mul_eq]
    calc a.fst⁻¹ * (ω a.snd a.snd⁻¹)⁻¹ * a.fst * ω a.snd a.snd⁻¹
        = (a.fst⁻¹ * a.fst) * ((ω a.snd a.snd⁻¹)⁻¹ * ω a.snd a.snd⁻¹) := by ac_rfl
      _ = 1 := by simp) (inv_mul_cancel _)

/-- The antisymmetrizer homomorphism $H^2(\mathbb{Z}^n, \mathbb{T}) \to \mathbb{T}^{n(n-1)/2}$. -/
noncomputable def torusGroupTwoCohomologyHom (n : ℕ) :
    GroupTwoCohomology (Multiplicative (Fin n → ℤ)) →* (Matrix.StrictUpperIdx n → Circle) where
  toFun := Quotient.lift
    (fun ω p ↦ ω (torusLatticeGen p.1.1) (torusLatticeGen p.1.2) *
      (ω (torusLatticeGen p.1.2) (torusLatticeGen p.1.1))⁻¹)
    fun _ ω₂ h ↦ by
      obtain ⟨f, hf⟩ := GroupTwoCocycle.cohomologous_iff.mp h; funext p
      have hc : torusLatticeGen p.1.1 * torusLatticeGen p.1.2 =
          torusLatticeGen p.1.2 * torusLatticeGen p.1.1 := mul_comm _ _
      rw [hf, hf, hc, mul_inv, mul_inv, mul_inv, inv_inv]
      set a := f (torusLatticeGen p.1.1); set b := f (torusLatticeGen p.1.2)
      set c := f (torusLatticeGen p.1.2 * torusLatticeGen p.1.1)
      calc a * b * c⁻¹ * ω₂ _ _ * (b⁻¹ * a⁻¹ * c * (ω₂ _ _)⁻¹)
          = (a * a⁻¹) * (b * b⁻¹) * (c⁻¹ * c) * (ω₂ _ _ * (ω₂ _ _)⁻¹) := by ac_rfl
        _ = _ := by simp
  map_one' := funext fun _ ↦ by change (1 : Circle) * 1⁻¹ = 1; simp
  map_mul' a b := Quotient.inductionOn₂ a b fun ω₁ ω₂ ↦ funext fun p ↦ by
    change (ω₁ * ω₂) (torusLatticeGen p.1.1) (torusLatticeGen p.1.2) *
        ((ω₁ * ω₂) (torusLatticeGen p.1.2) (torusLatticeGen p.1.1))⁻¹ =
      (ω₁ (torusLatticeGen p.1.1) (torusLatticeGen p.1.2) *
          (ω₁ (torusLatticeGen p.1.2) (torusLatticeGen p.1.1))⁻¹) *
        (ω₂ (torusLatticeGen p.1.1) (torusLatticeGen p.1.2) *
          (ω₂ (torusLatticeGen p.1.2) (torusLatticeGen p.1.1))⁻¹)
    simp only [GroupTwoCocycle.mul_apply, mul_inv]; ac_rfl

/-- Bijectivity of `torusGroupTwoCohomologyHom n`. -/
theorem torusGroupTwoCohomologyHom_bijective (n : ℕ) :
    Function.Bijective (torusGroupTwoCohomologyHom n) := by
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun ω₁ ω₂ h ↦ ?_) hab
    apply GroupTwoCocycle.toCohomology_eq_iff.mpr
    let ω := ω₁ * ω₂⁻¹
    have hlt : ∀ {i j : Fin n}, i < j →
        ω (torusLatticeGen i) (torusLatticeGen j) = ω (torusLatticeGen j) (torusLatticeGen i) := by
      intro i j hij
      have hp := congrFun h ⟨(i, j), hij⟩
      change ω₁ (torusLatticeGen i) (torusLatticeGen j) *
          (ω₁ (torusLatticeGen j) (torusLatticeGen i))⁻¹ =
        ω₂ (torusLatticeGen i) (torusLatticeGen j) *
          (ω₂ (torusLatticeGen j) (torusLatticeGen i))⁻¹ at hp
      apply eq_of_mul_inv_eq_one
      simp only [ω, GroupTwoCocycle.mul_apply, GroupTwoCocycle.inv_apply, mul_inv, inv_inv]
      calc ω₁ (torusLatticeGen i) (torusLatticeGen j) * (ω₂ _ _)⁻¹ * ((ω₁ _ _)⁻¹ * ω₂ _ _)
          = (ω₁ _ _ * (ω₁ _ _)⁻¹) * (ω₂ _ _ * (ω₂ _ _)⁻¹)⁻¹ := by rw [mul_inv, inv_inv]; ac_rfl
        _ = 1 := by rw [hp, mul_inv_cancel]
    have hsymm : ∀ i j : Fin n,
        ω (torusLatticeGen i) (torusLatticeGen j) = ω (torusLatticeGen j) (torusLatticeGen i) :=
      fun i j ↦ match lt_trichotomy i j with
        | Or.inl hij => hlt hij | Or.inr (Or.inl rfl) => rfl | Or.inr (Or.inr hji) => (hlt hji).symm
    let s : Fin n → CentralExt ω := fun j ↦ ⟨1, torusLatticeGen j⟩
    have hs_comm : ∀ i j, Commute (s i) (s j) := fun i j ↦
      congrArg₂ CentralExt.mk (by change 1 * 1 * ω _ _ = 1 * 1 * ω _ _; rw [hsymm i j])
        (mul_comm _ _)
    let φ : Multiplicative (Fin n → ℤ) → CentralExt ω :=
      fun x ↦ (List.ofFn fun j : Fin n ↦ s j ^ Multiplicative.toAdd x j).prod
    have hφ_mul : ∀ x y, φ (x * y) = φ x * φ y := fun x y ↦ by
      simpa only [φ, toAdd_mul, Pi.add_apply] using list_prod_zpow_add s hs_comm _ _
    let proj : CentralExt ω →* Multiplicative (Fin n → ℤ) := ⟨⟨CentralExt.snd, rfl⟩, fun _ _ ↦ rfl⟩
    have hφ_snd : ∀ x, (φ x).snd = x := fun x ↦ by
      change proj (List.ofFn fun j : Fin n ↦ s j ^ Multiplicative.toAdd x j).prod = x
      rw [map_list_prod, List.map_ofFn]
      have hfun : (proj ∘ fun j : Fin n ↦ s j ^ Multiplicative.toAdd x j) =
          fun j : Fin n ↦ torusLatticeGen j ^ Multiplicative.toAdd x j :=
        funext fun j ↦ by simp only [Function.comp_apply, map_zpow]; rfl
      rw [hfun, list_prod_torusLatticeGen, ofAdd_toAdd]
    refine GroupTwoCocycle.isCoboundary_iff.mpr ⟨fun x ↦ (φ x).fst⁻¹, fun x y ↦ ?_⟩
    have hfst := congrArg CentralExt.fst (hφ_mul x y)
    change (φ (x * y)).fst = (φ x).fst * (φ y).fst * ω (φ x).snd (φ y).snd at hfst
    rw [hφ_snd x, hφ_snd y] at hfst; dsimp only; rw [hfst, inv_inv]
    calc ω x y = ((φ x).fst⁻¹ * (φ x).fst) * ((φ y).fst⁻¹ * (φ y).fst) * ω x y := by simp
      _ = _ := by ac_rfl
  · intro c
    let θ : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.ofStrictUpper fun p ↦ Complex.arg (c p : ℂ) / (2 * Real.pi)
    have hθ : θ.IsAlternating := Matrix.isAlternating_ofStrictUpper _
    refine ⟨(torusCocycle θ).toCohomology, funext fun p ↦ ?_⟩
    change torusCocycle θ _ _ * (torusCocycle θ _ _)⁻¹ = c p
    have hp : θ p.1.1 p.1.2 = Complex.arg (c p : ℂ) / (2 * Real.pi) :=
      Matrix.ofStrictUpper_apply_of_lt _ p
    rw [torusCocycle_commutator_gen hθ p.1.1 p.1.2, hp,
      mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
    apply Subtype.ext; rw [Circle.coe_exp]
    simpa using Complex.norm_mul_exp_arg_mul_I (c p : ℂ)

/-- **Explicit classification of $H^2(\mathbb{Z}^n, \mathbb{T})$:** the antisymmetrizer
$[\omega] \mapsto ((i < j) \mapsto \omega(e_i, e_j) \omega(e_j, e_i)^{-1})$ is a group isomorphism
`GroupTwoCohomology (Multiplicative (Fin n → ℤ)) ≃* (Matrix.StrictUpperIdx n → Circle)`. -/
noncomputable def torusGroupTwoCohomologyEquiv (n : ℕ) :
    GroupTwoCohomology (Multiplicative (Fin n → ℤ)) ≃* (Matrix.StrictUpperIdx n → Circle) :=
  MulEquiv.ofBijective (torusGroupTwoCohomologyHom n) (torusGroupTwoCohomologyHom_bijective n)

@[simp] theorem torusGroupTwoCohomologyEquiv_apply {n : ℕ}
    (ω : GroupTwoCocycle (Multiplicative (Fin n → ℤ))) (p : Matrix.StrictUpperIdx n) :
    torusGroupTwoCohomologyEquiv n ω.toCohomology p =
      ω (torusLatticeGen p.1.1) (torusLatticeGen p.1.2) *
        (ω (torusLatticeGen p.1.2) (torusLatticeGen p.1.1))⁻¹ := rfl

/-- Non-vacuity and non-tautology witnesses for `GroupTwoCocycle`, `IsCoboundary`, `Cohomologous`,
and `GroupTwoCohomology` on $\mathbb{Z}^2$. -/
theorem exists_nontrivial_torusCocycle_fin_two :
    let θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ))
    let ω := torusCocycle θ
    ω ≠ 1 ∧ ¬ ω.IsCoboundary ∧ ¬ ω.Cohomologous 1 ∧ ω.toCohomology ≠ 1 ∧
      (1 : GroupTwoCocycle (Multiplicative (Fin 2 → ℤ))).IsCoboundary := by
  dsimp only
  let θ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ))
  have hθ : θ.IsAlternating := Matrix.isAlternating_ofStrictUpper _
  let ω := torusCocycle θ
  have hpi : torusGroupTwoCohomologyEquiv 2 ω.toCohomology ⟨(0, 1), by decide⟩ =
      Circle.exp Real.pi := by
    have h01 : θ 0 1 = 1 / 2 := Matrix.ofStrictUpper_apply_of_lt _ ⟨(0, 1), by decide⟩
    rw [torusGroupTwoCohomologyEquiv_apply, torusCocycle_commutator_gen hθ, h01]; congr 1; ring
  have hne_coh : ω.toCohomology ≠ 1 := fun h1 ↦ by
    have h2 := congrFun (congrArg (torusGroupTwoCohomologyEquiv 2) h1) ⟨(0, 1), by decide⟩
    rw [hpi, map_one] at h2; exact Circle.exp_pi_ne_one h2
  have hnot_coh : ¬ ω.Cohomologous 1 := fun hc ↦
    hne_coh ((GroupTwoCocycle.toCohomology_eq_iff.mpr hc).trans GroupTwoCocycle.toCohomology_one)
  refine ⟨fun h1 ↦ hne_coh (congrArg GroupTwoCocycle.toCohomology h1),
    fun hc ↦ hnot_coh (by simpa [GroupTwoCocycle.Cohomologous]), hnot_coh, hne_coh,
    ⟨fun _ ↦ 1, fun _ _ ↦ by simp⟩⟩

/-- Nontriviality of `GroupTwoCocycle (Multiplicative (Fin 2 → ℤ))`. -/
instance instNontrivialGroupTwoCocycleFinTwo :
    Nontrivial (GroupTwoCocycle (Multiplicative (Fin 2 → ℤ))) :=
  ⟨⟨torusCocycle (Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ))), 1,
    exists_nontrivial_torusCocycle_fin_two.1⟩⟩

/-- Nontriviality of `GroupTwoCohomology (Multiplicative (Fin 2 → ℤ))`. -/
instance instNontrivialGroupTwoCohomologyFinTwo :
    Nontrivial (GroupTwoCohomology (Multiplicative (Fin 2 → ℤ))) :=
  ⟨⟨(torusCocycle (Matrix.ofStrictUpper (fun _ ↦ (1 / 2 : ℝ)))).toCohomology, 1,
    exists_nontrivial_torusCocycle_fin_two.2.2.2.1⟩⟩

/-- Nontriviality of `GroupoidTwoCocycle (SingleObj G)` for nontrivial `GroupTwoCocycle G`. -/
instance instNontrivialGroupoidTwoCocycleSingleObj (G : Type*) [Group G]
    [Nontrivial (GroupTwoCocycle G)]
    [TopologicalSpace (SingleObj G)] [TopologicalSpace (Quiver.Total (SingleObj G))]
    [DiscreteTopology (Quiver.Total (SingleObj G))] :
    Nontrivial (GroupoidTwoCocycle (SingleObj G)) := by
  obtain ⟨ω₁, ω₂, hne⟩ := exists_pair_ne (GroupTwoCocycle G)
  refine ⟨⟨ω₁.toGroupoidTwoCocycle, ω₂.toGroupoidTwoCocycle, fun heq ↦ hne ?_⟩⟩
  refine GroupTwoCocycle.ext (funext fun g ↦ funext fun h ↦ ?_)
  exact congrFun (congrArg DFunLike.coe heq)
    ⟨(⟨SingleObj.star G, SingleObj.star G, h⟩, ⟨SingleObj.star G, SingleObj.star G, g⟩), rfl⟩

end GroupTwoCocycle

/-! ### Section 3: Reduced Twisted Group $C^*$-Algebras -/

section TwistedGroupCStar

/-- Weighted permutation linear isometry $f \mapsto (x \mapsto u(x) f(\sigma(x)))$ on
$\ell^2(\iota)$. -/
noncomputable def lpWeightedEquivIso {ι : Type*} (σ : ι ≃ ι) (u : ι → Circle) :
    lp (fun _ : ι ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun x ↦ (u x : ℂ) * f (σ x), by
    change Memℓp (fun x : ι ↦ (u x : ℂ) * f (σ x)) 2
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    rw [memℓp_gen_iff hpos]
    exact (σ.summable_iff.mpr ((lp.memℓp f).summable hpos)).congr fun x ↦ by
      change ‖f (σ x)‖ ^ _ = ‖(u x : ℂ) * f (σ x)‖ ^ _; rw [norm_mul, Circle.norm_coe, one_mul]⟩
  map_add' _ _ := by ext x; exact mul_add _ _ _
  map_smul' c _ := by ext x; change _ * (c * _) = c * (_ * _); ring
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
    refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
    dsimp only; rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    change ∑' x, ‖(u x : ℂ) * f (σ x)‖ ^ (2 : ENNReal).toReal = _
    simp_rw [norm_mul, Circle.norm_coe, one_mul]
    exact σ.tsum_eq fun x ↦ ‖f x‖ ^ (2 : ENNReal).toReal

variable {G : Type*} [Group G]

/-- The $\omega$-twisted left regular linear isometry $\lambda^\omega_g$ on
$\ell^2(G, \mathbb{C})$. -/
noncomputable def twistedLeftRegularIsometry (ω : GroupTwoCocycle G) (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  lpWeightedEquivIso (Equiv.mulLeft g⁻¹) (fun x ↦ ω g (g⁻¹ * x))

/-- The $\omega$-twisted left regular operator $\lambda^\omega_g \in \mathcal{B}(\ell^2(G))$. -/
noncomputable def twistedLeftRegularCLM (ω : GroupTwoCocycle G) (g : G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  (twistedLeftRegularIsometry ω g).toContinuousLinearMap

@[simp] theorem twistedLeftRegularCLM_apply (ω : GroupTwoCocycle G) (g : G)
    (f : lp (fun _ : G ↦ ℂ) 2) (x : G) :
    twistedLeftRegularCLM ω g f x = ((ω g (g⁻¹ * x) : Circle) : ℂ) * f (g⁻¹ * x) := rfl

/-- Action of `twistedLeftRegularCLM ω g` on a Kronecker delta vector `lp.single 2 h c`. -/
theorem twistedLeftRegularCLM_single [DecidableEq G] (ω : GroupTwoCocycle G) (g h : G) (c : ℂ) :
    twistedLeftRegularCLM ω g (lp.single 2 h c) =
      lp.single 2 (g * h) (((ω g h : Circle) : ℂ) * c) := by
  ext x; rw [twistedLeftRegularCLM_apply, lp.single_apply, lp.single_apply]
  by_cases hx : x = g * h
  · subst hx; simp
  · have hx' : g⁻¹ * x ≠ h := fun h' ↦ hx (by rw [← h', mul_inv_cancel_left])
    simp [hx, hx']

@[simp] theorem twistedLeftRegularCLM_one (ω : GroupTwoCocycle G) :
    twistedLeftRegularCLM ω 1 = 1 := by ext f x; simp [twistedLeftRegularCLM_apply]

/-- Projective representation law: $\lambda^\omega_g \lambda^\omega_h = \omega(g, h)
\lambda^\omega_{gh}$. -/
theorem twistedLeftRegularCLM_mul (ω : GroupTwoCocycle G) (g h : G) :
    twistedLeftRegularCLM ω g * twistedLeftRegularCLM ω h =
      ((ω g h : Circle) : ℂ) • twistedLeftRegularCLM ω (g * h) := by
  ext f x
  change ((ω g (g⁻¹ * x) : Circle) : ℂ) * (((ω h (h⁻¹ * (g⁻¹ * x)) : Circle) : ℂ) *
      f (h⁻¹ * (g⁻¹ * x))) =
    ((ω g h : Circle) : ℂ) * (((ω (g * h) ((g * h)⁻¹ * x) : Circle) : ℂ) * f ((g * h)⁻¹ * x))
  have hmul : h⁻¹ * (g⁻¹ * x) = (g * h)⁻¹ * x := by rw [mul_inv_rev, mul_assoc]
  have hcoc : ω g (g⁻¹ * x) * ω h ((g * h)⁻¹ * x) = ω g h * ω (g * h) ((g * h)⁻¹ * x) := by
    have hc := ω.cocycle g h ((g * h)⁻¹ * x)
    rw [show h * ((g * h)⁻¹ * x) = g⁻¹ * x by rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_left]]
      at hc
    rw [mul_comm (ω g (g⁻¹ * x)), ← hc]
  have hcoe : ((ω g (g⁻¹ * x) : Circle) : ℂ) * ((ω h ((g * h)⁻¹ * x) : Circle) : ℂ) =
      ((ω g h : Circle) : ℂ) * ((ω (g * h) ((g * h)⁻¹ * x) : Circle) : ℂ) := by
    rw [← Circle.coe_mul, ← Circle.coe_mul, hcoc]
  rw [hmul, ← mul_assoc, ← mul_assoc, hcoe]

/-- Adjoint formula: $(\lambda^\omega_g)^* = \omega(g, g^{-1})^{-1} \lambda^\omega_{g^{-1}}$. -/
theorem star_twistedLeftRegularCLM (ω : GroupTwoCocycle G) (g : G) :
    star (twistedLeftRegularCLM ω g) =
      (((ω g g⁻¹)⁻¹ : Circle) : ℂ) • twistedLeftRegularCLM ω g⁻¹ := by
  set T := (((ω g g⁻¹)⁻¹ : Circle) : ℂ) • twistedLeftRegularCLM ω g⁻¹
  have hmul : twistedLeftRegularCLM ω g * T = 1 := by
    change twistedLeftRegularCLM ω g * ((((ω g g⁻¹)⁻¹ : Circle) : ℂ) •
      twistedLeftRegularCLM ω g⁻¹) = 1
    rw [mul_smul_comm, twistedLeftRegularCLM_mul, mul_inv_cancel, twistedLeftRegularCLM_one,
      smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro y x
  calc ⟪T y, x⟫_ℂ = ⟪twistedLeftRegularIsometry ω g (T y), twistedLeftRegularIsometry ω g x⟫_ℂ :=
        ((twistedLeftRegularIsometry ω g).inner_map_map _ _).symm
    _ = ⟪(twistedLeftRegularCLM ω g * T) y, twistedLeftRegularCLM ω g x⟫_ℂ := rfl
    _ = ⟪y, twistedLeftRegularCLM ω g x⟫_ℂ := by rw [hmul]; rfl

/-- Each twisted left regular operator `twistedLeftRegularCLM ω g` is unitary. -/
theorem twistedLeftRegularCLM_mem_unitary (ω : GroupTwoCocycle G) (g : G) :
    twistedLeftRegularCLM ω g ∈ unitary (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  ⟨by rw [star_twistedLeftRegularCLM, smul_mul_assoc, twistedLeftRegularCLM_mul, inv_mul_cancel,
        twistedLeftRegularCLM_one, smul_smul, ← Circle.coe_mul, ← ω.inv_mul_eq, inv_mul_cancel,
        Circle.coe_one, one_smul],
   by rw [star_twistedLeftRegularCLM, mul_smul_comm, twistedLeftRegularCLM_mul, mul_inv_cancel,
        twistedLeftRegularCLM_one, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one,
        one_smul]⟩

/-- The norm-closed unital $*$-subalgebra of $\mathcal{B}(\ell^2(H))$ generated by
$\{\lambda^\omega_g : g \in H\}$. -/
noncomputable def twistedGroupSubalgebra (H : Type*) [Group H] (ω : GroupTwoCocycle H) :
    StarSubalgebra ℂ (lp (fun _ : H ↦ ℂ) 2 →L[ℂ] lp (fun _ : H ↦ ℂ) 2) :=
  (StarAlgebra.adjoin ℂ (Set.range (twistedLeftRegularCLM ω))).topologicalClosure

/-- `twistedGroupSubalgebra G ω` is topologically closed. -/
instance isClosed_twistedGroupSubalgebra (ω : GroupTwoCocycle G) :
    IsClosed (twistedGroupSubalgebra G ω :
      Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- The **reduced twisted group $C^*$-algebra** $C^*_r(H, \omega)$ on $\ell^2(H, \mathbb{C})$. -/
def TwistedGroupCStar (H : Type*) [Group H] (ω : GroupTwoCocycle H) : Type _ :=
  twistedGroupSubalgebra H ω

/-- Canonical unital $C^*$-algebra structure on `TwistedGroupCStar G ω`. -/
noncomputable instance instCStarAlgebraTwistedGroupCStar (ω : GroupTwoCocycle G) :
    CStarAlgebra (TwistedGroupCStar G ω) :=
  inferInstanceAs <| CStarAlgebra (twistedGroupSubalgebra G ω)

/-- Canonical spectral partial order on `TwistedGroupCStar G ω`. -/
noncomputable instance instPartialOrderTwistedGroupCStar (ω : GroupTwoCocycle G) :
    PartialOrder (TwistedGroupCStar G ω) := CStarAlgebra.spectralOrder _

/-- Canonical `StarOrderedRing` structure on `TwistedGroupCStar G ω`. -/
noncomputable instance instStarOrderedRingTwistedGroupCStar (ω : GroupTwoCocycle G) :
    StarOrderedRing (TwistedGroupCStar G ω) := CStarAlgebra.spectralOrderedRing _

/-- Faithful inclusion $C^*_r(G, \omega) \hookrightarrow \mathcal{B}(\ell^2(G))$. -/
noncomputable def TwistedGroupCStar.val (ω : GroupTwoCocycle G) :
    TwistedGroupCStar G ω →⋆ₐ[ℂ] (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
  (twistedGroupSubalgebra G ω).subtype

/-- `TwistedGroupCStar.val ω` is injective. -/
theorem TwistedGroupCStar.val_injective (ω : GroupTwoCocycle G) :
    Function.Injective (TwistedGroupCStar.val ω) := Subtype.val_injective

/-- Constructor for `TwistedGroupCStar G ω`. -/
def TwistedGroupCStar.mk (ω : GroupTwoCocycle G)
    (T : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)
    (hT : T ∈ twistedGroupSubalgebra G ω) : TwistedGroupCStar G ω := ⟨T, hT⟩

@[simp] theorem TwistedGroupCStar.val_mk (ω : GroupTwoCocycle G) (T hT) :
    TwistedGroupCStar.val ω (TwistedGroupCStar.mk ω T hT) = T := rfl

/-- Nontriviality of `TwistedGroupCStar G ω` for every group `G` and $2$-cocycle `ω`. -/
instance instNontrivialTwistedGroupCStar (ω : GroupTwoCocycle G) :
    Nontrivial (TwistedGroupCStar G ω) := by
  classical
  refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
  have h1 := congrArg (fun a : TwistedGroupCStar G ω ↦
    TwistedGroupCStar.val ω a (lp.single 2 (1 : G) (1 : ℂ)) (1 : G)) h
  simp [lp.single_apply] at h1

/-- Each twisted left regular operator lies in `twistedGroupSubalgebra G ω`. -/
theorem twistedLeftRegularCLM_mem_twistedGroupSubalgebra (ω : GroupTwoCocycle G) (g : G) :
    twistedLeftRegularCLM ω g ∈ twistedGroupSubalgebra G ω :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨g, rfl⟩)

/-- Canonical generating unitary $\lambda^\omega_g \in \mathcal{U}(C^*_r(G, \omega))$. -/
noncomputable def twistedLeftRegular (ω : GroupTwoCocycle G) (g : G) :
    unitary (TwistedGroupCStar G ω) :=
  ⟨TwistedGroupCStar.mk ω (twistedLeftRegularCLM ω g)
      (twistedLeftRegularCLM_mem_twistedGroupSubalgebra ω g),
    TwistedGroupCStar.val_injective ω (by
      rw [map_mul, map_star, map_one, TwistedGroupCStar.val_mk]
      exact (twistedLeftRegularCLM_mem_unitary ω g).1),
    TwistedGroupCStar.val_injective ω (by
      rw [map_mul, map_star, map_one, TwistedGroupCStar.val_mk]
      exact (twistedLeftRegularCLM_mem_unitary ω g).2)⟩

@[simp] theorem val_twistedLeftRegular (ω : GroupTwoCocycle G) (g : G) :
    TwistedGroupCStar.val ω (twistedLeftRegular ω g : TwistedGroupCStar G ω) =
      twistedLeftRegularCLM ω g := rfl

@[simp] theorem twistedLeftRegular_one (ω : GroupTwoCocycle G) :
    (twistedLeftRegular ω 1 : TwistedGroupCStar G ω) = 1 :=
  TwistedGroupCStar.val_injective ω (by simp)

/-- Projective multiplication law in `TwistedGroupCStar G ω`. -/
theorem twistedLeftRegular_mul (ω : GroupTwoCocycle G) (g h : G) :
    (twistedLeftRegular ω g : TwistedGroupCStar G ω) *
        (twistedLeftRegular ω h : TwistedGroupCStar G ω) =
      ((ω g h : Circle) : ℂ) • (twistedLeftRegular ω (g * h) : TwistedGroupCStar G ω) :=
  TwistedGroupCStar.val_injective ω (by simpa using twistedLeftRegularCLM_mul ω g h)

/-- Adjoint formula for `twistedLeftRegular ω g` in `TwistedGroupCStar G ω`. -/
theorem star_twistedLeftRegular (ω : GroupTwoCocycle G) (g : G) :
    star (twistedLeftRegular ω g : TwistedGroupCStar G ω) =
      (((ω g g⁻¹)⁻¹ : Circle) : ℂ) • (twistedLeftRegular ω g⁻¹ : TwistedGroupCStar G ω) :=
  TwistedGroupCStar.val_injective ω (by
    rw [map_star, map_smul]; exact star_twistedLeftRegularCLM ω g)

/-- Standard unit basis vector $\delta_g \in \ell^2(G, \mathbb{C})$ supported at `g`. -/
noncomputable def groupDelta (g : G) : lp (fun _ : G ↦ ℂ) 2 :=
  let _ := Classical.decEq G
  lp.single 2 g (1 : ℂ)

omit [Group G] in
@[simp] theorem norm_groupDelta (g : G) : ‖groupDelta g‖ = 1 := by
  classical rw [groupDelta, lp.norm_single (by norm_num)]; exact norm_one

omit [Group G] in
theorem groupDelta_eq_single [DecidableEq G] (g : G) :
    groupDelta g = lp.single (E := fun _ : G ↦ ℂ) 2 g (1 : ℂ) := by
  ext x; simp only [groupDelta, lp.single_apply, Pi.single_apply]; split_ifs <;> rfl

/-- Canonical vector-state trace $\tau_\omega(T) = \langle \delta_1, T \delta_1 \rangle$ on
$C^*_r(G, \omega)$. -/
noncomputable def twistedGroupTrace (ω : GroupTwoCocycle G) : TwistedGroupCStar G ω →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun T ↦ ⟪groupDelta (1 : G), TwistedGroupCStar.val ω T (groupDelta (1 : G))⟫_ℂ
      map_add' := fun _ _ ↦ by rw [map_add, FunLike.coe_add, Pi.add_apply, inner_add_right]
      map_smul' := fun _ _ ↦ by
        rw [map_smul, FunLike.coe_smul, Pi.smul_apply, inner_smul_right]; rfl }
    fun T hT ↦ by
      obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hT
      change 0 ≤ ⟪groupDelta (1 : G),
        TwistedGroupCStar.val ω (star S * S) (groupDelta (1 : G))⟫_ℂ
      rw [map_mul, map_star, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
      exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, (Complex.ofReal_im _).symm⟩

/-- Evaluation formula for `twistedGroupTrace ω`. -/
theorem twistedGroupTrace_apply (ω : GroupTwoCocycle G) (T : TwistedGroupCStar G ω) :
    twistedGroupTrace ω T =
      ⟪groupDelta (1 : G), TwistedGroupCStar.val ω T (groupDelta (1 : G))⟫_ℂ := rfl

@[simp] theorem twistedGroupTrace_one (ω : GroupTwoCocycle G) : twistedGroupTrace ω 1 = 1 := by
  classical
  rw [twistedGroupTrace_apply, map_one, one_apply_eq_self, groupDelta_eq_single,
    lp.inner_single_left]
  simp [lp.single_apply]

/-- On group generators, `twistedGroupTrace ω` picks out the identity element. -/
theorem twistedGroupTrace_leftRegular (ω : GroupTwoCocycle G) (g : G) :
    let _ := Classical.decEq G
    twistedGroupTrace ω (twistedLeftRegular ω g : TwistedGroupCStar G ω) =
      if g = 1 then 1 else 0 := by
  classical
  rw [twistedGroupTrace_apply, val_twistedLeftRegular, groupDelta_eq_single,
    twistedLeftRegularCLM_single, mul_one, GroupTwoCocycle.one_right, Circle.coe_one, one_mul,
    lp.inner_single_left]
  simp [lp.single_apply, Pi.single_apply, eq_comm]

private lemma twistedGroupSubalgebra_eq_span_closure (ω : GroupTwoCocycle G) :
    (twistedGroupSubalgebra G ω : Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) =
      closure (Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)) :
        Set (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2)) := by
  let S : StarSubalgebra ℂ (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    { carrier := (Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)) : Set _)
      add_mem' := fun ha hb ↦ add_mem ha hb
      one_mem' := Submodule.subset_span (Set.mem_range.mpr ⟨1, twistedLeftRegularCLM_one ω⟩)
      mul_mem' := fun {a b} ha hb ↦ by
        refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h) ha
        rcases hx with ⟨g, rfl⟩
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h) hb
        rcases hy with ⟨h, rfl⟩
        rw [twistedLeftRegularCLM_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g * h, rfl⟩)
      algebraMap_mem' := fun c ↦ by
        rw [Algebra.algebraMap_eq_smul_one, ← twistedLeftRegularCLM_one ω]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      star_mem' := fun {a} ha ↦ by
        refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [star_add]; exact add_mem h₁ h₂)
          (fun _ _ _ h ↦ by rw [star_smul]; exact Submodule.smul_mem _ _ h) ha
        rcases hx with ⟨g, rfl⟩
        rw [star_twistedLeftRegularCLM]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g⁻¹, rfl⟩) }
  have h1 : StarAlgebra.adjoin ℂ (Set.range (twistedLeftRegularCLM ω)) ≤ S :=
    StarAlgebra.adjoin_le fun _ hy ↦ Submodule.subset_span hy
  have h2 : Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)) ≤
      (StarAlgebra.adjoin ℂ (Set.range (twistedLeftRegularCLM ω))).toSubmodule :=
    Submodule.span_le.mpr fun _ hy ↦ StarAlgebra.subset_adjoin ℂ _ hy
  exact congrArg closure (Set.Subset.antisymm (fun _ hx ↦ h1 hx) (fun _ hx ↦ h2 hx))

/-- `twistedGroupTrace ω` is a tracial state on $C^*_r(G, \omega)$. -/
theorem twistedGroupTrace_isTracialState (ω : GroupTwoCocycle G) :
    (twistedGroupTrace ω).IsTracialState := by
  classical
  refine ⟨twistedGroupTrace_one ω, fun x y ↦ ?_⟩
  let τ : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) →ₗ[ℂ] ℂ :=
    { toFun := fun T ↦ ⟪groupDelta (1 : G), T (groupDelta (1 : G))⟫_ℂ
      map_add' := fun _ _ ↦ by rw [FunLike.coe_add, Pi.add_apply, inner_add_right]
      map_smul' := fun _ _ ↦ by rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_right]; rfl }
  have hcont : Continuous τ :=
    continuous_const.inner (ContinuousLinearMap.apply ℂ _ (groupDelta (1 : G))).continuous
  have hspan : ∀ A ∈ Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)),
      ∀ B ∈ Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)), τ (A * B) = τ (B * A) := by
    intro A hA B hB
    refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, map_add, map_add, h₁, h₂])
      (fun _ _ _ h ↦ by rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h]) hA
    rcases ha with ⟨g, rfl⟩
    refine Submodule.span_induction (fun b hb ↦ ?_) (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, add_mul, map_add, map_add, h₁, h₂])
      (fun _ _ _ h ↦ by rw [mul_smul_comm, smul_mul_assoc, map_smul, map_smul, h]) hB
    rcases hb with ⟨h, rfl⟩
    change twistedGroupTrace ω ((twistedLeftRegular ω g : _) * (twistedLeftRegular ω h : _)) =
      twistedGroupTrace ω ((twistedLeftRegular ω h : _) * (twistedLeftRegular ω g : _))
    rw [twistedLeftRegular_mul, twistedLeftRegular_mul, map_smul, map_smul,
      twistedGroupTrace_leftRegular, twistedGroupTrace_leftRegular]
    by_cases hgh : g * h = 1
    · obtain rfl : h = g⁻¹ := eq_inv_of_mul_eq_one_right hgh; simp [ω.inv_mul_eq]
    · have hhg : h * g ≠ 1 := fun h1 ↦ hgh (by
        obtain rfl : h = g⁻¹ := eq_inv_of_mul_eq_one_left h1; exact mul_inv_cancel g)
      simp [hgh, hhg]
  have hcl1 : ∀ A ∈ Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)),
      ∀ B ∈ (twistedGroupSubalgebra G ω : Set _), τ (A * B) = τ (B * A) := fun A hA B hB ↦ by
    rw [twistedGroupSubalgebra_eq_span_closure] at hB
    exact (isClosed_eq (hcont.comp (continuous_const.mul continuous_id))
      (hcont.comp (continuous_id.mul continuous_const))).closure_subset_iff.mpr (hspan A hA) hB
  have hx : x.1 ∈ closure (Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)) : Set _) := by
    rw [← twistedGroupSubalgebra_eq_span_closure]; exact x.2
  exact (isClosed_eq (hcont.comp (continuous_id.mul continuous_const))
    (hcont.comp (continuous_const.mul continuous_id))).closure_subset_iff.mpr
    (fun a ha ↦ hcl1 a ha _ y.2) hx

private noncomputable def twistedRightRegularCLM (ω : GroupTwoCocycle G) (h : G) :
    lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2 :=
  (lpWeightedEquivIso (Equiv.mulRight h) (fun x ↦ (ω x h)⁻¹)).toContinuousLinearMap

/-- `twistedGroupTrace ω` is faithful on $C^*_r(G, \omega)$. -/
theorem twistedGroupTrace_isFaithful (ω : GroupTwoCocycle G) :
    (twistedGroupTrace ω).IsFaithful := by
  classical
  intro T hT
  have hzero1 : TwistedGroupCStar.val ω T (groupDelta (1 : G)) = 0 := by
    rw [twistedGroupTrace_apply, map_mul, map_star, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_zero] at hT
    exact hT
  have hcomm : ∀ h : G,
      TwistedGroupCStar.val ω T * twistedRightRegularCLM ω h =
        twistedRightRegularCLM ω h * TwistedGroupCStar.val ω T := fun h ↦ by
    have hcomm_span : ∀ A ∈ Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)),
        A * twistedRightRegularCLM ω h = twistedRightRegularCLM ω h * A := fun A hA ↦ by
      refine Submodule.span_induction (fun a ha ↦ ?_) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul, mul_add, h₁, h₂])
        (fun _ _ _ h' ↦ by rw [smul_mul_assoc, mul_smul_comm, h']) hA
      rcases ha with ⟨g, rfl⟩; ext f x
      change ((ω g (g⁻¹ * x) : Circle) : ℂ) * ((((ω (g⁻¹ * x) h)⁻¹ : Circle) : ℂ) *
          f (g⁻¹ * x * h)) =
        (((ω x h)⁻¹ : Circle) : ℂ) * (((ω g (g⁻¹ * (x * h)) : Circle) : ℂ) * f (g⁻¹ * (x * h)))
      rw [mul_assoc g⁻¹ x h]; simp only [← mul_assoc]; congr 1
      have hcoc : ω g (g⁻¹ * x) * ω x h = ω (g⁻¹ * x) h * ω g (g⁻¹ * (x * h)) := by
        simpa [mul_assoc] using ω.cocycle g (g⁻¹ * x) h
      have heq : ω g (g⁻¹ * x) * (ω (g⁻¹ * x) h)⁻¹ = (ω x h)⁻¹ * ω g (g⁻¹ * (x * h)) := by
        calc ω g (g⁻¹ * x) * (ω (g⁻¹ * x) h)⁻¹
            = ((ω x h)⁻¹ * ω x h) * (ω g (g⁻¹ * x) * (ω (g⁻¹ * x) h)⁻¹) := by
                rw [inv_mul_cancel, one_mul]
          _ = (ω x h)⁻¹ * (ω g (g⁻¹ * x) * ω x h) * (ω (g⁻¹ * x) h)⁻¹ := by ac_rfl
          _ = (ω x h)⁻¹ * ω g (g⁻¹ * (x * h)) * (ω (g⁻¹ * x) h * (ω (g⁻¹ * x) h)⁻¹) := by
                rw [hcoc]; ac_rfl
          _ = _ := by rw [mul_inv_cancel, mul_one]
      have hcoe := congrArg (fun z : Circle ↦ (z : ℂ)) heq
      rw [mul_assoc g⁻¹ x h]; simpa only [Circle.coe_mul] using hcoe
    have hmem : T.1 ∈ closure (Submodule.span ℂ (Set.range (twistedLeftRegularCLM ω)) : Set _) := by
      rw [← twistedGroupSubalgebra_eq_span_closure]; exact T.2
    exact (isClosed_eq (continuous_id.mul continuous_const)
      (continuous_const.mul continuous_id)).closure_subset_iff.mpr hcomm_span hmem
  have hzero_single : ∀ h : G, TwistedGroupCStar.val ω T (groupDelta h) = 0 := fun h ↦ by
    have hr : twistedRightRegularCLM ω h⁻¹ (groupDelta (1 : G)) =
        (((ω h h⁻¹)⁻¹ : Circle) : ℂ) • groupDelta h := by
      ext x; rw [groupDelta_eq_single, groupDelta_eq_single]
      change (((ω x h⁻¹)⁻¹ : Circle) : ℂ) *
          (lp.single (E := fun _ : G ↦ ℂ) 2 (1 : G) (1 : ℂ)) (x * h⁻¹) =
        (((ω h h⁻¹)⁻¹ : Circle) : ℂ) * (lp.single (E := fun _ : G ↦ ℂ) 2 h (1 : ℂ)) x
      rw [lp.single_apply, lp.single_apply]
      by_cases hx : x = h
      · subst hx; simp
      · have hx' : x * h⁻¹ ≠ 1 := fun h1 ↦ hx (eq_of_mul_inv_eq_one h1); simp [hx, hx']
    have hval := congrArg (fun S : _ →L[ℂ] _ ↦ S (groupDelta (1 : G))) (hcomm h⁻¹)
    change TwistedGroupCStar.val ω T (twistedRightRegularCLM ω h⁻¹ (groupDelta (1 : G))) =
      twistedRightRegularCLM ω h⁻¹ (TwistedGroupCStar.val ω T (groupDelta (1 : G))) at hval
    rw [hr, map_smul, hzero1, map_zero] at hval
    exact (smul_eq_zero.mp hval).resolve_left (Circle.coe_ne_zero _)
  apply TwistedGroupCStar.val_injective ω; rw [map_zero]; ext f
  have hself : TwistedGroupCStar.val ω T f = 0 := inner_self_eq_zero.mp (by
    have h1 : (TwistedGroupCStar.val ω T).adjoint (TwistedGroupCStar.val ω T f) = 0 := by
      ext h
      have hh : ⟪lp.single (E := fun _ : G ↦ ℂ) 2 h (1 : ℂ),
          (TwistedGroupCStar.val ω T).adjoint (TwistedGroupCStar.val ω T f)⟫_ℂ = 0 := by
        rw [← groupDelta_eq_single, ContinuousLinearMap.adjoint_inner_right, hzero_single h,
          inner_zero_left]
      rw [lp.inner_single_left] at hh; simpa using hh
    rw [← ContinuousLinearMap.adjoint_inner_left, h1, inner_zero_left])
  exact congrArg (fun ξ : lp (fun _ : G ↦ ℂ) 2 ↦ ξ _) hself

/-- Cohomologous $2$-cocycles induce canonically $*$-isomorphic reduced twisted group
$C^*$-algebras preserving the canonical tracial state. -/
theorem twistedGroupCStar_equiv_of_cohomologous {ω₁ ω₂ : GroupTwoCocycle G}
    (h : ω₁.Cohomologous ω₂) :
    ∃ e : TwistedGroupCStar G ω₁ ≃⋆ₐ[ℂ] TwistedGroupCStar G ω₂,
      ∀ a, twistedGroupTrace ω₂ (e a) = twistedGroupTrace ω₁ a := by
  classical
  obtain ⟨f, hf⟩ := GroupTwoCocycle.cohomologous_iff.mp h
  have hf1 : f 1 = 1 := by
    have h1 := hf 1 1; simp only [GroupTwoCocycle.one_left, mul_one, mul_inv_cancel_right] at h1
    exact h1.symm
  let D := (lpWeightedEquivIso (Equiv.refl G) f).toContinuousLinearMap
  let Dinv := (lpWeightedEquivIso (Equiv.refl G) fun x ↦ (f x)⁻¹).toContinuousLinearMap
  have hDDinv : D * Dinv = 1 := by
    ext ξ x; change (f x : ℂ) * ((((f x)⁻¹ : Circle) : ℂ) * ξ x) = ξ x
    rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  have hDinvD : Dinv * D = 1 := by
    ext ξ x; change (((f x)⁻¹ : Circle) : ℂ) * ((f x : ℂ) * ξ x) = ξ x
    rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  have hDstar : star D = Dinv := by
    rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]
    intro y x
    calc ⟪Dinv y, x⟫_ℂ = ⟪lpWeightedEquivIso (Equiv.refl G) f (Dinv y),
          lpWeightedEquivIso (Equiv.refl G) f x⟫_ℂ :=
            ((lpWeightedEquivIso (Equiv.refl G) f).inner_map_map _ _).symm
      _ = ⟪(D * Dinv) y, D x⟫_ℂ := rfl
      _ = ⟪y, D x⟫_ℂ := by rw [hDDinv]; rfl
  let conj : (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) ≃⋆ₐ[ℂ]
      (lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2) :=
    { toFun := fun T ↦ D * T * Dinv, invFun := fun T ↦ Dinv * T * D
      left_inv := fun T ↦ by
        dsimp only; rw [← mul_assoc, ← mul_assoc, hDinvD, one_mul, mul_assoc, hDinvD, mul_one]
      right_inv := fun T ↦ by
        dsimp only; rw [← mul_assoc, ← mul_assoc, hDDinv, one_mul, mul_assoc, hDDinv, mul_one]
      map_mul' := fun _ _ ↦ by simp only [mul_assoc, ← mul_assoc Dinv D, hDinvD, one_mul]
      map_add' := fun _ _ ↦ by rw [mul_add, add_mul]
      map_smul' := fun _ _ ↦ by simp only [mul_smul_comm, smul_mul_assoc]
      map_star' := fun _ ↦ by rw [star_mul, star_mul, ← hDstar, star_star, mul_assoc] }
  have hconj_gen : ∀ g : G,
      conj (twistedLeftRegularCLM ω₁ g) = (f g : ℂ) • twistedLeftRegularCLM ω₂ g := fun g ↦ by
    ext ξ x
    change (f x : ℂ) * (((ω₁ g (g⁻¹ * x) : Circle) : ℂ) *
        ((((f (g⁻¹ * x))⁻¹ : Circle) : ℂ) * ξ (g⁻¹ * x))) =
      (f g : ℂ) * (((ω₂ g (g⁻¹ * x) : Circle) : ℂ) * ξ (g⁻¹ * x))
    have hc := congrArg (fun z : Circle ↦ (z : ℂ)) (hf g (g⁻¹ * x))
    rw [mul_inv_cancel_left] at hc; simp only [Circle.coe_mul] at hc
    rw [hc]; simp only [← mul_assoc]; congr 1
    have h1 : (f x : ℂ) * ((f x)⁻¹ : Circle) = 1 := by
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    have h2 : (f (g⁻¹ * x) : ℂ) * ((f (g⁻¹ * x))⁻¹ : Circle) = 1 := by
      rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    calc (f x : ℂ) * (f g : ℂ) * (f (g⁻¹ * x) : ℂ) * ((f x)⁻¹ : Circle) *
            (ω₂ g (g⁻¹ * x) : ℂ) * ((f (g⁻¹ * x))⁻¹ : Circle)
        = (f g : ℂ) * (ω₂ g (g⁻¹ * x) : ℂ) * ((f x : ℂ) * ((f x)⁻¹ : Circle)) *
            ((f (g⁻¹ * x) : ℂ) * ((f (g⁻¹ * x))⁻¹ : Circle)) := by ring
      _ = (f g : ℂ) * (ω₂ g (g⁻¹ * x) : ℂ) := by rw [h1, h2, mul_one, mul_one]
  have hmem_fwd : ∀ a : TwistedGroupCStar G ω₁, conj a.1 ∈ twistedGroupSubalgebra G ω₂ := fun a ↦
    StarSubalgebra.topologicalClosure_minimal (s := StarAlgebra.adjoin ℂ
      (Set.range (twistedLeftRegularCLM ω₁)))
      (t := (twistedGroupSubalgebra G ω₂).comap conj.toStarAlgHom)
      (StarAlgebra.adjoin_le fun _ hx ↦ by
        rcases hx with ⟨g, rfl⟩
        change conj (twistedLeftRegularCLM ω₁ g) ∈ twistedGroupSubalgebra G ω₂
        rw [hconj_gen g]
        exact Subalgebra.smul_mem _ (twistedLeftRegularCLM_mem_twistedGroupSubalgebra ω₂ g) _)
      ((isClosed_twistedGroupSubalgebra ω₂).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)) a.2
  have hmem_bwd : ∀ b : TwistedGroupCStar G ω₂,
      conj.symm b.1 ∈ twistedGroupSubalgebra G ω₁ := fun b ↦
    StarSubalgebra.topologicalClosure_minimal (s := StarAlgebra.adjoin ℂ
      (Set.range (twistedLeftRegularCLM ω₂)))
      (t := (twistedGroupSubalgebra G ω₁).comap conj.symm.toStarAlgHom)
      (StarAlgebra.adjoin_le fun _ hx ↦ by
        rcases hx with ⟨g, rfl⟩
        change conj.symm (twistedLeftRegularCLM ω₂ g) ∈ twistedGroupSubalgebra G ω₁
        have hgen_inv : conj.symm (twistedLeftRegularCLM ω₂ g) =
            (((f g)⁻¹ : Circle) : ℂ) • twistedLeftRegularCLM ω₁ g := conj.injective (by
          change conj (conj.symm _) = conj _
          rw [conj.apply_symm_apply, map_smul, hconj_gen g, smul_smul, ← Circle.coe_mul,
            inv_mul_cancel, Circle.coe_one, one_smul])
        rw [hgen_inv]
        exact Subalgebra.smul_mem _ (twistedLeftRegularCLM_mem_twistedGroupSubalgebra ω₁ g) _)
      ((isClosed_twistedGroupSubalgebra ω₁).preimage
        ((continuous_const.mul continuous_id).mul continuous_const)) b.2
  refine ⟨{ toFun := fun a ↦ ⟨conj a.1, hmem_fwd a⟩, invFun := fun b ↦ ⟨conj.symm b.1, hmem_bwd b⟩
            left_inv := fun a ↦ Subtype.ext (conj.symm_apply_apply a.1)
            right_inv := fun b ↦ Subtype.ext (conj.apply_symm_apply b.1)
            map_mul' := fun a b ↦ Subtype.ext (map_mul conj a.1 b.1)
            map_add' := fun a b ↦ Subtype.ext (map_add conj a.1 b.1)
            map_smul' := fun c a ↦ Subtype.ext (map_smul conj c a.1)
            map_star' := fun a ↦ Subtype.ext (map_star conj a.1) }, fun a ↦ ?_⟩
  have hDinv1 : Dinv (groupDelta (1 : G)) = groupDelta (1 : G) := by
    ext x; rw [groupDelta_eq_single]
    change (((f x)⁻¹ : Circle) : ℂ) *
      (lp.single (E := fun _ : G ↦ ℂ) 2 (1 : G) (1 : ℂ)) x = _
    rw [lp.single_apply, Pi.single_apply]; split_ifs with hx <;> simp [hx, hf1]
  change ⟪groupDelta (1 : G), D (a.1 (Dinv (groupDelta (1 : G))))⟫_ℂ =
    ⟪groupDelta (1 : G), a.1 (groupDelta (1 : G))⟫_ℂ
  rw [hDinv1, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
    hDstar, hDinv1]

end TwistedGroupCStar

end CStarAlgebra
