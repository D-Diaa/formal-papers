/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.WittVector.BoundedPrismNygaardFilt.BoundedPrismNygaard
public import PaperLib.RingTheory.FormalGroup.DieudonneModule.Isocrystal
public import PaperLib.NumberTheory.ModularityLifting.HodgeFiltration

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Regular.SMul
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Algebraic Prismatic Dieudonne Modules, Exactness, and Hodge--Tate Compatibility

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module develops the
algebraic theory of minuscule prismatic Dieudonne modules over oriented bounded prisms `(A, (d))`
following Anschutz--Le Bras (*Forum Math. Pi* 11, 2023) and Bhatt--Scholze (*Ann. of Math.* 196,
2022). Unlike Anschutz--Le Bras (Def. 4.1.10), `PrismaticDieudonneModule` does not impose finite
local freeness on `M` and instead tracks `d`-torsion-freeness explicitly.

Covers: `FrobPullback` and `frobLinearizeEquiv`; `PrismaticDieudonneModule`, additive hom-groups
`PrismaticDieudonneHom` with binary biproducts, and `existsUnique_verschiebung_iff`; mod-`d`
exactness (`isShortExact_modDMap`), decreasing mod-`d` Nygaard--Hodge filtration `nygaardModDZFil`
on `φ^* M / d φ^* M`, and increasing conjugate filtration `conjugateZFil` on `M / d M` (etale in
weight `0`, multiplicative in weight `1`); crystalline equivalence
`prismaticDieudonneEquivCrystalline`, Breuil--Kisin specialization, and
`prismaticDieudonne_hodge_compat`, with `p = 5` realizations and sharpness obstructions.

## References
* J. Anschutz and A.-C. Le Bras, *Prismatic Dieudonne theory*, Forum Math. Pi **11** (2023), e2.
* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. **196** (2022),
  1135--1275.
* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. **11** (2023), 507--562.
* J. Tate, *p-divisible groups*, Proc. Conf. Local Fields (Driebergen, 1966), 1967, 158--183.
-/

public section
noncomputable section
open RingTheory.PrismNygaardReesSen
open RingTheory.PrismNygaardReesSen.OrientedBoundedPrism
open scoped nonZeroDivisors TensorProduct
namespace PaperLib.PrismaticDieudonne
universe u v w
/-! ### 1. Frobenius Pullback and Universal Linearization over an Oriented Bounded Prism -/
section FrobPullback
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
/-- Wrapper equipping an `A`-module `M` with a `FrobeniusSource P`-module structure, avoiding
typeclass diamonds in `φ^* M = A ⊗_{A, φ} M`. -/
structure PrismaticSourceMod (P : OrientedBoundedPrism p A) (M : Type v) where
  /-- Underlying element of `M`. -/
  val : M
namespace PrismaticSourceMod
variable (P : OrientedBoundedPrism p A) (M : Type v)
/-- Equivalence between `PrismaticSourceMod P M` and `M`. -/
@[expose] def equiv : PrismaticSourceMod P M ≃ M := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instAddCommGroup [AddCommGroup M] : AddCommGroup (PrismaticSourceMod P M) :=
  (equiv P M).addCommGroup
instance instModule [AddCommGroup M] [Module A M] :
    Module (FrobeniusSource P) (PrismaticSourceMod P M) :=
  { smul r x := ⟨r.val • x.val⟩, one_smul x := congrArg mk (one_smul A x.val)
    mul_smul r s x := congrArg mk (mul_smul r.val s.val x.val)
    smul_zero r := congrArg mk (smul_zero r.val)
    smul_add r x y := congrArg mk (smul_add r.val x.val y.val)
    add_smul r s x := congrArg mk (add_smul r.val s.val x.val)
    zero_smul x := congrArg mk (zero_smul A x.val) }
variable {P M}
/-- Extensionality for `PrismaticSourceMod P M`. -/
@[ext] theorem ext {x y : PrismaticSourceMod P M} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg mk h
/-- Lifts an `A`-linear map `M →ₗ[A] N` to `FrobeniusSource P`-linear map on source wrappers. -/
@[expose] def map {N : Type w} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) : PrismaticSourceMod P M →ₗ[FrobeniusSource P] PrismaticSourceMod P N :=
  ⟨⟨fun x ↦ ⟨f x.val⟩, fun x y ↦ ext (map_add f x.val y.val)⟩,
   fun r x ↦ ext (map_smul f r.val x.val)⟩
end PrismaticSourceMod
/-- The Frobenius pullback `A`-module `φ^* M = A ⊗_{A, φ} M` over `P = (A, (d))`. -/
abbrev FrobPullback (P : OrientedBoundedPrism p A) (M : Type v)
    [AddCommGroup M] [Module A M] : Type (max u v) :=
  TensorProduct (FrobeniusSource P) A (PrismaticSourceMod P M)
section PullbackOps
variable (P : OrientedBoundedPrism p A) {M : Type v} {N : Type w}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
/-- Induction principle on `FrobPullback P M` unpacking pure tensors `a ⊗ₜ ⟨m⟩`. -/
@[elab_as_elim] theorem frobPullback_inductionOn {P : OrientedBoundedPrism p A}
    {motive : FrobPullback P M → Prop} (z : FrobPullback P M)
    (tmul : ∀ (a : A) (m : M), motive (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)))
    (add : ∀ x y : FrobPullback P M, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn z (fun a ⟨m⟩ ↦ tmul a m) add
/-- Extensionality for `A`-linear maps out of `FrobPullback P M`. -/
theorem frobPullback_ext {P : OrientedBoundedPrism p A} {g₁ g₂ : FrobPullback P M →ₗ[A] N}
    (h : ∀ (a : A) (m : M),
      g₁ (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)) =
        g₂ (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M))) : g₁ = g₂ :=
  LinearMap.ext fun z ↦ by
    induction z using frobPullback_inductionOn with
    | tmul a m => exact h a m
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
/-- Balancing identity in `FrobPullback P M`: `a ⊗ₜ ⟨r • m⟩ = (a * φ(r)) ⊗ₜ ⟨m⟩`. -/
theorem frobPullback_tmul_smul (a r : A) (m : M) :
    a ⊗ₜ[FrobeniusSource P] (⟨r • m⟩ : PrismaticSourceMod P M) =
      (a * P.deltaStruct.frobeniusLift r) ⊗ₜ[FrobeniusSource P]
        (⟨m⟩ : PrismaticSourceMod P M) := by
  have h1 : (⟨r • m⟩ : PrismaticSourceMod P M) =
      (⟨r⟩ : FrobeniusSource P) • (⟨m⟩ : PrismaticSourceMod P M) := rfl
  rw [h1, ← TensorProduct.smul_tmul]
  change (P.deltaStruct.frobeniusLift r * a) ⊗ₜ[FrobeniusSource P] _ = _
  rw [mul_comm]
/-- Canonical `φ`-semilinear map `M →ₛₗ[φ] φ^* M` sending `m ↦ 1 ⊗ₜ ⟨m⟩`. -/
@[expose] def toFrobPullback (M₀ : Type v) [AddCommGroup M₀] [Module A M₀] :
    M₀ →ₛₗ[P.deltaStruct.frobeniusLift] FrobPullback P M₀ where
  toFun m := (1 : A) ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M₀)
  map_add' x y := by
    change (1 : A) ⊗ₜ[FrobeniusSource P] (⟨x⟩ + ⟨y⟩ : PrismaticSourceMod P M₀) = _
    rw [TensorProduct.tmul_add]
  map_smul' r m := by
    rw [frobPullback_tmul_smul, one_mul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
/-- Linearization of `f : M →ₛₗ[φ] N` to `φ_lin : φ^* M →ₗ[A] N` with `a ⊗ₜ ⟨m⟩ ↦ a • f m`. -/
def frobLinearize (f : M →ₛₗ[P.deltaStruct.frobeniusLift] N) : FrobPullback P M →ₗ[A] N :=
  let _ : Module (FrobeniusSource P) N := Module.compHom N (algebraMap (FrobeniusSource P) A)
  let _ : IsScalarTower (FrobeniusSource P) A N := ⟨fun r a n ↦ by
    change (P.deltaStruct.frobeniusLift r.val * a) • n = P.deltaStruct.frobeniusLift r.val • (a • n)
    rw [mul_smul]⟩
  TensorProduct.AlgebraTensorModule.lift
    { toFun a :=
        { toFun x := a • f x.val
          map_add' x y := by change a • f (x.val + y.val) = _; rw [map_add, smul_add]
          map_smul' r x := by
            change a • f (r.val • x.val) = P.deltaStruct.frobeniusLift r.val • (a • f x.val)
            rw [map_smulₛₗ, smul_comm] }
      map_add' a b := LinearMap.ext fun x ↦ add_smul a b (f x.val)
      map_smul' c a := LinearMap.ext fun x ↦ mul_smul c a (f x.val) }
/-- Evaluation of `frobLinearize P f` on a pure tensor `a ⊗ₜ ⟨m⟩`. -/
@[simp] theorem frobLinearize_tmul (f : M →ₛₗ[P.deltaStruct.frobeniusLift] N) (a : A) (m : M) :
    frobLinearize P f (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)) = a • f m := by
  unfold frobLinearize; rfl
/-- Composing `frobLinearize P f` with `toFrobPullback P M` recovers `f`. -/
@[simp] theorem frobLinearize_toFrobPullback (f : M →ₛₗ[P.deltaStruct.frobeniusLift] N) (m : M) :
    frobLinearize P f (toFrobPullback P M m) = f m := by
  change frobLinearize P f ((1 : A) ⊗ₜ[FrobeniusSource P] ⟨m⟩) = f m
  rw [frobLinearize_tmul, one_smul]
/-- Universal property of Frobenius pullback: `(M →ₛₗ[φ] N) ≃ (φ^* M →ₗ[A] N)`. -/
@[expose] def frobLinearizeEquiv (M₀ : Type v) (N₀ : Type w)
    [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀] :
    (M₀ →ₛₗ[P.deltaStruct.frobeniusLift] N₀) ≃ (FrobPullback P M₀ →ₗ[A] N₀) where
  toFun := frobLinearize P
  invFun g := g.comp (toFrobPullback P M₀)
  left_inv f := by ext m; exact frobLinearize_toFrobPullback P f m
  right_inv g := frobPullback_ext fun a m ↦ by
    rw [frobLinearize_tmul, LinearMap.comp_apply]
    change a • g ((1 : A) ⊗ₜ[FrobeniusSource P] ⟨m⟩) = g (a ⊗ₜ[FrobeniusSource P] ⟨m⟩)
    rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
@[simp] theorem frobLinearizeEquiv_apply (f : M →ₛₗ[P.deltaStruct.frobeniusLift] N) :
    frobLinearizeEquiv P M N f = frobLinearize P f := rfl
@[simp] theorem frobLinearizeEquiv_symm_apply (g : FrobPullback P M →ₗ[A] N) (m : M) :
    (frobLinearizeEquiv P M N).symm g m = g (toFrobPullback P M m) := rfl
/-- Functorial action `φ^*(g) : φ^* M →ₗ[A] φ^* N` of an `A`-linear map `g : M →ₗ[A] N`. -/
@[expose] def frobPullbackMap (g : M →ₗ[A] N) : FrobPullback P M →ₗ[A] FrobPullback P N :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (PrismaticSourceMod.map (P := P) g)
/-- Evaluation of `frobPullbackMap P g` on a pure tensor `a ⊗ₜ ⟨m⟩`. -/
@[simp] theorem frobPullbackMap_tmul (g : M →ₗ[A] N) (a : A) (m : M) :
    frobPullbackMap P g (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)) =
      a ⊗ₜ[FrobeniusSource P] (⟨g m⟩ : PrismaticSourceMod P N) := rfl
/-- `frobPullbackMap` sends `0` to `0`. -/
theorem frobPullbackMap_zero : frobPullbackMap P (0 : M →ₗ[A] N) = 0 :=
  frobPullback_ext fun a _ ↦ TensorProduct.tmul_zero _ a
/-- `frobPullbackMap` is additive in the linear map. -/
theorem frobPullbackMap_add (g₁ g₂ : M →ₗ[A] N) :
    frobPullbackMap P (g₁ + g₂) = frobPullbackMap P g₁ + frobPullbackMap P g₂ :=
  frobPullback_ext fun a m ↦ by
    change a ⊗ₜ[FrobeniusSource P] (⟨g₁ m⟩ + ⟨g₂ m⟩ : PrismaticSourceMod P N) = _
    rw [TensorProduct.tmul_add]; rfl
/-- `frobPullbackMap` preserves negation. -/
theorem frobPullbackMap_neg (g : M →ₗ[A] N) :
    frobPullbackMap P (-g) = -frobPullbackMap P g :=
  frobPullback_ext fun a m ↦ by
    change a ⊗ₜ[FrobeniusSource P] (-⟨g m⟩ : PrismaticSourceMod P N) = _
    rw [TensorProduct.tmul_neg]; rfl
/-- Linearization intertwines `frobPullbackMap`. -/
theorem frobLinearize_comp_frobPullbackMap
    (f₁ : M →ₛₗ[P.deltaStruct.frobeniusLift] M) (f₂ : N →ₛₗ[P.deltaStruct.frobeniusLift] N)
    (g : M →ₗ[A] N) (hcomm : ∀ x : M, g (f₁ x) = f₂ (g x)) :
    g.comp (frobLinearize P f₁) = (frobLinearize P f₂).comp (frobPullbackMap P g) :=
  frobPullback_ext fun a m ↦ by simp [LinearMap.comp_apply, map_smul, hcomm m]
/-- Canonical `A`-linear isomorphism `φ^* A ≃ₗ[A] A` sending `a ⊗ₜ ⟨b⟩ ↦ a * φ(b)`. -/
def frobPullbackSelfEquiv : FrobPullback P A ≃ₗ[A] A :=
  LinearEquiv.ofLinearMap
    (frobLinearize P ⟨⟨P.deltaStruct.frobeniusLift, map_add _⟩, fun r x ↦ map_mul _ r x⟩)
    ⟨⟨fun a ↦ a ⊗ₜ[FrobeniusSource P] (⟨1⟩ : PrismaticSourceMod P A),
      fun a b ↦ TensorProduct.add_tmul a b _⟩, fun r a ↦ by
        change (r * a) ⊗ₜ[FrobeniusSource P] _ = r • _
        rw [TensorProduct.smul_tmul']; rfl⟩
    (LinearMap.ext fun a ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, frobLinearize_tmul,
        LinearMap.id_apply, smul_eq_mul, map_one, mul_one])
    (frobPullback_ext fun a b ↦ by
      simp only [LinearMap.comp_apply, frobLinearize_tmul, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.id_apply, smul_eq_mul]
      change (a * P.deltaStruct.frobeniusLift b) ⊗ₜ[FrobeniusSource P]
          (⟨1⟩ : PrismaticSourceMod P A) = _
      rw [← frobPullback_tmul_smul, smul_eq_mul, mul_one])
/-- Value of `frobPullbackSelfEquiv P` on `a ⊗ₜ ⟨b⟩`. -/
@[simp] theorem frobPullbackSelfEquiv_tmul (a b : A) :
    frobPullbackSelfEquiv P (a ⊗ₜ[FrobeniusSource P] (⟨b⟩ : PrismaticSourceMod P A)) =
      a * P.deltaStruct.frobeniusLift b := by
  unfold frobPullbackSelfEquiv
  change frobLinearize P _ (a ⊗ₜ[FrobeniusSource P] (⟨b⟩ : PrismaticSourceMod P A)) = _
  rw [frobLinearize_tmul]; rfl
/-- Value of `(frobPullbackSelfEquiv P).symm` on `a : A`. -/
@[simp] theorem frobPullbackSelfEquiv_symm_apply (a : A) :
    (frobPullbackSelfEquiv P).symm a =
      a ⊗ₜ[FrobeniusSource P] (⟨1⟩ : PrismaticSourceMod P A) := by
  unfold frobPullbackSelfEquiv; rfl
/-- Canonical `A`-linear isomorphism `φ^* (M₁ × M₂) ≃ₗ[A] φ^* M₁ × φ^* M₂`. -/
def frobPullbackProdEquiv (M₁ : Type v) (M₂ : Type w)
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] :
    FrobPullback P (M₁ × M₂) ≃ₗ[A] FrobPullback P M₁ × FrobPullback P M₂ :=
  let π₁ := frobPullbackMap P (LinearMap.fst A M₁ M₂)
  let π₂ := frobPullbackMap P (LinearMap.snd A M₁ M₂)
  let ι₁ := frobPullbackMap P (LinearMap.inl A M₁ M₂)
  let ι₂ := frobPullbackMap P (LinearMap.inr A M₁ M₂)
  LinearEquiv.ofLinearMap (π₁.prod π₂) (ι₁.coprod ι₂)
    (LinearMap.ext fun ⟨z₁, z₂⟩ ↦ by
      have h11 : π₁.comp ι₁ = LinearMap.id := frobPullback_ext fun _ _ ↦ rfl
      have h12 : π₁.comp ι₂ = 0 := frobPullback_ext fun a _ ↦ TensorProduct.tmul_zero _ a
      have h21 : π₂.comp ι₁ = 0 := frobPullback_ext fun a _ ↦ TensorProduct.tmul_zero _ a
      have h22 : π₂.comp ι₂ = LinearMap.id := frobPullback_ext fun _ _ ↦ rfl
      exact Prod.ext
        (by change π₁ (ι₁ z₁ + ι₂ z₂) = z₁
            rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, h11, h12]; simp)
        (by change π₂ (ι₁ z₁ + ι₂ z₂) = z₂
            rw [map_add, ← LinearMap.comp_apply, ← LinearMap.comp_apply, h21, h22]; simp))
    (frobPullback_ext fun a ⟨m₁, m₂⟩ ↦ by
      change a ⊗ₜ[FrobeniusSource P] (⟨(m₁, 0)⟩ : PrismaticSourceMod P (M₁ × M₂)) +
        a ⊗ₜ[FrobeniusSource P] (⟨(0, m₂)⟩ : PrismaticSourceMod P (M₁ × M₂)) = _
      rw [← TensorProduct.tmul_add]
      congr 1; exact PrismaticSourceMod.ext (Prod.ext (add_zero m₁) (zero_add m₂)))
/-- Value of `frobPullbackProdEquiv` on a pure tensor. -/
@[simp] theorem frobPullbackProdEquiv_tmul (a : A) (m₁ : M) (m₂ : N) :
    frobPullbackProdEquiv P M N
      (a ⊗ₜ[FrobeniusSource P] (⟨(m₁, m₂)⟩ : PrismaticSourceMod P (M × N))) =
      (a ⊗ₜ[FrobeniusSource P] ⟨m₁⟩, a ⊗ₜ[FrobeniusSource P] ⟨m₂⟩) := by
  unfold frobPullbackProdEquiv; rfl
/-- First projection of `frobPullbackProdEquiv P M N y` equals `frobPullbackMap P fst y`. -/
@[simp] theorem frobPullbackProdEquiv_fst (y : FrobPullback P (M × N)) :
    (frobPullbackProdEquiv P M N y).1 = frobPullbackMap P (LinearMap.fst A M N) y := by
  unfold frobPullbackProdEquiv; rfl
/-- Second projection of `frobPullbackProdEquiv P M N y` equals `frobPullbackMap P snd y`. -/
@[simp] theorem frobPullbackProdEquiv_snd (y : FrobPullback P (M × N)) :
    (frobPullbackProdEquiv P M N y).2 = frobPullbackMap P (LinearMap.snd A M N) y := by
  unfold frobPullbackProdEquiv; rfl
end PullbackOps
end FrobPullback

/-! ### 2. Algebraic Prismatic Dieudonne Modules, Additive Morphisms, and Biproducts -/
section PrismaticDieudonneCore
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
/-- An **algebraic (minuscule) prismatic Dieudonne module** over `P = (A, (d))` on an `A`-module
`M` (cf. Anschutz--Le Bras, *Forum Math. Pi* 11 (2023), Def. 4.1.10, without imposing finite
local freeness): `φ_M : M →ₛₗ[φ] M` and `ψ_M : M →ₗ[A] φ^* M` with `φ_lin ∘ ψ_M = d·id` and
`ψ_M ∘ φ_lin = d·id`. -/
structure PrismaticDieudonneModule (P : OrientedBoundedPrism p A)
    (M : Type v) [AddCommGroup M] [Module A M] where
  /-- The `φ`-semilinear Frobenius operator `φ_M : M →ₛₗ[φ] M`. -/
  frob : M →ₛₗ[P.deltaStruct.frobeniusLift] M
  /-- The `A`-linear prismatic Verschiebung operator `ψ_M : M →ₗ[A] φ^* M`. -/
  verschiebung : M →ₗ[A] FrobPullback P M
  /-- Minuscule composition law `φ_lin (ψ_M x) = d • x`. -/
  frob_comp_verschiebung : ∀ x : M, frobLinearize P frob (verschiebung x) = P.d • x
  /-- Dual minuscule composition law `ψ_M (φ_lin y) = d • y`. -/
  verschiebung_comp_frob : ∀ y : FrobPullback P M, verschiebung (frobLinearize P frob y) = P.d • y

namespace PrismaticDieudonneModule
variable {P : OrientedBoundedPrism p A} {M : Type v} [AddCommGroup M] [Module A M]
  (D : PrismaticDieudonneModule P M)
/-- The `A`-linearized Frobenius `φ_lin : φ^* M →ₗ[A] M`. -/
@[expose] def frobLin : FrobPullback P M →ₗ[A] M := frobLinearize P D.frob
@[simp] theorem frobLin_tmul (a : A) (m : M) :
    D.frobLin (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)) = a • D.frob m :=
  frobLinearize_tmul P D.frob a m
@[simp] theorem frobLin_verschiebung (x : M) : D.frobLin (D.verschiebung x) = P.d • x :=
  D.frob_comp_verschiebung x
@[simp] theorem verschiebung_frobLin (y : FrobPullback P M) :
    D.verschiebung (D.frobLin y) = P.d • y := D.verschiebung_comp_frob y
theorem verschiebung_frob (m : M) : D.verschiebung (D.frob m) = P.d • toFrobPullback P M m := by
  simpa only [frobLin, frobLinearize_toFrobPullback] using
    D.verschiebung_frobLin (toFrobPullback P M m)
/-- If `φ^* M` is `P.d`-torsion-free, then `D.frobLin` is injective. -/
theorem injective_frobLin (hreg : IsSMulRegular (FrobPullback P M) P.d) :
    Function.Injective D.frobLin := fun _ _ hy ↦
  hreg (show P.d • _ = P.d • _ by rw [← D.verschiebung_frobLin, ← D.verschiebung_frobLin, hy])
/-- If `M` is `P.d`-torsion-free, then `D.verschiebung` is injective. -/
theorem injective_verschiebung (hreg : IsSMulRegular M P.d) :
    Function.Injective D.verschiebung := fun _ _ hx ↦
  hreg (show P.d • _ = P.d • _ by rw [← D.frobLin_verschiebung, ← D.frobLin_verschiebung, hx])
/-- Extensionality when `φ^* M` is `P.d`-torsion-free: equal `frob` forces equal structures. -/
theorem ext_of_frob {D₁ D₂ : PrismaticDieudonneModule P M}
    (hreg : IsSMulRegular (FrobPullback P M) P.d) (hf : D₁.frob = D₂.frob) : D₁ = D₂ := by
  cases D₁ with
  | mk f₁ v₁ hfv₁ hvf₁ =>
    cases D₂ with
    | mk f₂ v₂ hfv₂ hvf₂ =>
      subst hf
      have hv : v₁ = v₂ := LinearMap.ext fun x ↦ hreg <| by
        change P.d • v₁ x = P.d • v₂ x
        have h2 := congrArg v₁ ((hfv₁ x).trans (hfv₂ x).symm); rwa [hvf₁, hvf₁] at h2
      subst hv; rfl
/-- **Anschutz--Le Bras Minuscule Criterion**: when `φ^* M` is `P.d`-torsion-free, `f : M →ₛₗ[φ] M`
extends uniquely to a `PrismaticDieudonneModule` iff `φ_lin(f)` is injective and
`d • M ⊆ im(φ_lin(f))`. -/
theorem existsUnique_verschiebung_iff (hregPB : IsSMulRegular (FrobPullback P M) P.d)
    (f : M →ₛₗ[P.deltaStruct.frobeniusLift] M) :
    (∃! ψ : M →ₗ[A] FrobPullback P M,
      (∀ x : M, frobLinearize P f (ψ x) = P.d • x) ∧
      (∀ y : FrobPullback P M, ψ (frobLinearize P f y) = P.d • y)) ↔
      Function.Injective (frobLinearize P f) ∧
        ∀ x : M, P.d • x ∈ LinearMap.range (frobLinearize P f) := by
  constructor
  · rintro ⟨ψ, ⟨hfv, hvf⟩, _⟩
    exact ⟨fun y₁ y₂ hy ↦ hregPB (show P.d • y₁ = P.d • y₂ by rw [← hvf y₁, ← hvf y₂, hy]),
      fun x ↦ ⟨ψ x, hfv x⟩⟩
  · rintro ⟨hinj, hrange⟩; choose ψfun hψfun using hrange
    let ψ : M →ₗ[A] FrobPullback P M :=
      ⟨⟨ψfun, fun x y ↦ hinj <| by rw [map_add, hψfun, hψfun, hψfun, smul_add]⟩,
       fun r x ↦ hinj <| by rw [RingHom.id_apply, map_smul, hψfun, hψfun, smul_comm]⟩
    exact ⟨ψ, ⟨hψfun, fun y ↦ hinj <| by
        change frobLinearize P f (ψfun (frobLinearize P f y)) = frobLinearize P f (P.d • y)
        rw [hψfun, map_smul]⟩,
      fun ψ' ⟨hfv', _⟩ ↦ LinearMap.ext fun x ↦ hinj ((hfv' x).trans (hψfun x).symm)⟩
/-- Rank-one module on `A` attached to `c * v = P.d`: `φ_M(x) = c·φ(x)`, `ψ_M(x) = v·(x⊗1)`. -/
@[expose] def rankOne (P : OrientedBoundedPrism p A) (c v : A) (hcv : c * v = P.d) :
    PrismaticDieudonneModule P A where
  frob := ⟨⟨fun x ↦ c * P.deltaStruct.frobeniusLift x, fun _ _ ↦ by rw [map_add, mul_add]⟩,
    fun r x ↦ by
      change c * P.deltaStruct.frobeniusLift (r * x) =
        P.deltaStruct.frobeniusLift r * (c * P.deltaStruct.frobeniusLift x); rw [map_mul]; ring⟩
  verschiebung := v • (frobPullbackSelfEquiv P).symm.toLinearMap
  frob_comp_verschiebung x := by
    change frobLinearize P _ (v • (frobPullbackSelfEquiv P).symm x) = P.d • x
    rw [map_smul, frobPullbackSelfEquiv_symm_apply, frobLinearize_tmul]
    change v * (x * (c * P.deltaStruct.frobeniusLift 1)) = P.d * x
    rw [map_one, mul_one]; linear_combination x * hcv
  verschiebung_comp_frob y := by
    induction y using frobPullback_inductionOn with
    | tmul a b =>
      change v • (frobPullbackSelfEquiv P).symm (frobLinearize P _
          (a ⊗ₜ[FrobeniusSource P] (⟨b⟩ : PrismaticSourceMod P A))) = _
      rw [frobLinearize_tmul, frobPullbackSelfEquiv_symm_apply, TensorProduct.smul_tmul',
        smul_eq_mul]
      have hc : v * (a * (c * P.deltaStruct.frobeniusLift b)) =
          (P.d * a) * P.deltaStruct.frobeniusLift b := by
        linear_combination a * P.deltaStruct.frobeniusLift b * hcv
      change (v * (a * (c * P.deltaStruct.frobeniusLift b))) ⊗ₜ[FrobeniusSource P]
          (⟨1⟩ : PrismaticSourceMod P A) = _
      rw [hc, ← frobPullback_tmul_smul, smul_eq_mul, mul_one, TensorProduct.smul_tmul', smul_eq_mul]
    | add _ _ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
@[simp] theorem rankOne_frob_apply (P : OrientedBoundedPrism p A) (c v : A) (hcv : c * v = P.d)
    (x : A) : (rankOne P c v hcv).frob x = c * P.deltaStruct.frobeniusLift x := rfl
@[simp] theorem rankOne_verschiebung_apply (P : OrientedBoundedPrism p A) (c v : A)
    (hcv : c * v = P.d) (x : A) :
    (rankOne P c v hcv).verschiebung x = v • (frobPullbackSelfEquiv P).symm x := rfl
/-- Etale rank-one module `A` (weight `0`): `φ_M = φ_A`, `ψ_M(a) = d·(a⊗1)`. -/
@[expose] def etaleRankOne (P : OrientedBoundedPrism p A) : PrismaticDieudonneModule P A :=
  rankOne P 1 P.d (one_mul P.d)
@[simp] theorem etaleRankOne_frob_apply (P : OrientedBoundedPrism p A) (x : A) :
    (etaleRankOne P).frob x = P.deltaStruct.frobeniusLift x := one_mul _
@[simp] theorem etaleRankOne_verschiebung_apply (P : OrientedBoundedPrism p A) (x : A) :
    (etaleRankOne P).verschiebung x = P.d • (frobPullbackSelfEquiv P).symm x := rfl
/-- Multiplicative rank-one module `A{1}` (weight `1`): `φ_M(a) = d·φ_A(a)`, `ψ_M(a) = a⊗1`. -/
@[expose] def multiplicativeRankOne (P : OrientedBoundedPrism p A) : PrismaticDieudonneModule P A :=
  rankOne P P.d 1 (mul_one P.d)
@[simp] theorem multiplicativeRankOne_frob_apply (P : OrientedBoundedPrism p A) (x : A) :
    (multiplicativeRankOne P).frob x = P.d * P.deltaStruct.frobeniusLift x := rfl
@[simp] theorem multiplicativeRankOne_verschiebung_apply (P : OrientedBoundedPrism p A) (x : A) :
    (multiplicativeRankOne P).verschiebung x = (frobPullbackSelfEquiv P).symm x := by
  change (1 : A) • (frobPullbackSelfEquiv P).symm x = _; exact one_smul A _
/-- Direct sum (biproduct) of two prismatic Dieudonne modules over `P`. -/
@[expose] def prod {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂]
    (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂) :
    PrismaticDieudonneModule P (M₁ × M₂) :=
  let fProd : M₁ × M₂ →ₛₗ[P.deltaStruct.frobeniusLift] M₁ × M₂ :=
    ⟨⟨fun x ↦ (D₁.frob x.1, D₂.frob x.2),
      fun x y ↦ Prod.ext (map_add D₁.frob x.1 y.1) (map_add D₂.frob x.2 y.2)⟩,
     fun r x ↦ Prod.ext (map_smulₛₗ D₁.frob r x.1) (map_smulₛₗ D₂.frob r x.2)⟩
  have hcomp : frobLinearize P fProd =
      (LinearMap.prodMap D₁.frobLin D₂.frobLin).comp (frobPullbackProdEquiv P M₁ M₂).toLinearMap :=
    frobPullback_ext fun a ⟨m₁, m₂⟩ ↦ by
      rw [frobLinearize_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        frobPullbackProdEquiv_tmul, LinearMap.prodMap_apply, D₁.frobLin_tmul, D₂.frobLin_tmul]; rfl
  { frob := fProd
    verschiebung := (frobPullbackProdEquiv P M₁ M₂).symm.toLinearMap.comp
      (LinearMap.prodMap D₁.verschiebung D₂.verschiebung)
    frob_comp_verschiebung x := by
      rw [hcomp, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply,
        LinearMap.prodMap_apply, D₁.frobLin_verschiebung, D₂.frobLin_verschiebung]; rfl
    verschiebung_comp_frob y := (frobPullbackProdEquiv P M₁ M₂).injective <| by
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hcomp,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply, map_smul]
      exact Prod.ext (D₁.verschiebung_frobLin _) (D₂.verschiebung_frobLin _) }
@[simp] theorem prod_frob_apply {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] (D₁ : PrismaticDieudonneModule P M₁)
    (D₂ : PrismaticDieudonneModule P M₂) (x : M₁ × M₂) :
    (D₁.prod D₂).frob x = (D₁.frob x.1, D₂.frob x.2) := rfl
@[simp] theorem prod_verschiebung_apply {M₁ : Type v} {M₂ : Type w} [AddCommGroup M₁]
    [Module A M₁] [AddCommGroup M₂] [Module A M₂] (D₁ : PrismaticDieudonneModule P M₁)
    (D₂ : PrismaticDieudonneModule P M₂) (x : M₁ × M₂) :
    (D₁.prod D₂).verschiebung x =
      (frobPullbackProdEquiv P M₁ M₂).symm (D₁.verschiebung x.1, D₂.verschiebung x.2) := rfl
end PrismaticDieudonneModule
/-- A morphism of algebraic prismatic Dieudonne modules over `P`. -/
structure PrismaticDieudonneHom {P : OrientedBoundedPrism p A} {M₁ : Type v} {M₂ : Type w}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
    (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂) where
  /-- Underlying `A`-linear homomorphism. -/
  toLinearMap : M₁ →ₗ[A] M₂
  /-- Commutation with Frobenius. -/
  map_frob' : ∀ x : M₁, toLinearMap (D₁.frob x) = D₂.frob (toLinearMap x)
  /-- Commutation with Verschiebung. -/
  map_verschiebung' : ∀ x : M₁,
    frobPullbackMap P toLinearMap (D₁.verschiebung x) = D₂.verschiebung (toLinearMap x)

namespace PrismaticDieudonneHom
variable {P : OrientedBoundedPrism p A} {M₁ M₂ M₃ M₄ : Type*}
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃] [AddCommGroup M₄] [Module A M₄]
  {D₁ : PrismaticDieudonneModule P M₁} {D₂ : PrismaticDieudonneModule P M₂}
  {D₃ : PrismaticDieudonneModule P M₃} {D₄ : PrismaticDieudonneModule P M₄}
instance instFunLike : FunLike (PrismaticDieudonneHom D₁ D₂) M₁ M₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h
/-- Extensionality for morphisms of prismatic Dieudonne modules. -/
@[ext] theorem ext {f g : PrismaticDieudonneHom D₁ D₂} (h : ∀ x : M₁, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp] theorem coe_toLinearMap (f : PrismaticDieudonneHom D₁ D₂) : ⇑f.toLinearMap = f := rfl
/-- Linearized Frobenius equivariance: `f ∘ φ_lin(D₁) = φ_lin(D₂) ∘ φ^*(f)`. -/
theorem map_frobLin (f : PrismaticDieudonneHom D₁ D₂) (y : FrobPullback P M₁) :
    f (D₁.frobLin y) = D₂.frobLin (frobPullbackMap P f.toLinearMap y) :=
  LinearMap.congr_fun
    (frobLinearize_comp_frobPullbackMap P D₁.frob D₂.frob f.toLinearMap f.map_frob') y
/-- Automatic Verschiebung equivariance on `P.d`-torsion-free Frobenius pullbacks. -/
theorem map_verschiebung_of_map_frob (hreg : IsSMulRegular (FrobPullback P M₂) P.d)
    (g : M₁ →ₗ[A] M₂) (hf : ∀ x : M₁, g (D₁.frob x) = D₂.frob (g x)) (x : M₁) :
    frobPullbackMap P g (D₁.verschiebung x) = D₂.verschiebung (g x) :=
  D₂.injective_frobLin hreg <| by
    have hcomm := LinearMap.congr_fun
      (frobLinearize_comp_frobPullbackMap P D₁.frob D₂.frob g hf) (D₁.verschiebung x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomm
    calc D₂.frobLin (frobPullbackMap P g (D₁.verschiebung x))
        = g (D₁.frobLin (D₁.verschiebung x)) := hcomm.symm
      _ = P.d • g x := by rw [D₁.frobLin_verschiebung, map_smul]
      _ = D₂.frobLin (D₂.verschiebung (g x)) := (D₂.frobLin_verschiebung (g x)).symm
/-- Constructs a `PrismaticDieudonneHom` from a Frobenius-equivariant map when `φ^* M₂` is
`P.d`-torsion-free. -/
@[expose] def ofMapFrob (hreg : IsSMulRegular (FrobPullback P M₂) P.d) (g : M₁ →ₗ[A] M₂)
    (hf : ∀ x : M₁, g (D₁.frob x) = D₂.frob (g x)) : PrismaticDieudonneHom D₁ D₂ :=
  ⟨g, hf, map_verschiebung_of_map_frob hreg g hf⟩
@[simp] theorem ofMapFrob_apply (hreg : IsSMulRegular (FrobPullback P M₂) P.d) (g : M₁ →ₗ[A] M₂)
    (hf : ∀ x : M₁, g (D₁.frob x) = D₂.frob (g x)) (x : M₁) : ofMapFrob hreg g hf x = g x := rfl
instance instZero : Zero (PrismaticDieudonneHom D₁ D₂) :=
  ⟨⟨0, fun _ ↦ (map_zero D₂.frob).symm,
    fun _ ↦ by rw [frobPullbackMap_zero]; exact (map_zero D₂.verschiebung).symm⟩⟩
instance instAdd : Add (PrismaticDieudonneHom D₁ D₂) :=
  ⟨fun f g ↦ ⟨f.toLinearMap + g.toLinearMap,
    fun x ↦ by simp only [LinearMap.add_apply, f.map_frob', g.map_frob', map_add],
    fun x ↦ by
      rw [frobPullbackMap_add, LinearMap.add_apply, f.map_verschiebung', g.map_verschiebung',
        LinearMap.add_apply, map_add]⟩⟩
instance instNeg : Neg (PrismaticDieudonneHom D₁ D₂) :=
  ⟨fun f ↦ ⟨-f.toLinearMap,
    fun x ↦ by simp only [LinearMap.neg_apply, f.map_frob', map_neg],
    fun x ↦ by
      rw [frobPullbackMap_neg, LinearMap.neg_apply, f.map_verschiebung', LinearMap.neg_apply,
        map_neg]⟩⟩
instance instSub : Sub (PrismaticDieudonneHom D₁ D₂) := ⟨fun f g ↦ f + (-g)⟩
instance instAddCommGroup : AddCommGroup (PrismaticDieudonneHom D₁ D₂) :=
  have hinj : Function.Injective (toLinearMap (D₁ := D₁) (D₂ := D₂)) :=
    fun _ _ h ↦ ext fun x ↦ LinearMap.congr_fun h x
  { add_assoc f g h := hinj (add_assoc f.toLinearMap g.toLinearMap h.toLinearMap)
    zero_add f := hinj (zero_add f.toLinearMap)
    add_zero f := hinj (add_zero f.toLinearMap)
    add_comm f g := hinj (add_comm f.toLinearMap g.toLinearMap)
    neg_add_cancel f := hinj (neg_add_cancel f.toLinearMap)
    sub_eq_add_neg _ _ := rfl, nsmul := nsmulRec, zsmul := zsmulRec }
@[simp] theorem zero_apply (x : M₁) : (0 : PrismaticDieudonneHom D₁ D₂) x = 0 := rfl
@[simp] theorem add_apply (f g : PrismaticDieudonneHom D₁ D₂) (x : M₁) :
    (f + g) x = f x + g x := rfl
/-- Identity morphism on a prismatic Dieudonne module. -/
@[expose] def id (D₁ : PrismaticDieudonneModule P M₁) : PrismaticDieudonneHom D₁ D₁ :=
  ⟨LinearMap.id, fun _ ↦ rfl, fun _ ↦ by
    rw [show frobPullbackMap P (LinearMap.id : M₁ →ₗ[A] M₁) = LinearMap.id from
      frobPullback_ext fun _ _ ↦ rfl]; rfl⟩
@[simp] theorem id_apply (D₁ : PrismaticDieudonneModule P M₁) (x : M₁) : id D₁ x = x := rfl
/-- Composition of morphisms of prismatic Dieudonne modules. -/
@[expose] def comp (g : PrismaticDieudonneHom D₂ D₃) (f : PrismaticDieudonneHom D₁ D₂) :
    PrismaticDieudonneHom D₁ D₃ :=
  ⟨g.toLinearMap.comp f.toLinearMap,
    fun x ↦ by simp only [LinearMap.comp_apply, f.map_frob', g.map_frob'],
    fun x ↦ by
      rw [show frobPullbackMap P (g.toLinearMap.comp f.toLinearMap) =
        (frobPullbackMap P g.toLinearMap).comp (frobPullbackMap P f.toLinearMap) from
        frobPullback_ext fun _ _ ↦ rfl, LinearMap.comp_apply, f.map_verschiebung',
        g.map_verschiebung']; rfl⟩
@[simp] theorem comp_apply (g : PrismaticDieudonneHom D₂ D₃) (f : PrismaticDieudonneHom D₁ D₂)
    (x : M₁) : g.comp f x = g (f x) := rfl
@[simp] theorem id_comp (f : PrismaticDieudonneHom D₁ D₂) : (id D₂).comp f = f := ext fun _ ↦ rfl
@[simp] theorem comp_id (f : PrismaticDieudonneHom D₁ D₂) : f.comp (id D₁) = f := ext fun _ ↦ rfl
theorem comp_assoc (h : PrismaticDieudonneHom D₃ D₄) (g : PrismaticDieudonneHom D₂ D₃)
    (f : PrismaticDieudonneHom D₁ D₂) : (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl
theorem comp_add (g : PrismaticDieudonneHom D₂ D₃) (f₁ f₂ : PrismaticDieudonneHom D₁ D₂) :
    g.comp (f₁ + f₂) = g.comp f₁ + g.comp f₂ := ext fun x ↦ map_add g.toLinearMap (f₁ x) (f₂ x)
theorem add_comp (g₁ g₂ : PrismaticDieudonneHom D₂ D₃) (f : PrismaticDieudonneHom D₁ D₂) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := ext fun _ ↦ rfl
/-- Left projection from a product prismatic Dieudonne module. -/
@[expose] def fst (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂) :
    PrismaticDieudonneHom (D₁.prod D₂) D₁ :=
  ⟨LinearMap.fst A M₁ M₂, fun _ ↦ rfl, fun ⟨x₁, x₂⟩ ↦ by
    rw [← frobPullbackProdEquiv_fst]
    exact congrArg Prod.fst ((frobPullbackProdEquiv P M₁ M₂).apply_symm_apply
      (D₁.verschiebung x₁, D₂.verschiebung x₂))⟩
@[simp] theorem fst_apply (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂)
    (x : M₁ × M₂) : fst D₁ D₂ x = x.1 := rfl
/-- Right projection from a product prismatic Dieudonne module. -/
@[expose] def snd (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂) :
    PrismaticDieudonneHom (D₁.prod D₂) D₂ :=
  ⟨LinearMap.snd A M₁ M₂, fun _ ↦ rfl, fun ⟨x₁, x₂⟩ ↦ by
    rw [← frobPullbackProdEquiv_snd]
    exact congrArg Prod.snd ((frobPullbackProdEquiv P M₁ M₂).apply_symm_apply
      (D₁.verschiebung x₁, D₂.verschiebung x₂))⟩
@[simp] theorem snd_apply (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂)
    (x : M₁ × M₂) : snd D₁ D₂ x = x.2 := rfl
/-- Left inclusion into a product prismatic Dieudonne module. -/
@[expose] def inl (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂) :
    PrismaticDieudonneHom D₁ (D₁.prod D₂) :=
  ⟨LinearMap.inl A M₁ M₂, fun _ ↦ Prod.ext rfl (map_zero D₂.frob).symm, fun x ↦
    (frobPullbackProdEquiv P M₁ M₂).injective <| by
      rw [LinearMap.inl_apply, show frobPullbackProdEquiv P M₁ M₂ ((D₁.prod D₂).verschiebung
        (x, 0)) = (D₁.verschiebung x, 0) from by
        change frobPullbackProdEquiv P M₁ M₂ ((frobPullbackProdEquiv P M₁ M₂).symm
          (D₁.verschiebung x, D₂.verschiebung 0)) = _; rw [LinearEquiv.apply_symm_apply, map_zero]]
      induction D₁.verschiebung x using frobPullback_inductionOn with
      | tmul a m =>
        rw [frobPullbackMap_tmul, frobPullbackProdEquiv_tmul]
        exact Prod.ext rfl (TensorProduct.tmul_zero _ a)
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]; exact Prod.ext rfl (add_zero 0)⟩
@[simp] theorem inl_apply (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂)
    (x : M₁) : inl D₁ D₂ x = (x, 0) := rfl
/-- Right inclusion into a product prismatic Dieudonne module. -/
@[expose] def inr (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂) :
    PrismaticDieudonneHom D₂ (D₁.prod D₂) :=
  ⟨LinearMap.inr A M₁ M₂, fun _ ↦ Prod.ext (map_zero D₁.frob).symm rfl, fun x ↦
    (frobPullbackProdEquiv P M₁ M₂).injective <| by
      rw [LinearMap.inr_apply, show frobPullbackProdEquiv P M₁ M₂ ((D₁.prod D₂).verschiebung
        (0, x)) = (0, D₂.verschiebung x) from by
        change frobPullbackProdEquiv P M₁ M₂ ((frobPullbackProdEquiv P M₁ M₂).symm
          (D₁.verschiebung 0, D₂.verschiebung x)) = _; rw [LinearEquiv.apply_symm_apply, map_zero]]
      induction D₂.verschiebung x using frobPullback_inductionOn with
      | tmul a m =>
        rw [frobPullbackMap_tmul, frobPullbackProdEquiv_tmul]
        exact Prod.ext (TensorProduct.tmul_zero _ a) rfl
      | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]; exact Prod.ext (add_zero 0) rfl⟩
@[simp] theorem inr_apply (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂)
    (x : M₂) : inr D₁ D₂ x = (0, x) := rfl
/-- Binary biproduct equations for `D₁.prod D₂`. -/
theorem biproduct_eq (D₁ : PrismaticDieudonneModule P M₁) (D₂ : PrismaticDieudonneModule P M₂) :
    (fst D₁ D₂).comp (inl D₁ D₂) = id D₁ ∧ (snd D₁ D₂).comp (inr D₁ D₂) = id D₂ ∧
    (fst D₁ D₂).comp (inr D₁ D₂) = 0 ∧ (snd D₁ D₂).comp (inl D₁ D₂) = 0 ∧
    (inl D₁ D₂).comp (fst D₁ D₂) + (inr D₁ D₂).comp (snd D₁ D₂) = id (D₁.prod D₂) :=
  ⟨ext fun _ ↦ rfl, ext fun _ ↦ rfl, ext fun _ ↦ rfl, ext fun _ ↦ rfl,
   ext fun ⟨x₁, x₂⟩ ↦ Prod.ext (add_zero x₁) (zero_add x₂)⟩
end PrismaticDieudonneHom
end PrismaticDieudonneCore

/-! ### 3. Mod-`d` Exactness, Decreasing Nygaard--Hodge and Increasing Conjugate Filtrations -/
section HodgeTateExactness
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
/-- The submodule `d • M ⊆ M` of multiples of `P.d`. -/
@[expose] def modDSubmodule (P : OrientedBoundedPrism p A) (M : Type v)
    [AddCommGroup M] [Module A M] : Submodule A M :=
  (LinearMap.range (P.d • (LinearMap.id : M →ₗ[A] M))).copy {x : M | ∃ y : M, P.d • y = x}
    (by ext x; simp)
/-- The reduction modulo `(d)` quotient `M ⧸ d M`. -/
abbrev ModD (P : OrientedBoundedPrism p A) (M : Type v) [AddCommGroup M] [Module A M] : Type v :=
  M ⧸ modDSubmodule P M
section ModDMaps
variable (P : OrientedBoundedPrism p A) {M : Type v} {N : Type w}
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
/-- Reduction modulo `(d)` of an `A`-linear map `g : M →ₗ[A] N`. -/
@[expose] def modDMap (g : M →ₗ[A] N) : ModD P M →ₗ[A] ModD P N :=
  Submodule.mapQ (modDSubmodule P M) (modDSubmodule P N) g <| by
    rintro x ⟨y, rfl⟩; exact ⟨g y, (map_smul g P.d y).symm⟩
@[simp] theorem modDMap_mk (g : M →ₗ[A] N) (x : M) :
    modDMap P g (Submodule.Quotient.mk x) = Submodule.Quotient.mk (g x) := rfl
end ModDMaps
/-- Short exactness predicate for `0 → M₁ →[f] M₂ →[g] M₃ → 0`. -/
@[expose] def IsShortExact {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g
theorem isShortExact_iff {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
    {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} :
    IsShortExact f g ↔
      Function.Injective f ∧ Function.Surjective g ∧ LinearMap.range f = LinearMap.ker g := Iff.rfl
namespace IsShortExact
variable {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃] {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
theorem mk (hf : Function.Injective f) (hg : Function.Surjective g)
    (hrg : LinearMap.range f = LinearMap.ker g) : IsShortExact f g := ⟨hf, hg, hrg⟩
theorem injective (h : IsShortExact f g) : Function.Injective f := h.1
theorem surjective (h : IsShortExact f g) : Function.Surjective g := h.2.1
theorem range_eq_ker (h : IsShortExact f g) : LinearMap.range f = LinearMap.ker g := h.2.2
end IsShortExact
/-- Exactness of reduction modulo `(d)` when `M₃` is `P.d`-torsion-free. -/
theorem isShortExact_modDMap (P : OrientedBoundedPrism p A) {M₁ M₂ M₃ : Type*}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃]
    {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} (hex : IsShortExact f g) (hreg₃ : IsSMulRegular M₃ P.d) :
    IsShortExact (modDMap P f) (modDMap P g) := by
  rcases hex with ⟨hf_inj, hg_surj, hrg⟩
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
    rw [modDMap_mk, modDMap_mk, Submodule.Quotient.eq, ← map_sub] at hq
    obtain ⟨y, hy⟩ := hq
    have hgy : P.d • g y = 0 := by
      rw [← map_smul, hy]; exact (hrg ▸ ⟨x₁ - x₂, rfl⟩ : f (x₁ - x₂) ∈ LinearMap.ker g)
    obtain ⟨w, hw⟩ : y ∈ LinearMap.range f := by
      rw [hrg]; exact hreg₃ (by simpa only [smul_zero] using hgy)
    rw [Submodule.Quotient.eq]; exact ⟨w, (hf_inj (by rw [map_smul, hw, hy])).symm⟩
  · intro q; obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, rfl⟩ := hg_surj z; exact ⟨Submodule.Quotient.mk y, rfl⟩
  · rintro _ ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, modDMap_mk, modDMap_mk, Submodule.Quotient.mk_eq_zero]
    exact ⟨0, by rw [smul_zero]; exact ((hrg ▸ ⟨x, rfl⟩ : f x ∈ LinearMap.ker g)).symm⟩
  · intro q hq; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, modDMap_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨z, hz⟩ := hq; obtain ⟨y', hy'⟩ := hg_surj z
    obtain ⟨x, hx⟩ : y - P.d • y' ∈ LinearMap.range f := by
      rw [hrg, LinearMap.mem_ker, map_sub, map_smul, hy', hz, sub_self]
    exact ⟨Submodule.Quotient.mk x, by
      rw [modDMap_mk, Submodule.Quotient.eq, hx]; exact ⟨-y', by rw [smul_neg]; abel⟩⟩

namespace PrismaticDieudonneModule
variable {P : OrientedBoundedPrism p A} {M : Type v} [AddCommGroup M] [Module A M]
  (D : PrismaticDieudonneModule P M)
/-- The mod-`d` linearized Frobenius `φ̄_M : φ^* M / d φ^* M →ₗ[A] M / d M`. -/
@[expose] def frobModD : ModD P (FrobPullback P M) →ₗ[A] ModD P M := modDMap P D.frobLin
/-- The mod-`d` Verschiebung `ψ̄_M : M / d M →ₗ[A] φ^* M / d φ^* M`. -/
@[expose] def verschiebungModD : ModD P M →ₗ[A] ModD P (FrobPullback P M) :=
  modDMap P D.verschiebung
/-- `φ̄_M ∘ ψ̄_M = 0` modulo `(d)`. -/
@[simp] theorem frobModD_verschiebungModD (q : ModD P M) :
    D.frobModD (D.verschiebungModD q) = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [verschiebungModD, frobModD, modDMap_mk, modDMap_mk, D.frobLin_verschiebung,
    Submodule.Quotient.mk_eq_zero]; exact ⟨x, rfl⟩
/-- `ψ̄_M ∘ φ̄_M = 0` modulo `(d)`. -/
@[simp] theorem verschiebungModD_frobModD (q : ModD P (FrobPullback P M)) :
    D.verschiebungModD (D.frobModD q) = 0 := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [frobModD, verschiebungModD, modDMap_mk, modDMap_mk, D.verschiebung_frobLin,
    Submodule.Quotient.mk_eq_zero]; exact ⟨y, rfl⟩
/-- Degree-1 Nygaard submodule `Fil^1_Nyg(φ^* M) = φ_lin⁻¹(d • M) ≤ φ^* M`. -/
@[expose] def nygaardOneSubmodule : Submodule A (FrobPullback P M) :=
  Submodule.comap D.frobLin (modDSubmodule P M)
/-- Membership in `D.nygaardOneSubmodule`. -/
theorem mem_nygaardOneSubmodule (y : FrobPullback P M) :
    y ∈ D.nygaardOneSubmodule ↔ ∃ x : M, P.d • x = D.frobLin y := Iff.rfl
/-- Mod-`d` Nygaard--Hodge step `Fil^1_Nyg(φ^* M / d φ^* M) = im(ψ̄_M)`. -/
@[expose] def nygaardModDFil : Submodule A (ModD P (FrobPullback P M)) :=
  LinearMap.range D.verschiebungModD
/-- Decreasing `ℤ`-indexed mod-`d` Nygaard--Hodge filtration on `φ^* M / d φ^* M` in `{0, 1}`. -/
@[expose] def nygaardModDZFil (i : ℤ) : Submodule A (ModD P (FrobPullback P M)) :=
  if i ≤ 0 then ⊤ else if i = 1 then D.nygaardModDFil else ⊥
@[simp] theorem nygaardModDZFil_of_le_zero {i : ℤ} (hi : i ≤ 0) : D.nygaardModDZFil i = ⊤ := by
  simp [nygaardModDZFil, hi]
@[simp] theorem nygaardModDZFil_one : D.nygaardModDZFil 1 = D.nygaardModDFil := by
  simp [nygaardModDZFil]
@[simp] theorem nygaardModDZFil_of_one_lt {i : ℤ} (hi : 1 < i) : D.nygaardModDZFil i = ⊥ := by
  simp [nygaardModDZFil, show ¬ i ≤ 0 by omega, show i ≠ 1 by omega]
/-- Conjugate (Hodge--Tate) degree-0 step `Fil_0^conj(M / d M) = im(φ̄_M)`. -/
@[expose] def conjugateZeroFil : Submodule A (ModD P M) := LinearMap.range D.frobModD
theorem conjugateZeroFil_eq_range_frobModD : D.conjugateZeroFil = LinearMap.range D.frobModD := rfl
/-- Increasing `ℤ`-indexed conjugate (Hodge--Tate) filtration on `M / d M` in `{0, 1}`. -/
@[expose] def conjugateZFil (i : ℤ) : Submodule A (ModD P M) :=
  if i < 0 then ⊥ else if i = 0 then D.conjugateZeroFil else ⊤
@[simp] theorem conjugateZFil_of_lt_zero {i : ℤ} (hi : i < 0) : D.conjugateZFil i = ⊥ := by
  simp [conjugateZFil, hi]
@[simp] theorem conjugateZFil_zero : D.conjugateZFil 0 = D.conjugateZeroFil := by
  simp [conjugateZFil]
@[simp] theorem conjugateZFil_of_one_le {i : ℤ} (hi : 1 ≤ i) : D.conjugateZFil i = ⊤ := by
  simp [conjugateZFil, show ¬ i < 0 by omega, show i ≠ 0 by omega]
/-- `D.nygaardModDZFil` is exhaustive, separated, and decreasing. -/
theorem isExhaustiveSeparatedDecreasing_nygaardModDZFil :
    Submodule.IsExhaustiveSeparatedDecreasing D.nygaardModDZFil := by
  refine ⟨fun i j hij ↦ ?_,
    top_unique <| (D.nygaardModDZFil_of_le_zero le_rfl).symm.trans_le (le_iSup D.nygaardModDZFil 0),
    bot_unique <| (iInf_le D.nygaardModDZFil 2).trans_eq (D.nygaardModDZFil_of_one_lt (by omega))⟩
  unfold nygaardModDZFil; split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
/-- `D.conjugateZFil` is exhaustive, separated, and increasing (`Monotone`). -/
theorem monotone_exhaustive_separated_conjugateZFil :
    Monotone D.conjugateZFil ∧ (⨆ i : ℤ, D.conjugateZFil i) = ⊤ ∧
      (⨅ i : ℤ, D.conjugateZFil i) = ⊥ := by
  refine ⟨fun i j hij ↦ ?_,
    top_unique <| (by simp [conjugateZFil] : D.conjugateZFil 1 = ⊤).symm.trans_le
      (le_iSup D.conjugateZFil 1),
    bot_unique <| (iInf_le D.conjugateZFil (-1)).trans_eq (by simp [conjugateZFil])⟩
  unfold conjugateZFil; split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega
/-- Nygaard--Verschiebung identity `φ_lin⁻¹(d • M) = im(ψ_M)` when `φ^* M` is `d`-torsion-free. -/
theorem nygaardOneSubmodule_eq_range_verschiebung (hregPB : IsSMulRegular (FrobPullback P M) P.d) :
    D.nygaardOneSubmodule = LinearMap.range D.verschiebung :=
  le_antisymm
    (fun y ⟨x, hx⟩ ↦ ⟨x, D.injective_frobLin hregPB (by rw [D.frobLin_verschiebung, hx])⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨x, (D.frobLin_verschiebung x).symm⟩)
/-- Exactness at `φ^* M / d φ^* M`: `ker(φ̄_M) = im(ψ̄_M)` when `φ^* M` is `P.d`-torsion-free. -/
theorem ker_frobModD_eq_nygaardModDFil (hregPB : IsSMulRegular (FrobPullback P M) P.d) :
    LinearMap.ker D.frobModD = D.nygaardModDFil :=
  le_antisymm (fun q hq ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, frobModD, modDMap_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨x, hx⟩ := hq
    have hy : y = D.verschiebung x :=
      D.injective_frobLin hregPB (by rw [D.frobLin_verschiebung, hx])
    exact ⟨Submodule.Quotient.mk x, by rw [verschiebungModD, modDMap_mk, hy]⟩)
    (by rintro _ ⟨q, rfl⟩; rw [LinearMap.mem_ker]; exact D.frobModD_verschiebungModD q)
/-- Exactness at `M / d M`: `ker(ψ̄_M) = im(φ̄_M)` when `M` is `P.d`-torsion-free. -/
theorem ker_verschiebungModD_eq_conjugateZeroFil (hregM : IsSMulRegular M P.d) :
    LinearMap.ker D.verschiebungModD = D.conjugateZeroFil :=
  le_antisymm (fun q hq ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [LinearMap.mem_ker, verschiebungModD, modDMap_mk, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨y, hy⟩ := hq
    have hx : x = D.frobLin y :=
      D.injective_verschiebung hregM (by rw [D.verschiebung_frobLin, hy])
    exact ⟨Submodule.Quotient.mk y, by rw [frobModD, modDMap_mk, hx]⟩)
    (by rintro _ ⟨q, rfl⟩; rw [LinearMap.mem_ker]; exact D.verschiebungModD_frobModD q)
/-- Canonical weight-`1` graded comparison map `(M / d M) ⧸ Fil_0^conj →ₗ[A] Fil^1_Nyg`. -/
def quotConjugateZeroMap : (ModD P M ⧸ D.conjugateZeroFil) →ₗ[A] D.nygaardModDFil :=
  Submodule.liftQ D.conjugateZeroFil
    (D.verschiebungModD.codRestrict D.nygaardModDFil fun q ↦ ⟨q, rfl⟩) <| by
    rintro _ ⟨q, rfl⟩; exact Subtype.ext (D.verschiebungModD_frobModD q)
@[simp] theorem quotConjugateZeroMap_mk (q : ModD P M) :
    (D.quotConjugateZeroMap (Submodule.Quotient.mk q) : ModD P (FrobPullback P M)) =
      D.verschiebungModD q := by unfold quotConjugateZeroMap; rfl
/-- Canonical weight-`0` graded comparison map `(φ^* M / d φ^* M) ⧸ Fil^1_Nyg →ₗ[A] Fil_0^conj`. -/
def quotNygaardModDMap : (ModD P (FrobPullback P M) ⧸ D.nygaardModDFil) →ₗ[A] D.conjugateZeroFil :=
  Submodule.liftQ D.nygaardModDFil
    (D.frobModD.codRestrict D.conjugateZeroFil fun q ↦ ⟨q, rfl⟩) <| by
    rintro _ ⟨q, rfl⟩; exact Subtype.ext (D.frobModD_verschiebungModD q)
@[simp] theorem quotNygaardModDMap_mk (q : ModD P (FrobPullback P M)) :
    (D.quotNygaardModDMap (Submodule.Quotient.mk q) : ModD P M) = D.frobModD q := by
  unfold quotNygaardModDMap; rfl
/-- Bijectivity of `D.quotConjugateZeroMap` when `M` is `P.d`-torsion-free. -/
theorem bijective_quotConjugateZeroMap (hregM : IsSMulRegular M P.d) :
    Function.Bijective D.quotConjugateZeroMap := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨_, q, hq⟩ ↦ ⟨Submodule.Quotient.mk q, Subtype.ext hq⟩⟩
  obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  rw [Submodule.Quotient.eq, ← D.ker_verschiebungModD_eq_conjugateZeroFil hregM,
    LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val hq
/-- Bijectivity of `D.quotNygaardModDMap` when `φ^* M` is `P.d`-torsion-free. -/
theorem bijective_quotNygaardModDMap (hregPB : IsSMulRegular (FrobPullback P M) P.d) :
    Function.Bijective D.quotNygaardModDMap := by
  refine ⟨fun q₁ q₂ hq ↦ ?_, fun ⟨_, q, hq⟩ ↦ ⟨Submodule.Quotient.mk q, Subtype.ext hq⟩⟩
  obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  rw [Submodule.Quotient.eq, ← D.ker_frobModD_eq_nygaardModDFil hregPB,
    LinearMap.mem_ker, map_sub, sub_eq_zero]; exact congrArg Subtype.val hq
/-- Weight-`1` graded comparison isomorphism `(M / d M) ⧸ Fil_0^conj ≃ₗ[A] Fil^1_Nyg`. -/
@[expose] def quotConjugateZeroEquiv (hregM : IsSMulRegular M P.d) :
    (ModD P M ⧸ D.conjugateZeroFil) ≃ₗ[A] D.nygaardModDFil :=
  LinearEquiv.ofBijective D.quotConjugateZeroMap (D.bijective_quotConjugateZeroMap hregM)
@[simp] theorem quotConjugateZeroEquiv_apply (hregM : IsSMulRegular M P.d)
    (q : ModD P M ⧸ D.conjugateZeroFil) :
    D.quotConjugateZeroEquiv hregM q = D.quotConjugateZeroMap q := rfl
/-- Weight-`0` graded comparison isomorphism `(φ^* M / d φ^* M) ⧸ Fil^1_Nyg ≃ₗ[A] Fil_0^conj`. -/
@[expose] def quotNygaardModDEquiv (hregPB : IsSMulRegular (FrobPullback P M) P.d) :
    (ModD P (FrobPullback P M) ⧸ D.nygaardModDFil) ≃ₗ[A] D.conjugateZeroFil :=
  LinearEquiv.ofBijective D.quotNygaardModDMap (D.bijective_quotNygaardModDMap hregPB)
@[simp] theorem quotNygaardModDEquiv_apply (hregPB : IsSMulRegular (FrobPullback P M) P.d)
    (q : ModD P (FrobPullback P M) ⧸ D.nygaardModDFil) :
    D.quotNygaardModDEquiv hregPB q = D.quotNygaardModDMap q := rfl
/-- Functoriality of `conjugateZeroFil` under `PrismaticDieudonneHom`. -/
theorem map_conjugateZeroFil_le {M₁ M₂ : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] {D₁ : PrismaticDieudonneModule P M₁}
    {D₂ : PrismaticDieudonneModule P M₂} (f : PrismaticDieudonneHom D₁ D₂) :
    D₁.conjugateZeroFil.map (modDMap P f.toLinearMap) ≤ D₂.conjugateZeroFil := by
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk (frobPullbackMap P f.toLinearMap y), by
    change Submodule.Quotient.mk (D₂.frobLin (frobPullbackMap P f.toLinearMap y)) =
      Submodule.Quotient.mk (f (D₁.frobLin y)); rw [f.map_frobLin]⟩
/-- Functoriality of `nygaardModDFil` under `PrismaticDieudonneHom`. -/
theorem map_nygaardModDFil_le {M₁ M₂ : Type*} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] {D₁ : PrismaticDieudonneModule P M₁}
    {D₂ : PrismaticDieudonneModule P M₂} (f : PrismaticDieudonneHom D₁ D₂) :
    D₁.nygaardModDFil.map (modDMap P (frobPullbackMap P f.toLinearMap)) ≤ D₂.nygaardModDFil := by
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨Submodule.Quotient.mk (f x), by
    change Submodule.Quotient.mk (D₂.verschiebung (f.toLinearMap x)) =
      Submodule.Quotient.mk (frobPullbackMap P f.toLinearMap (D₁.verschiebung x))
    rw [f.map_verschiebung']⟩
/-- On `etaleRankOne P` (weight `0`), `conjugateZeroFil = ⊤`. -/
theorem conjugateZeroFil_etaleRankOne (P : OrientedBoundedPrism p A) :
    (etaleRankOne P).conjugateZeroFil = ⊤ := top_unique fun q _ ↦ by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨Submodule.Quotient.mk (a ⊗ₜ[FrobeniusSource P] ⟨1⟩), ?_⟩
  change Submodule.Quotient.mk ((etaleRankOne P).frobLin (a ⊗ₜ[FrobeniusSource P] ⟨1⟩)) = _
  rw [frobLin_tmul]; change Submodule.Quotient.mk (a * (1 * P.deltaStruct.frobeniusLift 1)) = _
  rw [map_one, mul_one, mul_one]
/-- On `etaleRankOne P` (weight `0`), `nygaardModDFil = ⊥`. -/
theorem nygaardModDFil_etaleRankOne (P : OrientedBoundedPrism p A) :
    (etaleRankOne P).nygaardModDFil = ⊥ := bot_unique fun _ ⟨q, hq⟩ ↦ by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← hq, Submodule.mem_bot, verschiebungModD, modDMap_mk, Submodule.Quotient.mk_eq_zero]
  exact ⟨(frobPullbackSelfEquiv P).symm a, rfl⟩
/-- On `multiplicativeRankOne P` (weight `1`), `conjugateZeroFil = ⊥`. -/
theorem conjugateZeroFil_multiplicativeRankOne (P : OrientedBoundedPrism p A) :
    (multiplicativeRankOne P).conjugateZeroFil = ⊥ := by
  have hmem : ∀ y : FrobPullback P A,
      (multiplicativeRankOne P).frobLin y ∈ modDSubmodule P A := fun y ↦ by
    induction y using frobPullback_inductionOn with
    | tmul a b =>
      rw [frobLin_tmul]
      exact ⟨a * P.deltaStruct.frobeniusLift b, by
        change P.d * (a * P.deltaStruct.frobeniusLift b) =
          a * (P.d * P.deltaStruct.frobeniusLift b); ring⟩
    | add _ _ h₁ h₂ => rw [map_add]; exact (modDSubmodule P A).add_mem h₁ h₂
  apply bot_unique; rintro _ ⟨q, rfl⟩; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.mem_bot, frobModD, modDMap_mk, Submodule.Quotient.mk_eq_zero]; exact hmem y
/-- On `multiplicativeRankOne P` (weight `1`), `nygaardModDFil = ⊤`. -/
theorem nygaardModDFil_multiplicativeRankOne (P : OrientedBoundedPrism p A) :
    (multiplicativeRankOne P).nygaardModDFil = ⊤ := top_unique fun q _ ↦ by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  refine ⟨Submodule.Quotient.mk (frobPullbackSelfEquiv P y), ?_⟩
  change Submodule.Quotient.mk ((1 : A) • (frobPullbackSelfEquiv P).symm
    (frobPullbackSelfEquiv P y)) = _
  rw [one_smul, (frobPullbackSelfEquiv P).symm_apply_apply]
end PrismaticDieudonneModule
end HodgeTateExactness

/-! ### 4. Crystalline Compatibility and Breuil--Kisin Specialization -/
section CrystallineCompatibility
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
section AutFrob
variable (P : OrientedBoundedPrism p A) (eφ : A ≃+* A)
  (heφ : eφ.toRingHom = P.deltaStruct.frobeniusLift)
/-- When `φ` is a ring automorphism `eφ : A ≃+* A`, `M ≃+ φ^* M` via `m ↦ 1 ⊗ₜ ⟨m⟩` with inverse
`a ⊗ₜ ⟨m⟩ ↦ eφ⁻¹(a) • m`. -/
def selfEquivFrobPullback (M : Type v) [AddCommGroup M] [Module A M] : M ≃+ FrobPullback P M :=
  let lifted : FrobPullback P M →ₗ[FrobeniusSource P] PrismaticSourceMod P M :=
    TensorProduct.lift
      ⟨⟨fun a ↦ ⟨⟨fun x ↦ ⟨eφ.symm a • x.val⟩, fun _ _ ↦ PrismaticSourceMod.ext (smul_add _ _ _)⟩,
          fun _ _ ↦ PrismaticSourceMod.ext (smul_comm _ _ _)⟩,
        fun a b ↦ LinearMap.ext fun x ↦ PrismaticSourceMod.ext (by
          change eφ.symm (a + b) • x.val = eφ.symm a • x.val + eφ.symm b • x.val
          rw [map_add, add_smul])⟩,
       fun r a ↦ LinearMap.ext fun x ↦ PrismaticSourceMod.ext (by
         change eφ.symm (P.deltaStruct.frobeniusLift r.val * a) • x.val =
           r.val • (eφ.symm a • x.val)
         rw [← heφ, map_mul, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
           RingEquiv.symm_apply_apply, mul_smul])⟩
  { toFun m := (1 : A) ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)
    map_add' x y := by
      change (1 : A) ⊗ₜ[FrobeniusSource P] (⟨x⟩ + ⟨y⟩ : PrismaticSourceMod P M) = _
      rw [TensorProduct.tmul_add]
    invFun y := (lifted y).val
    left_inv m := by change eφ.symm 1 • m = m; rw [map_one, one_smul]
    right_inv y := by
      induction y using frobPullback_inductionOn with
      | tmul c m =>
        change (1 : A) ⊗ₜ[FrobeniusSource P] (⟨eφ.symm c • m⟩ : PrismaticSourceMod P M) = _
        rw [frobPullback_tmul_smul, one_mul, ← heφ]; simp
      | add y₁ y₂ h₁ h₂ =>
        change (1 : A) ⊗ₜ[FrobeniusSource P]
          (⟨(lifted (y₁ + y₂)).val⟩ : PrismaticSourceMod P M) = _
        rw [map_add]
        change (1 : A) ⊗ₜ[FrobeniusSource P]
            ((⟨(lifted y₁).val⟩ : PrismaticSourceMod P M) + ⟨(lifted y₂).val⟩) = _
        rw [TensorProduct.tmul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
section AutFrobOps
variable {M : Type v} [AddCommGroup M] [Module A M]
@[simp] theorem selfEquivFrobPullback_apply (m : M) :
    selfEquivFrobPullback P eφ heφ M m =
      (1 : A) ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M) := by
  unfold selfEquivFrobPullback; rfl
@[simp] theorem selfEquivFrobPullback_symm_tmul (a : A) (m : M) :
    (selfEquivFrobPullback P eφ heφ M).symm
      (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)) = eφ.symm a • m := by
  unfold selfEquivFrobPullback; rfl
theorem selfEquivFrobPullback_smul (a : A) (m : M) :
    selfEquivFrobPullback P eφ heφ M (a • m) = eφ a • selfEquivFrobPullback P eφ heφ M m := by
  rw [selfEquivFrobPullback_apply, selfEquivFrobPullback_apply, frobPullback_tmul_smul, one_mul,
    ← heφ, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl
theorem selfEquivFrobPullback_symm_smul (a : A) (y : FrobPullback P M) :
    (selfEquivFrobPullback P eφ heφ M).symm (a • y) =
      eφ.symm a • (selfEquivFrobPullback P eφ heφ M).symm y := by
  induction y using frobPullback_inductionOn with
  | tmul c m =>
    rw [TensorProduct.smul_tmul', smul_eq_mul, selfEquivFrobPullback_symm_tmul,
      selfEquivFrobPullback_symm_tmul, map_mul, mul_smul]
  | add _ _ h₁ h₂ => rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
private theorem frob_selfEquivFrobPullback_symm (D : PrismaticDieudonneModule P M)
    (y : FrobPullback P M) : D.frob ((selfEquivFrobPullback P eφ heφ M).symm y) = D.frobLin y := by
  induction y using frobPullback_inductionOn with
  | tmul c m =>
    have hφc : P.deltaStruct.frobeniusLift (eφ.symm c) = c := by
      rw [← heφ]; exact eφ.apply_symm_apply c
    rw [selfEquivFrobPullback_symm_tmul, map_smulₛₗ, hφc, PrismaticDieudonneModule.frobLin_tmul]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
/-- On `(A, (p))` with Frobenius automorphism `eφ`, every `PrismaticDieudonneModule P M` yields
a classical `DieudonneModule p φ M`. -/
@[expose, instance_reducible]
def PrismaticDieudonneModule.toCrystallineDieudonne (hd : P.d = (p : A))
    (D : PrismaticDieudonneModule P M) : DieudonneModule p P.deltaStruct.frobeniusLift M where
  frob := D.frob
  verschiebung := (selfEquivFrobPullback P eφ heφ M).symm.toAddMonoidHom.comp
    D.verschiebung.toAddMonoidHom
  verschiebung_smul w x := by
    change (selfEquivFrobPullback P eφ heφ M).symm
        (D.verschiebung (P.deltaStruct.frobeniusLift w • x)) = _
    rw [map_smul, selfEquivFrobPullback_symm_smul, ← heφ]; simp
  frob_verschiebung x := by
    change D.frob ((selfEquivFrobPullback P eφ heφ M).symm (D.verschiebung x)) = (p : A) • x
    rw [frob_selfEquivFrobPullback_symm, D.frobLin_verschiebung, hd]
  verschiebung_frob x := by
    change (selfEquivFrobPullback P eφ heφ M).symm (D.verschiebung (D.frob x)) = (p : A) • x
    rw [D.verschiebung_frob, selfEquivFrobPullback_symm_smul]
    change eφ.symm P.d • (selfEquivFrobPullback P eφ heφ M).symm
        ((1 : A) ⊗ₜ[FrobeniusSource P] ⟨x⟩) = _
    rw [selfEquivFrobPullback_symm_tmul, map_one, one_smul, hd, map_natCast]
@[simp] theorem PrismaticDieudonneModule.toCrystallineDieudonne_frob (hd : P.d = (p : A))
    (D : PrismaticDieudonneModule P M) :
    (D.toCrystallineDieudonne P eφ heφ hd).frob = D.frob := rfl
@[simp] theorem PrismaticDieudonneModule.toCrystallineDieudonne_verschiebung (hd : P.d = (p : A))
    (D : PrismaticDieudonneModule P M) (x : M) :
    (D.toCrystallineDieudonne P eφ heφ hd).verschiebung x =
      (selfEquivFrobPullback P eφ heφ M).symm (D.verschiebung x) := rfl
/-- Conversely, every `DieudonneModule p φ M` over `(A, (p))` induces a
`PrismaticDieudonneModule P M`. -/
@[expose] def PrismaticDieudonneModule.ofCrystallineDieudonne (hd : P.d = (p : A))
    (C : DieudonneModule p P.deltaStruct.frobeniusLift M) : PrismaticDieudonneModule P M where
  frob := C.frob
  verschiebung :=
    { toFun x := selfEquivFrobPullback P eφ heφ M (C.verschiebung x)
      map_add' _ _ := by rw [map_add, map_add]
      map_smul' a x := by
        have hφ_inv : P.deltaStruct.frobeniusLift (eφ.symm a) = a := by
          rw [← heφ]; exact eφ.apply_symm_apply a
        have hV : C.verschiebung (a • x) = eφ.symm a • C.verschiebung x := by
          conv_lhs => rw [← hφ_inv]; exact C.verschiebung_smul (eφ.symm a) x
        rw [RingHom.id_apply, hV, selfEquivFrobPullback_smul, eφ.apply_symm_apply] }
  frob_comp_verschiebung x := by
    change frobLinearize P C.frob (selfEquivFrobPullback P eφ heφ M (C.verschiebung x)) = P.d • x
    rw [selfEquivFrobPullback_apply, frobLinearize_tmul, one_smul, C.frob_verschiebung, hd]
  verschiebung_comp_frob y := by
    induction y using frobPullback_inductionOn with
    | tmul a m =>
      change selfEquivFrobPullback P eφ heφ M (C.verschiebung (frobLinearize P C.frob
          (a ⊗ₜ[FrobeniusSource P] (⟨m⟩ : PrismaticSourceMod P M)))) = _
      rw [frobLinearize_tmul]
      have hφ_inv : P.deltaStruct.frobeniusLift (eφ.symm a) = a := by
        rw [← heφ]; exact eφ.apply_symm_apply a
      have hV : C.verschiebung (a • C.frob m) = eφ.symm a • C.verschiebung (C.frob m) := by
        conv_lhs => rw [← hφ_inv]; exact C.verschiebung_smul (eφ.symm a) (C.frob m)
      rw [hV, C.verschiebung_frob, selfEquivFrobPullback_smul, selfEquivFrobPullback_smul,
        selfEquivFrobPullback_apply, eφ.apply_symm_apply, map_natCast, ← hd, smul_comm,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add _ _ h₁ h₂ => rw [map_add, map_add, smul_add, h₁, h₂]
@[simp] theorem PrismaticDieudonneModule.ofCrystallineDieudonne_frob (hd : P.d = (p : A))
    (C : DieudonneModule p P.deltaStruct.frobeniusLift M) :
    (PrismaticDieudonneModule.ofCrystallineDieudonne P eφ heφ hd C).frob = C.frob := rfl
@[simp] theorem PrismaticDieudonneModule.ofCrystallineDieudonne_verschiebung (hd : P.d = (p : A))
    (C : DieudonneModule p P.deltaStruct.frobeniusLift M) (x : M) :
    (PrismaticDieudonneModule.ofCrystallineDieudonne P eφ heφ hd C).verschiebung x =
      selfEquivFrobPullback P eφ heφ M (C.verschiebung x) := rfl
end AutFrobOps
/-- Crystalline prismatic equivalence `PrismaticDieudonneModule P M ≃ DieudonneModule p φ M`. -/
@[expose] def prismaticDieudonneEquivCrystalline (hd : P.d = (p : A)) (M : Type v)
    [AddCommGroup M] [Module A M] :
    PrismaticDieudonneModule P M ≃ DieudonneModule p P.deltaStruct.frobeniusLift M where
  toFun := PrismaticDieudonneModule.toCrystallineDieudonne P eφ heφ hd
  invFun := PrismaticDieudonneModule.ofCrystallineDieudonne P eφ heφ hd
  left_inv D := by
    cases D; dsimp only [PrismaticDieudonneModule.toCrystallineDieudonne,
      PrismaticDieudonneModule.ofCrystallineDieudonne]
    congr 1; exact LinearMap.ext fun _ ↦ (selfEquivFrobPullback P eφ heφ M).apply_symm_apply _
  right_inv C := by
    cases C; dsimp only [PrismaticDieudonneModule.toCrystallineDieudonne,
      PrismaticDieudonneModule.ofCrystallineDieudonne]
    congr 1; exact AddMonoidHom.ext fun _ ↦ (selfEquivFrobPullback P eφ heφ M).symm_apply_apply _
@[simp] theorem prismaticDieudonneEquivCrystalline_apply (hd : P.d = (p : A)) (M : Type v)
    [AddCommGroup M] [Module A M] (D : PrismaticDieudonneModule P M) :
    prismaticDieudonneEquivCrystalline P eφ heφ hd M D =
      D.toCrystallineDieudonne P eφ heφ hd := rfl
@[simp] theorem prismaticDieudonneEquivCrystalline_symm_apply (hd : P.d = (p : A)) (M : Type v)
    [AddCommGroup M] [Module A M] (C : DieudonneModule p P.deltaStruct.frobeniusLift M) :
    (prismaticDieudonneEquivCrystalline P eφ heφ hd M).symm C =
      PrismaticDieudonneModule.ofCrystallineDieudonne P eφ heφ hd C := rfl
end AutFrob
/-- Under crystalline equivalence, `Fil_0^conj(M / p M)` equals the mod-`p` image of Frobenius. -/
theorem conjugateZeroFil_eq_crystalline_frob_range (P : OrientedBoundedPrism p A) (eφ : A ≃+* A)
    (heφ : eφ.toRingHom = P.deltaStruct.frobeniusLift) {M : Type v} [AddCommGroup M] [Module A M]
    (D : PrismaticDieudonneModule P M) :
    (D.conjugateZeroFil : Set (ModD P M)) =
      { q : ModD P M | ∃ x : M, Submodule.Quotient.mk (D.frob x) = q } := by
  ext q; constructor
  · rintro ⟨ybar, rfl⟩; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ ybar
    exact ⟨(selfEquivFrobPullback P eφ heφ M).symm y,
      by rw [frob_selfEquivFrobPullback_symm]; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨Submodule.Quotient.mk (toFrobPullback P M x), by
      change Submodule.Quotient.mk (D.frobLin (toFrobPullback P M x)) = _
      rw [PrismaticDieudonneModule.frobLin, frobLinearize_toFrobPullback]⟩
/-- A morphism of oriented bounded prisms `f : (A₁, (d₁)) → (A₂, (d₂))`. -/
structure OrientedPrismHom {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    (P₁ : OrientedBoundedPrism p A₁) (P₂ : OrientedBoundedPrism p A₂) where
  /-- Underlying ring homomorphism `A₁ →+* A₂`. -/
  toRingHom : A₁ →+* A₂
  /-- `δ`-ring homomorphism law. -/
  isDeltaHom : P₁.deltaStruct.IsHom P₂.deltaStruct toRingHom
  /-- Unit ratio `u ∈ A₂ˣ` witnessing `f(d₁) = u * d₂`. -/
  unitFactor : A₂ˣ
  /-- Orientation compatibility `f(d₁) = u * d₂`. -/
  map_d : toRingHom P₁.d = (unitFactor : A₂) * P₂.d
/-- Specialization of a rank-one free prismatic Dieudonne module along an `OrientedPrismHom`. -/
def OrientedPrismHom.specializeRankOne {A₁ A₂ : Type*} [CommRing A₁] [CommRing A₂]
    {P₁ : OrientedBoundedPrism p A₁} {P₂ : OrientedBoundedPrism p A₂}
    (f : OrientedPrismHom P₁ P₂) (D : PrismaticDieudonneModule P₁ A₁) :
    PrismaticDieudonneModule P₂ A₂ :=
  let c : A₁ := D.frob 1
  let v : A₁ := frobPullbackSelfEquiv P₁ (D.verschiebung 1)
  have hcv : c * v = P₁.d := by
    have h1 := D.frobLin_verschiebung 1
    have hlin : ∀ y : FrobPullback P₁ A₁, D.frobLin y = frobPullbackSelfEquiv P₁ y * c := fun y ↦ by
      induction y using frobPullback_inductionOn with
      | tmul a b =>
        rw [PrismaticDieudonneModule.frobLin_tmul, frobPullbackSelfEquiv_tmul]
        have hfb : D.frob b = P₁.deltaStruct.frobeniusLift b * c := by
          simpa only [smul_eq_mul, mul_one, c] using map_smulₛₗ D.frob b (1 : A₁)
        rw [hfb, smul_eq_mul]; ring
      | add _ _ h₁ h₂ => rw [map_add, map_add, add_mul, h₁, h₂]
    rw [hlin, smul_eq_mul, mul_one, mul_comm] at h1; exact h1
  let u : A₂ := ((f.unitFactor⁻¹ : A₂ˣ) : A₂)
  have hu : f.toRingHom c * (u * f.toRingHom v) = P₂.d := by
    calc f.toRingHom c * (u * f.toRingHom v) = u * (f.toRingHom c * f.toRingHom v) := by ring
      _ = u * ((f.unitFactor : A₂) * P₂.d) := by rw [← map_mul, hcv, f.map_d]
      _ = P₂.d := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  PrismaticDieudonneModule.rankOne P₂ (f.toRingHom c) (u * f.toRingHom v) hu
@[simp] theorem OrientedPrismHom.specializeRankOne_frob_apply {A₁ A₂ : Type*} [CommRing A₁]
    [CommRing A₂] {P₁ : OrientedBoundedPrism p A₁} {P₂ : OrientedBoundedPrism p A₂}
    (f : OrientedPrismHom P₁ P₂) (D : PrismaticDieudonneModule P₁ A₁) (x : A₂) :
    (f.specializeRankOne D).frob x = f.toRingHom (D.frob 1) * P₂.deltaStruct.frobeniusLift x := by
  unfold specializeRankOne; rfl
@[simp] theorem OrientedPrismHom.specializeRankOne_verschiebung_apply {A₁ A₂ : Type*} [CommRing A₁]
    [CommRing A₂] {P₁ : OrientedBoundedPrism p A₁} {P₂ : OrientedBoundedPrism p A₂}
    (f : OrientedPrismHom P₁ P₂) (D : PrismaticDieudonneModule P₁ A₁) (x : A₂) :
    (f.specializeRankOne D).verschiebung x = (((f.unitFactor⁻¹ : A₂ˣ) : A₂) *
      f.toRingHom (frobPullbackSelfEquiv P₁ (D.verschiebung 1))) •
        (frobPullbackSelfEquiv P₂).symm x := by unfold specializeRankOne; rfl
end CrystallineCompatibility

section PadicPrisms
private theorem padicInt_reg_p (p : ℕ) [Fact p.Prime] : IsSMulRegular ℤ_[p] (p : ℤ_[p]) :=
  fun _ _ h ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    (by simpa only [smul_eq_mul] using h)
private theorem padicPS_reg_p (p : ℕ) [Fact p.Prime] :
    IsSMulRegular (PowerSeries ℤ_[p]) (p : PowerSeries ℤ_[p]) := fun _ _ h ↦ PowerSeries.ext fun n ↦
  padicInt_reg_p p <| by
    simpa only [smul_eq_mul, PowerSeries.coeff_natCast_mul] using congrArg (PowerSeries.coeff n) h
/-- Transparent crystalline oriented bounded prism `(ℤ_[p], (p))`. -/
def padicCrystallinePrism (p : ℕ) [Fact p.Prime] : OrientedBoundedPrism p ℤ_[p] :=
  OrientedBoundedPrism.crystalline (padicIntDeltaStruct p) (padicInt_reg_p p)
    (padicInt_isDerivedComplete_span_p p)
@[simp] theorem padicCrystallinePrism_d (p : ℕ) [Fact p.Prime] :
    (padicCrystallinePrism p).d = (p : ℤ_[p]) := OrientedBoundedPrism.crystalline_d _ _ _
@[simp] theorem padicCrystallinePrism_deltaStruct (p : ℕ) [Fact p.Prime] :
    (padicCrystallinePrism p).deltaStruct = padicIntDeltaStruct p :=
  OrientedBoundedPrism.crystalline_deltaStruct _ _ _
/-- Transparent linear Breuil--Kisin prism `(ℤ_[p]⟦X⟧, (X - p))`. -/
def eisensteinLinearPrism (p : ℕ) [Fact p.Prime] : OrientedBoundedPrism p (PowerSeries ℤ_[p]) where
  deltaStruct := padicPowerSeriesDeltaStruct p
  d := PowerSeries.X - PowerSeries.C (p : ℤ_[p])
  d_mem_nonZeroDivisors := by
    rw [mem_nonZeroDivisors_iff_ne_zero]; intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    rw [map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C, map_zero] at hc; simp at hc
  d_distinguished := by
    rw [DeltaRingStruct.isDistinguished_iff, PowerSeries.isUnit_iff_constantCoeff]
    have hc := congrArg PowerSeries.constantCoeff
      ((padicPowerSeriesDeltaStruct p).frobeniusLift_sub_pow
        (PowerSeries.X - PowerSeries.C (p : ℤ_[p])))
    simp only [map_sub, map_pow, map_mul, constantCoeff_padicPowerSeries_frobeniusLift,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub] at hc
    rw [(map_natCast _ p : PowerSeries.constantCoeff (p : PowerSeries ℤ_[p]) = (p : ℤ_[p]))] at hc
    have hp_ge : 1 ≤ p - 1 := by have := (Fact.out : p.Prime).two_le; omega
    have hpow : (-(p : ℤ_[p])) ^ p = (p : ℤ_[p]) * ((-1 : ℤ_[p]) ^ p * (p : ℤ_[p]) ^ (p - 1)) := by
      have h2 : (p : ℤ_[p]) * (p : ℤ_[p]) ^ (p - 1) = (p : ℤ_[p]) ^ p := by
        rw [← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
      rw [show (-(p : ℤ_[p])) = (-1 : ℤ_[p]) * (p : ℤ_[p]) by ring, mul_pow, ← h2]; ring
    rw [show PowerSeries.constantCoeff ((padicPowerSeriesDeltaStruct p).delta
        (PowerSeries.X - PowerSeries.C (p : ℤ_[p]))) =
        -1 - (-1 : ℤ_[p]) ^ p * (p : ℤ_[p]) ^ (p - 1) from
      padicInt_reg_p p (by simp only [smul_eq_mul]; linear_combination -hc - hpow)]
    have hmem : (-1 : ℤ_[p]) ^ p * (p : ℤ_[p]) ^ (p - 1) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    refine not_not.mp fun hnu ↦ (IsLocalRing.mem_maximalIdeal (-1 : ℤ_[p])).mp ?_ isUnit_one.neg
    simpa using (IsLocalRing.maximalIdeal ℤ_[p]).add_mem
      ((IsLocalRing.mem_maximalIdeal _).mpr hnu) hmem
  derivedComplete := (padicPowerSeries_isDerivedComplete_span_p_X p).of_le <| by
    rw [Ideal.span_le]; rintro x (rfl | rfl)
    · exact Ideal.subset_span (by simp)
    · exact Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (by rw [← map_natCast PowerSeries.C]; exact Ideal.subset_span (by simp))
  boundedPTorsion := by
    apply Module.HasBoundedPTorsion.of_torsionFree; intro q hq
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
    change p • Ideal.Quotient.mk (Ideal.span {PowerSeries.X - PowerSeries.C (p : ℤ_[p])}) f = 0
      at hq
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk _), ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; obtain ⟨g, hg⟩ := hq
    let π := PowerSeries.map (PadicInt.toZMod (p := p))
    have hπp : π (p : PowerSeries ℤ_[p]) = 0 := by
      rw [map_natCast, ← map_natCast PowerSeries.C, ZMod.natCast_self, map_zero]
    have hπg : π g = 0 := (mul_eq_zero.mp (by rw [← map_mul, ← hg, map_mul, hπp, zero_mul] :
      π (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) * π g = 0)).resolve_left fun h0 ↦ by
        have hc := congrArg (PowerSeries.coeff 1) h0
        rw [PowerSeries.coeff_map, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_C, map_zero]
          at hc; simp at hc
    have hg_dvd : ∀ n : ℕ, (p : ℤ_[p]) ∣ g.coeff n := fun n ↦ by
      have hm : g.coeff n ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
        simpa [RingHom.mem_ker, π, PowerSeries.coeff_map] using congrArg (PowerSeries.coeff n) hπg
      rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hm
    let h : PowerSeries ℤ_[p] := PowerSeries.mk fun k ↦ (hg_dvd k).choose
    have hgh : g = (p : PowerSeries ℤ_[p]) * h := PowerSeries.ext fun k ↦ by
      rw [PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mk]; exact (hg_dvd k).choose_spec
    refine ⟨h, padicPS_reg_p p ?_⟩
    simp only [smul_eq_mul]
    linear_combination hg + (PowerSeries.X - PowerSeries.C (p : ℤ_[p])) * hgh
@[simp] theorem eisensteinLinearPrism_d (p : ℕ) [Fact p.Prime] :
    (eisensteinLinearPrism p).d = PowerSeries.X - PowerSeries.C (p : ℤ_[p]) := by
  unfold eisensteinLinearPrism; rfl
@[simp] theorem eisensteinLinearPrism_deltaStruct (p : ℕ) [Fact p.Prime] :
    (eisensteinLinearPrism p).deltaStruct = padicPowerSeriesDeltaStruct p := by
  unfold eisensteinLinearPrism; rfl
/-- Evaluation at `X = 0` maps any Breuil--Kisin Eisenstein prism `(ℤ_[p]⟦X⟧, (E))` to
`(ℤ_[p], (p))`. -/
def breuilKisinToCrystallinePrismHom (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ_[p])
    (P_E : OrientedBoundedPrism p (PowerSeries ℤ_[p]))
    (hδ : P_E.deltaStruct = padicPowerSeriesDeltaStruct p) (hd : P_E.d = (E : PowerSeries ℤ_[p]))
    (hCoeff0 : (p : ℤ_[p]) ∣ E.coeff 0) (hConst : ¬ (p : ℤ_[p]) ^ 2 ∣ E.coeff 0) :
    OrientedPrismHom P_E (padicCrystallinePrism p) :=
  let u : ℤ_[p] := hCoeff0.choose
  have hu : E.coeff 0 = (p : ℤ_[p]) * u := hCoeff0.choose_spec
  have hu_unit : IsUnit u := by
    by_contra hnu
    have hmem : u ∈ IsLocalRing.maximalIdeal ℤ_[p] := (IsLocalRing.mem_maximalIdeal u).mpr hnu
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
    obtain ⟨v, hv⟩ := hmem; exact hConst ⟨v, by rw [hu, hv, sq]; ring⟩
  { toRingHom := PowerSeries.constantCoeff
    isDeltaHom := DeltaRingStruct.isHom_of_map_frobeniusLift (padicInt_reg_p p)
      (fun _ ↦ by
        rw [hδ, padicCrystallinePrism_deltaStruct, constantCoeff_padicPowerSeries_frobeniusLift,
          padicIntDeltaStruct_frobeniusLift]; rfl)
    unitFactor := hu_unit.unit
    map_d := by
      rw [hd, padicCrystallinePrism_d, Polynomial.constantCoeff_coe, hu, IsUnit.unit_spec,
        mul_comm] }
@[simp] theorem breuilKisinToCrystallinePrismHom_toRingHom (p : ℕ) [Fact p.Prime]
    (E : Polynomial ℤ_[p]) (P_E : OrientedBoundedPrism p (PowerSeries ℤ_[p]))
    (hδ : P_E.deltaStruct = padicPowerSeriesDeltaStruct p) (hd : P_E.d = (E : PowerSeries ℤ_[p]))
    (hCoeff0 : (p : ℤ_[p]) ∣ E.coeff 0) (hConst : ¬ (p : ℤ_[p]) ^ 2 ∣ E.coeff 0) :
    (breuilKisinToCrystallinePrismHom p E P_E hδ hd hCoeff0 hConst).toRingHom =
      PowerSeries.constantCoeff := by unfold breuilKisinToCrystallinePrismHom; rfl
end PadicPrisms

section CompatTheorem
variable {p : ℕ} [Fact p.Prime] {A : Type u} [CommRing A]
/-- **Prismatic Dieudonne--Hodge Compatibility Theorem**: combines Nygaard--Verschiebung
identification, mod-`d` 2-periodic exactness, exhaustive separated decreasing Nygaard--Hodge and
increasing conjugate filtrations with explicit canonical graded bijections, and the crystalline
Dieudonne bijection when `P.d = p` and `φ` is an automorphism. -/
theorem prismaticDieudonne_hodge_compat {P : OrientedBoundedPrism p A} {M : Type v}
    [AddCommGroup M] [Module A M] (D : PrismaticDieudonneModule P M)
    (hregM : IsSMulRegular M P.d) (hregPB : IsSMulRegular (FrobPullback P M) P.d) :
    D.nygaardOneSubmodule = LinearMap.range D.verschiebung ∧
    LinearMap.ker D.frobModD = D.nygaardModDFil ∧
    LinearMap.ker D.verschiebungModD = D.conjugateZeroFil ∧
    Submodule.IsExhaustiveSeparatedDecreasing D.nygaardModDZFil ∧
    (Monotone D.conjugateZFil ∧ (⨆ i : ℤ, D.conjugateZFil i) = ⊤ ∧
      (⨅ i : ℤ, D.conjugateZFil i) = ⊥) ∧
    Function.Bijective D.quotConjugateZeroMap ∧
    Function.Bijective D.quotNygaardModDMap ∧
    (∀ (hd : P.d = (p : A)) (eφ : A ≃+* A) (heφ : eφ.toRingHom = P.deltaStruct.frobeniusLift),
      Function.Bijective
        (PrismaticDieudonneModule.toCrystallineDieudonne P eφ heφ hd (M := M)) ∧
      (D.conjugateZeroFil : Set (ModD P M)) =
        { q : ModD P M | ∃ x : M, Submodule.Quotient.mk (D.frob x) = q }) :=
  ⟨D.nygaardOneSubmodule_eq_range_verschiebung hregPB, D.ker_frobModD_eq_nygaardModDFil hregPB,
   D.ker_verschiebungModD_eq_conjugateZeroFil hregM,
   D.isExhaustiveSeparatedDecreasing_nygaardModDZFil,
   D.monotone_exhaustive_separated_conjugateZFil,
   D.bijective_quotConjugateZeroMap hregM, D.bijective_quotNygaardModDMap hregPB,
   fun hd eφ heφ ↦
     ⟨(prismaticDieudonneEquivCrystalline P eφ heφ hd M).bijective,
      conjugateZeroFil_eq_crystalline_frob_range P eφ heφ D⟩⟩
end CompatTheorem

/-! ### 5. Concrete Ground Realizations and Drop-One Sharpness Obstructions -/
section GroundAndSharpness
private theorem isSMulRegular_self_of_mem_nzd {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (P : OrientedBoundedPrism p A) : IsSMulRegular A P.d := fun _ _ hxy ↦
  sub_eq_zero.mp <| (mul_left_mem_nonZeroDivisors_eq_zero_iff P.d_mem_nonZeroDivisors).mp <| by
    rw [mul_sub, sub_eq_zero]; exact hxy
private theorem isSMulRegular_frobPullback_self {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (P : OrientedBoundedPrism p A) : IsSMulRegular (FrobPullback P A) P.d := fun _ _ hy ↦
  (frobPullbackSelfEquiv P).injective <| isSMulRegular_self_of_mem_nzd P <| by
    have h1 := congrArg (frobPullbackSelfEquiv P) hy; rwa [map_smul, map_smul] at h1
private theorem eisensteinLinear_not_dvd_one (p : ℕ) [Fact p.Prime] :
    ¬ (eisensteinLinearPrism p).d ∣ (1 : PowerSeries ℤ_[p]) := by
  rintro ⟨g, hg⟩
  have hc0 := congrArg PowerSeries.constantCoeff hg
  rw [eisensteinLinearPrism_d, map_one, map_mul, map_sub, PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_C, zero_sub] at hc0
  exact PadicInt.p_nonunit (p := p)
    (IsUnit.of_mul_eq_one (-PowerSeries.constantCoeff g) (by linear_combination -hc0))
/-- Rank-2 ordinary Breuil--Kisin module `μ_{5^∞} ⊕ ℚ_5/ℤ_5` on `(ℤ_[5]⟦X⟧, (X - 5))`. -/
theorem ground_ordinary_breuilKisin_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P₅ := eisensteinLinearPrism 5
    let Dmul := PrismaticDieudonneModule.multiplicativeRankOne P₅
    let Det := PrismaticDieudonneModule.etaleRankOne P₅
    let Dord := Dmul.prod Det
    Dord.nygaardOneSubmodule = LinearMap.range Dord.verschiebung ∧
    LinearMap.ker Dord.frobModD = Dord.nygaardModDFil ∧
    LinearMap.ker Dord.verschiebungModD = Dord.conjugateZeroFil ∧
    Dord.conjugateZeroFil ≠ ⊥ ∧ Dord.conjugateZeroFil ≠ ⊤ ∧
    Dord.nygaardModDFil ≠ ⊥ ∧ Dord.nygaardModDFil ≠ ⊤ ∧
    Function.Bijective Dord.quotConjugateZeroMap ∧ Function.Bijective Dord.quotNygaardModDMap ∧
    IsShortExact (modDMap P₅ (PrismaticDieudonneHom.inl Dmul Det).toLinearMap)
      (modDMap P₅ (PrismaticDieudonneHom.snd Dmul Det).toLinearMap) := by
  intro _ P₅ Dmul Det Dord
  have hregA := isSMulRegular_self_of_mem_nzd P₅
  have hregPB := isSMulRegular_frobPullback_self P₅
  have hregProd : IsSMulRegular (PowerSeries ℤ_[5] × PowerSeries ℤ_[5]) P₅.d :=
    fun _ _ h ↦ Prod.ext (hregA (congrArg Prod.fst h)) (hregA (congrArg Prod.snd h))
  have hregPBProd : IsSMulRegular (FrobPullback P₅ (PowerSeries ℤ_[5] × PowerSeries ℤ_[5])) P₅.d :=
    fun _ _ hy ↦ (frobPullbackProdEquiv P₅ _ _).injective <| by
      have h := congrArg (frobPullbackProdEquiv P₅ _ _) hy; rw [map_smul, map_smul] at h
      exact Prod.ext (hregPB (congrArg Prod.fst h)) (hregPB (congrArg Prod.snd h))
  have hcompat := prismaticDieudonne_hodge_compat Dord hregProd hregPBProd
  have hne_cbot : Dord.conjugateZeroFil ≠ ⊥ := fun hbot ↦ by
    have hmem : Submodule.Quotient.mk ((0, 1) : PowerSeries ℤ_[5] × PowerSeries ℤ_[5]) ∈
        Dord.conjugateZeroFil := ⟨Submodule.Quotient.mk
      ((1 : PowerSeries ℤ_[5]) ⊗ₜ[FrobeniusSource P₅] ⟨(0, 1)⟩), by
      change Submodule.Quotient.mk (Dord.frobLin _) = _
      rw [PrismaticDieudonneModule.frobLin_tmul, one_smul]
      exact congrArg Submodule.Quotient.mk (by
        rw [PrismaticDieudonneModule.prod_frob_apply,
          PrismaticDieudonneModule.multiplicativeRankOne_frob_apply,
          PrismaticDieudonneModule.etaleRankOne_frob_apply, map_zero, mul_zero, map_one])⟩
    rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem
    rcases hmem with ⟨⟨_, b⟩, hab⟩
    exact eisensteinLinear_not_dvd_one 5 ⟨b, (congrArg Prod.snd hab).symm⟩
  have hne_ctop : Dord.conjugateZeroFil ≠ ⊤ := fun htop ↦ by
    have hmem : Submodule.Quotient.mk ((1, 0) : PowerSeries ℤ_[5] × PowerSeries ℤ_[5]) ∈
        Dord.conjugateZeroFil := htop ▸ Submodule.mem_top
    rw [← hcompat.2.2.1, LinearMap.mem_ker] at hmem
    rcases (Submodule.Quotient.mk_eq_zero _).mp hmem with ⟨y, hy⟩
    have hfst := congrArg (fun z ↦ (frobPullbackSelfEquiv P₅) (frobPullbackProdEquiv P₅ _ _ z).1) hy
    have hsm : (frobPullbackSelfEquiv P₅) (frobPullbackProdEquiv P₅ _ _ (P₅.d • y)).1 =
        P₅.d * (frobPullbackSelfEquiv P₅) (frobPullbackProdEquiv P₅ _ _ y).1 := by
      rw [map_smul, Prod.smul_fst, map_smul, smul_eq_mul]
    have h1 : (frobPullbackSelfEquiv P₅)
        (frobPullbackProdEquiv P₅ _ _ (Dord.verschiebung (1, 0))).1 = 1 := by
      rw [PrismaticDieudonneModule.prod_verschiebung_apply, LinearEquiv.apply_symm_apply,
        PrismaticDieudonneModule.multiplicativeRankOne_verschiebung_apply,
        LinearEquiv.apply_symm_apply]
    rw [hsm, h1] at hfst; exact eisensteinLinear_not_dvd_one 5 ⟨_, hfst.symm⟩
  have hne_nbot : Dord.nygaardModDFil ≠ ⊥ := fun hbot ↦ hne_ctop <| top_unique fun q _ ↦ by
    rw [← hcompat.2.2.1, LinearMap.mem_ker]
    have hm : Dord.verschiebungModD q ∈ Dord.nygaardModDFil := ⟨q, rfl⟩
    rwa [hbot, Submodule.mem_bot] at hm
  have hne_ntop : Dord.nygaardModDFil ≠ ⊤ := fun htop ↦ hne_cbot <| bot_unique fun _ ⟨q, hq⟩ ↦ by
    rw [← hq, Submodule.mem_bot]
    exact (show q ∈ LinearMap.ker Dord.frobModD by rw [hcompat.2.1, htop]; trivial)
  have hex : IsShortExact (PrismaticDieudonneHom.inl Dmul Det).toLinearMap
      (PrismaticDieudonneHom.snd Dmul Det).toLinearMap :=
    ⟨fun _ _ h ↦ congrArg Prod.fst h, fun b ↦ ⟨(0, b), rfl⟩, by
      ext ⟨a, b⟩; simp [PrismaticDieudonneHom.inl, PrismaticDieudonneHom.snd, eq_comm]⟩
  exact ⟨hcompat.1, hcompat.2.1, hcompat.2.2.1, hne_cbot, hne_ctop, hne_nbot, hne_ntop,
    hcompat.2.2.2.2.2.1, hcompat.2.2.2.2.2.2.1, isShortExact_modDMap P₅ hex hregA⟩
/-- Crystalline specialization of `μ_{5^∞}` at `X = 0` (`PowerSeries.constantCoeff`) over
`(ℤ_[5], (5))`, linking `Cspec.frob = Dspec.frob` (`x ↦ -5 x`) with pure weight-`1` filtrations. -/
theorem ground_breuilKisin_crystalline_specialization_five :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P_E := eisensteinLinearPrism 5
    let P_cris := padicCrystallinePrism 5
    ∃ (f : OrientedPrismHom P_E P_cris),
      f.toRingHom = PowerSeries.constantCoeff ∧
      let Dspec := f.specializeRankOne (PrismaticDieudonneModule.multiplicativeRankOne P_E)
      (∃ Cspec : DieudonneModule 5 P_cris.deltaStruct.frobeniusLift ℤ_[5],
        Cspec.frob = Dspec.frob ∧ (∀ x : ℤ_[5], Cspec.frob x = -(5 : ℤ_[5]) * x)) ∧
      Dspec.nygaardModDFil = ⊤ ∧ Dspec.conjugateZeroFil = ⊥ := by
  intro _ P_E P_cris
  let E : Polynomial ℤ_[5] := Polynomial.X - Polynomial.C (5 : ℤ_[5])
  have hd : P_E.d = (E : PowerSeries ℤ_[5]) := by
    rw [eisensteinLinearPrism_d]; symm
    change ((Polynomial.X - Polynomial.C (5 : ℤ_[5]) : Polynomial ℤ_[5]) : PowerSeries ℤ_[5]) = _
    rw [sub_eq_add_neg, Polynomial.coe_add, Polynomial.coe_neg, Polynomial.coe_X, Polynomial.coe_C,
      ← sub_eq_add_neg]; rfl
  have hConst : ¬ (5 : ℤ_[5]) ^ 2 ∣ E.coeff 0 := by
    simp only [E, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      dvd_neg]
    rintro ⟨c, hc⟩
    exact PadicInt.p_nonunit (p := 5) (IsUnit.of_mul_eq_one c
      (padicInt_reg_p 5 (by simp only [smul_eq_mul]; linear_combination -hc)))
  let f := breuilKisinToCrystallinePrismHom 5 E P_E (eisensteinLinearPrism_deltaStruct 5) hd
    ⟨-1, by simp [E]⟩ hConst
  let Dspec := f.specializeRankOne (PrismaticDieudonneModule.multiplicativeRankOne P_E)
  have hφ5 : (RingEquiv.refl ℤ_[5]).toRingHom = P_cris.deltaStruct.frobeniusLift := by
    rw [padicCrystallinePrism_deltaStruct, padicIntDeltaStruct_frobeniusLift]; rfl
  let Cspec := PrismaticDieudonneModule.toCrystallineDieudonne P_cris
    (RingEquiv.refl ℤ_[5]) hφ5 (padicCrystallinePrism_d 5) Dspec
  have hfc : f.toRingHom ((PrismaticDieudonneModule.multiplicativeRankOne P_E).frob 1) =
      -(5 : ℤ_[5]) := by
    rw [PrismaticDieudonneModule.multiplicativeRankOne_frob_apply, map_one, mul_one,
      breuilKisinToCrystallinePrismHom_toRingHom, eisensteinLinearPrism_d]; simp
  have hCfrob : ∀ x : ℤ_[5], Cspec.frob x = -(5 : ℤ_[5]) * x := fun x ↦ by
    rw [PrismaticDieudonneModule.toCrystallineDieudonne_frob,
      OrientedPrismHom.specializeRankOne_frob_apply, hfc, ← hφ5]; rfl
  have hmem : ∀ y : FrobPullback P_cris ℤ_[5], Dspec.frobLin y ∈ modDSubmodule P_cris ℤ_[5] := by
    intro y
    induction y using frobPullback_inductionOn with
    | tmul a b =>
      rw [PrismaticDieudonneModule.frobLin_tmul]
      exact ⟨-(a * b), by
        change P_cris.d * -(a * b) = a * Cspec.frob b
        rw [padicCrystallinePrism_d, hCfrob]; ring⟩
    | add _ _ h₁ h₂ => rw [map_add]; exact (modDSubmodule _ _).add_mem h₁ h₂
  have hnyg : Dspec.nygaardModDFil = ⊤ := top_unique fun q _ ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨Submodule.Quotient.mk ((f.unitFactor : ℤ_[5]) * frobPullbackSelfEquiv P_cris y), ?_⟩
    change Submodule.Quotient.mk (Dspec.verschiebung _) = _
    rw [OrientedPrismHom.specializeRankOne_verschiebung_apply,
      PrismaticDieudonneModule.multiplicativeRankOne_verschiebung_apply,
      LinearEquiv.apply_symm_apply, map_one, mul_one, ← smul_eq_mul, map_smul, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, LinearEquiv.symm_apply_apply]
  refine ⟨f, rfl, ⟨Cspec, rfl, hCfrob⟩, hnyg, bot_unique fun _ ⟨q, hq⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← hq, Submodule.mem_bot, PrismaticDieudonneModule.frobModD, modDMap_mk,
    Submodule.Quotient.mk_eq_zero]; exact hmem y
/-- Dropping `d`-torsion-freeness on `ℤ_[5] ⧸ (5)`: zero `frob`/`verschiebung` breaks exactness. -/
theorem sharpness_drop_dTorsionFree_breaks_hodgeExact :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P₅ := padicCrystallinePrism 5
    ∃ D : PrismaticDieudonneModule P₅ (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5])}),
      D.frob = 0 ∧ D.verschiebung = 0 ∧
      LinearMap.ker D.frobModD ≠ D.nygaardModDFil ∧
      LinearMap.ker D.verschiebungModD ≠ D.conjugateZeroFil := by
  intro _ P₅
  let Q₅ := ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5])}
  have hd5 : P₅.d = (5 : ℤ_[5]) := padicCrystallinePrism_d 5
  have hφ5 : (RingEquiv.refl ℤ_[5]).toRingHom = P₅.deltaStruct.frobeniusLift := by
    rw [padicCrystallinePrism_deltaStruct, padicIntDeltaStruct_frobeniusLift]; rfl
  have h5_zero : ∀ x : Q₅, P₅.d • x = 0 := fun x ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5])}) P₅.d *
      Ideal.Quotient.mk (Ideal.span {(5 : ℤ_[5])}) a = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, hd5, Ideal.mem_span_singleton]; exact ⟨a, rfl⟩
  have h5_pb : ∀ y : FrobPullback P₅ Q₅, P₅.d • y = 0 := fun y ↦ by
    induction y using frobPullback_inductionOn with
    | tmul a m =>
      have hsm : P₅.d • (a ⊗ₜ[FrobeniusSource P₅] (⟨m⟩ : PrismaticSourceMod P₅ Q₅)) =
          a ⊗ₜ[FrobeniusSource P₅] (⟨P₅.d • m⟩ : PrismaticSourceMod P₅ Q₅) := by
        rw [frobPullback_tmul_smul, show P₅.deltaStruct.frobeniusLift P₅.d = P₅.d from by
          rw [← hφ5]; rfl, mul_comm]; rfl
      rw [hsm, h5_zero m]; exact TensorProduct.tmul_zero _ a
    | add _ _ h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]
  let D0 : PrismaticDieudonneModule P₅ Q₅ :=
    ⟨0, 0, fun x ↦ by simp [h5_zero], fun y ↦ by simp [h5_pb]⟩
  have h1Q_ne : (1 : Q₅) ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa only [map_one, map_zero] using congrArg (padicIntQuotSpanPEquivZMod 5) h0)
  have hf0 : ∀ y : FrobPullback P₅ Q₅, D0.frobLin y = 0 := fun y ↦ by
    induction y using frobPullback_inductionOn with
    | tmul _ _ => rw [PrismaticDieudonneModule.frobLin_tmul]; change _ • (0 : Q₅) = 0; simp
    | add _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
  refine ⟨D0, rfl, rfl, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hmem : Submodule.Quotient.mk ((1 : ℤ_[5]) ⊗ₜ[FrobeniusSource P₅]
        (⟨(1 : Q₅)⟩ : PrismaticSourceMod P₅ Q₅)) ∈ LinearMap.ker D0.frobModD := by
      rw [LinearMap.mem_ker, PrismaticDieudonneModule.frobModD, modDMap_mk, hf0]; rfl
    rw [heq] at hmem; rcases hmem with ⟨q, hq⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hq0 : D0.verschiebungModD (Submodule.Quotient.mk x) = 0 := Submodule.Quotient.mk_zero _
    rw [hq0] at hq
    rcases (Submodule.Quotient.mk_eq_zero _).mp hq.symm with ⟨y, hy⟩
    have hval := congrArg (selfEquivFrobPullback P₅ (RingEquiv.refl ℤ_[5]) hφ5 Q₅).symm
      (hy.symm.trans (h5_pb y))
    simp only [selfEquivFrobPullback_symm_tmul, map_zero] at hval
    have hval1 : (1 : ℤ_[5]) • (1 : Q₅) = 0 := hval; rw [one_smul] at hval1; exact h1Q_ne hval1
  · have hmem : (Submodule.Quotient.mk (1 : Q₅) : ModD P₅ Q₅) ∈
        LinearMap.ker D0.verschiebungModD := Submodule.Quotient.mk_zero _
    rw [heq] at hmem; rcases hmem with ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [PrismaticDieudonneModule.frobModD, modDMap_mk, hf0, Submodule.Quotient.mk_zero] at hq
    rcases (Submodule.Quotient.mk_eq_zero _).mp hq.symm with ⟨z, hz⟩
    exact h1Q_ne (hz.symm.trans (h5_zero z))
/-- Dropping the minuscule height-1 bound: `g ↦ (X - 5)^2 φ(g)` admits no
`PrismaticDieudonneModule` structure on `(ℤ_[5]⟦X⟧, (X - 5))`. -/
theorem sharpness_drop_heightOne_no_prismaticDieudonne :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P₅ := eisensteinLinearPrism 5
    let f₂ : PowerSeries ℤ_[5] →ₛₗ[P₅.deltaStruct.frobeniusLift] PowerSeries ℤ_[5] :=
      ⟨⟨fun g ↦ P₅.d ^ 2 * P₅.deltaStruct.frobeniusLift g, fun _ _ ↦ by rw [map_add, mul_add]⟩,
       fun r x ↦ by
         change P₅.d ^ 2 * P₅.deltaStruct.frobeniusLift (r * x) =
           P₅.deltaStruct.frobeniusLift r * (P₅.d ^ 2 * P₅.deltaStruct.frobeniusLift x)
         rw [map_mul]; ring⟩
    ¬ ∃ D : PrismaticDieudonneModule P₅ (PowerSeries ℤ_[5]), D.frob = f₂ := by
  intro _ P₅ f₂; rintro ⟨D, hDf⟩
  have hlin : ∀ y : FrobPullback P₅ (PowerSeries ℤ_[5]),
      D.frobLin y = P₅.d ^ 2 * frobPullbackSelfEquiv P₅ y := fun y ↦ by
    induction y using frobPullback_inductionOn with
    | tmul a b =>
      rw [PrismaticDieudonneModule.frobLin_tmul, hDf, frobPullbackSelfEquiv_tmul]
      change a * (P₅.d ^ 2 * P₅.deltaStruct.frobeniusLift b) =
        P₅.d ^ 2 * (a * P₅.deltaStruct.frobeniusLift b); ring
    | add _ _ h₁ h₂ => rw [map_add, map_add, mul_add, h₁, h₂]
  have h1 := D.frobLin_verschiebung 1
  rw [hlin, smul_eq_mul, mul_one, sq, mul_assoc] at h1
  exact eisensteinLinear_not_dvd_one 5
    ⟨_, (isSMulRegular_self_of_mem_nzd P₅ (by simpa only [smul_eq_mul, mul_one] using h1)).symm⟩
end GroundAndSharpness
end PaperLib.PrismaticDieudonne
