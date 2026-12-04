/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DiagonalLagrangian
public import TauCeti.LinearAlgebra.SesquilinearForm.Separating

import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.EpsilonWitt
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.LinearCombination

/-!
# Siegel Levi Adjoint Action and Exact Determinant

This module develops the $F$-linear structure ($F = E^\sigma$) of the skew-adjoint unipotent
radical of the unitary Siegel parabolic and computes the exact determinant of the Levi adjoint
action across all characteristics.

## Main definitions

* `PaperLib.DoubledUnitary.sesqRightAdjoint`, `PaperLib.DoubledUnitary.sesqRightAdjointEquiv`:
  unique right $B$-adjoint on $\mathrm{End}_E(W)$ and $\mathrm{GL}_E(W)$.
* `PaperLib.DoubledUnitary.skewAdjointSubmodule`: $F$-submodule of $B$-skew-adjoint
  endomorphisms of $W$.
* `PaperLib.DoubledUnitary.siegelLeviActionLinearEquiv`: $F$-linear conjugation action
  $\mathrm{Ad}(m)(T) = m T m^\dagger$ of $m \in \mathrm{GL}_E(W)$ on `skewAdjointSubmodule B`.

## Main results

* `PaperLib.DoubledUnitary.apply_sesqRightAdjoint`,
  `PaperLib.DoubledUnitary.eq_sesqRightAdjoint_iff`,
  `PaperLib.DoubledUnitary.sesqRightAdjoint_add`, `PaperLib.DoubledUnitary.sesqRightAdjoint_smul`,
  `PaperLib.DoubledUnitary.sesqRightAdjointEquiv_one`,
  `PaperLib.DoubledUnitary.sesqRightAdjointEquiv_mul`,
  `PaperLib.DoubledUnitary.sesqRightAdjoint_sesqRightAdjoint`: algebraic and involutivity API for
  right sesquilinear adjoints.
* `PaperLib.DoubledUnitary.finrank_skewAdjointEnd`: exact dimension
  $\dim_F \mathfrak{u}_{\mathrm{skew}}(W, B) = (\dim_E W)^2$ in all characteristics including `2`.
* `PaperLib.DoubledUnitary.det_siegelLeviActionLinearEquiv`: exact determinant
  $\det_F(\mathrm{Ad}(m)) = N_{E/F}(\det_E m)^{\dim_E W}$ via transvection-diagonal factorization.

## Implementation notes

The right sesquilinear adjoint `PaperLib.DoubledUnitary.sesqRightAdjoint` is built directly from
`LinearMap.exists_linearMap_forall_apply_eq_apply`
(`TauCeti.LinearAlgebra.SesquilinearForm.Separating`).

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) 140 (1994), 1–80.
* M. Lapid, S. Rallis, *On the local factors of representations of classical groups*, Automorphic
  Representations, $L$-Functions and Applications, de Gruyter, 2005, 309–359.
-/

public section

namespace PaperLib

open PaperLib
open scoped Matrix

namespace DoubledUnitary

/-! ### 1. Right Sesquilinear Adjoint, Skew-Adjoint Submodule, and Dimension `n²` -/

section SkewAdjointSubmodule

/-- The unique right sesquilinear adjoint `f†` of `f : Module.End E W` with respect to a
right-separating sesquilinear form `B : W →ₛₗ[σ] W →ₗ[E] E`. -/
@[expose]
noncomputable def sesqRightAdjoint {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (f : Module.End E W) : Module.End E W :=
  Classical.choose (LinearMap.exists_linearMap_forall_apply_eq_apply hsep (B.comp f))

/-- Definitional characterization of `DoubledUnitary.sesqRightAdjoint` as the chosen right
adjoint witness. -/
theorem sesqRightAdjoint_def {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (f : Module.End E W) :
    sesqRightAdjoint hsep f =
      Classical.choose (LinearMap.exists_linearMap_forall_apply_eq_apply hsep (B.comp f)) := rfl

/-- Evaluation formula for `DoubledUnitary.sesqRightAdjoint`: `B x (f† y) = B (f x) y`. -/
@[simp, grind =]
theorem apply_sesqRightAdjoint {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (f : Module.End E W) (x y : W) :
    B x (sesqRightAdjoint hsep f y) = B (f x) y :=
  (Classical.choose_spec
    (LinearMap.exists_linearMap_forall_apply_eq_apply hsep (B.comp f)) x y).symm

/-- Uniqueness characterization of `DoubledUnitary.sesqRightAdjoint`. -/
theorem eq_sesqRightAdjoint_iff {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) {g f : Module.End E W} :
    g = sesqRightAdjoint hsep f ↔ ∀ x y : W, B (f x) y = B x (g y) := by
  refine ⟨fun h x y ↦ h ▸ (apply_sesqRightAdjoint hsep f x y).symm, fun h ↦ ?_⟩
  ext y
  refine sub_eq_zero.mp (hsep _ fun x ↦ ?_)
  rw [map_sub, ← h x y, apply_sesqRightAdjoint hsep f x y, sub_self]

/-- Additivity of `DoubledUnitary.sesqRightAdjoint`. -/
theorem sesqRightAdjoint_add {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (f₁ f₂ : Module.End E W) :
    sesqRightAdjoint hsep (f₁ + f₂) = sesqRightAdjoint hsep f₁ + sesqRightAdjoint hsep f₂ :=
  ((eq_sesqRightAdjoint_iff hsep (f := f₁ + f₂)).mpr fun x y ↦ by
    change B (f₁ x + f₂ x) y = B x (sesqRightAdjoint hsep f₁ y + sesqRightAdjoint hsep f₂ y)
    rw [map_add, LinearMap.add_apply, map_add,
      apply_sesqRightAdjoint hsep f₁, apply_sesqRightAdjoint hsep f₂]).symm

/-- `σ`-semilinearity of `DoubledUnitary.sesqRightAdjoint`. -/
theorem sesqRightAdjoint_smul {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (c : E) (f : Module.End E W) :
    sesqRightAdjoint hsep (c • f) = σ c • sesqRightAdjoint hsep f :=
  ((eq_sesqRightAdjoint_iff hsep (f := c • f)).mpr fun x y ↦ by
    change B (c • f x) y = B x (σ c • sesqRightAdjoint hsep f y)
    rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_smul, smul_eq_mul,
      apply_sesqRightAdjoint hsep f]).symm

private lemma sesqRightAdjoint_one_priv {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) :
    sesqRightAdjoint hsep (1 : Module.End E W) = 1 :=
  ((eq_sesqRightAdjoint_iff hsep (g := 1) (f := 1)).mpr fun _ _ ↦ rfl).symm

private lemma sesqRightAdjoint_mul_priv {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (f₁ f₂ : Module.End E W) :
    sesqRightAdjoint hsep (f₁ * f₂) = sesqRightAdjoint hsep f₂ * sesqRightAdjoint hsep f₁ :=
  ((eq_sesqRightAdjoint_iff hsep (f := f₁ * f₂)).mpr fun x y ↦ by
    change B (f₁ (f₂ x)) y = B x (sesqRightAdjoint hsep f₂ (sesqRightAdjoint hsep f₁ y))
    rw [apply_sesqRightAdjoint hsep f₂, apply_sesqRightAdjoint hsep f₁]).symm

/-- The right sesquilinear adjoint of an invertible linear map `m : W ≃ₗ[E] W` as an invertible
linear map `W ≃ₗ[E] W`. -/
noncomputable def sesqRightAdjointEquiv {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (m : W ≃ₗ[E] W) : W ≃ₗ[E] W :=
  { toLinearMap := sesqRightAdjoint hsep m.toLinearMap
    invFun := sesqRightAdjoint hsep m.symm.toLinearMap
    left_inv := fun x ↦ by
      change (sesqRightAdjoint hsep m.symm.toLinearMap * sesqRightAdjoint hsep m.toLinearMap) x = x
      rw [← sesqRightAdjoint_mul_priv hsep m.toLinearMap m.symm.toLinearMap,
        show m.toLinearMap * m.symm.toLinearMap = 1 from
          LinearMap.ext fun y ↦ m.apply_symm_apply y,
        sesqRightAdjoint_one_priv hsep]; rfl
    right_inv := fun x ↦ by
      change (sesqRightAdjoint hsep m.toLinearMap * sesqRightAdjoint hsep m.symm.toLinearMap) x = x
      rw [← sesqRightAdjoint_mul_priv hsep m.symm.toLinearMap m.toLinearMap,
        show m.symm.toLinearMap * m.toLinearMap = 1 from
          LinearMap.ext fun y ↦ m.symm_apply_apply y,
        sesqRightAdjoint_one_priv hsep]; rfl }

private lemma sesqRightAdjointEquiv_toLinearMap_priv {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (m : W ≃ₗ[E] W) :
    (sesqRightAdjointEquiv hsep m).toLinearMap = sesqRightAdjoint hsep m.toLinearMap := rfl

/-- Underlying linear map of `DoubledUnitary.sesqRightAdjointEquiv`. -/
@[simp, grind =]
theorem sesqRightAdjointEquiv_toLinearMap {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (m : W ≃ₗ[E] W) :
    (sesqRightAdjointEquiv hsep m).toLinearMap = sesqRightAdjoint hsep m.toLinearMap :=
  sesqRightAdjointEquiv_toLinearMap_priv hsep m

/-- Right adjoint of the identity automorphism. -/
@[simp]
theorem sesqRightAdjointEquiv_one {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) :
    sesqRightAdjointEquiv hsep (1 : W ≃ₗ[E] W) = 1 := by
  ext x
  change sesqRightAdjoint hsep (1 : Module.End E W) x = x
  rw [sesqRightAdjoint_one_priv hsep]; rfl

/-- Anti-multiplicativity of `DoubledUnitary.sesqRightAdjointEquiv`. -/
theorem sesqRightAdjointEquiv_mul {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (m₁ m₂ : W ≃ₗ[E] W) :
    sesqRightAdjointEquiv hsep (m₁ * m₂) =
      sesqRightAdjointEquiv hsep m₂ * sesqRightAdjointEquiv hsep m₁ := by
  ext x
  change sesqRightAdjoint hsep (m₁.toLinearMap * m₂.toLinearMap) x =
    (sesqRightAdjoint hsep m₂.toLinearMap * sesqRightAdjoint hsep m₁.toLinearMap) x
  rw [sesqRightAdjoint_mul_priv hsep]

private lemma apply_sesqRightAdjointEquiv_priv {E W : Type*} [Field E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (m : W ≃ₗ[E] W) (x y : W) :
    B x (sesqRightAdjointEquiv hsep m y) = B (m x) y := by
  change B x ((sesqRightAdjointEquiv hsep m).toLinearMap y) = B (m x) y
  rw [sesqRightAdjointEquiv_toLinearMap, apply_sesqRightAdjoint]
  rfl

private lemma apply_sesqRightAdjointEquiv_left_priv {E W : Type*} [Field E] [StarRing E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W] {B : W →ₗ⋆[E] W →ₗ[E] E}
    (hsep : B.SeparatingRight) {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) (x y : W) :
    B (sesqRightAdjointEquiv hsep m x) y = B x (m y) := by
  rw [apply_eq_star_mul_of_epsilonHermitian hB hε (sesqRightAdjointEquiv hsep m x) y,
    apply_eq_star_mul_of_epsilonHermitian hB hε x (m y),
    apply_sesqRightAdjointEquiv_priv hsep m y x]

/-- For a finite-dimensional right-separating `ε`-Hermitian form `B` (`star ε * ε = 1`),
applying the right sesquilinear adjoint twice recovers `T`. -/
theorem sesqRightAdjoint_sesqRightAdjoint {E W : Type*} [Field E] [StarRing E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {B : W →ₗ⋆[E] W →ₗ[E] E} {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (hsep : B.SeparatingRight) (T : Module.End E W) :
    sesqRightAdjoint hsep (sesqRightAdjoint hsep T) = T := by
  symm
  rw [eq_sesqRightAdjoint_iff hsep]
  intro x y
  have h1 : star (B (sesqRightAdjoint hsep T x) y) = ε * B (T y) x := by
    rw [hB, apply_sesqRightAdjoint hsep]
  have h2 := congrArg star h1
  rw [star_star, star_mul, hB, mul_comm (ε * B x (T y)) (star ε), ← mul_assoc, hε, one_mul] at h2
  exact h2

/-- The `F`-submodule (`F = σ.eqLocusField (RingHom.id E)`) of `B`-skew-adjoint endomorphisms
in `Module.End E W`, matching `skewAdjointEnd B`. -/
@[expose]
def skewAdjointSubmodule {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) :
    Submodule (σ.eqLocusField (RingHom.id E)) (Module.End E W) where
  carrier := {T : Module.End E W | T ∈ skewAdjointEnd B}
  zero_mem' := (skewAdjointEnd B).zero_mem
  add_mem' h₁ h₂ := (skewAdjointEnd B).add_mem h₁ h₂
  smul_mem' c {T} hT := mem_skewAdjointEnd_iff.mpr fun x y ↦ by
    change B ((c : E) • T x) y = -B x ((c : E) • T y)
    have hc : σ (c : E) = (c : E) := c.2
    have h1 := mem_skewAdjointEnd_iff.mp hT x y
    rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hc, h1, map_smul, smul_eq_mul, mul_neg]

/-- Definitional unfolding of `DoubledUnitary.skewAdjointSubmodule`. -/
theorem skewAdjointSubmodule_def {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) :
    (skewAdjointSubmodule B : Set (Module.End E W)) =
      {T : Module.End E W | ∀ x y : W, B (T x) y = -B x (T y)} := rfl

/-- Membership characterization for `PaperLib.DoubledUnitary.skewAdjointSubmodule`. -/
theorem mem_skewAdjointSubmodule_iff {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E} {T : Module.End E W} :
    T ∈ skewAdjointSubmodule B ↔ ∀ x y : W, B (T x) y = -B x (T y) := Iff.rfl

/-- Evaluation law for elements of `PaperLib.DoubledUnitary.skewAdjointSubmodule`. -/
theorem apply_mem_skewAdjointSubmodule {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E} {T : Module.End E W}
    (hT : T ∈ skewAdjointSubmodule B) (x y : W) : B (T x) y = -B x (T y) :=
  hT x y

/-- The underlying additive subgroup of `skewAdjointSubmodule B` is `skewAdjointEnd B`. -/
theorem skewAdjointSubmodule_toAddSubgroup {E W : Type*} [Field E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) :
    (skewAdjointSubmodule B).toAddSubgroup = skewAdjointEnd B := rfl

private lemma mem_skewAdjointSubmodule_iff_sesqRightAdjoint_eq_neg {E W : Type*} [Field E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W] {σ : E →+* E}
    {B : W →ₛₗ[σ] W →ₗ[E] E} (hsep : B.SeparatingRight) {T : Module.End E W} :
    T ∈ skewAdjointSubmodule B ↔ sesqRightAdjoint hsep T = -T := by
  rw [mem_skewAdjointSubmodule_iff, eq_comm, eq_sesqRightAdjoint_iff hsep]
  simp only [LinearMap.neg_apply, map_neg]

/-- For any finite-dimensional `ε`-Hermitian space `(W, B)` over `(E, starRingEnd E)`
(`starRingEnd E ≠ id`, `star ε * ε = 1`, `B` right-separating),
`dim_F (skewAdjointSubmodule B) = (dim_E W)^2` in all characteristics including `2`. -/
theorem finrank_skewAdjointEnd {E W : Type*} [Field E] [StarRing E] [AddCommGroup W] [Module E W]
    [FiniteDimensional E W] (hσne : starRingEnd E ≠ RingHom.id E) {B : W →ₗ⋆[E] W →ₗ[E] E}
    {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (hsep : B.SeparatingRight) :
    Module.finrank ((starRingEnd E).eqLocusField (RingHom.id E)) (skewAdjointSubmodule B) =
      Module.finrank E W ^ 2 := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [RingHom.finrank_eqLocusField_eq_two hσ hσne]; norm_num)
  let P : Module.End E W →ₗ[F] Module.End E W :=
    { toFun := fun T ↦ T - sesqRightAdjoint hsep T
      map_add' := fun T₁ T₂ ↦ by rw [sesqRightAdjoint_add hsep]; abel
      map_smul' := fun c T ↦ by
        change (c : E) • T - sesqRightAdjoint hsep ((c : E) • T) =
          (c : E) • (T - sesqRightAdjoint hsep T)
        have hc : starRingEnd E (c : E) = (c : E) := c.2
        rw [sesqRightAdjoint_smul hsep, hc, smul_sub] }
  have hrange : LinearMap.range P = skewAdjointSubmodule B := by
    apply le_antisymm
    · rintro S ⟨T, rfl⟩
      rw [mem_skewAdjointSubmodule_iff_sesqRightAdjoint_eq_neg hsep]
      have hneg : sesqRightAdjoint hsep (-sesqRightAdjoint hsep T) =
          -(sesqRightAdjoint hsep (sesqRightAdjoint hsep T)) := by
        symm
        rw [eq_sesqRightAdjoint_iff hsep]
        intro x y
        simp only [LinearMap.neg_apply, map_neg, apply_sesqRightAdjoint hsep]
      change sesqRightAdjoint hsep (T - sesqRightAdjoint hsep T) = -(T - sesqRightAdjoint hsep T)
      rw [sub_eq_add_neg, sesqRightAdjoint_add hsep, hneg,
        sesqRightAdjoint_sesqRightAdjoint hB hε hsep T]
      abel
    · intro S hS
      rw [mem_skewAdjointSubmodule_iff_sesqRightAdjoint_eq_neg hsep] at hS
      obtain ⟨t, ht⟩ := exists_add_map_eq_one_of_involutive hσ hσne
      refine ⟨t • S, ?_⟩
      change t • S - sesqRightAdjoint hsep (t • S) = S
      rw [sesqRightAdjoint_smul hsep, hS, smul_neg, sub_neg_eq_add, ← add_smul, ht, one_smul]
  have hker_iff : ∀ T : Module.End E W, T ∈ LinearMap.ker P ↔ sesqRightAdjoint hsep T = T :=
    fun T ↦ by
      rw [LinearMap.mem_ker]
      exact sub_eq_zero.trans eq_comm
  obtain ⟨s₀, hs₀ne, hs₀⟩ := exists_ne_zero_add_map_eq_zero hσ hσne
  have hs₀_map : starRingEnd E s₀ = -s₀ := eq_neg_of_add_eq_zero_right hs₀
  have hsmul_mem : ∀ T : Module.End E W, T ∈ LinearMap.ker P ↔ s₀ • T ∈ skewAdjointSubmodule B :=
    fun T ↦ by
      rw [hker_iff, mem_skewAdjointSubmodule_iff_sesqRightAdjoint_eq_neg hsep,
        sesqRightAdjoint_smul hsep, hs₀_map, neg_smul, neg_inj]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by
        have h' : (-s₀) • sesqRightAdjoint hsep T = (-s₀) • T := by simpa [neg_smul] using h
        exact smul_right_injective (Module.End E W) (neg_ne_zero.mpr hs₀ne) h'⟩
  let φ : LinearMap.ker P ≃ₗ[F] skewAdjointSubmodule B :=
    { toFun := fun T ↦ ⟨s₀ • T.1, (hsmul_mem T.1).mp T.2⟩
      invFun := fun S ↦ ⟨s₀⁻¹ • S.1, (hsmul_mem (s₀⁻¹ • S.1)).mpr (by
        rw [← mul_smul, mul_inv_cancel₀ hs₀ne, one_smul]; exact S.2)⟩
      map_add' := fun T₁ T₂ ↦ Subtype.ext (smul_add s₀ T₁.1 T₂.1)
      map_smul' := fun c T ↦ Subtype.ext <| by
        change s₀ • ((c : E) • T.1) = (c : E) • (s₀ • T.1)
        rw [smul_comm]
      left_inv := fun T ↦ Subtype.ext <| by
        change s₀⁻¹ • (s₀ • T.1) = T.1
        rw [← mul_smul, inv_mul_cancel₀ hs₀ne, one_smul]
      right_inv := fun S ↦ Subtype.ext <| by
        change s₀ • (s₀⁻¹ • S.1) = S.1
        rw [← mul_smul, mul_inv_cancel₀ hs₀ne, one_smul] }
  have hker_dim : Module.finrank F (LinearMap.ker P) = Module.finrank F (skewAdjointSubmodule B) :=
    φ.finrank_eq
  have hrange_dim : Module.finrank F (LinearMap.range P) =
      Module.finrank F (skewAdjointSubmodule B) := by rw [hrange]
  have : FiniteDimensional F (Module.End E W) := Module.Finite.trans E (Module.End E W)
  have hrk := LinearMap.finrank_range_add_finrank_ker P
  rw [hrange_dim, hker_dim, ← two_mul] at hrk
  have hmul : Module.finrank F E * Module.finrank E (Module.End E W) =
      Module.finrank F (Module.End E W) :=
    Module.finrank_mul_finrank F E (Module.End E W)
  rw [RingHom.finrank_eqLocusField_eq_two hσ hσne, Module.finrank_linearMap E E W W, ← sq] at hmul
  have h2 : 2 * Module.finrank F (skewAdjointSubmodule B) = 2 * Module.finrank E W ^ 2 :=
    hrk.trans hmul.symm
  exact Nat.eq_of_mul_eq_mul_left two_pos h2

end SkewAdjointSubmodule

/-! ### 2. Siegel Levi Adjoint Linear Equivalence and Determinant `N_{E/F}(det m)^n` -/

section SiegelLeviDeterminant

private lemma linearMap_det_eq_one_of_sub_id_pow :
    ∀ (k : ℕ) {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (f : Module.End F V), (f - 1) ^ k = 0 → LinearMap.det f = 1
  | 0, F, V, _, _, _, _, f, h0 => by
    have h10 : (1 : Module.End F V) = 0 := by simpa using h0
    have : Subsingleton V := ⟨fun x y ↦ by
      have hx : x = 0 := by
        calc x = (1 : Module.End F V) x := rfl
          _ = (0 : Module.End F V) x := by rw [h10]
          _ = 0 := rfl
      have hy : y = 0 := by
        calc y = (1 : Module.End F V) y := rfl
          _ = (0 : Module.End F V) y := by rw [h10]
          _ = 0 := rfl
      exact hx.trans hy.symm⟩
    rw [Subsingleton.elim f 1, map_one]
  | k + 1, F, V, _, _, _, _, f, hk => by
    let N : Module.End F V := f - 1
    let K : Submodule F V := LinearMap.ker N
    obtain ⟨C, hKC⟩ := Submodule.exists_isCompl K
    let bK := Module.finBasis F K
    let bC := Module.finBasis F C
    let eKC := Submodule.prodEquivOfIsCompl K C hKC
    let b := (bK.prod bC).map eKC
    have hbK (i : Fin (Module.finrank F K)) : b (Sum.inl i) = (bK i : V) := by simp [b, eKC]
    have hbC (j : Fin (Module.finrank F C)) : b (Sum.inr j) = (bC j : V) := by simp [b, eKC]
    let πC : V →ₗ[F] C := (LinearMap.snd F K C).comp eKC.symm.toLinearMap
    let g : Module.End F C := 1 + πC.comp (N.comp C.subtype)
    have hproj_sub (x : V) : x - (C.subtype (πC x)) ∈ K := by
      have hx : eKC (eKC.symm x) = x := eKC.apply_symm_apply x
      have hx' : ((eKC.symm x).1 : V) + ((eKC.symm x).2 : V) = x := hx
      have hdiff : x - (C.subtype (πC x)) = ((eKC.symm x).1 : V) := by
        change x - ((eKC.symm x).2 : V) = ((eKC.symm x).1 : V)
        exact sub_eq_iff_eq_add.mpr hx'.symm
      rw [hdiff]
      exact (eKC.symm x).1.2
    have hN_proj (x : V) : N (C.subtype (πC x)) = N x := by
      have h0 : N (x - C.subtype (πC x)) = 0 := LinearMap.mem_ker.mp (hproj_sub x)
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    have hg1 : g - 1 = πC.comp (N.comp C.subtype) := add_sub_cancel_left 1 _
    have hpow : ∀ m (c : C), N (C.subtype (((g - 1) ^ m) c)) = (N ^ (m + 1)) (c : V) := by
      intro m
      induction m with
      | zero => intro c; simp [pow_one]
      | succ m ihm =>
        intro c
        have h1 : N (C.subtype ((g - 1) (((g - 1) ^ m) c))) =
            N (N (C.subtype (((g - 1) ^ m) c))) :=
          (congrArg (fun φ : Module.End F C ↦ N (C.subtype (φ (((g - 1) ^ m) c)))) hg1).trans
            (hN_proj (N (C.subtype (((g - 1) ^ m) c))))
        calc N (C.subtype (((g - 1) ^ (m + 1)) c))
            = N (C.subtype ((g - 1) (((g - 1) ^ m) c))) := by
              rw [pow_succ', mul_apply_eq_comp]
          _ = N (N (C.subtype (((g - 1) ^ m) c))) := h1
          _ = N ((N ^ (m + 1)) (c : V)) := by rw [ihm c]
          _ = (N ^ (m + 2)) (c : V) := by
              conv_rhs => rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ', mul_apply_eq_comp]
    have hgk : (g - 1) ^ k = 0 := by
      ext c
      change (((g - 1) ^ k) c : V) = 0
      have h0 : N (C.subtype (((g - 1) ^ k) c)) = 0 := by
        rw [hpow k c]
        rw [show N ^ (k + 1) = (f - 1) ^ (k + 1) from rfl, hk]
        rfl
      have hbot : (((g - 1) ^ k) c : V) ∈ K ⊓ C := ⟨LinearMap.mem_ker.mpr h0, (((g - 1) ^ k) c).2⟩
      rw [hKC.inf_eq_bot, Submodule.mem_bot] at hbot
      exact hbot
    have hdet_g : LinearMap.det g = 1 := linearMap_det_eq_one_of_sub_id_pow k g hgk
    let M := LinearMap.toMatrix b b f
    let Mg := LinearMap.toMatrix bC bC g
    have hf_eq : ∀ x : V, f x = N x + x := fun x ↦ by simp [N]
    have hM_inl (x : Fin (Module.finrank F K) ⊕ Fin (Module.finrank F C))
        (i : Fin (Module.finrank F K)) :
        M x (Sum.inl i) = if x = Sum.inl i then 1 else 0 := by
      have hfK : f (b (Sum.inl i)) = b (Sum.inl i) := by
        rw [hbK, hf_eq]
        have h0 : N (bK i : V) = 0 := LinearMap.mem_ker.mp (bK i).2
        rw [h0, zero_add]
      dsimp only [M]
      rw [LinearMap.toMatrix_apply, hfK, b.repr_self, Finsupp.single_apply]
      by_cases hxi : x = Sum.inl i <;> simp [hxi, eq_comm]
    have hM_inr (j' j : Fin (Module.finrank F C)) :
        M (Sum.inr j') (Sum.inr j) = Mg j' j := by
      have hdecomp : f (b (Sum.inr j)) =
          ((eKC.symm (N (b (Sum.inr j)))).1 : V) + (g (bC j) : V) := by
        have hx := eKC.apply_symm_apply (N (b (Sum.inr j)))
        change ((eKC.symm (N (b (Sum.inr j)))).1 : V) +
            (πC (N (b (Sum.inr j))) : V) = N (b (Sum.inr j)) at hx
        rw [hf_eq, hbC]
        rw [hbC] at hx
        have hg_val : (g (bC j) : V) = (bC j : V) + (πC (N (bC j)) : V) := rfl
        rw [hg_val, add_left_comm, hx, add_comm]
      dsimp only [M, Mg]
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hdecomp, map_add, Finsupp.coe_add,
        Pi.add_apply]
      let k₀ : K := (eKC.symm (N (b (Sum.inr j)))).1
      have hk₀_repr : b.repr (k₀ : V) (Sum.inr j') = 0 := by
        have hk_eq : (k₀ : V) = ∑ i, bK.repr k₀ i • b (Sum.inl i) :=
          (congrArg Subtype.val (bK.sum_repr k₀).symm).trans (by
            rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hbK]; rfl)
        rw [hk_eq, map_sum]
        simp [b.repr_self]
      have hg_repr : b.repr (g (bC j) : V) (Sum.inr j') = bC.repr (g (bC j)) j' := by
        have hg_eq : (g (bC j) : V) = ∑ i, bC.repr (g (bC j)) i • b (Sum.inr i) :=
          (congrArg Subtype.val (bC.sum_repr (g (bC j))).symm).trans (by
            rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hbC]; rfl)
        rw [hg_eq, map_sum]
        simp [b.repr_self, Finsupp.single_apply]
      rw [hk₀_repr, zero_add, hg_repr]
    have hblocks : M = Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank F K)) _ F)
        (Matrix.of fun k j ↦ M (Sum.inl k) (Sum.inr j)) 0 Mg := by
      ext x y
      rcases x with i | j' <;> rcases y with i' | j
      · rw [hM_inl, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]; simp
      · simp
      · rw [hM_inl, Matrix.fromBlocks_apply₂₁]; simp
      · rw [hM_inr, Matrix.fromBlocks_apply₂₂]
    rw [← LinearMap.det_toMatrix b f]
    change M.det = 1
    rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      LinearMap.det_toMatrix bC g, hdet_g]

private lemma linearMap_det_prodMap {F V₁ V₂ : Type*} [Field F] [AddCommGroup V₁] [Module F V₁]
    [FiniteDimensional F V₁] [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    (f₁ : Module.End F V₁) (f₂ : Module.End F V₂) :
    LinearMap.det (f₁.prodMap f₂) = LinearMap.det f₁ * LinearMap.det f₂ := by
  let b₁ := Module.finBasis F V₁
  let b₂ := Module.finBasis F V₂
  let b := b₁.prod b₂
  have hblocks : LinearMap.toMatrix b b (f₁.prodMap f₂) =
      Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ f₁) 0 0 (LinearMap.toMatrix b₂ b₂ f₂) := by
    ext x y
    rcases x with i | j <;> rcases y with i' | j' <;>
      simp [b, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]
  rw [← LinearMap.det_toMatrix b (f₁.prodMap f₂), hblocks, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

/-- The `F`-linear automorphism of `skewAdjointSubmodule B` induced by `m : W ≃ₗ[E] W` via
`T ↦ m * T * m†`. -/
noncomputable def siegelLeviActionLinearEquiv {E W : Type*} [Field E] [StarRing E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W] {B : W →ₗ⋆[E] W →ₗ[E] E}
    (hsep : B.SeparatingRight) {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) :
    skewAdjointSubmodule B ≃ₗ[(starRingEnd E).eqLocusField (RingHom.id E)]
      skewAdjointSubmodule B :=
  have hconj : ∀ (n : W ≃ₗ[E] W) {T : Module.End E W}, T ∈ skewAdjointSubmodule B →
      n.toLinearMap * T * (sesqRightAdjointEquiv hsep n).toLinearMap ∈
        skewAdjointSubmodule B := by
    intro n T hT
    rw [mem_skewAdjointSubmodule_iff] at hT ⊢
    intro x y
    calc B ((n.toLinearMap * T * (sesqRightAdjointEquiv hsep n).toLinearMap) x) y
        = B (T (sesqRightAdjointEquiv hsep n x)) (sesqRightAdjointEquiv hsep n y) :=
          (apply_sesqRightAdjointEquiv_priv hsep n _ y).symm
      _ = -B (sesqRightAdjointEquiv hsep n x) (T (sesqRightAdjointEquiv hsep n y)) := hT _ _
      _ = -B x ((n.toLinearMap * T * (sesqRightAdjointEquiv hsep n).toLinearMap) y) := by
          rw [apply_sesqRightAdjointEquiv_left_priv hsep hB hε n]; rfl
  { toFun := fun T ↦ ⟨m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m).toLinearMap,
      hconj m T.2⟩
    invFun := fun T ↦ ⟨m⁻¹.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap,
      hconj m⁻¹ T.2⟩
    map_add' := fun T₁ T₂ ↦ Subtype.ext <| by
      change m.toLinearMap * (T₁.1 + T₂.1) * (sesqRightAdjointEquiv hsep m).toLinearMap =
        m.toLinearMap * T₁.1 * (sesqRightAdjointEquiv hsep m).toLinearMap +
        m.toLinearMap * T₂.1 * (sesqRightAdjointEquiv hsep m).toLinearMap
      rw [mul_add, add_mul]
    map_smul' := fun c T ↦ Subtype.ext <| by
      change m.toLinearMap * ((c : E) • T.1) * (sesqRightAdjointEquiv hsep m).toLinearMap =
        (c : E) • (m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m).toLinearMap)
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    left_inv := fun T ↦ Subtype.ext <| by
      change m⁻¹.toLinearMap * (m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m).toLinearMap) *
          (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap = T.1
      have hL : m⁻¹.toLinearMap * m.toLinearMap = 1 :=
        LinearMap.ext fun y ↦ m.symm_apply_apply y
      have hR : (sesqRightAdjointEquiv hsep m).toLinearMap *
          (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap = 1 := by
        rw [← LinearEquiv.coe_toLinearMap_mul, ← sesqRightAdjointEquiv_mul, inv_mul_cancel,
          sesqRightAdjointEquiv_one]
        rfl
      calc m⁻¹.toLinearMap * (m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m).toLinearMap) *
            (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap
          = (m⁻¹.toLinearMap * m.toLinearMap) * T.1 *
              ((sesqRightAdjointEquiv hsep m).toLinearMap *
                (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap) := by simp only [mul_assoc]
        _ = T.1 := by rw [hL, hR, one_mul, mul_one]
    right_inv := fun T ↦ Subtype.ext <| by
      change m.toLinearMap *
            (m⁻¹.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap) *
          (sesqRightAdjointEquiv hsep m).toLinearMap = T.1
      have hL : m.toLinearMap * m⁻¹.toLinearMap = 1 :=
        LinearMap.ext fun y ↦ m.apply_symm_apply y
      have hR : (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap *
          (sesqRightAdjointEquiv hsep m).toLinearMap = 1 := by
        rw [← LinearEquiv.coe_toLinearMap_mul, ← sesqRightAdjointEquiv_mul, mul_inv_cancel,
          sesqRightAdjointEquiv_one]
        rfl
      calc m.toLinearMap *
            (m⁻¹.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m⁻¹).toLinearMap) *
            (sesqRightAdjointEquiv hsep m).toLinearMap
          = (m.toLinearMap * m⁻¹.toLinearMap) * T.1 *
              ((sesqRightAdjointEquiv hsep m⁻¹).toLinearMap *
                (sesqRightAdjointEquiv hsep m).toLinearMap) := by simp only [mul_assoc]
        _ = T.1 := by rw [hL, hR, one_mul, mul_one] }

private lemma siegelLeviActionLinearEquiv_apply_priv {E W : Type*} [Field E] [StarRing E]
    [AddCommGroup W] [Module E W] [FiniteDimensional E W] {B : W →ₗ⋆[E] W →ₗ[E] E}
    (hsep : B.SeparatingRight) {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) (T : skewAdjointSubmodule B) :
    (siegelLeviActionLinearEquiv hsep hB hε m T : Module.End E W) =
      m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m).toLinearMap := rfl

/-- Evaluation of `DoubledUnitary.siegelLeviActionLinearEquiv`. -/
@[simp, grind =]
theorem siegelLeviActionLinearEquiv_apply {E W : Type*} [Field E] [StarRing E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {B : W →ₗ⋆[E] W →ₗ[E] E}
    (hsep : B.SeparatingRight) {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) (T : skewAdjointSubmodule B) :
    (siegelLeviActionLinearEquiv hsep hB hε m T : Module.End E W) =
      m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m).toLinearMap :=
  siegelLeviActionLinearEquiv_apply_priv hsep hB hε m T

/-- Multiplicativity of `DoubledUnitary.siegelLeviActionLinearEquiv`. -/
@[simp]
theorem siegelLeviActionLinearEquiv_mul {E W : Type*} [Field E] [StarRing E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] {B : W →ₗ⋆[E] W →ₗ[E] E}
    (hsep : B.SeparatingRight) {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m₁ m₂ : W ≃ₗ[E] W) :
    siegelLeviActionLinearEquiv hsep hB hε (m₁ * m₂) =
      siegelLeviActionLinearEquiv hsep hB hε m₁ * siegelLeviActionLinearEquiv hsep hB hε m₂ := by
  apply LinearEquiv.ext
  intro T
  apply Subtype.ext
  change (m₁ * m₂).toLinearMap * T.1 * (sesqRightAdjointEquiv hsep (m₁ * m₂)).toLinearMap =
    m₁.toLinearMap * (m₂.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m₂).toLinearMap) *
      (sesqRightAdjointEquiv hsep m₁).toLinearMap
  rw [LinearEquiv.coe_toLinearMap_mul, sesqRightAdjointEquiv_mul, LinearEquiv.coe_toLinearMap_mul]
  simp only [mul_assoc]

private def skewHermSubmodule (E : Type*) [Field E] [StarRing E] (n : ℕ) :
    Submodule ((starRingEnd E).eqLocusField (RingHom.id E)) (Matrix (Fin n) (Fin n) E) where
  carrier := {S : Matrix (Fin n) (Fin n) E | Sᴴ = -S}
  zero_mem' := by simp
  add_mem' {S₁ S₂} h₁ h₂ := by
    change (S₁ + S₂)ᴴ = -(S₁ + S₂)
    rw [Matrix.conjTranspose_add, h₁, h₂]; abel
  smul_mem' c {S} hS := by
    change ((c : E) • S)ᴴ = -((c : E) • S)
    have hc : star (c : E) = (c : E) := c.2
    rw [Matrix.conjTranspose_smul, hc, hS, smul_neg]

private lemma mem_skewHermSubmodule_iff {E : Type*} [Field E] [StarRing E] {n : ℕ}
    {S : Matrix (Fin n) (Fin n) E} :
    S ∈ skewHermSubmodule E n ↔ Sᴴ = -S := Iff.rfl

private def skewHermCongrHom (E : Type*) [Field E] [StarRing E] (n : ℕ) :
    Matrix (Fin n) (Fin n) E →*
      Module.End ((starRingEnd E).eqLocusField (RingHom.id E)) (skewHermSubmodule E n) where
  toFun P :=
    { toFun := fun S ↦ ⟨P * S.1 * Pᴴ, by
        rw [mem_skewHermSubmodule_iff, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, S.2,
          Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
      map_add' := fun S₁ S₂ ↦ Subtype.ext (by
        change P * (S₁.1 + S₂.1) * Pᴴ = P * S₁.1 * Pᴴ + P * S₂.1 * Pᴴ
        rw [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c S ↦ Subtype.ext (by
        change P * ((c : E) • S.1) * Pᴴ = (c : E) • (P * S.1 * Pᴴ)
        rw [Matrix.mul_smul, Matrix.smul_mul]) }
  map_one' := by ext S i j; simp
  map_mul' P Q := by
    ext S i j
    change ((P * Q) * S.1 * (P * Q)ᴴ) i j = (P * (Q * S.1 * Qᴴ) * Pᴴ) i j
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

private lemma matrix_single_mul_single {n E : Type*} [Fintype n] [DecidableEq n]
    [NonUnitalSemiring E] (i j k l : n) (a b : E) :
    Matrix.single i j a * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.single_apply]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j (fun t _ ht ↦ by simp [ht.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Matrix.single_apply]
    split_ifs <;> simp_all
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    by_cases ht1 : j = t <;> by_cases ht2 : t = k
    · exact False.elim (hjk (ht1.trans ht2))
    · simp [Ne.symm ht2]
    · simp [ht1]
    · simp [ht1]

private lemma conjTranspose_single {n E : Type*} [DecidableEq n] [NonUnitalNonAssocSemiring E]
    [StarAddMonoid E] (i j : n) (c : E) :
    (Matrix.single i j c)ᴴ = Matrix.single j i (star c) := by
  ext a b
  simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
  by_cases ha : j = a <;> by_cases hb : i = b <;> simp [ha, hb]

private lemma skewHermCongrHom_apply_priv {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) E) (S : skewHermSubmodule E n) :
    (skewHermCongrHom E n P S).1 = P * S.1 * Pᴴ := rfl

private lemma det_skewHermCongrHom_transvection {E : Type*} [Field E] [StarRing E]
    (hσne : starRingEnd E ≠ RingHom.id E) {n : ℕ}
    (t : Matrix.TransvectionStruct (Fin n) E) :
    LinearMap.det (skewHermCongrHom E n t.toMatrix) = 1 := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [RingHom.finrank_eqLocusField_eq_two hσ hσne]; norm_num)
  have : FiniteDimensional F (Matrix (Fin n) (Fin n) E) :=
    Module.Finite.trans E (Matrix (Fin n) (Fin n) E)
  let N : Matrix (Fin n) (Fin n) E := Matrix.single t.i t.j t.c
  let Nstar : Matrix (Fin n) (Fin n) E := Nᴴ
  have hN2 : N * N = 0 := by
    rw [matrix_single_mul_single, ite_eq_right_iff.mpr fun h ↦ absurd h t.hij.symm]
  have hNs2 : Nstar * Nstar = 0 := by
    simp only [Nstar, N, conjTranspose_single, matrix_single_mul_single,
      ite_eq_right_iff.mpr fun h ↦ absurd h t.hij]
  have hN2_left : ∀ M : Matrix (Fin n) (Fin n) E, N * (N * M) = 0 := fun M ↦ by
    rw [← Matrix.mul_assoc, hN2, Matrix.zero_mul]
  let L : Module.End F (skewHermSubmodule E n) := skewHermCongrHom E n t.toMatrix - 1
  have hL_apply : ∀ S : skewHermSubmodule E n,
      (L S).1 = N * S.1 + S.1 * Nstar + N * S.1 * Nstar := fun S ↦ by
    have ht : t.toMatrix = 1 + N := rfl
    change ((skewHermCongrHom E n t.toMatrix - 1) S).1 = _
    rw [LinearMap.sub_apply, show (1 : Module.End F (skewHermSubmodule E n)) S = S from rfl,
      Submodule.coe_sub, skewHermCongrHom_apply_priv, ht, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    change (S.1 + N * S.1 + (S.1 * Nstar + N * S.1 * Nstar)) - S.1 = _
    abel
  have hL2 : ∀ S : skewHermSubmodule E n,
      (L (L S)).1 = N * S.1 * Nstar + N * S.1 * Nstar := fun S ↦ by
    rw [hL_apply, hL_apply]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hN2_left, hNs2,
      Matrix.mul_zero, zero_add, add_zero]
  have hL3 : L ^ 3 = 0 := by
    ext S i j
    rw [pow_three, show (L * (L * L)) S = L (L (L S)) from rfl]
    change (L (L (L S))).1 i j = 0
    rw [hL_apply, hL2]
    have h1 : N * (N * S.1 * Nstar + N * S.1 * Nstar) = 0 := by
      simp only [Matrix.mul_add, ← Matrix.mul_assoc, hN2, Matrix.zero_mul, add_zero]
    have h2 : (N * S.1 * Nstar + N * S.1 * Nstar) * Nstar = 0 := by
      simp only [Matrix.add_mul, Matrix.mul_assoc, hNs2, Matrix.mul_zero, add_zero]
    have h3 : N * (N * S.1 * Nstar + N * S.1 * Nstar) * Nstar = 0 := by
      rw [h1, Matrix.zero_mul]
    rw [h3, h1, h2, add_zero, add_zero, Matrix.zero_apply]
  exact linearMap_det_eq_one_of_sub_id_pow 3 (skewHermCongrHom E n t.toMatrix) hL3

private lemma prod_lt_mul_diag_eq_pow {R : Type*} [CommMonoid R] (n : ℕ) (f : Fin n → R) :
    (∏ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 * f p.1.2) * (∏ i : Fin n, f i) =
      (∏ i : Fin n, f i) ^ n := by
  let S_lt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)
  let S_eq := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2)
  have hlt_eq : (∏ p : {p : Fin n × Fin n // p.1 < p.2}, f p.1.1 * f p.1.2) =
      (∏ p ∈ S_lt, f p.1) * (∏ p ∈ S_lt, f p.2) := by
    rw [← Finset.prod_mul_distrib]
    exact (Finset.prod_subtype S_lt (fun _ ↦ by simp [S_lt]) (fun p ↦ f p.1 * f p.2)).symm
  have hgt_eq : (∏ p ∈ S_lt, f p.2) = (∏ p ∈ S_gt, f p.1) := by
    refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), by simp [S_lt, hq], rfl⟩
  have heq_eq : (∏ i : Fin n, f i) = ∏ p ∈ S_eq, f p.1 := by
    refine Finset.prod_bij (fun i _ ↦ (i, i)) (fun i _ ↦ by simp [S_eq])
      (fun _ _ _ _ h ↦ congrArg Prod.fst h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨q.1, Finset.mem_univ _, Prod.ext rfl hq⟩
  have hpart1 : S_lt ∪ S_gt = Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) := by
    ext p; simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hdisj1 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hpart2 : (S_lt ∪ S_gt) ∪ S_eq = Finset.univ := by
    rw [hpart1]; ext p; simp only [S_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [hpart1, Finset.disjoint_left]; intro p hp1 hp2
    simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2; exact hp1 hp2
  rw [hlt_eq, hgt_eq, ← Finset.prod_union hdisj1]
  conv_lhs => rw [heq_eq]
  rw [← Finset.prod_union hdisj2, hpart2, Fintype.prod_prod_type]
  dsimp only
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_pow]

private def kSkewSubmodule (E : Type*) [Field E] [StarRing E] :
    Submodule ((starRingEnd E).eqLocusField (RingHom.id E)) E where
  carrier := {x : E | x + star x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a + star a = 0 at ha
    change b + star b = 0 at hb
    change (a + b) + star (a + b) = 0
    rw [star_add]
    linear_combination ha + hb
  smul_mem' c {a} ha := by
    change (c : E) * a + star ((c : E) * a) = 0
    have hc : star (c : E) = (c : E) := c.2
    rw [star_mul, mul_comm (star a), hc, ← mul_add, ha, mul_zero]

private noncomputable def kSkewEquivField {E : Type*} [Field E] [StarRing E]
    (hσne : starRingEnd E ≠ RingHom.id E) :
    kSkewSubmodule E ≃ₗ[(starRingEnd E).eqLocusField (RingHom.id E)]
      ((starRingEnd E).eqLocusField (RingHom.id E)) :=
  let hσ : Function.Involutive (starRingEnd E) := star_involutive
  let s₀ : E := (exists_ne_zero_add_map_eq_zero hσ hσne).choose
  have hs₀ne : s₀ ≠ 0 := (exists_ne_zero_add_map_eq_zero hσ hσne).choose_spec.1
  have hs₀ : s₀ + starRingEnd E s₀ = 0 := (exists_ne_zero_add_map_eq_zero hσ hσne).choose_spec.2
  have hs₀_map : star s₀ = -s₀ := eq_neg_of_add_eq_zero_right hs₀
  { toFun := fun a ↦ ⟨a.1 * s₀⁻¹, by
      rw [RingHom.mem_eqLocusField, RingHom.id_apply, starRingEnd_apply, star_mul, mul_comm,
        star_inv₀, hs₀_map, eq_neg_of_add_eq_zero_right a.2, inv_neg, neg_mul, mul_neg, neg_neg]⟩
    invFun := fun c ↦ ⟨(c : E) * s₀, by
      have hc : star (c : E) = (c : E) := c.2
      change (c : E) * s₀ + star ((c : E) * s₀) = 0
      rw [star_mul, mul_comm, hc, hs₀_map]; ring⟩
    map_add' := fun a b ↦ Subtype.ext (by
      change (a.1 + b.1) * s₀⁻¹ = a.1 * s₀⁻¹ + b.1 * s₀⁻¹; ring)
    map_smul' := fun c a ↦ Subtype.ext (by
      change ((c : E) * a.1) * s₀⁻¹ = (c : E) * (a.1 * s₀⁻¹); ring)
    left_inv := fun a ↦ Subtype.ext (by
      change (a.1 * s₀⁻¹) * s₀ = a.1
      rw [mul_assoc, inv_mul_cancel₀ hs₀ne, mul_one])
    right_inv := fun c ↦ Subtype.ext (by
      change ((c : E) * s₀) * s₀⁻¹ = c
      rw [mul_assoc, mul_inv_cancel₀ hs₀ne, mul_one]) }

private def skewHermDiagDecomp (E : Type*) [Field E] [StarRing E] (n : ℕ) :
    skewHermSubmodule E n ≃ₗ[(starRingEnd E).eqLocusField (RingHom.id E)]
      (Fin n → kSkewSubmodule E) × ({p : Fin n × Fin n // p.1 < p.2} → E) where
  toFun := fun S ↦ (fun i ↦ ⟨S.1 i i, by
      have hii : star (S.1 i i) = -(S.1 i i) := congrFun (congrFun S.2 i) i
      change S.1 i i + star (S.1 i i) = 0; linear_combination hii⟩, fun p ↦ S.1 p.1.1 p.1.2)
  invFun := fun p ↦ ⟨Matrix.of fun i j ↦
      if hlt : i < j then p.2 ⟨(i, j), hlt⟩
      else if hgt : j < i then -star (p.2 ⟨(j, i), hgt⟩)
      else (p.1 i).1, by
    rw [mem_skewHermSubmodule_iff]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hnot1 : ¬ j < i := not_lt.mpr hij.le
      simp only [hij, ↓reduceDIte, hnot1, star_neg, star_star]
    · have hnot : ¬ i < i := lt_irrefl i
      simp only [hnot, ↓reduceDIte]
      exact eq_neg_of_add_eq_zero_right (p.1 i).2
    · have hnot1 : ¬ i < j := not_lt.mpr hji.le
      simp only [hnot1, ↓reduceDIte, hji, neg_neg]⟩
  map_add' := fun _ _ ↦ Prod.ext (funext fun _ ↦ Subtype.ext rfl) rfl
  map_smul' := fun _ _ ↦ Prod.ext (funext fun _ ↦ Subtype.ext rfl) rfl
  left_inv := fun S ↦ Subtype.ext <| by
    ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij, ↓reduceDIte]
    · simp only [lt_irrefl, ↓reduceDIte]
    · have hnot : ¬ i < j := not_lt.mpr hji.le
      have hS : star (S.1 j i) = -(S.1 i j) := congrFun (congrFun S.2 i) j
      simp only [hnot, ↓reduceDIte, hji, hS, neg_neg]
  right_inv := fun p ↦ Prod.ext
    (funext fun i ↦ Subtype.ext <| by simp only [Matrix.of_apply, lt_irrefl, ↓reduceDIte])
    (funext fun ⟨⟨i, j⟩, hij⟩ ↦ by simp only [Matrix.of_apply, hij, ↓reduceDIte])

private def skewHermDiagMap {E : Type*} [Field E] [StarRing E] {n : ℕ} (D : Fin n → E) :
    Module.End ((starRingEnd E).eqLocusField (RingHom.id E)) (Fin n → kSkewSubmodule E) where
  toFun := fun d i ↦ ((starRingEnd E).relNorm star_involutive (D i)) • d i
  map_add' := fun _ _ ↦ funext fun _ ↦ smul_add _ _ _
  map_smul' := fun _ _ ↦ funext fun _ ↦ by
    dsimp only [RingHom.id_apply, Pi.smul_apply]
    exact smul_comm _ _ _

private def skewHermOffMap {E : Type*} [Field E] [StarRing E] {n : ℕ} (D : Fin n → E) :
    Module.End ((starRingEnd E).eqLocusField (RingHom.id E))
      ({p : Fin n × Fin n // p.1 < p.2} → E) where
  toFun := fun u p ↦ (D p.1.1 * star (D p.1.2)) • u p
  map_add' := fun _ _ ↦ funext fun _ ↦ smul_add _ _ _
  map_smul' := fun c u ↦ funext fun p ↦ by
    change (D p.1.1 * star (D p.1.2)) * ((c : E) * u p) =
      (c : E) * ((D p.1.1 * star (D p.1.2)) * u p)
    ring

private lemma det_skewHermDiagMap {E : Type*} [Field E] [StarRing E]
    (hσne : starRingEnd E ≠ RingHom.id E) (n : ℕ) (D : Fin n → E) :
    LinearMap.det (skewHermDiagMap D) =
      ∏ i : Fin n, Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E)) (D i) := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  let eK := kSkewEquivField hσne
  let eDiag : (Fin n → kSkewSubmodule E) ≃ₗ[F] (Fin n → F) := LinearEquiv.piCongrRight fun _ ↦ eK
  have : FiniteDimensional F (Fin n → kSkewSubmodule E) := Module.Finite.equiv eDiag.symm
  have hc := LinearMap.det_conj (skewHermDiagMap D) eDiag
  rw [← hc]
  have hmat : LinearMap.toMatrix (Pi.basisFun F (Fin n)) (Pi.basisFun F (Fin n))
      (eDiag.toLinearMap.comp ((skewHermDiagMap D).comp eDiag.symm.toLinearMap)) =
      Matrix.diagonal (fun i ↦ (starRingEnd E).relNorm hσ (D i)) := by
    apply Matrix.ext
    intro i j
    simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Pi.basisFun_repr, Matrix.diagonal_apply]
    have he : eDiag.symm (Pi.single j 1) = Pi.single j (eK.symm 1) := by
      ext k
      dsimp only [eDiag]
      rw [LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply]
      by_cases hk : k = j
      · subst hk; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero]
    change (eDiag (skewHermDiagMap D (eDiag.symm (Pi.single j (1 : F))))) i = _
    rw [he]
    dsimp only [eDiag, skewHermDiagMap, LinearEquiv.piCongrRight_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, eK.map_smul, eK.apply_symm_apply, smul_eq_mul, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [Pi.single_eq_of_ne hij, smul_zero, map_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  rw [← LinearMap.det_toMatrix (Pi.basisFun F (Fin n)), hmat, Matrix.det_diagonal]
  exact Finset.prod_congr rfl fun i _ ↦ RingHom.relNorm_eq_algebraNorm hσ hσne (D i)

private lemma det_skewHermOffMap {E : Type*} [Field E] [StarRing E]
    (hσne : starRingEnd E ≠ RingHom.id E) (n : ℕ) (D : Fin n → E) :
    LinearMap.det (skewHermOffMap D) =
      ∏ p : {p : Fin n × Fin n // p.1 < p.2},
        Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E)) (D p.1.1) *
          Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E)) (D p.1.2) := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [RingHom.finrank_eqLocusField_eq_two hσ hσne]; norm_num)
  let Off := {p : Fin n × Fin n // p.1 < p.2} → E
  let bE := Module.finBasis F E
  let ι := Fin (Module.finrank F E) × {p : Fin n × Fin n // p.1 < p.2}
  let eι : (Σ _ : {p : Fin n × Fin n // p.1 < p.2}, Fin (Module.finrank F E)) ≃ ι :=
    (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  let bOff : Module.Basis ι F Off := (Pi.basis fun _ ↦ bE).reindex eι
  have hbOff_apply (j : Fin (Module.finrank F E)) (q : {p : Fin n × Fin n // p.1 < p.2}) :
      bOff (j, q) = Pi.single q (bE j) := by
    have heι : eι.symm (j, q) = ⟨q, j⟩ := rfl
    rw [Module.Basis.reindex_apply, heι, Pi.basis_apply]
  have hbOff_repr (u : Off) (i : Fin (Module.finrank F E))
      (p : {p : Fin n × Fin n // p.1 < p.2}) :
      bOff.repr u (i, p) = bE.repr (u p) i := by
    have heι : eι.symm (i, p) = ⟨p, i⟩ := rfl
    rw [Module.Basis.repr_reindex_apply, heι, Pi.basis_repr]
  have hmat : LinearMap.toMatrix bOff bOff (skewHermOffMap D) =
      Matrix.blockDiagonal (fun p ↦ Algebra.leftMulMatrix bE (D p.1.1 * star (D p.1.2))) := by
    apply Matrix.ext
    rintro ⟨i, p⟩ ⟨j, q⟩
    rw [LinearMap.toMatrix_apply, hbOff_apply, hbOff_repr]
    change bE.repr ((D p.1.1 * star (D p.1.2)) • (Pi.single q (bE j) : Off) p) i =
      Matrix.blockDiagonal (fun p ↦ Algebra.leftMulMatrix bE (D p.1.1 * star (D p.1.2)))
        (i, p) (j, q)
    by_cases hpq : p = q
    · subst hpq
      simp only [Pi.single_eq_same, Matrix.blockDiagonal_apply, ↓reduceIte,
        Algebra.leftMulMatrix_apply, smul_eq_mul, LinearMap.toMatrix_apply]
      rfl
    · simp only [Pi.single_apply, hpq, ↓reduceIte, smul_zero, map_zero, Finsupp.coe_zero,
        Pi.zero_apply, Matrix.blockDiagonal_apply]
  rw [← LinearMap.det_toMatrix bOff (skewHermOffMap D), hmat, Matrix.det_blockDiagonal]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [← Algebra.norm_eq_matrix_det bE (D p.1.1 * star (D p.1.2)), map_mul, ← starRingEnd_apply,
    ← RingHom.relNorm_eq_algebraNorm hσ hσne (starRingEnd E (D p.1.2)), RingHom.relNorm_map,
    RingHom.relNorm_eq_algebraNorm hσ hσne (D p.1.2)]

private lemma det_skewHermCongrHom_diagonal {E : Type*} [Field E] [StarRing E]
    (hσne : starRingEnd E ≠ RingHom.id E) (n : ℕ) (D : Fin n → E) :
    LinearMap.det (skewHermCongrHom E n (Matrix.diagonal D)) =
      Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E)) (Matrix.diagonal D).det ^ n := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [RingHom.finrank_eqLocusField_eq_two hσ hσne]; norm_num)
  have : FiniteDimensional F (Fin n → kSkewSubmodule E) :=
    Module.Finite.equiv (LinearEquiv.piCongrRight fun _ ↦ kSkewEquivField hσne).symm
  have : FiniteDimensional F ({p : Fin n × Fin n // p.1 < p.2} → E) := Module.Finite.pi
  let decomp := skewHermDiagDecomp E n
  have hconj : (decomp.toLinearMap.comp ((skewHermCongrHom E n (Matrix.diagonal D)).comp
      decomp.symm.toLinearMap)) = (skewHermDiagMap D).prodMap (skewHermOffMap D) := by
    apply LinearMap.ext
    intro p
    refine Prod.ext (funext fun i ↦ Subtype.ext ?_) (funext fun q ↦ ?_)
    · have hlhs : ((decomp ((skewHermCongrHom E n (Matrix.diagonal D)) (decomp.symm p))).1 i).1 =
          (Matrix.diagonal D * (decomp.symm p).1 * (Matrix.diagonal D)ᴴ) i i := rfl
      have hrhs : (((skewHermDiagMap D).prodMap (skewHermOffMap D) p).1 i).1 =
          (D i * starRingEnd E (D i)) * (p.1 i).1 := by
        simp only [LinearMap.prodMap_apply, skewHermDiagMap, LinearMap.coe_mk, AddHom.coe_mk,
          SetLike.val_smul, Subfield.smul_def, smul_eq_mul, RingHom.coe_relNorm_apply]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hlhs, hrhs, Matrix.diagonal_conjTranspose]
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, starRingEnd_apply]
      have hself : (decomp.symm p).1 i i = (p.1 i).1 := by
        simp only [decomp, skewHermDiagDecomp, LinearEquiv.coe_symm_mk, Matrix.of_apply, lt_irrefl,
          ↓reduceDIte]
      rw [hself]
      ring
    · have hlhs : ((decomp ((skewHermCongrHom E n (Matrix.diagonal D)) (decomp.symm p))).2 q) =
          (Matrix.diagonal D * (decomp.symm p).1 * (Matrix.diagonal D)ᴴ) q.1.1 q.1.2 := rfl
      have hrhs : ((skewHermDiagMap D).prodMap (skewHermOffMap D) p).2 q =
          (D q.1.1 * star (D q.1.2)) * p.2 q := rfl
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hlhs, hrhs, Matrix.diagonal_conjTranspose]
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply]
      have hq : (decomp.symm p).1 q.1.1 q.1.2 = p.2 q := by
        simp only [decomp, skewHermDiagDecomp, LinearEquiv.coe_symm_mk, Matrix.of_apply, q.2,
          ↓reduceDIte]
      rw [hq]
      ring
  have hc := LinearMap.det_conj (skewHermCongrHom E n (Matrix.diagonal D)) decomp
  rw [← hc]
  change LinearMap.det (decomp.toLinearMap.comp
    ((skewHermCongrHom E n (Matrix.diagonal D)).comp decomp.symm.toLinearMap)) = _
  rw [hconj, linearMap_det_prodMap, det_skewHermDiagMap hσne n D, det_skewHermOffMap hσne n D,
    mul_comm, prod_lt_mul_diag_eq_pow n (fun i ↦ Algebra.norm F (D i)), Matrix.det_diagonal,
    map_prod]

private lemma det_skewHermCongrHom_of_det_ne_zero {E : Type*} [Field E] [StarRing E]
    (hσne : starRingEnd E ≠ RingHom.id E) {n : ℕ}
    (P : Matrix (Fin n) (Fin n) E) (hP : P.det ≠ 0) :
    LinearMap.det (skewHermCongrHom E n P) =
      Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E)) P.det ^ n := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun X ↦ LinearMap.det (skewHermCongrHom E n X) =
      Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E)) X.det ^ n) P hP ?_ ?_ ?_
  · intro D _
    exact det_skewHermCongrHom_diagonal hσne n D
  · intro t
    rw [det_skewHermCongrHom_transvection hσne t, Matrix.TransvectionStruct.det, map_one, one_pow]
  · intro A B _ _ ihA ihB
    rw [map_mul, map_mul LinearMap.det, ihA, ihB, Matrix.det_mul, map_mul, mul_pow]

private lemma isUnit_toMatrix₂ {E W ι : Type*} [Field E] [AddCommGroup W] [Module E W]
    [Fintype ι] [DecidableEq ι] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E}
    (hsep : B.SeparatingRight) (b : Module.Basis ι E W) :
    IsUnit (LinearMap.toMatrix₂ b b B) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v₁ v₂ hv
  rw [← sub_eq_zero]
  have hvsub : LinearMap.toMatrix₂ b b B *ᵥ (v₁ - v₂) = 0 := by
    rw [Matrix.mulVec_sub, hv, sub_self]
  let y : W := b.equivFun.symm (v₁ - v₂)
  have hy_repr : ⇑(b.repr y) = v₁ - v₂ := b.equivFun.apply_symm_apply (v₁ - v₂)
  have hy : y = 0 := hsep y fun x ↦ by
    rw [apply_eq_dotProduct_toMatrix₂_mulVec b b B x y]
    have hrepr : RingHom.id E ∘ b.repr y = v₁ - v₂ := by rw [hy_repr]; rfl
    rw [hrepr, hvsub, dotProduct_zero]
  have h0 : ⇑(b.repr y) = 0 := by rw [hy, map_zero]; rfl
  exact hy_repr.symm.trans h0

private lemma toMatrix₂_mul_toMatrix_eq {E W ι : Type*} [CommRing E] [StarRing E]
    [AddCommGroup W] [Module E W] [Fintype ι] [DecidableEq ι]
    {B : W →ₗ⋆[E] W →ₗ[E] E} {f g : Module.End E W}
    (hfg : ∀ x y : W, B (f x) y = B x (g y)) (b : Module.Basis ι E W) :
    LinearMap.toMatrix₂ b b B * LinearMap.toMatrix b b g =
      (LinearMap.toMatrix b b f)ᴴ * LinearMap.toMatrix₂ b b B := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, LinearMap.toMatrix₂_apply,
    LinearMap.toMatrix_apply]
  have hL : B (b i) (g (b j)) = ∑ k, B (b i) (b k) * b.repr (g (b j)) k := by
    conv_lhs => rw [← b.sum_repr (g (b j))]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  have hR : B (f (b i)) (b j) = ∑ k, star (b.repr (f (b i)) k) * B (b k) (b j) := by
    conv_lhs => rw [← b.sum_repr (f (b i))]
    simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
      starRingEnd_apply]
  rw [← hL, ← hR, hfg (b i) (b j)]

/-- **Exact determinant of the Siegel Levi adjoint action**: for any finite-dimensional
`ε`-Hermitian space `(W, B)` over `(E, starRingEnd E)` (`starRingEnd E ≠ id`,
`star ε * ε = 1`, `B` right-separating) and any `m : W ≃ₗ[E] W`, the `F`-linear determinant of
`T ↦ m * T * m†` on `skewAdjointSubmodule B` equals `N_{E/F}(det_E m) ^ dim_E W`, in all
characteristics. -/
theorem det_siegelLeviActionLinearEquiv {E W : Type*} [Field E] [StarRing E] [AddCommGroup W]
    [Module E W] [FiniteDimensional E W] (hσne : starRingEnd E ≠ RingHom.id E)
    {B : W →ₗ⋆[E] W →ₗ[E] E} (hsep : B.SeparatingRight) {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) :
    (LinearEquiv.det (siegelLeviActionLinearEquiv hsep hB hε m) :
        (starRingEnd E).eqLocusField (RingHom.id E)) =
      Algebra.norm ((starRingEnd E).eqLocusField (RingHom.id E)) (LinearEquiv.det m : E) ^
        Module.finrank E W := by
  let F := (starRingEnd E).eqLocusField (RingHom.id E)
  have hσ : Function.Involutive (starRingEnd E) := star_involutive
  have : FiniteDimensional F E :=
    FiniteDimensional.of_finrank_pos (by rw [RingHom.finrank_eqLocusField_eq_two hσ hσne]; norm_num)
  obtain ⟨s, hs⟩ := exists_unit_isSymm_smul hσ hσne hB hε
  let B' : W →ₗ⋆[E] W →ₗ[E] E := (s : E) • B
  have hB' : B'.IsSymm := hs
  have hB'_herm : ∀ x y : W, star (B' x y) = (1 : E) * B' y x := fun x y ↦ by
    rw [one_mul]; exact hB'.eq x y
  have hnd : B.Nondegenerate :=
    ⟨fun x hx ↦ hsep x fun y ↦ isRefl_of_epsilonHermitian hB hε x y (hx y), hsep⟩
  have hnd' : B'.Nondegenerate := (LinearMap.nondegenerate_smul_unit_iff B s).mpr hnd
  have hsep' : B'.SeparatingRight := hnd'.2
  have hadj_eq : ∀ f : Module.End E W, sesqRightAdjoint hsep' f = sesqRightAdjoint hsep f :=
    fun f ↦ by
      rw [eq_comm, eq_sesqRightAdjoint_iff hsep']
      intro x y
      change (s : E) * B (f x) y = (s : E) * B x (sesqRightAdjoint hsep f y)
      rw [apply_sesqRightAdjoint hsep]
  have hskew_eq : skewAdjointSubmodule B' = skewAdjointSubmodule B := by
    ext T
    rw [mem_skewAdjointSubmodule_iff_sesqRightAdjoint_eq_neg hsep',
      mem_skewAdjointSubmodule_iff_sesqRightAdjoint_eq_neg hsep, hadj_eq T]
  let eSub : skewAdjointSubmodule B ≃ₗ[F] skewAdjointSubmodule B' :=
    LinearEquiv.ofEq _ _ hskew_eq.symm
  have hact_eq : (eSub.toLinearMap.comp
      ((siegelLeviActionLinearEquiv hsep hB hε m).toLinearMap.comp eSub.symm.toLinearMap)) =
      (siegelLeviActionLinearEquiv hsep' hB'_herm (by simp) m).toLinearMap := by
    apply LinearMap.ext
    intro T
    apply Subtype.ext
    change (m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep m).toLinearMap) =
      (m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep' m).toLinearMap)
    have hr : (sesqRightAdjointEquiv hsep' m).toLinearMap =
        (sesqRightAdjointEquiv hsep m).toLinearMap := by
      rw [sesqRightAdjointEquiv_toLinearMap, sesqRightAdjointEquiv_toLinearMap, hadj_eq]
    rw [hr]
  rw [LinearEquiv.coe_det, ← LinearMap.det_conj _ eSub, hact_eq]
  let n := Module.finrank E W
  let b := Module.finBasis E W
  let G : Matrix (Fin n) (Fin n) E := LinearMap.toMatrix₂ b b B'
  let Gu := (isUnit_toMatrix₂ hsep' b).unit
  have hG_eq : G = Gu.val := (IsUnit.unit_spec _).symm
  have hG_symm : Gᴴ = G := by
    ext i j
    simp only [Matrix.conjTranspose_apply, G, LinearMap.toMatrix₂_apply]
    exact hB'.eq (b j) (b i)
  have hGinv_symm : (Gu⁻¹).valᴴ = (Gu⁻¹).val := by
    have hmul : (Gu⁻¹).valᴴ * G = 1 := by
      rw [← hG_symm, ← Matrix.conjTranspose_mul, hG_eq, Units.mul_inv, Matrix.conjTranspose_one]
    calc (Gu⁻¹).valᴴ = ((Gu⁻¹).valᴴ * G) * (Gu⁻¹).val := by
          rw [Matrix.mul_assoc, hG_eq, Units.mul_inv, Matrix.mul_one]
      _ = (Gu⁻¹).val := by rw [hmul, Matrix.one_mul]
  have hskew_mat_iff : ∀ T : Module.End E W, T ∈ skewAdjointSubmodule B' ↔
      (LinearMap.toMatrix b b T * (Gu⁻¹).val)ᴴ =
        -(LinearMap.toMatrix b b T * (Gu⁻¹).val) := fun T ↦ by
    rw [mem_skewAdjointSubmodule_iff]
    constructor
    · intro hT
      have hT' : ∀ x y : W, B' (T x) y = B' x ((-T) y) := fun x y ↦ by
        rw [LinearMap.neg_apply, map_neg, hT x y]
      have hgm := toMatrix₂_mul_toMatrix_eq hT' b
      rw [map_neg] at hgm
      change G * -LinearMap.toMatrix b b T = (LinearMap.toMatrix b b T)ᴴ * G at hgm
      rw [hG_eq] at hgm
      have hneg : -(LinearMap.toMatrix b b T * (Gu⁻¹).val) =
          (Gu⁻¹).val * (LinearMap.toMatrix b b T)ᴴ := by
        calc -(LinearMap.toMatrix b b T * (Gu⁻¹).val)
            = (Gu⁻¹).val * (Gu.val * (-LinearMap.toMatrix b b T)) * (Gu⁻¹).val := by
              rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, Matrix.neg_mul]
          _ = (Gu⁻¹).val * ((LinearMap.toMatrix b b T)ᴴ * Gu.val) * (Gu⁻¹).val := by rw [hgm]
          _ = (Gu⁻¹).val * (LinearMap.toMatrix b b T)ᴴ := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      rw [Matrix.conjTranspose_mul, hGinv_symm, hneg]
    · intro hmat x y
      have hx : x = ∑ i, b.repr x i • b i := (b.sum_repr x).symm
      have hy : y = ∑ j, b.repr y j • b j := (b.sum_repr y).symm
      have hmat' : Gu.val * LinearMap.toMatrix b b (-T) =
          (LinearMap.toMatrix b b T)ᴴ * Gu.val := by
        have h1 := congrArg (fun M ↦ Gu.val * M * Gu.val) hmat
        simp only [Matrix.conjTranspose_mul, hGinv_symm] at h1
        have hl : Gu.val * ((Gu⁻¹).val * (LinearMap.toMatrix b b T)ᴴ) * Gu.val =
            (LinearMap.toMatrix b b T)ᴴ * Gu.val := by
          rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
        have hr : Gu.val * -(LinearMap.toMatrix b b T * (Gu⁻¹).val) * Gu.val =
            Gu.val * LinearMap.toMatrix b b (-T) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
            Units.inv_mul, Matrix.mul_one, map_neg, Matrix.mul_neg]
        exact hr.symm.trans (h1.symm.trans hl)
      have hbas : ∀ i j : Fin n, B' (T (b i)) (b j) = -B' (b i) (T (b j)) := fun i j ↦ by
        have hij := congrFun (congrFun hmat' i) j
        simp only [Matrix.mul_apply, map_neg, Matrix.neg_apply, Matrix.conjTranspose_apply,
          LinearMap.toMatrix_apply, ← hG_eq, G, LinearMap.toMatrix₂_apply] at hij
        have hL : B' (b i) (T (b j)) = ∑ k, b.repr (T (b j)) k * B' (b i) (b k) := by
          conv_lhs => rw [← b.sum_repr (T (b j))]
          simp only [map_sum, map_smul, smul_eq_mul]
        have hR : B' (T (b i)) (b j) =
            ∑ k, starRingEnd E (b.repr (T (b i)) k) * B' (b k) (b j) := by
          conv_lhs => rw [← b.sum_repr (T (b i))]
          simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
        rw [hR, hL, ← Finset.sum_neg_distrib]
        have hij' : ∑ k, B' (b i) (b k) * (-b.repr (T (b j)) k) =
            ∑ k, starRingEnd E (b.repr (T (b i)) k) * B' (b k) (b j) := hij
        rw [← hij']
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      change B' (T x) y = -B' x (T y)
      rw [hx, hy]
      simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply,
        RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbas i j]
      ring
  let eMat : skewAdjointSubmodule B' ≃ₗ[F] skewHermSubmodule E n :=
    { toFun := fun T ↦ ⟨LinearMap.toMatrix b b T.1 * (Gu⁻¹).val,
        (hskew_mat_iff T.1).mp T.2⟩
      invFun := fun S ↦ ⟨Matrix.toLin b b (S.1 * Gu.val), (hskew_mat_iff _).mpr (by
        rw [LinearMap.toMatrix_toLin, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        exact S.2)⟩
      map_add' := fun T₁ T₂ ↦ Subtype.ext (by
        change LinearMap.toMatrix b b (T₁.1 + T₂.1) * (Gu⁻¹).val =
          LinearMap.toMatrix b b T₁.1 * (Gu⁻¹).val + LinearMap.toMatrix b b T₂.1 * (Gu⁻¹).val
        rw [map_add, Matrix.add_mul])
      map_smul' := fun c T ↦ Subtype.ext (by
        change LinearMap.toMatrix b b ((c : E) • T.1) * (Gu⁻¹).val =
          (c : E) • (LinearMap.toMatrix b b T.1 * (Gu⁻¹).val)
        rw [map_smul, Matrix.smul_mul])
      left_inv := fun T ↦ Subtype.ext (by
        change Matrix.toLin b b (LinearMap.toMatrix b b T.1 * (Gu⁻¹).val * Gu.val) = T.1
        rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Matrix.toLin_toMatrix])
      right_inv := fun S ↦ Subtype.ext (by
        change LinearMap.toMatrix b b (Matrix.toLin b b (S.1 * Gu.val)) * (Gu⁻¹).val = S.1
        rw [LinearMap.toMatrix_toLin, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]) }
  let P : Matrix (Fin n) (Fin n) E := LinearMap.toMatrix b b m.toLinearMap
  have hP_det : P.det ≠ 0 := by
    rw [LinearMap.det_toMatrix b m.toLinearMap, ← LinearEquiv.coe_det]
    exact Units.ne_zero (LinearEquiv.det m)
  have hconj : (eMat.toLinearMap.comp
      ((siegelLeviActionLinearEquiv hsep' hB'_herm (by simp) m).toLinearMap.comp
        eMat.symm.toLinearMap)) = skewHermCongrHom E n P := by
    ext S i j
    have hm_adj : LinearMap.toMatrix b b (sesqRightAdjointEquiv hsep' m).toLinearMap =
        (Gu⁻¹).val * Pᴴ * Gu.val := by
      have hpair : ∀ x y : W,
          B' (m.toLinearMap x) y = B' x ((sesqRightAdjointEquiv hsep' m).toLinearMap y) := by
        rw [sesqRightAdjointEquiv_toLinearMap]
        exact fun x y ↦ (apply_sesqRightAdjoint hsep' _ x y).symm
      have hgm := toMatrix₂_mul_toMatrix_eq hpair b
      change G * LinearMap.toMatrix b b (sesqRightAdjointEquiv hsep' m).toLinearMap = Pᴴ * G at hgm
      rw [hG_eq] at hgm
      calc LinearMap.toMatrix b b (sesqRightAdjointEquiv hsep' m).toLinearMap
          = (Gu⁻¹).val * (Gu.val *
              LinearMap.toMatrix b b (sesqRightAdjointEquiv hsep' m).toLinearMap) := by
            rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
        _ = (Gu⁻¹).val * (Pᴴ * Gu.val) := by rw [hgm]
        _ = (Gu⁻¹).val * Pᴴ * Gu.val := (Matrix.mul_assoc _ _ _).symm
    have heMat_apply : ∀ T : skewAdjointSubmodule B',
        (eMat T).1 = LinearMap.toMatrix b b T.1 * (Gu⁻¹).val := fun _ ↦ rfl
    have heMat_symm : ∀ S' : skewHermSubmodule E n,
        (eMat.symm S').1 = Matrix.toLin b b (S'.1 * Gu.val) := fun _ ↦ rfl
    have hact_apply : ∀ T : skewAdjointSubmodule B',
        (siegelLeviActionLinearEquiv hsep' hB'_herm (by simp) m T).1 =
          m.toLinearMap * T.1 * (sesqRightAdjointEquiv hsep' m).toLinearMap := fun _ ↦ rfl
    have hrhs_apply : ((skewHermCongrHom E n P S).1) i j = (P * S.1 * Pᴴ) i j := rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      LinearEquiv.coe_coe, heMat_apply, hact_apply, heMat_symm, hrhs_apply]
    rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin, hm_adj]
    have hcalc : P * (S.1 * Gu.val) * ((Gu⁻¹).val * Pᴴ * Gu.val) * (Gu⁻¹).val = P * S.1 * Pᴴ := by
      calc P * (S.1 * Gu.val) * ((Gu⁻¹).val * Pᴴ * Gu.val) * (Gu⁻¹).val
          = P * S.1 * (Gu.val * (Gu⁻¹).val) * Pᴴ * (Gu.val * (Gu⁻¹).val) := by
            simp only [Matrix.mul_assoc]
        _ = P * S.1 * Pᴴ := by
            rw [Units.mul_inv, Matrix.mul_one, Matrix.mul_one]
    rw [hcalc]
  rw [← LinearMap.det_conj _ eMat, hconj, det_skewHermCongrHom_of_det_ne_zero hσne P hP_det,
    LinearMap.det_toMatrix b m.toLinearMap, LinearEquiv.coe_det]

/-- **Non-vacuity witness for Siegel Levi adjoint dimension and determinant** over `ℚ(i)/ℚ`
(`dim_ℚ = 4`, `det_ℚ = 16 ≠ 1`). -/
private theorem exists_siegel_levi_det_witness :
    ∃ (_inst : Fact (¬ IsSquare (-1 : ℚ))),
      let E := QuadraticAlgebra ℚ (-1) 0
      let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
      ∃ (hsep₁ : B₁.SeparatingRight)
        (hB₁ : ∀ x y : Fin 2 → E, star (B₁ x y) = (1 : E) * B₁ y x)
        (m₁ : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E)),
        Module.finrank ((starRingEnd E).eqLocusField (RingHom.id E))
          (skewAdjointSubmodule B₁) = 4 ∧
        Units.val (LinearEquiv.det (siegelLeviActionLinearEquiv hsep₁ hB₁ (by simp) m₁)) =
          (16 : (starRingEnd E).eqLocusField (RingHom.id E)) := by
  have instFact : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := instFact
  let E := QuadraticAlgebra ℚ (-1) 0
  let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)
  have hnd₁ : B₁.Nondegenerate :=
    (nondegenerate_matrixSesqForm_iff (σ := starRingEnd E) (1 : Matrix (Fin 2) (Fin 2) E)).mpr
      isUnit_one
  have hsep₁ : B₁.SeparatingRight := hnd₁.2
  have hσne : starRingEnd E ≠ RingHom.id E :=
    starRingEnd_quadraticAlgebra_ne_id (Or.inl two_ne_zero)
  have hB₁ : ∀ x y : Fin 2 → E, star (B₁ x y) = (1 : E) * B₁ y x :=
    (epsilonHermitian_matrixSesqForm_iff (σ := starRingEnd E) (star_involutive (R := E))
      (1 : Matrix (Fin 2) (Fin 2) E) (1 : E)).mpr (by simp)
  let c : E := ⟨1, 1⟩
  have hc_ne : c ≠ 0 := fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.re h)
  let m₁ : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    Matrix.toLinearEquiv (Pi.basisFun E (Fin 2)) (Matrix.diagonal fun _ ↦ c) (by
      rw [Matrix.det_diagonal]
      simp [hc_ne])
  refine ⟨instFact, hsep₁, hB₁, m₁, ?_, ?_⟩
  · rw [finrank_skewAdjointEnd hσne hB₁ (by simp) hsep₁, Module.finrank_fin_fun]
    norm_num
  · refine (det_siegelLeviActionLinearEquiv hσne hsep₁ hB₁ (by simp) m₁).trans ?_
    rw [← RingHom.relNorm_eq_algebraNorm (star_involutive (R := E)) hσne, Module.finrank_fin_fun]
    have hdet : (LinearEquiv.det m₁ : E) = c * c := by
      rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Pi.basisFun E (Fin 2))]
      have hmat : LinearMap.toMatrix (Pi.basisFun E (Fin 2))
          (Pi.basisFun E (Fin 2)) m₁.toLinearMap = Matrix.diagonal fun _ ↦ c :=
        LinearMap.toMatrix_toLin (Pi.basisFun E (Fin 2))
          (Pi.basisFun E (Fin 2)) (Matrix.diagonal fun _ ↦ c)
      rw [hmat, Matrix.det_diagonal]
      simp
      ring
    rw [hdet]
    apply Subtype.ext
    change (((starRingEnd E).relNorm (star_involutive (R := E)) (c * c) : E) ^ 2) = 16
    have hnorm1 : c * starRingEnd E c = (2 : E) := by
      rw [← one_add_one_eq_two]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul, starRingEnd_apply, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]
        simp [c]
      · rw [QuadraticAlgebra.im_mul, starRingEnd_apply, QuadraticAlgebra.re_star,
          QuadraticAlgebra.im_star, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]
        simp [c]
    rw [RingHom.coe_relNorm_apply, map_mul]
    calc (c * c * (starRingEnd E c * starRingEnd E c)) ^ 2
        = ((c * starRingEnd E c) * (c * starRingEnd E c)) ^ 2 := by ring
      _ = ((2 : E) * 2) ^ 2 := by rw [hnorm1]
      _ = 16 := by norm_num

end SiegelLeviDeterminant

end DoubledUnitary

end PaperLib
