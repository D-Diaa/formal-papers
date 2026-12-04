/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Star.Sesquilinear
public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.EpsilonWitt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Doubled Hermitian and Skew-Hermitian Spaces and Isometry Embeddings

This module develops the doubled space $W_{\mathrm{doubled}} = W \oplus (-W)$ over a commutative
ring or field $E$ equipped with a `StarRing` involution (or ring endomorphism $\sigma \colon E \to
E$), using the canonical carriers `LinearMap.orthSumSesq`, `LinearMap.unitaryIsometrySubgroup`,
`LinearMap.IsSkewHermitian`, and `Matrix.conjTranspose`.

## Main definitions

* `PaperLib.DoubledUnitary.doubledForm`, `PaperLib.DoubledUnitary.doubledHyperbolicForm`,
  `PaperLib.DoubledUnitary.leftFactorSubmodule`, `PaperLib.DoubledUnitary.rightFactorSubmodule`:
  doubled form $B \oplus (-B)$, split hyperbolic pairing, and factor submodules.
* `PaperLib.DoubledUnitary.doubledIsometryEmbed`, `PaperLib.DoubledUnitary.doubledGroupSubgroup`,
  `PaperLib.DoubledUnitary.diagUnitaryEmbed`, `PaperLib.DoubledUnitary.doubledSwapEquiv`:
  product and diagonal embeddings $U(W, B) \times U(W, B) \hookrightarrow U(W_{\mathrm{doubled}})$
  and coordinate swap.
* `PaperLib.DoubledUnitary.matrixSesqForm`, `PaperLib.DoubledUnitary.matrixUnitSubgroup`,
  `PaperLib.DoubledUnitary.matrixSesqIsometryGroupEquiv`,
  `PaperLib.DoubledUnitary.matrixDoubledGram`, `PaperLib.DoubledUnitary.matrixDoubledGramEquiv`:
  matrix sesquilinear forms and doubled block Gram matrix bridge.

## Main results

* `PaperLib.DoubledUnitary.epsilonHermitian_doubledForm`,
  `PaperLib.DoubledUnitary.isSymm_doubledForm`,
  `PaperLib.DoubledUnitary.isSkewHermitian_doubledForm`,
  `PaperLib.DoubledUnitary.nondegenerate_doubledForm`,
  `PaperLib.DoubledUnitary.orthogonalBilin_leftFactorSubmodule`,
  `PaperLib.DoubledUnitary.orthogonalBilin_rightFactorSubmodule`: inheritance and factor duality.
* `PaperLib.DoubledUnitary.doubledIsometryEmbed_injective`,
  `PaperLib.DoubledUnitary.mem_doubledGroupSubgroup_iff`,
  `PaperLib.DoubledUnitary.diagUnitaryEmbed_injective`,
  `PaperLib.DoubledUnitary.doubledForm_doubledSwapEquiv`: embedding injectivity and image
  characterization.
* `PaperLib.DoubledUnitary.epsilonHermitian_matrixSesqForm_iff`,
  `PaperLib.DoubledUnitary.nondegenerate_matrixSesqForm_iff`,
  `PaperLib.DoubledUnitary.matrixSesqForm_matrixDoubledGram`: matrix symmetry, nondegeneracy, and
  block Gram equivalence.

## References

* S. Gelbart, I. Piatetski-Shapiro, S. Rallis, *Explicit Constructions of Automorphic
  $L$-Functions*, Lecture Notes in Math. 1254, Springer, 1987.
* S. S. Kudla, S. Rallis, *A regularized Siegel–Weil formula: the first term identity*,
  Ann. of Math. (2) 140 (1994), 1–80.
* A. Ichino, *A regularized Siegel–Weil formula for unitary groups*, Math. Z. 247 (2004),
  241–277.
-/

public section

namespace PaperLib

open PaperLib
open scoped Matrix

namespace DoubledUnitary

/-! ### 1. Doubled Space `W × W`, Doubled Form `B ⊕ (-B)`, and Factor Submodules -/

section DoubledSpace

variable {E W : Type*}

/-- The **doubled Hermitian/skew-Hermitian form** on `W × W` given by `B.orthSumSesq (-B)`, i.e.,
`((w₁, w₂), (w₁', w₂')) ↦ B w₁ w₁' - B w₂ w₂'`. -/
@[expose]
def doubledForm [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) : (W × W) →ₗ⋆[E] (W × W) →ₗ[E] E :=
  B.orthSumSesq (-B)

theorem doubledForm_def [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) : doubledForm B = B.orthSumSesq (-B) := rfl

@[simp, grind =]
theorem doubledForm_apply [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (u v : W × W) :
    doubledForm B u v = B u.1 v.1 - B u.2 v.2 := by
  simp [doubledForm_def, LinearMap.orthSumSesq_apply, sub_eq_add_neg]

/-- If `B` is `ε`-Hermitian, then `doubledForm B` is `ε`-Hermitian. -/
theorem epsilonHermitian_doubledForm [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (u v : W × W) :
    star (doubledForm B u v) = ε * doubledForm B v u := by
  simp only [doubledForm_apply, star_sub, hB u.1 v.1, hB u.2 v.2, mul_sub]

/-- If `B` is Hermitian (`IsSymm`), then `doubledForm B` is Hermitian (`IsSymm`). -/
theorem isSymm_doubledForm [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (hB : B.IsSymm) : (doubledForm B).IsSymm where
  eq u v := by
    simp only [doubledForm_apply, map_sub, starRingEnd_apply,
      show star (B u.1 v.1) = B v.1 u.1 from hB.eq u.1 v.1,
      show star (B u.2 v.2) = B v.2 u.2 from hB.eq u.2 v.2]

/-- If `B` is skew-Hermitian, then `doubledForm B` is skew-Hermitian. -/
theorem isSkewHermitian_doubledForm [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (hB : B.IsSkewHermitian) :
    (doubledForm B).IsSkewHermitian :=
  hB.orthSumSesq hB.neg

/-- If `B` is nondegenerate, then `doubledForm B` is nondegenerate. -/
theorem nondegenerate_doubledForm [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (hnd : B.Nondegenerate) :
    (doubledForm B).Nondegenerate := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x₁, x₂⟩ hx
    have h₁ : x₁ = 0 := hnd.1 x₁ fun y ↦ by simpa [doubledForm_apply] using hx (y, 0)
    have h₂ : x₂ = 0 := hnd.1 x₂ fun y ↦ by
      have h0 := hx (0, y)
      simpa [doubledForm_apply] using h0
    exact Prod.ext h₁ h₂
  · rintro ⟨y₁, y₂⟩ hy
    have h₁ : y₁ = 0 := hnd.2 y₁ fun x ↦ by simpa [doubledForm_apply] using hy (x, 0)
    have h₂ : y₂ = 0 := hnd.2 y₂ fun x ↦ by
      have h0 := hy (0, x)
      simpa [doubledForm_apply] using h0
    exact Prod.ext h₁ h₂

/-- The **split hyperbolic pairing** `((x₁, y₁), (x₂, y₂)) ↦ B x₁ y₂ + B y₁ x₂` on `W × W`. -/
@[expose]
def doubledHyperbolicForm [CommSemiring E] [AddCommMonoid W] [Module E W] {σ : E →+* E}
    (B : W →ₛₗ[σ] W →ₗ[E] E) : (W × W) →ₛₗ[σ] (W × W) →ₗ[E] E :=
  (B.comp (LinearMap.fst E W W)).compl₂ (LinearMap.snd E W W) +
    (B.comp (LinearMap.snd E W W)).compl₂ (LinearMap.fst E W W)

theorem doubledHyperbolicForm_def [CommSemiring E] [AddCommMonoid W] [Module E W] {σ : E →+* E}
    (B : W →ₛₗ[σ] W →ₗ[E] E) :
    doubledHyperbolicForm B =
      (B.comp (LinearMap.fst E W W)).compl₂ (LinearMap.snd E W W) +
        (B.comp (LinearMap.snd E W W)).compl₂ (LinearMap.fst E W W) := rfl

@[simp, grind =]
theorem doubledHyperbolicForm_apply [CommSemiring E] [AddCommMonoid W] [Module E W]
    {σ : E →+* E} (B : W →ₛₗ[σ] W →ₗ[E] E) (u v : W × W) :
    doubledHyperbolicForm B u v = B u.1 v.2 + B u.2 v.1 := rfl

/-- If `B` is `ε`-Hermitian, then `doubledHyperbolicForm B` is `ε`-Hermitian. -/
theorem epsilonHermitian_doubledHyperbolicForm [CommSemiring E] [AddCommMonoid W]
    [Module E W] {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E} {ε : E}
    (hB : ∀ x y : W, σ (B x y) = ε * B y x) (u v : W × W) :
    σ (doubledHyperbolicForm B u v) = ε * doubledHyperbolicForm B v u := by
  simp only [doubledHyperbolicForm_apply, map_add, hB u.1 v.2, hB u.2 v.1, mul_add, add_comm]

/-- If `B` is nondegenerate, then `doubledHyperbolicForm B` is nondegenerate. -/
theorem nondegenerate_doubledHyperbolicForm [CommRing E] [AddCommGroup W] [Module E W]
    {σ : E →+* E} {B : W →ₛₗ[σ] W →ₗ[E] E} (hnd : B.Nondegenerate) :
    (doubledHyperbolicForm B).Nondegenerate := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ hxy
    have hx : x = 0 := hnd.1 x fun w ↦ by simpa [doubledHyperbolicForm_apply] using hxy (0, w)
    have hy : y = 0 := hnd.1 y fun w ↦ by simpa [doubledHyperbolicForm_apply] using hxy (w, 0)
    exact Prod.ext hx hy
  · rintro ⟨x, y⟩ hxy
    have hx : x = 0 := hnd.2 x fun w ↦ by simpa [doubledHyperbolicForm_apply] using hxy (0, w)
    have hy : y = 0 := hnd.2 y fun w ↦ by simpa [doubledHyperbolicForm_apply] using hxy (w, 0)
    exact Prod.ext hx hy

/-- The left copy `W × {0}` inside `W × W`. -/
@[expose]
def leftFactorSubmodule (E W : Type*) [CommSemiring E] [AddCommMonoid W] [Module E W] :
    Submodule E (W × W) :=
  LinearMap.range (LinearMap.inl E W W)

/-- The right copy `{0} × W` inside `W × W`. -/
@[expose]
def rightFactorSubmodule (E W : Type*) [CommSemiring E] [AddCommMonoid W] [Module E W] :
    Submodule E (W × W) :=
  LinearMap.range (LinearMap.inr E W W)

theorem leftFactorSubmodule_def (E W : Type*) [CommSemiring E] [AddCommMonoid W] [Module E W] :
    leftFactorSubmodule E W = LinearMap.range (LinearMap.inl E W W) := rfl

theorem rightFactorSubmodule_def (E W : Type*) [CommSemiring E] [AddCommMonoid W] [Module E W] :
    rightFactorSubmodule E W = LinearMap.range (LinearMap.inr E W W) := rfl

@[simp, grind =]
theorem mem_leftFactorSubmodule_iff {E W : Type*} [CommSemiring E] [AddCommMonoid W]
    [Module E W] {u : W × W} :
    u ∈ leftFactorSubmodule E W ↔ u.2 = 0 := by
  simp only [leftFactorSubmodule, LinearMap.mem_range, LinearMap.coe_inl]
  exact ⟨fun ⟨x, hx⟩ ↦ (congrArg Prod.snd hx).symm, fun h ↦ ⟨u.1, Prod.ext rfl h.symm⟩⟩

@[simp, grind =]
theorem mem_rightFactorSubmodule_iff {E W : Type*} [CommSemiring E] [AddCommMonoid W]
    [Module E W] {u : W × W} :
    u ∈ rightFactorSubmodule E W ↔ u.1 = 0 := by
  simp only [rightFactorSubmodule, LinearMap.mem_range, LinearMap.coe_inr]
  exact ⟨fun ⟨y, hy⟩ ↦ (congrArg Prod.fst hy).symm, fun h ↦ ⟨u.2, Prod.ext h.symm rfl⟩⟩

/-- `leftFactorSubmodule E W` and `rightFactorSubmodule E W` are complementary submodules of
`W × W`. -/
theorem isCompl_leftFactor_rightFactor (E W : Type*) [CommSemiring E] [AddCommMonoid W]
    [Module E W] :
    IsCompl (leftFactorSubmodule E W) (rightFactorSubmodule E W) :=
  LinearMap.isCompl_range_inl_inr

/-- Under `doubledForm B` with `B.SeparatingRight` (in particular `B.Nondegenerate`), the
orthogonal complement of `W × {0}` is `{0} × W`. -/
@[simp]
theorem orthogonalBilin_leftFactorSubmodule [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] {B : W →ₗ⋆[E] W →ₗ[E] E} (hsep : B.SeparatingRight) :
    (leftFactorSubmodule E W).orthogonalBilin (doubledForm B) = rightFactorSubmodule E W := by
  ext ⟨u, v⟩
  simp only [Submodule.mem_orthogonalBilin, mem_leftFactorSubmodule_iff,
    mem_rightFactorSubmodule_iff, doubledForm_apply]
  constructor
  · intro h
    apply hsep
    intro x
    simpa using h (x, 0) rfl
  · rintro rfl x hx
    have h0 : x = (x.1, 0) := Prod.ext rfl hx
    rw [h0]
    simp

/-- Under `doubledForm B` with `B.SeparatingRight` (in particular `B.Nondegenerate`), the
orthogonal complement of `{0} × W` is `W × {0}`. -/
@[simp]
theorem orthogonalBilin_rightFactorSubmodule [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] {B : W →ₗ⋆[E] W →ₗ[E] E} (hsep : B.SeparatingRight) :
    (rightFactorSubmodule E W).orthogonalBilin (doubledForm B) = leftFactorSubmodule E W := by
  ext ⟨u, v⟩
  simp only [Submodule.mem_orthogonalBilin, mem_rightFactorSubmodule_iff,
    mem_leftFactorSubmodule_iff, doubledForm_apply]
  constructor
  · intro h
    apply hsep
    intro y
    simpa using h (0, y) rfl
  · rintro rfl y hy
    have h0 : y = (0, y.2) := Prod.ext hy rfl
    rw [h0]
    simp

end DoubledSpace

/-! ### 2. Canonical Embedding `U(W, B) × U(W, B) →* U(W_doubled)` and Matrix Bridge -/

section DoubledEmbedding

variable {E W : Type*}

/-- Canonical embedding of `U(W, B) × U(W, B)` into `U(W × W, doubledForm B)`. -/
def doubledIsometryEmbed [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) :
    B.unitaryIsometrySubgroup × B.unitaryIsometrySubgroup →*
      (doubledForm B).unitaryIsometrySubgroup where
  toFun p :=
    ⟨p.1.1.prodCongr p.2.1,
      LinearMap.prodCongr_mem_unitaryIsometrySubgroup_orthSumSesq p.1.2
        ((LinearMap.unitaryIsometrySubgroup_neg B).symm ▸ p.2.2)⟩
  map_one' := by ext ⟨x, y⟩ <;> rfl
  map_mul' p q := by ext ⟨x, y⟩ <;> rfl

theorem doubledIsometryEmbed_def [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E)
    (p : B.unitaryIsometrySubgroup × B.unitaryIsometrySubgroup) :
    (doubledIsometryEmbed B p : (W × W) ≃ₗ[E] (W × W)) = p.1.1.prodCongr p.2.1 := by rfl

@[simp, grind =]
theorem doubledIsometryEmbed_apply [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E)
    (p : B.unitaryIsometrySubgroup × B.unitaryIsometrySubgroup) (u : W × W) :
    (doubledIsometryEmbed B p : (W × W) ≃ₗ[E] (W × W)) u = (p.1.1 u.1, p.2.1 u.2) := by rfl

@[simp, grind =]
theorem doubledIsometryEmbed_symm_apply [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E)
    (p : B.unitaryIsometrySubgroup × B.unitaryIsometrySubgroup) (u : W × W) :
    ((doubledIsometryEmbed B p : (W × W) ≃ₗ[E] (W × W)).symm) u =
      (p.1.1.symm u.1, p.2.1.symm u.2) := by rfl

/-- `doubledIsometryEmbed B` is injective. -/
theorem doubledIsometryEmbed_injective [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) : Function.Injective (doubledIsometryEmbed B) := by
  intro p q hpq
  have hfn : ∀ u : W × W, (p.1.1 u.1, p.2.1 u.2) = (q.1.1 u.1, q.2.1 u.2) := fun u ↦ by
    have := congrArg
      (fun g : (doubledForm B).unitaryIsometrySubgroup ↦ (g : (W × W) ≃ₗ[E] (W × W)) u) hpq
    simpa [doubledIsometryEmbed_apply] using this
  ext x
  · exact congrArg Prod.fst (hfn (x, 0))
  · exact congrArg Prod.snd (hfn (0, x))

/-- The embedded subgroup `H = ι(U(W, B) × U(W, B)) ≤ U(W_doubled)`. -/
@[expose]
def doubledGroupSubgroup [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) : Subgroup (doubledForm B).unitaryIsometrySubgroup :=
  (doubledIsometryEmbed B).range

theorem doubledGroupSubgroup_def [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) :
    doubledGroupSubgroup B = (doubledIsometryEmbed B).range := rfl

/-- Characterization of `doubledGroupSubgroup B`: an element of `U(W_doubled)` lies in the
image of `U(W) × U(W)` if and only if it maps both `W × {0}` and `{0} × W` into themselves. -/
theorem mem_doubledGroupSubgroup_iff [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) {g : (doubledForm B).unitaryIsometrySubgroup} :
    g ∈ doubledGroupSubgroup B ↔
      (leftFactorSubmodule E W).map (g : (W × W) ≃ₗ[E] (W × W)).toLinearMap =
        leftFactorSubmodule E W ∧
      (rightFactorSubmodule E W).map (g : (W × W) ≃ₗ[E] (W × W)).toLinearMap =
        rightFactorSubmodule E W := by
  constructor
  · rintro ⟨⟨g₁, g₂⟩, rfl⟩
    constructor <;> ext ⟨u, v⟩ <;> simp only [Submodule.mem_map, LinearEquiv.coe_coe,
      doubledIsometryEmbed_apply]
    · constructor
      · rintro ⟨⟨x, y⟩, hy, hxy⟩
        have hy0 : y = 0 := mem_leftFactorSubmodule_iff.mp hy
        subst y
        rw [map_zero] at hxy
        exact mem_leftFactorSubmodule_iff.mpr (congrArg Prod.snd hxy).symm
      · intro hv
        have hv0 : v = 0 := mem_leftFactorSubmodule_iff.mp hv
        refine ⟨(g₁.1.symm u, 0), mem_leftFactorSubmodule_iff.mpr rfl, ?_⟩
        ext <;> simp [hv0]
    · constructor
      · rintro ⟨⟨x, y⟩, hx, hxy⟩
        have hx0 : x = 0 := mem_rightFactorSubmodule_iff.mp hx
        subst x
        rw [map_zero] at hxy
        exact mem_rightFactorSubmodule_iff.mpr (congrArg Prod.fst hxy).symm
      · intro hu
        have hu0 : u = 0 := mem_rightFactorSubmodule_iff.mp hu
        refine ⟨(0, g₂.1.symm v), mem_rightFactorSubmodule_iff.mpr rfl, ?_⟩
        ext <;> simp [hu0]
  · rintro ⟨hL, hR⟩
    have hgL : ∀ x : W, ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2 = 0 := fun x ↦ by
      have hm : (g : (W × W) ≃ₗ[E] (W × W)) (x, 0) ∈ leftFactorSubmodule E W :=
        hL ▸ Submodule.mem_map_of_mem (mem_leftFactorSubmodule_iff.mpr rfl)
      exact mem_leftFactorSubmodule_iff.mp hm
    have hgR : ∀ y : W, ((g : (W × W) ≃ₗ[E] (W × W)) (0, y)).1 = 0 := fun y ↦ by
      have hm : (g : (W × W) ≃ₗ[E] (W × W)) (0, y) ∈ rightFactorSubmodule E W :=
        hR ▸ Submodule.mem_map_of_mem (mem_rightFactorSubmodule_iff.mpr rfl)
      exact mem_rightFactorSubmodule_iff.mp hm
    have hginvL : ∀ x : W, ((g : (W × W) ≃ₗ[E] (W × W)).symm (x, 0)).2 = 0 := fun x ↦ by
      have hx : (x, (0 : W)) ∈ leftFactorSubmodule E W := mem_leftFactorSubmodule_iff.mpr rfl
      rw [← hL] at hx
      rcases hx with ⟨u, hu, huEq⟩
      have h1 : (g : (W × W) ≃ₗ[E] (W × W)).symm (x, 0) = u :=
        (g : (W × W) ≃ₗ[E] (W × W)).symm_apply_eq.mpr huEq.symm
      rw [h1]
      exact mem_leftFactorSubmodule_iff.mp hu
    have hginvR : ∀ y : W, ((g : (W × W) ≃ₗ[E] (W × W)).symm (0, y)).1 = 0 := fun y ↦ by
      have hy : ((0 : W), y) ∈ rightFactorSubmodule E W := mem_rightFactorSubmodule_iff.mpr rfl
      rw [← hR] at hy
      rcases hy with ⟨v, hv, hvEq⟩
      have h1 : (g : (W × W) ≃ₗ[E] (W × W)).symm (0, y) = v :=
        (g : (W × W) ≃ₗ[E] (W × W)).symm_apply_eq.mpr hvEq.symm
      rw [h1]
      exact mem_rightFactorSubmodule_iff.mp hv
    let e₁ : W ≃ₗ[E] W :=
      { toFun := fun x ↦ ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).1
        invFun := fun x ↦ ((g : (W × W) ≃ₗ[E] (W × W)).symm (x, 0)).1
        map_add' := fun x₁ x₂ ↦ by
          have : (x₁ + x₂, (0 : W)) = (x₁, 0) + (x₂, 0) := by ext <;> simp
          rw [this, map_add, Prod.fst_add]
        map_smul' := fun c x ↦ by
          have : (c • x, (0 : W)) = c • (x, 0) := by ext <;> simp
          rw [this, map_smul, Prod.smul_fst]; rfl
        left_inv := fun x ↦ by
          dsimp only
          have hpair : (((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).1, (0 : W)) =
              (g : (W × W) ≃ₗ[E] (W × W)) (x, 0) := Prod.ext rfl (hgL x).symm
          rw [hpair, LinearEquiv.symm_apply_apply]
        right_inv := fun x ↦ by
          dsimp only
          have hpair : (((g : (W × W) ≃ₗ[E] (W × W)).symm (x, 0)).1, (0 : W)) =
              (g : (W × W) ≃ₗ[E] (W × W)).symm (x, 0) := Prod.ext rfl (hginvL x).symm
          rw [hpair, LinearEquiv.apply_symm_apply] }
    let e₂ : W ≃ₗ[E] W :=
      { toFun := fun y ↦ ((g : (W × W) ≃ₗ[E] (W × W)) (0, y)).2
        invFun := fun y ↦ ((g : (W × W) ≃ₗ[E] (W × W)).symm (0, y)).2
        map_add' := fun y₁ y₂ ↦ by
          have : ((0 : W), y₁ + y₂) = (0, y₁) + (0, y₂) := by ext <;> simp
          rw [this, map_add, Prod.snd_add]
        map_smul' := fun c y ↦ by
          have : ((0 : W), c • y) = c • (0, y) := by ext <;> simp
          rw [this, map_smul, Prod.smul_snd]; rfl
        left_inv := fun y ↦ by
          dsimp only
          have hpair : ((0 : W), ((g : (W × W) ≃ₗ[E] (W × W)) (0, y)).2) =
              (g : (W × W) ≃ₗ[E] (W × W)) (0, y) := Prod.ext (hgR y).symm rfl
          rw [hpair, LinearEquiv.symm_apply_apply]
        right_inv := fun y ↦ by
          dsimp only
          have hpair : ((0 : W), ((g : (W × W) ≃ₗ[E] (W × W)).symm (0, y)).2) =
              (g : (W × W) ≃ₗ[E] (W × W)).symm (0, y) := Prod.ext (hginvR y).symm rfl
          rw [hpair, LinearEquiv.apply_symm_apply] }
    have he₁ : e₁ ∈ B.unitaryIsometrySubgroup := by
      rw [LinearMap.mem_unitaryIsometrySubgroup_iff]
      intro x y
      have hpres := (LinearMap.mem_unitaryIsometrySubgroup_iff.mp g.2) (x, 0) (y, 0)
      have hx : (g : (W × W) ≃ₗ[E] (W × W)) (x, 0) = (e₁ x, 0) := Prod.ext rfl (hgL x)
      have hy : (g : (W × W) ≃ₗ[E] (W × W)) (y, 0) = (e₁ y, 0) := Prod.ext rfl (hgL y)
      simpa [doubledForm_apply, hx, hy] using hpres
    have he₂ : e₂ ∈ B.unitaryIsometrySubgroup := by
      rw [LinearMap.mem_unitaryIsometrySubgroup_iff]
      intro x y
      have hpres := (LinearMap.mem_unitaryIsometrySubgroup_iff.mp g.2) (0, x) (0, y)
      have hx : (g : (W × W) ≃ₗ[E] (W × W)) (0, x) = (0, e₂ x) := Prod.ext (hgR x) rfl
      have hy : (g : (W × W) ≃ₗ[E] (W × W)) (0, y) = (0, e₂ y) := Prod.ext (hgR y) rfl
      simpa [doubledForm_apply, hx, hy] using hpres
    refine ⟨(⟨e₁, he₁⟩, ⟨e₂, he₂⟩), ?_⟩
    ext ⟨x, y⟩
    · have hadd : (x, y) = (x, (0 : W)) + ((0 : W), y) := by ext <;> simp
      calc ((doubledIsometryEmbed B (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) :
              (W × W) ≃ₗ[E] (W × W)) (x, y)).1
          = ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).1 := rfl
        _ = ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).1 +
              ((g : (W × W) ≃ₗ[E] (W × W)) (0, y)).1 := by rw [hgR y, add_zero]
        _ = ((g : (W × W) ≃ₗ[E] (W × W)) (x, y)).1 := by
            rw [← Prod.fst_add, ← map_add, ← hadd]
    · have hadd : (x, y) = (x, (0 : W)) + ((0 : W), y) := by ext <;> simp
      calc ((doubledIsometryEmbed B (⟨e₁, he₁⟩, ⟨e₂, he₂⟩) :
              (W × W) ≃ₗ[E] (W × W)) (x, y)).2
          = ((g : (W × W) ≃ₗ[E] (W × W)) (0, y)).2 := rfl
        _ = ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2 +
              ((g : (W × W) ≃ₗ[E] (W × W)) (0, y)).2 := by rw [hgL x, zero_add]
        _ = ((g : (W × W) ≃ₗ[E] (W × W)) (x, y)).2 := by
            rw [← Prod.snd_add, ← map_add, ← hadd]

/-- The diagonal embedding `U(W, B) →* U(W × W, doubledForm B)` sending `g ↦ (g, g)`. -/
@[expose]
def diagUnitaryEmbed [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) :
    B.unitaryIsometrySubgroup →* (doubledForm B).unitaryIsometrySubgroup :=
  (doubledIsometryEmbed B).comp
    (MonoidHom.id B.unitaryIsometrySubgroup |>.prod (MonoidHom.id _))

theorem diagUnitaryEmbed_def [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (g : B.unitaryIsometrySubgroup) :
    diagUnitaryEmbed B g = doubledIsometryEmbed B (g, g) := rfl

@[simp, grind =]
theorem diagUnitaryEmbed_apply [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (g : B.unitaryIsometrySubgroup) (u : W × W) :
    (diagUnitaryEmbed B g : (W × W) ≃ₗ[E] (W × W)) u = (g.1 u.1, g.1 u.2) := by rfl

/-- `diagUnitaryEmbed B` is injective. -/
theorem diagUnitaryEmbed_injective [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) : Function.Injective (diagUnitaryEmbed B) := fun _ _ h ↦
  (Prod.ext_iff.mp (doubledIsometryEmbed_injective B h)).1

/-- The linear coordinate swap `(w₁, w₂) ↦ (w₂, w₁)` on `W × W`, reversing the sign of
`doubledForm B`. -/
@[expose]
def doubledSwapEquiv (E W : Type*) [CommSemiring E] [AddCommMonoid W] [Module E W] :
    (W × W) ≃ₗ[E] (W × W) :=
  LinearEquiv.prodComm E W W

@[simp, grind =]
theorem doubledSwapEquiv_apply {E W : Type*} [CommSemiring E] [AddCommMonoid W] [Module E W]
    (u : W × W) : doubledSwapEquiv E W u = (u.2, u.1) := rfl

/-- Inverse evaluation formula for `DoubledUnitary.doubledSwapEquiv`. -/
@[simp, grind =]
theorem doubledSwapEquiv_symm_apply {E W : Type*} [CommSemiring E] [AddCommMonoid W] [Module E W]
    (u : W × W) : (doubledSwapEquiv E W).symm u = (u.2, u.1) := rfl

/-- Applying `doubledSwapEquiv E W` in both arguments negates `doubledForm B`. -/
theorem doubledForm_doubledSwapEquiv [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (u v : W × W) :
    doubledForm B (doubledSwapEquiv E W u) (doubledSwapEquiv E W v) = -doubledForm B u v := by
  simp only [doubledSwapEquiv_apply, doubledForm_apply]
  ring

end DoubledEmbedding

/-! ### 3. Matrix Sesquilinear Realization and Block Gram Matrix -/

section MatrixBridge

variable {E n : Type*} [CommRing E] [Fintype n] [DecidableEq n]

/-- Sesquilinear form on `n → E` induced by a matrix `H : Matrix n n E` and endomorphism
`σ : E →+* E`, given by `u, v ↦ (σ ∘ u) ⬝ᵥ (H *ᵥ v)`. -/
@[expose]
def matrixSesqForm (σ : E →+* E) (H : Matrix n n E) : (n → E) →ₛₗ[σ] (n → E) →ₗ[E] E :=
  Matrix.toLinearMapₛₗ₂' E σ (RingHom.id E) H

theorem matrixSesqForm_def (σ : E →+* E) (H : Matrix n n E) :
    matrixSesqForm σ H = Matrix.toLinearMapₛₗ₂' E σ (RingHom.id E) H := rfl

@[simp, grind =]
theorem matrixSesqForm_apply (σ : E →+* E) (H : Matrix n n E) (u v : n → E) :
    matrixSesqForm σ H u v = (σ ∘ u) ⬝ᵥ (H *ᵥ v) := by
  simp only [matrixSesqForm_def, Matrix.toLinearMapₛₗ₂'_apply, dotProduct, Matrix.mulVec,
    Function.comp_apply, RingHom.id_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A matrix `H` gives an `ε`-Hermitian form `matrixSesqForm σ H` (for involutive `σ`) iff
`H.map σ = ε • Hᵀ`. -/
theorem epsilonHermitian_matrixSesqForm_iff {σ : E →+* E} (hσ : Function.Involutive σ)
    (H : Matrix n n E) (ε : E) :
    (∀ u v : n → E, σ (matrixSesqForm σ H u v) = ε * matrixSesqForm σ H v u) ↔
      H.map σ = ε • Hᵀ := by
  have hsingle (i : n) : σ ∘ (Pi.single i (1 : E) : n → E) = Pi.single i (1 : E) := by
    ext k; by_cases hk : k = i <;> simp [hk]
  have hentry (i j : n) :
      matrixSesqForm σ H (Pi.single i 1) (Pi.single j 1) = H i j := by
    rw [matrixSesqForm_apply, hsingle i, single_one_dotProduct]
    change H i ⬝ᵥ Pi.single j 1 = H i j
    rw [dotProduct_single_one]
  constructor
  · intro h
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    simpa [hentry i j, hentry j i] using h (Pi.single i 1) (Pi.single j 1)
  · intro h u v
    rw [matrixSesqForm_apply, matrixSesqForm_apply]
    simp only [dotProduct, Matrix.mulVec, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul] at hij
    rw [hσ (u i), hij]
    ring

end MatrixBridge

section MatrixBridgeField

variable {E n : Type*} [Field E] [Fintype n] [DecidableEq n]

/-- Over a field `E` and any ring endomorphism `σ : E →+* E`, `matrixSesqForm σ H` is
nondegenerate iff `IsUnit H`. -/
theorem nondegenerate_matrixSesqForm_iff {σ : E →+* E} (H : Matrix n n E) :
    (matrixSesqForm σ H).Nondegenerate ↔ IsUnit H := by
  constructor
  · intro hnd
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v₁ v₂ hv
    have hvsub : H *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
    exact sub_eq_zero.mp (hnd.2 (v₁ - v₂) fun u ↦ by
      rw [matrixSesqForm_apply, hvsub, dotProduct_zero])
  · intro hU
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have hu_vec : (Hᵀ *ᵥ (σ ∘ u)) = 0 := by
        ext j
        have hj := hu (Pi.single j 1)
        rw [matrixSesqForm_apply] at hj
        change (∑ i, σ (u i) * (H i ⬝ᵥ Pi.single j 1)) = 0 at hj
        simp only [dotProduct_single_one, mul_comm] at hj
        simpa [Matrix.mulVec, dotProduct] using hj
      have hT : IsUnit Hᵀ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
        exact hU
      have hσu : σ ∘ u = 0 := Matrix.mulVec_injective_of_isUnit hT (hu_vec.trans
        (Matrix.mulVec_zero _).symm)
      ext i
      exact σ.injective (by simpa [map_zero] using congrFun hσu i)
    · have hv_vec : H *ᵥ v = 0 := by
        ext i
        have hi := hv (fun k ↦ if k = i then 1 else 0)
        have hcomp : σ ∘ (fun k : n ↦ if k = i then (1 : E) else 0) = Pi.single i 1 := by
          ext k; by_cases hk : k = i <;> simp [hk]
        rw [matrixSesqForm_apply, hcomp, single_one_dotProduct] at hi
        exact hi
      exact Matrix.mulVec_injective_of_isUnit hU (hv_vec.trans (Matrix.mulVec_zero _).symm)

end MatrixBridgeField

section MatrixBridgeUnits

variable {E n : Type*} [CommRing E] [Fintype n] [DecidableEq n]

/-- The matrix unitary subgroup `{g : GL n E | g.valᴴ * H * g.val = H}` preserving the
sesquilinear pairing `H` with respect to `[StarRing E]`. -/
@[expose]
def matrixUnitSubgroup [StarRing E] (H : Matrix n n E) : Subgroup (GL n E) where
  carrier := {g : GL n E | g.valᴴ * H * g.val = H}
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    have h₁' : g₁.valᴴ * H * g₁.val = H := h₁
    have h₂' : g₂.valᴴ * H * g₂.val = H := h₂
    change (g₁ * g₂ : GL n E).valᴴ * H * (g₁ * g₂ : GL n E).val = H
    rw [Units.val_mul, Matrix.conjTranspose_mul]
    calc g₂.valᴴ * g₁.valᴴ * H * (g₁.val * g₂.val)
        = g₂.valᴴ * (g₁.valᴴ * H * g₁.val) * g₂.val := by simp only [Matrix.mul_assoc]
      _ = g₂.valᴴ * H * g₂.val := by rw [h₁']
      _ = H := h₂'
  inv_mem' {g} hg := by
    have hg' : g.valᴴ * H * g.val = H := hg
    have hmul1 : g.val * (g⁻¹ : GL n E).val = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmap : (g⁻¹ : GL n E).valᴴ * g.valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, hmul1, Matrix.conjTranspose_one]
    change (g⁻¹ : GL n E).valᴴ * H * (g⁻¹ : GL n E).val = H
    calc (g⁻¹ : GL n E).valᴴ * H * (g⁻¹ : GL n E).val
        = (g⁻¹ : GL n E).valᴴ * (g.valᴴ * H * g.val) * (g⁻¹ : GL n E).val := by rw [hg']
      _ = ((g⁻¹ : GL n E).valᴴ * g.valᴴ) * H * (g.val * (g⁻¹ : GL n E).val) := by
          simp only [Matrix.mul_assoc]
      _ = H := by rw [hmap, Matrix.one_mul, hmul1, Matrix.mul_one]

@[simp, grind =]
theorem mem_matrixUnitSubgroup_iff [StarRing E] {H : Matrix n n E} {g : GL n E} :
    g ∈ matrixUnitSubgroup H ↔ g.valᴴ * H * g.val = H := Iff.rfl

/-- Group isomorphism between `(matrixSesqForm (starRingEnd E) H).unitaryIsometrySubgroup` and
`matrixUnitSubgroup H`. -/
def matrixSesqIsometryGroupEquiv [StarRing E] (H : Matrix n n E) :
    (matrixSesqForm (starRingEnd E) H).unitaryIsometrySubgroup ≃* matrixUnitSubgroup H :=
  let glToEquiv : GL n E ≃* ((n → E) ≃ₗ[E] (n → E)) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv E (n → E))
  have hglToEquiv : ∀ (M : GL n E) (u : n → E), glToEquiv M u = M.val *ᵥ u := fun M u ↦ by
    change (LinearMap.GeneralLinearGroup.generalLinearEquiv E (n → E)
      (Matrix.GeneralLinearGroup.toLin M)) u = M.val *ᵥ u
    rw [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
    change (Matrix.toLinAlgEquiv' M.val) u = M.val *ᵥ u
    rfl
  { toFun := fun g ↦
      ⟨glToEquiv.symm g.1, by
        rw [mem_matrixUnitSubgroup_iff]
        ext i j
        let M : GL n E := glToEquiv.symm g.1
        have hM : ∀ u : n → E, g.1 u = M.val *ᵥ u := fun u ↦ by
          have hg : glToEquiv M = g.1 := glToEquiv.apply_symm_apply g.1
          rw [← hg, hglToEquiv]
        have hpres := (LinearMap.mem_unitaryIsometrySubgroup_iff.mp g.2)
          (Pi.single i 1) (Pi.single j 1)
        have heval : ∀ u v : n → E,
            matrixSesqForm (starRingEnd E) H (g.1 u) (g.1 v) =
              (starRingEnd E ∘ u) ⬝ᵥ ((M.valᴴ * H * M.val) *ᵥ v) := fun u v ↦ by
          rw [hM u, hM v, matrixSesqForm_apply]
          have hcomp : starRingEnd E ∘ (M.val *ᵥ u) = (M.val.map (starRingEnd E)) *ᵥ
              (starRingEnd E ∘ u) := by
            ext k; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
          rw [hcomp, ← Matrix.vecMul_transpose (M.val.map (starRingEnd E)) (starRingEnd E ∘ u),
            ← Matrix.dotProduct_mulVec (starRingEnd E ∘ u) (M.val.map (starRingEnd E))ᵀ,
            Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          rfl
        have hcomp : starRingEnd E ∘ (Pi.single i (1 : E) : n → E) = Pi.single i (1 : E) := by
          ext k; by_cases hk : k = i <;> simp [hk]
        have hentry : ∀ A : Matrix n n E,
            (starRingEnd E ∘ (Pi.single i (1 : E) : n → E)) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j :=
          fun A ↦ by
            rw [hcomp, single_one_dotProduct]
            change A i ⬝ᵥ Pi.single j 1 = A i j
            rw [dotProduct_single_one]
        have hL : matrixSesqForm (starRingEnd E) H (g.1 (Pi.single i 1))
            (g.1 (Pi.single j 1)) = (M.valᴴ * H * M.val) i j :=
          (heval (Pi.single i 1) (Pi.single j 1)).trans (hentry (M.valᴴ * H * M.val))
        have hR : matrixSesqForm (starRingEnd E) H (Pi.single i 1) (Pi.single j 1) = H i j := by
          rw [matrixSesqForm_apply]
          exact hentry H
        exact (hL.symm.trans hpres).trans hR⟩
    invFun := fun g ↦
      ⟨glToEquiv g.1, fun u v ↦ by
        have hto : ∀ w : n → E, glToEquiv g.1 w = g.1.val *ᵥ w := hglToEquiv g.1
        have hcomp : starRingEnd E ∘ (g.1.val *ᵥ u) =
            (g.1.val.map (starRingEnd E)) *ᵥ (starRingEnd E ∘ u) := by
          ext k; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
        have hg : g.1.valᴴ * H * g.1.val = H := g.2
        rw [hto u, hto v, matrixSesqForm_apply, matrixSesqForm_apply, hcomp,
          ← Matrix.vecMul_transpose (g.1.val.map (starRingEnd E)) (starRingEnd E ∘ u),
          ← Matrix.dotProduct_mulVec (starRingEnd E ∘ u) (g.1.val.map (starRingEnd E))ᵀ,
          Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        change (starRingEnd E ∘ u) ⬝ᵥ ((g.1.valᴴ * H * g.1.val) *ᵥ v) = _
        rw [hg]⟩
    left_inv := fun g ↦ Subtype.ext (glToEquiv.apply_symm_apply g.1)
    right_inv := fun g ↦ Subtype.ext (glToEquiv.symm_apply_apply g.1)
    map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul glToEquiv.symm g₁.1 g₂.1) }

/-- Evaluation formula for `DoubledUnitary.matrixSesqIsometryGroupEquiv`: left multiplication by the
image matrix agrees with the linear isometry `g`. -/
@[simp, grind =]
theorem matrixSesqIsometryGroupEquiv_apply [StarRing E] (H : Matrix n n E)
    (g : (matrixSesqForm (starRingEnd E) H).unitaryIsometrySubgroup) (u : n → E) :
    ((matrixSesqIsometryGroupEquiv H g : GL n E) : Matrix n n E) *ᵥ u =
      (g : (n → E) ≃ₗ[E] (n → E)) u := by
  let glToEquiv : GL n E ≃* ((n → E) ≃ₗ[E] (n → E)) :=
    Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv E (n → E))
  have hglToEquiv : ∀ (M : GL n E) (w : n → E), glToEquiv M w = M.val *ᵥ w := fun M w ↦ by
    change (LinearMap.GeneralLinearGroup.generalLinearEquiv E (n → E)
      (Matrix.GeneralLinearGroup.toLin M)) w = M.val *ᵥ w
    rw [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
    change (Matrix.toLinAlgEquiv' M.val) w = M.val *ᵥ w
    rfl
  change glToEquiv (glToEquiv.symm g.1) u = g.1 u
  rw [glToEquiv.apply_symm_apply]

/-- Inverse evaluation formula for `DoubledUnitary.matrixSesqIsometryGroupEquiv`: the inverse
linear isometry acts by left multiplication by `g`. -/
@[simp, grind =]
theorem matrixSesqIsometryGroupEquiv_symm_apply [StarRing E] (H : Matrix n n E)
    (g : matrixUnitSubgroup H) (u : n → E) :
    ((matrixSesqIsometryGroupEquiv H).symm g : (n → E) ≃ₗ[E] (n → E)) u =
      ((g : GL n E) : Matrix n n E) *ᵥ u := by
  change (LinearMap.GeneralLinearGroup.generalLinearEquiv E (n → E)
    (Matrix.GeneralLinearGroup.toLin g.1)) u = g.1.val *ᵥ u
  rw [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
  rfl

end MatrixBridgeUnits

section MatrixDoubledGram

/-- Doubled block Gram matrix `fromBlocks H 0 0 (-H)` on `n ⊕ n`. -/
@[expose]
def matrixDoubledGram {E n : Type*} [Zero E] [Neg E] (H : Matrix n n E) :
    Matrix (n ⊕ n) (n ⊕ n) E :=
  Matrix.fromBlocks H 0 0 (-H)

theorem matrixDoubledGram_def {E n : Type*} [Zero E] [Neg E] (H : Matrix n n E) :
    matrixDoubledGram H = Matrix.fromBlocks H 0 0 (-H) := rfl

/-- The linear equivalence `(n ⊕ n → E) ≃ₗ[E] ((n → E) × (n → E))` identifying block vectors
with doubled-space pairs. -/
@[expose]
def matrixDoubledGramEquiv (E n : Type*) [CommRing E] :
    (n ⊕ n → E) ≃ₗ[E] ((n → E) × (n → E)) :=
  LinearEquiv.sumArrowLequivProdArrow n n E E

@[simp, grind =]
theorem matrixDoubledGramEquiv_apply {E n : Type*} [CommRing E] (u : n ⊕ n → E) :
    matrixDoubledGramEquiv E n u = (u ∘ Sum.inl, u ∘ Sum.inr) := rfl

/-- Inverse evaluation formula for `DoubledUnitary.matrixDoubledGramEquiv`. -/
@[simp, grind =]
theorem matrixDoubledGramEquiv_symm_apply {E n : Type*} [CommRing E]
    (p : (n → E) × (n → E)) :
    (matrixDoubledGramEquiv E n).symm p = Sum.elim p.1 p.2 := rfl

/-- The sesquilinear form of `matrixDoubledGram H` on `n ⊕ n → E` equals
`doubledForm (matrixSesqForm (starRingEnd E) H)` under `matrixDoubledGramEquiv E n`. -/
theorem matrixSesqForm_matrixDoubledGram {E n : Type*} [CommRing E] [StarRing E]
    [Fintype n] [DecidableEq n] (H : Matrix n n E) (u v : n ⊕ n → E) :
    matrixSesqForm (starRingEnd E) (matrixDoubledGram H) u v =
      doubledForm (matrixSesqForm (starRingEnd E) H)
        (matrixDoubledGramEquiv E n u) (matrixDoubledGramEquiv E n v) := by
  rw [matrixSesqForm_apply, matrixDoubledGramEquiv_apply, matrixDoubledGramEquiv_apply,
    doubledForm_apply, matrixSesqForm_apply, matrixSesqForm_apply, matrixDoubledGram_def]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Function.comp_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg, sub_eq_add_neg]

end MatrixDoubledGram

/-! ### 4. Concrete Witnesses over `ℚ(i)/ℚ`, `𝔽_9/𝔽_3`, and `𝔽_4/𝔽_2` -/

section ConcreteWitnesses

/-- Concrete `ℚ(i)/ℚ` witnesses for `n = 1` and `n = 2` doubled Hermitian and skew-Hermitian
spaces over `QuadraticAlgebra ℚ (-1) 0`. -/
private theorem exists_doubled_qi_witness :
    let E := QuadraticAlgebra ℚ (-1) 0
    let σ := starRingEnd E
    let B₁ := matrixSesqForm σ (1 : Matrix (Fin 1) (Fin 1) E)
    let B₂ := matrixSesqForm σ (Matrix.diagonal ![1, -1] : Matrix (Fin 2) (Fin 2) E)
    let B₁skew := (QuadraticAlgebra.omega : E) • B₁
    (doubledForm B₁).Nondegenerate ∧
      (doubledForm B₁skew).Nondegenerate ∧
      (∀ x y, star (B₁skew x y) = (-1 : E) * B₁skew y x) ∧
      (doubledForm B₂).Nondegenerate ∧
      Function.Injective (doubledIsometryEmbed B₂) ∧
      (∃ g ∈ B₁.unitaryIsometrySubgroup, g ≠ 1) ∧
      (∃ g : (Fin 1 → E) ≃ₗ[E] (Fin 1 → E), g ∉ B₁.unitaryIsometrySubgroup) := by
  extract_lets E σ B₁ B₂ B₁skew
  have _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  let H₂ : Matrix (Fin 2) (Fin 2) E := Matrix.diagonal ![1, -1]
  let iE : E := QuadraticAlgebra.omega
  have hσ : Function.Involutive σ := star_involutive
  have h1_unit : IsUnit (1 : Matrix (Fin 1) (Fin 1) E) := isUnit_one
  have h2_unit : IsUnit H₂ := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro j; fin_cases j <;> simp
  have hB₁_nd : B₁.Nondegenerate := (nondegenerate_matrixSesqForm_iff 1).mpr h1_unit
  have hB₂_nd : B₂.Nondegenerate := (nondegenerate_matrixSesqForm_iff H₂).mpr h2_unit
  have hiE_skew : σ iE = -iE := by
    change star (QuadraticAlgebra.omega : E) = -(QuadraticAlgebra.omega : E)
    ext <;> simp
  have hB₁_symm : B₁.IsSymm := by
    have h : ∀ x y, σ (B₁ x y) = 1 * B₁ y x :=
      (epsilonHermitian_matrixSesqForm_iff hσ 1 1).mpr (by simp)
    exact ⟨fun x y ↦ by simpa using h x y⟩
  have hB₁skew_herm : ∀ x y, star (B₁skew x y) = (-1 : E) * B₁skew y x := fun x y ↦ by
    change star (iE * B₁ x y) = (-1 : E) * (iE * B₁ y x)
    rw [star_mul, show star iE = -iE from hiE_skew, show star (B₁ x y) =
      B₁ y x from hB₁_symm.eq x y]
    ring
  have hB₁skew_nd : B₁skew.Nondegenerate := by
    have hi_ne : iE ≠ 0 := fun h ↦
      one_ne_zero (α := ℚ) (by simpa [iE] using congrArg QuadraticAlgebra.im h)
    exact (LinearMap.nondegenerate_smul_unit_iff B₁ (Units.mk0 iE hi_ne)).mpr hB₁_nd
  have hi2 : iE * iE = -1 := by
    change (QuadraticAlgebra.omega : E) * QuadraticAlgebra.omega = -1
    rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
    refine QuadraticAlgebra.ext ?_ ?_
    · rw [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]
    · rw [QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one]; norm_num
  let gi : (Fin 1 → E) ≃ₗ[E] (Fin 1 → E) :=
    { toFun := fun v ↦ iE • v
      invFun := fun v ↦ (-iE) • v
      map_add' := fun u v ↦ smul_add iE u v
      map_smul' := fun c u ↦ by simp [smul_smul, mul_comm]
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, neg_mul, hi2, neg_neg, one_smul]
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_neg, hi2, neg_neg, one_smul] }
  have hgi_mem : gi ∈ B₁.unitaryIsometrySubgroup := by
    intro x y
    have hgi_apply : ∀ v : Fin 1 → E, gi v = iE • v := fun _ ↦ rfl
    change matrixSesqForm σ (1 : Matrix (Fin 1) (Fin 1) E) (gi x) (gi y) =
      matrixSesqForm σ (1 : Matrix (Fin 1) (Fin 1) E) x y
    rw [matrixSesqForm_apply, matrixSesqForm_apply, hgi_apply x, hgi_apply y]
    have hcomp : σ ∘ (iE • x) = (-iE) • (σ ∘ x) := by
      funext k
      rw [Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul, hiE_skew, Pi.smul_apply,
        smul_eq_mul]
      rfl
    rw [hcomp, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmul : -iE * iE = 1 := by rw [neg_mul, hi2, neg_neg]
    calc -iE * (iE * ((σ ∘ x) ⬝ᵥ (1 *ᵥ y))) = (-iE * iE) * ((σ ∘ x) ⬝ᵥ (1 *ᵥ y)) := by ring
      _ = (σ ∘ x) ⬝ᵥ (1 *ᵥ y) := by rw [hmul, one_mul]
  have hgi_ne : gi ≠ 1 := by
    intro heq
    have h0 := congrFun (DFunLike.congr_fun heq (fun _ ↦ 1)) 0
    have hgi1 : gi (fun _ ↦ 1) 0 = iE := by change iE * 1 = iE; exact mul_one iE
    have h11 : (1 : (Fin 1 → E) ≃ₗ[E] (Fin 1 → E)) (fun _ ↦ 1) 0 = 1 := rfl
    rw [hgi1, h11] at h0
    have him := congrArg QuadraticAlgebra.im h0
    rw [show iE = QuadraticAlgebra.omega from rfl, QuadraticAlgebra.im_omega,
      QuadraticAlgebra.im_one] at him
    exact one_ne_zero him
  let g2 : (Fin 1 → E) ≃ₗ[E] (Fin 1 → E) :=
    { toFun := fun v ↦ (2 : E) • v
      invFun := fun v ↦ (2⁻¹ : E) • v
      map_add' := fun u v ↦ smul_add (2 : E) u v
      map_smul' := fun c u ↦ by simp [smul_smul, mul_comm]
      left_inv := fun v ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      right_inv := fun v ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul] }
  have hg2_not : g2 ∉ B₁.unitaryIsometrySubgroup := by
    intro hmem
    have h11 := hmem (fun _ ↦ 1) (fun _ ↦ 1)
    have hg2_1 : g2 (fun _ ↦ 1) = (2 : E) • (fun _ ↦ 1) := rfl
    change matrixSesqForm σ (1 : Matrix (Fin 1) (Fin 1) E) (g2 (fun _ ↦ 1)) (g2 (fun _ ↦ 1)) =
      matrixSesqForm σ (1 : Matrix (Fin 1) (Fin 1) E) (fun _ ↦ 1) (fun _ ↦ 1) at h11
    rw [matrixSesqForm_apply, matrixSesqForm_apply, hg2_1] at h11
    have hσ2 : σ 2 = 2 := map_ofNat σ 2
    simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      mul_one, hσ2, map_one] at h11
    have hzero : ((2 : E) * 2 - 1).re = 0 := by
      rw [sub_eq_zero.mpr h11, QuadraticAlgebra.re_zero]
    have hsplit : (2 : E) * 2 - 1 = (1 : E) + 1 + 1 := by ring
    rw [hsplit, QuadraticAlgebra.re_add, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one] at hzero
    norm_num at hzero
  exact ⟨nondegenerate_doubledForm hB₁_nd, nondegenerate_doubledForm hB₁skew_nd,
    hB₁skew_herm, nondegenerate_doubledForm hB₂_nd, doubledIsometryEmbed_injective B₂,
    ⟨gi, hgi_mem, hgi_ne⟩, ⟨g2, hg2_not⟩⟩

/-- Concrete finite-field witnesses over `𝔽_9/𝔽_3` (`QuadraticAlgebra (ZMod 3) (-1) 0`) and
`𝔽_4/𝔽_2` (`QuadraticAlgebra (ZMod 2) 1 1`) in dimension `n = 2`: star conjugation is a quadratic
involution, doubled forms are nondegenerate, `doubledIsometryEmbed` is injective, and there exist
nontrivial isometry/non-isometry pairs. -/
private theorem exists_doubled_finiteField_witness :
    ∃ (inst₃ : Fact (¬ IsSquare (-1 : ZMod 3)))
      (inst₂ : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r)),
      let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := inst₃
      let _ : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := inst₂
      let E₃ := QuadraticAlgebra (ZMod 3) (-1) 0
      let E₂ := QuadraticAlgebra (ZMod 2) 1 1
      let _ : Finite E₃ := Finite.of_equiv (ZMod 3 × ZMod 3)
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun z ↦ (z.re, z.im), fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      let _ : Finite E₂ := Finite.of_equiv (ZMod 2 × ZMod 2)
        ⟨fun p ↦ ⟨p.1, p.2⟩, fun z ↦ (z.re, z.im), fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      let B₃ := matrixSesqForm (starRingEnd E₃) (1 : Matrix (Fin 2) (Fin 2) E₃)
      let B₂ := matrixSesqForm (starRingEnd E₂) (1 : Matrix (Fin 2) (Fin 2) E₂)
      FiniteField.IsQuadraticInvolution (starRingEnd E₃) ∧
        FiniteField.IsQuadraticInvolution (starRingEnd E₂) ∧
        (doubledForm B₃).Nondegenerate ∧
        (doubledForm B₂).Nondegenerate ∧
        Function.Injective (doubledIsometryEmbed B₃) ∧
        Function.Injective (doubledIsometryEmbed B₂) ∧
        (∃ g ∈ B₃.unitaryIsometrySubgroup, g ≠ 1) ∧
        (∃ g : (Fin 2 → E₃) ≃ₗ[E₃] (Fin 2 → E₃), g ∉ B₃.unitaryIsometrySubgroup) := by
  have inst₃ : Fact (¬ IsSquare (-1 : ZMod 3)) := ⟨by decide⟩
  have inst₂ : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩
  refine ⟨inst₃, inst₂, ?_⟩
  let _ : Fact (¬ IsSquare (-1 : ZMod 3)) := inst₃
  let _ : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := inst₂
  let E₃ := QuadraticAlgebra (ZMod 3) (-1) 0
  let E₂ := QuadraticAlgebra (ZMod 2) 1 1
  let _ : Finite E₃ := Finite.of_equiv (ZMod 3 × ZMod 3)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun z ↦ (z.re, z.im), fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Finite E₂ := Finite.of_equiv (ZMod 2 × ZMod 2)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun z ↦ (z.re, z.im), fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  let B₃ := matrixSesqForm (starRingEnd E₃) (1 : Matrix (Fin 2) (Fin 2) E₃)
  let B₂ := matrixSesqForm (starRingEnd E₂) (1 : Matrix (Fin 2) (Fin 2) E₂)
  have hq₃ : FiniteField.IsQuadraticInvolution (starRingEnd E₃) :=
    FiniteField.isQuadraticInvolution_iff.mpr
      ⟨star_involutive, starRingEnd_quadraticAlgebra_ne_id (Or.inl (by decide))⟩
  have hq₂ : FiniteField.IsQuadraticInvolution (starRingEnd E₂) :=
    FiniteField.isQuadraticInvolution_iff.mpr
      ⟨star_involutive, starRingEnd_quadraticAlgebra_ne_id (Or.inr one_ne_zero)⟩
  have hB₃_nd : B₃.Nondegenerate := (nondegenerate_matrixSesqForm_iff 1).mpr isUnit_one
  have hB₂_nd : B₂.Nondegenerate := (nondegenerate_matrixSesqForm_iff 1).mpr isUnit_one
  let swap₂ : (Fin 2 → E₃) ≃ₗ[E₃] (Fin 2 → E₃) :=
    { toFun := fun v ↦ ![v 1, v 0]
      invFun := fun v ↦ ![v 1, v 0]
      map_add' := fun u v ↦ by funext i; fin_cases i <;> rfl
      map_smul' := fun c u ↦ by funext i; fin_cases i <;> rfl
      left_inv := fun v ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun v ↦ by funext i; fin_cases i <;> rfl }
  have hswap_mem : swap₂ ∈ B₃.unitaryIsometrySubgroup := by
    intro x y
    dsimp only [B₃]
    rw [matrixSesqForm_apply, matrixSesqForm_apply]
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Function.comp_apply]
    change starRingEnd E₃ (x 1) * y 1 + starRingEnd E₃ (x 0) * y 0 =
      starRingEnd E₃ (x 0) * y 0 + starRingEnd E₃ (x 1) * y 1
    ring
  have hswap_ne : swap₂ ≠ 1 := by
    intro h
    have h0 := congrFun (DFunLike.congr_fun h ![1, 0]) 0
    exact zero_ne_one (α := E₃) h0
  let shear₂ : (Fin 2 → E₃) ≃ₗ[E₃] (Fin 2 → E₃) :=
    { toFun := fun v ↦ ![v 0 + v 1, v 1]
      invFun := fun v ↦ ![v 0 - v 1, v 1]
      map_add' := fun u v ↦ by funext i; fin_cases i <;> simp [add_add_add_comm]
      map_smul' := fun c u ↦ by
        funext i; fin_cases i
        · simp; ring
        · simp
      left_inv := fun v ↦ by funext i; fin_cases i <;> simp [add_sub_cancel_right]
      right_inv := fun v ↦ by funext i; fin_cases i <;> simp [sub_add_cancel] }
  have hshear_not : shear₂ ∉ B₃.unitaryIsometrySubgroup := by
    intro hmem
    have h11 := hmem ![0, 1] ![0, 1]
    have hsh : shear₂ ![0, 1] = ![1, 1] := by funext i; fin_cases i <;> simp [shear₂]
    dsimp only [B₃] at h11
    rw [matrixSesqForm_apply, matrixSesqForm_apply, hsh] at h11
    simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_zero, mul_one, mul_zero,
      zero_add] at h11
    have h10 : (1 : E₃) = 0 := by linear_combination h11
    exact one_ne_zero h10
  exact ⟨hq₃, hq₂, nondegenerate_doubledForm hB₃_nd, nondegenerate_doubledForm hB₂_nd,
    doubledIsometryEmbed_injective B₃, doubledIsometryEmbed_injective B₂,
    ⟨swap₂, hswap_mem, hswap_ne⟩, ⟨shear₂, hshear_not⟩⟩

end ConcreteWitnesses

end DoubledUnitary

end PaperLib
