/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.DoubledSpace
public import PaperLib.RepresentationTheory.ClassicalGroups.DoubledUnitary.EpsilonWitt
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.SesquilinearForm.Separating

/-!
# Diagonal Lagrangians, Split Polarization, and Siegel Parabolic Decomposition

This module develops Lagrangian submodules for nondegenerate $\varepsilon$-Hermitian spaces and the
split hyperbolic polarization of the doubled space $W_{\mathrm{doubled}} = W \oplus (-W)$.

## Main definitions

* `PaperLib.DoubledUnitary.IsSesqLagrangian`, `PaperLib.DoubledUnitary.LagrSubmodule`,
  `PaperLib.DoubledUnitary.unitaryIsometrySubgroupCongr`: Lagrangian submodules and conjugation.
* `PaperLib.DoubledUnitary.diagSubmodule`, `PaperLib.DoubledUnitary.antiDiagSubmodule`,
  `PaperLib.DoubledUnitary.diagLagr`, `PaperLib.DoubledUnitary.antiDiagLagr`,
  `PaperLib.DoubledUnitary.doubledPolarizationEquiv`: diagonal/anti-diagonal Lagrangians and
  split hyperbolic polarization.
* `PaperLib.DoubledUnitary.lagrStabilizer`, `PaperLib.DoubledUnitary.siegelParabolic`,
  `PaperLib.DoubledUnitary.diagSiegelParabolic`, `PaperLib.DoubledUnitary.siegelLeviProj`,
  `PaperLib.DoubledUnitary.skewAdjointEnd`, `PaperLib.DoubledUnitary.siegelLeviAction`,
  `PaperLib.DoubledUnitary.hypLeviHom`, `PaperLib.DoubledUnitary.hypUnipotentHom`,
  `PaperLib.DoubledUnitary.siegelLeviHom`, `PaperLib.DoubledUnitary.siegelUnipotentHom`,
  `PaperLib.DoubledUnitary.siegelUnipotentSubgroup`,
  `PaperLib.DoubledUnitary.siegelParabolicEquivSemidirect`: Siegel parabolic and Levi--unipotent
  semidirect product decomposition $P_S \cong N_S \rtimes M_S$.

## Main results

* `PaperLib.DoubledUnitary.isSesqLagrangian_iff_isotropic_and_two_mul_finrank`,
  `PaperLib.DoubledUnitary.exists_unitaryIsometrySubgroup_smul_eq_of_lagr`,
  `PaperLib.DoubledUnitary.exists_unitaryIsometrySubgroup_smul_pair_eq_of_isCompl`: dimension
  criterion and Witt transitivity on Lagrangians and complementary pairs.
* `PaperLib.DoubledUnitary.doubledIsometryEmbed_smul_diagLagr_eq_self_iff`,
  `PaperLib.DoubledUnitary.doubledIsometryEmbed_smul_antiDiagLagr_eq_self_iff`,
  `PaperLib.DoubledUnitary.isCompl_diagSubmodule_antiDiagSubmodule`,
  `PaperLib.DoubledUnitary.antiDiagSubmodule_eq_diagSubmodule_of_two_eq_zero`,
  `PaperLib.DoubledUnitary.doubledForm_doubledPolarizationEquiv`: diagonal stabilizers,
  complementarity, characteristic-`2` collapse, and split polarization isometry.
* `PaperLib.DoubledUnitary.siegelLeviProj_siegelLeviHom`,
  `PaperLib.DoubledUnitary.siegelLeviProj_siegelUnipotentHom`,
  `PaperLib.DoubledUnitary.siegelLeviHom_conj_siegelUnipotentHom`: Levi/unipotent splitting API.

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

namespace DoubledUnitary

/-! ### 1. Sesquilinear Lagrangians and Witt Transitivity -/

section LagrangianSubmodules

variable {E V : Type*}

/-- A submodule `L ≤ V` is **Lagrangian** for a sesquilinear form `B : V →ₛₗ[σ] V →ₗ[E] E`
if `L = L.orthogonalBilin B`. -/
@[expose]
def IsSesqLagrangian [CommSemiring E] [AddCommMonoid V] [Module E V] {σ : E →+* E}
    (B : V →ₛₗ[σ] V →ₗ[E] E) (L : Submodule E V) : Prop :=
  L = L.orthogonalBilin B

theorem isSesqLagrangian_def [CommSemiring E] [AddCommMonoid V] [Module E V] {σ : E →+* E}
    (B : V →ₛₗ[σ] V →ₗ[E] E) (L : Submodule E V) :
    IsSesqLagrangian B L = (L = L.orthogonalBilin B) := rfl

theorem isSesqLagrangian_iff [CommSemiring E] [AddCommMonoid V] [Module E V] {σ : E →+* E}
    {B : V →ₛₗ[σ] V →ₗ[E] E} {L : Submodule E V} :
    IsSesqLagrangian B L ↔ L.IsIsotropic B ∧ L.orthogonalBilin B ≤ L := by
  rw [isSesqLagrangian_def, Submodule.isIsotropic_iff]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h₁, h₂⟩ ↦ le_antisymm h₁ h₂⟩

theorem IsSesqLagrangian.orthogonalBilin_eq [CommSemiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} {L : Submodule E V} (hL : IsSesqLagrangian B L) :
    L.orthogonalBilin B = L := hL.symm

theorem IsSesqLagrangian.isIsotropic [CommSemiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} {L : Submodule E V} (hL : IsSesqLagrangian B L) :
    L.IsIsotropic B := (isSesqLagrangian_iff.mp hL).1

theorem IsSesqLagrangian.le_orthogonalBilin [CommSemiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} {L : Submodule E V} (hL : IsSesqLagrangian B L) :
    L ≤ L.orthogonalBilin B := hL.le

/-- Every Lagrangian submodule `L` is maximal isotropic: any isotropic `L' ≥ L` equals `L`. -/
theorem IsSesqLagrangian.maximal_isotropic [CommSemiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} {B : V →ₛₗ[σ] V →ₗ[E] E} {L L' : Submodule E V}
    (hL : IsSesqLagrangian B L) (hLL' : L ≤ L') (hiso : L'.IsIsotropic B) : L' = L :=
  le_antisymm ((Submodule.isIsotropic_iff.mp hiso).trans
    ((Submodule.orthogonalBilin_le hLL').trans hL.ge)) hLL'

/-- Dimension criterion for Lagrangians: over a star-ring field `E` and nondegenerate
`B : V →ₗ⋆[E] V →ₗ[E] E`, `IsSesqLagrangian B L` holds iff `L.IsIsotropic B` and
`2 * finrank E L = finrank E V`. -/
theorem isSesqLagrangian_iff_isotropic_and_two_mul_finrank [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} (hnd : B.Nondegenerate)
    (L : Submodule E V) :
    IsSesqLagrangian B L ↔ L.IsIsotropic B ∧ 2 * Module.finrank E L = Module.finrank E V := by
  have hsum := Submodule.finrank_add_finrank_orthogonalBilin_star hnd L
  rw [isSesqLagrangian_def, Submodule.isIsotropic_iff]
  constructor
  · intro h; refine ⟨h.le, ?_⟩; rw [← h] at hsum; omega
  · rintro ⟨hiso, hdim⟩; exact Submodule.eq_of_le_of_finrank_eq hiso (by omega)

theorem IsSesqLagrangian.two_mul_finrank_eq [Field E] [StarRing E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} (hnd : B.Nondegenerate)
    {L : Submodule E V} (hL : IsSesqLagrangian B L) :
    2 * Module.finrank E L = Module.finrank E V :=
  ((isSesqLagrangian_iff_isotropic_and_two_mul_finrank hnd L).mp hL).2

/-- A linear equivalence preserving sesquilinear forms maps orthogonal complements to orthogonal
complements. -/
theorem map_orthogonalBilin_of_linearEquiv [CommSemiring E] [AddCommMonoid V] [Module E V]
    {V₂ : Type*} [AddCommMonoid V₂] [Module E V₂] {σ : E →+* E}
    {B₁ : V →ₛₗ[σ] V →ₗ[E] E} {B₂ : V₂ →ₛₗ[σ] V₂ →ₗ[E] E}
    (e : V ≃ₗ[E] V₂) (he : ∀ x y : V, B₂ (e x) (e y) = B₁ x y) (X : Submodule E V) :
    (X.orthogonalBilin B₁).map e.toLinearMap =
      (X.map e.toLinearMap).orthogonalBilin B₂ := by
  ext w; simp only [Submodule.mem_map, Submodule.mem_orthogonalBilin, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨v, hv, rfl⟩ y ⟨x, hx, rfl⟩; exact (he x v).trans (hv x hx)
  · intro hw; refine ⟨e.symm w, fun x hx ↦ ?_, e.apply_symm_apply w⟩
    have h₁ := hw (e x) ⟨x, hx, rfl⟩; have h₂ := he x (e.symm w)
    rw [e.apply_symm_apply] at h₂; exact h₂.symm.trans h₁

/-- A linear equivalence preserving sesquilinear forms preserves `IsSesqLagrangian`. -/
theorem isSesqLagrangian_map_of_linearEquiv [CommSemiring E] [AddCommMonoid V] [Module E V]
    {V₂ : Type*} [AddCommMonoid V₂] [Module E V₂] {σ : E →+* E}
    {B₁ : V →ₛₗ[σ] V →ₗ[E] E} {B₂ : V₂ →ₛₗ[σ] V₂ →ₗ[E] E}
    (e : V ≃ₗ[E] V₂) (he : ∀ x y : V, B₂ (e x) (e y) = B₁ x y)
    {L : Submodule E V} (hL : IsSesqLagrangian B₁ L) :
    IsSesqLagrangian B₂ (L.map e.toLinearMap) := by
  rw [isSesqLagrangian_def, ← map_orthogonalBilin_of_linearEquiv e he L, hL.orthogonalBilin_eq]

/-- The type of **Lagrangian submodules** `L ≤ V` satisfying `L = L.orthogonalBilin B`. -/
structure LagrSubmodule {E V : Type*} [CommSemiring E] [AddCommMonoid V] [Module E V]
    {σ : E →+* E} (B : V →ₛₗ[σ] V →ₗ[E] E) where
  /-- The underlying submodule of `V`. -/
  toSubmodule : Submodule E V
  /-- Self-orthogonality witness `L = L.orthogonalBilin B`. -/
  isLagrangian' : IsSesqLagrangian B toSubmodule

namespace LagrSubmodule

section

variable {E V : Type*} [CommSemiring E] [AddCommMonoid V] [Module E V]
  {σ : E →+* E} {B B₁ : V →ₛₗ[σ] V →ₗ[E] E}

/-- Canonical coercion from `LagrSubmodule B` to `Set V` via `toSubmodule`. -/
instance : SetLike (LagrSubmodule B) V where
  coe L := L.toSubmodule
  coe_injective L₁ L₂ h := by cases L₁; cases L₂; congr; exact SetLike.coe_injective h

@[ext]
theorem ext {L₁ L₂ : LagrSubmodule B} (h : L₁.toSubmodule = L₂.toSubmodule) : L₁ = L₂ := by
  cases L₁; cases L₂; cases h; rfl

theorem mem_coe {L : LagrSubmodule B} {v : V} : v ∈ (L : Set V) ↔ v ∈ L.toSubmodule := Iff.rfl

@[simp, grind =]
theorem mem_mk {S : Submodule E V} (hS : IsSesqLagrangian B S) {v : V} :
    v ∈ mk S hS ↔ v ∈ S := Iff.rfl

theorem isSesqLagrangian (L : LagrSubmodule B) : IsSesqLagrangian B L.toSubmodule := L.isLagrangian'

theorem isIsotropic (L : LagrSubmodule B) : L.toSubmodule.IsIsotropic B :=
  L.isLagrangian'.isIsotropic

theorem orthogonalBilin_eq (L : LagrSubmodule B) : L.toSubmodule.orthogonalBilin B =
    L.toSubmodule :=
  L.isLagrangian'.orthogonalBilin_eq

/-- Transport a `LagrSubmodule B₁` along a form-preserving linear equivalence. -/
@[expose]
def map {V₂ : Type*} [AddCommMonoid V₂] [Module E V₂] {B₂ : V₂ →ₛₗ[σ] V₂ →ₗ[E] E}
    (e : V ≃ₗ[E] V₂) (he : ∀ x y : V, B₂ (e x) (e y) = B₁ x y)
    (L : LagrSubmodule B₁) : LagrSubmodule B₂ :=
  ⟨L.toSubmodule.map e.toLinearMap, isSesqLagrangian_map_of_linearEquiv e he L.isLagrangian'⟩

@[simp, grind =]
theorem toSubmodule_map {V₂ : Type*} [AddCommMonoid V₂] [Module E V₂]
    {B₂ : V₂ →ₛₗ[σ] V₂ →ₗ[E] E} (e : V ≃ₗ[E] V₂) (he : ∀ x y : V, B₂ (e x) (e y) = B₁ x y)
    (L : LagrSubmodule B₁) :
    (L.map e he).toSubmodule = L.toSubmodule.map e.toLinearMap := rfl

end

theorem two_mul_finrank_eq {E V : Type*} [Field E] [StarRing E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} (hnd : B.Nondegenerate)
    (L : LagrSubmodule B) :
    2 * Module.finrank E L.toSubmodule = Module.finrank E V :=
  L.isSesqLagrangian.two_mul_finrank_eq hnd

section

variable {E V : Type*} [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
  {B : V →ₗ⋆[E] V →ₗ[E] E}

/-- Action of the canonical unitary isometry subgroup `B.unitaryIsometrySubgroup` on
`LagrSubmodule B`. -/
instance : MulAction B.unitaryIsometrySubgroup (LagrSubmodule B) where
  smul g L :=
    ⟨L.toSubmodule.map (g : V ≃ₗ[E] V).toLinearMap, by
      rw [isSesqLagrangian_def, ← Submodule.map_orthogonalBilin_eq g.2 L.toSubmodule,
        L.orthogonalBilin_eq]⟩
  one_smul L := ext (by
    change L.toSubmodule.map LinearMap.id = L.toSubmodule
    exact Submodule.map_id _)
  mul_smul g₁ g₂ L := ext (by
    change L.toSubmodule.map ((g₁.1 * g₂.1 : V ≃ₗ[E] V).toLinearMap) =
      (L.toSubmodule.map g₂.1.toLinearMap).map g₁.1.toLinearMap
    rw [← Submodule.map_comp]
    rfl)

@[simp, grind =]
theorem toSubmodule_smul (g : B.unitaryIsometrySubgroup) (L : LagrSubmodule B) :
    (g • L).toSubmodule = L.toSubmodule.map (g : V ≃ₗ[E] V).toLinearMap := rfl

@[simp, grind =]
theorem mem_smul_iff (g : B.unitaryIsometrySubgroup) (L : LagrSubmodule B) (v : V) :
    v ∈ g • L ↔ (g : V ≃ₗ[E] V).symm v ∈ L := by
  change v ∈ L.toSubmodule.map (g : V ≃ₗ[E] V).toLinearMap ↔ (g : V ≃ₗ[E] V).symm v ∈ L.toSubmodule
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro hw
    exact ⟨(g : V ≃ₗ[E] V).symm v, hw, (g : V ≃ₗ[E] V).apply_symm_apply v⟩

end

end LagrSubmodule

/-- Conjugation isomorphism `B₁.unitaryIsometrySubgroup ≃* B₂.unitaryIsometrySubgroup` induced by
a form-preserving linear equivalence `e : V ≃ₗ[E] V₂`, sending `g ↦ e ∘ g ∘ e⁻¹`. -/
@[expose]
def unitaryIsometrySubgroupCongr [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
    {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
    {B₁ : V →ₗ⋆[E] V →ₗ[E] E} {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (e : V ≃ₗ[E] V₂) (he : ∀ x y : V, B₂ (e x) (e y) = B₁ x y) :
    B₁.unitaryIsometrySubgroup ≃* B₂.unitaryIsometrySubgroup where
  toFun g :=
    ⟨e.symm.trans (g.1.trans e), fun x y ↦ by
      have hg := (LinearMap.mem_unitaryIsometrySubgroup_iff.mp g.2) (e.symm x) (e.symm y)
      calc B₂ (e (g.1 (e.symm x))) (e (g.1 (e.symm y)))
          = B₁ (g.1 (e.symm x)) (g.1 (e.symm y)) := he _ _
        _ = B₁ (e.symm x) (e.symm y) := hg
        _ = B₂ (e (e.symm x)) (e (e.symm y)) := (he _ _).symm
        _ = B₂ x y := by rw [e.apply_symm_apply, e.apply_symm_apply]⟩
  invFun h :=
    ⟨e.trans (h.1.trans e.symm), fun x y ↦ by
      have hh := (LinearMap.mem_unitaryIsometrySubgroup_iff.mp h.2) (e x) (e y)
      calc B₁ (e.symm (h.1 (e x))) (e.symm (h.1 (e y)))
          = B₂ (h.1 (e x)) (h.1 (e y)) := (he _ _).symm.trans (by
              rw [e.apply_symm_apply, e.apply_symm_apply])
        _ = B₂ (e x) (e y) := hh
        _ = B₁ x y := he x y⟩
  left_inv g := by
    ext x; change e.symm (e (g.1 (e.symm (e x)))) = g.1 x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv h := by
    ext x; change e (e.symm (h.1 (e (e.symm x)))) = h.1 x
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' g₁ g₂ := by
    ext x; change e (g₁.1 (g₂.1 (e.symm x))) = e (g₁.1 (e.symm (e (g₂.1 (e.symm x)))))
    rw [e.symm_apply_apply]

@[simp, grind =]
theorem unitaryIsometrySubgroupCongr_apply [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
    {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
    {B₁ : V →ₗ⋆[E] V →ₗ[E] E} {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (e : V ≃ₗ[E] V₂) (he : ∀ x y : V, B₂ (e x) (e y) = B₁ x y)
    (g : B₁.unitaryIsometrySubgroup) (x : V₂) :
    (unitaryIsometrySubgroupCongr e he g : V₂ ≃ₗ[E] V₂) x = e (g.1 (e.symm x)) := rfl

@[simp]
theorem unitaryIsometrySubgroupCongr_smul_map [CommRing E] [StarRing E] [AddCommGroup V]
    [Module E V] {V₂ : Type*} [AddCommGroup V₂] [Module E V₂]
    {B₁ : V →ₗ⋆[E] V →ₗ[E] E} {B₂ : V₂ →ₗ⋆[E] V₂ →ₗ[E] E}
    (e : V ≃ₗ[E] V₂) (he : ∀ x y : V, B₂ (e x) (e y) = B₁ x y)
    (g : B₁.unitaryIsometrySubgroup) (L : LagrSubmodule B₁) :
    (unitaryIsometrySubgroupCongr e he g) • (L.map e he) = (g • L).map e he := by
  refine LagrSubmodule.ext (Submodule.ext fun v ↦ ?_)
  simp only [LagrSubmodule.toSubmodule_smul, LagrSubmodule.toSubmodule_map, Submodule.mem_map,
    LinearEquiv.coe_coe, unitaryIsometrySubgroupCongr_apply]
  constructor
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨g.1 y, ⟨y, hy, rfl⟩, by rw [e.symm_apply_apply]⟩
  · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, by rw [e.symm_apply_apply]⟩

/-- **Witt transitivity on Lagrangians**: over any star-ring field `E` with `starRingEnd E ≠ id`,
any nondegenerate `ε`-Hermitian space `(V, B)` (`star ε * ε = 1`) admits an isometry mapping any
Lagrangian `L₁` onto any Lagrangian `L₂`. -/
theorem exists_unitaryIsometrySubgroup_smul_eq_of_lagr [Field E] [StarRing E] [AddCommGroup V]
    [Module E V] [FiniteDimensional E V] (hσne : starRingEnd E ≠ RingHom.id E)
    {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E} (hB : ∀ x y : V, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (hnd : B.Nondegenerate) (L₁ L₂ : LagrSubmodule B) :
    ∃ g : B.unitaryIsometrySubgroup, g • L₁ = L₂ := by
  have hdim : Module.finrank E L₁.toSubmodule = Module.finrank E L₂.toSubmodule := by
    have h₁ := L₁.two_mul_finrank_eq hnd
    have h₂ := L₂.two_mul_finrank_eq hnd
    omega
  let e : L₁.toSubmodule ≃ₗ[E] L₂.toSubmodule := LinearEquiv.ofFinrankEq _ _ hdim
  let f : L₁.toSubmodule →ₗ[E] V := L₂.toSubmodule.subtype.comp e.toLinearMap
  have hf : Function.Injective f := L₂.toSubmodule.injective_subtype.comp e.injective
  have hfB : ∀ x y : L₁.toSubmodule, B (f x) (f y) = B x y := fun x y ↦ by
    have h₁ : B (x : V) (y : V) = 0 := Submodule.mem_orthogonalBilin.mp (L₁.isIsotropic y.2) x x.2
    have h₂ : B (f x) (f y) = 0 :=
      Submodule.mem_orthogonalBilin.mp (L₂.isIsotropic (e y).2) (e x) (e x).2
    exact h₂.trans h₁.symm
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_unitaryIsometrySubgroup_extend_of_epsilonHermitian hσne hB hε hnd
    f hf hfB
  refine ⟨⟨Φ, hΦ⟩, LagrSubmodule.ext (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · rintro w ⟨x, hx, rfl⟩
    have hx' : Φ x = e ⟨x, hx⟩ := hΦf ⟨x, hx⟩
    change Φ x ∈ L₂.toSubmodule
    rw [hx']; exact (e ⟨x, hx⟩).2
  · simpa [LagrSubmodule.toSubmodule_smul, LinearEquiv.finrank_map_eq] using hdim

/-- **Transitivity on complementary Lagrangian pairs**: over any star-ring field `E`, any two
complementary pairs of Lagrangians `(L₁, M₁)` and `(L₂, M₂)` in a finite-dimensional nondegenerate
`ε`-Hermitian space `(V, B)` (`star ε * ε = 1`) are conjugate under
`B.unitaryIsometrySubgroup`. -/
theorem exists_unitaryIsometrySubgroup_smul_pair_eq_of_isCompl [Field E] [StarRing E]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] {B : V →ₗ⋆[E] V →ₗ[E] E} {ε : E}
    (hB : ∀ x y : V, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (hnd : B.Nondegenerate)
    {L₁ M₁ L₂ M₂ : LagrSubmodule B} (hc₁ : IsCompl L₁.toSubmodule M₁.toSubmodule)
    (hc₂ : IsCompl L₂.toSubmodule M₂.toSubmodule) :
    ∃ g : B.unitaryIsometrySubgroup, g • L₁ = L₂ ∧ g • M₁ = M₂ := by
  have hdimL : Module.finrank E L₁.toSubmodule = Module.finrank E L₂.toSubmodule := by
    have h1 := L₁.two_mul_finrank_eq hnd; have h2 := L₂.two_mul_finrank_eq hnd; omega
  have hdimM₁ : Module.finrank E M₁.toSubmodule = Module.finrank E L₁.toSubmodule := by
    have hs := Submodule.finrank_add_eq_of_isCompl hc₁; have h1 := L₁.two_mul_finrank_eq hnd; omega
  have hdimM₂ : Module.finrank E M₂.toSubmodule = Module.finrank E L₂.toSubmodule := by
    have hs := Submodule.finrank_add_eq_of_isCompl hc₂; have h2 := L₂.two_mul_finrank_eq hnd; omega
  let d : ℕ := Module.finrank E L₁.toSubmodule
  let b₁ : Module.Basis (Fin d) E L₁.toSubmodule := Module.finBasis E L₁.toSubmodule
  let f₁ : L₁.toSubmodule ≃ₗ[E] L₂.toSubmodule := LinearEquiv.ofFinrankEq _ _ hdimL
  let b₂ : Module.Basis (Fin d) E L₂.toSubmodule := b₁.map f₁
  let ev (L M : LagrSubmodule B) (b : Module.Basis (Fin d) E L.toSubmodule) :
      M.toSubmodule →ₗ[E] (Fin d → E) :=
    { toFun := fun m i ↦ B (b i : V) (m : V)
      map_add' := fun m₁ m₂ ↦ by funext i; exact map_add (B (b i : V)) (m₁ : V) (m₂ : V)
      map_smul' := fun c m ↦ by funext i; exact map_smul (B (b i : V)) c (m : V) }
  have hev_inj (L M : LagrSubmodule B) (hc : IsCompl L.toSubmodule M.toSubmodule)
      (b : Module.Basis (Fin d) E L.toSubmodule) : Function.Injective (ev L M b) := by
    rw [injective_iff_map_eq_zero]; intro m hm
    have horth : (m : V) ∈ L.toSubmodule.orthogonalBilin B := by
      rw [Submodule.mem_orthogonalBilin]; intro l hl
      have hl' : (l : V) = ∑ i : Fin d, b.repr ⟨l, hl⟩ i • (b i : V) :=
        (congrArg Subtype.val (b.sum_repr ⟨l, hl⟩).symm).trans (by rw [Submodule.coe_sum]; rfl)
      rw [hl', map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : B (b i : V) (m : V) = 0 := congrFun hm i
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hi, mul_zero]
    rw [L.orthogonalBilin_eq] at horth
    have hbot : (m : V) ∈ L.toSubmodule ⊓ M.toSubmodule := ⟨horth, m.2⟩
    rw [hc.inf_eq_bot, Submodule.mem_bot] at hbot; exact Subtype.ext hbot
  let evEquiv₁ : M₁.toSubmodule ≃ₗ[E] (Fin d → E) :=
    (ev L₁ M₁ b₁).linearEquivOfInjective (hev_inj L₁ M₁ hc₁ b₁)
      (by rw [hdimM₁, Module.finrank_fin_fun])
  let evEquiv₂ : M₂.toSubmodule ≃ₗ[E] (Fin d → E) :=
    (ev L₂ M₂ b₂).linearEquivOfInjective (hev_inj L₂ M₂ hc₂ b₂)
      (by rw [hdimM₂, ← hdimL, Module.finrank_fin_fun])
  let f₂ : M₁.toSubmodule ≃ₗ[E] M₂.toSubmodule := evEquiv₁.trans evEquiv₂.symm
  have hpair_eq : ∀ (l : L₁.toSubmodule) (m : M₁.toSubmodule),
      B (f₁ l) (f₂ m) = B l m := fun l m ↦ by
    have hbasis : ∀ i : Fin d, B (f₁ (b₁ i)) (f₂ m) = B (b₁ i) m := fun i ↦
      congrFun (evEquiv₂.apply_symm_apply (evEquiv₁ m)) i
    have hl_val : (l : V) = ∑ i : Fin d, b₁.repr l i • (b₁ i : V) :=
      (congrArg Subtype.val (b₁.sum_repr l).symm).trans (by rw [Submodule.coe_sum]; rfl)
    have hfl_val : (f₁ l : V) = ∑ i : Fin d, b₁.repr l i • (f₁ (b₁ i) : V) := by
      have h : f₁ l = ∑ i : Fin d, b₁.repr l i • f₁ (b₁ i) := by
        calc f₁ l = f₁ (∑ i : Fin d, b₁.repr l i • b₁ i) := congrArg f₁ (b₁.sum_repr l).symm
          _ = ∑ i : Fin d, b₁.repr l i • f₁ (b₁ i) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ f₁.map_smul _ _
      exact (congrArg Subtype.val h).trans (by rw [Submodule.coe_sum]; rfl)
    rw [hfl_val, hl_val, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, hbasis i]
  let c₁ : (L₁.toSubmodule × M₁.toSubmodule) ≃ₗ[E] V := Submodule.prodEquivOfIsCompl _ _ hc₁
  let c₂ : (L₂.toSubmodule × M₂.toSubmodule) ≃ₗ[E] V := Submodule.prodEquivOfIsCompl _ _ hc₂
  let g : V ≃ₗ[E] V := c₁.symm.trans ((f₁.prodCongr f₂).trans c₂)
  have hg_split : ∀ (l : L₁.toSubmodule) (m : M₁.toSubmodule),
      g (l + m) = f₁ l + f₂ m := fun l m ↦ by
    have hc1_lm : c₁ (l, m) = (l : V) + m := rfl
    change c₂ ((f₁.prodCongr f₂) (c₁.symm ((l : V) + m))) = (f₁ l : V) + f₂ m
    rw [← hc1_lm, c₁.symm_apply_apply]; rfl
  have hg_mem : g ∈ B.unitaryIsometrySubgroup := by
    rw [LinearMap.mem_unitaryIsometrySubgroup_iff]; intro x y
    rcases c₁.surjective x with ⟨⟨l₁, m₁⟩, rfl⟩
    rcases c₁.surjective y with ⟨⟨l₁', m₁'⟩, rfl⟩
    change B (g (l₁ + m₁)) (g (l₁' + m₁')) = B (l₁ + m₁) (l₁' + m₁')
    rw [hg_split l₁ m₁, hg_split l₁' m₁']; simp only [map_add, LinearMap.add_apply]
    have hl_eq : B (f₁ l₁) (f₁ l₁') = B l₁ l₁' :=
      (Submodule.mem_orthogonalBilin.mp (L₂.isIsotropic (f₁ l₁').2) (f₁ l₁) (f₁ l₁).2).trans
        (Submodule.mem_orthogonalBilin.mp (L₁.isIsotropic l₁'.2) l₁ l₁.2).symm
    have hm_eq : B (f₂ m₁) (f₂ m₁') = B m₁ m₁' :=
      (Submodule.mem_orthogonalBilin.mp (M₂.isIsotropic (f₂ m₁').2) (f₂ m₁) (f₂ m₁).2).trans
        (Submodule.mem_orthogonalBilin.mp (M₁.isIsotropic m₁'.2) m₁ m₁.2).symm
    have hml_eq : B (f₂ m₁) (f₁ l₁') = B m₁ l₁' := by
      rw [apply_eq_star_mul_of_epsilonHermitian hB hε (f₂ m₁ : V) (f₁ l₁' : V),
        apply_eq_star_mul_of_epsilonHermitian hB hε (m₁ : V) (l₁' : V), hpair_eq l₁' m₁]
    rw [hl_eq, hpair_eq l₁ m₁', hml_eq, hm_eq]
  refine ⟨⟨g, hg_mem⟩, LagrSubmodule.ext ?_, LagrSubmodule.ext ?_⟩
  · ext v; simp only [LagrSubmodule.toSubmodule_smul, Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, fun hv ↦ ⟨(f₁.symm ⟨v, hv⟩ : V), (f₁.symm ⟨v, hv⟩).2, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      have h0 := hg_split ⟨w, hw⟩ 0
      simp only [ZeroMemClass.coe_zero, add_zero, map_zero] at h0
      rw [show g w = f₁ ⟨w, hw⟩ from h0]; exact (f₁ ⟨w, hw⟩).2
    · simpa [f₁.apply_symm_apply] using hg_split (f₁.symm ⟨v, hv⟩) 0
  · ext v; simp only [LagrSubmodule.toSubmodule_smul, Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨?_, fun hv ↦ ⟨(f₂.symm ⟨v, hv⟩ : V), (f₂.symm ⟨v, hv⟩).2, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩
      have h0 := hg_split 0 ⟨w, hw⟩
      simp only [ZeroMemClass.coe_zero, zero_add, map_zero] at h0
      rw [show g w = f₂ ⟨w, hw⟩ from h0]; exact (f₂ ⟨w, hw⟩).2
    · simpa [f₂.apply_symm_apply] using hg_split 0 (f₂.symm ⟨v, hv⟩)

end LagrangianSubmodules

/-! ### 2. Diagonal and Anti-Diagonal Lagrangians and Split Hyperbolic Polarization -/

section DiagonalAntiDiagonal

variable {E W : Type*}

/-- The diagonal submodule `W^Δ = {(w, w) | w ∈ W} ≤ W × W`. -/
@[expose]
def diagSubmodule (E W : Type*) [CommSemiring E] [AddCommMonoid W] [Module E W] :
    Submodule E (W × W) :=
  LinearMap.range ((LinearMap.id : W →ₗ[E] W).prod LinearMap.id)

/-- The anti-diagonal submodule `W^∇ = {(w, -w) | w ∈ W} ≤ W × W`. -/
@[expose]
def antiDiagSubmodule (E W : Type*) [CommRing E] [AddCommGroup W] [Module E W] :
    Submodule E (W × W) :=
  LinearMap.range ((LinearMap.id : W →ₗ[E] W).prod (-LinearMap.id))

theorem diagSubmodule_def (E W : Type*) [CommSemiring E] [AddCommMonoid W] [Module E W] :
    diagSubmodule E W = LinearMap.range ((LinearMap.id : W →ₗ[E] W).prod LinearMap.id) := rfl

theorem antiDiagSubmodule_def (E W : Type*) [CommRing E] [AddCommGroup W] [Module E W] :
    antiDiagSubmodule E W =
      LinearMap.range ((LinearMap.id : W →ₗ[E] W).prod (-LinearMap.id)) := rfl

@[simp, grind =]
theorem mem_diagSubmodule_iff [CommSemiring E] [AddCommMonoid W] [Module E W] {u : W × W} :
    u ∈ diagSubmodule E W ↔ u.1 = u.2 :=
  ⟨fun ⟨w, hw⟩ ↦ by cases hw; rfl, fun h ↦ ⟨u.1, Prod.ext rfl (by simp [h])⟩⟩

@[simp, grind =]
theorem mem_antiDiagSubmodule_iff [CommRing E] [AddCommGroup W] [Module E W] {u : W × W} :
    u ∈ antiDiagSubmodule E W ↔ u.1 = -u.2 :=
  ⟨fun ⟨w, hw⟩ ↦ by cases hw; exact (neg_neg w).symm,
    fun h ↦ ⟨u.1, Prod.ext rfl (by simp [h])⟩⟩

theorem mem_antiDiagSubmodule_iff_add_eq_zero [CommRing E] [AddCommGroup W] [Module E W]
    {u : W × W} : u ∈ antiDiagSubmodule E W ↔ u.1 + u.2 = 0 := by
  rw [mem_antiDiagSubmodule_iff, eq_neg_iff_add_eq_zero]

/-- `W^Δ` is always isotropic for `doubledForm B`. -/
theorem isIsotropic_diagSubmodule [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) : (diagSubmodule E W).IsIsotropic (doubledForm B) := by
  rw [Submodule.isIsotropic_iff]; intro x hx y hy
  rw [mem_diagSubmodule_iff] at hx hy; change doubledForm B y x = 0
  rw [doubledForm_apply, hx, hy, sub_self]

/-- `W^∇` is always isotropic for `doubledForm B`. -/
theorem isIsotropic_antiDiagSubmodule [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) : (antiDiagSubmodule E W).IsIsotropic (doubledForm B) := by
  rw [Submodule.isIsotropic_iff]; intro x hx y hy
  rw [mem_antiDiagSubmodule_iff] at hx hy; change doubledForm B y x = 0
  rw [doubledForm_apply, hy, hx]; simp only [map_neg, LinearMap.neg_apply, neg_neg, sub_self]

/-- Under `doubledForm B` with `B.SeparatingRight`, `W^Δ` is Lagrangian. -/
theorem isSesqLagrangian_diagSubmodule [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (hsep : B.SeparatingRight) :
    IsSesqLagrangian (doubledForm B) (diagSubmodule E W) := by
  rw [isSesqLagrangian_iff]; refine ⟨isIsotropic_diagSubmodule B, ?_⟩
  rintro ⟨u₁, u₂⟩ hu; rw [Submodule.mem_orthogonalBilin] at hu; rw [mem_diagSubmodule_iff]
  refine sub_eq_zero.mp (hsep (u₁ - u₂) fun w ↦ ?_)
  simpa [doubledForm_apply, map_sub] using hu (w, w) (mem_diagSubmodule_iff.mpr rfl)

/-- Under `doubledForm B` with `B.SeparatingRight`, `W^∇` is Lagrangian. -/
theorem isSesqLagrangian_antiDiagSubmodule [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    {B : W →ₗ⋆[E] W →ₗ[E] E} (hsep : B.SeparatingRight) :
    IsSesqLagrangian (doubledForm B) (antiDiagSubmodule E W) := by
  rw [isSesqLagrangian_iff]; refine ⟨isIsotropic_antiDiagSubmodule B, ?_⟩
  rintro ⟨u₁, u₂⟩ hu; rw [Submodule.mem_orthogonalBilin] at hu
  rw [mem_antiDiagSubmodule_iff_add_eq_zero]; refine hsep (u₁ + u₂) fun w ↦ ?_
  simpa [doubledForm_apply, map_neg, LinearMap.neg_apply, sub_neg_eq_add, map_add] using
    hu (w, -w) (mem_antiDiagSubmodule_iff.mpr (neg_neg w).symm)

/-- The diagonal Lagrangian `W^Δ` as a `LagrSubmodule (doubledForm B)`. -/
@[expose]
def diagLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) : LagrSubmodule (doubledForm B) :=
  ⟨diagSubmodule E W, isSesqLagrangian_diagSubmodule hsep⟩

/-- The anti-diagonal Lagrangian `W^∇` as a `LagrSubmodule (doubledForm B)`. -/
@[expose]
def antiDiagLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) : LagrSubmodule (doubledForm B) :=
  ⟨antiDiagSubmodule E W, isSesqLagrangian_antiDiagSubmodule hsep⟩

@[simp, grind =]
theorem toSubmodule_diagLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) :
    (diagLagr B hsep).toSubmodule = diagSubmodule E W := rfl

@[simp, grind =]
theorem toSubmodule_antiDiagLagr [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) :
    (antiDiagLagr B hsep).toSubmodule = antiDiagSubmodule E W := rfl

/-- In `U(W) × U(W)`, the stabilizer of `W^Δ` is precisely the diagonal `diag(U(W))`:
`(g₁, g₂) • W^Δ = W^Δ ↔ g₁ = g₂`. -/
theorem doubledIsometryEmbed_smul_diagLagr_eq_self_iff [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight)
    (g₁ g₂ : B.unitaryIsometrySubgroup) :
    doubledIsometryEmbed B (g₁, g₂) • diagLagr B hsep = diagLagr B hsep ↔ g₁ = g₂ := by
  constructor
  · intro h; ext w
    have hw : (g₁.1 w, g₂.1 w) ∈ diagLagr B hsep := by
      have h0 : (doubledIsometryEmbed B (g₁, g₂) : (W × W) ≃ₗ[E] (W × W)) (w, w) ∈
          doubledIsometryEmbed B (g₁, g₂) • diagLagr B hsep := by
        rw [LagrSubmodule.mem_smul_iff, LinearEquiv.symm_apply_apply]
        exact mem_diagSubmodule_iff.mpr rfl
      rwa [h, doubledIsometryEmbed_apply] at h0
    exact mem_diagSubmodule_iff.mp hw
  · rintro rfl; refine LagrSubmodule.ext (Submodule.ext fun ⟨u, v⟩ ↦ ?_)
    simp only [LagrSubmodule.toSubmodule_smul, toSubmodule_diagLagr, Submodule.mem_map,
      LinearEquiv.coe_coe, doubledIsometryEmbed_apply, mem_diagSubmodule_iff]
    refine ⟨?_, fun huv ↦ ⟨(g₁.1.symm u, g₁.1.symm u), rfl, by simp [huv]⟩⟩
    rintro ⟨⟨a, b⟩, hmem, hab⟩
    dsimp only at hmem
    exact (congrArg Prod.fst hab).symm.trans ((congrArg g₁.1 hmem).trans (congrArg Prod.snd hab))

/-- In `U(W) × U(W)`, the stabilizer of `W^∇` is also precisely the diagonal `diag(U(W))`:
`(g₁, g₂) • W^∇ = W^∇ ↔ g₁ = g₂`. -/
theorem doubledIsometryEmbed_smul_antiDiagLagr_eq_self_iff [CommRing E] [StarRing E]
    [AddCommGroup W] [Module E W] (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight)
    (g₁ g₂ : B.unitaryIsometrySubgroup) :
    doubledIsometryEmbed B (g₁, g₂) • antiDiagLagr B hsep = antiDiagLagr B hsep ↔ g₁ = g₂ := by
  constructor
  · intro h; ext w
    have hw : (g₁.1 w, -g₂.1 w) ∈ antiDiagLagr B hsep := by
      have h0 : (doubledIsometryEmbed B (g₁, g₂) : (W × W) ≃ₗ[E] (W × W)) (w, -w) ∈
          doubledIsometryEmbed B (g₁, g₂) • antiDiagLagr B hsep := by
        rw [LagrSubmodule.mem_smul_iff, LinearEquiv.symm_apply_apply]
        exact mem_antiDiagSubmodule_iff.mpr (neg_neg w).symm
      rw [h] at h0; simpa [doubledIsometryEmbed_apply, map_neg] using h0
    simpa [neg_neg] using mem_antiDiagSubmodule_iff.mp hw
  · rintro rfl; refine LagrSubmodule.ext (Submodule.ext fun ⟨u, v⟩ ↦ ?_)
    simp only [LagrSubmodule.toSubmodule_smul, toSubmodule_antiDiagLagr, Submodule.mem_map,
      LinearEquiv.coe_coe, doubledIsometryEmbed_apply, mem_antiDiagSubmodule_iff]
    refine ⟨?_, fun huv ↦ ⟨(g₁.1.symm u, -g₁.1.symm u), (neg_neg _).symm, by simp [map_neg, huv]⟩⟩
    rintro ⟨⟨a, b⟩, hmem, hab⟩
    dsimp only at hmem
    exact (congrArg Prod.fst hab).symm.trans
      ((congrArg g₁.1 hmem).trans
        ((map_neg g₁.1 b).trans (congrArg Neg.neg (congrArg Prod.snd hab))))

/-- When `(2 : E)` is a unit, `W^Δ ⊓ W^∇ = ⊥`. -/
theorem diagSubmodule_inf_antiDiagSubmodule_eq_bot [CommRing E] [AddCommGroup W] [Module E W]
    (h2 : IsUnit (2 : E)) : diagSubmodule E W ⊓ antiDiagSubmodule E W = ⊥ := by
  rw [eq_bot_iff]; rintro ⟨u, v⟩ ⟨hu, hv⟩
  rw [SetLike.mem_coe, mem_diagSubmodule_iff] at hu
  rw [SetLike.mem_coe, mem_antiDiagSubmodule_iff] at hv
  dsimp only at hu hv
  have h2u : (2 : E) • u = 0 := by
    calc (2 : E) • u = u + u := two_smul E u
      _ = (-v) + v := by rw [← hv, hu]
      _ = 0 := neg_add_cancel v
  obtain ⟨t, ht⟩ := h2
  have hu0 : u = 0 := by
    calc u = (1 : E) • u := (one_smul E u).symm
      _ = ((t⁻¹ : Eˣ) : E) • ((t : Eˣ) : E) • u := by
          rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = ((t⁻¹ : Eˣ) : E) • ((2 : E) • u) := by rw [ht]
      _ = 0 := by rw [h2u, smul_zero]
  simp [hu0, hu0 ▸ hu.symm]

/-- When `2` is invertible in `E`, `W^Δ` and `W^∇` are complementary subspaces of `W × W`. -/
theorem isCompl_diagSubmodule_antiDiagSubmodule [CommRing E] [AddCommGroup W] [Module E W]
    [Invertible (2 : E)] : IsCompl (diagSubmodule E W) (antiDiagSubmodule E W) := by
  refine ⟨disjoint_iff.mpr (diagSubmodule_inf_antiDiagSubmodule_eq_bot (isUnit_of_invertible 2)),
    ?_⟩
  rw [codisjoint_iff, eq_top_iff]; rintro ⟨u, v⟩ _
  have hsum : (u, v) = (⅟(2 : E) • (u + v), ⅟(2 : E) • (u + v)) +
      (⅟(2 : E) • (u - v), -(⅟(2 : E) • (u - v))) := by
    ext
    · calc u = ⅟(2 : E) • ((2 : E) • u) := by rw [smul_smul, invOf_mul_self, one_smul]
        _ = ⅟(2 : E) • (u + v) + ⅟(2 : E) • (u - v) := by
            rw [← smul_add, two_smul]; congr 1; abel
    · calc v = ⅟(2 : E) • ((2 : E) • v) := by rw [smul_smul, invOf_mul_self, one_smul]
        _ = ⅟(2 : E) • (u + v) + -(⅟(2 : E) • (u - v)) := by
            rw [← smul_neg, ← smul_add, two_smul]; congr 1; abel
  rw [hsum]
  exact Submodule.add_mem_sup (mem_diagSubmodule_iff.mpr rfl)
    (mem_antiDiagSubmodule_iff.mpr (neg_neg _).symm)

/-- Characteristic-2 sharpness: whenever `(2 : E) = 0`, `antiDiagSubmodule E W = diagSubmodule E W`.
-/
theorem antiDiagSubmodule_eq_diagSubmodule_of_two_eq_zero [CommRing E] [AddCommGroup W]
    [Module E W] (h2 : (2 : E) = 0) : antiDiagSubmodule E W = diagSubmodule E W := by
  ext ⟨u, v⟩; rw [mem_antiDiagSubmodule_iff, mem_diagSubmodule_iff]
  have hneg : ∀ w : W, -w = w := fun w ↦
    (eq_neg_of_add_eq_zero_right (by rw [← two_smul E w, h2, zero_smul])).symm
  rw [hneg v]

private lemma map_invOf_two [Semiring E] [Invertible (2 : E)] (σ : E →+* E) :
    σ (⅟(2 : E)) = ⅟(2 : E) := by
  calc σ (⅟(2 : E)) = σ (⅟(2 : E)) * 1 := (mul_one _).symm
    _ = σ (⅟(2 : E)) * (2 * ⅟(2 : E)) := by rw [mul_invOf_self]
    _ = (σ (⅟(2 : E)) * σ 2) * ⅟(2 : E) := by rw [map_ofNat, mul_assoc]
    _ = σ (⅟(2 : E) * 2) * ⅟(2 : E) := by rw [← map_mul]
    _ = ⅟(2 : E) := by rw [invOf_mul_self, map_one, one_mul]

/-- The **split hyperbolic polarization equivalence** `(W × W) ≃ₗ[E] (W × W)` sending
`(x, y) ↦ (x + ⅟2 • y, x - ⅟2 • y)`, intertwining `(W × {0}, {0} × W)` with `(W^Δ, W^∇)` and
`doubledForm B` with `doubledHyperbolicForm B`. -/
@[expose]
def doubledPolarizationEquiv (E W : Type*) [CommRing E] [AddCommGroup W] [Module E W]
    [Invertible (2 : E)] : (W × W) ≃ₗ[E] (W × W) where
  toFun p := (p.1 + ⅟(2 : E) • p.2, p.1 - ⅟(2 : E) • p.2)
  invFun q := (⅟(2 : E) • (q.1 + q.2), q.1 - q.2)
  map_add' p₁ p₂ := by ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel
  map_smul' c p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_sub,
      smul_comm c (⅟(2 : E))]
  left_inv p := by
    ext
    · calc ⅟(2 : E) • ((p.1 + ⅟(2 : E) • p.2) + (p.1 - ⅟(2 : E) • p.2))
          = ⅟(2 : E) • ((2 : E) • p.1) := by congr 1; rw [two_smul]; abel
        _ = p.1 := by rw [smul_smul, invOf_mul_self, one_smul]
    · calc (p.1 + ⅟(2 : E) • p.2) - (p.1 - ⅟(2 : E) • p.2)
          = (2 : E) • (⅟(2 : E) • p.2) := by rw [two_smul]; abel
        _ = p.2 := by rw [smul_smul, mul_invOf_self, one_smul]
  right_inv q := by
    ext
    · calc ⅟(2 : E) • (q.1 + q.2) + ⅟(2 : E) • (q.1 - q.2)
          = ⅟(2 : E) • ((2 : E) • q.1) := by rw [← smul_add, two_smul]; congr 1; abel
        _ = q.1 := by rw [smul_smul, invOf_mul_self, one_smul]
    · calc ⅟(2 : E) • (q.1 + q.2) - ⅟(2 : E) • (q.1 - q.2)
          = ⅟(2 : E) • ((2 : E) • q.2) := by rw [← smul_sub, two_smul]; congr 1; abel
        _ = q.2 := by rw [smul_smul, invOf_mul_self, one_smul]

@[simp, grind =]
theorem doubledPolarizationEquiv_apply [CommRing E] [AddCommGroup W] [Module E W]
    [Invertible (2 : E)] (p : W × W) :
    doubledPolarizationEquiv E W p = (p.1 + ⅟(2 : E) • p.2, p.1 - ⅟(2 : E) • p.2) := rfl

@[simp, grind =]
theorem doubledPolarizationEquiv_symm_apply [CommRing E] [AddCommGroup W] [Module E W]
    [Invertible (2 : E)] (q : W × W) :
    (doubledPolarizationEquiv E W).symm q = (⅟(2 : E) • (q.1 + q.2), q.1 - q.2) := rfl

/-- `doubledPolarizationEquiv E W` intertwines `doubledForm B` with `doubledHyperbolicForm B`. -/
theorem doubledForm_doubledPolarizationEquiv [CommRing E] [StarRing E] [AddCommGroup W]
    [Module E W] [Invertible (2 : E)] (B : W →ₗ⋆[E] W →ₗ[E] E) (u v : W × W) :
    doubledForm B (doubledPolarizationEquiv E W u) (doubledPolarizationEquiv E W v) =
      doubledHyperbolicForm B u v := by
  simp only [doubledForm_apply, doubledHyperbolicForm_apply, doubledPolarizationEquiv_apply,
    map_add, map_sub, LinearMap.map_smulₛₗ, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, map_invOf_two (starRingEnd E)]
  trans (2 * ⅟(2 : E)) * B u.1 v.2 + (2 * ⅟(2 : E)) * B u.2 v.1
  · ring
  · rw [mul_invOf_self, one_mul, one_mul]

@[simp]
theorem map_leftFactor_doubledPolarizationEquiv (E W : Type*) [CommRing E] [AddCommGroup W]
    [Module E W] [Invertible (2 : E)] :
    (leftFactorSubmodule E W).map (doubledPolarizationEquiv E W).toLinearMap =
      diagSubmodule E W := by
  ext ⟨u, v⟩
  simp only [Submodule.mem_map, mem_leftFactorSubmodule_iff, mem_diagSubmodule_iff,
    LinearEquiv.coe_coe, doubledPolarizationEquiv_apply]
  refine ⟨?_, fun huv ↦ ⟨(u, 0), rfl, by simp [huv]⟩⟩
  rintro ⟨⟨x, y⟩, hy, hxy⟩; have hy0 : y = 0 := hy; subst y
  simp only [smul_zero, add_zero, sub_zero] at hxy
  exact (congrArg Prod.fst hxy).symm.trans (congrArg Prod.snd hxy)

@[simp]
theorem map_rightFactor_doubledPolarizationEquiv (E W : Type*) [CommRing E] [AddCommGroup W]
    [Module E W] [Invertible (2 : E)] :
    (rightFactorSubmodule E W).map (doubledPolarizationEquiv E W).toLinearMap =
      antiDiagSubmodule E W := by
  ext ⟨u, v⟩
  simp only [Submodule.mem_map, mem_rightFactorSubmodule_iff, mem_antiDiagSubmodule_iff,
    LinearEquiv.coe_coe, doubledPolarizationEquiv_apply]
  constructor
  · rintro ⟨⟨x, y⟩, hx, hxy⟩; have hx0 : x = 0 := hx; subst x
    simp only [zero_add, zero_sub] at hxy
    have h1 : ⅟(2 : E) • y = u := congrArg Prod.fst hxy
    have h2 : -(⅟(2 : E) • y) = v := congrArg Prod.snd hxy
    rw [← h1, ← h2, neg_neg]
  · intro huv; refine ⟨(0, (2 : E) • u), rfl, ?_⟩
    ext <;> simp [smul_smul, huv]

end DiagonalAntiDiagonal

/-! ### 3. Siegel Parabolic and Levi--Unipotent Semidirect Decomposition -/

section SiegelParabolic

variable {E W : Type*}

/-- Stabilizer subgroup of a Lagrangian `L : LagrSubmodule B` in `B.unitaryIsometrySubgroup`. -/
@[expose]
def lagrStabilizer {V : Type*} [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
    {B : V →ₗ⋆[E] V →ₗ[E] E} (L : LagrSubmodule B) : Subgroup B.unitaryIsometrySubgroup :=
  MulAction.stabilizer B.unitaryIsometrySubgroup L

@[simp, grind =]
theorem mem_lagrStabilizer_iff {V : Type*} [CommRing E] [StarRing E] [AddCommGroup V] [Module E V]
    {B : V →ₗ⋆[E] V →ₗ[E] E} {L : LagrSubmodule B} {g : B.unitaryIsometrySubgroup} :
    g ∈ lagrStabilizer L ↔ g • L = L := Iff.rfl

/-- The **Siegel parabolic subgroup** `P_S := Stab_{U(W_doubled)}(W^∇)` stabilizing the
anti-diagonal Lagrangian `antiDiagLagr B hsep`. -/
@[expose]
def siegelParabolic [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) :
    Subgroup (doubledForm B).unitaryIsometrySubgroup :=
  lagrStabilizer (antiDiagLagr B hsep)

/-- The opposite **diagonal Siegel parabolic** `Stab_{U(W_doubled)}(W^Δ)`. -/
@[expose]
def diagSiegelParabolic [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) :
    Subgroup (doubledForm B).unitaryIsometrySubgroup :=
  lagrStabilizer (diagLagr B hsep)

@[simp, grind =]
theorem mem_siegelParabolic_iff [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight)
    {g : (doubledForm B).unitaryIsometrySubgroup} :
    g ∈ siegelParabolic B hsep ↔ g • antiDiagLagr B hsep = antiDiagLagr B hsep := Iff.rfl

@[simp, grind =]
theorem mem_diagSiegelParabolic_iff [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight)
    {g : (doubledForm B).unitaryIsometrySubgroup} :
    g ∈ diagSiegelParabolic B hsep ↔ g • diagLagr B hsep = diagLagr B hsep := Iff.rfl

/-- The canonical projection `P_S →* GL_E(W)` induced by the action of `g ∈ siegelParabolic B hsep`
on `W^∇ ≅ W` (`w ↦ (g (w, -w)).1`). -/
@[expose]
def siegelLeviProj [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) :
    siegelParabolic B hsep →* (W ≃ₗ[E] W) where
  toFun g :=
    let hfix (f : (W × W) ≃ₗ[E] (W × W)) (hf : ∀ w : W, f (w, -w) ∈ antiDiagLagr B hsep)
        (w : W) : ((f (w, -w)).1, -(f (w, -w)).1) = f (w, -w) :=
      Prod.ext rfl (by rw [mem_antiDiagSubmodule_iff.mp (hf w), neg_neg])
    { toFun := fun w ↦ ((g.1 : (W × W) ≃ₗ[E] (W × W)) (w, -w)).1
      invFun := fun w ↦ (((g.1 : (W × W) ≃ₗ[E] (W × W)).symm) (w, -w)).1
      map_add' := fun w₁ w₂ ↦ by
        rw [show (w₁ + w₂, -(w₁ + w₂)) = (w₁, -w₁) + (w₂, -w₂) from
          Prod.ext rfl (neg_add w₁ w₂), map_add, Prod.fst_add]
      map_smul' := fun c w ↦ by
        rw [show (c • w, -(c • w)) = c • (w, -w) from
          Prod.ext rfl (smul_neg c w).symm, map_smul, Prod.smul_fst]; rfl
      left_inv := fun w ↦ by
        dsimp only
        rw [hfix g.1 (fun x ↦ by
          rw [← (mem_siegelParabolic_iff B hsep).mp g.2, LagrSubmodule.mem_smul_iff,
            LinearEquiv.symm_apply_apply]
          exact mem_antiDiagSubmodule_iff.mpr (neg_neg x).symm) w, LinearEquiv.symm_apply_apply]
      right_inv := fun w ↦ by
        dsimp only
        rw [hfix g.1.1.symm (fun x ↦
          (LagrSubmodule.mem_smul_iff g.1 (antiDiagLagr B hsep) (x, -x)).mp
            (by rw [(mem_siegelParabolic_iff B hsep).mp g.2]
                exact mem_antiDiagSubmodule_iff.mpr (neg_neg x).symm)) w,
          LinearEquiv.apply_symm_apply] }
  map_one' := LinearEquiv.ext fun _ ↦ rfl
  map_mul' g₁ g₂ := LinearEquiv.ext fun w ↦ by
    dsimp only
    have hmem : (g₂.1 : (W × W) ≃ₗ[E] (W × W)) (w, -w) ∈ antiDiagLagr B hsep := by
      rw [← (mem_siegelParabolic_iff B hsep).mp g₂.2, LagrSubmodule.mem_smul_iff,
        LinearEquiv.symm_apply_apply]
      exact mem_antiDiagSubmodule_iff.mpr (neg_neg w).symm
    have heq : (((g₂.1 : (W × W) ≃ₗ[E] (W × W)) (w, -w)).1,
        -((g₂.1 : (W × W) ≃ₗ[E] (W × W)) (w, -w)).1) =
        (g₂.1 : (W × W) ≃ₗ[E] (W × W)) (w, -w) :=
      Prod.ext rfl (by rw [mem_antiDiagSubmodule_iff.mp hmem, neg_neg])
    exact congrArg (fun p ↦ ((g₁.1 : (W × W) ≃ₗ[E] (W × W)) p).1) heq.symm

@[simp, grind =]
theorem siegelLeviProj_apply [CommRing E] [StarRing E] [AddCommGroup W] [Module E W]
    (B : W →ₗ⋆[E] W →ₗ[E] E) (hsep : B.SeparatingRight) (g : siegelParabolic B hsep) (w : W) :
    siegelLeviProj B hsep g w = ((g.1 : (W × W) ≃ₗ[E] (W × W)) (w, -w)).1 := rfl

/-- The additive group of `B`-skew-adjoint `E`-endomorphisms of `W`:
`{T : Module.End E W | ∀ x y : W, B (T x) y = -B x (T y)}`. -/
@[expose]
def skewAdjointEnd [CommRing E] [AddCommGroup W] [Module E W] {σ : E →+* E}
    (B : W →ₛₗ[σ] W →ₗ[E] E) : AddSubgroup (Module.End E W) where
  carrier := {T : Module.End E W | ∀ x y : W, B (T x) y = -B x (T y)}
  zero_mem' x y := by simp
  add_mem' {T₁ T₂} h₁ h₂ x y := by
    change B (T₁ x + T₂ x) y = -B x (T₁ y + T₂ y)
    rw [map_add, LinearMap.add_apply, map_add, h₁ x y, h₂ x y]; abel
  neg_mem' {T} h x y := by change B (-T x) y = -B x (-T y); simp [h x y]

theorem mem_skewAdjointEnd_iff [CommRing E] [AddCommGroup W] [Module E W] {σ : E →+* E}
    {B : W →ₛₗ[σ] W →ₗ[E] E} {T : Module.End E W} :
    T ∈ skewAdjointEnd B ↔ ∀ x y : W, B (T x) y = -B x (T y) := Iff.rfl

/-- Evaluation law for elements of `PaperLib.DoubledUnitary.skewAdjointEnd`. -/
theorem apply_mem_skewAdjointEnd [CommRing E] [AddCommGroup W] [Module E W] {σ : E →+* E}
    {B : W →ₛₗ[σ] W →ₗ[E] E} {T : Module.End E W} (hT : T ∈ skewAdjointEnd B) (x y : W) :
    B (T x) y = -B x (T y) :=
  hT x y

section ParabolicDecomposition

variable [Field E] [StarRing E] [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  {B : W →ₗ⋆[E] W →ₗ[E] E} (hsep : B.SeparatingRight)

omit [FiniteDimensional E W] in
private lemma separatingLeft_of_epsilonHermitian_separatingRight {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (hsep : B.SeparatingRight) : B.SeparatingLeft := fun x hx ↦
  hsep x fun y ↦ isRefl_of_epsilonHermitian hB hε x y (hx y)

private noncomputable def sesqRightAdjoint (f : Module.End E W) : Module.End E W :=
  Classical.choose (LinearMap.exists_linearMap_forall_apply_eq_apply hsep (B.comp f))

private lemma apply_sesqRightAdjoint (f : Module.End E W) (x y : W) :
    B x (sesqRightAdjoint hsep f y) = B (f x) y :=
  (Classical.choose_spec
    (LinearMap.exists_linearMap_forall_apply_eq_apply hsep (B.comp f)) x y).symm

private lemma eq_sesqRightAdjoint_iff {g f : Module.End E W} :
    g = sesqRightAdjoint hsep f ↔ ∀ x y : W, B (f x) y = B x (g y) := by
  refine ⟨fun h x y ↦ h ▸ (apply_sesqRightAdjoint hsep f x y).symm, fun h ↦ ?_⟩
  ext y; refine sub_eq_zero.mp (hsep _ fun x ↦ ?_)
  rw [map_sub, ← h x y, apply_sesqRightAdjoint hsep f x y, sub_self]

private lemma sesqRightAdjoint_one : sesqRightAdjoint hsep 1 = 1 :=
  ((eq_sesqRightAdjoint_iff hsep (g := 1) (f := 1)).mpr fun _ _ ↦ rfl).symm

private lemma sesqRightAdjoint_mul (f₁ f₂ : Module.End E W) :
    sesqRightAdjoint hsep (f₁ * f₂) = sesqRightAdjoint hsep f₂ * sesqRightAdjoint hsep f₁ :=
  ((eq_sesqRightAdjoint_iff hsep (f := f₁ * f₂)).mpr fun x y ↦ by
    change B (f₁ (f₂ x)) y = B x (sesqRightAdjoint hsep f₂ (sesqRightAdjoint hsep f₁ y))
    rw [apply_sesqRightAdjoint hsep f₂, apply_sesqRightAdjoint hsep f₁]).symm

private noncomputable def sesqRightAdjointEquiv (m : W ≃ₗ[E] W) : W ≃ₗ[E] W :=
  { toLinearMap := sesqRightAdjoint hsep m.toLinearMap
    invFun := sesqRightAdjoint hsep m.symm.toLinearMap
    left_inv := fun x ↦ by
      change (sesqRightAdjoint hsep m.symm.toLinearMap * sesqRightAdjoint hsep m.toLinearMap) x = x
      rw [← sesqRightAdjoint_mul hsep m.toLinearMap m.symm.toLinearMap,
        show m.toLinearMap * m.symm.toLinearMap = 1 from LinearMap.ext fun y ↦ m.apply_symm_apply y,
        sesqRightAdjoint_one hsep]; rfl
    right_inv := fun x ↦ by
      change (sesqRightAdjoint hsep m.toLinearMap * sesqRightAdjoint hsep m.symm.toLinearMap) x = x
      rw [← sesqRightAdjoint_mul hsep m.symm.toLinearMap m.toLinearMap,
        show m.symm.toLinearMap * m.toLinearMap = 1 from LinearMap.ext fun y ↦ m.symm_apply_apply y,
        sesqRightAdjoint_one hsep]; rfl }

private lemma apply_sesqRightAdjointEquiv (m : W ≃ₗ[E] W) (x y : W) :
    B x (sesqRightAdjointEquiv hsep m y) = B (m x) y :=
  apply_sesqRightAdjoint hsep m.toLinearMap x y

private lemma apply_sesqRightAdjointEquiv_left {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (m : W ≃ₗ[E] W) (x y : W) :
    B (sesqRightAdjointEquiv hsep m x) y = B x (m y) := by
  rw [apply_eq_star_mul_of_epsilonHermitian hB hε (sesqRightAdjointEquiv hsep m x) y,
    apply_eq_star_mul_of_epsilonHermitian hB hε x (m y),
    apply_sesqRightAdjointEquiv hsep m y x]

private lemma sesqRightAdjointEquiv_one : sesqRightAdjointEquiv hsep (1 : W ≃ₗ[E] W) = 1 := by
  ext x; change sesqRightAdjoint hsep (1 : Module.End E W) x = x
  rw [sesqRightAdjoint_one hsep]; rfl

private lemma sesqRightAdjointEquiv_mul (m₁ m₂ : W ≃ₗ[E] W) :
    sesqRightAdjointEquiv hsep (m₁ * m₂) =
      sesqRightAdjointEquiv hsep m₂ * sesqRightAdjointEquiv hsep m₁ := by
  ext x
  change sesqRightAdjoint hsep (m₁.toLinearMap * m₂.toLinearMap) x =
    (sesqRightAdjoint hsep m₂.toLinearMap * sesqRightAdjoint hsep m₁.toLinearMap) x
  rw [sesqRightAdjoint_mul hsep]

/-- The conjugation action of `GL_E(W)` on `Multiplicative (skewAdjointEnd B)` given by
`Ad(m)(T) = m ∘ₗ T ∘ₗ m†`. -/
noncomputable def siegelLeviAction {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) :
    (W ≃ₗ[E] W) →* MulAut (Multiplicative (skewAdjointEnd B)) :=
  have hconj : ∀ (m : W ≃ₗ[E] W) {T : Module.End E W}, T ∈ skewAdjointEnd B →
      m.toLinearMap * T * (sesqRightAdjointEquiv hsep m).toLinearMap ∈ skewAdjointEnd B := by
    intro m T hT; rw [mem_skewAdjointEnd_iff] at hT ⊢; intro x y
    calc B ((m.toLinearMap * T * (sesqRightAdjointEquiv hsep m).toLinearMap) x) y
        = B (T (sesqRightAdjointEquiv hsep m x)) (sesqRightAdjointEquiv hsep m y) :=
          (apply_sesqRightAdjointEquiv hsep m _ y).symm
      _ = -B (sesqRightAdjointEquiv hsep m x) (T (sesqRightAdjointEquiv hsep m y)) := hT _ _
      _ = -B x ((m.toLinearMap * T * (sesqRightAdjointEquiv hsep m).toLinearMap) y) := by
          rw [apply_sesqRightAdjointEquiv_left hsep hB hε m]; rfl
  { toFun := fun m ↦
      { toFun := fun T ↦ Multiplicative.ofAdd
          ⟨m.toLinearMap * (Multiplicative.toAdd T).1 * (sesqRightAdjointEquiv hsep m).toLinearMap,
            hconj m (Multiplicative.toAdd T).2⟩
        invFun := fun T ↦ Multiplicative.ofAdd
          ⟨m.symm.toLinearMap * (Multiplicative.toAdd T).1 *
            (sesqRightAdjointEquiv hsep m.symm).toLinearMap,
            hconj m.symm (Multiplicative.toAdd T).2⟩
        left_inv := fun T ↦ by
          apply Multiplicative.toAdd.injective; ext x
          have hm : sesqRightAdjointEquiv hsep m (sesqRightAdjointEquiv hsep m.symm x) = x := by
            change (sesqRightAdjointEquiv hsep m * sesqRightAdjointEquiv hsep m⁻¹) x = x
            rw [← sesqRightAdjointEquiv_mul, inv_mul_cancel, sesqRightAdjointEquiv_one]; rfl
          change m.symm (m ((Multiplicative.toAdd T).1
            (sesqRightAdjointEquiv hsep m (sesqRightAdjointEquiv hsep m.symm x)))) =
            (Multiplicative.toAdd T).1 x
          rw [hm, m.symm_apply_apply]
        right_inv := fun T ↦ by
          apply Multiplicative.toAdd.injective; ext x
          have hm : sesqRightAdjointEquiv hsep m.symm (sesqRightAdjointEquiv hsep m x) = x := by
            change (sesqRightAdjointEquiv hsep m⁻¹ * sesqRightAdjointEquiv hsep m) x = x
            rw [← sesqRightAdjointEquiv_mul, mul_inv_cancel, sesqRightAdjointEquiv_one]; rfl
          change m (m.symm ((Multiplicative.toAdd T).1
            (sesqRightAdjointEquiv hsep m.symm (sesqRightAdjointEquiv hsep m x)))) =
            (Multiplicative.toAdd T).1 x
          rw [hm, m.apply_symm_apply]
        map_mul' := fun T₁ T₂ ↦ by
          apply Multiplicative.toAdd.injective; ext x; simp [mul_add, add_mul] }
    map_one' := MulEquiv.ext fun T ↦ Multiplicative.toAdd.injective <| Subtype.ext <|
      LinearMap.ext fun x ↦ by simp [sesqRightAdjointEquiv_one]
    map_mul' := fun m₁ m₂ ↦ MulEquiv.ext fun T ↦ Multiplicative.toAdd.injective <| Subtype.ext <|
      LinearMap.ext fun x ↦ by
        change m₁ (m₂ ((Multiplicative.toAdd T).1 (sesqRightAdjointEquiv hsep (m₁ * m₂) x))) =
          m₁ (m₂ ((Multiplicative.toAdd T).1
            (sesqRightAdjointEquiv hsep m₂ (sesqRightAdjointEquiv hsep m₁ x))))
        rw [sesqRightAdjointEquiv_mul hsep m₁ m₂]; rfl }

/-- Bilinear pairing characterization of `DoubledUnitary.siegelLeviAction`:
`B y (m⁻¹ (Ad(m)(T) x)) = -B (m (T y)) x`. -/
theorem apply_siegelLeviAction {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1)
    (m : W ≃ₗ[E] W) (T : Multiplicative (skewAdjointEnd B)) (x y : W) :
    B y (m.symm ((Multiplicative.toAdd (siegelLeviAction hsep hB hε m T)).1 x)) =
      -B (m ((Multiplicative.toAdd T).1 y)) x := by
  have hT := (mem_skewAdjointEnd_iff.mp (Multiplicative.toAdd T).2)
  change B y (m.symm (m ((Multiplicative.toAdd T).1 (sesqRightAdjointEquiv hsep m x)))) = _
  rw [m.symm_apply_apply, ← neg_eq_iff_eq_neg.mpr (hT y (sesqRightAdjointEquiv hsep m x)),
    apply_sesqRightAdjointEquiv hsep m]

/-- Hyperbolic-model Levi embedding `GL_E(W) →* U(W × W, doubledHyperbolicForm B)` sending `m` to
`((m†)⁻¹, m)`. -/
noncomputable def hypLeviHom {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) :
    (W ≃ₗ[E] W) →* (doubledHyperbolicForm B).unitaryIsometrySubgroup where
  toFun m :=
    ⟨(sesqRightAdjointEquiv hsep m).symm.prodCongr m, fun u v ↦ by
      simp only [doubledHyperbolicForm_apply, LinearEquiv.prodCongr_apply]
      have h1 : B ((sesqRightAdjointEquiv hsep m).symm u.1) (m v.2) = B u.1 v.2 :=
        (apply_sesqRightAdjointEquiv_left hsep hB hε m _ v.2).symm.trans
          (by rw [LinearEquiv.apply_symm_apply])
      have h2 : B (m u.2) ((sesqRightAdjointEquiv hsep m).symm v.1) = B u.2 v.1 :=
        (apply_sesqRightAdjointEquiv hsep m u.2 _).symm.trans (by rw [LinearEquiv.apply_symm_apply])
      rw [h1, h2]⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun ⟨x, _⟩ ↦ Prod.ext (by
    change (sesqRightAdjointEquiv hsep (1 : W ≃ₗ[E] W)).symm x = x
    rw [sesqRightAdjointEquiv_one]; rfl) rfl
  map_mul' m₁ m₂ := Subtype.ext <| LinearEquiv.ext fun ⟨x, _⟩ ↦ Prod.ext (by
    change (sesqRightAdjointEquiv hsep (m₁ * m₂)).symm x =
      (sesqRightAdjointEquiv hsep m₁).symm ((sesqRightAdjointEquiv hsep m₂).symm x)
    rw [sesqRightAdjointEquiv_mul]; rfl) rfl

/-- Hyperbolic-model unipotent embedding `Multiplicative (skewAdjointEnd B) →*
U(W × W, doubledHyperbolicForm B)` sending `T` to `(x, y) ↦ (x, y + T x)`. -/
@[expose]
def hypUnipotentHom :
    Multiplicative (skewAdjointEnd B) →* (doubledHyperbolicForm B).unitaryIsometrySubgroup where
  toFun T :=
    ⟨{ toFun := fun p ↦ (p.1, p.2 + (Multiplicative.toAdd T).1 p.1)
       invFun := fun p ↦ (p.1, p.2 - (Multiplicative.toAdd T).1 p.1)
       map_add' := fun p₁ p₂ ↦ by ext <;> [simp; (simp [map_add]; abel)]
       map_smul' := fun c p ↦ by ext <;> simp [map_smul, smul_add]
       left_inv := fun p ↦ by ext <;> simp
       right_inv := fun p ↦ by ext <;> simp }, fun u v ↦ by
      change B u.1 (v.2 + (Multiplicative.toAdd T).1 v.1) +
          B (u.2 + (Multiplicative.toAdd T).1 u.1) v.1 = B u.1 v.2 + B u.2 v.1
      have hT := mem_skewAdjointEnd_iff.mp (Multiplicative.toAdd T).2
      have hskew : B u.1 ((Multiplicative.toAdd T).1 v.1) +
          B ((Multiplicative.toAdd T).1 u.1) v.1 = 0 := by rw [hT u.1 v.1, add_neg_cancel]
      rw [map_add (B u.1), map_add B, LinearMap.add_apply]; linear_combination hskew⟩
  map_one' := Subtype.ext <| LinearEquiv.ext fun ⟨x, y⟩ ↦ by simp
  map_mul' T₁ T₂ := Subtype.ext <| LinearEquiv.ext fun ⟨x, y⟩ ↦ Prod.ext rfl (by
    change y + (Multiplicative.toAdd (T₁ * T₂)).1 x =
      (y + (Multiplicative.toAdd T₂).1 x) + (Multiplicative.toAdd T₁).1 x
    rw [toAdd_mul, AddSubgroup.coe_add, LinearMap.add_apply]; abel)

private lemma hypLeviHom_apply_priv {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) (p : W × W) :
    (hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W)) p =
      ((sesqRightAdjointEquiv hsep m).symm p.1, m p.2) := rfl

@[simp, grind =]
theorem hypLeviHom_apply_snd {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) (p : W × W) :
    ((hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W)) p).2 = m p.2 := by
  exact congrArg Prod.snd (hypLeviHom_apply_priv hsep hB hε m p)

theorem apply_hypLeviHom_fst {ε : E} (hB : ∀ x y : W, star (B x y) = ε * B y x)
    (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) (p : W × W) (y : W) :
    B ((hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W)) p).1 (m y) = B p.1 y := by
  change B ((sesqRightAdjointEquiv hsep m).symm p.1) (m y) = B p.1 y
  rw [← apply_sesqRightAdjointEquiv_left hsep hB hε m, LinearEquiv.apply_symm_apply]

omit [FiniteDimensional E W] in
@[simp, grind =]
theorem hypUnipotentHom_apply (T : Multiplicative (skewAdjointEnd B)) (p : W × W) :
    (hypUnipotentHom (B := B) T : (W × W) ≃ₗ[E] (W × W)) p =
      (p.1, p.2 + (Multiplicative.toAdd T).1 p.1) := rfl

theorem hypLeviHom_conj_hypUnipotentHom {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (m : W ≃ₗ[E] W)
    (T : Multiplicative (skewAdjointEnd B)) :
    hypLeviHom hsep hB hε m * hypUnipotentHom T * (hypLeviHom hsep hB hε m)⁻¹ =
      hypUnipotentHom (siegelLeviAction hsep hB hε m T) := by
  apply Subtype.ext; apply LinearEquiv.ext; rintro ⟨x, y⟩
  have hinv : (hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W)).symm (x, y) =
      (sesqRightAdjointEquiv hsep m x, m.symm y) := rfl
  change (hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W))
      ((hypUnipotentHom (B := B) T : (W × W) ≃ₗ[E] (W × W))
        ((hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W)).symm (x, y))) =
    (hypUnipotentHom (B := B) (siegelLeviAction hsep hB hε m T) :
      (W × W) ≃ₗ[E] (W × W)) (x, y)
  rw [hinv, hypUnipotentHom_apply, hypLeviHom_apply_priv, hypUnipotentHom_apply,
    LinearEquiv.symm_apply_apply, map_add, m.apply_symm_apply]; rfl

variable [Invertible (2 : E)]

omit [StarRing E] [FiniteDimensional E W] in
private theorem invOf_two_ne_zero : (⅟(2 : E)) ≠ 0 :=
  fun h ↦ one_ne_zero (by rw [← invOf_mul_self (2 : E), h, zero_mul])

omit [FiniteDimensional E W] in
private lemma unitaryIsometrySubgroupCongr_mem_siegelParabolic_of_fst_eq_zero
    (h : (doubledHyperbolicForm B).unitaryIsometrySubgroup)
    (hfst : ∀ p : W × W, ((h : (W × W) ≃ₗ[E] (W × W)).symm p).1 = 0 ↔ p.1 = 0) :
    unitaryIsometrySubgroupCongr (doubledPolarizationEquiv E W)
      (doubledForm_doubledPolarizationEquiv B) h ∈ siegelParabolic B hsep := by
  let φ := doubledPolarizationEquiv E W; let hφ := doubledForm_doubledPolarizationEquiv B
  rw [mem_siegelParabolic_iff]; apply LagrSubmodule.ext; ext ⟨u, v⟩
  change (u, v) ∈ unitaryIsometrySubgroupCongr φ hφ h • antiDiagLagr B hsep ↔
    (u, v) ∈ antiDiagLagr B hsep
  rw [LagrSubmodule.mem_smul_iff]
  change ((unitaryIsometrySubgroupCongr φ hφ h : (W × W) ≃ₗ[E] (W × W)).symm (u, v)) ∈
      antiDiagSubmodule E W ↔ (u, v) ∈ antiDiagSubmodule E W
  rw [mem_antiDiagSubmodule_iff_add_eq_zero, mem_antiDiagSubmodule_iff_add_eq_zero]
  have hmem_iff : ∀ q : W × W, q.1 + q.2 = 0 ↔ (φ.symm q).1 = 0 := fun q ↦ by
    simp only [φ, doubledPolarizationEquiv_symm_apply, smul_eq_zero, invOf_two_ne_zero, false_or]
  rw [hmem_iff, hmem_iff]
  have hinv : ((unitaryIsometrySubgroupCongr φ hφ h : (W × W) ≃ₗ[E] (W × W)).symm (u, v)) =
      φ ((h : (W × W) ≃ₗ[E] (W × W)).symm (φ.symm (u, v))) := rfl
  rw [hinv, φ.symm_apply_apply]; exact hfst (φ.symm (u, v))

theorem hypLeviHom_mem_siegelParabolic {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) :
    unitaryIsometrySubgroupCongr (doubledPolarizationEquiv E W)
        (doubledForm_doubledPolarizationEquiv B) (hypLeviHom hsep hB hε m) ∈
      siegelParabolic B hsep :=
  unitaryIsometrySubgroupCongr_mem_siegelParabolic_of_fst_eq_zero hsep _ fun _ ↦
    map_eq_zero_iff _ (sesqRightAdjointEquiv hsep m).injective

omit [FiniteDimensional E W] in
theorem hypUnipotentHom_mem_siegelParabolic (T : Multiplicative (skewAdjointEnd B)) :
    unitaryIsometrySubgroupCongr (doubledPolarizationEquiv E W)
        (doubledForm_doubledPolarizationEquiv B) (hypUnipotentHom T) ∈
      siegelParabolic B hsep :=
  unitaryIsometrySubgroupCongr_mem_siegelParabolic_of_fst_eq_zero hsep _ fun _ ↦ Iff.rfl

/-- Levi subgroup embedding `GL_E(W) →* siegelParabolic B hsep`. -/
noncomputable def siegelLeviHom {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) :
    (W ≃ₗ[E] W) →* siegelParabolic B hsep where
  toFun m := ⟨unitaryIsometrySubgroupCongr (doubledPolarizationEquiv E W)
      (doubledForm_doubledPolarizationEquiv B) (hypLeviHom hsep hB hε m),
    hypLeviHom_mem_siegelParabolic hsep hB hε m⟩
  map_one' := Subtype.ext (by
    dsimp only; rw [map_one (hypLeviHom hsep hB hε), map_one]; rfl)
  map_mul' m₁ m₂ := Subtype.ext (by
    simp only [Subgroup.coe_mul]; rw [map_mul (hypLeviHom hsep hB hε), map_mul])

/-- Unipotent radical embedding `Multiplicative (skewAdjointEnd B) →* siegelParabolic B hsep`. -/
noncomputable def siegelUnipotentHom :
    Multiplicative (skewAdjointEnd B) →* siegelParabolic B hsep where
  toFun T := ⟨unitaryIsometrySubgroupCongr (doubledPolarizationEquiv E W)
      (doubledForm_doubledPolarizationEquiv B) (hypUnipotentHom T),
    hypUnipotentHom_mem_siegelParabolic hsep T⟩
  map_one' := Subtype.ext (by
    dsimp only; rw [map_one (hypUnipotentHom (B := B)), map_one]; rfl)
  map_mul' T₁ T₂ := Subtype.ext (by
    simp only [Subgroup.coe_mul]; rw [map_mul (hypUnipotentHom (B := B)), map_mul])

/-- The Siegel unipotent radical subgroup `N_S ≤ P_S`. -/
noncomputable def siegelUnipotentSubgroup : Subgroup (siegelParabolic B hsep) :=
  (siegelUnipotentHom hsep).range

omit [StarRing E] [FiniteDimensional E W] in
private lemma doubledPolarizationEquiv_symm_antiDiag (w : W) :
    (doubledPolarizationEquiv E W).symm (w, -w) = (0, (2 : E) • w) :=
  Prod.ext (by simp) (by simp [sub_neg_eq_add, two_smul])

@[simp, grind =]
theorem siegelLeviProj_siegelLeviHom {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (m : W ≃ₗ[E] W) :
    siegelLeviProj B hsep (siegelLeviHom hsep hB hε m) = m := by
  ext w; rw [siegelLeviProj_apply]
  change ((doubledPolarizationEquiv E W) ((hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W))
    ((doubledPolarizationEquiv E W).symm (w, -w)))).1 = m w
  rw [doubledPolarizationEquiv_symm_antiDiag, hypLeviHom_apply_priv]
  simp [map_zero, smul_smul]

omit [FiniteDimensional E W] in
@[simp, grind =]
theorem siegelLeviProj_siegelUnipotentHom (T : Multiplicative (skewAdjointEnd B)) :
    siegelLeviProj B hsep (siegelUnipotentHom hsep T) = 1 := by
  ext w; rw [siegelLeviProj_apply]
  change ((doubledPolarizationEquiv E W) ((hypUnipotentHom T : (W × W) ≃ₗ[E] (W × W))
    ((doubledPolarizationEquiv E W).symm (w, -w)))).1 = w
  rw [doubledPolarizationEquiv_symm_antiDiag, hypUnipotentHom_apply]
  simp [map_zero, smul_smul]

theorem siegelLeviHom_conj_siegelUnipotentHom {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) (m : W ≃ₗ[E] W)
    (T : Multiplicative (skewAdjointEnd B)) :
    siegelLeviHom hsep hB hε m * siegelUnipotentHom hsep T *
        (siegelLeviHom hsep hB hε m)⁻¹ =
      siegelUnipotentHom hsep (siegelLeviAction hsep hB hε m T) := by
  apply Subtype.ext
  dsimp only [siegelLeviHom, siegelUnipotentHom, Subgroup.coe_mul, Subgroup.coe_inv,
    MonoidHom.coe_mk, OneHom.coe_mk]
  rw [← map_inv, ← map_mul, ← map_mul, hypLeviHom_conj_hypUnipotentHom]

/-- **Levi--unipotent semidirect decomposition of the Siegel parabolic**:
`Multiplicative (skewAdjointEnd B) ⋊[siegelLeviAction ...] (W ≃ₗ[E] W) ≃* siegelParabolic B hsep`.
-/
noncomputable def siegelParabolicEquivSemidirect {ε : E}
    (hB : ∀ x y : W, star (B x y) = ε * B y x) (hε : star ε * ε = 1) :
    Multiplicative (skewAdjointEnd B) ⋊[siegelLeviAction hsep hB hε] (W ≃ₗ[E] W) ≃*
      siegelParabolic B hsep :=
  let φ := doubledPolarizationEquiv E W
  let hφ := doubledForm_doubledPolarizationEquiv B
  let liftHom : Multiplicative (skewAdjointEnd B) ⋊[siegelLeviAction hsep hB hε] (W ≃ₗ[E] W) →*
      siegelParabolic B hsep :=
    SemidirectProduct.lift (siegelUnipotentHom hsep) (siegelLeviHom hsep hB hε) fun m ↦
      MonoidHom.ext fun T ↦ (siegelLeviHom_conj_siegelUnipotentHom hsep hB hε m T).symm
  MulEquiv.ofBijective liftHom
    ⟨by
      rw [injective_iff_map_eq_one]; rintro ⟨T, m⟩ h
      have hproj := congrArg (siegelLeviProj B hsep) h
      have h1 : siegelLeviProj B hsep (liftHom ⟨T, m⟩) = m := by
        change siegelLeviProj B hsep (siegelUnipotentHom hsep T * siegelLeviHom hsep hB hε m) = m
        rw [map_mul, siegelLeviProj_siegelUnipotentHom, siegelLeviProj_siegelLeviHom, one_mul]
      rw [h1, map_one] at hproj; subst hproj
      have hT : siegelUnipotentHom hsep T = 1 := by simpa [liftHom, SemidirectProduct.lift] using h
      have hhyp : hypUnipotentHom (B := B) T = 1 :=
        (unitaryIsometrySubgroupCongr φ hφ).injective
          ((congrArg Subtype.val hT).trans (map_one _).symm)
      have hT0 : T = 1 := by
        apply Multiplicative.toAdd.injective; ext x
        have hx := congrArg (fun g : (doubledHyperbolicForm B).unitaryIsometrySubgroup ↦
          ((g : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2) hhyp
        simpa [hypUnipotentHom_apply] using hx
      subst hT0; rfl,
    by
      intro g
      let h : (doubledHyperbolicForm B).unitaryIsometrySubgroup :=
        (unitaryIsometrySubgroupCongr φ hφ).symm g.1
      let m : W ≃ₗ[E] W := siegelLeviProj B hsep g
      have hright : ∀ y : W, (h : (W × W) ≃ₗ[E] (W × W)) (0, y) = (0, m y) := fun y ↦ by
        have hmem : (g.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y)) ∈ antiDiagLagr B hsep := by
          rw [← (mem_siegelParabolic_iff B hsep).mp g.2, LagrSubmodule.mem_smul_iff,
            LinearEquiv.symm_apply_apply]
          exact mem_antiDiagSubmodule_iff.mpr (by simp [φ])
        have hfst : ((g.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y))).1 = m (⅟(2 : E) • y) := by
          rw [show φ (0, y) = (⅟(2 : E) • y, -(⅟(2 : E) • y)) by simp [φ]]; rfl
        have hsnd : ((g.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y))).2 = -m (⅟(2 : E) • y) := by
          rw [← hfst, mem_antiDiagSubmodule_iff.mp hmem, neg_neg]
        change φ.symm ((g.1 : (W × W) ≃ₗ[E] (W × W)) (φ (0, y))) = (0, m y)
        rw [doubledPolarizationEquiv_symm_apply, hfst, hsnd]
        refine Prod.ext (by simp) ?_
        rw [sub_neg_eq_add, ← map_add, ← two_smul E (⅟(2 : E) • y), smul_smul,
          mul_invOf_self, one_smul]
      let h' : (doubledHyperbolicForm B).unitaryIsometrySubgroup :=
        (hypLeviHom hsep hB hε m)⁻¹ * h
      have hh'0 : ∀ y : W, (h' : (W × W) ≃ₗ[E] (W × W)) (0, y) = (0, y) := fun y ↦ by
        change ((hypLeviHom hsep hB hε m : (W × W) ≃ₗ[E] (W × W)).symm)
          ((h : (W × W) ≃ₗ[E] (W × W)) (0, y)) = (0, y)
        rw [hright y]; change (sesqRightAdjointEquiv hsep m 0, m.symm (m y)) = (0, y); simp
      have hh'1 : ∀ x : W, ((h' : (W × W) ≃ₗ[E] (W × W)) (x, 0)).1 = x := fun x ↦ by
        refine sub_eq_zero.mp (separatingLeft_of_epsilonHermitian_separatingRight hB hε hsep _
          fun y ↦ ?_)
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        have hpres := (LinearMap.mem_unitaryIsometrySubgroup_iff.mp h'.2) (x, 0) (0, y)
        rw [hh'0 y] at hpres; simpa [doubledHyperbolicForm_apply] using hpres
      let T : Module.End E W :=
        { toFun := fun x ↦ ((h' : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2
          map_add' := fun x₁ x₂ ↦ by
            rw [show (x₁ + x₂, (0 : W)) = (x₁, 0) + (x₂, 0) from by ext <;> simp, map_add,
              Prod.snd_add]
          map_smul' := fun c x ↦ by
            rw [show (c • x, (0 : W)) = c • (x, 0) from by ext <;> simp, map_smul,
              Prod.smul_snd]; rfl }
      have hT : T ∈ skewAdjointEnd B := by
        rw [mem_skewAdjointEnd_iff]; intro x₁ x₂
        have hpres := (LinearMap.mem_unitaryIsometrySubgroup_iff.mp h'.2) (x₁, 0) (x₂, 0)
        have hp1 : ((h' : (W × W) ≃ₗ[E] (W × W)) (x₁, 0)) = (x₁, T x₁) := Prod.ext (hh'1 x₁) rfl
        have hp2 : ((h' : (W × W) ≃ₗ[E] (W × W)) (x₂, 0)) = (x₂, T x₂) := Prod.ext (hh'1 x₂) rfl
        change doubledHyperbolicForm B ((h' : (W × W) ≃ₗ[E] (W × W)) (x₁, 0))
            ((h' : (W × W) ≃ₗ[E] (W × W)) (x₂, 0)) =
          doubledHyperbolicForm B (x₁, 0) (x₂, 0) at hpres
        rw [hp1, hp2] at hpres
        simp only [doubledHyperbolicForm_apply, map_zero, LinearMap.zero_apply,
          add_zero] at hpres
        exact eq_neg_of_add_eq_zero_right hpres
      have hh'eq : h' = hypUnipotentHom (Multiplicative.ofAdd ⟨T, hT⟩) := by
        apply Subtype.ext; apply LinearEquiv.ext; rintro ⟨x, y⟩
        have hadd : (x, y) = (x, (0 : W)) + ((0 : W), y) := by ext <;> simp
        rw [hypUnipotentHom_apply]; conv_lhs => rw [hadd, map_add, hh'0 y]
        refine Prod.ext (by rw [Prod.fst_add, hh'1 x, add_zero]) ?_
        change ((h' : (W × W) ≃ₗ[E] (W × W)) (x, 0)).2 + y = y + T x
        rw [add_comm]; rfl
      refine ⟨⟨siegelLeviAction hsep hB hε m (Multiplicative.ofAdd ⟨T, hT⟩), m⟩, Subtype.ext ?_⟩
      change unitaryIsometrySubgroupCongr φ hφ (hypUnipotentHom _) *
          unitaryIsometrySubgroupCongr φ hφ (hypLeviHom hsep hB hε m) = g.1
      rw [← map_mul, ← hypLeviHom_conj_hypUnipotentHom hsep hB hε m, mul_assoc, inv_mul_cancel,
        mul_one, ← hh'eq, mul_inv_cancel_left]
      exact (unitaryIsometrySubgroupCongr φ hφ).apply_symm_apply g.1⟩

end ParabolicDecomposition

end SiegelParabolic

/-! ### 4. Concrete Witnesses and Sharpness Examples -/

section ConcreteWitnesses

/-- Sharpness of maximal isotropy vs Lagrangianity: over `ℚ(i)/ℚ` with the `1`-dimensional
definite Hermitian form `B₁`, the trivial subspace `⊥` is maximal isotropic yet not Lagrangian
(`⊥^\perp = ⊤ ≠ ⊥`). -/
private theorem exists_definite_maximal_isotropic_not_lagrangian_witness :
    let E := QuadraticAlgebra ℚ (-1) 0
    let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)
    (⊥ : Submodule E (Fin 1 → E)).IsIsotropic B₁ ∧
      (∀ L' : Submodule E (Fin 1 → E), ⊥ ≤ L' → L'.IsIsotropic B₁ → L' = ⊥) ∧
      ¬ IsSesqLagrangian B₁ ⊥ := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  let E := QuadraticAlgebra ℚ (-1) 0
  let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)
  refine ⟨Submodule.isIsotropic_bot B₁, fun L' _ hL' ↦ ?_, fun hlag ↦ ?_⟩
  · rw [Submodule.isIsotropic_iff] at hL'; rw [eq_bot_iff]; intro v hv
    have hv0 : B₁ v v = 0 := hL' hv v hv
    rw [matrixSesqForm_apply] at hv0
    simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, Function.comp_apply, starRingEnd_apply] at hv0
    have hre : (v 0).re * (v 0).re + (v 0).im * (v 0).im = 0 := by
      have h1 : (star (v 0) * v 0).re = 0 := by rw [hv0, QuadraticAlgebra.re_zero]
      rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star] at h1
      linear_combination h1
    funext i; rw [Fin.eq_zero i, Pi.zero_apply]
    exact QuadraticAlgebra.ext
      (by rw [QuadraticAlgebra.re_zero]; nlinarith [hre, sq_nonneg (v 0).re, sq_nonneg (v 0).im])
      (by rw [QuadraticAlgebra.im_zero]; nlinarith [hre, sq_nonneg (v 0).re, sq_nonneg (v 0).im])
  · have h2 := hlag.two_mul_finrank_eq
      ((nondegenerate_matrixSesqForm_iff (1 : Matrix (Fin 1) (Fin 1) E)).mpr isUnit_one)
    simp at h2

/-- Concrete polarization and Siegel parabolic witnesses over `𝔽_4/𝔽_2` (characteristic-2 collapse
`W^∇ = W^Δ`), `𝔽_9/𝔽_3`, and `ℚ(i)/ℚ`. -/
private theorem exists_siegel_polarization_witnesses :
    (let _ : StarRing (GaloisField 2 2) := starRingOfInvolutive
       (iterateFrobenius (GaloisField 2 2) 2 1)
       FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.involutive
     let B₂ := matrixSesqForm (starRingEnd (GaloisField 2 2))
       (1 : Matrix (Fin 1) (Fin 1) (GaloisField 2 2))
     ∃ hsep₂ : B₂.SeparatingRight, antiDiagLagr B₂ hsep₂ = diagLagr B₂ hsep₂) ∧
      IsCompl (diagSubmodule (GaloisField 3 2) (Fin 1 → GaloisField 3 2))
        (antiDiagSubmodule (GaloisField 3 2) (Fin 1 → GaloisField 3 2)) ∧
      IsCompl (diagSubmodule (QuadraticAlgebra ℚ (-1) 0)
          (Fin 1 → QuadraticAlgebra ℚ (-1) 0))
        (antiDiagSubmodule (QuadraticAlgebra ℚ (-1) 0)
          (Fin 1 → QuadraticAlgebra ℚ (-1) 0)) ∧
      (let E := QuadraticAlgebra ℚ (-1) 0
       let B₁ := matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)
       ∀ (hsep₁ : B₁.SeparatingRight) (g : B₁.unitaryIsometrySubgroup),
         diagUnitaryEmbed B₁ g • diagLagr B₁ hsep₁ = diagLagr B₁ hsep₁) ∧
      (let E := QuadraticAlgebra ℚ (-1) 0
       ∃ T ∈ skewAdjointEnd (matrixSesqForm (starRingEnd E) (1 : Matrix (Fin 1) (Fin 1) E)),
         T ≠ 0) ∧
      (∃ m : (Fin 1 → GaloisField 3 2) ≃ₗ[GaloisField 3 2] (Fin 1 → GaloisField 3 2),
        m ≠ 1) := by
  let _ : Fact (¬ IsSquare (-1 : ℚ)) := ⟨fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]⟩
  let E := QuadraticAlgebra ℚ (-1) 0
  have h22_f9 : (2 : GaloisField 3 2) * 2 = 1 := by
    calc (2 : GaloisField 3 2) * 2 = ((3 : ℕ) : GaloisField 3 2) + 1 := by push_cast; ring
      _ = 1 := by rw [CharP.cast_eq_zero (GaloisField 3 2) 3, zero_add]
  let _inst₂ : StarRing (GaloisField 2 2) := starRingOfInvolutive
    (iterateFrobenius (GaloisField 2 2) 2 1)
    FiniteField.isQuadraticInvolution_frobenius_galoisField_two_two.involutive
  let B₂ := matrixSesqForm (starRingEnd (GaloisField 2 2))
    (1 : Matrix (Fin 1) (Fin 1) (GaloisField 2 2))
  have hsep₂ : B₂.SeparatingRight := fun v hv ↦ by
    ext i; rw [Fin.eq_zero i, Pi.zero_apply]
    have h0 := hv ![1]; dsimp only [B₂] at h0
    rw [matrixSesqForm_apply, dotProduct, Finset.univ_unique, Finset.sum_singleton] at h0
    simpa only [Fin.default_eq_zero, Fin.isValue, Matrix.one_mulVec, Function.comp_apply,
      Matrix.cons_val_zero, map_one, one_mul] using h0
  refine ⟨⟨hsep₂, ?_⟩,
    @isCompl_diagSubmodule_antiDiagSubmodule _ _ _ _ _ ⟨2, h22_f9, h22_f9⟩,
    @isCompl_diagSubmodule_antiDiagSubmodule _ _ _ _ _ (invertibleOfNonzero (two_ne_zero : (2 : E) ≠
      0)),
    fun hsep₁ g ↦ (doubledIsometryEmbed_smul_diagLagr_eq_self_iff _ _ g g).mpr rfl, ?_, ?_⟩
  · ext ⟨u, v⟩; simp only [toSubmodule_antiDiagLagr, toSubmodule_diagLagr]
    rw [antiDiagSubmodule_eq_diagSubmodule_of_two_eq_zero
      ((CharP.cast_eq_zero_iff (GaloisField 2 2) 2 2).mpr dvd_rfl)]
  · have h1 (v : Fin 1 → E) : (1 : Module.End E _) v = v := rfl
    refine ⟨(QuadraticAlgebra.omega : E) • (1 : Module.End E _), ?_, ?_⟩
    · rw [mem_skewAdjointEnd_iff]; intro x y; simp only [LinearMap.smul_apply, h1]
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, LinearMap.map_smul, smul_eq_mul,
        starRingEnd_apply, show star (QuadraticAlgebra.omega : E) =
          -QuadraticAlgebra.omega from by ext <;> simp, neg_mul]
    · intro h0
      have hv := congrFun (LinearMap.ext_iff.mp h0 (fun _ ↦ 1)) 0
      simp only [LinearMap.smul_apply, h1, LinearMap.zero_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul] at hv
      have him := congrArg QuadraticAlgebra.im hv
      rw [mul_one, QuadraticAlgebra.im_omega, QuadraticAlgebra.im_zero] at him
      exact one_ne_zero him
  · let m2 : (Fin 1 → GaloisField 3 2) ≃ₗ[GaloisField 3 2] (Fin 1 → GaloisField 3 2) :=
      { toFun := fun v ↦ (2 : GaloisField 3 2) • v, invFun := fun v ↦ (2 : GaloisField 3 2) • v
        map_add' := fun u v ↦ smul_add _ u v
        map_smul' := fun c u ↦ by
          change (2 : GaloisField 3 2) • (c • u) = c • ((2 : GaloisField 3 2) • u)
          rw [smul_smul, mul_comm, ← smul_smul]
        left_inv := fun v ↦ by dsimp only; rw [smul_smul, h22_f9, one_smul]
        right_inv := fun v ↦ by dsimp only; rw [smul_smul, h22_f9, one_smul] }
    refine ⟨m2, fun h ↦ one_ne_zero (α := GaloisField 3 2) ?_⟩
    have hv : (2 : GaloisField 3 2) * 1 = 1 := congrFun (DFunLike.congr_fun h (fun _ ↦ 1)) 0
    rw [mul_one] at hv
    calc (1 : GaloisField 3 2) = 2 - 1 := by ring
      _ = 1 - 1 := by rw [hv]
      _ = 0 := sub_self 1

end ConcreteWitnesses

end DoubledUnitary

end PaperLib

end
