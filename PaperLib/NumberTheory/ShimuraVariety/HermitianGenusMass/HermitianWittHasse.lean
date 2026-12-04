/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.AdicHermitianGenus

import Mathlib.Algebra.Field.Shrink
import Mathlib.Algebra.Ring.Shrink
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.NumberTheory.ClassFieldTheory.Global.HasseNorm.Quadratic
import TauCeti.NumberTheory.QuadraticForm.Global.AnisotropicPlaces
import TauCeti.NumberTheory.QuadraticForm.Global.ArchimedeanSymbol
import TauCeti.NumberTheory.QuadraticForm.Global.HigherRank
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Transport

import TauCeti.RingTheory.Norm.Quadratic

/-!
# Hermitian Witt Transitivity, Hasse Representation, and Local Square Invariance

Let $E / F$ be a quadratic extension ($[E : F] = 2$, $\sigma \ne 1$) in characteristic zero and let
$(V, H)$ be a Hermitian space over $(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`).
Building on `AdicHermitianGenus` and following N. Jacobson (*Duke Math. J.* **7** (1940), 564–573),
H. Braun (*Ann. of Math.* (2) **42** (1941), 831–868), G. Shimura (*Euler Products and Eisenstein
Series*, CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke, and J.-K. Yu (*Publ. Math. Inst.
Hautes Études Sci.* **93** (2001), 149–196), this module establishes under standard Lean axioms
(`0` megatheorems):

1. **Orthogonal complements, isometry extension, and global Hermitian Witt transitivity**:
   `orthComplement`, `finrank_orthComplement_add_one`, `orthComplementSpace`,
   `isTotallyPosDef_orthComplementSpace`, `extendOrthIsometry`,
   `restrictOrthIsometry`, and Jacobson quasi-reflection transitivity
   `exists_unitary_apply_eq_of_form_self_eq`.
2. **Global Hasse representation of totally positive scalars and local square invariance**:
   `exists_quadFForm_eq_of_isTotallyPositive` (in rank $\dim_E V \ge 2$) and
   `cmSpaceLocalInv_orthComplementSpace_eq_of_local_square`.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Complex Finset IsDedekindDomain Matrix NumberField NumberField.InfinitePlace QuadraticMap
  UnitaryShimura PaperLib.UnitaryShimura AdicLatticeGluing GenusInvariance AdicHermitianGenus
open scoped Matrix NumberField TensorProduct nonZeroDivisors AdicLatticeGluing GenusInvariance
  AdicHermitianGenus

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.HermitianWittHasse
/-! ### 1. Orthogonal Complements, Isometry Extension, and Global Hermitian Witt Transitivity -/

section OrthComplementAndWitt

private theorem charZero_of_algebra_hwh (F E : Type*) [Field F] [CharZero F] [Field E]
    [Algebra F E] : CharZero E :=
  ⟨fun _ _ h ↦ (Nat.cast_inj (R := F)).mp ((algebraMap F E).injective (by simpa using h))⟩

/-- Linear functional `x ↦ H.form x v₀` cutting out the orthogonal complement of `v₀`. -/
@[expose]
def orthFormLinear {F E V : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V) : V →ₗ[E] E where
  toFun w := H.form w v₀
  map_add' w₁ w₂ := by rw [map_add, LinearMap.add_apply]
  map_smul' c w := by rw [H.form_smul_left, RingHom.id_apply, smul_eq_mul]

/-- Orthogonal complement `{w ∈ V | H.form w v₀ = 0}` of `v₀ ∈ V` in `(V, H)`. -/
@[expose]
def orthComplement {F E V : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V) : Submodule E V :=
  LinearMap.ker (orthFormLinear H v₀)

/-- Membership in `orthComplement H v₀` is vanishing of `H.form w v₀`. -/
@[scoped simp]
theorem mem_orthComplement_iff {F E V : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] {H : CMHermitianSpace F E σ V} {v₀ w : V} :
    w ∈ orthComplement H v₀ ↔ H.form w v₀ = 0 := by rfl

private theorem form_vec_eq_zero_of_mem_orthComplement {F E V : Type*} [Field F] [Field E]
    [Algebra F E] {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
    {H : CMHermitianSpace F E σ V} {v₀ w : V} (hw : w ∈ orthComplement H v₀) :
    H.form v₀ w = 0 := by
  rw [H.symm w v₀, mem_orthComplement_iff.mp hw, map_zero]

private theorem sub_proj_mem_orthComplement {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V)
    {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) (w : V) :
    w - (H.form w v₀ / H.form v₀ v₀) • v₀ ∈ orthComplement H v₀ := by
  rw [mem_orthComplement_iff, map_sub, LinearMap.sub_apply, H.form_smul_left,
    div_mul_cancel₀ _ hv₀, sub_self]

/-- Codimension-one rank formula `finrank E (orthComplement H v₀) + 1 = finrank E V` when
`H.form v₀ v₀ ≠ 0`. -/
theorem finrank_orthComplement_add_one {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) {v₀ : V} (hv₀ : H.form v₀ v₀ ≠ 0) :
    Module.finrank E (orthComplement H v₀) + 1 = Module.finrank E V := by
  have hsurj : LinearMap.range (orthFormLinear H v₀) = ⊤ :=
    LinearMap.range_eq_top.mpr fun c ↦
      ⟨(c / H.form v₀ v₀) • v₀, by
        change H.form ((c / H.form v₀ v₀) • v₀) v₀ = c
        rw [H.form_smul_left, div_mul_cancel₀ _ hv₀]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (orthFormLinear H v₀)
  rw [hsurj, finrank_top, Module.finrank_self, add_comm] at h
  exact h

/-- Induced nondegenerate `CMHermitianSpace` on `orthComplement H v₀` when `H.form v₀ v₀ ≠ 0`. -/
@[expose]
def orthComplementSpace {F E V : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) : CMHermitianSpace F E σ (orthComplement H v₀) where
  form := LinearMap.mk₂'ₛₗ (RingHom.id E) (σ : E →+* E) (fun x y ↦ H.form x.1 y.1)
    (fun _ _ _ ↦ by rw [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun _ _ _ ↦ by rw [SetLike.val_smul, H.form_smul_left, RingHom.id_apply, smul_eq_mul])
    (fun x y₁ y₂ ↦ map_add (H.form x.1) y₁.1 y₂.1)
    (fun c x y ↦ map_smulₛₗ (H.form x.1) c y.1)
  symm x y := H.symm x.1 y.1
  nondegenerate x hx := Subtype.ext <| H.nondegenerate x.1 fun v ↦ by
    have hv : v = (H.form v v₀ / H.form v₀ v₀) • v₀ +
        (v - (H.form v v₀ / H.form v₀ v₀) • v₀) := by abel
    rw [hv, map_add, H.form_smul_right, mem_orthComplement_iff.mp x.2, mul_zero, zero_add]
    exact hx ⟨v - (H.form v v₀ / H.form v₀ v₀) • v₀, sub_proj_mem_orthComplement H hv₀ v⟩

/-- Pointwise evaluation of `(orthComplementSpace H v₀ hv₀).form`. -/
@[scoped simp]
theorem orthComplementSpace_form_apply {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (x y : orthComplement H v₀) :
    (orthComplementSpace H v₀ hv₀).form x y = H.form x.1 y.1 := by rfl

/-- Total positive-definiteness descends from `H` to `orthComplementSpace H v₀ hv₀`. -/
theorem isTotallyPosDef_orthComplementSpace {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (hpos : H.IsTotallyPosDef) :
    (orthComplementSpace H v₀ hv₀).IsTotallyPosDef :=
  ⟨hpos.1, fun ι φ hcomp x hx ↦ hpos.2 ι φ hcomp x.1 (fun h0 ↦ hx (Subtype.ext h0))⟩

/-- Orthogonal projection onto `orthComplement H v₀` along a non-isotropic vector `v₀`. -/
@[expose]
def orthProj {F E V : Type*} [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E}
    [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) : V →ₗ[E] orthComplement H v₀ where
  toFun w := ⟨w - (H.form w v₀ / H.form v₀ v₀) • v₀, by exact sub_proj_mem_orthComplement H hv₀ w⟩
  map_add' w₁ w₂ := Subtype.ext <| by
    change (w₁ + w₂) - (H.form (w₁ + w₂) v₀ / H.form v₀ v₀) • v₀ =
      (w₁ - (H.form w₁ v₀ / H.form v₀ v₀) • v₀) + (w₂ - (H.form w₂ v₀ / H.form v₀ v₀) • v₀)
    rw [map_add, LinearMap.add_apply, add_div, add_smul]
    abel
  map_smul' c w := Subtype.ext <| by
    change c • w - (H.form (c • w) v₀ / H.form v₀ v₀) • v₀ =
      c • (w - (H.form w v₀ / H.form v₀ v₀) • v₀)
    rw [H.form_smul_left, mul_div_assoc, mul_smul, smul_sub]

/-- Extension of an `E`-linear equivalence `ψ` on `orthComplement H v₀` to `V ≃ₗ[E] V` fixing `v₀`
along the orthogonal splitting `V = E v₀ ⊕ orthComplement H v₀`. -/
@[expose]
def extendOrthIsometry {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0)
    (ψ : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀) : V ≃ₗ[E] V where
  toFun w := (H.form w v₀ / H.form v₀ v₀) • v₀ + (ψ (orthProj H v₀ hv₀ w)).1
  invFun w := (H.form w v₀ / H.form v₀ v₀) • v₀ + (ψ.symm (orthProj H v₀ hv₀ w)).1
  map_add' w₁ w₂ := by
    rw [map_add (orthProj H v₀ hv₀), map_add ψ, Submodule.coe_add, map_add H.form,
      LinearMap.add_apply, add_div, add_smul]
    abel
  map_smul' c w := by
    dsimp only [RingHom.id_apply]
    rw [H.form_smul_left, mul_div_assoc, mul_smul, LinearMap.map_smul, LinearEquiv.map_smul,
      SetLike.val_smul, smul_add]
  left_inv w := by
    dsimp only
    set c : E := H.form w v₀ / H.form v₀ v₀
    set u : orthComplement H v₀ := ψ (orthProj H v₀ hv₀ w)
    have hz_form : H.form (c • v₀ + u.1) v₀ = H.form w v₀ := by
      rw [map_add, LinearMap.add_apply, H.form_smul_left, mem_orthComplement_iff.mp u.2, add_zero,
        div_mul_cancel₀ _ hv₀]
    have hz_proj : orthProj H v₀ hv₀ (c • v₀ + u.1) = u := Subtype.ext <| by
      change (c • v₀ + u.1) - (H.form (c • v₀ + u.1) v₀ / H.form v₀ v₀) • v₀ = u.1
      rw [hz_form]
      change (c • v₀ + u.1) - c • v₀ = u.1
      abel
    rw [hz_form, hz_proj, ψ.symm_apply_apply]
    change c • v₀ + (w - c • v₀) = w
    abel
  right_inv w := by
    dsimp only
    set c : E := H.form w v₀ / H.form v₀ v₀
    set u : orthComplement H v₀ := ψ.symm (orthProj H v₀ hv₀ w)
    have hz_form : H.form (c • v₀ + u.1) v₀ = H.form w v₀ := by
      rw [map_add, LinearMap.add_apply, H.form_smul_left, mem_orthComplement_iff.mp u.2, add_zero,
        div_mul_cancel₀ _ hv₀]
    have hz_proj : orthProj H v₀ hv₀ (c • v₀ + u.1) = u := Subtype.ext <| by
      change (c • v₀ + u.1) - (H.form (c • v₀ + u.1) v₀ / H.form v₀ v₀) • v₀ = u.1
      rw [hz_form]
      change (c • v₀ + u.1) - c • v₀ = u.1
      abel
    rw [hz_form, hz_proj, ψ.apply_symm_apply]
    change c • v₀ + (w - c • v₀) = w
    abel

/-- `extendOrthIsometry` fixes `v₀`. -/
@[scoped simp]
theorem extendOrthIsometry_vec {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (ψ : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀) :
    extendOrthIsometry H v₀ hv₀ ψ v₀ = v₀ := by
  have hp : orthProj H v₀ hv₀ v₀ = 0 := Subtype.ext <| by
    change v₀ - (H.form v₀ v₀ / H.form v₀ v₀) • v₀ = 0
    rw [div_self hv₀, one_smul, sub_self]
  change (H.form v₀ v₀ / H.form v₀ v₀) • v₀ + (ψ (orthProj H v₀ hv₀ v₀)).1 = v₀
  rw [div_self hv₀, one_smul, hp, map_zero, Submodule.coe_zero, add_zero]

/-- `extendOrthIsometry` agrees with `ψ` on `orthComplement H v₀`. -/
@[scoped simp]
theorem extendOrthIsometry_coe {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (ψ : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀)
    (u : orthComplement H v₀) :
    extendOrthIsometry H v₀ hv₀ ψ u.1 = (ψ u).1 := by
  have hu0 : H.form u.1 v₀ = 0 := mem_orthComplement_iff.mp u.2
  have hp : orthProj H v₀ hv₀ u.1 = u := Subtype.ext <| by
    change u.1 - (H.form u.1 v₀ / H.form v₀ v₀) • v₀ = u.1
    rw [hu0, zero_div, zero_smul, sub_zero]
  change (H.form u.1 v₀ / H.form v₀ v₀) • v₀ + (ψ (orthProj H v₀ hv₀ u.1)).1 = (ψ u).1
  rw [hu0, zero_div, zero_smul, zero_add, hp]

/-- When `ψ` preserves `(orthComplementSpace H v₀ hv₀).form`, `extendOrthIsometry`
preserves `H.form` on all of `V`. -/
theorem extendOrthComplementIsometry_form {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (ψ : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀)
    (hψ : ∀ x y : orthComplement H v₀,
      (orthComplementSpace H v₀ hv₀).form (ψ x) (ψ y) = (orthComplementSpace H v₀ hv₀).form x y)
    (x y : V) :
    H.form (extendOrthIsometry H v₀ hv₀ ψ x)
      (extendOrthIsometry H v₀ hv₀ ψ y) = H.form x y := by
  set cx : E := H.form x v₀ / H.form v₀ v₀
  set cy : E := H.form y v₀ / H.form v₀ v₀
  set ux : orthComplement H v₀ := orthProj H v₀ hv₀ x
  set uy : orthComplement H v₀ := orthProj H v₀ hv₀ y
  have hx_decomp : x = cx • v₀ + ux.1 := by
    change x = cx • v₀ + (x - cx • v₀)
    abel
  have hy_decomp : y = cy • v₀ + uy.1 := by
    change y = cy • v₀ + (y - cy • v₀)
    abel
  have hψ_xy : H.form (ψ ux).1 (ψ uy).1 = H.form ux.1 uy.1 := hψ ux uy
  change H.form (cx • v₀ + (ψ ux).1) (cy • v₀ + (ψ uy).1) = H.form x y
  conv_rhs => rw [hx_decomp, hy_decomp]
  simp only [map_add, LinearMap.add_apply, H.form_smul_left, H.form_smul_right,
    mem_orthComplement_iff.mp ux.2, mem_orthComplement_iff.mp (ψ ux).2,
    form_vec_eq_zero_of_mem_orthComplement uy.2, form_vec_eq_zero_of_mem_orthComplement (ψ uy).2,
    mul_zero, add_zero, zero_add, hψ_xy]

/-- Restriction of a global `H`-isometry `Φ : V ≃ₗ[E] V` fixing `v₀` to `orthComplement H v₀`. -/
@[expose]
def restrictOrthIsometry {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (Φ : V ≃ₗ[E] V) (hΦ_form : ∀ x y : V, H.form (Φ x) (Φ y) = H.form x y)
    (hΦ_v₀ : Φ v₀ = v₀) : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀ where
  toFun u := ⟨Φ u.1, mem_orthComplement_iff.mpr <|
    (congrArg (H.form (Φ u.1)) hΦ_v₀.symm).trans
      ((hΦ_form u.1 v₀).trans (mem_orthComplement_iff.mp u.2))⟩
  invFun u := ⟨Φ.symm u.1, mem_orthComplement_iff.mpr <|
    (hΦ_form (Φ.symm u.1) v₀).symm.trans <| by
      rw [Φ.apply_symm_apply, hΦ_v₀]
      exact mem_orthComplement_iff.mp u.2⟩
  map_add' u₁ u₂ := Subtype.ext (map_add Φ u₁.1 u₂.1)
  map_smul' c u := Subtype.ext (Φ.map_smul c u.1)
  left_inv u := Subtype.ext (Φ.symm_apply_apply u.1)
  right_inv u := Subtype.ext (Φ.apply_symm_apply u.1)

/-- Underlying vector of `restrictOrthIsometry`. -/
@[scoped simp]
theorem restrictOrthIsometry_coe {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (Φ : V ≃ₗ[E] V) (hΦ_form : ∀ x y : V, H.form (Φ x) (Φ y) = H.form x y)
    (hΦ_v₀ : Φ v₀ = v₀) (u : orthComplement H v₀) :
    (restrictOrthIsometry H v₀ Φ hΦ_form hΦ_v₀ u).1 = Φ u.1 := by rfl

/-- `restrictOrthIsometry` preserves `(orthComplementSpace H v₀ hv₀).form`. -/
theorem restrictOrthComplementIsometry_form {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (Φ : V ≃ₗ[E] V)
    (hΦ_form : ∀ x y : V, H.form (Φ x) (Φ y) = H.form x y) (hΦ_v₀ : Φ v₀ = v₀)
    (x y : orthComplement H v₀) :
    (orthComplementSpace H v₀ hv₀).form
      (restrictOrthIsometry H v₀ Φ hΦ_form hΦ_v₀ x)
      (restrictOrthIsometry H v₀ Φ hΦ_form hΦ_v₀ y) =
      (orthComplementSpace H v₀ hv₀).form x y :=
  hΦ_form x.1 y.1

/-- Uniqueness of extension: any `E`-linear equivalence `Φ : V ≃ₗ[E] V` fixing `v₀` and agreeing
with `ψ` on `orthComplement H v₀` equals `extendOrthIsometry H v₀ hv₀ ψ`. -/
theorem eq_extendOrthComplementIsometry_of_fixes {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (ψ : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀)
    (Φ : V ≃ₗ[E] V) (hΦ_v₀ : Φ v₀ = v₀)
    (hΦ_orth : ∀ u : orthComplement H v₀, Φ u.1 = (ψ u).1) :
    Φ = extendOrthIsometry H v₀ hv₀ ψ := by
  ext w
  set c : E := H.form w v₀ / H.form v₀ v₀
  have hw : w = c • v₀ + (orthProj H v₀ hv₀ w).1 := by
    change w = c • v₀ + (w - c • v₀)
    abel
  conv_lhs => rw [hw]
  rw [map_add, Φ.map_smul, hΦ_v₀, hΦ_orth (orthProj H v₀ hv₀ w)]
  rfl

/-- Extending `restrictOrthIsometry` recovers the original global `H`-isometry `Φ`. -/
@[scoped simp]
theorem extend_restrictOrthComplementIsometry {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (Φ : V ≃ₗ[E] V)
    (hΦ_form : ∀ x y : V, H.form (Φ x) (Φ y) = H.form x y) (hΦ_v₀ : Φ v₀ = v₀) :
    extendOrthIsometry H v₀ hv₀
      (restrictOrthIsometry H v₀ Φ hΦ_form hΦ_v₀) = Φ :=
  (eq_extendOrthComplementIsometry_of_fixes H v₀ hv₀ _ Φ hΦ_v₀ fun _ ↦ rfl).symm

/-- Restricting `extendOrthIsometry` recovers `ψ`. -/
@[scoped simp]
theorem restrict_extendOrthComplementIsometry {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V) (v₀ : V)
    (hv₀ : H.form v₀ v₀ ≠ 0) (ψ : orthComplement H v₀ ≃ₗ[E] orthComplement H v₀)
    (hψ : ∀ x y : orthComplement H v₀,
      (orthComplementSpace H v₀ hv₀).form (ψ x) (ψ y) = (orthComplementSpace H v₀ hv₀).form x y) :
    restrictOrthIsometry H v₀ (extendOrthIsometry H v₀ hv₀ ψ)
      (extendOrthComplementIsometry_form H v₀ hv₀ ψ hψ)
      (extendOrthIsometry_vec H v₀ hv₀ ψ) = ψ := by
  ext u
  exact extendOrthIsometry_coe H v₀ hv₀ ψ u

private theorem jacobsonReflection_cancel {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) (u : V) {μ : E} (hμ0 : μ ≠ 0) (hμ_tr : μ + σ μ = H.form u u)
    (w : V) :
    (w - (H.form w u / μ) • u) - (H.form (w - (H.form w u / μ) • u) u / σ μ) • u = w := by
  have hσμ0 : σ μ ≠ 0 := (map_ne_zero σ).mpr hμ0
  have hinner : H.form (w - (H.form w u / μ) • u) u = -(H.form w u * σ μ / μ) := by
    rw [map_sub, LinearMap.sub_apply, H.form_smul_left, ← hμ_tr]
    field_simp [hμ0]
    ring
  rw [hinner]
  have hcoeff : -(H.form w u * σ μ / μ) / σ μ = -(H.form w u / μ) := by
    field_simp [hμ0, hσμ0]
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

private def jacobsonReflection {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (hσ_inv : Function.Involutive σ) [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) (u : V) {μ : E} (hμ0 : μ ≠ 0) (hμ_tr : μ + σ μ = H.form u u) :
    V ≃ₗ[E] V where
  toFun w := w - (H.form w u / μ) • u
  invFun w := w - (H.form w u / σ μ) • u
  map_add' w₁ w₂ := by
    rw [map_add, LinearMap.add_apply, add_div, add_smul]
    abel
  map_smul' c w := by
    dsimp only [RingHom.id_apply]
    rw [H.form_smul_left, mul_div_assoc, mul_smul, smul_sub]
  left_inv w := jacobsonReflection_cancel H u hμ0 hμ_tr w
  right_inv w := by
    dsimp only
    have hinv_eq : σ (σ μ) = μ := hσ_inv μ
    have htr' : σ μ + σ (σ μ) = H.form u u := by rw [hinv_eq, add_comm, hμ_tr]
    have hc := jacobsonReflection_cancel H u ((map_ne_zero σ).mpr hμ0) htr' w
    rwa [hinv_eq] at hc

private theorem jacobsonReflection_apply {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (hσ_inv : Function.Involutive σ) [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) (u : V) {μ : E} (hμ0 : μ ≠ 0) (hμ_tr : μ + σ μ = H.form u u)
    (w : V) :
    jacobsonReflection hσ_inv H u hμ0 hμ_tr w = w - (H.form w u / μ) • u := rfl

private theorem jacobsonReflection_form {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (hσ_inv : Function.Involutive σ) [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) (u : V) {μ : E} (hμ0 : μ ≠ 0) (hμ_tr : μ + σ μ = H.form u u)
    (w₁ w₂ : V) :
    H.form (jacobsonReflection hσ_inv H u hμ0 hμ_tr w₁)
      (jacobsonReflection hσ_inv H u hμ0 hμ_tr w₂) = H.form w₁ w₂ := by
  have hσμ0 : σ μ ≠ 0 := (map_ne_zero σ).mpr hμ0
  rw [jacobsonReflection_apply, jacobsonReflection_apply]
  simp only [map_sub, LinearMap.sub_apply, H.form_smul_left, H.form_smul_right, map_div₀,
    H.symm w₂ u, ← hμ_tr]
  field_simp [hμ0, hσμ0]
  ring

/-- **Global Hermitian Witt Transitivity (Jacobson Quasi-Reflection Theorem)**: over any
characteristic-zero quadratic extension `E / F` (`σ ≠ 1`), if `x, y : V` satisfy
`H.form x x = H.form y y ≠ 0`, there exists an `E`-linear `H`-isometry `Φ : V ≃ₗ[E] V` carrying `x`
to `y`. -/
theorem exists_unitary_apply_eq_of_form_self_eq {F E V : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] (H : CMHermitianSpace F E σ V)
    {x y : V} (hxy : H.form x x = H.form y y) (hx : H.form x x ≠ 0) :
    ∃ Φ : V ≃ₗ[E] V, (∀ u w : V, H.form (Φ u) (Φ w) = H.form u w) ∧ Φ x = y := by
  have : CharZero E := charZero_of_algebra_hwh F E
  have hσ_inv : Function.Involutive σ := cmInvolutive_of_ne_one hσ
  set t : E := H.form x x
  have hy_eq : H.form y y = t := hxy.symm
  have hσt : σ t = t := H.conj_form_self x
  by_cases hdiff : t - H.form x y ≠ 0
  · set μ : E := t - H.form x y
    have hμ_tr : μ + σ μ = H.form (x - y) (x - y) := by
      simp only [μ, map_sub, LinearMap.sub_apply, hσt, ← H.symm x y, hy_eq]
      ring
    refine ⟨jacobsonReflection hσ_inv H (x - y) hdiff hμ_tr,
      jacobsonReflection_form hσ_inv H (x - y) hdiff hμ_tr, ?_⟩
    rw [jacobsonReflection_apply, map_sub, show H.form x x - H.form x y = μ from rfl,
      div_self hdiff, one_smul, sub_sub_cancel]
  · push Not at hdiff
    have hxy_form : H.form x y = t := (sub_eq_zero.mp hdiff).symm
    have hyx_form : H.form y x = t := by rw [H.symm x y, hxy_form, hσt]
    have hμ₁0 : (2 : E) * t ≠ 0 := mul_ne_zero two_ne_zero hx
    have hμ₁_tr : (2 : E) * t + σ ((2 : E) * t) = H.form (x + y) (x + y) := by
      simp only [map_mul, map_ofNat, hσt, map_add, LinearMap.add_apply, hxy_form, hyx_form, hy_eq]
      ring
    let s₁ := jacobsonReflection hσ_inv H (x + y) hμ₁0 hμ₁_tr
    have hs₁_x : s₁ x = -y := by
      rw [jacobsonReflection_apply, map_add, hxy_form,
        show t + t = (2 : E) * t by ring, div_self hμ₁0, one_smul]
      abel
    have hμ₂0 : t / 2 ≠ 0 := div_ne_zero hx two_ne_zero
    have hμ₂_tr : t / 2 + σ (t / 2) = H.form y y := by
      rw [map_div₀, map_ofNat, hσt, hy_eq]
      ring
    let s₂ := jacobsonReflection hσ_inv H y hμ₂0 hμ₂_tr
    have hs₂_negy : s₂ (-y) = y := by
      rw [jacobsonReflection_apply, map_neg, LinearMap.neg_apply, hy_eq]
      have hdiv : -t / (t / 2) = -(1 + 1 : E) := by
        field_simp [hx]
        ring
      rw [hdiv, neg_smul, sub_neg_eq_add, add_smul, one_smul]
      abel
    refine ⟨s₁.trans s₂, fun u w ↦ ?_, ?_⟩
    · change H.form (s₂ (s₁ u)) (s₂ (s₁ w)) = H.form u w
      rw [jacobsonReflection_form, jacobsonReflection_form]
    · change s₂ (s₁ x) = y
      rw [hs₁_x, hs₂_negy]

end OrthComplementAndWitt

/-! ### 2. Global Hasse Representation in Rank at Least Two and Local Square Invariance -/

section HermitianHasseAndLocalSquare

open TauCeti

private theorem nondegenerate_quadFForm_hwh {F E V : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) : H.quadFForm.Nondegenerate := by
  have : CharZero E := charZero_of_algebra_hwh F E
  obtain ⟨_, δ, hδ0, hσδ, _⟩ := exists_cmDiscr_anti_inv (F := F) (E := E) hσ
  apply QuadraticMap.nondegenerate_of_ker_polarBilin_eq_bot
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hpolar_zero : ∀ y : V, H.form x y + σ (H.form x y) = 0 := fun y ↦ by
    have hy : QuadraticMap.polar H.quadFForm x y = 0 := LinearMap.congr_fun hx y
    have hmap := congrArg (algebraMap F E) hy
    rw [QuadraticMap.polar, map_sub, map_sub, map_zero, H.algebraMap_quadFForm hσ (x + y),
      H.algebraMap_quadFForm hσ x, H.algebraMap_quadFForm hσ y] at hmap
    have hexp : H.form (x + y) (x + y) - H.form x x - H.form y y =
        H.form x y + σ (H.form x y) := by
      simp only [map_add, LinearMap.add_apply, H.symm x y]
      ring
    rwa [hexp] at hmap
  refine H.nondegenerate x fun y ↦ ?_
  have h1 := hpolar_zero y
  have h2 := hpolar_zero (δ • y)
  rw [H.form_smul_right, map_mul, hσδ, map_neg, hσδ, neg_neg] at h2
  have h3 : -H.form x y + σ (H.form x y) = 0 :=
    (mul_eq_zero.mp (show δ * (-H.form x y + σ (H.form x y)) = 0 by linear_combination h2))
      |>.resolve_left hδ0
  exact (mul_eq_zero.mp (show (2 : E) * H.form x y = 0 by linear_combination h1 - h3))
    |>.resolve_left two_ne_zero

private theorem not_anisotropic_ternary_iff_hilbertSymbol_eq_one_hwh {K : Type*} [Field K]
    [CharZero K] (w : Fin 3 → Kˣ) :
    ¬ (weightedSumSquares K fun i : Fin 3 ↦ (w i : K)).Anisotropic ↔
      TauCeti.hilbertSymbol (-(w 1 * (w 0)⁻¹)) (-(w 2 * (w 0)⁻¹)) = 1 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [TauCeti.hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares]
  refine not_congr ⟨fun h z hz ↦ h z ?_, fun h z hz ↦ h z ?_⟩
  · rw [weightedSumSquares_apply, Fin.sum_univ_three] at hz ⊢
    change (1 : K) • (z 0 * z 0) + -((-(w 1 * (w 0)⁻¹) : Kˣ) : K) • (z 1 * z 1) +
      -((-(w 2 * (w 0)⁻¹) : Kˣ) : K) • (z 2 * z 2) = 0 at hz
    simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, neg_neg,
      smul_eq_mul] at hz ⊢
    have hmul : ∀ c : K, (w 0 : K) * (c * (w 0 : K)⁻¹) = c := fun c ↦ by
      rw [mul_comm (w 0 : K), mul_assoc, inv_mul_cancel₀ (w 0).ne_zero, mul_one]
    linear_combination (w 0 : K) * hz - (z 1 * z 1) * hmul (w 1) - (z 2 * z 2) * hmul (w 2)
  · rw [weightedSumSquares_apply, Fin.sum_univ_three] at hz ⊢
    change (1 : K) • (z 0 * z 0) + -((-(w 1 * (w 0)⁻¹) : Kˣ) : K) • (z 1 * z 1) +
      -((-(w 2 * (w 0)⁻¹) : Kˣ) : K) • (z 2 * z 2) = 0
    simp only [Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val, neg_neg,
      smul_eq_mul] at hz ⊢
    linear_combination (w 0 : K)⁻¹ * hz - (z 0 * z 0) * inv_mul_cancel₀ (w 0).ne_zero

private theorem hilbertSymbol_map_of_not_anisotropic_ternary_hwh {L M : Type*} [Field L] [Field M]
    [CharZero M] (f : L →+* M) (w : Fin 3 → Lˣ)
    (h : ¬ (weightedSumSquares M fun i : Fin 3 ↦ f (w i : L)).Anisotropic) :
    TauCeti.hilbertSymbol (Units.map f.toMonoidHom (-(w 1 * (w 0)⁻¹)))
      (Units.map f.toMonoidHom (-(w 2 * (w 0)⁻¹))) = 1 := by
  have hsym := (not_anisotropic_ternary_iff_hilbertSymbol_eq_one_hwh
    (fun i : Fin 3 ↦ Units.map f.toMonoidHom (w i))).mp h
  rwa [show -(Units.map f.toMonoidHom (w 1) * (Units.map f.toMonoidHom (w 0))⁻¹) =
        Units.map f.toMonoidHom (-(w 1 * (w 0)⁻¹)) from Units.ext (by simp),
      show -(Units.map f.toMonoidHom (w 2) * (Units.map f.toMonoidHom (w 0))⁻¹) =
        Units.map f.toMonoidHom (-(w 2 * (w 0)⁻¹)) from Units.ext (by simp)] at hsym

private theorem hilbertSymbol_ternary_zero_of_local_hwh {L₀ : Type} [Field L₀] [NumberField L₀]
    (d a : L₀ˣ)
    (hfin : ∀ v : HeightOneSpectrum (𝓞 L₀),
      TauCeti.hilbertSymbol (v.unitAtFinitePlace d) (v.unitAtFinitePlace a) = 1)
    (hreal : ∀ wr : {wr : InfinitePlace L₀ // wr.IsReal},
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace wr d) (TauCeti.unitAtRealPlace wr a) = 1) :
    TauCeti.hilbertSymbol d a = 1 := by
  by_cases hsq : IsSquare (d : L₀)
  · let : Invertible (2 : L₀) := invertibleOfNonzero two_ne_zero
    exact TauCeti.hilbertSymbol_eq_one_of_isSquare_left (Units.isSquare_coe_iff.mp hsq) a
  · rw [TauCeti.hilbertSymbol_eq_one_iff]
    refine (TauCeti.ClassFieldTheory.exists_sq_sub_mul_sq_iff_forall_completion hsq a).mpr
      ⟨fun v ↦ ?_, fun winf ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := (TauCeti.hilbertSymbol_eq_one_iff (v.unitAtFinitePlace d)
        (v.unitAtFinitePlace a)).mp (hfin v)
      exact ⟨x, y, by simpa only [HeightOneSpectrum.unitAtFinitePlace_apply] using hxy⟩
    · refine (TauCeti.hilbertSymbol_eq_one_iff
        (Units.map (algebraMap L₀ winf.Completion).toMonoidHom d)
        (Units.map (algebraMap L₀ winf.Completion).toMonoidHom a)).mp ?_
      rcases winf.isReal_or_isComplex with hwr | hwc
      · exact TauCeti.hilbertSymbol_completion_eq_unitAtRealPlace ⟨winf, hwr⟩ d a ▸
          hreal ⟨winf, hwr⟩
      · exact TauCeti.hilbertSymbol_completion_eq_one_of_isComplex hwc _ _

private theorem not_anisotropic_presentedForm_three_of_isLocallyIsotropic_hwh {L : Type*} [Field L]
    [NumberField L] (p : RegularFormPresentation L) (hp : p.1 = 3)
    (hloc : (presentedForm p).IsLocallyIsotropic) :
    ¬ (presentedForm p).Anisotropic := by
  obtain ⟨n, w⟩ := p
  dsimp only at hp
  subst hp
  rw [presentedForm_eq_weightedSumSquares_coe, not_anisotropic_ternary_iff_hilbertSymbol_eq_one_hwh]
  let d : Lˣ := -(w 1 * (w 0)⁻¹)
  let a : Lˣ := -(w 2 * (w 0)⁻¹)
  change TauCeti.hilbertSymbol d a = 1
  obtain ⟨hfin_loc, hreal_loc⟩ := (QuadraticForm.isLocallyIsotropic_iff _).mp hloc
  have hfin : ∀ v : HeightOneSpectrum (𝓞 L),
      TauCeti.hilbertSymbol (v.unitAtFinitePlace d) (v.unitAtFinitePlace a) = 1 := fun v ↦ by
    have hv := hfin_loc v
    rw [presentedForm_eq_weightedSumSquares_coe,
      Equivalent.anisotropic_iff ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v _⟩] at hv
    have hu : ∀ u : Lˣ, v.unitAtFinitePlace u =
        Units.map (algebraMap L (v.adicCompletion L)).toMonoidHom u := fun _ ↦ Units.ext (by simp)
    rw [hu, hu]
    exact hilbertSymbol_map_of_not_anisotropic_ternary_hwh (algebraMap L (v.adicCompletion L)) w hv
  have hreal : ∀ wr : {wr : InfinitePlace L // wr.IsReal},
      TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace wr d)
        (TauCeti.unitAtRealPlace wr a) = 1 := fun wr ↦ by
    have hwr := hreal_loc wr
    rw [presentedForm_eq_weightedSumSquares_coe,
      Equivalent.anisotropic_iff ⟨QuadraticForm.atRealPlaceWeightedSumSquares wr _⟩] at hwr
    have hu : ∀ u : Lˣ, TauCeti.unitAtRealPlace wr u =
        Units.map (embedding_of_isReal wr.2).toMonoidHom u := fun _ ↦ Units.ext (by simp)
    rw [hu, hu]
    exact hilbertSymbol_map_of_not_anisotropic_ternary_hwh (embedding_of_isReal wr.2) w hwr
  have : Small.{0} L := Module.Finite.small.{0} ℚ L
  let e : Shrink.{0} L ≃+* L := Shrink.ringEquiv L
  have : NumberField (Shrink.{0} L) := .of_ringEquiv L (Shrink.{0} L) e.symm
  let d₀ : (Shrink.{0} L)ˣ := Units.map (e.symm : L →* Shrink.{0} L) d
  let a₀ : (Shrink.{0} L)ˣ := Units.map (e.symm : L →* Shrink.{0} L) a
  have hd₀ : Units.map (e : Shrink.{0} L →* L) d₀ = d := Units.ext (e.apply_symm_apply d)
  have ha₀ : Units.map (e : Shrink.{0} L →* L) a₀ = a := Units.ext (e.apply_symm_apply a)
  rw [← hd₀, ← ha₀, TauCeti.hilbertSymbol_units_map_ringEquiv e]
  refine hilbertSymbol_ternary_zero_of_local_hwh d₀ a₀ (fun v₀ ↦ ?_) (fun wr₀ ↦ ?_)
  · rw [← TauCeti.hilbertSymbol_unitAtFinitePlace_equivOfRingEquiv e v₀ d₀ a₀, hd₀, ha₀]
    exact hfin _
  · rw [← TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e wr₀ d₀,
      ← TauCeti.unitAtRealPlace_realEquivOfRingEquiv_units_map e wr₀ a₀, hd₀, ha₀]
    exact hreal _

private theorem not_anisotropic_presentedForm_of_four_le_hwh {L : Type*} [Field L] [NumberField L]
    {n : ℕ} (hn4 : 4 ≤ n) :
    ∀ (w : Fin n → Lˣ),
      (presentedForm ⟨n, w⟩).IsLocallyIsotropic → ¬ (presentedForm ⟨n, w⟩).Anisotropic := by
  induction n, hn4 using Nat.le_induction with
  | base =>
    intro w hloc
    let : Invertible (2 : L) := invertibleOfNonzero two_ne_zero
    exact QuadraticForm.not_anisotropic_of_isLocallyIsotropic_quaternary
      (nondegenerate_presentedForm ⟨4, w⟩) (Module.finrank_fin_fun L) hloc
      (fun _ _ _ q hq3 hqloc ↦
        not_anisotropic_presentedForm_three_of_isLocallyIsotropic_hwh q hq3 hqloc)
  | succ m _ ih =>
    intro w hloc
    have hrank5 : 5 ≤ Module.finrank L (Fin (m + 1) → L) := by
      rw [Module.finrank_fin_fun]
      omega
    refine QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_five_le_finrank
      (nondegenerate_presentedForm ⟨m + 1, w⟩) hrank5 hloc ?_
    rintro ⟨k, wk⟩ hk hkloc
    rw [Module.finrank_fin_fun] at hk
    dsimp only at hk
    have hkm : k = m := by omega
    subst hkm
    exact ih wk hkloc

private theorem not_anisotropic_iff_isLocallyIsotropic_of_three_le_hwh {L : Type*} [Field L]
    [NumberField L] {W : Type*} [AddCommGroup W] [Module L W] {Q : QuadraticForm L W}
    (hQ : Q.Nondegenerate) (hrank : 3 ≤ Module.finrank L W) :
    ¬ Q.Anisotropic ↔ Q.IsLocallyIsotropic := by
  refine ⟨Q.isLocallyIsotropic_of_not_anisotropic, fun hloc ↦ ?_⟩
  let : Invertible (2 : L) := invertibleOfNonzero two_ne_zero
  have : FiniteDimensional L W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨⟨n, w⟩, hQw⟩ := exists_presentedForm_equivalent Q hQ
  have hn : n = Module.finrank L W := by
    obtain ⟨e⟩ := hQw
    simpa using e.toLinearEquiv.finrank_eq.symm
  rw [hQw.anisotropic_iff]
  have hloc_w := (QuadraticForm.QuadraticMap.Equivalent.isLocallyIsotropic_iff hQw).mp hloc
  by_cases hn3 : n = 3
  · subst hn3
    exact not_anisotropic_presentedForm_three_of_isLocallyIsotropic_hwh ⟨3, w⟩ rfl hloc_w
  · exact not_anisotropic_presentedForm_of_four_le_hwh (by omega) w hloc_w

private def auxReprSpace {F E V : Type*} [Field F] [Field E] [Algebra F E]
    {σ : E ≃ₐ[F] E} (hσ_inv : Function.Involutive σ) [AddCommGroup V] [Module E V]
    (H : CMHermitianSpace F E σ V) {t : F} (ht_ne : t ≠ 0) :
    CMHermitianSpace F E σ (V × E) where
  form := LinearMap.mk₂'ₛₗ (RingHom.id E) (σ : E →+* E)
    (fun x y ↦ H.form x.1 y.1 - algebraMap F E t * x.2 * σ y.2)
    (fun x₁ x₂ y ↦ by
      change H.form (x₁.1 + x₂.1) y.1 - algebraMap F E t * (x₁.2 + x₂.2) * σ y.2 = _
      rw [map_add, LinearMap.add_apply]
      ring)
    (fun c x y ↦ by
      change H.form (c • x.1) y.1 - algebraMap F E t * (c * x.2) * σ y.2 =
        c * (H.form x.1 y.1 - algebraMap F E t * x.2 * σ y.2)
      rw [H.form_smul_left]
      ring)
    (fun x y₁ y₂ ↦ by
      change H.form x.1 (y₁.1 + y₂.1) - algebraMap F E t * x.2 * σ (y₁.2 + y₂.2) = _
      rw [map_add (H.form x.1), map_add σ]
      ring)
    (fun c x y ↦ by
      change H.form x.1 (c • y.1) - algebraMap F E t * x.2 * σ (c * y.2) =
        σ c * (H.form x.1 y.1 - algebraMap F E t * x.2 * σ y.2)
      rw [H.form_smul_right, map_mul σ]
      ring)
  symm x y := by
    dsimp only [LinearMap.mk₂'ₛₗ_apply]
    rw [H.symm x.1 y.1, map_sub, map_mul, map_mul, σ.commutes t, hσ_inv y.2]
    ring
  nondegenerate x hx := by
    have hx1 : x.1 = 0 := H.nondegenerate x.1 fun w ↦ by
      have hw := hx (w, 0)
      dsimp only [LinearMap.mk₂'ₛₗ_apply] at hw
      rw [map_zero, mul_zero, sub_zero] at hw
      exact hw
    have hx2 : x.2 = 0 := by
      have h1 := hx (0, 1)
      dsimp only [LinearMap.mk₂'ₛₗ_apply] at h1
      rw [H.form_zero_right, map_one, mul_one, zero_sub, neg_eq_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left ((map_ne_zero (algebraMap F E)).mpr ht_ne)
    exact Prod.ext hx1 hx2

/-- **Global Hermitian Hasse Representation of Totally Positive Elements in Rank `≥ 2`**: over any
CM quadratic extension `E / F` (`σ ≠ 1`) of a totally real number field `F`, every totally
positive-definite `CMHermitianSpace F E σ V` of rank `2 ≤ finrank E V` globally represents every
totally positive scalar `t : F`. -/
theorem exists_quadFForm_eq_of_isTotallyPositive
    {F E V : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    [Field E] [NumberField E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    (hn : 2 ≤ Module.finrank E V) {t : F} (ht : IsTotallyPositive t) :
    ∃ v₀ : V, H.quadFForm v₀ = t ∧ H.form v₀ v₀ = algebraMap F E t ∧ v₀ ≠ 0 := by
  obtain ⟨ι₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := F)
  have ht_ne : t ≠ 0 := ht.ne_zero_of_ringHom_real ι₀
  have hσ_inv : Function.Involutive σ := cmInvolutive_of_ne_one hσ
  have : IsScalarTower F E (V × E) :=
    ⟨fun a b p ↦ Prod.ext (smul_assoc a b p.1) (Algebra.smul_mul_assoc a b p.2)⟩
  have hfinFE : Module.finrank F E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two F E
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional F V := Module.Finite.trans E V
  have hnorm_zero : Algebra.norm F (0 : E) = 0 := (algebraMap F E).injective <| by
    rw [Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ 0, zero_mul, map_zero]
  let Ht := auxReprSpace hσ_inv H ht_ne
  have hHt_apply : ∀ (v : V) (c : E),
      Ht.quadFForm (v, c) = H.quadFForm v - t * Algebra.norm F c := fun v c ↦
    (algebraMap F E).injective <| by
      rw [Ht.algebraMap_quadFForm hσ (v, c), map_sub, H.algebraMap_quadFForm hσ v, map_mul,
        Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ c]
      change H.form v v - algebraMap F E t * c * σ c = H.form v v - algebraMap F E t * (c * σ c)
      ring
  have hrank : 5 ≤ Module.finrank F (V × E) := by
    have hV : Module.finrank F V = 2 * Module.finrank E V := by
      rw [← Module.finrank_mul_finrank F E V, hfinFE]
    rw [Module.finrank_prod, hV, hfinFE]
    omega
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := E) (by omega)
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : V)
  set a : F := H.quadFForm u₀
  have ha_tot : IsTotallyPositive a :=
    (H.isTotallyPosDef_iff_isTotallyPositive_quadFForm hσ).mp hpos u₀ hu₀
  have hloc : Ht.quadFForm.IsLocallyIsotropic := by
    rw [QuadraticForm.isLocallyIsotropic_iff]
    refine ⟨fun v ↦ QuadraticForm.not_anisotropic_atFinitePlace_of_five_le_finrank
      Ht.quadFForm hrank v, fun w ↦ ?_⟩
    let ι : F →+* ℝ := embedding_of_isReal w.2
    let _ : Algebra F ℝ := ι.toAlgebra
    have ha_pos : 0 < ι a := isTotallyPositive_iff.mp ha_tot w.1 w.2
    have ht_pos : 0 < ι t := isTotallyPositive_iff.mp ht w.1 w.2
    set r : ℝ := Real.sqrt (ι t / ι a)
    let x₁ : TauCeti.RealScalarExtension (V := V × E) w := r ⊗ₜ[F] (u₀, (0 : E))
    let x₂ : TauCeti.RealScalarExtension (V := V × E) w := (1 : ℝ) ⊗ₜ[F] ((0 : V), (1 : E))
    intro hani
    have hq_zero : Ht.quadFForm.atRealPlace w (x₁ + x₂) = 0 := by
      have hadd : Ht.quadFForm.atRealPlace w (x₁ + x₂) =
          Ht.quadFForm.atRealPlace w x₁ + Ht.quadFForm.atRealPlace w x₂ +
            QuadraticMap.polar (Ht.quadFForm.atRealPlace w) x₁ x₂ := by
        dsimp only [QuadraticMap.polar]
        ring
      have hx₁_val : Ht.quadFForm.atRealPlace w x₁ = ι t := by
        change Ht.quadFForm.atRealPlace w (r ⊗ₜ[F] (u₀, 0)) = ι t
        rw [QuadraticForm.atRealPlace_tmul, hHt_apply, hnorm_zero, mul_zero, sub_zero,
          Real.sq_sqrt (div_pos ht_pos ha_pos).le, mul_div_cancel₀ _ ha_pos.ne']
      have hx₂_val : Ht.quadFForm.atRealPlace w x₂ = -ι t := by
        change Ht.quadFForm.atRealPlace w (1 ⊗ₜ[F] (0, 1)) = -ι t
        rw [QuadraticForm.atRealPlace_tmul, hHt_apply, H.quadFForm.map_zero, map_one, mul_one,
          zero_sub, map_neg, one_pow, mul_one]
      have hpol_val : QuadraticMap.polar (Ht.quadFForm.atRealPlace w) x₁ x₂ = 0 := by
        let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
        have hdef : Ht.quadFForm.atRealPlace w = Ht.quadFForm.baseChange ℝ :=
          QuadraticForm.atRealPlace_def Ht.quadFForm w
        rw [hdef, ← QuadraticMap.polarBilin_apply_apply, QuadraticForm.polarBilin_baseChange,
          LinearMap.BilinForm.baseChange_tmul]
        have hpF : QuadraticMap.polarBilin Ht.quadFForm (u₀, 0) (0, 1) = 0 := by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
            show ((u₀, (0 : E)) + ((0 : V), (1 : E))) = (u₀, 1) from Prod.ext (by simp) (by simp),
            hHt_apply, hHt_apply, hHt_apply, H.quadFForm.map_zero, hnorm_zero, map_one]
          ring
        rw [hpF, zero_smul]
      rw [hadd, hx₁_val, hx₂_val, hpol_val]
      ring
    have hz0 : x₁ + x₂ = 0 := hani (x₁ + x₂) hq_zero
    let ℓF : (V × E) →ₗ[F] F := (Algebra.trace F E).comp (LinearMap.snd F V E)
    have hℓ_zero : ℓF (u₀, 0) = 0 := map_zero (Algebra.trace F E)
    have hℓ_one : ℓF (0, 1) = 2 := by
      change Algebra.trace F E (1 : E) = 2
      rw [← map_one (algebraMap F E), Algebra.trace_algebraMap, hfinFE, nsmul_eq_mul, mul_one,
        Nat.cast_ofNat]
    have hval := congrArg (fun z ↦ TensorProduct.rid F ℝ (ℓF.baseChange ℝ z)) hz0
    rw [map_add, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hℓ_zero, hℓ_one,
      TensorProduct.tmul_zero, map_add, map_zero, zero_add, TensorProduct.rid_tmul,
      Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_ofNat, mul_one] at hval
    norm_num at hval
  have hnot_ani : ¬ Ht.quadFForm.Anisotropic :=
    (not_anisotropic_iff_isLocallyIsotropic_of_three_le_hwh
      (nondegenerate_quadFForm_hwh hσ Ht) (by omega)).mpr hloc
  obtain ⟨⟨v, c⟩, hp_ne, hp_zero⟩ : ∃ p : V × E, p ≠ 0 ∧ Ht.quadFForm p = 0 := by
    by_contra! hall
    exact hnot_ani fun p hp ↦ Classical.byContradiction fun hne ↦ hall p hne hp
  have hvc_eq : H.quadFForm v = t * Algebra.norm F c :=
    sub_eq_zero.mp ((hHt_apply v c).symm.trans hp_zero)
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    subst hc0
    have hv_ne : v ≠ 0 := fun hv0 ↦ hp_ne (Prod.ext hv0 rfl)
    rw [hnorm_zero, mul_zero] at hvc_eq
    have hv_pos := (H.isTotallyPosDef_iff_isTotallyPositive_quadFForm hσ).mp hpos v hv_ne
    rw [hvc_eq] at hv_pos
    exact not_isTotallyPositive_zero hv_pos
  have hnorm_ne : Algebra.norm F c ≠ 0 := norm_ne_zero_of_ne_zero_cm hσ hc_ne
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, H.quadFForm.map_zero] at hvc_eq
    exact mul_ne_zero ht_ne hnorm_ne hvc_eq.symm
  let v₀ : V := c⁻¹ • v
  have hv₀_ne : v₀ ≠ 0 := smul_ne_zero (inv_ne_zero hc_ne) hv_ne
  have hv₀_form : H.form v₀ v₀ = algebraMap F E t := by
    have hnormE_ne : algebraMap F E (Algebra.norm F c) ≠ 0 :=
      (map_ne_zero (algebraMap F E)).mpr hnorm_ne
    have hcc : c * σ c = algebraMap F E (Algebra.norm F c) :=
      (Algebra.IsQuadraticExtension.algebraMap_norm_eq_mul F E hσ c).symm
    change H.form (c⁻¹ • v) (c⁻¹ • v) = algebraMap F E t
    rw [H.form_smul_left, H.form_smul_right, map_inv₀, ← H.algebraMap_quadFForm hσ v, hvc_eq,
      map_mul, ← mul_assoc, ← mul_inv, hcc]
    field_simp [hnormE_ne]
  have hv₀_quad : H.quadFForm v₀ = t :=
    (algebraMap F E).injective ((H.algebraMap_quadFForm hσ v₀).trans hv₀_form)
  exact ⟨v₀, hv₀_quad, hv₀_form, hv₀_ne⟩

/-- **Local Square Invariance of `cmSpaceLocalInv` Across Orthogonal Complements**: if `v₀ : V` has
`H.quadFForm v₀ = t` (`H.form v₀ v₀ ≠ 0`) and `t` becomes a nonzero square in `𝔭.adicCompletion F`,
then `orthComplementSpace H v₀ hv₀` has the same local Hilbert-symbol invariant `cmSpaceLocalInv`
at `𝔭` as `H`. -/
theorem cmSpaceLocalInv_orthComplementSpace_eq_of_local_square
    {F E V : Type*} [Field F] [NumberField F] [Field E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [Module F V] [IsScalarTower F E V]
    (H : CMHermitianSpace F E σ V) (v₀ : V) (hv₀ : H.form v₀ v₀ ≠ 0)
    {t : F} (ht : H.quadFForm v₀ = t) (𝔭 : HeightOneSpectrum (𝓞 F))
    (hsq : ∃ s : 𝔭.adicCompletion F, s ≠ 0 ∧ algebraMap F (𝔭.adicCompletion F) t = s ^ 2) :
    cmSpaceLocalInv (orthComplementSpace H v₀ hv₀) hσ 𝔭 = cmSpaceLocalInv H hσ 𝔭 := by
  have hv₀_eq : H.form v₀ v₀ = algebraMap F E t := by
    rw [← ht, H.algebraMap_quadFForm hσ v₀]
  have ht_ne : t ≠ 0 := fun h0 ↦ hv₀ (by rw [hv₀_eq, h0, map_zero])
  set k : ℕ := Module.finrank E (orthComplement H v₀)
  have hk : Module.finrank E V = k + 1 := (finrank_orthComplement_add_one H hv₀).symm
  let bW : Module.Basis (Fin k) E (orthComplement H v₀) :=
    Module.finBasis E (orthComplement H v₀)
  let vVec : Fin (k + 1) → V := Fin.cons v₀ fun r ↦ (bW r).1
  have hli : LinearIndependent E vVec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    simp only [vVec, Fin.cons_zero, Fin.cons_succ] at hg
    have hg0 : g 0 = 0 := by
      have hfv := congrArg (fun u ↦ H.form u v₀) hg
      rw [H.form_zero_left, map_add, LinearMap.add_apply, H.form_smul_left] at hfv
      have hsum0 : H.form (∑ r : Fin k, g r.succ • (bW r).1) v₀ = 0 := by
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [H.form_smul_left, mem_orthComplement_iff.mp (bW r).2, mul_zero]
      rw [hsum0, add_zero] at hfv
      exact (mul_eq_zero.mp hfv).resolve_right hv₀
    rw [hg0, zero_smul, zero_add] at hg
    have hgW : ∑ r : Fin k, g r.succ • bW r = 0 := Subtype.ext <| by simpa using hg
    intro i
    cases i using Fin.cases with
    | zero => exact hg0
    | succ r =>
      exact Fintype.linearIndependent_iff.mp bW.linearIndependent (fun s ↦ g s.succ) hgW r
  let bV : Module.Basis (Fin (k + 1)) E V :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hk])
  have hbV_coe : ⇑bV = vVec := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hdet_mat : (cmGramMatrix H bV).det =
      algebraMap F E t * (cmGramMatrix (orthComplementSpace H v₀ hv₀) bW).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · have hsub : (cmGramMatrix H bV).submatrix Fin.succ (0 : Fin (k + 1)).succAbove =
          cmGramMatrix (orthComplementSpace H v₀ hv₀) bW :=
        Matrix.ext fun r s ↦ by
          simp [cmGramMatrix_apply, hbV_coe, vVec, Fin.succAbove_zero]
      rw [Fin.val_zero, pow_zero, one_mul, cmGramMatrix_apply, hbV_coe]
      dsimp only [vVec]
      rw [Fin.cons_zero, hv₀_eq, hsub]
    · intro j _ hj0
      obtain ⟨r, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
      rw [cmGramMatrix_apply, hbV_coe]
      dsimp only [vVec]
      rw [Fin.cons_zero, Fin.cons_succ, form_vec_eq_zero_of_mem_orthComplement (bW r).2, mul_zero,
        zero_mul]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_univ 0))
  have hdet_unit : cmGramDet H hσ bV =
      cmGramDet (orthComplementSpace H v₀ hv₀) hσ bW * Units.mk0 t ht_ne :=
    Units.ext <| (algebraMap F E).injective <| by
      rw [algebraMap_cmGramDet, Units.val_mul, map_mul, algebraMap_cmGramDet, Units.val_mk0,
        hdet_mat, mul_comm]
  obtain ⟨s, hs_ne, hs_sq⟩ := hsq
  have ht_unit_sq :
      Units.map (algebraMap F (𝔭.adicCompletion F)).toMonoidHom (Units.mk0 t ht_ne) =
        (Units.mk0 s hs_ne) ^ 2 :=
    Units.ext <| by simpa using hs_sq
  rw [cmSpaceLocalInv_eq_of_basis H hσ bV 𝔭,
    cmSpaceLocalInv_eq_of_basis (orthComplementSpace H v₀ hv₀) hσ bW 𝔭,
    hdet_unit, map_mul, ht_unit_sq, TauCeti.hilbertSymbol_mul_sq_left]

end HermitianHasseAndLocalSquare

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.HermitianWittHasse
