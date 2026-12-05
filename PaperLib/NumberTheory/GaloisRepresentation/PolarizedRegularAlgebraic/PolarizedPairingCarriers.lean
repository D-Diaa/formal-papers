/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Intertwining

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Polarized Bilinear Pairings and Complex-Conjugation Oddness Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) and pure Mathlib
imports, this carrier module formalizes nondegenerate `τ`-polarized bilinear pairings
(`PolarizedBilinForm`), signed polarization (`IsSignedPolarized`), the duality bijection between
pairings and `ρ^c ≃ ρ^∨ ⊗ μ`, Taylor's complex-conjugation oddness mechanism (`plusEigenspace`,
`minusEigenspace`), and the rank-2 dihedral symplectic realization.
-/

public noncomputable section

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace PolarizedPairingCore

/-! ### 1. Conjugated actions and character-scaled contragredients -/

section ConjAndScaledDual

variable {L G V : Type*} [Field L] [Group G] [AddCommGroup V] [Module L V]

/-- Precomposition of `ρ : Representation L G V` with `τ : G →* G`, modeling `ρ^c(g) = ρ(c g c⁻¹)`.
-/
@[expose] def conjAction (τ : G →* G) (ρ : Representation L G V) : Representation L G V :=
  ρ.comp τ

theorem conjAction_def (τ : G →* G) (ρ : Representation L G V) :
    conjAction τ ρ = ρ.comp τ := rfl

@[simp] theorem conjAction_apply (τ : G →* G) (ρ : Representation L G V) (g : G) :
    conjAction τ ρ g = ρ (τ g) := rfl

@[simp] theorem conjAction_apply_apply (τ : G →* G) (ρ : Representation L G V) (g : G) (v : V) :
    conjAction τ ρ g v = ρ (τ g) v := rfl

@[simp] theorem conjAction_id (ρ : Representation L G V) :
    conjAction (MonoidHom.id G) ρ = ρ := rfl

theorem conjAction_comp (τ₁ τ₂ : G →* G) (ρ : Representation L G V) :
    conjAction τ₁ (conjAction τ₂ ρ) = conjAction (τ₂.comp τ₁) ρ := rfl

/-- The contragredient `ρ.dual` twisted by a multiplier character `μ : G →* Lˣ`, sending `g : G`
to `(μ g : L) • ρ.dual g` on `Module.Dual L V` (modeling `ρ^∨ ⊗ μ`). -/
@[expose] def charScaledDual (μ : G →* Lˣ) (ρ : Representation L G V) :
    Representation L G (Module.Dual L V) where
  toFun g := (μ g : L) • ρ.dual g
  map_one' := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    simp [Representation.dual_apply, Module.Dual.transpose_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro v
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, mul_apply_eq_comp, map_smul,
      smul_eq_mul]
    ring

@[simp]
theorem charScaledDual_apply (μ : G →* Lˣ) (ρ : Representation L G V) (g : G) :
    charScaledDual μ ρ g = (μ g : L) • ρ.dual g := rfl

theorem charScaledDual_apply_apply (μ : G →* Lˣ) (ρ : Representation L G V) (g : G)
    (f : Module.Dual L V) (v : V) :
    charScaledDual μ ρ g f v = (μ g : L) * f (ρ g⁻¹ v) := by
  simp [charScaledDual, Representation.dual_apply, Module.Dual.transpose_apply]

@[simp]
theorem charScaledDual_one (ρ : Representation L G V) :
    charScaledDual 1 ρ = ρ.dual := by
  ext g f v
  simp

theorem charScaledDual_mul_apply (μ₁ μ₂ : G →* Lˣ) (ρ : Representation L G V) (g : G) :
    charScaledDual (μ₁ * μ₂) ρ g = (μ₁ g : L) • charScaledDual μ₂ ρ g := by
  ext f v
  simp [mul_assoc]

section FiniteDimensional

variable [FiniteDimensional L V]

/-- On a finite-dimensional space, `det(ρ.dual g) * det(ρ g) = 1`. -/
theorem det_dual_mul_det (ρ : Representation L G V) (g : G) :
    LinearMap.det (ρ.dual g) * LinearMap.det (ρ g) = 1 := by
  have hdual : ρ.dual g = (ρ g⁻¹).dualMap := rfl
  rw [hdual, LinearMap.det_dualMap, ← map_mul LinearMap.det, ← map_mul ρ, inv_mul_cancel,
    map_one, map_one]

/-- Determinant identity for `charScaledDual μ ρ`: multiplying by `det(ρ g)` gives
`(μ g : L) ^ finrank L V`. -/
theorem det_charScaledDual_mul_det (μ : G →* Lˣ) (ρ : Representation L G V) (g : G) :
    LinearMap.det (charScaledDual μ ρ g) * LinearMap.det (ρ g) =
      (μ g : L) ^ Module.finrank L V := by
  rw [charScaledDual_apply, LinearMap.det_smul, Subspace.dual_finrank_eq, mul_assoc,
    det_dual_mul_det, mul_one]

/-- Trace of `charScaledDual μ ρ g` equals `μ(g) * Tr(ρ(g⁻¹))`. -/
theorem trace_charScaledDual (μ : G →* Lˣ) (ρ : Representation L G V) (g : G) :
    LinearMap.trace L (Module.Dual L V) (charScaledDual μ ρ g) =
      (μ g : L) * LinearMap.trace L V (ρ g⁻¹) := by
  rw [charScaledDual_apply, map_smul, smul_eq_mul, Representation.dual_apply,
    LinearMap.trace_transpose']

end FiniteDimensional

end ConjAndScaledDual

/-! ### 2. Nondegenerate `τ`-polarized bilinear pairings and CHT sign dichotomy -/

section PolarizedBilinForm

variable {L G V : Type*} [Field L] [Group G] [AddCommGroup V] [Module L V]

/-- A left-nondegenerate bilinear form `B` on `V` satisfying the `(τ, μ)`-polarized equivariance
law `B(ρ(g) v, ρ(τ g) w) = μ(g) * B(v, w)` of Clozel--Harris--Taylor (§1 and §2.1). -/
structure PolarizedBilinForm (τ : G →* G) (μ : G →* Lˣ) (ρ : Representation L G V) where
  /-- Underlying `L`-bilinear pairing on `V`. -/
  form : LinearMap.BilinForm L V
  /-- Left nondegeneracy (`∀ v, (∀ w, form v w = 0) → v = 0`). -/
  separatingLeft : form.SeparatingLeft
  /-- Conjugation-twisted similitude equivariance under `G`. -/
  conj_equivariant : ∀ (g : G) (v w : V), form (ρ g v) (ρ (τ g) w) = (μ g : L) * form v w

namespace PolarizedBilinForm

variable {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}

@[ext]
theorem ext {P Q : PolarizedBilinForm τ μ ρ} (h : ∀ v w : V, P.form v w = Q.form v w) :
    P = Q := by
  cases P with
  | mk fP sP eP =>
    cases Q with
    | mk fQ sQ eQ =>
      simp only [mk.injEq]
      exact LinearMap.BilinForm.ext_iff.mpr h

/-- Transport `ρ(τ g)` from the right argument to `ρ(g⁻¹)` in the left argument. -/
theorem form_apply_conj_right (P : PolarizedBilinForm τ μ ρ) (g : G) (v w : V) :
    P.form v (ρ (τ g) w) = (μ g : L) * P.form (ρ g⁻¹ v) w := by
  have hmul : ρ g * ρ g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hv : ρ g (ρ g⁻¹ v) = v := LinearMap.congr_fun hmul v
  calc
    P.form v (ρ (τ g) w) = P.form (ρ g (ρ g⁻¹ v)) (ρ (τ g) w) := by rw [hv]
    _ = (μ g : L) * P.form (ρ g⁻¹ v) w := P.conj_equivariant g (ρ g⁻¹ v) w

/-- Transport `ρ g` from the left argument to `ρ(τ g⁻¹)` in the right argument. -/
theorem form_apply_left (P : PolarizedBilinForm τ μ ρ) (g : G) (v w : V) :
    P.form (ρ g v) w = (μ g : L) * P.form v (ρ (τ g⁻¹) w) := by
  have hmul : ρ (τ g) * ρ (τ g⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have hw : ρ (τ g) (ρ (τ g⁻¹) w) = w := LinearMap.congr_fun hmul w
  calc
    P.form (ρ g v) w = P.form (ρ g v) (ρ (τ g) (ρ (τ g⁻¹) w)) := by rw [hw]
    _ = (μ g : L) * P.form v (ρ (τ g⁻¹) w) := P.conj_equivariant g v (ρ (τ g⁻¹) w)

/-- Scaling a `PolarizedBilinForm` by a unit `a : Lˣ`. -/
@[expose] def smulUnits (a : Lˣ) (P : PolarizedBilinForm τ μ ρ) : PolarizedBilinForm τ μ ρ where
  form := (a : L) • P.form
  separatingLeft v hv := by
    apply P.separatingLeft v
    intro w
    have hw : (a : L) * P.form v w = 0 := by
      simpa [LinearMap.smul_apply, smul_eq_mul] using hv w
    exact (mul_eq_zero.mp hw).resolve_left a.ne_zero
  conj_equivariant g v w := by
    simp only [LinearMap.smul_apply, smul_eq_mul, P.conj_equivariant]
    ring

@[simp]
theorem smulUnits_form_apply (a : Lˣ) (P : PolarizedBilinForm τ μ ρ) (v w : V) :
    (P.smulUnits a).form v w = (a : L) * P.form v w := rfl

section FiniteDimensional

variable [FiniteDimensional L V]

/-- In finite dimension, left nondegeneracy upgrades to two-sided `P.form.Nondegenerate`. -/
theorem nondegenerate (P : PolarizedBilinForm τ μ ρ) : P.form.Nondegenerate :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft P.separatingLeft

/-- Right nondegeneracy `P.form.SeparatingRight` in finite dimension. -/
theorem separatingRight (P : PolarizedBilinForm τ μ ρ) : P.form.SeparatingRight :=
  P.nondegenerate.2

/-- Left evaluation linear isomorphism `v ↦ (w ↦ P.form v w)` onto `Module.Dual L V`. -/
@[expose] noncomputable def toDualLeft (P : PolarizedBilinForm τ μ ρ) : V ≃ₗ[L] Module.Dual L V :=
  P.form.toDual P.nondegenerate

@[simp]
theorem toDualLeft_apply (P : PolarizedBilinForm τ μ ρ) (v w : V) :
    P.toDualLeft v w = P.form v w := rfl

/-- Right evaluation linear isomorphism `w ↦ (v ↦ P.form v w)` onto `Module.Dual L V`. -/
@[expose] noncomputable def toDualRight (P : PolarizedBilinForm τ μ ρ) : V ≃ₗ[L] Module.Dual L V :=
  P.form.flip.toDual P.nondegenerate.flip

@[simp]
theorem toDualRight_apply (P : PolarizedBilinForm τ μ ρ) (w v : V) :
    P.toDualRight w v = P.form v w := rfl

/-- Flipping arguments when `τ` is an involution yields a `PolarizedBilinForm` with multiplier
`μ.comp τ`. -/
@[expose] def flipOfInvolution (hτ : ∀ g : G, τ (τ g) = g) (P : PolarizedBilinForm τ μ ρ) :
    PolarizedBilinForm τ (μ.comp τ) ρ where
  form := P.form.flip
  separatingLeft := P.separatingRight
  conj_equivariant g v w := by
    change P.form (ρ (τ g) w) (ρ g v) = (μ (τ g) : L) * P.form w v
    calc
      P.form (ρ (τ g) w) (ρ g v) = P.form (ρ (τ g) w) (ρ (τ (τ g)) v) := by rw [hτ g]
      _ = (μ (τ g) : L) * P.form w v := P.conj_equivariant (τ g) w v

@[simp]
theorem flipOfInvolution_form_apply (hτ : ∀ g : G, τ (τ g) = g) (P : PolarizedBilinForm τ μ ρ)
    (v w : V) :
    (P.flipOfInvolution hτ).form v w = P.form w v := rfl

end FiniteDimensional

end PolarizedBilinForm

/-- Signed polarization symmetry law of Clozel--Harris--Taylor (§2.1):
`P.form w (cSq v) = κ * P.form v w` for `cSq : V →ₗ[L] V` and `κ : Lˣ`. -/
@[expose] def IsSignedPolarized {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}
    (cSq : V →ₗ[L] V) (κ : Lˣ) (P : PolarizedBilinForm τ μ ρ) : Prop :=
  ∀ v w : V, P.form w (cSq v) = (κ : L) * P.form v w

theorem isSignedPolarized_def {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}
    (cSq : V →ₗ[L] V) (κ : Lˣ) (P : PolarizedBilinForm τ μ ρ) :
    IsSignedPolarized cSq κ P = ∀ v w : V, P.form w (cSq v) = (κ : L) * P.form v w := rfl

namespace IsSignedPolarized

variable {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}
variable {cSq : V →ₗ[L] V} {κ : Lˣ} {P : PolarizedBilinForm τ μ ρ}

theorem smulUnits (hP : IsSignedPolarized cSq κ P) (a : Lˣ) :
    IsSignedPolarized cSq κ (P.smulUnits a) := by
  intro v w
  simp only [PolarizedBilinForm.smulUnits_form_apply, hP v w]
  ring

/-- Left nondegeneracy of `P` forces `cSq` in `IsSignedPolarized cSq κ P` to be injective. -/
theorem cSq_injective (hP : IsSignedPolarized cSq κ P) : Function.Injective cSq := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  apply P.separatingLeft v
  intro w
  have hzero : P.form w (cSq v) = 0 := by
    rw [LinearMap.mem_ker.mp hv, map_zero]
  have hmul : (κ : L) * P.form v w = 0 := by
    rw [← hP v w, hzero]
  exact (mul_eq_zero.mp hmul).resolve_left κ.ne_zero

/-- Iterating `IsSignedPolarized` gives `P.form (cSq v) (cSq w) = κ² * P.form v w`. -/
theorem form_cSq_cSq (hP : IsSignedPolarized cSq κ P) (v w : V) :
    P.form (cSq v) (cSq w) = (κ : L) ^ 2 * P.form v w := by
  calc
    P.form (cSq v) (cSq w) = (κ : L) * P.form w (cSq v) := hP w (cSq v)
    _ = (κ : L) * ((κ : L) * P.form v w) := by rw [hP v w]
    _ = (κ : L) ^ 2 * P.form v w := by ring

/-- When `cSq = LinearMap.id` on a nontrivial vector space, `(κ : L) ^ 2 = 1`. -/
theorem sign_sq_eq_one_of_id [Nontrivial V]
    (hP : IsSignedPolarized (LinearMap.id : V →ₗ[L] V) κ P) :
    (κ : L) ^ 2 = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hex : ∃ w : V, P.form v w ≠ 0 := by
    by_contra hAll
    apply hv
    apply P.separatingLeft v
    intro w
    by_contra hw
    exact hAll ⟨w, hw⟩
  obtain ⟨w, hw⟩ := hex
  have hsq : P.form v w = (κ : L) ^ 2 * P.form v w := by
    simpa using hP.form_cSq_cSq v w
  have hsub : ((κ : L) ^ 2 - 1) * P.form v w = 0 := by
    linear_combination -hsq
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hw)

/-- **Clozel--Harris--Taylor Polarization Sign Dichotomy**: for `cSq = LinearMap.id` on a
nontrivial space, `κ = 1` (orthogonal `GO`) or `κ = -1` (symplectic `GSp`). -/
theorem eq_one_or_eq_neg_one_of_id [Nontrivial V]
    (hP : IsSignedPolarized (LinearMap.id : V →ₗ[L] V) κ P) :
    κ = 1 ∨ κ = -1 := by
  rcases sq_eq_one_iff.mp hP.sign_sq_eq_one_of_id with h1 | hneg1
  · left
    exact Units.ext h1
  · right
    exact Units.ext (by simpa using hneg1)

theorem isSymm_of_id_one (hP : IsSignedPolarized (LinearMap.id : V →ₗ[L] V) 1 P) :
    P.form.IsSymm := by
  refine ⟨fun v w ↦ ?_⟩
  simpa using (hP v w).symm

theorem isAlt_of_id_neg_one (h2 : (2 : L) ≠ 0)
    (hP : IsSignedPolarized (LinearMap.id : V →ₗ[L] V) (-1) P) :
    P.form.IsAlt := by
  intro v
  have hv : P.form v v = -P.form v v := by
    simpa using hP v v
  have hmul : (2 : L) * P.form v v = 0 := by
    linear_combination hv
  exact (mul_eq_zero.mp hmul).resolve_left h2

end IsSignedPolarized

end PolarizedBilinForm

/-! ### 3. The `ρ^c ≃ ρ^∨ ⊗ μ` duality bijection and multiplier laws -/

section PolarizedDualityBijection

variable {L G V : Type*} [Field L] [Group G] [AddCommGroup V] [Module L V]
variable [FiniteDimensional L V]
variable {τ : G →* G} {μ : G →* Lˣ} {ρ : Representation L G V}

/-- Canonical `G`-representation isomorphism `(conjAction τ ρ).Equiv (charScaledDual μ ρ)`
associated to `P : PolarizedBilinForm τ μ ρ`, sending `w ↦ (v ↦ P.form v w)`. -/
@[expose] noncomputable def PolarizedBilinForm.toPolarizedEquiv (P : PolarizedBilinForm τ μ ρ) :
    (conjAction τ ρ).Equiv (charScaledDual μ ρ) :=
  Representation.Equiv.mk P.toDualRight (fun g ↦ by
    ext w v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, PolarizedBilinForm.toDualRight_apply,
      conjAction_apply_apply, charScaledDual_apply_apply]
    exact P.form_apply_conj_right g v w)

@[simp]
theorem PolarizedBilinForm.toPolarizedEquiv_apply (P : PolarizedBilinForm τ μ ρ) (w v : V) :
    P.toPolarizedEquiv w v = P.form v w := rfl

@[simp]
theorem PolarizedBilinForm.toPolarizedEquiv_toLinearEquiv (P : PolarizedBilinForm τ μ ρ) :
    P.toPolarizedEquiv.toLinearEquiv = P.toDualRight := rfl

/-- Inverse construction: any `e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)` defines a
`PolarizedBilinForm τ μ ρ` via `form v w := e w v`. -/
@[expose] def ofPolarizedEquiv (e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)) :
    PolarizedBilinForm τ μ ρ where
  form := (e.toLinearMap : LinearMap.BilinForm L V).flip
  separatingLeft := by
    have hflip : ((e.toLinearMap : LinearMap.BilinForm L V).flip).SeparatingRight := by
      rw [LinearMap.separatingRight_iff_flip_ker_eq_bot]
      change LinearMap.ker e.toLinearMap = ⊥
      rw [LinearMap.ker_eq_bot]
      exact e.toLinearEquiv.injective
    exact (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight hflip).1
  conj_equivariant g v w := by
    change (e (conjAction τ ρ g w)) (ρ g v) = (μ g : L) * e w v
    have hinter : e (conjAction τ ρ g w) = charScaledDual μ ρ g (e w) :=
      LinearMap.congr_fun (e.isIntertwining' g) w
    have hmul : ρ g⁻¹ * ρ g = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have hinv : ρ g⁻¹ (ρ g v) = v := LinearMap.congr_fun hmul v
    rw [hinter, charScaledDual_apply_apply, hinv]

@[simp] theorem ofPolarizedEquiv_form_apply (e : (conjAction τ ρ).Equiv (charScaledDual μ ρ))
    (v w : V) : (ofPolarizedEquiv e).form v w = e w v := rfl

@[simp] theorem ofPolarizedEquiv_toPolarizedEquiv (P : PolarizedBilinForm τ μ ρ) :
    ofPolarizedEquiv P.toPolarizedEquiv = P := PolarizedBilinForm.ext (fun _ _ ↦ rfl)

@[simp] theorem toPolarizedEquiv_ofPolarizedEquiv
    (e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)) :
    (ofPolarizedEquiv e).toPolarizedEquiv = e := by
  ext w v
  rfl

/-- **Main Polarized Duality Bijection**: canonical equivalence between `PolarizedBilinForm τ μ ρ`
and `(conjAction τ ρ).Equiv (charScaledDual μ ρ)`. -/
@[expose] noncomputable def polarizedBilinFormEquiv :
    PolarizedBilinForm τ μ ρ ≃ ((conjAction τ ρ).Equiv (charScaledDual μ ρ)) where
  toFun := PolarizedBilinForm.toPolarizedEquiv
  invFun := ofPolarizedEquiv
  left_inv := ofPolarizedEquiv_toPolarizedEquiv
  right_inv := toPolarizedEquiv_ofPolarizedEquiv

@[simp] theorem polarizedBilinFormEquiv_apply (P : PolarizedBilinForm τ μ ρ) :
    polarizedBilinFormEquiv P = P.toPolarizedEquiv := rfl

@[simp] theorem polarizedBilinFormEquiv_symm_apply
    (e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)) :
    polarizedBilinFormEquiv.symm e = ofPolarizedEquiv e := rfl

theorem isSignedPolarized_iff_toPolarizedEquiv (cSq : V →ₗ[L] V) (κ : Lˣ)
    (P : PolarizedBilinForm τ μ ρ) :
    IsSignedPolarized cSq κ P ↔
      ∀ v w : V, P.toPolarizedEquiv (cSq v) w = (κ : L) * P.toPolarizedEquiv w v := Iff.rfl

omit [FiniteDimensional L V] in
/-- Linear conjugation of `ρ (τ g)` by `e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)` equals
`charScaledDual μ ρ g`. -/
theorem conj_conjAction_eq_charScaledDual
    (e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)) (g : G) :
    e.toLinearEquiv.conj (ρ (τ g)) = charScaledDual μ ρ g := by
  ext f v
  have hinter : e (conjAction τ ρ g (e.toLinearEquiv.symm f)) =
      charScaledDual μ ρ g (e (e.toLinearEquiv.symm f)) :=
    LinearMap.congr_fun (e.isIntertwining' g) (e.toLinearEquiv.symm f)
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change (e (conjAction τ ρ g (e.toLinearEquiv.symm f))) v = (charScaledDual μ ρ g f) v
  rw [hinter]
  have hsymm : e (e.toLinearEquiv.symm f) = f := e.toLinearEquiv.apply_symm_apply f
  rw [hsymm]

/-- **Determinant Multiplier Law** (equivalence form): `det(ρ(τ g)) * det(ρ g) = μ(g)^{dim V}`. -/
theorem det_conj_mul_det_of_polarizedEquiv
    (e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)) (g : G) :
    LinearMap.det (ρ (τ g)) * LinearMap.det (ρ g) = (μ g : L) ^ Module.finrank L V := by
  have hdet : LinearMap.det (ρ (τ g)) = LinearMap.det (charScaledDual μ ρ g) := by
    calc
      LinearMap.det (ρ (τ g))
          = LinearMap.det ((e.toLinearEquiv : V →ₗ[L] Module.Dual L V) ∘ₗ ρ (τ g) ∘ₗ
              (e.toLinearEquiv.symm : Module.Dual L V →ₗ[L] V)) :=
        (LinearMap.det_conj (ρ (τ g)) e.toLinearEquiv).symm
      _ = LinearMap.det (e.toLinearEquiv.conj (ρ (τ g))) := rfl
      _ = LinearMap.det (charScaledDual μ ρ g) := by rw [conj_conjAction_eq_charScaledDual e g]
  rw [hdet, det_charScaledDual_mul_det]

/-- **Determinant Multiplier Law** (`PolarizedBilinForm` form):
`det(ρ(τ g)) * det(ρ g) = μ(g)^{finrank L V}`. -/
theorem PolarizedBilinForm.det_conj_mul_det (P : PolarizedBilinForm τ μ ρ) (g : G) :
    LinearMap.det (ρ (τ g)) * LinearMap.det (ρ g) = (μ g : L) ^ Module.finrank L V :=
  det_conj_mul_det_of_polarizedEquiv P.toPolarizedEquiv g

/-- **Frobenius Trace Duality Law** (equivalence form): `Tr(ρ(τ g)) = μ(g) * Tr(ρ(g⁻¹))`. -/
theorem trace_conj_eq_of_polarizedEquiv
    (e : (conjAction τ ρ).Equiv (charScaledDual μ ρ)) (g : G) :
    LinearMap.trace L V (ρ (τ g)) = (μ g : L) * LinearMap.trace L V (ρ g⁻¹) := by
  calc
    LinearMap.trace L V (ρ (τ g))
        = LinearMap.trace L (Module.Dual L V) (e.toLinearEquiv.conj (ρ (τ g))) :=
      (LinearMap.trace_conj' (ρ (τ g)) e.toLinearEquiv).symm
    _ = LinearMap.trace L (Module.Dual L V) (charScaledDual μ ρ g) := by
      rw [conj_conjAction_eq_charScaledDual e g]
    _ = (μ g : L) * LinearMap.trace L V (ρ g⁻¹) := trace_charScaledDual μ ρ g

/-- **Frobenius Trace Duality Law** (`PolarizedBilinForm` form):
`Tr(ρ(τ g)) = μ(g) * Tr(ρ(g⁻¹))`. -/
theorem PolarizedBilinForm.trace_conj_eq (P : PolarizedBilinForm τ μ ρ) (g : G) :
    LinearMap.trace L V (ρ (τ g)) = (μ g : L) * LinearMap.trace L V (ρ g⁻¹) :=
  trace_conj_eq_of_polarizedEquiv P.toPolarizedEquiv g

end PolarizedDualityBijection

/-! ### 4. Taylor (2012) complex conjugation oddness mechanism -/

section TaylorOddness

variable {L V : Type*} [Field L] [AddCommGroup V] [Module L V]

/-- The `+1`-eigenspace `ker (C - id)` of `C : V →ₗ[L] V`. -/
@[expose] def plusEigenspace (C : V →ₗ[L] V) : Submodule L V := LinearMap.ker (C - LinearMap.id)

/-- The `-1`-eigenspace `ker (C + id)` of `C : V →ₗ[L] V`. -/
@[expose] def minusEigenspace (C : V →ₗ[L] V) : Submodule L V := LinearMap.ker (C + LinearMap.id)

/-- Spectral projection `(2 : L)⁻¹ • (id + C)` onto `plusEigenspace C`. -/
@[expose] def projPlus (C : V →ₗ[L] V) : V →ₗ[L] V := (2 : L)⁻¹ • (LinearMap.id + C)

/-- Spectral projection `(2 : L)⁻¹ • (id - C)` onto `minusEigenspace C`. -/
@[expose] def projMinus (C : V →ₗ[L] V) : V →ₗ[L] V := (2 : L)⁻¹ • (LinearMap.id - C)

@[simp] theorem mem_plusEigenspace_iff {C : V →ₗ[L] V} {v : V} :
    v ∈ plusEigenspace C ↔ C v = v := by
  rw [plusEigenspace, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

@[simp] theorem mem_minusEigenspace_iff {C : V →ₗ[L] V} {v : V} :
    v ∈ minusEigenspace C ↔ C v = -v := by
  rw [minusEigenspace, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

theorem projPlus_apply (C : V →ₗ[L] V) (v : V) : projPlus C v = (2 : L)⁻¹ • (v + C v) := rfl

theorem projMinus_apply (C : V →ₗ[L] V) (v : V) : projMinus C v = (2 : L)⁻¹ • (v - C v) := rfl

private lemma involution_apply {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id) (v : V) :
    C (C v) = v :=
  LinearMap.congr_fun hC v

theorem projPlus_add_projMinus_apply (h2 : (2 : L) ≠ 0) (C : V →ₗ[L] V) (v : V) :
    projPlus C v + projMinus C v = v := by
  rw [projPlus_apply, projMinus_apply, ← smul_add]
  have hsum : (v + C v) + (v - C v) = (2 : L) • v := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul, inv_mul_cancel₀ h2, one_smul]

theorem projPlus_add_projMinus (h2 : (2 : L) ≠ 0) (C : V →ₗ[L] V) :
    projPlus C + projMinus C = LinearMap.id := LinearMap.ext (projPlus_add_projMinus_apply h2 C)

theorem projPlus_sub_projMinus_apply (h2 : (2 : L) ≠ 0) (C : V →ₗ[L] V) (v : V) :
    projPlus C v - projMinus C v = C v := by
  rw [projPlus_apply, projMinus_apply, ← smul_sub]
  have hdiff : (v + C v) - (v - C v) = (2 : L) • C v := by
    rw [two_smul]
    abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ h2, one_smul]

theorem projPlus_mem_plusEigenspace {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id) (v : V) :
    projPlus C v ∈ plusEigenspace C := by
  rw [mem_plusEigenspace_iff, projPlus_apply, map_smul, map_add, involution_apply hC v, add_comm]

theorem projMinus_mem_minusEigenspace {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id) (v : V) :
    projMinus C v ∈ minusEigenspace C := by
  rw [mem_minusEigenspace_iff, projMinus_apply, map_smul, map_sub, involution_apply hC v,
    ← smul_neg, neg_sub]

theorem projPlus_eq_self_of_mem (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V} {v : V}
    (hv : v ∈ plusEigenspace C) : projPlus C v = v := by
  rw [projPlus_apply, mem_plusEigenspace_iff.mp hv, ← two_smul L v, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

theorem projPlus_eq_zero_of_mem_minus {C : V →ₗ[L] V} {v : V} (hv : v ∈ minusEigenspace C) :
    projPlus C v = 0 := by
  rw [projPlus_apply, mem_minusEigenspace_iff.mp hv, add_neg_cancel, smul_zero]

theorem projMinus_eq_self_of_mem (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V} {v : V}
    (hv : v ∈ minusEigenspace C) : projMinus C v = v := by
  rw [projMinus_apply, mem_minusEigenspace_iff.mp hv, sub_neg_eq_add, ← two_smul L v, smul_smul,
    inv_mul_cancel₀ h2, one_smul]

theorem projMinus_eq_zero_of_mem_plus {C : V →ₗ[L] V} {v : V} (hv : v ∈ plusEigenspace C) :
    projMinus C v = 0 := by
  rw [projMinus_apply, mem_plusEigenspace_iff.mp hv, sub_self, smul_zero]

theorem projPlus_comp_self (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id) :
    projPlus C ∘ₗ projPlus C = projPlus C :=
  LinearMap.ext (fun v ↦ projPlus_eq_self_of_mem h2 (projPlus_mem_plusEigenspace hC v))

theorem projMinus_comp_self (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id) :
    projMinus C ∘ₗ projMinus C = projMinus C :=
  LinearMap.ext (fun v ↦ projMinus_eq_self_of_mem h2 (projMinus_mem_minusEigenspace hC v))

theorem projPlus_comp_projMinus {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id) :
    projPlus C ∘ₗ projMinus C = 0 :=
  LinearMap.ext (fun v ↦ projPlus_eq_zero_of_mem_minus (projMinus_mem_minusEigenspace hC v))

theorem projMinus_comp_projPlus {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id) :
    projMinus C ∘ₗ projPlus C = 0 :=
  LinearMap.ext (fun v ↦ projMinus_eq_zero_of_mem_plus (projPlus_mem_plusEigenspace hC v))

theorem disjoint_plusEigenspace_minusEigenspace (h2 : (2 : L) ≠ 0) (C : V →ₗ[L] V) :
    Disjoint (plusEigenspace C) (minusEigenspace C) := by
  rw [Submodule.disjoint_def]
  intro v hvPlus hvMinus
  have hEq : v = -v := by
    calc
      v = C v := (mem_plusEigenspace_iff.mp hvPlus).symm
      _ = -v := mem_minusEigenspace_iff.mp hvMinus
  have htwo : (2 : L) • v = 0 := by
    rw [two_smul]
    nth_rw 2 [hEq]
    exact add_neg_cancel v
  exact (smul_eq_zero.mp htwo).resolve_left h2

theorem codisjoint_plusEigenspace_minusEigenspace (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) :
    Codisjoint (plusEigenspace C) (minusEigenspace C) := by
  rw [codisjoint_iff, Submodule.eq_top_iff']
  intro v
  rw [← projPlus_add_projMinus_apply h2 C v]
  exact Submodule.add_mem_sup (projPlus_mem_plusEigenspace hC v)
    (projMinus_mem_minusEigenspace hC v)

/-- **Taylor's Oddness Mechanism, Part 1a (Complementary eigenspaces)**:
`IsCompl (plusEigenspace C) (minusEigenspace C)`. -/
theorem isCompl_plusEigenspace_minusEigenspace (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) :
    IsCompl (plusEigenspace C) (minusEigenspace C) :=
  ⟨disjoint_plusEigenspace_minusEigenspace h2 C,
    codisjoint_plusEigenspace_minusEigenspace h2 hC⟩

/-- **Taylor's Oddness Mechanism, Part 1b (Explicit eigenspace product isomorphism)**: computable
`L`-linear equivalence `V ≃ₗ[L] plusEigenspace C × minusEigenspace C`. -/
@[expose] def eigenspaceDecompEquiv (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) :
    V ≃ₗ[L] (plusEigenspace C × minusEigenspace C) where
  toFun v := (⟨projPlus C v, projPlus_mem_plusEigenspace hC v⟩,
    ⟨projMinus C v, projMinus_mem_minusEigenspace hC v⟩)
  map_add' v w := by
    ext
    · exact map_add (projPlus C) v w
    · exact map_add (projMinus C) v w
  map_smul' a v := by
    ext
    · exact map_smul (projPlus C) a v
    · exact map_smul (projMinus C) a v
  invFun p := (p.1 : V) + (p.2 : V)
  left_inv v := projPlus_add_projMinus_apply h2 C v
  right_inv p := by
    ext
    · simp only [map_add, projPlus_eq_self_of_mem h2 p.1.2,
        projPlus_eq_zero_of_mem_minus p.2.2, add_zero]
    · simp only [map_add, projMinus_eq_zero_of_mem_plus p.1.2,
        projMinus_eq_self_of_mem h2 p.2.2, zero_add]

@[simp] theorem eigenspaceDecompEquiv_symm_apply (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) (p : plusEigenspace C × minusEigenspace C) :
    (eigenspaceDecompEquiv h2 hC).symm p = (p.1 : V) + (p.2 : V) := rfl

/-- Under `eigenspaceDecompEquiv`, `C` conjugates to `prodMap id (-id)`. -/
theorem eigenspaceDecompEquiv_conj (h2 : (2 : L) ≠ 0) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) :
    (eigenspaceDecompEquiv h2 hC).conj C =
      LinearMap.prodMap LinearMap.id (-LinearMap.id) := by
  apply LinearMap.ext
  rintro ⟨u, w⟩
  change eigenspaceDecompEquiv h2 hC (C ((u : V) + (w : V))) = (u, -w)
  apply (eigenspaceDecompEquiv h2 hC).symm.injective
  rw [LinearEquiv.symm_apply_apply, eigenspaceDecompEquiv_symm_apply, map_add,
    mem_plusEigenspace_iff.mp u.2, mem_minusEigenspace_iff.mp w.2, Submodule.coe_neg]

/-- **Taylor's Oddness Mechanism, Part 2a (`+1`-eigenspace total isotropy)**. -/
theorem apply_eq_zero_of_mem_plusEigenspace (h2 : (2 : L) ≠ 0) {B : LinearMap.BilinForm L V}
    {C : V →ₗ[L] V} (hBC : ∀ v w : V, B (C v) (C w) = -B v w) {v w : V}
    (hv : v ∈ plusEigenspace C) (hw : w ∈ plusEigenspace C) :
    B v w = 0 := by
  have hEq : B v w = -B v w := by
    calc
      B v w = B (C v) (C w) := by
        rw [mem_plusEigenspace_iff.mp hv, mem_plusEigenspace_iff.mp hw]
      _ = -B v w := hBC v w
  have hmul : (2 : L) * B v w = 0 := by
    linear_combination hEq
  exact (mul_eq_zero.mp hmul).resolve_left h2

/-- **Taylor's Oddness Mechanism, Part 2b (`-1`-eigenspace total isotropy)**. -/
theorem apply_eq_zero_of_mem_minusEigenspace (h2 : (2 : L) ≠ 0) {B : LinearMap.BilinForm L V}
    {C : V →ₗ[L] V} (hBC : ∀ v w : V, B (C v) (C w) = -B v w) {v w : V}
    (hv : v ∈ minusEigenspace C) (hw : w ∈ minusEigenspace C) :
    B v w = 0 := by
  have hneg : B (C v) (C w) = B v w := by
    simp only [mem_minusEigenspace_iff.mp hv, mem_minusEigenspace_iff.mp hw, map_neg,
      LinearMap.neg_apply, neg_neg]
  have hEq : B v w = -B v w := hneg.symm.trans (hBC v w)
  have hmul : (2 : L) * B v w = 0 := by
    linear_combination hEq
  exact (mul_eq_zero.mp hmul).resolve_left h2

/-- Cross-pairing `plusEigenspace C →ₗ[L] Module.Dual L (minusEigenspace C)`. -/
@[expose] def crossPairingPlusToMinusDual (B : LinearMap.BilinForm L V) (C : V →ₗ[L] V) :
    plusEigenspace C →ₗ[L] Module.Dual L (minusEigenspace C) where
  toFun u := (B (u : V)).comp (minusEigenspace C).subtype
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp

@[simp]
theorem crossPairingPlusToMinusDual_apply (B : LinearMap.BilinForm L V) (C : V →ₗ[L] V)
    (u : plusEigenspace C) (w : minusEigenspace C) :
    crossPairingPlusToMinusDual B C u w = B (u : V) (w : V) := rfl

/-- Cross-pairing `minusEigenspace C →ₗ[L] Module.Dual L (plusEigenspace C)`. -/
@[expose] def crossPairingMinusToPlusDual (B : LinearMap.BilinForm L V) (C : V →ₗ[L] V) :
    minusEigenspace C →ₗ[L] Module.Dual L (plusEigenspace C) where
  toFun w := (B (w : V)).comp (plusEigenspace C).subtype
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp

@[simp]
theorem crossPairingMinusToPlusDual_apply (B : LinearMap.BilinForm L V) (C : V →ₗ[L] V)
    (w : minusEigenspace C) (u : plusEigenspace C) :
    crossPairingMinusToPlusDual B C w u = B (w : V) (u : V) := rfl

theorem crossPairingPlusToMinusDual_injective (h2 : (2 : L) ≠ 0) {B : LinearMap.BilinForm L V}
    (hB : B.SeparatingLeft) {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id)
    (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    Function.Injective (crossPairingPlusToMinusDual B C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro u hu
  ext
  apply hB (u : V)
  intro x
  rw [← projPlus_add_projMinus_apply h2 C x, map_add]
  have h1 : B (u : V) (projPlus C x) = 0 :=
    apply_eq_zero_of_mem_plusEigenspace h2 hBC u.2 (projPlus_mem_plusEigenspace hC x)
  have h2_zero : B (u : V) (projMinus C x) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hu)
      ⟨projMinus C x, projMinus_mem_minusEigenspace hC x⟩
  rw [h1, h2_zero, add_zero]

theorem crossPairingMinusToPlusDual_injective (h2 : (2 : L) ≠ 0) {B : LinearMap.BilinForm L V}
    (hB : B.SeparatingLeft) {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id)
    (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    Function.Injective (crossPairingMinusToPlusDual B C) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro w hw
  ext
  apply hB (w : V)
  intro x
  rw [← projPlus_add_projMinus_apply h2 C x, map_add]
  have h1 : B (w : V) (projPlus C x) = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp hw)
      ⟨projPlus C x, projPlus_mem_plusEigenspace hC x⟩
  have h2_zero : B (w : V) (projMinus C x) = 0 :=
    apply_eq_zero_of_mem_minusEigenspace h2 hBC w.2 (projMinus_mem_minusEigenspace hC x)
  rw [h1, h2_zero, add_zero]

/-- For `c : G` with `c * c = 1`, `ρ c` is a linear involution on `V`. -/
theorem rep_involution_of_mul_self_eq_one {G : Type*} [Group G] (ρ : Representation L G V)
    {c : G} (hc : c * c = 1) :
    ρ c ∘ₗ ρ c = LinearMap.id := by
  rw [← Module.End.mul_eq_comp, ← map_mul, hc, map_one]
  rfl

/-- For `P : PolarizedBilinForm (MulAut.conj c).toMonoidHom μ ρ` with `(μ c : L) = -1`, `ρ c`
satisfies the odd similitude relation `P.form (ρ c v) (ρ c w) = - P.form v w`. -/
theorem PolarizedBilinForm.complexConj_antisymm_similitude {G : Type*} [Group G]
    {μ : G →* Lˣ} {ρ : Representation L G V} {c : G}
    (P : PolarizedBilinForm (MulAut.conj c).toMonoidHom μ ρ) (hμc : (μ c : L) = -1)
    (v w : V) :
    P.form (ρ c v) (ρ c w) = -P.form v w := by
  have hconj : (MulAut.conj c).toMonoidHom c = c := by
    simp [MulAut.conj_apply]
  calc
    P.form (ρ c v) (ρ c w)
        = P.form (ρ c v) (ρ ((MulAut.conj c).toMonoidHom c) w) := by rw [hconj]
    _ = (μ c : L) * P.form v w := P.conj_equivariant c v w
    _ = -P.form v w := by rw [hμc, neg_one_mul]

section FiniteDimensional

variable [FiniteDimensional L V]

/-- **Taylor's Oddness Mechanism, Part 3a (Equal eigenspace dimensions)**:
`finrank L (plusEigenspace C) = finrank L (minusEigenspace C)` in `ℕ`. -/
theorem finrank_plusEigenspace_eq_finrank_minusEigenspace (h2 : (2 : L) ≠ 0)
    {B : LinearMap.BilinForm L V} (hB : B.SeparatingLeft) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    Module.finrank L (plusEigenspace C) = Module.finrank L (minusEigenspace C) := by
  apply le_antisymm
  · calc
      Module.finrank L (plusEigenspace C)
          ≤ Module.finrank L (Module.Dual L (minusEigenspace C)) :=
        LinearMap.finrank_le_finrank_of_injective
          (crossPairingPlusToMinusDual_injective h2 hB hC hBC)
      _ = Module.finrank L (minusEigenspace C) := Subspace.dual_finrank_eq
  · calc
      Module.finrank L (minusEigenspace C)
          ≤ Module.finrank L (Module.Dual L (plusEigenspace C)) :=
        LinearMap.finrank_le_finrank_of_injective
          (crossPairingMinusToPlusDual_injective h2 hB hC hBC)
      _ = Module.finrank L (plusEigenspace C) := Subspace.dual_finrank_eq

/-- **Taylor's Oddness Mechanism, Part 3b (Perfect cross-pairing `V⁺ ≃ (V⁻)^∨`)**. -/
@[expose] noncomputable def crossPairingEquiv (h2 : (2 : L) ≠ 0) {B : LinearMap.BilinForm L V}
    (hB : B.SeparatingLeft) {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id)
    (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    plusEigenspace C ≃ₗ[L] Module.Dual L (minusEigenspace C) := by
  have hinj : Function.Injective (crossPairingPlusToMinusDual B C) :=
    crossPairingPlusToMinusDual_injective h2 hB hC hBC
  have hdim : Module.finrank L (plusEigenspace C) =
      Module.finrank L (Module.Dual L (minusEigenspace C)) := by
    rw [Subspace.dual_finrank_eq]
    exact finrank_plusEigenspace_eq_finrank_minusEigenspace h2 hB hC hBC
  have hsurj : Function.Surjective (crossPairingPlusToMinusDual B C) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact LinearEquiv.ofBijective (crossPairingPlusToMinusDual B C) ⟨hinj, hsurj⟩

@[simp]
theorem crossPairingEquiv_apply (h2 : (2 : L) ≠ 0) {B : LinearMap.BilinForm L V}
    (hB : B.SeparatingLeft) {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id)
    (hBC : ∀ v w : V, B (C v) (C w) = -B v w) (u : plusEigenspace C) (w : minusEigenspace C) :
    crossPairingEquiv h2 hB hC hBC u w = B (u : V) (w : V) := rfl

/-- Symmetric perfect cross-pairing `minusEigenspace C ≃ₗ[L] Module.Dual L (plusEigenspace C)`. -/
@[expose] noncomputable def crossPairingMinusEquiv (h2 : (2 : L) ≠ 0) {B : LinearMap.BilinForm L V}
    (hB : B.SeparatingLeft) {C : V →ₗ[L] V} (hC : C ∘ₗ C = LinearMap.id)
    (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    minusEigenspace C ≃ₗ[L] Module.Dual L (plusEigenspace C) := by
  have hinj : Function.Injective (crossPairingMinusToPlusDual B C) :=
    crossPairingMinusToPlusDual_injective h2 hB hC hBC
  have hdim : Module.finrank L (minusEigenspace C) =
      Module.finrank L (Module.Dual L (plusEigenspace C)) := by
    rw [Subspace.dual_finrank_eq]
    exact (finrank_plusEigenspace_eq_finrank_minusEigenspace h2 hB hC hBC).symm
  have hsurj : Function.Surjective (crossPairingMinusToPlusDual B C) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact LinearEquiv.ofBijective (crossPairingMinusToPlusDual B C) ⟨hinj, hsurj⟩

/-- **Taylor's Oddness Mechanism, Part 4a (Half-dimension formula)**:
`finrank L V = 2 * finrank L (plusEigenspace C)`. -/
theorem finrank_eq_two_mul_finrank_plusEigenspace (h2 : (2 : L) ≠ 0)
    {B : LinearMap.BilinForm L V} (hB : B.SeparatingLeft) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    Module.finrank L V = 2 * Module.finrank L (plusEigenspace C) := by
  calc
    Module.finrank L V
        = Module.finrank L (plusEigenspace C × minusEigenspace C) :=
      LinearEquiv.finrank_eq (eigenspaceDecompEquiv h2 hC)
    _ = Module.finrank L (plusEigenspace C) + Module.finrank L (minusEigenspace C) :=
      Module.finrank_prod
    _ = Module.finrank L (plusEigenspace C) + Module.finrank L (plusEigenspace C) := by
      rw [finrank_plusEigenspace_eq_finrank_minusEigenspace h2 hB hC hBC]
    _ = 2 * Module.finrank L (plusEigenspace C) := (two_mul _).symm

/-- **Taylor's Oddness Mechanism, Part 4b (Even ambient dimension)**: `Even (finrank L V)`. -/
theorem even_finrank_of_antisymm_similitude_involution (h2 : (2 : L) ≠ 0)
    {B : LinearMap.BilinForm L V} (hB : B.SeparatingLeft) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    Even (Module.finrank L V) := by
  rw [finrank_eq_two_mul_finrank_plusEigenspace h2 hB hC hBC]
  exact even_two_mul (Module.finrank L (plusEigenspace C))

/-- **Taylor (2012) Complex Conjugation Oddness Theorem**: `LinearMap.trace L V C = 0`. -/
theorem trace_eq_zero_of_antisymm_similitude_involution (h2 : (2 : L) ≠ 0)
    {B : LinearMap.BilinForm L V} (hB : B.SeparatingLeft) {C : V →ₗ[L] V}
    (hC : C ∘ₗ C = LinearMap.id) (hBC : ∀ v w : V, B (C v) (C w) = -B v w) :
    LinearMap.trace L V C = 0 := by
  calc
    LinearMap.trace L V C
        = LinearMap.trace L (plusEigenspace C × minusEigenspace C)
            ((eigenspaceDecompEquiv h2 hC).conj C) :=
      (LinearMap.trace_conj' C (eigenspaceDecompEquiv h2 hC)).symm
    _ = LinearMap.trace L (plusEigenspace C × minusEigenspace C)
          (LinearMap.prodMap LinearMap.id (-LinearMap.id)) := by
      rw [eigenspaceDecompEquiv_conj h2 hC]
    _ = LinearMap.trace L (plusEigenspace C) LinearMap.id +
          LinearMap.trace L (minusEigenspace C) (-LinearMap.id) :=
      LinearMap.trace_prodMap' LinearMap.id (-LinearMap.id)
    _ = (Module.finrank L (plusEigenspace C) : L) -
          (Module.finrank L (minusEigenspace C) : L) := by
      rw [map_neg, LinearMap.trace_id, LinearMap.trace_id, sub_eq_add_neg]
    _ = 0 := by
      rw [finrank_plusEigenspace_eq_finrank_minusEigenspace h2 hB hC hBC, sub_self]

/-- **Polarized Galois Complex Conjugation Oddness** (exact eigenspace balance). -/
theorem PolarizedBilinForm.finrank_plusEigenspace_complexConj_eq {G : Type*} [Group G]
    {μ : G →* Lˣ} {ρ : Representation L G V} (h2 : (2 : L) ≠ 0) {c : G} (hc : c * c = 1)
    (P : PolarizedBilinForm (MulAut.conj c).toMonoidHom μ ρ) (hμc : (μ c : L) = -1) :
    Module.finrank L (plusEigenspace (ρ c)) = Module.finrank L (minusEigenspace (ρ c)) :=
  finrank_plusEigenspace_eq_finrank_minusEigenspace h2 P.separatingLeft
    (rep_involution_of_mul_self_eq_one ρ hc) (P.complexConj_antisymm_similitude hμc)

/-- **Polarized Galois Complex Conjugation Oddness** (even representation dimension). -/
theorem PolarizedBilinForm.even_finrank_of_complexConj {G : Type*} [Group G]
    {μ : G →* Lˣ} {ρ : Representation L G V} (h2 : (2 : L) ≠ 0) {c : G} (hc : c * c = 1)
    (P : PolarizedBilinForm (MulAut.conj c).toMonoidHom μ ρ) (hμc : (μ c : L) = -1) :
    Even (Module.finrank L V) :=
  even_finrank_of_antisymm_similitude_involution h2 P.separatingLeft
    (rep_involution_of_mul_self_eq_one ρ hc) (P.complexConj_antisymm_similitude hμc)

/-- **Polarized Galois Complex Conjugation Oddness** (`LinearMap.trace L V (ρ c) = 0`). -/
theorem PolarizedBilinForm.trace_complexConj_eq_zero {G : Type*} [Group G]
    {μ : G →* Lˣ} {ρ : Representation L G V} (h2 : (2 : L) ≠ 0) {c : G} (hc : c * c = 1)
    (P : PolarizedBilinForm (MulAut.conj c).toMonoidHom μ ρ) (hμc : (μ c : L) = -1) :
    LinearMap.trace L V (ρ c) = 0 :=
  trace_eq_zero_of_antisymm_similitude_involution h2 P.separatingLeft
    (rep_involution_of_mul_self_eq_one ρ hc) (P.complexConj_antisymm_similitude hμc)

end FiniteDimensional

end TaylorOddness

/-! #### 5.1 Witness 1: Rank-2 symplectic pairing and dihedral `GL₂(ℚ)` representation -/

/-- Standard rank-`2` alternating symplectic bilinear form
`B((x₁, x₂), (y₁, y₂)) = x₁ * y₂ - x₂ * y₁` on `ℚ × ℚ`. -/
@[expose] def symplecticFormQ2 : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun v w ↦ v.1 * w.2 - v.2 * w.1)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring)

@[simp]
theorem symplecticFormQ2_apply (v w : ℚ × ℚ) :
    symplecticFormQ2 v w = v.1 * w.2 - v.2 * w.1 := rfl

theorem separatingLeft_symplecticFormQ2 : symplecticFormQ2.SeparatingLeft := by
  intro ⟨x₁, x₂⟩ hx
  have h1 : x₁ = 0 := by
    simpa using hx (0, 1)
  have h2 : x₂ = 0 := by
    have hneg : -x₂ = 0 := by
      simpa using hx (1, 0)
    exact neg_eq_zero.mp hneg
  exact Prod.ext h1 h2

theorem symplecticFormQ2_swap (v w : ℚ × ℚ) :
    symplecticFormQ2 w v = -symplecticFormQ2 v w := by
  simp only [symplecticFormQ2_apply]
  ring

theorem isAlt_symplecticFormQ2 : symplecticFormQ2.IsAlt := by
  intro v
  simp only [symplecticFormQ2_apply]
  ring

/-- Complex conjugation involution `C(x₁, x₂) = (x₁, -x₂)` on `ℚ × ℚ`. -/
@[expose] def complexConjQ2 : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  (LinearMap.fst ℚ ℚ ℚ).prod (-LinearMap.snd ℚ ℚ ℚ)

@[simp]
theorem complexConjQ2_apply (v : ℚ × ℚ) :
    complexConjQ2 v = (v.1, -v.2) := rfl

@[simp]
theorem complexConjQ2_comp_self :
    complexConjQ2 ∘ₗ complexConjQ2 = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x₁, x₂⟩
  simp

theorem symplecticFormQ2_complexConjQ2 (v w : ℚ × ℚ) :
    symplecticFormQ2 (complexConjQ2 v) (complexConjQ2 w) = -symplecticFormQ2 v w := by
  simp only [complexConjQ2_apply, symplecticFormQ2_apply]
  ring

theorem mem_plusEigenspace_complexConjQ2_iff (v : ℚ × ℚ) :
    v ∈ plusEigenspace complexConjQ2 ↔ v.2 = 0 := by
  rw [mem_plusEigenspace_iff, complexConjQ2_apply, Prod.ext_iff]
  simp only [true_and]
  constructor
  · intro h
    have hmul : (2 : ℚ) * v.2 = 0 := by
      linear_combination -h
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  · intro h
    rw [h, neg_zero]

/-- Explicit isomorphism `ℚ ≃ₗ[ℚ] plusEigenspace complexConjQ2` sending `x ↦ (x, 0)`. -/
@[expose] def plusEigenspaceComplexConjQ2Equiv : ℚ ≃ₗ[ℚ] plusEigenspace complexConjQ2 where
  toFun x := ⟨(x, 0), (mem_plusEigenspace_complexConjQ2_iff (x, 0)).mpr rfl⟩
  map_add' _ _ := by
    ext
    · simp
    · simp
  map_smul' _ _ := by
    ext
    · simp
    · simp
  invFun u := u.1.1
  left_inv _ := rfl
  right_inv u := by
    ext
    · rfl
    · exact ((mem_plusEigenspace_complexConjQ2_iff u.1).mp u.2).symm

theorem finrank_plusEigenspace_complexConjQ2 :
    Module.finrank ℚ (plusEigenspace complexConjQ2) = 1 := by
  rw [← LinearEquiv.finrank_eq plusEigenspaceComplexConjQ2Equiv, Module.finrank_self]

theorem finrank_minusEigenspace_complexConjQ2 :
    Module.finrank ℚ (minusEigenspace complexConjQ2) = 1 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [← finrank_plusEigenspace_eq_finrank_minusEigenspace h2 separatingLeft_symplecticFormQ2
    complexConjQ2_comp_self symplecticFormQ2_complexConjQ2]
  exact finrank_plusEigenspace_complexConjQ2

theorem trace_complexConjQ2 :
    LinearMap.trace ℚ (ℚ × ℚ) complexConjQ2 = 0 := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  exact trace_eq_zero_of_antisymm_similitude_involution h2 separatingLeft_symplecticFormQ2
    complexConjQ2_comp_self symplecticFormQ2_complexConjQ2

/-- Integer quarter-turn cosine table on `ZMod 4` (`1, 0, -1, 0`). -/
@[expose] def cosInt4 : ZMod 4 → ℤ | 0 => 1 | 1 => 0 | 2 => -1 | 3 => 0

/-- Integer quarter-turn sine table on `ZMod 4` (`0, 1, 0, -1`). -/
@[expose] def sinInt4 : ZMod 4 → ℤ | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -1

/-- Rational quarter-turn cosine table on `ZMod 4`. -/
@[expose] def cosZMod4 (i : ZMod 4) : ℚ := (cosInt4 i : ℚ)

/-- Rational quarter-turn sine table on `ZMod 4`. -/
@[expose] def sinZMod4 (i : ZMod 4) : ℚ := (sinInt4 i : ℚ)

private lemma cosInt4_add (i j : ZMod 4) :
    cosInt4 (i + j) = cosInt4 i * cosInt4 j - sinInt4 i * sinInt4 j := by
  revert i j
  decide

private lemma sinInt4_add (i j : ZMod 4) :
    sinInt4 (i + j) = sinInt4 i * cosInt4 j + cosInt4 i * sinInt4 j := by
  revert i j
  decide

private lemma cosInt4_neg (i : ZMod 4) : cosInt4 (-i) = cosInt4 i := by
  revert i
  decide

private lemma sinInt4_neg (i : ZMod 4) : sinInt4 (-i) = -sinInt4 i := by
  revert i
  decide

private lemma cosZMod4_add (i j : ZMod 4) :
    cosZMod4 (i + j) = cosZMod4 i * cosZMod4 j - sinZMod4 i * sinZMod4 j := by
  unfold cosZMod4 sinZMod4
  exact_mod_cast cosInt4_add i j

private lemma sinZMod4_add (i j : ZMod 4) :
    sinZMod4 (i + j) = sinZMod4 i * cosZMod4 j + cosZMod4 i * sinZMod4 j := by
  unfold cosZMod4 sinZMod4
  exact_mod_cast sinInt4_add i j

private lemma cosZMod4_neg (i : ZMod 4) : cosZMod4 (-i) = cosZMod4 i := by
  unfold cosZMod4
  exact_mod_cast cosInt4_neg i

private lemma sinZMod4_neg (i : ZMod 4) : sinZMod4 (-i) = -sinZMod4 i := by
  unfold sinZMod4
  exact_mod_cast sinInt4_neg i

/-- Quarter-turn rotation operator `rotQ2 i` on `ℚ × ℚ` indexed by `i : ZMod 4`. -/
@[expose] def rotQ2 (i : ZMod 4) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun v := (cosZMod4 i * v.1 - sinZMod4 i * v.2, sinZMod4 i * v.1 + cosZMod4 i * v.2)
  map_add' v w := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
  map_smul' a v := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring

@[simp]
theorem rotQ2_zero : rotQ2 0 = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨x₁, x₂⟩
  simp [rotQ2, cosZMod4, sinZMod4, cosInt4, sinInt4]

theorem rotQ2_comp_rotQ2 (i j : ZMod 4) :
    rotQ2 i ∘ₗ rotQ2 j = rotQ2 (i + j) := by
  apply LinearMap.ext
  rintro ⟨x₁, x₂⟩
  ext
  · simp only [LinearMap.comp_apply, rotQ2, LinearMap.coe_mk, AddHom.coe_mk, cosZMod4_add,
      sinZMod4_add]
    ring
  · simp only [LinearMap.comp_apply, rotQ2, LinearMap.coe_mk, AddHom.coe_mk, cosZMod4_add,
      sinZMod4_add]
    ring

theorem rotQ2_comp_complexConjQ2 (i : ZMod 4) :
    rotQ2 i ∘ₗ complexConjQ2 = complexConjQ2 ∘ₗ rotQ2 (-i) := by
  apply LinearMap.ext
  rintro ⟨x₁, x₂⟩
  ext
  · simp only [LinearMap.comp_apply, complexConjQ2_apply, rotQ2, LinearMap.coe_mk, AddHom.coe_mk,
      cosZMod4_neg, sinZMod4_neg]
    ring
  · simp only [LinearMap.comp_apply, complexConjQ2_apply, rotQ2, LinearMap.coe_mk, AddHom.coe_mk,
      cosZMod4_neg, sinZMod4_neg]
    ring

/-- Explicit faithful dihedral `GL₂(ℚ)` representation of `DihedralGroup 4` on `ℚ × ℚ`. -/
@[expose] def dihedralRep : Representation ℚ (DihedralGroup 4) (ℚ × ℚ) where
  toFun
    | DihedralGroup.r i => rotQ2 i
    | DihedralGroup.sr i => complexConjQ2 ∘ₗ rotQ2 i
  map_one' := rotQ2_zero
  map_mul' g h := by
    rcases g with i | i
    · rcases h with j | j
      · exact (rotQ2_comp_rotQ2 i j).symm
      · change complexConjQ2 ∘ₗ rotQ2 (j - i) = rotQ2 i ∘ₗ (complexConjQ2 ∘ₗ rotQ2 j)
        rw [← LinearMap.comp_assoc, rotQ2_comp_complexConjQ2 i, LinearMap.comp_assoc,
          rotQ2_comp_rotQ2 (-i) j, neg_add_eq_sub]
    · rcases h with j | j
      · change complexConjQ2 ∘ₗ rotQ2 (i + j) = (complexConjQ2 ∘ₗ rotQ2 i) ∘ₗ rotQ2 j
        rw [LinearMap.comp_assoc, rotQ2_comp_rotQ2 i j]
      · change rotQ2 (j - i) = (complexConjQ2 ∘ₗ rotQ2 i) ∘ₗ (complexConjQ2 ∘ₗ rotQ2 j)
        calc
          rotQ2 (j - i) = LinearMap.id ∘ₗ rotQ2 (-i + j) := by
            rw [LinearMap.id_comp, neg_add_eq_sub]
          _ = (complexConjQ2 ∘ₗ complexConjQ2) ∘ₗ (rotQ2 (-i) ∘ₗ rotQ2 j) := by
            rw [complexConjQ2_comp_self, rotQ2_comp_rotQ2]
          _ = complexConjQ2 ∘ₗ (complexConjQ2 ∘ₗ rotQ2 (-i)) ∘ₗ rotQ2 j := by
            simp only [LinearMap.comp_assoc]
          _ = (complexConjQ2 ∘ₗ rotQ2 i) ∘ₗ (complexConjQ2 ∘ₗ rotQ2 j) := by
            rw [← rotQ2_comp_complexConjQ2 i]
            simp only [LinearMap.comp_assoc]

/-- Distinguished complex conjugation reflection `sr 0` in `DihedralGroup 4`. -/
@[expose] def dihedralComplexConj : DihedralGroup 4 :=
  DihedralGroup.sr 0

@[simp]
theorem dihedralComplexConj_mul_self :
    dihedralComplexConj * dihedralComplexConj = 1 := rfl

@[simp]
theorem dihedralRep_complexConj :
    dihedralRep dihedralComplexConj = complexConjQ2 := by
  change complexConjQ2 ∘ₗ rotQ2 0 = complexConjQ2
  rw [rotQ2_zero, LinearMap.comp_id]

/-- Non-commutativity of `dihedralRep`: `r 1` and `sr 0` act by non-commuting `GL₂(ℚ)` operators.
-/
theorem dihedralRep_noncomm :
    dihedralRep (DihedralGroup.r 1) ∘ₗ dihedralRep dihedralComplexConj ≠
      dihedralRep dihedralComplexConj ∘ₗ dihedralRep (DihedralGroup.r 1) := by
  intro hEq
  have hval := LinearMap.congr_fun hEq (1, 0)
  have hlhs : (dihedralRep (DihedralGroup.r 1) ∘ₗ dihedralRep dihedralComplexConj) (1, 0) =
      (0, 1) := by
    simp [dihedralRep, dihedralComplexConj, rotQ2, cosZMod4, sinZMod4, cosInt4, sinInt4]
  have hrhs : (dihedralRep dihedralComplexConj ∘ₗ dihedralRep (DihedralGroup.r 1)) (1, 0) =
      (0, -1) := by
    simp [dihedralRep, dihedralComplexConj, rotQ2, cosZMod4, sinZMod4, cosInt4, sinInt4]
  rw [hlhs, hrhs, Prod.ext_iff] at hval
  norm_num at hval

/-- Quadratic character `ℤˣ →* ℚˣ` (`1 ↦ 1`, `-1 ↦ -1`). -/
@[expose] def quadCharZUnits : ℤˣ →* ℚˣ := Units.map (Int.castRingHom ℚ).toMonoidHom

/-- Integer unit parity table `ZMod 4 → ℤˣ` (`0, 2 ↦ 1`, `1, 3 ↦ -1`). -/
@[expose] def parityIntUnits4 : ZMod 4 → ℤˣ | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1

/-- Rational unit parity table `ZMod 4 → ℚˣ` (`0, 2 ↦ 1`, `1, 3 ↦ -1`). -/
@[expose] def parityUnitsZMod4 (i : ZMod 4) : ℚˣ := quadCharZUnits (parityIntUnits4 i)

private lemma parityIntUnits4_add (i j : ZMod 4) :
    parityIntUnits4 (i + j) = parityIntUnits4 i * parityIntUnits4 j := by
  revert i j
  decide

private lemma parityIntUnits4_sub (i j : ZMod 4) :
    parityIntUnits4 (j - i) = parityIntUnits4 i * parityIntUnits4 j := by
  revert i j
  decide

private lemma parityUnitsZMod4_add (i j : ZMod 4) :
    parityUnitsZMod4 (i + j) = parityUnitsZMod4 i * parityUnitsZMod4 j := by
  unfold parityUnitsZMod4
  rw [parityIntUnits4_add, map_mul]

private lemma parityUnitsZMod4_sub (i j : ZMod 4) :
    parityUnitsZMod4 (j - i) = parityUnitsZMod4 i * parityUnitsZMod4 j := by
  unfold parityUnitsZMod4
  rw [parityIntUnits4_sub, map_mul]

private lemma cos_sin_neg_parityInt (i : ZMod 4) :
    cosInt4 i * cosInt4 (-i) + sinInt4 i * sinInt4 (-i) = (parityIntUnits4 i : ℤ) := by
  revert i
  decide

private lemma sin_cos_neg_zeroInt (i : ZMod 4) :
    cosInt4 i * sinInt4 (-i) - sinInt4 i * cosInt4 (-i) = 0 := by
  revert i
  decide

private lemma cos_sin_neg_parity (i : ZMod 4) :
    cosZMod4 i * cosZMod4 (-i) + sinZMod4 i * sinZMod4 (-i) = (parityUnitsZMod4 i : ℚ) := by
  unfold cosZMod4 sinZMod4 parityUnitsZMod4
  have hval : (quadCharZUnits (parityIntUnits4 i) : ℚ) = ((parityIntUnits4 i : ℤ) : ℚ) := rfl
  rw [hval]
  exact_mod_cast cos_sin_neg_parityInt i

private lemma sin_cos_neg_zero (i : ZMod 4) :
    cosZMod4 i * sinZMod4 (-i) - sinZMod4 i * cosZMod4 (-i) = 0 := by
  unfold cosZMod4 sinZMod4
  exact_mod_cast sin_cos_neg_zeroInt i

/-- Multiplier character `μ : DihedralGroup 4 →* ℚˣ` with `μ(dihedralComplexConj) = -1`. -/
@[expose] def dihedralMultChar : DihedralGroup 4 →* ℚˣ where
  toFun
    | DihedralGroup.r i => parityUnitsZMod4 i
    | DihedralGroup.sr i => -parityUnitsZMod4 i
  map_one' := rfl
  map_mul' g h := by
    rcases g with i | i
    · rcases h with j | j
      · exact parityUnitsZMod4_add i j
      · simp [parityUnitsZMod4_sub i j]
    · rcases h with j | j
      · simp [parityUnitsZMod4_add i j]
      · simp [parityUnitsZMod4_sub i j]

@[simp]
theorem dihedralMultChar_complexConj :
    dihedralMultChar dihedralComplexConj = -1 := rfl

/-- Inner conjugation `g ↦ c g c⁻¹` on `DihedralGroup 4` by `c = dihedralComplexConj`. -/
@[expose] def dihedralConjHom : DihedralGroup 4 →* DihedralGroup 4 :=
  (MulAut.conj dihedralComplexConj).toMonoidHom

private lemma symplecticFormQ2_rotQ2_neg (i : ZMod 4) (v w : ℚ × ℚ) :
    symplecticFormQ2 (rotQ2 i v) (rotQ2 (-i) w) =
      (parityUnitsZMod4 i : ℚ) * symplecticFormQ2 v w := by
  have hdiag := cos_sin_neg_parity i
  have hoff := sin_cos_neg_zero i
  simp only [symplecticFormQ2_apply, rotQ2, LinearMap.coe_mk, AddHom.coe_mk]
  linear_combination (v.1 * w.2 - v.2 * w.1) * hdiag + (v.1 * w.1 + v.2 * w.2) * hoff

/-- **Concrete Polarized Witness 1**: `symplecticFormQ2` equips `dihedralRep` on `ℚ × ℚ` with a
nondegenerate `(dihedralConjHom, dihedralMultChar)`-polarized bilinear pairing. -/
@[expose] def dihedralSymplecticPolarized :
    PolarizedBilinForm dihedralConjHom dihedralMultChar dihedralRep where
  form := symplecticFormQ2
  separatingLeft := separatingLeft_symplecticFormQ2
  conj_equivariant g v w := by
    rcases g with i | i
    · have hconj : dihedralConjHom (DihedralGroup.r i) = DihedralGroup.r (-i) := by
        simp [dihedralConjHom, dihedralComplexConj, MulAut.conj_apply]
      rw [hconj]
      exact symplecticFormQ2_rotQ2_neg i v w
    · have hconj : dihedralConjHom (DihedralGroup.sr i) = DihedralGroup.sr (-i) := by
        simp [dihedralConjHom, dihedralComplexConj, MulAut.conj_apply]
      rw [hconj]
      change symplecticFormQ2 (complexConjQ2 (rotQ2 i v)) (complexConjQ2 (rotQ2 (-i) w)) =
        ((-parityUnitsZMod4 i : ℚˣ) : ℚ) * symplecticFormQ2 v w
      rw [symplecticFormQ2_complexConjQ2, symplecticFormQ2_rotQ2_neg, Units.val_neg, neg_mul]

/-- `dihedralSymplecticPolarized` satisfies the symplectic (`κ = -1`) signed polarization law. -/
theorem isSignedPolarized_dihedralSymplectic :
    IsSignedPolarized LinearMap.id (-1 : ℚˣ) dihedralSymplecticPolarized := by
  intro v w
  simpa [dihedralSymplecticPolarized] using symplecticFormQ2_swap v w


end PolarizedPairingCore

namespace PolarizedPairing
export PolarizedPairingCore (
  conjAction
  conjAction_def
  conjAction_apply
  conjAction_apply_apply
  conjAction_id
  conjAction_comp
  charScaledDual
  charScaledDual_apply
  charScaledDual_apply_apply
  charScaledDual_one
  charScaledDual_mul_apply
  det_dual_mul_det
  det_charScaledDual_mul_det
  trace_charScaledDual
  PolarizedBilinForm
  IsSignedPolarized
  isSignedPolarized_def
  ofPolarizedEquiv
  ofPolarizedEquiv_form_apply
  ofPolarizedEquiv_toPolarizedEquiv
  toPolarizedEquiv_ofPolarizedEquiv
  polarizedBilinFormEquiv
  polarizedBilinFormEquiv_apply
  polarizedBilinFormEquiv_symm_apply
  isSignedPolarized_iff_toPolarizedEquiv
  conj_conjAction_eq_charScaledDual
  det_conj_mul_det_of_polarizedEquiv
  trace_conj_eq_of_polarizedEquiv
  plusEigenspace
  minusEigenspace
  projPlus
  projMinus
  mem_plusEigenspace_iff
  mem_minusEigenspace_iff
  projPlus_apply
  projMinus_apply
  projPlus_add_projMinus_apply
  projPlus_add_projMinus
  projPlus_sub_projMinus_apply
  projPlus_mem_plusEigenspace
  projMinus_mem_minusEigenspace
  projPlus_eq_self_of_mem
  projPlus_eq_zero_of_mem_minus
  projMinus_eq_self_of_mem
  projMinus_eq_zero_of_mem_plus
  projPlus_comp_self
  projMinus_comp_self
  projPlus_comp_projMinus
  projMinus_comp_projPlus
  disjoint_plusEigenspace_minusEigenspace
  codisjoint_plusEigenspace_minusEigenspace
  isCompl_plusEigenspace_minusEigenspace
  eigenspaceDecompEquiv
  eigenspaceDecompEquiv_symm_apply
  eigenspaceDecompEquiv_conj
  apply_eq_zero_of_mem_plusEigenspace
  apply_eq_zero_of_mem_minusEigenspace
  crossPairingPlusToMinusDual
  crossPairingPlusToMinusDual_apply
  crossPairingMinusToPlusDual
  crossPairingMinusToPlusDual_apply
  crossPairingPlusToMinusDual_injective
  crossPairingMinusToPlusDual_injective
  rep_involution_of_mul_self_eq_one
  finrank_plusEigenspace_eq_finrank_minusEigenspace
  crossPairingEquiv
  crossPairingEquiv_apply
  crossPairingMinusEquiv
  finrank_eq_two_mul_finrank_plusEigenspace
  even_finrank_of_antisymm_similitude_involution
  trace_eq_zero_of_antisymm_similitude_involution
  symplecticFormQ2
  symplecticFormQ2_apply
  separatingLeft_symplecticFormQ2
  symplecticFormQ2_swap
  isAlt_symplecticFormQ2
  complexConjQ2
  complexConjQ2_apply
  complexConjQ2_comp_self
  symplecticFormQ2_complexConjQ2
  mem_plusEigenspace_complexConjQ2_iff
  plusEigenspaceComplexConjQ2Equiv
  finrank_plusEigenspace_complexConjQ2
  finrank_minusEigenspace_complexConjQ2
  trace_complexConjQ2
  cosInt4
  sinInt4
  cosZMod4
  sinZMod4
  rotQ2
  rotQ2_zero
  rotQ2_comp_rotQ2
  rotQ2_comp_complexConjQ2
  dihedralRep
  dihedralComplexConj
  dihedralComplexConj_mul_self
  dihedralRep_complexConj
  dihedralRep_noncomm
  quadCharZUnits
  parityIntUnits4
  parityUnitsZMod4
  dihedralMultChar
  dihedralMultChar_complexConj
  dihedralConjHom
  dihedralSymplecticPolarized
  isSignedPolarized_dihedralSymplectic
)
end PolarizedPairing

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
