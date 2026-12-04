/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.HochschildCohomology.BimoduleComplex
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The star-cup product in Hochschild cohomology of `⋆`-algebras

For a unital complex `⋆`-algebra `A`, a `⋆`-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on a
complex Hilbert space `H`, and a `⋆`-character `ε : A →⋆ₐ[ℂ] ℂ`, this module equips `H` with the
`(π, ε)`-bimodule structure `HochschildCohomology.HilbertRepBimodule π ε` and constructs the
sesquilinear star-cup product pairing
`∪⋆ : H¹(A, H_{π,ε}) →ₗ⋆[ℂ] H¹(A, H_{π,ε}) →ₗ[ℂ] H²(A, ℂ_ε)`
given on `1`-cocycles `(η₁, η₂)` by `(η₁ ∪⋆ η₂)(x, y) = ⟪η₁(x⋆), η₂(y)⟫_ℂ`.

## Main definitions

* `HochschildCohomology.continuousLinearMapToEndHom`: algebra embedding
  `(H →L[ℂ] H) →ₐ[ℂ] Module.End ℂ H`.
* `HochschildCohomology.HilbertRepBimodule`: Hilbert-space `(π, ε)`-bimodule wrapping
  `HochschildCohomology.RepCharacterBimodule`.
* `HochschildCohomology.starCupProductCochain`,
  `HochschildCohomology.starCupProductCochainSesquilinear`: the cochain-level star-cup product
  `(x, y) ↦ ⟪η₁(x⋆), η₂(y)⟫_ℂ`.
* `HochschildCohomology.starCupProduct`: the induced sesquilinear cup product
  `H¹(A, H_{π,ε}) →ₗ⋆[ℂ] H¹(A, H_{π,ε}) →ₗ[ℂ] H²(A, ℂ_ε)`.

## Main results

* `HochschildCohomology.starCupProductCochain_mem_cocycles`: the star-cup product of `1`-cocycles
  is a `2`-cocycle in `CharacterBimodule ε.toAlgHom ℂ`.
* `HochschildCohomology.starCupProductCochain_mem_coboundaries_left`,
  `HochschildCohomology.starCupProductCochain_mem_coboundaries_right`: the star-cup product of a
  `1`-cocycle with a `1`-coboundary (on either side) is a `2`-coboundary.
* `HochschildCohomology.starCupProductCochain_self_apply_star`,
  `HochschildCohomology.starCupProductCochain_self_eq_zero_iff`: positivity and non-degeneracy
  `(η ∪⋆ η)(x⋆, x) = ‖η(x)‖² ≥ 0`.
* `HochschildCohomology.starCupProduct_self_apply_eq_zero_of_sq_eq`: cohomological descent of
  positivity on elements satisfying `x⋆ = x` and `x * x = (2 * ε x) • x`.
* `HochschildCohomology.coboundary_commutator_eq_zero`: commutator pairing invariance on `H²` for
  commuting elements.
-/

public section

noncomputable section

open scoped InnerProductSpace

open MulOpposite TauCeti

namespace HochschildCohomology

/-! ### Hilbert representation bimodules -/

section HilbertRepBimodule

/-- Canonical `ℂ`-algebra homomorphism from bounded operators `H →L[ℂ] H` to `Module.End ℂ H`. -/
@[expose]
def continuousLinearMapToEndHom (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (H →L[ℂ] H) →ₐ[ℂ] Module.End ℂ H :=
  AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℂ) rfl fun _ _ ↦ rfl

/-- Evaluation of `continuousLinearMapToEndHom`. -/
@[simp, grind =]
theorem continuousLinearMapToEndHom_apply (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : H →L[ℂ] H) (v : H) :
    continuousLinearMapToEndHom H T v = T v :=
  rfl

variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Hilbert space `H` equipped with the `(π, ε)`-bimodule structure induced by a
`⋆`-representation `π : A →⋆ₐ[ℂ] (H →L[ℂ] H)` on the left and a `⋆`-character `ε : A →⋆ₐ[ℂ] ℂ`
on the right: `a • v = π a v` and `op a • v = ε a • v`. -/
@[expose]
def HilbertRepBimodule (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ε : A →⋆ₐ[ℂ] ℂ) : Type _ :=
  RepCharacterBimodule ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom

namespace HilbertRepBimodule

variable (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ε : A →⋆ₐ[ℂ] ℂ)

/-- Embed a vector `v : H` into `HilbertRepBimodule π ε`. -/
@[expose]
def of (v : H) : HilbertRepBimodule π ε :=
  RepCharacterBimodule.of _ _ v

/-- Extract the underlying vector in `H` from `HilbertRepBimodule π ε`. -/
@[expose]
def val (v : HilbertRepBimodule π ε) : H :=
  RepCharacterBimodule.val _ _ v

variable {π ε}

@[simp, grind =]
theorem val_of (v : H) : (of π ε v).val = v := rfl

@[simp, grind =]
theorem of_val (v : HilbertRepBimodule π ε) : of π ε v.val = v := rfl

@[ext]
theorem ext {u v : HilbertRepBimodule π ε} (h : u.val = v.val) : u = v :=
  RepCharacterBimodule.ext h

variable (π ε)

instance : AddCommGroup (HilbertRepBimodule π ε) :=
  inferInstanceAs (AddCommGroup (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : Module ℂ (HilbertRepBimodule π ε) :=
  inferInstanceAs (Module ℂ (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : SMul A (HilbertRepBimodule π ε) :=
  inferInstanceAs (SMul A (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : SMul Aᵐᵒᵖ (HilbertRepBimodule π ε) :=
  inferInstanceAs (SMul Aᵐᵒᵖ (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : Module A (HilbertRepBimodule π ε) :=
  inferInstanceAs (Module A (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : Module Aᵐᵒᵖ (HilbertRepBimodule π ε) :=
  inferInstanceAs (Module Aᵐᵒᵖ (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : IsScalarTower ℂ A (HilbertRepBimodule π ε) :=
  inferInstanceAs (IsScalarTower ℂ A (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : IsScalarTower ℂ Aᵐᵒᵖ (HilbertRepBimodule π ε) :=
  inferInstanceAs (IsScalarTower ℂ Aᵐᵒᵖ (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

instance : SMulCommClass A Aᵐᵒᵖ (HilbertRepBimodule π ε) :=
  inferInstanceAs (SMulCommClass A Aᵐᵒᵖ (RepCharacterBimodule
    ((continuousLinearMapToEndHom H).comp π.toAlgHom) ε.toAlgHom))

/-- Canonical `ℂ`-linear equivalence between `HilbertRepBimodule π ε` and `H`. -/
@[expose]
def equiv : HilbertRepBimodule π ε ≃ₗ[ℂ] H :=
  RepCharacterBimodule.equiv _ _

variable {π ε}

/-- Applying `HilbertRepBimodule.equiv` recovers the underlying vector in `H`. -/
@[simp, grind =]
theorem equiv_apply (v : HilbertRepBimodule π ε) : equiv π ε v = v.val :=
  rfl

/-- Applying `(HilbertRepBimodule.equiv).symm` embeds a vector in `H`. -/
@[simp, grind =]
theorem equiv_symm_apply (v : H) : (equiv π ε).symm v = of π ε v :=
  rfl

/-- Left `A`-action on `HilbertRepBimodule π ε` acts via `π`. -/
@[simp, grind =]
theorem smul_eq (a : A) (v : HilbertRepBimodule π ε) : a • v = of π ε (π a v.val) :=
  rfl

/-- Right `Aᵐᵒᵖ`-action on `HilbertRepBimodule π ε` acts via `ε`. -/
@[simp, grind =]
theorem op_smul_eq (a : Aᵐᵒᵖ) (v : HilbertRepBimodule π ε) :
    a • v = of π ε (ε a.unop • v.val) :=
  rfl

@[simp, grind =]
theorem val_zero : (0 : HilbertRepBimodule π ε).val = 0 := rfl

@[simp, grind =]
theorem val_add (u v : HilbertRepBimodule π ε) : (u + v).val = u.val + v.val := rfl

@[simp, grind =]
theorem val_sub (u v : HilbertRepBimodule π ε) : (u - v).val = u.val - v.val := rfl

@[simp, grind =]
theorem val_neg (v : HilbertRepBimodule π ε) : (-v).val = -v.val := rfl

@[simp, grind =]
theorem val_rsmul (c : ℂ) (v : HilbertRepBimodule π ε) : (c • v).val = c • v.val := rfl

end HilbertRepBimodule

end HilbertRepBimodule

/-! ### Cochain-level star-cup product -/

section Cochain

private theorem multilinear_one_add {A M : Type*} [Semiring A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M]
    (η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) M) (x y : A) :
    η ![x + y] = η ![x] + η ![y] := by
  have h12 : ![x + y] = Function.update ![x] 0 (x + y) := by ext i; fin_cases i; rfl
  have h1 : ![x] = Function.update ![x] 0 x := by ext i; fin_cases i; rfl
  have h2 : ![y] = Function.update ![x] 0 y := by ext i; fin_cases i; rfl
  rw [h12, η.map_update_add, ← h1, ← h2]

private theorem multilinear_one_smul {A M : Type*} [Semiring A] [Algebra ℂ A]
    [AddCommGroup M] [Module ℂ M]
    (η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) M) (c : ℂ) (x : A) :
    η ![c • x] = c • η ![x] := by
  have h12 : ![c • x] = Function.update ![x] 0 (c • x) := by ext i; fin_cases i; rfl
  have h1 : ![x] = Function.update ![x] 0 x := by ext i; fin_cases i; rfl
  rw [h12, η.map_update_smul, RingHom.id_apply, ← h1]

variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ε : A →⋆ₐ[ℂ] ℂ)

/-- The cochain-level star-cup product `(η₁ ∪⋆ η₂)(x, y) := ⟪η₁(x⋆), η₂(y)⟫_ℂ` sending two
`HilbertRepBimodule π ε`-valued `1`-cochains to a `CharacterBimodule ε.toAlgHom ℂ`-valued
`2`-cochain. -/
@[expose]
def starCupProductCochain
    (η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε.toAlgHom ℂ) :=
  MultilinearMap.mk'
    (fun a ↦ CharacterBimodule.of ε.toAlgHom ℂ
      ⟪(η₁ ![star (a 0)]).val, (η₂ ![a 1]).val⟫_ℂ)
    (fun m i x y ↦ by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hi with rfl | rfl
      · apply CharacterBimodule.ext
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          star_add, multilinear_one_add, HilbertRepBimodule.val_add, inner_add_left,
          CharacterBimodule.val_add, CharacterBimodule.val_of]
      · apply CharacterBimodule.ext
        simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
          multilinear_one_add, HilbertRepBimodule.val_add, inner_add_right,
          CharacterBimodule.val_add, CharacterBimodule.val_of])
    (fun m i c x ↦ by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hi with rfl | rfl
      · apply CharacterBimodule.ext
        simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
          star_smul, multilinear_one_smul, HilbertRepBimodule.val_rsmul, inner_smul_left,
          starRingEnd_apply, star_star, RingHom.id_apply, CharacterBimodule.val_rsmul,
          CharacterBimodule.val_of, smul_eq_mul]
      · apply CharacterBimodule.ext
        simp only [Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), Function.update_self,
          multilinear_one_smul, HilbertRepBimodule.val_rsmul, inner_smul_right,
          RingHom.id_apply, CharacterBimodule.val_rsmul, CharacterBimodule.val_of, smul_eq_mul])

/-- Pointwise evaluation of `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_apply
    (η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε))
    (a : Fin 2 → A) :
    starCupProductCochain π ε η₁ η₂ a =
      CharacterBimodule.of ε.toAlgHom ℂ
        ⟪(η₁ ![star (a 0)]).val, (η₂ ![a 1]).val⟫_ℂ :=
  rfl

/-- Left zero rule for `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_zero_left
    (η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε 0 η₂ = 0 := by
  ext a
  simp

/-- Right zero rule for `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_zero_right
    (η₁ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε η₁ 0 = 0 := by
  ext a
  simp

/-- Left additivity of `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_add_left
    (η₁ η₁' η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε (η₁ + η₁') η₂ =
      starCupProductCochain π ε η₁ η₂ + starCupProductCochain π ε η₁' η₂ := by
  ext a
  simp [inner_add_left]

/-- Right additivity of `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_add_right
    (η₁ η₂ η₂' : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε η₁ (η₂ + η₂') =
      starCupProductCochain π ε η₁ η₂ + starCupProductCochain π ε η₁ η₂' := by
  ext a
  simp [inner_add_right]

/-- Left conjugate-linearity of `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_smul_left (c : ℂ)
    (η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε (c • η₁) η₂ = star c • starCupProductCochain π ε η₁ η₂ := by
  ext a
  simp only [starCupProductCochain_apply, smul_apply, HilbertRepBimodule.val_rsmul,
    inner_smul_left, starRingEnd_apply, CharacterBimodule.val_rsmul, CharacterBimodule.val_of,
    smul_eq_mul]

/-- Right `ℂ`-linearity of `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_smul_right (c : ℂ)
    (η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε η₁ (c • η₂) = c • starCupProductCochain π ε η₁ η₂ := by
  ext a
  simp only [starCupProductCochain_apply, smul_apply, HilbertRepBimodule.val_rsmul,
    inner_smul_right, CharacterBimodule.val_rsmul, CharacterBimodule.val_of, smul_eq_mul]

/-- Left negation rule for `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_neg_left
    (η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε (-η₁) η₂ = -starCupProductCochain π ε η₁ η₂ := by
  ext a
  simp

/-- Right negation rule for `starCupProductCochain`. -/
@[simp, grind =]
theorem starCupProductCochain_neg_right
    (η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε η₁ (-η₂) = -starCupProductCochain π ε η₁ η₂ := by
  ext a
  simp

/-- `starCupProductCochain` packaged as a `ℂ`-sesquilinear map (conjugate-linear in the first
argument, `ℂ`-linear in the second). -/
@[expose]
def starCupProductCochainSesquilinear :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε) →ₗ⋆[ℂ]
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε) →ₗ[ℂ]
        MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε.toAlgHom ℂ) where
  toFun η₁ :=
    { toFun := starCupProductCochain π ε η₁
      map_add' := starCupProductCochain_add_right π ε η₁
      map_smul' c η₂ := starCupProductCochain_smul_right π ε c η₁ η₂ }
  map_add' η₁ η₁' := by ext η₂ a; simp
  map_smul' c η₁ := by
    ext η₂ a
    simp only [LinearMap.coe_mk, AddHom.coe_mk, starCupProductCochain_smul_left, smul_apply,
      LinearMap.smul_apply, starRingEnd_apply]

/-- Evaluation of `starCupProductCochainSesquilinear`. -/
@[simp]
theorem starCupProductCochainSesquilinear_apply
    (η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochainSesquilinear π ε η₁ η₂ = starCupProductCochain π ε η₁ η₂ :=
  rfl

end Cochain

/-! ### Cocycle preservation and coboundary descent -/

section Cohomology

variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ε : A →⋆ₐ[ℂ] ℂ)

omit [StarModule ℂ A] in
private theorem cocycle_one_eval
    {η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)}
    (hη : η ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) (x y : A) :
    (η ![x * y]).val = π x (η ![y]).val + ε y • (η ![x]).val := by
  have h := (mem_hochschildBimoduleCocycles_one_iff ℂ A (HilbertRepBimodule π ε)).1 hη x y
  have heq : ∀ z : A, (fun _ : Fin 1 ↦ z) = ![z] := fun z ↦ funext fun i ↦ by fin_cases i; rfl
  simp only [heq, HilbertRepBimodule.smul_eq, HilbertRepBimodule.op_smul_eq, unop_op] at h
  have hv := congrArg (HilbertRepBimodule.val π ε) h
  simpa using hv

omit [StarModule ℂ A] in
/-- Any `1`-cocycle in `HilbertRepBimodule π ε` vanishes on `1 : A`. -/
theorem mem_cocycles_one_map_one
    {η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)}
    (hη : η ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) :
    η ![1] = 0 := by
  have h := cocycle_one_eval π ε hη 1 1
  simp only [mul_one, map_one, one_apply_eq_self, one_smul] at h
  exact HilbertRepBimodule.ext (by
    rw [HilbertRepBimodule.val_zero]
    have hsub := congrArg (· - (η ![1]).val) h.symm
    simpa using hsub)

/-- The star-cup product of two `1`-cocycles in `HilbertRepBimodule π ε` is a `2`-cocycle in
`CharacterBimodule ε.toAlgHom ℂ`. -/
theorem starCupProductCochain_mem_cocycles
    {η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)}
    (hη₁ : η₁ ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1)
    (hη₂ : η₂ ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) :
    starCupProductCochain π ε η₁ η₂ ∈
      hochschildBimoduleCocycles ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2 := by
  rw [mem_cocycles_two_iff]
  intro x y z
  simp only [starCupProductCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    CharacterBimodule.val_of, StarAlgHom.coe_toAlgHom]
  have h1 := cocycle_one_eval π ε hη₁ (star y) (star x)
  have h2 := cocycle_one_eval π ε hη₂ y z
  have hstar_mul : star (x * y) = star y * star x := star_mul x y
  rw [hstar_mul, h1, h2, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  have hadj : ⟪(η₁ ![star x]).val, (π y) (η₂ ![z]).val⟫_ℂ =
      ⟪(π (star y)) (η₁ ![star x]).val, (η₂ ![z]).val⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star π y]
  rw [hadj, starRingEnd_apply, map_star ε x, star_star]
  change ε x * ⟪(η₁ ![star y]).val, (η₂ ![z]).val⟫_ℂ -
      (⟪(π (star y)) (η₁ ![star x]).val, (η₂ ![z]).val⟫_ℂ +
        ε x * ⟪(η₁ ![star y]).val, (η₂ ![z]).val⟫_ℂ) +
      (⟪(π (star y)) (η₁ ![star x]).val, (η₂ ![z]).val⟫_ℂ +
        ε z * ⟪(η₁ ![star x]).val, (η₂ ![y]).val⟫_ℂ) -
      ε z * ⟪(η₁ ![star x]).val, (η₂ ![y]).val⟫_ℂ = 0
  ring

/-- The star-cup product of a `1`-coboundary on the left with a `1`-cocycle on the right is a
`2`-coboundary in `CharacterBimodule ε.toAlgHom ℂ`. -/
theorem starCupProductCochain_mem_coboundaries_left
    {η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)}
    (hη₁ : η₁ ∈ hochschildBimoduleCoboundaries ℂ A (HilbertRepBimodule π ε) 1)
    (hη₂ : η₂ ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) :
    starCupProductCochain π ε η₁ η₂ ∈
      hochschildBimoduleCoboundaries ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2 := by
  obtain ⟨v, hv⟩ := (mem_hochschildBimoduleCoboundaries_one_iff ℂ A _).1 hη₁
  let ψ : A →ₗ[ℂ] CharacterBimodule ε.toAlgHom ℂ :=
    { toFun a := -CharacterBimodule.of ε.toAlgHom ℂ ⟪v.val, (η₂ ![a]).val⟫_ℂ
      map_add' a b := by
        apply CharacterBimodule.ext
        simp [multilinear_one_add, inner_add_right]
        ring
      map_smul' c a := by
        apply CharacterBimodule.ext
        simp only [RingHom.id_apply, multilinear_one_smul, HilbertRepBimodule.val_rsmul,
          inner_smul_right, CharacterBimodule.val_rsmul, CharacterBimodule.val_neg,
          CharacterBimodule.val_of, smul_eq_mul, mul_neg] }
  refine (mem_hochschildBimoduleCoboundaries_succ_iff ℂ A _).2
    ⟨MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ) (0 : Fin 1) ψ,
      ?_⟩
  refine MultilinearMap.ext fun t ↦ ?_
  have ht : t = ![t 0, t 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [ht]
  apply CharacterBimodule.ext
  rw [hochschildBimoduleCoboundary_ofSubsingleton]
  have h1 := congrArg (HilbertRepBimodule.val π ε) (hv (star (t 0)))
  have heq : (fun _ : Fin 1 ↦ star (t 0)) = ![star (t 0)] :=
    funext fun i ↦ by fin_cases i; rfl
  rw [heq, HilbertRepBimodule.smul_eq, HilbertRepBimodule.op_smul_eq, unop_op,
    HilbertRepBimodule.val_sub, HilbertRepBimodule.val_of, HilbertRepBimodule.val_of] at h1
  have h2 := cocycle_one_eval π ε hη₂ (t 0) (t 1)
  have h2' : (π (t 0)) (η₂ ![t 1]).val = (η₂ ![t 0 * t 1]).val - ε (t 1) • (η₂ ![t 0]).val :=
    eq_sub_of_add_eq h2.symm
  have hadj : ⟪(π (star (t 0))) v.val, (η₂ ![t 1]).val⟫_ℂ =
      ⟪v.val, (π (t 0)) (η₂ ![t 1]).val⟫_ℂ := by
    rw [map_star π (t 0), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  rw [starCupProductCochain_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    CharacterBimodule.smul_eq, CharacterBimodule.op_smul_eq, unop_op, StarAlgHom.coe_toAlgHom,
    CharacterBimodule.val_add, CharacterBimodule.val_sub, CharacterBimodule.val_of,
    smul_eq_mul, ψ, LinearMap.coe_mk, AddHom.coe_mk, CharacterBimodule.val_neg]
  rw [h1, inner_sub_left, inner_smul_left, starRingEnd_apply, map_star ε (t 0), star_star,
    hadj, h2', inner_sub_right, inner_smul_right]
  ring

/-- The star-cup product of a `1`-cocycle on the left with a `1`-coboundary on the right is a
`2`-coboundary in `CharacterBimodule ε.toAlgHom ℂ`. -/
theorem starCupProductCochain_mem_coboundaries_right
    {η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)}
    (hη₁ : η₁ ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1)
    (hη₂ : η₂ ∈ hochschildBimoduleCoboundaries ℂ A (HilbertRepBimodule π ε) 1) :
    starCupProductCochain π ε η₁ η₂ ∈
      hochschildBimoduleCoboundaries ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2 := by
  obtain ⟨w, hw⟩ := (mem_hochschildBimoduleCoboundaries_one_iff ℂ A _).1 hη₂
  let ψ : A →ₗ[ℂ] CharacterBimodule ε.toAlgHom ℂ :=
    { toFun a := -CharacterBimodule.of ε.toAlgHom ℂ ⟪(η₁ ![star a]).val, w.val⟫_ℂ
      map_add' a b := by
        apply CharacterBimodule.ext
        simp [star_add, multilinear_one_add, inner_add_left]
        ring
      map_smul' c a := by
        apply CharacterBimodule.ext
        simp only [RingHom.id_apply, star_smul, multilinear_one_smul, HilbertRepBimodule.val_rsmul,
          inner_smul_left, starRingEnd_apply, star_star, CharacterBimodule.val_rsmul,
          CharacterBimodule.val_neg, CharacterBimodule.val_of, smul_eq_mul, mul_neg] }
  refine (mem_hochschildBimoduleCoboundaries_succ_iff ℂ A _).2
    ⟨MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ) (0 : Fin 1) ψ,
      ?_⟩
  refine MultilinearMap.ext fun t ↦ ?_
  have ht : t = ![t 0, t 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [ht]
  apply CharacterBimodule.ext
  rw [hochschildBimoduleCoboundary_ofSubsingleton]
  have h2 := congrArg (HilbertRepBimodule.val π ε) (hw (t 1))
  have heq : (fun _ : Fin 1 ↦ t 1) = ![t 1] := funext fun i ↦ by fin_cases i; rfl
  rw [heq, HilbertRepBimodule.smul_eq, HilbertRepBimodule.op_smul_eq, unop_op,
    HilbertRepBimodule.val_sub, HilbertRepBimodule.val_of, HilbertRepBimodule.val_of] at h2
  have h1 := cocycle_one_eval π ε hη₁ (star (t 1)) (star (t 0))
  rw [← star_mul] at h1
  have h1' : (π (star (t 1))) (η₁ ![star (t 0)]).val =
      (η₁ ![star (t 0 * t 1)]).val - ε (star (t 0)) • (η₁ ![star (t 1)]).val :=
    eq_sub_of_add_eq h1.symm
  have hadj : ⟪(η₁ ![star (t 0)]).val, (π (t 1)) w.val⟫_ℂ =
      ⟪(π (star (t 1))) (η₁ ![star (t 0)]).val, w.val⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star π (t 1)]
  rw [starCupProductCochain_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    CharacterBimodule.smul_eq, CharacterBimodule.op_smul_eq, unop_op, StarAlgHom.coe_toAlgHom,
    CharacterBimodule.val_add, CharacterBimodule.val_sub, CharacterBimodule.val_of,
    smul_eq_mul, ψ, LinearMap.coe_mk, AddHom.coe_mk, CharacterBimodule.val_neg]
  rw [h2, inner_sub_right, inner_smul_right, hadj, h1', inner_sub_left, inner_smul_left,
    starRingEnd_apply, map_star ε (t 0), star_star]
  ring

/-- Partially applied star-cup product from a fixed `1`-cocycle `η₁`. -/
def starCupProductLeft
    (η₁ : hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) :
    hochschildBimoduleCohomology ℂ A (HilbertRepBimodule π ε) 1 →ₗ[ℂ]
      hochschildBimoduleCohomology ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2 :=
  hochschildBimoduleCohomology.desc 1
    { toFun η₂ :=
        hochschildBimoduleCohomology.mk ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2
          ⟨starCupProductCochain π ε η₁.1 η₂.1,
            starCupProductCochain_mem_cocycles π ε η₁.2 η₂.2⟩
      map_add' η₂ η₂' := by
        rw [← map_add]
        congr 1
        apply Subtype.ext
        ext a
        simp
      map_smul' c η₂ := by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        apply Subtype.ext
        ext a
        simp }
    fun η₂ hη₂ ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk, hochschildBimoduleCohomology.mk_eq_zero_iff]
      exact starCupProductCochain_mem_coboundaries_right π ε η₁.2 hη₂

/-- The sesquilinear star-cup product in Hochschild cohomology:
`H¹(A, H_{π,ε}) →ₗ⋆[ℂ] H¹(A, H_{π,ε}) →ₗ[ℂ] H²(A, ℂ_ε)`. -/
def starCupProduct :
    hochschildBimoduleCohomology ℂ A (HilbertRepBimodule π ε) 1 →ₗ⋆[ℂ]
      hochschildBimoduleCohomology ℂ A (HilbertRepBimodule π ε) 1 →ₗ[ℂ]
        hochschildBimoduleCohomology ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2 :=
  hochschildBimoduleCohomology.descSemilinear 1
    { toFun := starCupProductLeft π ε
      map_add' η₁ η₁' := by
        refine hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun η₂ ↦ ?_)
        simp only [LinearMap.comp_apply, LinearMap.add_apply, starCupProductLeft,
          hochschildBimoduleCohomology.desc_mk, LinearMap.coe_mk, AddHom.coe_mk, ← map_add]
        congr 1
        apply Subtype.ext
        ext a
        simp
      map_smul' c η₁ := by
        refine hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun η₂ ↦ ?_)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, starCupProductLeft,
          hochschildBimoduleCohomology.desc_mk, LinearMap.coe_mk, AddHom.coe_mk, ← map_smul]
        congr 1
        apply Subtype.ext
        ext a
        change (starCupProductCochain π ε (c • η₁).1 η₂.1) a =
          (starRingEnd ℂ c • starCupProductCochain π ε η₁.1 η₂.1) a
        simp only [SetLike.val_smul, starCupProductCochain_smul_left, smul_apply,
          starRingEnd_apply] }
    fun η₁ hη₁ ↦ by
      refine hochschildBimoduleCohomology.linearMap_ext (LinearMap.ext fun η₂ ↦ ?_)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply, starCupProductLeft,
        hochschildBimoduleCohomology.desc_mk, LinearMap.coe_mk, AddHom.coe_mk,
        hochschildBimoduleCohomology.mk_eq_zero_iff]
      exact starCupProductCochain_mem_coboundaries_left π ε hη₁ η₂.2

/-- Evaluation of `starCupProduct` on cohomology classes of `1`-cocycles. -/
@[simp]
theorem starCupProduct_mk_mk
    (η₁ η₂ : hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) :
    starCupProduct π ε
        (hochschildBimoduleCohomology.mk ℂ A (HilbertRepBimodule π ε) 1 η₁)
        (hochschildBimoduleCohomology.mk ℂ A (HilbertRepBimodule π ε) 1 η₂) =
      hochschildBimoduleCohomology.mk ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2
        ⟨starCupProductCochain π ε η₁.1 η₂.1,
          starCupProductCochain_mem_cocycles π ε η₁.2 η₂.2⟩ := by
  rw [starCupProduct, hochschildBimoduleCohomology.descSemilinear_mk]
  simp [starCupProductLeft]

end Cohomology

/-! ### Normalization, positivity, and non-degeneracy -/

section Positivity

variable {A H : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (ε : A →⋆ₐ[ℂ] ℂ)

/-- The star-cup product of two `1`-cocycles is automatically normalized at `(1, a)`. -/
theorem starCupProductCochain_map_one_left
    {η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)}
    (hη₁ : η₁ ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) (a : A) :
    starCupProductCochain π ε η₁ η₂ ![1, a] = 0 := by
  simp only [starCupProductCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_one,
    mem_cocycles_one_map_one π ε hη₁, HilbertRepBimodule.val_zero, inner_zero_left]
  rfl

/-- The star-cup product of two `1`-cocycles is automatically normalized at `(a, 1)`. -/
theorem starCupProductCochain_map_one_right
    {η₁ η₂ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)}
    (hη₂ : η₂ ∈ hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1) (a : A) :
    starCupProductCochain π ε η₁ η₂ ![a, 1] = 0 := by
  simp only [starCupProductCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_cocycles_one_map_one π ε hη₂, HilbertRepBimodule.val_zero, inner_zero_right]
  rfl

/-- The diagonal star-cup product evaluated on `(x⋆, x)` equals the squared Hilbert norm
`‖η ![x]‖²`. -/
theorem starCupProductCochain_self_apply_star
    (η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) (x : A) :
    (starCupProductCochain π ε η η ![star x, x]).val =
      ((‖(η ![x]).val‖ ^ 2 : ℝ) : ℂ) := by
  simp only [starCupProductCochain_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_star,
    CharacterBimodule.val_of, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
    ← Complex.ofReal_pow]

/-- The real part of `(η ∪⋆ η)(x⋆, x)` is nonnegative (`‖η ![x]‖² ≥ 0`). -/
theorem starCupProductCochain_self_re_nonneg
    (η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) (x : A) :
    0 ≤ (starCupProductCochain π ε η η ![star x, x]).val.re := by
  rw [starCupProductCochain_self_apply_star, Complex.ofReal_re]
  positivity

/-- The imaginary part of `(η ∪⋆ η)(x⋆, x)` vanishes. -/
theorem starCupProductCochain_self_im
    (η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) (x : A) :
    (starCupProductCochain π ε η η ![star x, x]).val.im = 0 := by
  rw [starCupProductCochain_self_apply_star, Complex.ofReal_im]

/-- Pointwise non-degeneracy: `(η ∪⋆ η)(x⋆, x) = 0` iff `η ![x] = 0`. -/
theorem starCupProductCochain_self_apply_star_eq_zero_iff
    (η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) (x : A) :
    starCupProductCochain π ε η η ![star x, x] = 0 ↔ η ![x] = 0 := by
  constructor
  · intro h
    have hv := congrArg (CharacterBimodule.val ε.toAlgHom ℂ) h
    rw [starCupProductCochain_self_apply_star, CharacterBimodule.val_zero,
      Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hv
    exact HilbertRepBimodule.ext hv
  · intro h
    apply CharacterBimodule.ext
    rw [starCupProductCochain_self_apply_star, h, HilbertRepBimodule.val_zero, norm_zero,
      sq, mul_zero, Complex.ofReal_zero, CharacterBimodule.val_zero]

/-- Global non-degeneracy of the diagonal star-cup product: `η ∪⋆ η = 0` iff `η = 0`. -/
@[simp]
theorem starCupProductCochain_self_eq_zero_iff
    (η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ A) (HilbertRepBimodule π ε)) :
    starCupProductCochain π ε η η = 0 ↔ η = 0 := by
  constructor
  · intro h
    ext a
    have ha : a = ![a 0] := funext fun i ↦ by fin_cases i; rfl
    rw [ha]
    have hx := DFunLike.congr_fun h ![star (a 0), a 0]
    rw [zero_apply, starCupProductCochain_self_apply_star_eq_zero_iff] at hx
    exact hx
  · rintro rfl
    exact starCupProductCochain_zero_left π ε 0

omit [StarModule ℂ A] in
/-- Every `2`-coboundary in `CharacterBimodule ε.toAlgHom ℂ` vanishes at `(x, x)` whenever
`x * x = (2 * ε x) • x` (for instance `x * x = 0` with `ε x = 0`). -/
theorem coboundary_apply_self_eq_zero_of_sq_eq
    {c : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε.toAlgHom ℂ)}
    (hc : c ∈ hochschildBimoduleCoboundaries ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2)
    {x : A} (hx : x * x = (2 * ε x) • x) :
    c ![x, x] = 0 := by
  obtain ⟨ψ, rfl⟩ := (mem_hochschildBimoduleCoboundaries_succ_iff ℂ A _).1 hc
  have hψ : ψ =
      MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ) (0 : Fin 1)
        ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A
          (CharacterBimodule ε.toAlgHom ℂ) (0 : Fin 1)).symm ψ) :=
    ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).apply_symm_apply ψ).symm
  rw [hψ, hochschildBimoduleCoboundary_ofSubsingleton]
  apply CharacterBimodule.ext
  simp only [CharacterBimodule.val_add, CharacterBimodule.val_sub, CharacterBimodule.smul_eq,
    CharacterBimodule.op_smul_eq, unop_op, StarAlgHom.coe_toAlgHom, Matrix.cons_val_zero,
    Matrix.cons_val_one, CharacterBimodule.val_of, smul_eq_mul, CharacterBimodule.val_zero]
  set f := ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
    (0 : Fin 1)).symm ψ)
  have hmul : f (x * x) = (2 * ε x) • f x := by rw [hx, map_smul]
  have hval := congrArg (CharacterBimodule.val ε.toAlgHom ℂ) hmul
  rw [CharacterBimodule.val_rsmul, smul_eq_mul] at hval
  change ε x * (f x).val - (f (x * x)).val + ε x * (f x).val = 0
  rw [hval]
  ring

/-- Cohomological positivity descent: if `[η ∪⋆ η] = 0` in `H²(A, ℂ_ε)`, then `η ![x] = 0` for
every symmetric element `x⋆ = x` satisfying `x * x = (2 * ε x) • x` (in particular, every
symmetric element of `(ker ε)² = 0`). -/
theorem starCupProduct_self_apply_eq_zero_of_sq_eq
    {η : hochschildBimoduleCocycles ℂ A (HilbertRepBimodule π ε) 1}
    (h0 : starCupProduct π ε
        (hochschildBimoduleCohomology.mk ℂ A (HilbertRepBimodule π ε) 1 η)
        (hochschildBimoduleCohomology.mk ℂ A (HilbertRepBimodule π ε) 1 η) = 0)
    {x : A} (hstar : star x = x) (hx : x * x = (2 * ε x) • x) :
    η.1 ![x] = 0 := by
  rw [starCupProduct_mk_mk, hochschildBimoduleCohomology.mk_eq_zero_iff] at h0
  have hxx := coboundary_apply_self_eq_zero_of_sq_eq ε h0 hx
  nth_rw 1 [← hstar] at hxx
  rwa [starCupProductCochain_self_apply_star_eq_zero_iff] at hxx

omit [StarModule ℂ A] in
/-- Every `2`-coboundary in `CharacterBimodule ε.toAlgHom ℂ` vanishes on the commutator
`![a, b] - ![b, a]` whenever `a * b = b * a`. -/
theorem coboundary_commutator_eq_zero
    {c : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 ↦ A) (CharacterBimodule ε.toAlgHom ℂ)}
    (hc : c ∈ hochschildBimoduleCoboundaries ℂ A (CharacterBimodule ε.toAlgHom ℂ) 2)
    {a b : A} (hcomm : a * b = b * a) :
    (c ![a, b]).val - (c ![b, a]).val = 0 := by
  obtain ⟨ψ, rfl⟩ := (mem_hochschildBimoduleCoboundaries_succ_iff ℂ A _).1 hc
  have hψ : ψ =
      MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ) (0 : Fin 1)
        ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A
          (CharacterBimodule ε.toAlgHom ℂ) (0 : Fin 1)).symm ψ) :=
    ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).apply_symm_apply ψ).symm
  rw [hψ, hochschildBimoduleCoboundary_ofSubsingleton, hochschildBimoduleCoboundary_ofSubsingleton]
  simp only [CharacterBimodule.val_add, CharacterBimodule.val_sub, CharacterBimodule.smul_eq,
    CharacterBimodule.op_smul_eq, unop_op, StarAlgHom.coe_toAlgHom, Matrix.cons_val_zero,
    Matrix.cons_val_one, CharacterBimodule.val_of, smul_eq_mul]
  change (ε a * ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).symm ψ b).val -
    ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).symm ψ (a * b)).val +
    ε b * ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).symm ψ a).val) -
    (ε b * ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).symm ψ a).val -
    ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).symm ψ (b * a)).val +
    ε a * ((MultilinearMap.ofSubsingleton (RingHom.id ℂ) A (CharacterBimodule ε.toAlgHom ℂ)
      (0 : Fin 1)).symm ψ b).val) = 0
  rw [hcomm]
  ring

end Positivity

/-! ### Non-degeneracy checks -/

section Examples

/-- Commutative C⋆-algebra check: on `ℂ × ℂ` with distinct characters `ε(z₁, z₂) = z₁` and
`π(z₁, z₂) = z₂ • 1`, the `1`-cocycle `η(z₁, z₂) = z₂ - z₁` is nonzero and satisfies
`(η ∪⋆ η)((0, 1), (0, 1)) = 1 ≠ 0`. -/
example :
    let ε : ℂ × ℂ →⋆ₐ[ℂ] ℂ := StarAlgHom.fst ℂ ℂ ℂ
    let ι : ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
      { toFun z := z • (1 : ℂ →L[ℂ] ℂ)
        map_one' := one_smul ℂ (1 : ℂ →L[ℂ] ℂ)
        map_mul' z w := ContinuousLinearMap.ext fun x ↦ by
          simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, smul_eq_mul]
          ring
        map_zero' := zero_smul ℂ (1 : ℂ →L[ℂ] ℂ)
        map_add' z w := add_smul z w (1 : ℂ →L[ℂ] ℂ)
        commutes' z := rfl
        map_star' z := by rw [star_smul, star_one] }
    let π : ℂ × ℂ →⋆ₐ[ℂ] (ℂ →L[ℂ] ℂ) := ι.comp (StarAlgHom.snd ℂ ℂ ℂ)
    ∃ η : hochschildBimoduleCocycles ℂ (ℂ × ℂ) (HilbertRepBimodule π ε) 1,
      starCupProductCochain π ε η.1 η.1 ![(0, 1), (0, 1)] ≠ 0 := by
  intro ε ι π
  let f : (ℂ × ℂ) →ₗ[ℂ] HilbertRepBimodule π ε :=
    { toFun z := HilbertRepBimodule.of π ε (z.2 - z.1)
      map_add' z w := HilbertRepBimodule.ext (by simp; ring)
      map_smul' c z := HilbertRepBimodule.ext (by simp [smul_eq_mul]; ring) }
  let η : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 1 ↦ ℂ × ℂ) (HilbertRepBimodule π ε) :=
    MultilinearMap.ofSubsingleton (RingHom.id ℂ) (ℂ × ℂ) (HilbertRepBimodule π ε) (0 : Fin 1) f
  have hη : η ∈ hochschildBimoduleCocycles ℂ (ℂ × ℂ) (HilbertRepBimodule π ε) 1 := by
    rw [mem_hochschildBimoduleCocycles_one_iff]
    intro x y
    apply HilbertRepBimodule.ext
    dsimp only [η, f, π, ι, ε]
    simp only [MultilinearMap.ofSubsingleton_apply_apply, LinearMap.coe_mk, AddHom.coe_mk,
      HilbertRepBimodule.smul_eq, HilbertRepBimodule.op_smul_eq, unop_op,
      HilbertRepBimodule.val_add, HilbertRepBimodule.val_of, StarAlgHom.comp_apply,
      StarAlgHom.snd_apply, StarAlgHom.fst_apply, smul_eq_mul, Prod.fst_mul, Prod.snd_mul]
    change x.2 * y.2 - x.1 * y.1 =
      (x.2 • (1 : ℂ →L[ℂ] ℂ)) (y.2 - y.1) + y.1 * (x.2 - x.1)
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
    ring
  refine ⟨⟨η, hη⟩, fun h0 ↦ ?_⟩
  have h1 := congrArg (CharacterBimodule.val ε.toAlgHom ℂ) h0
  have hstar : star ((0 : ℂ), (1 : ℂ)) = (0, 1) := by ext <;> simp
  nth_rw 1 [← hstar] at h1
  rw [starCupProductCochain_self_apply_star] at h1
  simp only [η, MultilinearMap.ofSubsingleton_apply_apply, f, LinearMap.coe_mk, AddHom.coe_mk,
    HilbertRepBimodule.val_of, Matrix.cons_val_zero, CharacterBimodule.val_zero] at h1
  norm_num at h1

/-- Noncommutative C⋆-algebra check: on `ℂ × (H →L[ℂ] H)` with `H = EuclideanSpace ℂ (Fin 2)`,
`ε(z, T) = z`, and `π(z, T) = T`, `ℂ × (H →L[ℂ] H)` is noncommutative, the `1`-coboundary
`η = δ⁰ v` yields a nonzero cochain-level diagonal `(η ∪⋆ η)((0, 1), (0, 1)) = 1 ≠ 0`, and
its cohomology class `[η] ∪⋆ [η]` vanishes in `H²(A, ℂ_ε)`. -/
example :
    let H := EuclideanSpace ℂ (Fin 2)
    let ε : ℂ × (H →L[ℂ] H) →⋆ₐ[ℂ] ℂ := StarAlgHom.fst ℂ ℂ (H →L[ℂ] H)
    let π : ℂ × (H →L[ℂ] H) →⋆ₐ[ℂ] (H →L[ℂ] H) := StarAlgHom.snd ℂ ℂ (H →L[ℂ] H)
    (∃ a b : ℂ × (H →L[ℂ] H), a * b ≠ b * a) ∧
    ∃ η : hochschildBimoduleCocycles ℂ (ℂ × (H →L[ℂ] H)) (HilbertRepBimodule π ε) 1,
      starCupProductCochain π ε η.1 η.1 ![(0, 1), (0, 1)] ≠ 0 ∧
        starCupProduct π ε
          (hochschildBimoduleCohomology.mk ℂ (ℂ × (H →L[ℂ] H)) (HilbertRepBimodule π ε) 1 η)
          (hochschildBimoduleCohomology.mk ℂ (ℂ × (H →L[ℂ] H)) (HilbertRepBimodule π ε) 1 η) =
          0 := by
  intro H ε π
  let e0 : H := WithLp.toLp 2 ![1, 0]
  let e1 : H := WithLp.toLp 2 ![0, 1]
  let S : H →L[ℂ] H := (LinearMap.toContinuousLinearMap
    { toFun u := (u.ofLp 1) • e0
      map_add' u v := by change (u.ofLp 1 + v.ofLp 1) • e0 = _; rw [add_smul]
      map_smul' c u := by change (c * u.ofLp 1) • e0 = _; rw [smul_smul]; rfl })
  let T : H →L[ℂ] H := (LinearMap.toContinuousLinearMap
    { toFun u := (u.ofLp 0) • e1
      map_add' u v := by change (u.ofLp 0 + v.ofLp 0) • e1 = _; rw [add_smul]
      map_smul' c u := by change (c * u.ofLp 0) • e1 = _; rw [smul_smul]; rfl })
  have hnc : ((0 : ℂ), S) * ((0 : ℂ), T) ≠ ((0 : ℂ), T) * ((0 : ℂ), S) := by
    intro heq
    have hT0 : T e0 = e1 := by
      change (e0.ofLp 0) • e1 = e1
      change ((1 : ℂ) • e1) = e1
      exact one_smul ℂ e1
    have hS1 : S e1 = e0 := by
      change (e1.ofLp 1) • e0 = e0
      change ((1 : ℂ) • e0) = e0
      exact one_smul ℂ e0
    have hS0 : S e0 = 0 := by
      change (e0.ofLp 1) • e0 = 0
      change ((0 : ℂ) • e0) = 0
      exact zero_smul ℂ e0
    have hST := congrArg (fun p : ℂ × (H →L[ℂ] H) ↦ (p.2 e0).ofLp 0) heq
    simp only [Prod.snd_mul, mul_apply_eq_comp, hT0, hS1, hS0, map_zero] at hST
    change (1 : ℂ) = 0 at hST
    norm_num at hST
  let v : H := e0
  let f : (ℂ × (H →L[ℂ] H)) →ₗ[ℂ] HilbertRepBimodule π ε :=
    { toFun a := a • HilbertRepBimodule.of π ε v - op a • HilbertRepBimodule.of π ε v
      map_add' a b := by simp only [add_smul, op_add]; abel
      map_smul' c a := by simp only [RingHom.id_apply, smul_assoc, op_smul, smul_sub] }
  let η : MultilinearMap (RingHom.id ℂ)
      (fun _ : Fin 1 ↦ ℂ × (H →L[ℂ] H)) (HilbertRepBimodule π ε) :=
    MultilinearMap.ofSubsingleton (RingHom.id ℂ) (ℂ × (H →L[ℂ] H))
      (HilbertRepBimodule π ε) (0 : Fin 1) f
  have hmem : η ∈ hochschildBimoduleCoboundaries ℂ (ℂ × (H →L[ℂ] H)) (HilbertRepBimodule π ε) 1 :=
    (mem_hochschildBimoduleCoboundaries_one_iff ℂ (ℂ × (H →L[ℂ] H))
      (HilbertRepBimodule π ε)).2 ⟨HilbertRepBimodule.of π ε v, fun a ↦ rfl⟩
  have hη : η ∈ hochschildBimoduleCocycles ℂ (ℂ × (H →L[ℂ] H)) (HilbertRepBimodule π ε) 1 :=
    hochschildBimoduleCoboundaries_le_cocycles ℂ (ℂ × (H →L[ℂ] H)) (HilbertRepBimodule π ε) 1 hmem
  refine ⟨⟨((0 : ℂ), S), ((0 : ℂ), T), hnc⟩, ⟨η, hη⟩, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (CharacterBimodule.val ε.toAlgHom ℂ) h0
    have hstar : star ((0 : ℂ), (1 : H →L[ℂ] H)) = (0, 1) := by ext <;> simp
    nth_rw 1 [← hstar] at h1
    rw [starCupProductCochain_self_apply_star] at h1
    have hvnorm : ‖(η ![(0, (1 : H →L[ℂ] H))]).val‖ = 1 := by
      dsimp only [η, f, ε, π, v]
      simp only [MultilinearMap.ofSubsingleton_apply_apply, LinearMap.coe_mk, AddHom.coe_mk,
        HilbertRepBimodule.smul_eq, HilbertRepBimodule.op_smul_eq, unop_op,
        HilbertRepBimodule.val_sub, HilbertRepBimodule.val_of, StarAlgHom.snd_apply,
        StarAlgHom.fst_apply]
      rw [PiLp.norm_eq_of_L2]
      simp [e0]
    rw [hvnorm] at h1
    simp at h1
  · rw [starCupProduct_mk_mk, hochschildBimoduleCohomology.mk_eq_zero_iff]
    exact starCupProductCochain_mem_coboundaries_left π ε hmem hη

end Examples

end HochschildCohomology
