module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
public import TauCeti.Analysis.Normed.Lp.ProdLp

/-!
# Spinor Hilbert Space, Chiral Grading, and Flat Dirac Operator on the Torus

Spinor Hilbert space `SpinorHilbert = ℓ²(ℤ × ℤ, ℂ) ⊕ ℓ²(ℤ × ℤ, ℂ)`, block-diagonal and
off-diagonal bounded operators, chiral grading `spinorGrading`, and the unbounded flat spinor Dirac
operator `flatDirac` on its first-order Sobolev domain for the smooth noncommutative two-torus.
We establish self-adjointness, the explicit diagonal formula for `(I + D_θ²)⁻¹`, and compact
resolvent for `flatDirac`. All results in this module are established under standard Lean axioms.

## Main declarations

* `TauCeti.SmoothNoncommutativeTorus.SpinorHilbert`,
  `TauCeti.SmoothNoncommutativeTorus.spinor_ext`,
  `TauCeti.SmoothNoncommutativeTorus.spinorDiagCLM`,
  `TauCeti.SmoothNoncommutativeTorus.spinorDiagStarAlgHom`,
  `TauCeti.SmoothNoncommutativeTorus.spinorOffDiagCLM`,
  `TauCeti.SmoothNoncommutativeTorus.norm_spinorOffDiagCLM`,
  `TauCeti.SmoothNoncommutativeTorus.spinorGrading`
* `TauCeti.SmoothNoncommutativeTorus.flatDirac`,
  `TauCeti.SmoothNoncommutativeTorus.mem_flatDirac_domain_iff`,
  `TauCeti.SmoothNoncommutativeTorus.mem_flatDirac_domain_iff_memℓp`,
  `TauCeti.SmoothNoncommutativeTorus.isSelfAdjoint_flatDirac`,
  `TauCeti.SmoothNoncommutativeTorus.invOneAddLaplacianSeq`,
  `TauCeti.SmoothNoncommutativeTorus.invOneAddSq_flatDirac`,
  `TauCeti.SmoothNoncommutativeTorus.hasCompactResolvent_flatDirac`
-/

public section
noncomputable section

open Complex Filter
open scoped ENNReal NNReal Topology InnerProductSpace ComplexStarModule lp

namespace TauCeti.SmoothNoncommutativeTorus

/-! ### Part 1: Spinor Hilbert space, block operators, and chiral grading -/

/-- The spinor Hilbert space `H_θ = ℓ²(ℤ × ℤ, ℂ) ⊕ ℓ²(ℤ × ℤ, ℂ)` equipped with the `L²` product
inner product. -/
abbrev SpinorHilbert : Type := WithLp 2 (ℓ^2(ℤ × ℤ, ℂ) × ℓ^2(ℤ × ℤ, ℂ))

/-- Extensionality for spinor Hilbert vectors by chiral components. -/
theorem spinor_ext {ξ η : SpinorHilbert} (h₁ : ξ.fst = η.fst) (h₂ : ξ.snd = η.snd) :
    ξ = η := (WithLp.ext_iff 2).mpr (Prod.ext h₁ h₂)

/-- Block-diagonal continuous linear operator `T ⊕ T` on `SpinorHilbert`. -/
def spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) : SpinorHilbert →L[ℂ] SpinorHilbert :=
  T.withLpProdMap 2 T

/-- Definitional expansion of `spinorDiagCLM T` as `T.withLpProdMap 2 T`. -/
theorem spinorDiagCLM_def (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM T = T.withLpProdMap 2 T := by rw [spinorDiagCLM]

/-- Action of `spinorDiagCLM T` on a spinor vector `ξ`. -/
@[simp, grind =] theorem spinorDiagCLM_apply (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    (ξ : SpinorHilbert) : spinorDiagCLM T ξ = WithLp.toLp 2 (T ξ.fst, T ξ.snd) :=
  T.withLpProdMap_apply T ξ

/-- First chiral component of `spinorDiagCLM T ξ`. -/
@[grind =] theorem spinorDiagCLM_fst (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    (ξ : SpinorHilbert) : (spinorDiagCLM T ξ).fst = T ξ.fst := by
  rw [spinorDiagCLM_apply, WithLp.toLp_fst]

/-- Second chiral component of `spinorDiagCLM T ξ`. -/
@[grind =] theorem spinorDiagCLM_snd (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    (ξ : SpinorHilbert) : (spinorDiagCLM T ξ).snd = T ξ.snd := by
  rw [spinorDiagCLM_apply, WithLp.toLp_snd]

/-- Exact operator-norm identity `‖spinorDiagCLM T‖ = ‖T‖`. -/
@[simp] theorem norm_spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    ‖spinorDiagCLM T‖ = ‖T‖ := by simp [spinorDiagCLM_def]

/-- `spinorDiagCLM` maps `0` to `0`. -/
@[simp] theorem spinorDiagCLM_zero : spinorDiagCLM (0 : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) = 0 :=
  ContinuousLinearMap.withLpProdMap_zero

/-- `spinorDiagCLM` maps `1` to `1`. -/
@[simp] theorem spinorDiagCLM_one : spinorDiagCLM (1 : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) = 1 := by
  ext ξ; exact spinor_ext (by simp) (by simp)

/-- `spinorDiagCLM` sends `ContinuousLinearMap.id` to `ContinuousLinearMap.id`. -/
@[simp] theorem spinorDiagCLM_id :
    spinorDiagCLM (ContinuousLinearMap.id ℂ ℓ^2(ℤ × ℤ, ℂ)) = .id ℂ SpinorHilbert :=
  spinorDiagCLM_one

/-- `spinorDiagCLM` preserves operator addition. -/
@[simp] theorem spinorDiagCLM_add (S T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM (S + T) = spinorDiagCLM S + spinorDiagCLM T := S.withLpProdMap_add T S T

/-- `spinorDiagCLM` preserves operator subtraction. -/
@[simp] theorem spinorDiagCLM_sub (S T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM (S - T) = spinorDiagCLM S - spinorDiagCLM T := S.withLpProdMap_sub T S T

/-- `spinorDiagCLM` preserves operator negation. -/
@[simp] theorem spinorDiagCLM_neg (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM (-T) = -spinorDiagCLM T := T.withLpProdMap_neg T

/-- `spinorDiagCLM` preserves `ℂ`-scalar multiplication. -/
@[simp] theorem spinorDiagCLM_smul (c : ℂ) (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM (c • T) = c • spinorDiagCLM T := by ext ξ; exact spinor_ext (by simp) (by simp)

/-- `spinorDiagCLM` preserves operator multiplication. -/
@[simp] theorem spinorDiagCLM_mul (S T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM (S * T) = spinorDiagCLM S * spinorDiagCLM T := by
  ext ξ; exact spinor_ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp])

/-- `spinorDiagCLM` preserves continuous linear map composition. -/
@[simp] theorem spinorDiagCLM_comp (S T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM (S ∘L T) = spinorDiagCLM S ∘L spinorDiagCLM T := spinorDiagCLM_mul S T

/-- `spinorDiagCLM` commutes with operator adjoint `star`. -/
@[simp] theorem spinorDiagCLM_star (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagCLM (star T) = star (spinorDiagCLM T) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd,
    spinorDiagCLM_fst, spinorDiagCLM_snd, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd,
    spinorDiagCLM_fst, spinorDiagCLM_snd]

/-- Bundled unital `⋆`-algebra homomorphism `T ↦ T ⊕ T` into `SpinorHilbert →L[ℂ] SpinorHilbert`. -/
def spinorDiagStarAlgHom :
    (ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) →⋆ₐ[ℂ] (SpinorHilbert →L[ℂ] SpinorHilbert) where
  toFun := spinorDiagCLM
  map_one' := spinorDiagCLM_one
  map_mul' := spinorDiagCLM_mul
  map_zero' := spinorDiagCLM_zero
  map_add' := spinorDiagCLM_add
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, spinorDiagCLM_smul,
      spinorDiagCLM_one]
  map_star' := spinorDiagCLM_star

/-- Underlying function of `spinorDiagStarAlgHom` is `spinorDiagCLM`. -/
theorem spinorDiagStarAlgHom_def :
    (spinorDiagStarAlgHom : (ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) →
      (SpinorHilbert →L[ℂ] SpinorHilbert)) = spinorDiagCLM := by
  ext T; rw [spinorDiagStarAlgHom]; rfl

/-- Evaluation of `spinorDiagStarAlgHom` at an operator `T`. -/
@[simp, grind =] theorem spinorDiagStarAlgHom_apply (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorDiagStarAlgHom T = spinorDiagCLM T := by rw [spinorDiagStarAlgHom]; rfl

/-- Off-diagonal block continuous linear operator `(ξ₊, ξ₋) ↦ (A ξ₋, B ξ₊)` on `SpinorHilbert`. -/
def spinorOffDiagCLM (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    SpinorHilbert →L[ℂ] SpinorHilbert :=
  (A.withLpProdMap 2 B) ∘L
    (LinearIsometryEquiv.withLpProdComm 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ) :
      SpinorHilbert →L[ℂ] SpinorHilbert)

/-- Definitional factorization of `spinorOffDiagCLM A B` via `withLpProdMap` and
`withLpProdComm`. -/
theorem spinorOffDiagCLM_def (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorOffDiagCLM A B = (A.withLpProdMap 2 B) ∘L
      (LinearIsometryEquiv.withLpProdComm 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ) :
        SpinorHilbert →L[ℂ] SpinorHilbert) := by rw [spinorOffDiagCLM]

/-- Action of `spinorOffDiagCLM A B` on a spinor vector `ξ`. -/
@[simp, grind =] theorem spinorOffDiagCLM_apply (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    (ξ : SpinorHilbert) : spinorOffDiagCLM A B ξ = WithLp.toLp 2 (A ξ.snd, B ξ.fst) := by
  simp [spinorOffDiagCLM_def]

/-- First chiral component of `spinorOffDiagCLM A B ξ`. -/
@[grind =] theorem spinorOffDiagCLM_fst (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    (ξ : SpinorHilbert) : (spinorOffDiagCLM A B ξ).fst = A ξ.snd := by
  rw [spinorOffDiagCLM_apply, WithLp.toLp_fst]

/-- Second chiral component of `spinorOffDiagCLM A B ξ`. -/
@[grind =] theorem spinorOffDiagCLM_snd (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ))
    (ξ : SpinorHilbert) : (spinorOffDiagCLM A B ξ).snd = B ξ.fst := by
  rw [spinorOffDiagCLM_apply, WithLp.toLp_snd]

/-- Exact operator-norm identity `‖spinorOffDiagCLM A B‖ = max ‖A‖ ‖B‖`. -/
@[simp] theorem norm_spinorOffDiagCLM (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    ‖spinorOffDiagCLM A B‖ = max ‖A‖ ‖B‖ := by
  rw [spinorOffDiagCLM_def,
    (A.withLpProdMap 2 B).opNorm_comp_linearIsometryEquiv
      (LinearIsometryEquiv.withLpProdComm 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)),
    ContinuousLinearMap.norm_withLpProdMap]

/-- `spinorOffDiagCLM 0 0` is the zero operator on `SpinorHilbert`. -/
@[simp] theorem spinorOffDiagCLM_zero :
    spinorOffDiagCLM (0 : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) 0 = 0 := by
  ext ξ; exact spinor_ext (by simp) (by simp)

/-- `spinorOffDiagCLM` is jointly additive in its two operator arguments. -/
@[simp] theorem spinorOffDiagCLM_add (A₁ A₂ B₁ B₂ : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorOffDiagCLM (A₁ + A₂) (B₁ + B₂) = spinorOffDiagCLM A₁ B₁ + spinorOffDiagCLM A₂ B₂ := by
  ext ξ; exact spinor_ext (by simp) (by simp)

/-- `spinorOffDiagCLM` preserves subtraction in both operator arguments. -/
@[simp] theorem spinorOffDiagCLM_sub (A₁ A₂ B₁ B₂ : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorOffDiagCLM (A₁ - A₂) (B₁ - B₂) = spinorOffDiagCLM A₁ B₁ - spinorOffDiagCLM A₂ B₂ := by
  ext ξ; exact spinor_ext (by simp) (by simp)

/-- `spinorOffDiagCLM` preserves simultaneous negation of both operator arguments. -/
@[simp] theorem spinorOffDiagCLM_neg (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorOffDiagCLM (-A) (-B) = -spinorOffDiagCLM A B := by
  ext ξ; exact spinor_ext (by simp) (by simp)

/-- `spinorOffDiagCLM` preserves simultaneous `ℂ`-scalar multiplication of both arguments. -/
@[simp] theorem spinorOffDiagCLM_smul (c : ℂ) (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorOffDiagCLM (c • A) (c • B) = c • spinorOffDiagCLM A B := by
  ext ξ; exact spinor_ext (by simp) (by simp)

/-- The adjoint `star` of `spinorOffDiagCLM A B` is `spinorOffDiagCLM (star B) (star A)`. -/
@[simp] theorem star_spinorOffDiagCLM (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    star (spinorOffDiagCLM A B) = spinorOffDiagCLM (star B) (star A) := by
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, spinorOffDiagCLM_fst, spinorOffDiagCLM_snd,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  exact add_comm _ _

/-- Chiral grading operator `γ_θ(ξ₊, ξ₋) = (ξ₊, -ξ₋)` on `SpinorHilbert`. -/
def spinorGrading : SpinorHilbert →L[ℂ] SpinorHilbert :=
  (ContinuousLinearMap.id ℂ ℓ^2(ℤ × ℤ, ℂ)).withLpProdMap 2
    (-ContinuousLinearMap.id ℂ ℓ^2(ℤ × ℤ, ℂ))

/-- Definitional expansion of `spinorGrading` as `id.withLpProdMap 2 (-id)`. -/
theorem spinorGrading_def :
    spinorGrading = (ContinuousLinearMap.id ℂ ℓ^2(ℤ × ℤ, ℂ)).withLpProdMap 2
      (-ContinuousLinearMap.id ℂ ℓ^2(ℤ × ℤ, ℂ)) := by rw [spinorGrading]

/-- Action of `spinorGrading` on a spinor vector `ξ`. -/
@[simp, grind =] theorem spinorGrading_apply (ξ : SpinorHilbert) :
    spinorGrading ξ = WithLp.toLp 2 (ξ.fst, -ξ.snd) := by simp [spinorGrading_def]

/-- First chiral component of `spinorGrading ξ`. -/
@[grind =] theorem spinorGrading_fst (ξ : SpinorHilbert) :
    (spinorGrading ξ).fst = ξ.fst := by rw [spinorGrading_apply, WithLp.toLp_fst]

/-- Second chiral component of `spinorGrading ξ`. -/
@[grind =] theorem spinorGrading_snd (ξ : SpinorHilbert) :
    (spinorGrading ξ).snd = -ξ.snd := by rw [spinorGrading_apply, WithLp.toLp_snd]

/-- The chiral grading `spinorGrading` is self-adjoint on `SpinorHilbert`. -/
theorem isSelfAdjoint_spinorGrading : IsSelfAdjoint spinorGrading := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun ξ ↦ ext_inner_left ℂ fun η ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp [WithLp.ofLp_fst, WithLp.ofLp_snd]

/-- The chiral grading `spinorGrading` is an involution: `spinorGrading * spinorGrading = 1`. -/
@[simp] theorem spinorGrading_mul_spinorGrading : spinorGrading * spinorGrading = 1 := by
  ext ξ; exact spinor_ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp])

/-- The chiral grading commutes with every block-diagonal operator `spinorDiagCLM T`. -/
theorem commute_spinorGrading_spinorDiagCLM (T : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    Commute spinorGrading (spinorDiagCLM T) := by
  ext ξ; exact spinor_ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp])

/-- The chiral grading anticommutes with every off-diagonal block operator. -/
theorem spinorGrading_mul_spinorOffDiagCLM (A B : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)) :
    spinorGrading * spinorOffDiagCLM A B = -(spinorOffDiagCLM A B * spinorGrading) := by
  ext ξ; exact spinor_ext (by simp [mul_apply_eq_comp]) (by simp [mul_apply_eq_comp])

/-! ### Part 2: Flat spinor Dirac operator, self-adjointness, and compact resolvent -/

private def chiralSymbolPos (x : ℤ × ℤ) : ℂ := 2 * Real.pi * ((x.1 : ℂ) + I * x.2)

private def chiralSymbolNeg (x : ℤ × ℤ) : ℂ := 2 * Real.pi * ((x.1 : ℂ) - I * x.2)

private lemma star_chiralSymbolPos (x : ℤ × ℤ) : star (chiralSymbolPos x) = chiralSymbolNeg x := by
  simp only [chiralSymbolPos, chiralSymbolNeg, Complex.star_def, map_mul, map_add,
    Complex.conj_ofReal, map_ofNat, map_intCast, Complex.conj_I, neg_mul, sub_eq_add_neg]

private lemma star_chiralSymbolNeg (x : ℤ × ℤ) : star (chiralSymbolNeg x) = chiralSymbolPos x := by
  rw [← star_chiralSymbolPos, star_star]

private lemma chiralSymbolNeg_mul_chiralSymbolPos (x : ℤ × ℤ) :
    chiralSymbolNeg x * chiralSymbolPos x =
      ((4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) : ℝ) : ℂ) := by
  simp only [chiralSymbolNeg, chiralSymbolPos]; push_cast
  calc (2 * (Real.pi : ℂ) * ((x.1 : ℂ) - I * x.2)) * (2 * Real.pi * ((x.1 : ℂ) + I * x.2))
      = 4 * (Real.pi : ℂ) ^ 2 * ((x.1 : ℂ) ^ 2 - I ^ 2 * (x.2 : ℂ) ^ 2) := by ring
    _ = 4 * (Real.pi : ℂ) ^ 2 * ((x.1 : ℂ) ^ 2 + (x.2 : ℂ) ^ 2) := by rw [I_sq]; ring

private lemma norm_sq_chiralSymbolPos (x : ℤ × ℤ) :
    ‖chiralSymbolPos x‖ ^ 2 = 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) := by
  have h := congrArg Complex.re (chiralSymbolNeg_mul_chiralSymbolPos x)
  rw [← star_chiralSymbolPos, Complex.star_def, Complex.conj_mul', Complex.ofReal_re] at h
  exact_mod_cast h

private lemma norm_sq_chiralSymbolNeg (x : ℤ × ℤ) :
    ‖chiralSymbolNeg x‖ ^ 2 = 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) := by
  rw [← star_chiralSymbolPos, norm_star, norm_sq_chiralSymbolPos]

private lemma summable_sobolev_iff_memℓp (ξ : SpinorHilbert) :
    (Summable fun x : ℤ × ℤ ↦ ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (‖ξ.fst x‖ ^ 2 + ‖ξ.snd x‖ ^ 2)) ↔
      Memℓp (fun x : ℤ × ℤ ↦ (2 * Real.pi * ((x.1 : ℂ) - I * x.2)) * ξ.snd x) 2 ∧
        Memℓp (fun x : ℤ × ℤ ↦ (2 * Real.pi * ((x.1 : ℂ) + I * x.2)) * ξ.fst x) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by simp
  rw [memℓp_gen_iff hpos, memℓp_gen_iff hpos]
  have hn1 (x : ℤ × ℤ) : ‖(2 * Real.pi * ((x.1 : ℂ) - I * x.2)) * ξ.snd x‖ ^ (2 : ℝ≥0∞).toReal =
      4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * ‖ξ.snd x‖ ^ 2 := by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    change ‖chiralSymbolNeg x‖ ^ 2 * ‖ξ.snd x‖ ^ 2 = _; rw [norm_sq_chiralSymbolNeg]
  have hn2 (x : ℤ × ℤ) : ‖(2 * Real.pi * ((x.1 : ℂ) + I * x.2)) * ξ.fst x‖ ^ (2 : ℝ≥0∞).toReal =
      4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * ‖ξ.fst x‖ ^ 2 := by
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow]
    change ‖chiralSymbolPos x‖ ^ 2 * ‖ξ.fst x‖ ^ 2 = _; rw [norm_sq_chiralSymbolPos]
  simp_rw [hn1, hn2]
  have h4pi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  refine ⟨fun hs ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hs' := hs.mul_left (4 * Real.pi ^ 2)
    refine ⟨hs'.of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_,
      hs'.of_nonneg_of_le (fun _ ↦ by positivity) fun x ↦ ?_⟩
    · nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2))
        (sq_nonneg ‖ξ.fst x‖)]
    · nlinarith [mul_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2))
        (sq_nonneg ‖ξ.snd x‖)]
  · refine ((h₁.add h₂).mul_left (4 * Real.pi ^ 2)⁻¹).congr fun x ↦ ?_
    change (4 * Real.pi ^ 2)⁻¹ * (4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) *
        ‖ξ.snd x‖ ^ 2 + 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * ‖ξ.fst x‖ ^ 2) =
      ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (‖ξ.fst x‖ ^ 2 + ‖ξ.snd x‖ ^ 2)
    field_simp [h4pi.ne']; ring

private def flatDiracSubmodule : Submodule ℂ SpinorHilbert where
  carrier := {ξ : SpinorHilbert | Summable fun x : ℤ × ℤ ↦
    ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (‖ξ.fst x‖ ^ 2 + ‖ξ.snd x‖ ^ 2)}
  zero_mem' := by rw [Set.mem_ofPred_eq]; simp
  add_mem' {ξ η} hξ hη := by
    rw [Set.mem_ofPred_eq, summable_sobolev_iff_memℓp] at hξ hη ⊢
    exact ⟨by convert hξ.1.add hη.1 using 1; ext x; simp [mul_add],
      by convert hξ.2.add hη.2 using 1; ext x; simp [mul_add]⟩
  smul_mem' c ξ hξ := by
    rw [Set.mem_ofPred_eq, summable_sobolev_iff_memℓp] at hξ ⊢
    exact ⟨by convert hξ.1.const_smul c using 1; ext x; simp [mul_left_comm],
      by convert hξ.2.const_smul c using 1; ext x; simp [mul_left_comm]⟩

private def flatDiracRaw (ξ : flatDiracSubmodule) : SpinorHilbert :=
  WithLp.toLp 2
    (⟨fun x : ℤ × ℤ ↦ 2 * Real.pi * ((x.1 : ℂ) - I * x.2) * (ξ : SpinorHilbert).snd x,
        ((summable_sobolev_iff_memℓp ξ.1).mp ξ.2).1⟩,
     ⟨fun x : ℤ × ℤ ↦ 2 * Real.pi * ((x.1 : ℂ) + I * x.2) * (ξ : SpinorHilbert).fst x,
        ((summable_sobolev_iff_memℓp ξ.1).mp ξ.2).2⟩)

private lemma flatDiracRaw_fst (ξ : flatDiracSubmodule) (x : ℤ × ℤ) :
    (flatDiracRaw ξ).fst x = 2 * Real.pi * ((x.1 : ℂ) - I * x.2) * (ξ : SpinorHilbert).snd x := rfl

private lemma flatDiracRaw_snd (ξ : flatDiracSubmodule) (x : ℤ × ℤ) :
    (flatDiracRaw ξ).snd x = 2 * Real.pi * ((x.1 : ℂ) + I * x.2) * (ξ : SpinorHilbert).fst x := rfl

private def flatDiracLinearMap : flatDiracSubmodule →ₗ[ℂ] SpinorHilbert where
  toFun := flatDiracRaw
  map_add' ξ η := spinor_ext
    (by ext x; rw [WithLp.add_fst, lp.coeFn_add, Pi.add_apply, flatDiracRaw_fst, flatDiracRaw_fst,
          flatDiracRaw_fst, Submodule.coe_add, WithLp.add_snd, lp.coeFn_add, Pi.add_apply, mul_add])
    (by ext x; rw [WithLp.add_snd, lp.coeFn_add, Pi.add_apply, flatDiracRaw_snd, flatDiracRaw_snd,
          flatDiracRaw_snd, Submodule.coe_add, WithLp.add_fst, lp.coeFn_add, Pi.add_apply, mul_add])
  map_smul' c ξ := spinor_ext
    (by ext x; rw [RingHom.id_apply, WithLp.smul_fst, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          flatDiracRaw_fst, flatDiracRaw_fst, SetLike.val_smul, WithLp.smul_snd, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, mul_left_comm])
    (by ext x; rw [RingHom.id_apply, WithLp.smul_snd, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          flatDiracRaw_snd, flatDiracRaw_snd, SetLike.val_smul, WithLp.smul_fst, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, mul_left_comm])

/-- The flat spinor Dirac operator `D_θ` on `SpinorHilbert` with first-order Sobolev domain
`{ξ | Summable fun x ↦ (x₁² + x₂²)(‖ξ.fst x‖² + ‖ξ.snd x‖²)}` and Fourier action
`D_θ(ξ₊, ξ₋)_x = 2π ((x₁ - i x₂) ξ_{-,x}, (x₁ + i x₂) ξ_{+,x})`. -/
def flatDirac : SpinorHilbert →ₗ.[ℂ] SpinorHilbert where
  domain := flatDiracSubmodule
  toFun := flatDiracLinearMap

/-- Underlying set characterization of the Sobolev domain `flatDirac.domain`. -/
theorem flatDirac_domain :
    (flatDirac.domain : Set SpinorHilbert) =
      {ξ : SpinorHilbert | Summable fun x : ℤ × ℤ ↦
        ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (‖ξ.fst x‖ ^ 2 + ‖ξ.snd x‖ ^ 2)} := by
  dsimp [flatDirac, flatDiracSubmodule]

/-- Membership criterion for `flatDirac.domain` via first-order Sobolev summability on
`ℤ × ℤ`. -/
@[simp, grind =] theorem mem_flatDirac_domain_iff {ξ : SpinorHilbert} :
    ξ ∈ flatDirac.domain ↔ Summable fun x : ℤ × ℤ ↦
      ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2) * (‖ξ.fst x‖ ^ 2 + ‖ξ.snd x‖ ^ 2) := by
  rw [← SetLike.mem_coe, flatDirac_domain, Set.mem_ofPred_eq]

/-- Equivalence between `ξ ∈ flatDirac.domain` and `Memℓp` of the two chiral Fourier-multiplied
components. -/
theorem mem_flatDirac_domain_iff_memℓp {ξ : SpinorHilbert} :
    ξ ∈ flatDirac.domain ↔
      Memℓp (fun x : ℤ × ℤ ↦ (2 * Real.pi * ((x.1 : ℂ) - I * x.2)) * ξ.snd x) 2 ∧
        Memℓp (fun x : ℤ × ℤ ↦ (2 * Real.pi * ((x.1 : ℂ) + I * x.2)) * ξ.fst x) 2 :=
  mem_flatDirac_domain_iff.trans (summable_sobolev_iff_memℓp ξ)

/-- First chiral Fourier component of `flatDirac ξ` at `x ∈ ℤ × ℤ`. -/
@[simp, grind =] theorem flatDirac_apply_fst (ξ : flatDirac.domain) (x : ℤ × ℤ) :
    (flatDirac ξ).fst x = 2 * Real.pi * ((x.1 : ℂ) - I * x.2) * (ξ : SpinorHilbert).snd x := by
  change (flatDiracLinearMap ξ).fst x = _; exact flatDiracRaw_fst ξ x

/-- Second chiral Fourier component of `flatDirac ξ` at `x ∈ ℤ × ℤ`. -/
@[simp, grind =] theorem flatDirac_apply_snd (ξ : flatDirac.domain) (x : ℤ × ℤ) :
    (flatDirac ξ).snd x = 2 * Real.pi * ((x.1 : ℂ) + I * x.2) * (ξ : SpinorHilbert).fst x := by
  change (flatDiracLinearMap ξ).snd x = _; exact flatDiracRaw_snd ξ x

/-- The chiral grading `spinorGrading` preserves `flatDirac.domain`. -/
theorem grading_mem_flatDirac_domain (ξ : flatDirac.domain) :
    spinorGrading (ξ : SpinorHilbert) ∈ flatDirac.domain := by
  rw [mem_flatDirac_domain_iff]
  refine (mem_flatDirac_domain_iff.mp ξ.2).congr fun x ↦ ?_
  dsimp only; rw [spinorGrading_fst, spinorGrading_snd, lp.coeFn_neg, Pi.neg_apply, norm_neg]

/-- `flatDirac` anticommutes with `spinorGrading` on `flatDirac.domain`. -/
theorem flatDirac_spinorGrading (ξ : flatDirac.domain) :
    flatDirac ⟨spinorGrading (ξ : SpinorHilbert), grading_mem_flatDirac_domain ξ⟩ =
      -spinorGrading (flatDirac ξ) :=
  spinor_ext (by ext x; simp) (by ext x; simp)

private def laplacianDenom (x : ℤ × ℤ) : ℝ :=
  1 + 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2)

private lemma laplacianDenom_pos (x : ℤ × ℤ) : 0 < laplacianDenom x := by
  dsimp [laplacianDenom]; positivity

private lemma one_le_laplacianDenom (x : ℤ × ℤ) : 1 ≤ laplacianDenom x := by
  dsimp [laplacianDenom]; exact le_add_of_nonneg_right (by positivity)

/-- Bounded sequence `(1 + 4π² (x₁² + x₂²))⁻¹` on `ℤ × ℤ` giving the eigenvalues of
`(I + D_θ²)⁻¹`. -/
def invOneAddLaplacianSeq : ℓ^∞(ℤ × ℤ, ℂ) :=
  ⟨fun x : ℤ × ℤ ↦ (((laplacianDenom x)⁻¹ : ℝ) : ℂ),
    memℓp_infty ⟨1, by
      rintro _ ⟨x, rfl⟩; dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (laplacianDenom_pos x).le)]
      exact inv_le_one_of_one_le₀ (one_le_laplacianDenom x)⟩⟩

/-- Evaluation of `invOneAddLaplacianSeq` at `x ∈ ℤ × ℤ`. -/
@[simp, grind =] theorem invOneAddLaplacianSeq_apply (x : ℤ × ℤ) :
    invOneAddLaplacianSeq x = ((1 + 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2))⁻¹ : ℂ) := by
  dsimp [invOneAddLaplacianSeq, laplacianDenom]; push_cast; rfl

private lemma invOneAddLaplacianSeq_eq_ofReal_inv (x : ℤ × ℤ) :
    invOneAddLaplacianSeq x = (((laplacianDenom x)⁻¹ : ℝ) : ℂ) := by dsimp [invOneAddLaplacianSeq]

/-- Explicit norm of the `(x₁, x₂)`-entry of `invOneAddLaplacianSeq`. -/
theorem norm_invOneAddLaplacianSeq_apply (x : ℤ × ℤ) :
    ‖invOneAddLaplacianSeq x‖ = (1 + 4 * Real.pi ^ 2 * ((x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2))⁻¹ := by
  rw [invOneAddLaplacianSeq_eq_ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (laplacianDenom_pos x).le)]
  rfl

private lemma norm_invOneAddLaplacianSeq_eq_inv_denom (x : ℤ × ℤ) :
    ‖invOneAddLaplacianSeq x‖ = (laplacianDenom x)⁻¹ :=
  norm_invOneAddLaplacianSeq_apply x

private lemma norm_chiralSymbol_mul_invOneAddLaplacianSeq_le (x : ℤ × ℤ) :
    ‖chiralSymbolPos x * invOneAddLaplacianSeq x‖ ≤ 1 ∧
      ‖chiralSymbolNeg x * invOneAddLaplacianSeq x‖ ≤ 1 := by
  have h1 : ‖chiralSymbolPos x * invOneAddLaplacianSeq x‖ ≤ 1 := by
    rw [norm_mul, norm_invOneAddLaplacianSeq_eq_inv_denom, ← div_eq_mul_inv,
      div_le_one (laplacianDenom_pos x)]
    have := norm_sq_chiralSymbolPos x; dsimp [laplacianDenom]
    nlinarith [norm_nonneg (chiralSymbolPos x), sq_nonneg (‖chiralSymbolPos x‖ - 1)]
  exact ⟨h1, by rwa [← star_chiralSymbolPos, norm_mul, norm_star, ← norm_mul]⟩

private def chiralResolventOffDiag (z : ℂ) : SpinorHilbert →L[ℂ] SpinorHilbert :=
  spinorDiagCLM (z • lp.diagonalCLM invOneAddLaplacianSeq) +
    spinorOffDiagCLM
      (lp.diagonalCLM ⟨fun x ↦ chiralSymbolNeg x * invOneAddLaplacianSeq x, memℓp_infty ⟨1, by
        rintro _ ⟨x, rfl⟩; exact (norm_chiralSymbol_mul_invOneAddLaplacianSeq_le x).2⟩⟩)
      (lp.diagonalCLM ⟨fun x ↦ chiralSymbolPos x * invOneAddLaplacianSeq x, memℓp_infty ⟨1, by
        rintro _ ⟨x, rfl⟩; exact (norm_chiralSymbol_mul_invOneAddLaplacianSeq_le x).1⟩⟩)

private lemma chiralResolventOffDiag_fst (z : ℂ) (η : SpinorHilbert) (x : ℤ × ℤ) :
    (chiralResolventOffDiag z η).fst x =
      invOneAddLaplacianSeq x * (z * η.fst x + chiralSymbolNeg x * η.snd x) := by
  simp only [chiralResolventOffDiag, _root_.add_apply, WithLp.add_fst, lp.coeFn_add, Pi.add_apply,
    spinorDiagCLM_fst, _root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.diagonalCLM_apply, spinorOffDiagCLM_fst]; ring

private lemma chiralResolventOffDiag_snd (z : ℂ) (η : SpinorHilbert) (x : ℤ × ℤ) :
    (chiralResolventOffDiag z η).snd x =
      invOneAddLaplacianSeq x * (z * η.snd x + chiralSymbolPos x * η.fst x) := by
  simp only [chiralResolventOffDiag, _root_.add_apply, WithLp.add_snd, lp.coeFn_add, Pi.add_apply,
    spinorDiagCLM_snd, _root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.diagonalCLM_apply, spinorOffDiagCLM_snd]; ring

private lemma invOneAddLaplacianSeq_mul_one_add (x : ℤ × ℤ) :
    invOneAddLaplacianSeq x * (1 + chiralSymbolNeg x * chiralSymbolPos x) = 1 := by
  rw [chiralSymbolNeg_mul_chiralSymbolPos, invOneAddLaplacianSeq_eq_ofReal_inv, Complex.ofReal_inv]
  have hne : ((laplacianDenom x : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (laplacianDenom_pos x).ne'
  dsimp [laplacianDenom] at hne ⊢; push_cast at hne ⊢; exact inv_mul_cancel₀ hne

private lemma resolvent_quad_cancel {z d c₁ c₂ u v : ℂ} (hz : z ^ 2 = -1)
    (hd : d * (1 + c₁ * c₂) = 1) :
    z * (-d * (z * u + c₁ * v)) - c₁ * (-d * (z * v + c₂ * u)) = u ∧
      -d * (z * (z * u - c₁ * v) + c₁ * (z * v - c₂ * u)) = u :=
  ⟨by calc z * (-d * (z * u + c₁ * v)) - c₁ * (-d * (z * v + c₂ * u))
        = d * (-z ^ 2 + c₁ * c₂) * u := by ring
      _ = d * (1 + c₁ * c₂) * u := by rw [hz]; ring
      _ = u := by rw [hd, one_mul],
   by calc -d * (z * (z * u - c₁ * v) + c₁ * (z * v - c₂ * u))
        = d * (-z ^ 2 + c₁ * c₂) * u := by ring
      _ = d * (1 + c₁ * c₂) * u := by rw [hz]; ring
      _ = u := by rw [hd, one_mul]⟩

private lemma isResolventAt_flatDirac_of_sq_eq_neg_one {z : ℂ} (hz : z ^ 2 = -1) :
    flatDirac.IsResolventAt z (-chiralResolventOffDiag z) := by
  set R := -chiralResolventOffDiag z
  have hval_fst (η : SpinorHilbert) (x : ℤ × ℤ) :
      (R η).fst x = -invOneAddLaplacianSeq x * (z * η.fst x + chiralSymbolNeg x * η.snd x) := by
    simp only [R, _root_.neg_apply, WithLp.neg_fst, lp.coeFn_neg, Pi.neg_apply,
      chiralResolventOffDiag_fst]; ring
  have hval_snd (η : SpinorHilbert) (x : ℤ × ℤ) :
      (R η).snd x = -invOneAddLaplacianSeq x * (z * η.snd x + chiralSymbolPos x * η.fst x) := by
    simp only [R, _root_.neg_apply, WithLp.neg_snd, lp.coeFn_neg, Pi.neg_apply,
      chiralResolventOffDiag_snd]; ring
  have hlap1 := invOneAddLaplacianSeq_mul_one_add
  have hlap2 (x : ℤ × ℤ) :
      invOneAddLaplacianSeq x * (1 + chiralSymbolPos x * chiralSymbolNeg x) = 1 := by
    rw [mul_comm (chiralSymbolPos x)]; exact hlap1 x
  have hright_fst (η : SpinorHilbert) (x : ℤ × ℤ) :
      z * (R η).fst x - chiralSymbolNeg x * (R η).snd x = η.fst x := by
    rw [hval_fst, hval_snd]; exact (resolvent_quad_cancel hz (hlap1 x)).1
  have hright_snd (η : SpinorHilbert) (x : ℤ × ℤ) :
      z * (R η).snd x - chiralSymbolPos x * (R η).fst x = η.snd x := by
    rw [hval_fst, hval_snd]; exact (resolvent_quad_cancel hz (hlap2 x)).1
  have hmem (η : SpinorHilbert) : R η ∈ flatDirac.domain := by
    rw [mem_flatDirac_domain_iff_memℓp]
    refine ⟨?_, ?_⟩
    · have heq : (fun x : ℤ × ℤ ↦ (2 * Real.pi * ((x.1 : ℂ) - I * x.2)) * (R η).snd x) =
          fun x ↦ z * (R η).fst x - η.fst x := by
        ext x; change chiralSymbolNeg x * (R η).snd x = _; linear_combination -hright_fst η x
      rw [heq]; exact ((lp.memℓp ((R η).fst)).const_smul z).sub (lp.memℓp η.fst)
    · have heq : (fun x : ℤ × ℤ ↦ (2 * Real.pi * ((x.1 : ℂ) + I * x.2)) * (R η).fst x) =
          fun x ↦ z * (R η).snd x - η.snd x := by
        ext x; change chiralSymbolPos x * (R η).fst x = _; linear_combination -hright_snd η x
      rw [heq]; exact ((lp.memℓp ((R η).snd)).const_smul z).sub (lp.memℓp η.snd)
  refine ⟨hmem, fun η ↦ spinor_ext
    (by ext x; rw [WithLp.sub_fst, WithLp.smul_fst, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, flatDirac_apply_fst]; exact hright_fst η x)
    (by ext x; rw [WithLp.sub_snd, WithLp.smul_snd, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, flatDirac_apply_snd]; exact hright_snd η x),
    fun ξ ↦ spinor_ext ?_ ?_⟩
  · ext x; rw [hval_fst]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd, lp.coeFn_sub,
      Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, flatDirac_apply_fst,
      flatDirac_apply_snd]
    exact (resolvent_quad_cancel hz (hlap1 x)).2
  · ext x; rw [hval_snd]
    simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.smul_fst, WithLp.smul_snd, lp.coeFn_sub,
      Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, flatDirac_apply_fst,
      flatDirac_apply_snd]
    exact (resolvent_quad_cancel hz (hlap2 x)).2

/-- The flat spinor Dirac operator `flatDirac` is self-adjoint on `SpinorHilbert`. -/
theorem isSelfAdjoint_flatDirac : IsSelfAdjoint flatDirac := by
  have hsym : flatDirac.IsFormalAdjoint flatDirac := fun ξ η ↦ by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, lp.inner_eq_tsum]
    rw [← Summable.tsum_add (lp.summable_inner (flatDirac ξ).fst (η : SpinorHilbert).fst)
          (lp.summable_inner (flatDirac ξ).snd (η : SpinorHilbert).snd),
        ← Summable.tsum_add (lp.summable_inner (ξ : SpinorHilbert).fst (flatDirac η).fst)
          (lp.summable_inner (ξ : SpinorHilbert).snd (flatDirac η).snd)]
    refine tsum_congr fun x ↦ ?_
    rw [flatDirac_apply_fst, flatDirac_apply_snd, flatDirac_apply_fst, flatDirac_apply_snd]
    have hterm (u v w z : ℂ) :
        ⟪chiralSymbolNeg x * u, v⟫_ℂ + ⟪chiralSymbolPos x * w, z⟫_ℂ =
          ⟪w, chiralSymbolNeg x * z⟫_ℂ + ⟪u, chiralSymbolPos x * v⟫_ℂ := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul, ← smul_eq_mul,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
      change star (chiralSymbolNeg x) * ⟪u, v⟫_ℂ + star (chiralSymbolPos x) * ⟪w, z⟫_ℂ = _
      rw [star_chiralSymbolNeg, star_chiralSymbolPos, add_comm]
    exact hterm _ _ _ _
  refine LinearPMap.isSelfAdjoint_def.mpr
    (hsym.adjoint_eq_of_smul_sub_surjective (c := I) (fun φ ↦ ?_) (fun φ ↦ ?_))
  · have hR := isResolventAt_flatDirac_of_sq_eq_neg_one (z := I) I_sq
    exact ⟨⟨_, hR.mem_domain φ⟩, hR.smul_sub_apply φ⟩
  · have hR := isResolventAt_flatDirac_of_sq_eq_neg_one (z := -I) (by simp)
    refine ⟨⟨_, hR.mem_domain φ⟩, ?_⟩
    simpa only [conj_I] using hR.smul_sub_apply φ

/-- Explicit diagonal formula for `(I + D_θ²)⁻¹`: it acts diagonally on both spinor components
with eigenvalue `(1 + 4π² (x₁² + x₂²))⁻¹` at `x ∈ ℤ × ℤ`. -/
theorem invOneAddSq_flatDirac :
    flatDirac.invOneAddSq = spinorDiagCLM (lp.diagonalCLM invOneAddLaplacianSeq) := by
  have halg {d u v c₁ c₂ : ℂ} (hd : d * (1 + c₁ * c₂) = 1) :
      -(d * (-I * -(d * (I * u + c₁ * v)) + c₁ * -(d * (I * v + c₂ * u)))) = d * u :=
    calc -(d * (-I * -(d * (I * u + c₁ * v)) + c₁ * -(d * (I * v + c₂ * u))))
        = d * (d * (-I ^ 2 + c₁ * c₂)) * u := by ring
      _ = d * (d * (1 + c₁ * c₂)) * u := by rw [I_sq]; ring
      _ = d * u := by rw [hd, mul_one]
  rw [LinearPMap.invOneAddSq_def,
    LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_flatDirac_of_sq_eq_neg_one (z := -I) (by simp)),
    LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_flatDirac_of_sq_eq_neg_one (z := I) I_sq)]
  ext ξ; refine spinor_ext ?_ ?_
  · ext x
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, WithLp.neg_fst, lp.coeFn_neg,
      Pi.neg_apply, chiralResolventOffDiag_fst, WithLp.neg_snd, chiralResolventOffDiag_snd,
      spinorDiagCLM_fst, lp.diagonalCLM_apply]
    exact halg (invOneAddLaplacianSeq_mul_one_add x)
  · ext x
    simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply, WithLp.neg_snd, lp.coeFn_neg,
      Pi.neg_apply, chiralResolventOffDiag_snd, WithLp.neg_fst, chiralResolventOffDiag_fst,
      spinorDiagCLM_snd, lp.diagonalCLM_apply]
    exact halg (by rw [mul_comm (chiralSymbolPos x)]; exact invOneAddLaplacianSeq_mul_one_add x)

private lemma tendsto_zero_cofinite_of_norm_le_inv_sqrt {f : ℤ × ℤ → ℂ} (K : ℝ)
    (hf : ∀ x : ℤ × ℤ, ‖f x‖ ≤ K / Real.sqrt (laplacianDenom x)) :
    Tendsto (fun x : ℤ × ℤ ↦ ‖f x‖) cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ eventually_cofinite.mpr ?_
  let r : ℕ := Nat.ceil (K / (2 * Real.pi * ε))
  refine ((Finset.Icc (-r : ℤ) r ×ˢ Finset.Icc (-r : ℤ) r).finite_toSet).subset fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, not_lt, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hx
  by_contra hmem
  have hge : ((r : ℝ) + 1) ^ 2 ≤ (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 := by
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc, not_and_or] at hmem
    have hcoord {m : ℤ} (hm : ¬(-(r : ℤ) ≤ m ∧ m ≤ r)) : ((r : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have habs : (r : ℤ) + 1 ≤ |m| := by
        rcases le_total 0 m with hm0 | hm0
        · rw [abs_of_nonneg hm0]; omega
        · rw [abs_of_nonpos hm0]; omega
      rw [← sq_abs (m : ℝ)]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast habs) 2
    rcases hmem with h₁ | h₂
    · linarith [hcoord h₁, sq_nonneg (x.2 : ℝ)]
    · linarith [hcoord h₂, sq_nonneg (x.1 : ℝ)]
  have hlt_r : K / (2 * Real.pi * ε) < (r : ℝ) + 1 := lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
  have hlt_eps : K / ε < 2 * Real.pi * ((r : ℝ) + 1) := by
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    rw [div_lt_iff₀ hε]
    calc K = (K / (2 * Real.pi * ε)) * (2 * Real.pi * ε) := by field_simp
      _ < ((r : ℝ) + 1) * (2 * Real.pi * ε) := by gcongr
      _ = 2 * Real.pi * ((r : ℝ) + 1) * ε := by ring
  have hden : (2 * Real.pi * ((r : ℝ) + 1)) ^ 2 < laplacianDenom x := by
    dsimp [laplacianDenom]
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    nlinarith
  have hsqrt : 2 * Real.pi * ((r : ℝ) + 1) < Real.sqrt (laplacianDenom x) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi * ((r : ℝ) + 1))]
    exact Real.sqrt_lt_sqrt (by positivity) hden
  have hKlt : K < ε * Real.sqrt (laplacianDenom x) := by
    linarith [(div_lt_iff₀ hε).mp (hlt_eps.trans hsqrt)]
  linarith [(hf x).trans_lt ((div_lt_iff₀ (Real.sqrt_pos.mpr (laplacianDenom_pos x))).mpr hKlt)]

private lemma isCompactOperator_withLpProdMap {T₁ T₂ : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] ℓ^2(ℤ × ℤ, ℂ)}
    (hT₁ : IsCompactOperator T₁) (hT₂ : IsCompactOperator T₂) :
    IsCompactOperator (T₁.withLpProdMap 2 T₂) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)).symm
  let i₁ : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] SpinorHilbert :=
    e.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)
  let i₂ : ℓ^2(ℤ × ℤ, ℂ) →L[ℂ] SpinorHilbert :=
    e.toContinuousLinearMap ∘L ContinuousLinearMap.inr ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)
  let p₁ : SpinorHilbert →L[ℂ] ℓ^2(ℤ × ℤ, ℂ) := WithLp.fstL 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)
  let p₂ : SpinorHilbert →L[ℂ] ℓ^2(ℤ × ℤ, ℂ) := WithLp.sndL 2 ℂ ℓ^2(ℤ × ℤ, ℂ) ℓ^2(ℤ × ℤ, ℂ)
  have heq : T₁.withLpProdMap 2 T₂ = (i₁ ∘L (T₁ ∘L p₁)) + (i₂ ∘L (T₂ ∘L p₂)) := by
    ext ξ; exact spinor_ext (by simp [e, i₁, i₂, p₁, p₂]) (by simp [e, i₁, i₂, p₁, p₂])
  rw [heq, FunLike.coe_add, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact ((hT₁.comp_clm p₁).clm_comp i₁).add ((hT₂.comp_clm p₂).clm_comp i₂)

/-- The flat spinor Dirac operator `flatDirac` has compact resolvent. -/
theorem hasCompactResolvent_flatDirac : flatDirac.HasCompactResolvent := by
  rw [isSelfAdjoint_flatDirac.hasCompactResolvent_iff_isCompactOperator_resolvent
    (z := I) (by simp),
    LinearPMap.resolvent_eq_of_isResolventAt
      (isResolventAt_flatDirac_of_sq_eq_neg_one (z := I) I_sq), FunLike.coe_neg]
  refine IsCompactOperator.neg ?_
  dsimp only [chiralResolventOffDiag]; rw [FunLike.coe_add]
  have hc0 : IsCompactOperator (lp.diagonalCLM (p := 2) invOneAddLaplacianSeq) := by
    refine lp.isCompactOperator_diagonalCLM invOneAddLaplacianSeq
      (tendsto_zero_cofinite_of_norm_le_inv_sqrt 1 fun x ↦ ?_)
    rw [norm_invOneAddLaplacianSeq_eq_inv_denom, one_div]
    refine inv_anti₀ (Real.sqrt_pos.mpr (laplacianDenom_pos x)) ?_
    have hsq := Real.mul_self_sqrt (laplacianDenom_pos x).le
    have hge1 : 1 ≤ Real.sqrt (laplacianDenom x) := by
      simpa using Real.sqrt_le_sqrt (one_le_laplacianDenom x)
    nlinarith
  have hbound_pos (x : ℤ × ℤ) :
      ‖chiralSymbolPos x * invOneAddLaplacianSeq x‖ ≤ 1 / Real.sqrt (laplacianDenom x) := by
    rw [norm_mul, norm_invOneAddLaplacianSeq_eq_inv_denom]
    have hle : ‖chiralSymbolPos x‖ ≤ Real.sqrt (laplacianDenom x) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [norm_sq_chiralSymbolPos]; dsimp [laplacianDenom]; linarith)
    have hs : 0 < Real.sqrt (laplacianDenom x) := Real.sqrt_pos.mpr (laplacianDenom_pos x)
    calc ‖chiralSymbolPos x‖ * (laplacianDenom x)⁻¹
        ≤ Real.sqrt (laplacianDenom x) * (laplacianDenom x)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (laplacianDenom_pos x).le)
      _ = 1 / Real.sqrt (laplacianDenom x) := by
          rw [eq_div_iff hs.ne', mul_right_comm, Real.mul_self_sqrt (laplacianDenom_pos x).le]
          exact mul_inv_cancel₀ (laplacianDenom_pos x).ne'
  have hbound_neg (x : ℤ × ℤ) :
      ‖chiralSymbolNeg x * invOneAddLaplacianSeq x‖ ≤ 1 / Real.sqrt (laplacianDenom x) := by
    rw [← star_chiralSymbolPos, norm_mul, norm_star, ← norm_mul]; exact hbound_pos x
  have hc_diag : IsCompactOperator (spinorDiagCLM (I • lp.diagonalCLM invOneAddLaplacianSeq)) := by
    rw [spinorDiagCLM_def]
    have hcI : IsCompactOperator (I • lp.diagonalCLM (p := 2) invOneAddLaplacianSeq) := by
      rw [FunLike.coe_smul]; exact hc0.smul I
    exact isCompactOperator_withLpProdMap hcI hcI
  refine hc_diag.add ?_
  rw [spinorOffDiagCLM_def, ContinuousLinearMap.coe_comp]
  exact (isCompactOperator_withLpProdMap
    (lp.isCompactOperator_diagonalCLM _ (tendsto_zero_cofinite_of_norm_le_inv_sqrt 1 hbound_neg))
    (lp.isCompactOperator_diagonalCLM _ (tendsto_zero_cofinite_of_norm_le_inv_sqrt 1 hbound_pos))
      ).comp_clm _

end TauCeti.SmoothNoncommutativeTorus
end
