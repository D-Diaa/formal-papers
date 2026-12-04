/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.LinearAlgebra.Dimension.Finrank

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint

/-!
# Linear Relations on Hilbert Spaces: Core Definitions and Basic API

This module establishes the foundational vocabulary for linear relations (submodules of `E × F`),
starting with purely algebraic operations (domain, range, kernel, multivalued part, inverse,
operator sum, and scalar shifts) on general modules, and then developing the Hilbert-space theory
on `RCLike` inner product spaces: adjoints, skew-Hermitian boundary form, Hermitian and
self-adjoint relations, lower semiboundedness, regularity domain, deficiency subspaces and
indices (both cardinal-valued `Module.rank` and finite-dimensional `Module.finrank`), and
Glazman–Krein–Naimark (GKN) boundary tuples.

## Main definitions

* `PaperLib.LinearRelation.shiftEquiv`, `PaperLib.LinearRelation.dom`,
  `PaperLib.LinearRelation.ran`, `PaperLib.LinearRelation.kerRel`,
  `PaperLib.LinearRelation.mulVal`, `PaperLib.LinearRelation.inv`,
  `PaperLib.LinearRelation.addRel`, `PaperLib.LinearRelation.shift`: linear shift automorphism,
  domain, range, kernel, multivalued part, inverse, operator sum, and scalar shift `T - z I`.
* `PaperLib.LinearRelation.IsHermitian`, `PaperLib.LinearRelation.IsSymmetric`,
  `PaperLib.LinearRelation.IsSelfAdjointRel`, `PaperLib.LinearRelation.boundaryForm`: Hermitian
  (`T ≤ T†`), symmetric (Hermitian with dense domain), and self-adjoint (`T† = T`) linear
  relations, and the skew-Hermitian boundary form `[(x, x') : (y, y')] = ⟪y', x⟫ - ⟪y, x'⟫`.
* `PaperLib.LinearRelation.IsLowerBounded`, `PaperLib.LinearRelation.regularityDomain`: lower
  semiboundedness and regularity domain `Γ(T)`.
* `PaperLib.LinearRelation.deficiencySubspace`, `PaperLib.LinearRelation.deficiencyPlus`,
  `PaperLib.LinearRelation.deficiencyMinus`, `PaperLib.LinearRelation.deficiencyRank`,
  `PaperLib.LinearRelation.deficiencyRankPlus`, `PaperLib.LinearRelation.deficiencyRankMinus`,
  `PaperLib.LinearRelation.deficiencyIndex`, `PaperLib.LinearRelation.deficiencyIndexPlus`,
  `PaperLib.LinearRelation.deficiencyIndexMinus`: deficiency subspaces `(ran(T - z̄ I))⊥`,
  cardinal-valued deficiency indices `rank_𝕜 M_z(T)`, and `ℕ`-valued finite-dimensional
  deficiency indices `finrank_𝕜 M_z(T)`.
* `PaperLib.LinearRelation.IsGKNSet`, `PaperLib.LinearRelation.IsCompleteGKNSet`,
  `PaperLib.LinearRelation.gknExtension`: boundary-isotropic tuples linearly independent modulo `T`,
  complete (classical) GKN-sets of full finite deficiency dimension, and associated
  boundary-condition extensions.

## Main results

* `PaperLib.LinearRelation.isClosed_adjoint`,
  `PaperLib.LinearRelation.dense_dom_iff_mulVal_adjoint_eq_bot`,
  `PaperLib.LinearRelation.isHermitian_iff_boundaryForm`,
  `PaperLib.LinearRelation.IsHermitian.topologicalClosure`,
  `PaperLib.LinearRelation.IsHermitian.shift_real`, `PaperLib.LinearRelation.IsHermitian.inv`:
  closedness of the adjoint, density–single-valuedness duality, boundary-form characterization, and
  stability of Hermiticity under closure, real shifts, and inversion.
* `PaperLib.LinearRelation.isHermitian_of_isLowerBounded`,
  `PaperLib.LinearRelation.mem_regularityDomain_of_isLowerBounded`,
  `PaperLib.LinearRelation.deficiencySubspace_topologicalClosure`,
  `PaperLib.LinearRelation.deficiencyRank_topologicalClosure`,
  `PaperLib.LinearRelation.natCast_deficiencyIndex_eq_deficiencyRank`: Hermiticity and regularity
  domain inclusion for lower-semibounded relations, characterization of `M_z(T)` via
  `ker(T† - z I)`, and closure invariance of deficiency subspaces and indices.

## References

* R. F. Arens, *Operational calculus of linear relations*, Pacific J. Math. 11 (1961), 9–23.
* J. Behrndt, S. Hassi, and H. de Snoo, *Boundary Value Problems, Weyl Functions, and
  Differential Operators*, Birkhäuser (2020), Chapter 1.
* E. A. Coddington and H. S. V. de Snoo, *Positive selfadjoint extensions of positive symmetric
  subspaces*, Math. Z. 159 (1978), 203–214.
* A. Dijksma and H. S. V. de Snoo, *Self-adjoint extensions of symmetric subspaces*, Pacific J.
  Math. 54 (1974), 71–100.
-/

public section

noncomputable section

open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PaperLib.LinearRelation

/-- The linear automorphism `(x, x') ↦ (x, x' - z • x)` implementing scalar shifts. -/
@[expose] def shiftEquiv (𝕜 E : Type*) [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E] (z : 𝕜) :
    (E × E) ≃ₗ[𝕜] (E × E) where
  toFun p := (p.1, p.2 - z • p.1)
  invFun q := (q.1, q.2 + z • q.1)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p q := by ext <;> simp [smul_add, sub_add_sub_comm]
  map_smul' c p := by ext <;> simp [smul_sub, smul_comm c z p.1]

section BasicOps

variable {𝕜 E F : Type*} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E]
  [AddCommMonoid F] [Module 𝕜 F]

/-- The domain `D(T) = {x ∈ E | ∃ x', (x, x') ∈ T}` of a linear relation `T ≤ E × F`. -/
def dom (T : Submodule 𝕜 (E × F)) : Submodule 𝕜 E :=
  T.map (LinearMap.fst 𝕜 E F)

/-- Definitional expansion of `PaperLib.LinearRelation.dom`. -/
theorem dom_def (T : Submodule 𝕜 (E × F)) :
    dom T = T.map (LinearMap.fst 𝕜 E F) := by rfl

@[grind =]
theorem mem_dom_iff {T : Submodule 𝕜 (E × F)} {x : E} :
    x ∈ dom T ↔ ∃ x' : F, (x, x') ∈ T := by
  simp [dom]

/-- The range `R(T) = {x' ∈ F | ∃ x, (x, x') ∈ T}` of a linear relation `T ≤ E × F`. -/
def ran (T : Submodule 𝕜 (E × F)) : Submodule 𝕜 F :=
  T.map (LinearMap.snd 𝕜 E F)

/-- Definitional expansion of `PaperLib.LinearRelation.ran`. -/
theorem ran_def (T : Submodule 𝕜 (E × F)) :
    ran T = T.map (LinearMap.snd 𝕜 E F) := by rfl

@[grind =]
theorem mem_ran_iff {T : Submodule 𝕜 (E × F)} {x' : F} :
    x' ∈ ran T ↔ ∃ x : E, (x, x') ∈ T := by
  simp [ran]

/-- The kernel `N(T) = {x ∈ E | (x, 0) ∈ T}` of a linear relation `T ≤ E × F`. -/
def kerRel (T : Submodule 𝕜 (E × F)) : Submodule 𝕜 E :=
  T.comap (LinearMap.inl 𝕜 E F)

/-- Definitional expansion of `PaperLib.LinearRelation.kerRel`. -/
theorem kerRel_def (T : Submodule 𝕜 (E × F)) :
    kerRel T = T.comap (LinearMap.inl 𝕜 E F) := by rfl

@[simp, grind =]
theorem mem_kerRel_iff {T : Submodule 𝕜 (E × F)} {x : E} :
    x ∈ kerRel T ↔ (x, (0 : F)) ∈ T := Iff.rfl

/-- The multivalued part `T(0) = {x' ∈ F | (0, x') ∈ T}` of a linear relation `T ≤ E × F`. -/
def mulVal (T : Submodule 𝕜 (E × F)) : Submodule 𝕜 F :=
  T.comap (LinearMap.inr 𝕜 E F)

/-- Definitional expansion of `PaperLib.LinearRelation.mulVal`. -/
theorem mulVal_def (T : Submodule 𝕜 (E × F)) :
    mulVal T = T.comap (LinearMap.inr 𝕜 E F) := by rfl

@[simp, grind =]
theorem mem_mulVal_iff {T : Submodule 𝕜 (E × F)} {x' : F} :
    x' ∈ mulVal T ↔ ((0 : E), x') ∈ T := Iff.rfl

/-- The inverse relation `T⁻¹ = {(x', x) | (x, x') ∈ T}` of a linear relation `T ≤ E × F`. -/
def inv (T : Submodule 𝕜 (E × F)) : Submodule 𝕜 (F × E) :=
  T.map (LinearEquiv.prodComm 𝕜 E F).toLinearMap

/-- Definitional expansion of `PaperLib.LinearRelation.inv`. -/
theorem inv_def (T : Submodule 𝕜 (E × F)) :
    inv T = T.map (LinearEquiv.prodComm 𝕜 E F).toLinearMap := by rfl

@[simp, grind =]
theorem mem_inv_iff {T : Submodule 𝕜 (E × F)} {p : F × E} :
    p ∈ inv T ↔ (p.2, p.1) ∈ T := by
  rw [inv_def, Submodule.mem_map_equiv]
  rfl

/-- The relation sum `T + S = {(x, x' + x'') | (x, x') ∈ T, (x, x'') ∈ S}`. -/
def addRel (T S : Submodule 𝕜 (E × F)) : Submodule 𝕜 (E × F) where
  carrier := {p : E × F | ∃ x' x'' : F, (p.1, x') ∈ T ∧ (p.1, x'') ∈ S ∧ p.2 = x' + x''}
  zero_mem' := ⟨0, 0, T.zero_mem, S.zero_mem, (add_zero 0).symm⟩
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨a₁, b₁, ha₁, hb₁, hy₁⟩ ⟨a₂, b₂, ha₂, hb₂, hy₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, T.add_mem ha₁ ha₂, S.add_mem hb₁ hb₂, ?_⟩
    dsimp at hy₁ hy₂ ⊢
    rw [hy₁, hy₂, add_add_add_comm]
  smul_mem' := by
    rintro c ⟨x, y⟩ ⟨a, b, ha, hb, hy⟩
    refine ⟨c • a, c • b, T.smul_mem c ha, S.smul_mem c hb, ?_⟩
    dsimp at hy ⊢
    rw [hy, smul_add]

@[grind =]
theorem mem_addRel_iff {T S : Submodule 𝕜 (E × F)} {x : E} {y : F} :
    (x, y) ∈ addRel T S ↔ ∃ x' x'' : F, (x, x') ∈ T ∧ (x, x'') ∈ S ∧ y = x' + x'' := Iff.rfl

end BasicOps

section ShiftOps

variable {𝕜 E : Type*} [CommRing 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The shifted linear relation `T - z I = {(x, x' - z • x) | (x, x') ∈ T}`. -/
def shift (T : Submodule 𝕜 (E × E)) (z : 𝕜) : Submodule 𝕜 (E × E) :=
  T.map (shiftEquiv 𝕜 E z).toLinearMap

/-- Definitional expansion of `PaperLib.LinearRelation.shift`. -/
theorem shift_def (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    shift T z = T.map (shiftEquiv 𝕜 E z).toLinearMap := by rfl

@[simp, grind =]
theorem mem_shift_iff {T : Submodule 𝕜 (E × E)} {z : 𝕜} {p : E × E} :
    p ∈ shift T z ↔ (p.1, p.2 + z • p.1) ∈ T := by
  rw [shift_def, Submodule.mem_map_equiv]
  rfl

theorem pair_sub_mem_shift_iff {T : Submodule 𝕜 (E × E)} {z : 𝕜} {x x' : E} :
    (x, x' - z • x) ∈ shift T z ↔ (x, x') ∈ T := by
  simp

theorem topologicalClosure_shift [TopologicalSpace E] [ContinuousAdd E] [ContinuousSub E]
    [ContinuousConstSMul 𝕜 E] (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    (shift T z).topologicalClosure = shift T.topologicalClosure z := by
  let e : (E × E) ≃L[𝕜] (E × E) :=
    { toLinearEquiv := shiftEquiv 𝕜 E z
      continuous_toFun :=
        continuous_fst.prodMk (continuous_snd.sub (continuous_fst.const_smul z))
      continuous_invFun :=
        continuous_fst.prodMk (continuous_snd.add (continuous_fst.const_smul z)) }
  have himg : (shift T z : Set (E × E)) = e '' (T : Set (E × E)) := by
    ext q
    simp only [SetLike.mem_coe, mem_shift_iff, Set.mem_image, Prod.exists]
    refine ⟨fun h ↦ ⟨q.1, q.2 + z • q.1, h, by ext <;> simp [e, shiftEquiv]⟩, ?_⟩
    rintro ⟨a, b, hab, rfl⟩
    simpa [e, shiftEquiv] using hab
  ext p
  rw [mem_shift_iff, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    ← SetLike.mem_coe, Submodule.topologicalClosure_coe, himg, ← e.image_closure]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    simpa [e, shiftEquiv] using hq
  · intro hp
    exact ⟨e.symm p, hp, e.apply_symm_apply p⟩

theorem shift_add (T : Submodule 𝕜 (E × E)) (z₁ z₂ : 𝕜) :
    shift (shift T z₁) z₂ = shift T (z₁ + z₂) := by
  ext ⟨x, x'⟩
  simp only [mem_shift_iff, add_smul]
  rw [add_assoc, add_comm (z₂ • x) (z₁ • x)]

theorem shift_zero (T : Submodule 𝕜 (E × E)) : shift T 0 = T := by
  ext ⟨x, x'⟩
  simp

end ShiftOps

section HermitianAndAdjoint

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The adjoint of any linear relation `T ≤ E × F` is topologically closed in `F × E`. -/
theorem isClosed_adjoint (T : Submodule 𝕜 (E × F)) :
    IsClosed (T.adjoint : Set (F × E)) := by
  rw [Submodule.adjoint]
  simp only [Submodule.map_coe]
  rw [LinearEquiv.coe_coe, LinearEquiv.image_eq_preimage_symm]
  exact (Submodule.isClosed_orthogonal _).preimage (WithLp.prod_continuous_toLp _ _ _)

/-- A linear relation `T ≤ E × E` is Hermitian if `T ≤ T.adjoint`. -/
def IsHermitian (T : Submodule 𝕜 (E × E)) : Prop :=
  T ≤ T.adjoint

/-- Definitional expansion of `PaperLib.LinearRelation.IsHermitian`. -/
theorem isHermitian_def (T : Submodule 𝕜 (E × E)) :
    IsHermitian T ↔ T ≤ T.adjoint := Iff.rfl

/-- A linear relation `T ≤ E × E` is symmetric if it is Hermitian and has dense domain. -/
@[expose] def IsSymmetric (T : Submodule 𝕜 (E × E)) : Prop :=
  IsHermitian T ∧ Dense (dom T : Set E)

/-- A linear relation `T ≤ E × E` is self-adjoint if `T.adjoint = T`. -/
def IsSelfAdjointRel (T : Submodule 𝕜 (E × E)) : Prop :=
  T.adjoint = T

/-- Definitional expansion of `PaperLib.LinearRelation.IsSelfAdjointRel`. -/
theorem isSelfAdjointRel_def (T : Submodule 𝕜 (E × E)) :
    IsSelfAdjointRel T ↔ T.adjoint = T := Iff.rfl

theorem IsSelfAdjointRel.isHermitian {T : Submodule 𝕜 (E × E)} (hT : IsSelfAdjointRel T) :
    IsHermitian T :=
  le_of_eq hT.symm

theorem IsSelfAdjointRel.isClosed {T : Submodule 𝕜 (E × E)} (hT : IsSelfAdjointRel T) :
    IsClosed (T : Set (E × E)) := by
  rw [← hT]
  exact isClosed_adjoint T

variable (𝕜) in
/-- The skew-Hermitian boundary form `[(x, x') : (y, y')] = ⟪y', x⟫ - ⟪y, x'⟫` on `E × E`,
matching the convention where `⟪·, ·⟫` is linear in the first argument in the literature. -/
def boundaryForm (p q : E × E) : 𝕜 :=
  ⟪q.2, p.1⟫_𝕜 - ⟪q.1, p.2⟫_𝕜

/-- Definitional expansion of `PaperLib.LinearRelation.boundaryForm`. -/
theorem boundaryForm_def (p q : E × E) :
    boundaryForm (𝕜 := 𝕜) p q = ⟪q.2, p.1⟫_𝕜 - ⟪q.1, p.2⟫_𝕜 := by rfl

@[simp, grind =]
theorem boundaryForm_apply (x x' y y' : E) :
    boundaryForm (𝕜 := 𝕜) (x, x') (y, y') = ⟪y', x⟫_𝕜 - ⟪y, x'⟫_𝕜 := by rfl

theorem boundaryForm_skew (p q : E × E) :
    boundaryForm (𝕜 := 𝕜) q p = -starRingEnd 𝕜 (boundaryForm (𝕜 := 𝕜) p q) := by
  simp only [boundaryForm_def, map_sub, inner_conj_symm, neg_sub]

theorem mem_adjoint_iff_forall_boundaryForm {T : Submodule 𝕜 (E × E)} {q : E × E} :
    q ∈ T.adjoint ↔ ∀ p ∈ T, boundaryForm (𝕜 := 𝕜) p q = 0 := by
  rw [Submodule.mem_adjoint_iff]
  refine ⟨fun h p hp ↦ ?_, fun h a b hab ↦ ?_⟩
  · have hp' := congrArg (starRingEnd 𝕜) (h p.1 p.2 hp)
    simp only [map_sub, inner_conj_symm, map_zero] at hp'
    rw [boundaryForm_def]
    linear_combination -hp'
  · have hab' := congrArg (starRingEnd 𝕜) (h (a, b) hab)
    simp only [boundaryForm_def, map_sub, inner_conj_symm, map_zero] at hab'
    linear_combination -hab'

theorem isHermitian_iff_boundaryForm {T : Submodule 𝕜 (E × E)} :
    IsHermitian T ↔ ∀ p ∈ T, ∀ q ∈ T, boundaryForm (𝕜 := 𝕜) p q = 0 := by
  refine ⟨fun hT p hp q hq ↦ (mem_adjoint_iff_forall_boundaryForm.mp (hT hq)) p hp,
    fun h q hq ↦ mem_adjoint_iff_forall_boundaryForm.mpr fun p hp ↦ h p hp q hq⟩

theorem IsHermitian.inner_eq {T : Submodule 𝕜 (E × E)} (hT : IsHermitian T)
    {x x' y y' : E} (hx : (x, x') ∈ T) (hy : (y, y') ∈ T) :
    ⟪y', x⟫_𝕜 = ⟪y, x'⟫_𝕜 :=
  sub_eq_zero.mp (isHermitian_iff_boundaryForm.mp hT (x, x') hx (y, y') hy)

theorem IsHermitian.im_inner_eq_zero {T : Submodule 𝕜 (E × E)} (hT : IsHermitian T)
    {x x' : E} (hx : (x, x') ∈ T) :
    RCLike.im ⟪x, x'⟫_𝕜 = 0 := by
  have h := hT.inner_eq hx hx
  rw [← inner_conj_symm x' x] at h
  exact RCLike.conj_eq_iff_im.mp h

theorem IsHermitian.topologicalClosure {T : Submodule 𝕜 (E × E)} (hT : IsHermitian T) :
    IsHermitian T.topologicalClosure := by
  rw [isHermitian_def, Submodule.adjoint_topologicalClosure]
  exact T.topologicalClosure_minimal hT (isClosed_adjoint T)

/-- A linear relation has dense domain if and only if its adjoint is single-valued. -/
theorem dense_dom_iff_mulVal_adjoint_eq_bot [CompleteSpace E]
    (T : Submodule 𝕜 (E × F)) :
    Dense (dom T : Set E) ↔ mulVal T.adjoint = ⊥ := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro hortho y' hy'
    refine hortho y' ((Submodule.mem_orthogonal' _ y').mpr fun x hx ↦ ?_)
    obtain ⟨x', hx'⟩ := mem_dom_iff.mp hx
    have hadj := (Submodule.mem_adjoint_iff T (0, y')).mp hy' x x' hx'
    dsimp only at hadj
    rw [inner_zero_right, zero_sub, neg_eq_zero, ← inner_conj_symm, map_eq_zero] at hadj
    exact hadj
  · intro hbot y' hy'
    refine hbot y' ?_
    rw [mem_mulVal_iff, Submodule.mem_adjoint_iff]
    intro x x' hx
    have hxy := (Submodule.mem_orthogonal _ y').mp hy' x (mem_dom_iff.mpr ⟨x', hx⟩)
    dsimp only
    rw [inner_zero_right, hxy, sub_self]

theorem IsHermitian.shift_real {T : Submodule 𝕜 (E × E)} (hT : IsHermitian T) (μ : ℝ) :
    IsHermitian (shift T (μ : 𝕜)) := by
  rw [isHermitian_iff_boundaryForm]
  rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
  rw [mem_shift_iff] at hx hy
  have h0 := hT.inner_eq hx hy
  dsimp only at h0
  rw [inner_add_left, inner_smul_left, RCLike.conj_ofReal,
    inner_add_right, inner_smul_right] at h0
  rw [boundaryForm_apply]
  linear_combination h0

theorem IsHermitian.inv {T : Submodule 𝕜 (E × E)} (hT : IsHermitian T) :
    IsHermitian (inv T) := by
  rw [isHermitian_iff_boundaryForm]
  rintro ⟨x', x⟩ hx ⟨y', y⟩ hy
  rw [mem_inv_iff] at hx hy
  simpa [boundaryForm_apply, sub_eq_zero, eq_comm] using hT.inner_eq hx hy

end HermitianAndAdjoint

section SemiboundedAndRegularity

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- A linear relation `T` is bounded from below with lower bound `γ : ℝ` if
`⟪x, x'⟫` is real and `γ * ‖x‖ ^ 2 ≤ Re ⟪x, x'⟫` for all `(x, x') ∈ T`. -/
def IsLowerBounded (T : Submodule 𝕜 (E × E)) (γ : ℝ) : Prop :=
  ∀ x x' : E, (x, x') ∈ T → RCLike.im ⟪x, x'⟫_𝕜 = 0 ∧ γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, x'⟫_𝕜

/-- Definitional expansion of `PaperLib.LinearRelation.IsLowerBounded`. -/
theorem isLowerBounded_def (T : Submodule 𝕜 (E × E)) (γ : ℝ) :
    IsLowerBounded T γ ↔
      ∀ x x' : E, (x, x') ∈ T → RCLike.im ⟪x, x'⟫_𝕜 = 0 ∧ γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, x'⟫_𝕜 :=
  Iff.rfl

theorem isLowerBounded_iff_ofReal_le {T : Submodule 𝕜 (E × E)} {γ : ℝ} :
    IsLowerBounded T γ ↔
      ∀ x x' : E, (x, x') ∈ T → RCLike.ofReal (γ * ‖x‖ ^ 2) ≤ ⟪x, x'⟫_𝕜 := by
  rw [isLowerBounded_def]
  refine ⟨fun h x x' hx ↦ RCLike.le_iff_re_im.mpr ?_, fun h x x' hx ↦ ?_⟩
  · simp only [RCLike.ofReal_re, RCLike.ofReal_im]
    exact ⟨(h x x' hx).2, (h x x' hx).1.symm⟩
  · have hle := RCLike.le_iff_re_im.mp (h x x' hx)
    simp only [RCLike.ofReal_re, RCLike.ofReal_im] at hle
    exact ⟨hle.2.symm, hle.1⟩

theorem IsHermitian.isLowerBounded_iff {T : Submodule 𝕜 (E × E)} (hT : IsHermitian T) {γ : ℝ} :
    IsLowerBounded T γ ↔ ∀ x x' : E, (x, x') ∈ T → γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, x'⟫_𝕜 :=
  ⟨fun h x x' hx ↦ (h x x' hx).2, fun h x x' hx ↦ ⟨hT.im_inner_eq_zero hx, h x x' hx⟩⟩

/-- Every complex lower-semibounded linear relation is Hermitian. -/
theorem isHermitian_of_isLowerBounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : Submodule ℂ (H × H)} {γ : ℝ} (hT : IsLowerBounded T γ) :
    IsHermitian T := by
  rw [isHermitian_iff_boundaryForm]
  rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy
  have him1 : (⟪x + y, x' + y'⟫_ℂ).im = 0 := (hT (x + y) (x' + y') (T.add_mem hx hy)).1
  have him2 : (⟪x + Complex.I • y, x' + Complex.I • y'⟫_ℂ).im = 0 :=
    (hT (x + Complex.I • y) (x' + Complex.I • y') (T.add_mem hx (T.smul_mem Complex.I hy))).1
  have hx0 : (⟪x, x'⟫_ℂ).im = 0 := (hT x x' hx).1
  have hy0 : (⟪y, y'⟫_ℂ).im = 0 := (hT y y' hy).1
  have him_add : (⟪x, y'⟫_ℂ).im + (⟪y, x'⟫_ℂ).im = 0 := by
    have hexp : ⟪x + y, x' + y'⟫_ℂ = ⟪x, x'⟫_ℂ + ⟪x, y'⟫_ℂ + ⟪y, x'⟫_ℂ + ⟪y, y'⟫_ℂ := by
      simp only [inner_add_left, inner_add_right]
      ring
    rw [hexp] at him1
    simp only [Complex.add_im, hx0, hy0, zero_add, add_zero] at him1
    exact him1
  have hre_sub : (⟪x, y'⟫_ℂ).re - (⟪y, x'⟫_ℂ).re = 0 := by
    have hexp : ⟪x + Complex.I • y, x' + Complex.I • y'⟫_ℂ =
        ⟪x, x'⟫_ℂ + Complex.I * ⟪x, y'⟫_ℂ - Complex.I * ⟪y, x'⟫_ℂ + ⟪y, y'⟫_ℂ := by
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        Complex.conj_I]
      ring_nf
      simp
    rw [hexp] at him2
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, add_zero, hx0, hy0] at him2
    linarith
  have hre : (⟪y', x⟫_ℂ).re = (⟪y, x'⟫_ℂ).re := by
    rw [← inner_conj_symm y' x, Complex.conj_re]
    linarith
  have him : (⟪y', x⟫_ℂ).im = (⟪y, x'⟫_ℂ).im := by
    rw [← inner_conj_symm y' x, Complex.conj_im]
    linarith
  rw [boundaryForm_apply, sub_eq_zero]
  exact Complex.ext hre him

theorem IsLowerBounded.shift_real {T : Submodule 𝕜 (E × E)} {γ : ℝ} (hT : IsLowerBounded T γ)
    (μ : ℝ) : IsLowerBounded (shift T (μ : 𝕜)) (γ - μ) := by
  intro x x' hx
  rw [mem_shift_iff] at hx
  obtain ⟨him, hre⟩ := hT x (x' + (μ : 𝕜) • x) hx
  have hin : ⟪x, x' + (μ : 𝕜) • x⟫_𝕜 = ⟪x, x'⟫_𝕜 + (μ : 𝕜) * (‖x‖ ^ 2 : 𝕜) := by
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  have him' : RCLike.im ⟪x, x'⟫_𝕜 + RCLike.im ((μ : 𝕜) * ((‖x‖ ^ 2 : ℝ) : 𝕜)) = 0 := by
    simpa [hin] using him
  have him_zero : RCLike.im ((μ : 𝕜) * ((‖x‖ ^ 2 : ℝ) : 𝕜)) = 0 := by
    rw [← RCLike.ofReal_mul, RCLike.ofReal_im]
  have hre' : γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, x'⟫_𝕜 + RCLike.re ((μ : 𝕜) * ((‖x‖ ^ 2 : ℝ) : 𝕜)) := by
    simpa [hin] using hre
  have hre_val : RCLike.re ((μ : 𝕜) * ((‖x‖ ^ 2 : ℝ) : 𝕜)) = μ * ‖x‖ ^ 2 := by
    rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
  refine ⟨by linarith, by linarith⟩

theorem IsLowerBounded.topologicalClosure {T : Submodule 𝕜 (E × E)} {γ : ℝ}
    (hT : IsLowerBounded T γ) : IsLowerBounded T.topologicalClosure γ := by
  intro x x' hx
  have hcoe : (x, x') ∈ closure (T : Set (E × E)) := by
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hx
  have hcont_im : Continuous (fun p : E × E ↦ RCLike.im ⟪p.1, p.2⟫_𝕜) :=
    RCLike.continuous_im.comp (continuous_fst.inner continuous_snd)
  have him : RCLike.im ⟪x, x'⟫_𝕜 = 0 :=
    Set.mem_singleton_iff.mp ((isClosed_singleton.preimage hcont_im).closure_subset_iff.mpr
      (fun p hp ↦ (hT p.1 p.2 hp).1) hcoe)
  have hcont_re : Continuous (fun p : E × E ↦ RCLike.re ⟪p.1, p.2⟫_𝕜 - γ * ‖p.1‖ ^ 2) :=
    (RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)).sub
      (continuous_const.mul (continuous_fst.norm.pow 2))
  have hre : γ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, x'⟫_𝕜 := by
    have hle : (0 : ℝ) ≤ RCLike.re ⟪x, x'⟫_𝕜 - γ * ‖x‖ ^ 2 :=
      Set.mem_Ici.mp ((isClosed_Ici.preimage hcont_re).closure_subset_iff.mpr
        (fun p hp ↦ sub_nonneg.mpr (hT p.1 p.2 hp).2) hcoe)
    exact sub_nonneg.mp hle
  exact ⟨him, hre⟩

/-- The regularity domain `Γ(T)` of a linear relation `T ≤ E × E`, consisting of all `z : 𝕜`
for which there exists `c > 0` with `c * ‖x‖ ≤ ‖x' - z • x‖` for all `(x, x') ∈ T`. -/
def regularityDomain (T : Submodule 𝕜 (E × E)) : Set 𝕜 :=
  {z : 𝕜 | ∃ c : ℝ, 0 < c ∧ ∀ x x' : E, (x, x') ∈ T → c * ‖x‖ ≤ ‖x' - z • x‖}

/-- Definitional expansion of `PaperLib.LinearRelation.regularityDomain`. -/
theorem regularityDomain_def (T : Submodule 𝕜 (E × E)) :
    regularityDomain T =
      {z : 𝕜 | ∃ c : ℝ, 0 < c ∧ ∀ x x' : E, (x, x') ∈ T → c * ‖x‖ ≤ ‖x' - z • x‖} := by rfl

@[grind =]
theorem mem_regularityDomain_iff {T : Submodule 𝕜 (E × E)} {z : 𝕜} :
    z ∈ regularityDomain T ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x x' : E, (x, x') ∈ T → c * ‖x‖ ≤ ‖x' - z • x‖ := Iff.rfl

theorem IsHermitian.abs_im_mul_norm_le {T : Submodule 𝕜 (E × E)} (hT : IsHermitian T)
    (z : 𝕜) {x x' : E} (hx : (x, x') ∈ T) :
    |RCLike.im z| * ‖x‖ ≤ ‖x' - z • x‖ := by
  by_cases h0 : ‖x‖ = 0
  · simp [h0]
  have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
  have him : |RCLike.im z| * ‖x‖ ^ 2 ≤ ‖x‖ * ‖x' - z • x‖ := by
    have hin : RCLike.im ⟪x, x' - z • x⟫_𝕜 = -(RCLike.im z * ‖x‖ ^ 2) := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub,
        hT.im_inner_eq_zero hx, zero_sub, ← RCLike.ofReal_pow, RCLike.mul_im,
        RCLike.ofReal_re, RCLike.ofReal_im, mul_zero, zero_add]
    calc |RCLike.im z| * ‖x‖ ^ 2
        = |-(RCLike.im z * ‖x‖ ^ 2)| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg (‖x‖ : ℝ))]
      _ = |RCLike.im ⟪x, x' - z • x⟫_𝕜| := by rw [hin]
      _ ≤ ‖⟪x, x' - z • x⟫_𝕜‖ := RCLike.abs_im_le_norm _
      _ ≤ ‖x‖ * ‖x' - z • x‖ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_right (by nlinarith) hxpos

theorem IsLowerBounded.sub_re_mul_norm_le {T : Submodule 𝕜 (E × E)} {γ : ℝ}
    (hT : IsLowerBounded T γ) (z : 𝕜) {x x' : E} (hx : (x, x') ∈ T) :
    (γ - RCLike.re z) * ‖x‖ ≤ ‖x' - z • x‖ := by
  by_cases h0 : ‖x‖ = 0
  · rw [h0, mul_zero]
    exact norm_nonneg _
  have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm h0)
  have hre : (γ - RCLike.re z) * ‖x‖ ^ 2 ≤ ‖x‖ * ‖x' - z • x‖ := by
    have hin : RCLike.re ⟪x, x' - z • x⟫_𝕜 = RCLike.re ⟪x, x'⟫_𝕜 - RCLike.re z * ‖x‖ ^ 2 := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, map_sub,
        ← RCLike.ofReal_pow, RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im,
        mul_zero, sub_zero]
    calc (γ - RCLike.re z) * ‖x‖ ^ 2
        = γ * ‖x‖ ^ 2 - RCLike.re z * ‖x‖ ^ 2 := by ring
      _ ≤ RCLike.re ⟪x, x'⟫_𝕜 - RCLike.re z * ‖x‖ ^ 2 := by linarith [(hT x x' hx).2]
      _ = RCLike.re ⟪x, x' - z • x⟫_𝕜 := hin.symm
      _ ≤ ‖⟪x, x' - z • x⟫_𝕜‖ := RCLike.re_le_norm _
      _ ≤ ‖x‖ * ‖x' - z • x‖ := norm_inner_le_norm _ _
  exact le_of_mul_le_mul_right (by nlinarith) hxpos

/-- If `T` is Hermitian and bounded from below with lower bound `γ`, then every `z ∉ [γ, ∞)`
belongs to the regularity domain `Γ(T)`. -/
theorem mem_regularityDomain_of_isLowerBounded {T : Submodule 𝕜 (E × E)} {γ : ℝ}
    (hT : IsHermitian T) (hlow : IsLowerBounded T γ) {z : 𝕜}
    (hz : RCLike.im z ≠ 0 ∨ RCLike.re z < γ) : z ∈ regularityDomain T := by
  rcases hz with him | hre
  · refine ⟨|RCLike.im z|, abs_pos.mpr him, fun x x' hx ↦ hT.abs_im_mul_norm_le z hx⟩
  · refine ⟨γ - RCLike.re z, sub_pos.mpr hre, fun x x' hx ↦ hlow.sub_re_mul_norm_le z hx⟩

end SemiboundedAndRegularity

section DeficiencyAndGKN

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The deficiency subspace `M_z(T) = (ran(T - z̄ I))⊥` of `T` at `z : 𝕜`. -/
@[expose] def deficiencySubspace (T : Submodule 𝕜 (E × E)) (z : 𝕜) : Submodule 𝕜 E :=
  (ran (shift T (starRingEnd 𝕜 z))).orthogonal

/-- Definitional expansion of `PaperLib.LinearRelation.deficiencySubspace`. -/
theorem deficiencySubspace_def (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    deficiencySubspace T z = (ran (shift T (starRingEnd 𝕜 z))).orthogonal := rfl

@[simp, grind =]
theorem mem_deficiencySubspace_iff {T : Submodule 𝕜 (E × E)} {z : 𝕜} {u : E} :
    u ∈ deficiencySubspace T z ↔ (u, z • u) ∈ T.adjoint := by
  rw [deficiencySubspace_def, Submodule.mem_orthogonal, Submodule.mem_adjoint_iff]
  constructor
  · intro h a b hab
    have hmem : b - starRingEnd 𝕜 z • a ∈ ran (shift T (starRingEnd 𝕜 z)) :=
      mem_ran_iff.mpr ⟨a, pair_sub_mem_shift_iff.mpr hab⟩
    have h0 := h _ hmem
    rw [inner_sub_left, inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply] at h0
    simpa only [inner_smul_right] using h0
  · intro h w hw
    obtain ⟨a, ha⟩ := mem_ran_iff.mp hw
    rw [mem_shift_iff] at ha
    have h0 := h a (w + starRingEnd 𝕜 z • a) ha
    rw [inner_add_left, inner_smul_left, RingHomCompTriple.comp_apply, RingHom.id_apply,
      inner_smul_right] at h0
    linear_combination h0

theorem isClosed_deficiencySubspace (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    IsClosed (deficiencySubspace T z : Set E) :=
  Submodule.isClosed_orthogonal _

theorem deficiencySubspace_topologicalClosure (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    deficiencySubspace T.topologicalClosure z = deficiencySubspace T z := by
  ext u
  rw [mem_deficiencySubspace_iff, Submodule.adjoint_topologicalClosure,
    ← mem_deficiencySubspace_iff]

/-- The positive deficiency subspace `K_+(T) = ker(T† - i I)` of a complex linear relation. -/
@[expose] def deficiencyPlus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : Submodule ℂ H :=
  deficiencySubspace T Complex.I

/-- The negative deficiency subspace `K_-(T) = ker(T† + i I)` of a complex linear relation. -/
@[expose] def deficiencyMinus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : Submodule ℂ H :=
  deficiencySubspace T (-Complex.I)

@[simp, grind =]
theorem mem_deficiencyPlus_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : Submodule ℂ (H × H)} {u : H} :
    u ∈ deficiencyPlus T ↔ (u, Complex.I • u) ∈ T.adjoint :=
  mem_deficiencySubspace_iff

@[simp, grind =]
theorem mem_deficiencyMinus_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : Submodule ℂ (H × H)} {u : H} :
    u ∈ deficiencyMinus T ↔ (u, (-Complex.I) • u) ∈ T.adjoint :=
  mem_deficiencySubspace_iff

/-- The cardinal-valued deficiency index `rank_𝕜 (ran(T - z̄ I))⊥` at `z : 𝕜`.
Unlike `deficiencyIndex` (which uses `Module.finrank` and returns `0` on infinite-dimensional
deficiency subspaces), `deficiencyRank` distinguishes infinite deficiency indices from `0`. -/
@[expose] def deficiencyRank (T : Submodule 𝕜 (E × E)) (z : 𝕜) : Cardinal :=
  Module.rank 𝕜 (deficiencySubspace T z)

/-- The cardinal-valued positive deficiency index `rank_ℂ K_+(T)`. -/
@[expose] def deficiencyRankPlus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : Cardinal :=
  deficiencyRank T Complex.I

/-- The cardinal-valued negative deficiency index `rank_ℂ K_-(T)`. -/
@[expose] def deficiencyRankMinus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : Cardinal :=
  deficiencyRank T (-Complex.I)

theorem deficiencyRank_topologicalClosure (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    deficiencyRank T.topologicalClosure z = deficiencyRank T z := by
  rw [deficiencyRank, deficiencySubspace_topologicalClosure, deficiencyRank]

/-- The `ℕ`-valued finite-dimensional deficiency index `finrank_𝕜 (ran(T - z̄ I))⊥` at `z : 𝕜`.
Note that `Module.finrank` evaluates to `0` on infinite-dimensional deficiency subspaces; use
`deficiencyRank` when distinguishing infinite deficiency indices from `0`. -/
@[expose] def deficiencyIndex (T : Submodule 𝕜 (E × E)) (z : 𝕜) : ℕ :=
  Module.finrank 𝕜 (deficiencySubspace T z)

/-- The `ℕ`-valued finite-dimensional positive deficiency index `finrank_ℂ K_+(T)`.
Evaluates to `0` if `K_+(T)` is infinite-dimensional; see `deficiencyRankPlus` for the general
cardinal-valued index. -/
@[expose] def deficiencyIndexPlus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : ℕ :=
  deficiencyIndex T Complex.I

/-- The `ℕ`-valued finite-dimensional negative deficiency index `finrank_ℂ K_-(T)`.
Evaluates to `0` if `K_-(T)` is infinite-dimensional; see `deficiencyRankMinus` for the general
cardinal-valued index. -/
@[expose] def deficiencyIndexMinus {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Submodule ℂ (H × H)) : ℕ :=
  deficiencyIndex T (-Complex.I)

theorem deficiencyIndex_eq_toNat_deficiencyRank (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    deficiencyIndex T z = (deficiencyRank T z).toNat := rfl

theorem natCast_deficiencyIndex_eq_deficiencyRank (T : Submodule 𝕜 (E × E)) (z : 𝕜)
    [Module.Finite 𝕜 (deficiencySubspace T z)] :
    (deficiencyIndex T z : Cardinal) = deficiencyRank T z := by
  rw [deficiencyIndex, deficiencyRank, Module.finrank_eq_rank]

theorem deficiencyIndex_topologicalClosure (T : Submodule 𝕜 (E × E)) (z : 𝕜) :
    deficiencyIndex T.topologicalClosure z = deficiencyIndex T z := by
  rw [deficiencyIndex, deficiencySubspace_topologicalClosure, deficiencyIndex]

/-- A finite family `β : Fin d → E × E` is a `d`-element boundary-isotropic tuple modulo `T`
(a partial GKN-set for `{T, T†}`) if every `β j ∈ T†`, the family `{β j}` is linearly independent
in `T†` modulo `T`, and `[β j : β k] = 0` for all `j, k`.
Note that no dimension or maximality condition on `d` is imposed here (so `d = 0` holds vacuously);
see `IsCompleteGKNSet` for a classical GKN-set whose cardinality matches the common finite
deficiency index `d_+(T) = d_-(T)`. -/
@[expose] def IsGKNSet {d : ℕ} (T : Submodule 𝕜 (E × E)) (β : Fin d → E × E) : Prop :=
  (∀ j : Fin d, β j ∈ T.adjoint) ∧
    (∀ c : Fin d → 𝕜, (∑ j : Fin d, c j • β j) ∈ T → c = 0) ∧
    (∀ j k : Fin d, boundaryForm (𝕜 := 𝕜) (β j) (β k) = 0)

/-- A finite family `β : Fin d → H × H` is a complete (classical) GKN-set for a complex linear
relation `T` if it is a boundary-isotropic tuple in `T†` linearly independent modulo `T`
(`IsGKNSet T β`) whose length `d` equals both cardinal deficiency indices
`deficiencyRankPlus T = d` and `deficiencyRankMinus T = d` (ensuring in particular that both
deficiency subspaces are finite-dimensional of common dimension `d`). -/
@[expose] def IsCompleteGKNSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (T : Submodule ℂ (H × H)) (β : Fin d → H × H) : Prop :=
  IsGKNSet T β ∧ deficiencyRankPlus T = d ∧ deficiencyRankMinus T = d

theorem IsCompleteGKNSet.isGKNSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} {T : Submodule ℂ (H × H)} {β : Fin d → H × H} (h : IsCompleteGKNSet T β) :
    IsGKNSet T β :=
  h.1

theorem IsCompleteGKNSet.deficiencyIndexPlus_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} {T : Submodule ℂ (H × H)} {β : Fin d → H × H}
    (h : IsCompleteGKNSet T β) :
    deficiencyIndexPlus T = d := by
  simpa [deficiencyIndexPlus, deficiencyIndex_eq_toNat_deficiencyRank, deficiencyRankPlus] using
    congrArg Cardinal.toNat h.2.1

theorem IsCompleteGKNSet.deficiencyIndexMinus_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} {T : Submodule ℂ (H × H)} {β : Fin d → H × H}
    (h : IsCompleteGKNSet T β) :
    deficiencyIndexMinus T = d := by
  simpa [deficiencyIndexMinus, deficiencyIndex_eq_toNat_deficiencyRank, deficiencyRankMinus] using
    congrArg Cardinal.toNat h.2.2

/-- The boundary-condition extension `{γ ∈ T† | ∀ j, [γ : β j] = 0}` determined by `β`. -/
def gknExtension {d : ℕ} (T : Submodule 𝕜 (E × E)) (β : Fin d → E × E) : Submodule 𝕜 (E × E) where
  carrier := {γ ∈ T.adjoint | ∀ j : Fin d, boundaryForm (𝕜 := 𝕜) γ (β j) = 0}
  zero_mem' := ⟨T.adjoint.zero_mem, fun j ↦ by simp [boundaryForm]⟩
  add_mem' := by
    rintro γ₁ γ₂ ⟨h₁, hb₁⟩ ⟨h₂, hb₂⟩
    refine ⟨T.adjoint.add_mem h₁ h₂, fun j ↦ ?_⟩
    have hj1 := hb₁ j
    have hj2 := hb₂ j
    rw [boundaryForm_def] at hj1 hj2 ⊢
    dsimp only [Prod.fst_add, Prod.snd_add]
    rw [inner_add_right, inner_add_right]
    linear_combination hj1 + hj2
  smul_mem' := by
    rintro c γ ⟨h, hb⟩
    refine ⟨T.adjoint.smul_mem c h, fun j ↦ ?_⟩
    have hj := hb j
    rw [boundaryForm_def] at hj ⊢
    dsimp only [Prod.smul_fst, Prod.smul_snd]
    rw [inner_smul_right, inner_smul_right]
    linear_combination c * hj

@[grind =]
theorem mem_gknExtension_iff {d : ℕ} {T : Submodule 𝕜 (E × E)} {β : Fin d → E × E}
    {γ : E × E} :
    γ ∈ gknExtension T β ↔
      γ ∈ T.adjoint ∧ ∀ j : Fin d, boundaryForm (𝕜 := 𝕜) γ (β j) = 0 := Iff.rfl

end DeficiencyAndGKN

end PaperLib.LinearRelation
