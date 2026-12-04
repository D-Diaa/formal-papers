/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.LinearIndependent.LinearPMap.Comp
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow
public import TauCeti.LinearAlgebra.LinearPMap.Perturbation
public import TauCeti.LinearAlgebra.LinearPMap.RestrictScalars
public import TauCeti.LinearAlgebra.LinearPMap.SmulSub

import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Algebraic Perturbations, Scalar Shifts, and Scalar Restriction of Partial Linear Maps

This module develops the algebraic calculus of domain-preserving perturbations
`LinearPMap.perturb`, scalar shifts `LinearPMap.subScalar` and their domain-bundled counterparts
`LinearPMap.smulSub`, and scalar restriction `LinearPMap.restrictScalars` for partially defined
linear maps. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.LinearPMap.perturb_zero`, `PaperLib.LinearPMap.vadd_eq_perturb`,
  `PaperLib.LinearPMap.perturb_perturb`, `PaperLib.LinearPMap.perturb_right_injective`,
  `PaperLib.LinearPMap.mem_graph_perturb`: additive action laws, injectivity in the perturbation
  argument, and graph characterization of `LinearPMap.perturb`.
* `PaperLib.LinearPMap.subScalar_eq_perturb`, `PaperLib.LinearPMap.mem_ker_subScalar`,
  `PaperLib.LinearPMap.map_ker_smulSub`,
  `PaperLib.LinearPMap.smulSub_injective_iff_ker_subScalar_eq_bot`,
  `PaperLib.LinearPMap.range_smulSub_eq_range_subScalar`,
  `PaperLib.LinearPMap.mem_graph_subScalar`, `PaperLib.LinearPMap.subScalar_mono`,
  `PaperLib.LinearPMap.subScalar_le_subScalar_iff`, `PaperLib.LinearPMap.domainPow_subScalar`:
  spectral kernel, range, and graph bridges between `subScalar` and `smulSub`, order monotonicity,
  and invariance of iterated domains under scalar shifts.
* `PaperLib.LinearPMap.restrictScalars_self`, `PaperLib.LinearPMap.restrictScalars_trans`,
  `PaperLib.LinearPMap.restrictScalars_zero`, `PaperLib.LinearPMap.restrictScalars_bot`,
  `PaperLib.LinearPMap.restrictScalars_le_iff`, `PaperLib.LinearPMap.ker_restrictScalars`,
  `PaperLib.LinearPMap.domainPow_restrictScalars`, `PaperLib.LinearPMap.inverse_restrictScalars`:
  functoriality and preservation of order, kernels, iterated domains, and partial inverses under
  `restrictScalars`.
* `PaperLib.LinearPMap.exists_nontrivial_mem_ker_subScalar`,
  `PaperLib.LinearPMap.exists_nontrivial_inverse_restrictScalars_rat_int`: non-vacuity witnesses on
  `ℤ × ℤ` and `ℚ × ℚ` for eigenspace kernels of `subScalar` and partial inversion under
  `restrictScalars`.

## References

* T. Kato, *Perturbation Theory for Linear Operators* (1995), Springer,
  DOI 10.1007/978-3-642-66282-9.
* [J. Weidmann, *Linear Operators in Hilbert Spaces*][weidmann_linear] (1980), Springer,
  DOI 10.1007/978-1-4612-6027-1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space* (2012), Springer,
  DOI 10.1007/978-94-007-4753-1.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Springer New York, NY,
  DOI 10.1007/978-1-4612-0525-8.
* [N. Bourbaki, *Algebra. I. Chapters 1–3*][bourbaki1989] (1998), Springer-Verlag, Berlin,
  ISBN 3-540-64243-9.

## Tags

partial linear map, perturbation, scalar shift, restriction of scalars, unbounded operator
-/

public section

open _root_.LinearPMap (perturb_domain vadd_domain vadd_apply mem_domain_of_mem_graph
  subScalar_domain subScalar_apply mem_ker_iff smulSub_apply smulSub_apply_eq_neg_subScalar
  le_graph_iff domainPow_succ_le mem_domainPow_succ restrictScalars_apply restrictScalars_domain
  restrictScalars_graph eq_of_eq_graph inverse_graph)

namespace PaperLib.LinearPMap

section Perturb

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Evaluation of `A.perturb V` at an explicit domain-membership pair. -/
private theorem perturb_mk_apply (A : E →ₗ.[R] F) (V : A.domain →ₗ[R] F) {x : E}
    (hx : x ∈ (A.perturb V).domain) (hxA : x ∈ A.domain) :
    A.perturb V ⟨x, hx⟩ = A ⟨x, hxA⟩ + V ⟨x, hxA⟩ :=
  A.perturb_apply V ⟨x, hx⟩

/-- Perturbing a partial linear map by the zero map on its domain leaves it unchanged. -/
theorem perturb_zero (A : E →ₗ.[R] F) : A.perturb 0 = A := by
  refine _root_.LinearPMap.ext (perturb_domain A 0) fun x hf hg ↦ ?_
  rw [perturb_mk_apply A 0 hf hg, LinearMap.zero_apply, add_zero]

scoped[PaperLib.LinearPMap.Shift] attribute [simp] perturb_zero

/-- Adding a globally defined linear map via `VAdd` coincides with perturbing by its restriction
to the domain. -/
theorem vadd_eq_perturb (B : E →ₗ[R] F) (A : E →ₗ.[R] F) :
    B +ᵥ A = A.perturb (B.comp A.domain.subtype) := by
  refine _root_.LinearPMap.ext (by rw [vadd_domain, perturb_domain]) fun x hf hg ↦ ?_
  have hxA : x ∈ A.domain := vadd_domain B A ▸ hf
  rw [vadd_apply, perturb_mk_apply A _ hg hxA, LinearMap.comp_apply, Submodule.subtype_apply,
    add_comm]

/-- Iterated domain-preserving perturbations compose by adding the perturbing maps on the original
domain. -/
theorem perturb_perturb (A : E →ₗ.[R] F) (V₁ V₂ : A.domain →ₗ[R] F) :
    (A.perturb V₁).perturb (V₂.comp (LinearEquiv.ofEq _ _ (perturb_domain A V₁)).toLinearMap) =
      A.perturb (V₁ + V₂) := by
  refine _root_.LinearPMap.ext (by simp) fun x hf hg ↦ ?_
  have hxA : x ∈ A.domain := perturb_domain A (V₁ + V₂) ▸ hg
  have hx₁ : x ∈ (A.perturb V₁).domain := (perturb_domain A V₁).symm ▸ hxA
  rw [perturb_mk_apply (A.perturb V₁) _ hf hx₁, perturb_mk_apply A V₁ hx₁ hxA,
    perturb_mk_apply A (V₁ + V₂) hg hxA, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.add_apply, add_assoc]
  rfl

/-- Domain-preserving perturbation is injective in the perturbing linear map. -/
theorem perturb_right_injective (A : E →ₗ.[R] F) : Function.Injective A.perturb := by
  intro V₁ V₂ h
  ext x
  have hx₁ : (x : E) ∈ (A.perturb V₁).domain := (perturb_domain A V₁).symm ▸ x.2
  have hx₂ : (x : E) ∈ (A.perturb V₂).domain := (perturb_domain A V₂).symm ▸ x.2
  have hval := _root_.LinearPMap.congr_fun h hx₁ hx₂
  rw [perturb_mk_apply A V₁ hx₁ x.2, perturb_mk_apply A V₂ hx₂ x.2] at hval
  exact add_left_cancel hval

/-- A pair `(x, y)` lies in the graph of `A.perturb V` if and only if `x` lies in `A.domain` and
`(x, y - V x)` lies in the graph of `A`. -/
theorem mem_graph_perturb {A : E →ₗ.[R] F} {V : A.domain →ₗ[R] F} {p : E × F} :
    p ∈ (A.perturb V).graph ↔ ∃ hx : p.1 ∈ A.domain, (p.1, p.2 - V ⟨p.1, hx⟩) ∈ A.graph := by
  rcases p with ⟨x, y⟩
  constructor
  · intro hp
    have hxP : x ∈ (A.perturb V).domain := mem_domain_of_mem_graph hp
    have hxA : x ∈ A.domain := perturb_domain A V ▸ hxP
    refine ⟨hxA, (A.image_iff hxA).mp ?_⟩
    have hy : y = A.perturb V ⟨x, hxP⟩ := ((A.perturb V).image_iff hxP).mpr hp
    rw [hy, perturb_mk_apply A V hxP hxA, add_sub_cancel_right]
  · rintro ⟨hxA, hp⟩
    have hxP : x ∈ (A.perturb V).domain := (perturb_domain A V).symm ▸ hxA
    have hy : y - V ⟨x, hxA⟩ = A ⟨x, hxA⟩ := (A.image_iff hxA).mpr hp
    refine ((A.perturb V).image_iff hxP).mp ?_
    rw [perturb_mk_apply A V hxP hxA, ← hy, sub_add_cancel]

end Perturb

section SubScalar

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- Subtracting a scalar multiple of the identity coincides with perturbing by `-ω` times the
domain inclusion. -/
theorem subScalar_eq_perturb (A : E →ₗ.[R] E) (ω : R) :
    A.subScalar ω = A.perturb (-ω • A.domain.subtype) := by
  refine _root_.LinearPMap.ext (by rw [subScalar_domain, perturb_domain]) fun x hf hg ↦ ?_
  have hxA : x ∈ A.domain := subScalar_domain A ω ▸ hf
  rw [subScalar_apply, perturb_mk_apply A _ hg hxA, LinearMap.smul_apply, Submodule.subtype_apply,
    _root_.neg_smul, sub_eq_add_neg]

/-- The kernel of `A.subScalar ω` consists of the eigenvectors of `A` in `A.domain` with
eigenvalue `ω`. -/
theorem mem_ker_subScalar {A : E →ₗ.[R] E} {ω : R} {x : E} :
    x ∈ (A.subScalar ω).ker ↔ ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = ω • x := by
  rw [mem_ker_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl, hy0⟩
    rw [subScalar_apply, sub_eq_zero] at hy0
    exact ⟨subScalar_domain A ω ▸ hy, hy0⟩
  · rintro ⟨hx, hAx⟩
    refine ⟨⟨x, (subScalar_domain A ω).symm ▸ hx⟩, rfl, ?_⟩
    rw [subScalar_apply, hAx, sub_self]

/-- Pushing the kernel of the domain-bundled shift `A.smulSub c` forward into `E` yields the
kernel of `A.subScalar c`. -/
theorem map_ker_smulSub (c : R) (A : E →ₗ.[R] E) :
    (LinearMap.ker (A.smulSub c)).map A.domain.subtype = (A.subScalar c).ker := by
  ext x
  rw [Submodule.mem_map, mem_ker_subScalar]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [LinearMap.mem_ker, smulSub_apply, sub_eq_zero] at hy
    exact ⟨y.2, hy.symm⟩
  · rintro ⟨hx, hAx⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker, smulSub_apply, Submodule.coe_mk, hAx, sub_self]

/-- The domain-bundled shift `A.smulSub c` is injective if and only if `A.subScalar c` has trivial
kernel. -/
theorem smulSub_injective_iff_ker_subScalar_eq_bot (c : R) (A : E →ₗ.[R] E) :
    Function.Injective (A.smulSub c) ↔ (A.subScalar c).ker = ⊥ := by
  rw [← LinearMap.ker_eq_bot, ← map_ker_smulSub c A]
  simp [Submodule.eq_bot_iff]

/-- The range of the domain-bundled shift `A.smulSub c` equals the range of `A.subScalar c`. -/
theorem range_smulSub_eq_range_subScalar (c : R) (A : E →ₗ.[R] E) :
    LinearMap.range (A.smulSub c) = range (A.subScalar c) := by
  ext y
  rw [LinearMap.mem_range, mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨-⟨x, (subScalar_domain A c).symm ▸ x.2⟩, ?_⟩
    rw [_root_.LinearPMap.map_neg, ← smulSub_apply_eq_neg_subScalar]
  · rintro ⟨x, rfl⟩
    refine ⟨-⟨x, subScalar_domain A c ▸ x.2⟩, ?_⟩
    rw [_root_.map_neg, smulSub_apply_eq_neg_subScalar, neg_neg]

/-- A pair `(x, y)` lies in the graph of `A.subScalar ω` if and only if `(x, y + ω • x)` lies in
the graph of `A`. -/
theorem mem_graph_subScalar {A : E →ₗ.[R] E} {ω : R} {p : E × E} :
    p ∈ (A.subScalar ω).graph ↔ (p.1, p.2 + ω • p.1) ∈ A.graph := by
  rw [subScalar_eq_perturb, mem_graph_perturb]
  constructor
  · rintro ⟨hx, hp⟩
    simpa [sub_eq_add_neg] using hp
  · intro hp
    refine ⟨A.mem_domain_of_mem_graph hp, ?_⟩
    simpa [sub_eq_add_neg] using hp

/-- Scalar shifts preserve the extension order on partial linear maps. -/
theorem subScalar_mono {A B : E →ₗ.[R] E} {ω : R} (h : A ≤ B) :
    A.subScalar ω ≤ B.subScalar ω := by
  rw [← le_graph_iff] at h ⊢
  intro p hp
  rw [mem_graph_subScalar] at hp ⊢
  exact h hp

/-- Shifting two partial linear maps by the same scalar preserves and reflects the extension order.
-/
theorem subScalar_le_subScalar_iff {A B : E →ₗ.[R] E} {ω : R} :
    A.subScalar ω ≤ B.subScalar ω ↔ A ≤ B :=
  ⟨fun h ↦ by simpa using subScalar_mono (ω := -ω) h, subScalar_mono⟩

scoped[PaperLib.LinearPMap.Shift] attribute [simp] subScalar_le_subScalar_iff

/-- Scalar shifts leave all iterated domains `D(A^n)` unchanged. -/
theorem domainPow_subScalar (A : E →ₗ.[R] E) (ω : R) (n : ℕ) :
    (A.subScalar ω).domainPow n = A.domainPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    constructor
    · intro hx
      have hx_prev : x ∈ A.domainPow n := ih ▸ domainPow_succ_le (A.subScalar ω) n hx
      obtain ⟨hxd, hAx⟩ := mem_domainPow_succ.mp hx
      rw [ih, subScalar_apply] at hAx
      refine mem_domainPow_succ.mpr ⟨subScalar_domain A ω ▸ hxd, ?_⟩
      simpa using (A.domainPow n).add_mem hAx ((A.domainPow n).smul_mem ω hx_prev)
    · intro hx
      have hx_prev : x ∈ A.domainPow n := domainPow_succ_le A n hx
      obtain ⟨hxd, hAx⟩ := mem_domainPow_succ.mp hx
      refine mem_domainPow_succ.mpr ⟨(subScalar_domain A ω).symm ▸ hxd, ?_⟩
      rw [ih, subScalar_apply]
      exact (A.domainPow n).sub_mem hAx ((A.domainPow n).smul_mem ω hx_prev)

scoped[PaperLib.LinearPMap.Shift] attribute [simp] domainPow_subScalar

end SubScalar

section RestrictScalarsSelf

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Restricting scalars of an `R`-linear partial map to `R` itself is the identity. -/
theorem restrictScalars_self (A : E →ₗ.[R] F) : A.restrictScalars R = A := by
  refine _root_.LinearPMap.ext (by simp) fun x hf hg ↦ ?_
  rw [restrictScalars_apply]

scoped[PaperLib.LinearPMap.Shift] attribute [simp] restrictScalars_self

end RestrictScalarsSelf

section RestrictScalarsTrans

variable (S T : Type*) {R E F : Type*} [Ring R] [Ring T] [Ring S]
  [AddCommGroup E] [AddCommGroup F]
  [Module R E] [Module R F] [Module T E] [Module T F] [Module S E] [Module S F]
  [SMul T R] [SMul S T] [SMul S R]
  [IsScalarTower T R E] [IsScalarTower T R F]
  [IsScalarTower S T E] [IsScalarTower S T F]
  [IsScalarTower S R E] [IsScalarTower S R F]

/-- Successive restrictions of scalars along nested scalar towers compose to a single restriction.
-/
theorem restrictScalars_trans (A : E →ₗ.[R] F) :
    (A.restrictScalars T).restrictScalars S = A.restrictScalars S := by
  refine _root_.LinearPMap.ext (by simp) fun x hf hg ↦ ?_
  simp only [restrictScalars_apply]

end RestrictScalarsTrans

section RestrictScalars

variable (S : Type*) {R E F : Type*} [Ring R] [Ring S] [AddCommGroup E] [AddCommGroup F]
  [Module R E] [Module R F] [Module S E] [Module S F] [SMul S R]
  [IsScalarTower S R E] [IsScalarTower S R F]

/-- Restricting scalars preserves the everywhere-defined zero partial linear map. -/
theorem restrictScalars_zero : (0 : E →ₗ.[R] F).restrictScalars S = 0 := by
  refine _root_.LinearPMap.ext (by simp) fun x hf hg ↦ ?_
  simp only [restrictScalars_apply, _root_.LinearPMap.zero_apply]

scoped[PaperLib.LinearPMap.Shift] attribute [simp] restrictScalars_zero

/-- Restricting scalars preserves the bottom partial linear map defined on `{0}`. -/
theorem restrictScalars_bot : (⊥ : E →ₗ.[R] F).restrictScalars S = ⊥ := by
  refine _root_.LinearPMap.ext ?_ fun x hf hg ↦ ?_
  · rw [restrictScalars_domain]
    exact Submodule.restrictScalars_bot S R E
  · have hx0 : x = 0 := (Submodule.mem_bot S).mp hg
    subst hx0
    exact ((⊥ : E →ₗ.[R] F).restrictScalars S).map_zero.trans (⊥ : E →ₗ.[S] F).map_zero.symm

scoped[PaperLib.LinearPMap.Shift] attribute [simp] restrictScalars_bot

/-- Restriction of scalars preserves and reflects the extension order on partial linear maps. -/
theorem restrictScalars_le_iff {A B : E →ₗ.[R] F} :
    A.restrictScalars S ≤ B.restrictScalars S ↔ A ≤ B := by
  rw [← le_graph_iff, ← le_graph_iff, restrictScalars_graph, restrictScalars_graph,
    Submodule.restrictScalars_le]

scoped[PaperLib.LinearPMap.Shift] attribute [simp] restrictScalars_le_iff

/-- The kernel of a scalar-restricted partial linear map is the scalar restriction of its kernel. -/
theorem ker_restrictScalars (A : E →ₗ.[R] F) :
    (A.restrictScalars S).ker = A.ker.restrictScalars S := by
  ext x
  simp only [Submodule.restrictScalars_mem, mem_ker_iff]
  constructor
  · rintro ⟨y, rfl, hy⟩
    rw [restrictScalars_apply] at hy
    exact ⟨⟨y, (A.mem_restrictScalars_domain S).mp y.2⟩, rfl, hy⟩
  · rintro ⟨y, rfl, hy⟩
    refine ⟨⟨y, (A.mem_restrictScalars_domain S).mpr y.2⟩, rfl, ?_⟩
    rw [restrictScalars_apply]
    exact hy

scoped[PaperLib.LinearPMap.Shift] attribute [simp] ker_restrictScalars

/-- For an injective partial linear map (`A.ker = ⊥`), partial inversion commutes with restriction
of scalars. -/
theorem inverse_restrictScalars {A : E →ₗ.[R] F} (hA : A.ker = ⊥) :
    (A.restrictScalars S).inverse = A.inverse.restrictScalars S := by
  have hAS : (A.restrictScalars S).ker = ⊥ := by
    rw [ker_restrictScalars, hA, Submodule.restrictScalars_bot]
  apply eq_of_eq_graph
  rw [inverse_graph hAS, restrictScalars_graph, restrictScalars_graph, inverse_graph hA]
  ext ⟨y, x⟩
  simp

end RestrictScalars

section RestrictScalarsDomainPow

variable (S : Type*) {R E : Type*} [Ring R] [Ring S] [AddCommGroup E]
  [Module R E] [Module S E] [SMul S R] [IsScalarTower S R E]

/-- Iterated domains commute with restriction of scalars. -/
theorem domainPow_restrictScalars (A : E →ₗ.[R] E) (n : ℕ) :
    (A.restrictScalars S).domainPow n = (A.domainPow n).restrictScalars S := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext x
    simp only [mem_domainPow_succ, Submodule.restrictScalars_mem, ih]
    constructor
    · rintro ⟨hx, hAx⟩
      rw [restrictScalars_apply] at hAx
      exact ⟨(A.mem_restrictScalars_domain S).mp hx, hAx⟩
    · rintro ⟨hx, hAx⟩
      refine ⟨(A.mem_restrictScalars_domain S).mpr hx, ?_⟩
      rw [restrictScalars_apply]
      exact hAx

scoped[PaperLib.LinearPMap.Shift] attribute [simp] domainPow_restrictScalars

end RestrictScalarsDomainPow

section NonVacuity

/-- Non-vacuity witness on `ℤ × ℤ` exhibiting a partial linear map on a proper nontrivial domain
with a nonzero eigenvector `(1, 0) ∈ (A.subScalar 2).ker`, together with negative witnesses both
outside the domain and at a non-eigenvalue shift. -/
theorem exists_nontrivial_mem_ker_subScalar :
    ∃ (A : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ)) (x : ℤ × ℤ),
      A.domain ≠ ⊥ ∧ A.domain ≠ ⊤ ∧ x ≠ 0 ∧
        x ∈ (A.subScalar 2).ker ∧ (0, 1) ∉ (A.subScalar 2).ker ∧
        x ∉ (A.subScalar 3).ker := by
  let p : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let A : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ) := (2 • (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ))).toPMap p
  refine ⟨A, (1, 0), ?_, ?_, by decide, ?_, ?_, ?_⟩
  · intro hbot
    have hmem : ((1 : ℤ), (0 : ℤ)) ∈ A.domain := by simp [A, p]
    rw [hbot, Submodule.mem_bot] at hmem
    simp at hmem
  · intro htop
    have hmem : ((0 : ℤ), (1 : ℤ)) ∈ A.domain := htop ▸ Submodule.mem_top
    simp [A, p] at hmem
  · rw [mem_ker_subScalar]
    exact ⟨by simp [A, p], by simp [A]⟩
  · rw [mem_ker_subScalar]
    rintro ⟨hx, -⟩
    simp [A, p] at hx
  · rw [mem_ker_subScalar]
    rintro ⟨hx, hAx⟩
    simp [A] at hAx

/-- Non-vacuity witness on `ℚ × ℚ` over `ℚ` restricted to `ℤ`, exercising `inverse_restrictScalars`
on an injective partial linear map with proper nontrivial domain. -/
theorem exists_nontrivial_inverse_restrictScalars_rat_int :
    ∃ A : (ℚ × ℚ) →ₗ.[ℚ] (ℚ × ℚ),
      A.domain ≠ ⊥ ∧ A.domain ≠ ⊤ ∧ A.ker = ⊥ ∧
        (A.restrictScalars ℤ).inverse = A.inverse.restrictScalars ℤ := by
  let p : Submodule ℚ (ℚ × ℚ) := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
  let A : (ℚ × ℚ) →ₗ.[ℚ] (ℚ × ℚ) := ((2 : ℚ) • (LinearMap.id : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))).toPMap p
  have hker : A.ker = ⊥ := by
    rw [LinearMap.toPMap_ker, eq_bot_iff]
    rintro ⟨a, b⟩ ⟨-, hab⟩
    have hab0 : (2 : ℚ) • (a, b) = 0 := hab
    exact (Submodule.mem_bot ℚ).mpr ((smul_eq_zero.mp hab0).resolve_left (by norm_num))
  refine ⟨A, ?_, ?_, hker, inverse_restrictScalars ℤ hker⟩
  · intro hbot
    have hmem : ((1 : ℚ), (0 : ℚ)) ∈ A.domain := by simp [A, p]
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (Prod.mk.inj hmem).1
  · intro htop
    have hmem : ((0 : ℚ), (1 : ℚ)) ∈ A.domain := htop ▸ Submodule.mem_top
    simp [A, p] at hmem

end NonVacuity

end PaperLib.LinearPMap
