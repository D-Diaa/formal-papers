/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralCalculus

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift

/-!
# Quadratic-Form Commutators and Rescaled Resolvent Commutator Identities

This module develops quadratic-form commutators `LinearPMap.IsFormCommutator`, bounded iterated
commutators `LinearPMap.HasBoundedIteratedCommutators`, bounded inverses of lower-semibounded
self-adjoint operators (`LinearPMap.lowerSemiboundedOneInv`), rescaled resolvents
`LinearPMap.rescaledResolvent`, domain preservation for off-real rescaled resolvents, and the
iterated resolvent commutator expansion `LinearPMap.iterated_commutator_rescaledResolvent`.

## Main declarations

* `LinearPMap.IsFormCommutator`, `LinearPMap.isFormCommutator_def`,
  `LinearPMap.isFormCommutator_iff_of_isSelfAdjoint`, `LinearPMap.isFormCommutator_toPMap_top_iff`,
  `LinearPMap.HasBoundedIteratedCommutators`, `LinearPMap.hasBoundedIteratedCommutators_def`,
  `LinearPMap.hasBoundedIteratedCommutators_iff`.
* `LinearPMap.lowerSemiboundedOneInv`, `LinearPMap.isSelfAdjoint_lowerSemiboundedOneInv`,
  `LinearPMap.norm_lowerSemiboundedOneInv_le_one`, `LinearPMap.lowerSemiboundedOneInv_mem_domain`,
  `LinearPMap.apply_lowerSemiboundedOneInv`, `LinearPMap.lowerSemiboundedOneInv_apply`.
* `HelfferSjostrand.rescaledResolventSymbol`, `HelfferSjostrand.rescaledResolventSymbol_apply`,
  `LinearPMap.rescaledResolvent`, `LinearPMap.rescaledResolvent_mem_domain_of_isSelfAdjoint`,
  `LinearPMap.commutator_rescaledResolvent_of_isSelfAdjoint`,
  `LinearPMap.commutator_rescaledResolvent_clm`, `LinearPMap.iterated_commutator_rescaledResolvent`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal BigOperators

namespace HelfferSjostrand

/-- The bounded Borel resolvent symbol `λ ↦ (z - (λ - a) / s)⁻¹` on `ℝ` for `0 < s` and
`z.im ≠ 0`. -/
def rescaledResolventSymbol (a s : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    TauCeti.BoundedBorelFunction ℝ :=
  TauCeti.BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ (z - (((r - a) / s : ℝ) : ℂ))⁻¹)
    ((continuous_const.sub (Complex.continuous_ofReal.comp
      ((continuous_id.sub continuous_const).div_const s))).inv₀ fun r h0 ↦
      hz <| by simpa using congrArg Complex.im h0).measurable
    ⟨|z.im|⁻¹, inv_nonneg.2 (abs_nonneg _), fun r ↦ by
      rw [norm_inv]
      refine inv_anti₀ (abs_pos.2 hz) ?_
      simpa using Complex.abs_im_le_norm (z - (((r - a) / s : ℝ) : ℂ))⟩

@[simp]
theorem rescaledResolventSymbol_apply (a s : ℝ) (z : ℂ) (hz : z.im ≠ 0) (r : ℝ) :
    rescaledResolventSymbol a s z hz r = (z - (((r - a) / s : ℝ) : ℂ))⁻¹ :=
  TauCeti.BoundedBorelFunction.ofFunction_apply ..

end HelfferSjostrand

namespace LinearPMap

section FormCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma lpMap_congr_fun {A B : E →ₗ.[ℂ] E} (h : A = B) {x : E} (hxA : x ∈ A.domain)
    (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst h; rfl

/-- A bounded operator `C : E →L[ℂ] E` is the **quadratic-form commutator** `[A, X]` of two
partially defined operators `A, X : E →ₗ.[ℂ] E` if for all `u ∈ D(A†) ∩ D(X)` and
`v ∈ D(A) ∩ D(X)`, `⟪u, C v⟫_ℂ = ⟪A† u, X v⟫_ℂ - ⟪X u, A v⟫_ℂ`. -/
def IsFormCommutator (A X : E →ₗ.[ℂ] E) (C : E →L[ℂ] E) : Prop :=
  ∀ (u v : E) (huA : u ∈ A†.domain) (huX : u ∈ X.domain)
    (hvA : v ∈ A.domain) (hvX : v ∈ X.domain),
    ⟪u, C v⟫_ℂ = ⟪A† ⟨u, huA⟩, X ⟨v, hvX⟩⟫_ℂ - ⟪X ⟨u, huX⟩, A ⟨v, hvA⟩⟫_ℂ

theorem isFormCommutator_def (A X : E →ₗ.[ℂ] E) (C : E →L[ℂ] E) :
    IsFormCommutator A X C ↔
      ∀ (u v : E) (huA : u ∈ A†.domain) (huX : u ∈ X.domain)
        (hvA : v ∈ A.domain) (hvX : v ∈ X.domain),
        ⟪u, C v⟫_ℂ = ⟪A† ⟨u, huA⟩, X ⟨v, hvX⟩⟫_ℂ - ⟪X ⟨u, huX⟩, A ⟨v, hvA⟩⟫_ℂ :=
  by rfl

/-- Characterization of `IsFormCommutator A X C` when `A` is self-adjoint. -/
theorem isFormCommutator_iff_of_isSelfAdjoint {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (X : E →ₗ.[ℂ] E) (C : E →L[ℂ] E) :
    IsFormCommutator A X C ↔
      ∀ (u v : E) (huA : u ∈ A.domain) (huX : u ∈ X.domain)
        (hvA : v ∈ A.domain) (hvX : v ∈ X.domain),
        ⟪u, C v⟫_ℂ = ⟪A ⟨u, huA⟩, X ⟨v, hvX⟩⟫_ℂ - ⟪X ⟨u, huX⟩, A ⟨v, hvA⟩⟫_ℂ := by
  have hAeq : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  refine ⟨fun h u v huA huX hvA hvX ↦ ?_, fun h u v huA huX hvA hvX ↦ ?_⟩
  · have huA' : u ∈ A†.domain := hAeq.symm ▸ huA
    simpa only [lpMap_congr_fun hAeq huA' huA] using h u v huA' huX hvA hvX
  · have huA' : u ∈ A.domain := hAeq ▸ huA
    simpa only [lpMap_congr_fun hAeq huA huA'] using h u v huA' huX hvA hvX

/-- Characterization of `IsFormCommutator` when the first operator is a globally defined bounded
operator `(B : E →ₗ[ℂ] E).toPMap ⊤`. -/
theorem isFormCommutator_toPMap_top_iff (B : E →L[ℂ] E) (X : E →ₗ.[ℂ] E)
    (C : E →L[ℂ] E) :
    IsFormCommutator ((B : E →ₗ[ℂ] E).toPMap ⊤) X C ↔
      ∀ (u v : E) (huX : u ∈ X.domain) (hvX : v ∈ X.domain),
        ⟪u, C v⟫_ℂ =
          ⟪ContinuousLinearMap.adjoint B u, X ⟨v, hvX⟩⟫_ℂ - ⟪X ⟨u, huX⟩, B v⟫_ℂ := by
  have hdn : Dense ((⊤ : Submodule ℂ E) : Set E) := by
    rw [Submodule.top_coe]; exact dense_univ
  have hadj : ((B : E →ₗ[ℂ] E).toPMap ⊤)† =
      ((ContinuousLinearMap.adjoint B : E →ₗ[ℂ] E).toPMap ⊤) :=
    ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense B hdn
  refine ⟨fun h u v huX hvX ↦ ?_, fun h u v _ huX hvA hvX ↦ ?_⟩
  · have huA : u ∈ ((B : E →ₗ[ℂ] E).toPMap ⊤)†.domain := by
      rw [hadj, LinearMap.toPMap_domain]; exact Submodule.mem_top
    have hvA : v ∈ ((B : E →ₗ[ℂ] E).toPMap ⊤).domain := Submodule.mem_top
    have hval : ((B : E →ₗ[ℂ] E).toPMap ⊤)† ⟨u, huA⟩ = ContinuousLinearMap.adjoint B u :=
      (lpMap_congr_fun hadj huA Submodule.mem_top).trans (LinearMap.toPMap_apply _ _ _)
    have hval2 : ((B : E →ₗ[ℂ] E).toPMap ⊤) ⟨v, hvA⟩ = B v := LinearMap.toPMap_apply _ _ _
    rw [← hval, ← hval2]
    exact h u v huA huX hvA hvX
  · have huA : u ∈ ((B : E →ₗ[ℂ] E).toPMap ⊤)†.domain := by
      rw [hadj, LinearMap.toPMap_domain]; exact Submodule.mem_top
    have hval : ((B : E →ₗ[ℂ] E).toPMap ⊤)† ⟨u, huA⟩ = ContinuousLinearMap.adjoint B u :=
      (lpMap_congr_fun hadj huA Submodule.mem_top).trans (LinearMap.toPMap_apply _ _ _)
    have hval2 : ((B : E →ₗ[ℂ] E).toPMap ⊤) ⟨v, hvA⟩ = B v := LinearMap.toPMap_apply _ _ _
    rw [hval, hval2]
    exact h u v huX hvX

/-- `HasBoundedIteratedCommutators A X n B` asserts that `B 1 = [A, X]` as a quadratic form and
each successive commutator `B (k + 1) = [B k, X]` for `1 ≤ k < n` is a bounded operator in the
quadratic-form sense. -/
def HasBoundedIteratedCommutators (A X : E →ₗ.[ℂ] E) (n : ℕ)
    (B : ℕ → (E →L[ℂ] E)) : Prop :=
  IsFormCommutator A X (B 1) ∧
    ∀ k : ℕ, 1 ≤ k → k < n → IsFormCommutator ((B k : E →ₗ[ℂ] E).toPMap ⊤) X (B (k + 1))

theorem hasBoundedIteratedCommutators_def (A X : E →ₗ.[ℂ] E) (n : ℕ)
    (B : ℕ → (E →L[ℂ] E)) :
    HasBoundedIteratedCommutators A X n B ↔
      IsFormCommutator A X (B 1) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → IsFormCommutator ((B k : E →ₗ[ℂ] E).toPMap ⊤) X (B (k + 1)) :=
  by rfl

@[simp, grind =]
theorem hasBoundedIteratedCommutators_iff (A X : E →ₗ.[ℂ] E) (n : ℕ)
    (B : ℕ → (E →L[ℂ] E)) :
    HasBoundedIteratedCommutators A X n B ↔
      IsFormCommutator A X (B 1) ∧
        ∀ k : ℕ, 1 ≤ k → k < n → IsFormCommutator ((B k : E →ₗ[ℂ] E).toPMap ⊤) X (B (k + 1)) :=
  by rfl

theorem HasBoundedIteratedCommutators.mono {A X : E →ₗ.[ℂ] E} {m n : ℕ}
    {B : ℕ → (E →L[ℂ] E)} (hmn : m ≤ n) (h : HasBoundedIteratedCommutators A X n B) :
    HasBoundedIteratedCommutators A X m B :=
  ⟨h.1, fun k hk1 hkm ↦ h.2 k hk1 (hkm.trans_le hmn)⟩

theorem HasBoundedIteratedCommutators.adjoint_clm {W : E →L[ℂ] E} {X : E →ₗ.[ℂ] E} {n : ℕ}
    {B : ℕ → (E →L[ℂ] E)} (h : HasBoundedIteratedCommutators ((W : E →ₗ[ℂ] E).toPMap ⊤) X n B) :
    HasBoundedIteratedCommutators ((ContinuousLinearMap.adjoint W : E →ₗ[ℂ] E).toPMap ⊤) X n
      (fun k ↦ (-1 : ℂ) ^ k • ContinuousLinearMap.adjoint (B k)) := by
  refine ⟨?_, fun k hk1 hkn ↦ ?_⟩
  · rw [isFormCommutator_toPMap_top_iff]
    intro u v huX hvX
    have h1 := (isFormCommutator_toPMap_top_iff W X (B 1)).mp h.1 v u hvX huX
    have hconj : ⟪(B 1) u, v⟫_ℂ =
        ⟪X ⟨u, huX⟩, ContinuousLinearMap.adjoint W v⟫_ℂ - ⟪W u, X ⟨v, hvX⟩ ⟫_ℂ := by
      calc ⟪(B 1) u, v⟫_ℂ
          = starRingEnd ℂ ⟪v, (B 1) u⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ (⟪ContinuousLinearMap.adjoint W v, X ⟨u, huX⟩ ⟫_ℂ -
              ⟪X ⟨v, hvX⟩, W u⟫_ℂ) := by rw [h1]
        _ = starRingEnd ℂ ⟪ContinuousLinearMap.adjoint W v, X ⟨u, huX⟩ ⟫_ℂ -
              starRingEnd ℂ ⟪X ⟨v, hvX⟩, W u⟫_ℂ := _root_.map_sub _ _ _
        _ = ⟪X ⟨u, huX⟩, ContinuousLinearMap.adjoint W v⟫_ℂ - ⟪W u, X ⟨v, hvX⟩ ⟫_ℂ := by
            rw [inner_conj_symm, inner_conj_symm]
    rw [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_adjoint, hconj]
    ring
  · rw [isFormCommutator_toPMap_top_iff]
    intro u v huX hvX
    have hk := (isFormCommutator_toPMap_top_iff (B k) X (B (k + 1))).mp
      (h.2 k hk1 hkn) v u hvX huX
    have hconj : ⟪(B (k + 1)) u, v⟫_ℂ =
        ⟪X ⟨u, huX⟩, ContinuousLinearMap.adjoint (B k) v⟫_ℂ - ⟪(B k) u, X ⟨v, hvX⟩ ⟫_ℂ := by
      calc ⟪(B (k + 1)) u, v⟫_ℂ
          = starRingEnd ℂ ⟪v, (B (k + 1)) u⟫_ℂ := (inner_conj_symm _ _).symm
        _ = starRingEnd ℂ (⟪ContinuousLinearMap.adjoint (B k) v, X ⟨u, huX⟩ ⟫_ℂ -
              ⟪X ⟨v, hvX⟩, (B k) u⟫_ℂ) := by rw [hk]
        _ = starRingEnd ℂ ⟪ContinuousLinearMap.adjoint (B k) v, X ⟨u, huX⟩ ⟫_ℂ -
              starRingEnd ℂ ⟪X ⟨v, hvX⟩, (B k) u⟫_ℂ := _root_.map_sub _ _ _
        _ = ⟪X ⟨u, huX⟩, ContinuousLinearMap.adjoint (B k) v⟫_ℂ - ⟪(B k) u, X ⟨v, hvX⟩ ⟫_ℂ := by
            rw [inner_conj_symm, inner_conj_symm]
    have hadj_smul :
        ContinuousLinearMap.adjoint ((-1 : ℂ) ^ k • ContinuousLinearMap.adjoint (B k)) =
        (-1 : ℂ) ^ k • B k := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
        star_smul, star_star, RCLike.star_def, ← Complex.ofReal_one, ← Complex.ofReal_neg,
        ← Complex.ofReal_pow, Complex.conj_ofReal]
    rw [_root_.smul_apply, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      hadj_smul, _root_.smul_apply, inner_smul_left, _root_.smul_apply, inner_smul_right,
      hconj]
    have hsign : (starRingEnd ℂ) ((-1 : ℂ) ^ k) = (-1 : ℂ) ^ k := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_neg, ← Complex.ofReal_pow, Complex.conj_ofReal]
    rw [hsign, pow_succ]
    ring

end FormCommutator

/-! ### Bounded inverse of operators bounded below by `1` and rescaled resolvents -/

section LowerBoundInvAndResolvent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma isSelfAdjoint_subScalar_one {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (LinearPMap.subScalar X (1 : ℂ)) := by
  let B : E →L[ℂ] E := (-1 : ℂ) • ContinuousLinearMap.id ℂ E
  have heq : LinearPMap.subScalar X (1 : ℂ) = (B : E →ₗ[ℂ] E) +ᵥ X := by
    refine LinearPMap.ext (by simp) fun x hx hy ↦ ?_
    rw [LinearPMap.subScalar_apply, LinearPMap.vadd_apply]
    have hXeq : X ⟨x, (LinearPMap.subScalar_domain X 1) ▸ hx⟩ =
        X ⟨x, (LinearPMap.vadd_domain (B : E →ₗ[ℂ] E) X) ▸ hy⟩ := rfl
    rw [hXeq]
    simp only [B, ContinuousLinearMap.coe_coe, FunLike.coe_smul, ContinuousLinearMap.coe_id',
      Pi.smul_apply, id_eq]
    module
  rw [heq]
  refine LinearPMap.isSelfAdjoint_perturb_bounded hX ?_
  rw [ContinuousLinearMap.isSelfAdjoint_iff', ← ContinuousLinearMap.star_eq_adjoint, star_smul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]
  simp only [B, star_neg, star_one]

omit [CompleteSpace E] in
private lemma isNonnegative_subScalar_one {X : E →ₗ.[ℂ] E}
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) :
    (LinearPMap.subScalar X (1 : ℂ)).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]
  intro x
  let x' : X.domain := ⟨(x : E), (LinearPMap.subScalar_domain X 1) ▸ x.2⟩
  have hx : LinearPMap.subScalar X (1 : ℂ) x = X x' - (x : E) := by
    rw [LinearPMap.subScalar_apply, one_smul]
  rw [hx, inner_sub_right, _root_.map_sub, inner_self_eq_norm_sq_to_K]
  have h1 : ‖(x : E)‖ ^ 2 ≤ RCLike.re ⟪(x : E), X x'⟫_ℂ := hX1 x'
  simp only [RCLike.re_to_complex, sub_nonneg] at h1 ⊢
  norm_cast

/-- The bounded self-adjoint inverse `X⁻¹` of a self-adjoint operator `X` bounded below by `1`
(`‖u‖^2 ≤ Re ⟪u, X u⟫`), constructed as `-(X - 1).resolvent (-1)`. -/
def lowerSemiboundedOneInv (X : E →ₗ.[ℂ] E) (_hX : IsSelfAdjoint X)
    (_hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) : E →L[ℂ] E :=
  -(LinearPMap.subScalar X (1 : ℂ)).resolvent (-1)

theorem lowerSemiboundedOneInv_def (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) :
    lowerSemiboundedOneInv X hX hX1 = -(LinearPMap.subScalar X (1 : ℂ)).resolvent (-1) :=
  by rfl

theorem lowerSemiboundedOneInv_nonneg (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) :
    0 ≤ lowerSemiboundedOneInv X hX hX1 := by
  rw [lowerSemiboundedOneInv_def]
  simpa using (isNonnegative_subScalar_one hX1).neg_resolvent_neg_ofReal_nonneg
    (isSelfAdjoint_subScalar_one hX) zero_lt_one

theorem isSelfAdjoint_lowerSemiboundedOneInv (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) :
    IsSelfAdjoint (lowerSemiboundedOneInv X hX hX1) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (lowerSemiboundedOneInv_nonneg X hX hX1)).isSelfAdjoint

theorem norm_lowerSemiboundedOneInv_le_one (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) :
    ‖lowerSemiboundedOneInv X hX hX1‖ ≤ 1 := by
  rw [lowerSemiboundedOneInv_def, norm_neg]
  simpa using (isNonnegative_subScalar_one hX1).norm_resolvent_neg_ofReal_le
    (isSelfAdjoint_subScalar_one hX) zero_lt_one

theorem lowerSemiboundedOneInv_mem_domain (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) (u : E) :
    lowerSemiboundedOneInv X hX hX1 u ∈ X.domain := by
  have hmem := (isNonnegative_subScalar_one hX1).neg_ofReal_mem_resolventSet
    (isSelfAdjoint_subScalar_one hX) zero_lt_one
  simp only [Complex.ofReal_one] at hmem
  rw [lowerSemiboundedOneInv_def, _root_.neg_apply]
  exact X.domain.neg_mem
    ((LinearPMap.subScalar_domain X 1) ▸ LinearPMap.resolvent_mem_domain hmem u)

theorem apply_lowerSemiboundedOneInv (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    (u : E) (hu : lowerSemiboundedOneInv X hX hX1 u ∈ X.domain) :
    X ⟨lowerSemiboundedOneInv X hX hX1 u, hu⟩ = u := by
  set Y := LinearPMap.subScalar X (1 : ℂ)
  have hmem : (-1 : ℂ) ∈ Y.resolventSet := by
    have h := (isNonnegative_subScalar_one hX1).neg_ofReal_mem_resolventSet
      (isSelfAdjoint_subScalar_one hX) zero_lt_one
    simpa only [Complex.ofReal_one] using h
  have hdom : Y.resolvent (-1) u ∈ Y.domain := LinearPMap.resolvent_mem_domain hmem u
  have hsol := LinearPMap.smul_sub_apply_resolvent hmem u
  rw [LinearPMap.subScalar_apply] at hsol
  have hXdom : Y.resolvent (-1) u ∈ X.domain := (LinearPMap.subScalar_domain X 1) ▸ hdom
  have hneg_eq : (⟨lowerSemiboundedOneInv X hX hX1 u, hu⟩ : X.domain) =
      -⟨Y.resolvent (-1) u, hXdom⟩ := Subtype.ext rfl
  rw [hneg_eq, X.map_neg]
  have hnegX : -X ⟨Y.resolvent (-1) u, hXdom⟩ =
      (-1 : ℂ) • Y.resolvent (-1) u -
        (X ⟨Y.resolvent (-1) u, hXdom⟩ - (1 : ℂ) • Y.resolvent (-1) u) := by
    module
  rw [hnegX]
  exact hsol

theorem lowerSemiboundedOneInv_apply (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ) (u : X.domain) :
    lowerSemiboundedOneInv X hX hX1 (X u) = (u : E) := by
  set Y := LinearPMap.subScalar X (1 : ℂ)
  have hmem : (-1 : ℂ) ∈ Y.resolventSet := by
    have h := (isNonnegative_subScalar_one hX1).neg_ofReal_mem_resolventSet
      (isSelfAdjoint_subScalar_one hX) zero_lt_one
    simpa only [Complex.ofReal_one] using h
  have huY : (u : E) ∈ Y.domain := (LinearPMap.subScalar_domain X 1).symm ▸ u.2
  have hsol := LinearPMap.resolvent_smul_sub_apply hmem ⟨(u : E), huY⟩
  rw [LinearPMap.subScalar_apply] at hsol
  have hnegX : (-1 : ℂ) • (u : E) - (X u - (1 : ℂ) • (u : E)) = -X u := by module
  rw [hnegX, ContinuousLinearMap.map_neg] at hsol
  rw [lowerSemiboundedOneInv_def, _root_.neg_apply]
  exact hsol

/-- The resolvent `(z - s⁻¹ (X - a))⁻¹` of the affinely rescaled self-adjoint operator
`s⁻¹ (X - a)` at `z : ℂ` (totalized to `0` when `s ≤ 0` or `z.im = 0`). -/
def rescaledResolvent (X : E →ₗ.[ℂ] E) (_hX : IsSelfAdjoint X) (a s : ℝ) (z : ℂ) :
    E →L[ℂ] E := by
  classical
  exact if _h : 0 < s ∧ z.im ≠ 0 then
    (s : ℂ) • X.resolvent ((s : ℂ) * z + (a : ℂ))
  else 0

theorem rescaledResolvent_def (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X) (a s : ℝ) (z : ℂ) :
    rescaledResolvent X hX a s z = by
      classical
      exact if _h : 0 < s ∧ z.im ≠ 0 then
        (s : ℂ) • X.resolvent ((s : ℂ) * z + (a : ℂ))
      else 0 :=
  by rfl

@[simp]
theorem rescaledResolvent_eq {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {a s : ℝ} (hs : 0 < s)
    {z : ℂ} (hz : z.im ≠ 0) :
    rescaledResolvent X hX a s z = (s : ℂ) • X.resolvent ((s : ℂ) * z + (a : ℂ)) := by
  classical
  rw [rescaledResolvent_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hs, hz⟩)

private lemma im_mul_add_ofReal_ne_zero {s a : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) :
    ((s : ℂ) * z + (a : ℂ)).im ≠ 0 := by
  simp [hs.ne', hz]

theorem rescaledResolvent_eq_integral {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {a s : ℝ}
    (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) :
    rescaledResolvent X hX a s z =
      (X.spectralPVM hX).integral (HelfferSjostrand.rescaledResolventSymbol a s z hz) := by
  have hw : ((s : ℂ) * z + (a : ℂ)).im ≠ 0 := im_mul_add_ofReal_ne_zero hs hz
  have hsmul : ∀ (c : ℂ) (g : TauCeti.BoundedBorelFunction ℝ),
      (X.spectralPVM hX).integral (c • g) = c • (X.spectralPVM hX).integral g :=
    fun c g ↦ by simp
  rw [rescaledResolvent_eq hX hs hz, ← LinearPMap.spectralPVM_resolvent hX hw, ← hsmul]
  congr 1
  ext r
  simp only [TauCeti.BoundedBorelFunction.smul_apply, LinearPMap.resolventSymbol_apply,
    HelfferSjostrand.rescaledResolventSymbol_apply, Complex.ofReal_div, Complex.ofReal_sub]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hden : z - ((r : ℂ) - (a : ℂ)) / (s : ℂ) =
      ((s : ℂ) * z + (a : ℂ) - (r : ℂ)) / (s : ℂ) := by
    field_simp [hsC]
    ring
  rw [hden, inv_div, div_eq_mul_inv, mul_comm]

theorem rescaledResolvent_eq_resolvent_subScalar {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {a s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) :
    rescaledResolvent X hX a s z =
      ((s⁻¹ : ℂ) • LinearPMap.subScalar X (a : ℂ)).resolvent z := by
  have hw : ((s : ℂ) * z + (a : ℂ)).im ≠ 0 := im_mul_add_ofReal_ne_zero hs hz
  have hmem : (s : ℂ) * z + (a : ℂ) ∈ X.resolventSet := hX.mem_resolventSet_of_im_ne_zero hw
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  set Y := LinearPMap.subScalar X (a : ℂ)
  have hdomY : ((s⁻¹ : ℂ) • Y).domain = Y.domain := LinearPMap.smul_domain (s⁻¹ : ℂ) Y
  have hdomX : Y.domain = X.domain := LinearPMap.subScalar_domain X (a : ℂ)
  have hmemY : ∀ w : E, w ∈ Y.domain ↔ w ∈ X.domain := fun w ↦ by rw [hdomX]
  have hmemT : ∀ w : E, w ∈ ((s⁻¹ : ℂ) • Y).domain ↔ w ∈ Y.domain := fun w ↦ by rw [hdomY]
  rw [rescaledResolvent_eq hX hs hz]
  symm
  refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · rw [hdomY, hdomX]
    exact X.domain.smul_mem _ (LinearPMap.resolvent_mem_domain hmem y)
  · set u : X.domain := ⟨X.resolvent ((s : ℂ) * z + (a : ℂ)) y,
      LinearPMap.resolvent_mem_domain hmem y⟩
    have hsuX : (s : ℂ) • (u : E) ∈ X.domain := X.domain.smul_mem (s : ℂ) u.2
    have hsuY : (s : ℂ) • (u : E) ∈ Y.domain := (hmemY _).mpr hsuX
    have hsuT : (s : ℂ) • (u : E) ∈ ((s⁻¹ : ℂ) • Y).domain := (hmemT _).mpr hsuY
    have hcongr : (⟨((s : ℂ) • X.resolvent ((s : ℂ) * z + (a : ℂ))) y,
        (hmemT _).mpr ((hmemY _).mpr hsuX)⟩ : ((s⁻¹ : ℂ) • Y).domain) =
        ⟨(s : ℂ) • (u : E), hsuT⟩ := Subtype.ext rfl
    rw [hcongr, LinearPMap.smul_apply]
    have hcongrY : (⟨(s : ℂ) • (u : E), (hmemT _).mp hsuT⟩ : Y.domain) =
        ⟨(s : ℂ) • (u : E), hsuY⟩ := Subtype.ext rfl
    rw [hcongrY, LinearPMap.subScalar_apply]
    have hcongrX : (⟨(s : ℂ) • (u : E), (hmemY _).mp hsuY⟩ : X.domain) = (s : ℂ) • u :=
      Subtype.ext rfl
    rw [hcongrX, X.map_smul]
    have hsol := LinearPMap.smul_sub_apply_resolvent hmem y
    change z • ((s : ℂ) • (u : E)) -
        (s⁻¹ : ℂ) • ((s : ℂ) • X u - (a : ℂ) • ((s : ℂ) • (u : E))) = y
    rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hsC, one_smul,
      smul_smul (s⁻¹ : ℂ) (a : ℂ), smul_smul ((s⁻¹ : ℂ) * (a : ℂ)) (s : ℂ),
      mul_assoc (s⁻¹ : ℂ) (a : ℂ) (s : ℂ), mul_comm (a : ℂ) (s : ℂ),
      ← mul_assoc (s⁻¹ : ℂ), inv_mul_cancel₀ hsC, one_mul]
    have hrew : (z * (s : ℂ)) • (u : E) - (X u - (a : ℂ) • (u : E)) =
        ((s : ℂ) * z + (a : ℂ)) • (u : E) - X u := by
      module
    exact hrew.trans hsol
  · rw [_root_.smul_apply, LinearPMap.smul_apply, LinearPMap.subScalar_apply]
    have hxY : (x : E) ∈ Y.domain := (hmemT _).mp x.2
    have hxX : (x : E) ∈ X.domain := (hmemY _).mp hxY
    set x' : X.domain := ⟨(x : E), hxX⟩
    have hrew : z • (x : E) - (s⁻¹ : ℂ) • (X x' - (a : ℂ) • (x : E)) =
        (s⁻¹ : ℂ) • (((s : ℂ) * z + (a : ℂ)) • (x' : E) - X x') := by
      rw [smul_sub, smul_sub, smul_smul, smul_smul]
      have h1 : (s⁻¹ : ℂ) * (a : ℂ) = ((s⁻¹ : ℂ) * ((s : ℂ) * z + (a : ℂ))) - z := by
        field_simp [hsC]
        ring
      change z • (x : E) - ((s⁻¹ : ℂ) • X x' - ((s⁻¹ : ℂ) * (a : ℂ)) • (x : E)) =
        ((s⁻¹ : ℂ) * ((s : ℂ) * z + (a : ℂ))) • (x : E) - (s⁻¹ : ℂ) • X x'
      rw [h1, sub_smul]
      abel
    rw [hrew, ContinuousLinearMap.map_smul, LinearPMap.resolvent_smul_sub_apply hmem x',
      smul_smul, mul_inv_cancel₀ hsC, one_smul]

theorem norm_rescaledResolvent_le {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {a s : ℝ}
    (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) :
    ‖rescaledResolvent X hX a s z‖ ≤ |z.im|⁻¹ := by
  have hw : ((s : ℂ) * z + (a : ℂ)).im ≠ 0 := im_mul_add_ofReal_ne_zero hs hz
  rw [rescaledResolvent_eq hX hs hz, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hle := hX.norm_resolvent_le (z := (s : ℂ) * z + (a : ℂ)) hw
  change ‖X.resolvent ((s : ℂ) * z + (a : ℂ))‖ ≤ |((s : ℂ) * z + (a : ℂ)).im|⁻¹ at hle
  have him : |((s : ℂ) * z + (a : ℂ)).im| = s * |z.im| := by
    simp [abs_mul, abs_of_pos hs]
  rw [him, mul_inv] at hle
  calc s * ‖X.resolvent ((s : ℂ) * z + (a : ℂ))‖
      ≤ s * ((s)⁻¹ * |z.im|⁻¹) := mul_le_mul_of_nonneg_left hle hs.le
    _ = |z.im|⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]

theorem rescaledResolvent_mem_domain {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X) {a s : ℝ}
    (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) (u : E) :
    rescaledResolvent X hX a s z u ∈ X.domain := by
  have hw : ((s : ℂ) * z + (a : ℂ)).im ≠ 0 := im_mul_add_ofReal_ne_zero hs hz
  rw [rescaledResolvent_eq hX hs hz, _root_.smul_apply]
  exact X.domain.smul_mem _
    (LinearPMap.resolvent_mem_domain (hX.mem_resolventSet_of_im_ne_zero hw) u)

theorem adjoint_rescaledResolvent (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X) (a s : ℝ) (z : ℂ) :
    (rescaledResolvent X hX a s z).adjoint = rescaledResolvent X hX a s (starRingEnd ℂ z) := by
  classical
  by_cases h1 : 0 < s ∧ z.im ≠ 0 <;> by_cases h2 : 0 < s ∧ (starRingEnd ℂ z).im ≠ 0
  · have hw : (s : ℂ) * z + (a : ℂ) ∈ X.resolventSet :=
      hX.mem_resolventSet_of_im_ne_zero (im_mul_add_ofReal_ne_zero h1.1 h1.2)
    rw [rescaledResolvent_eq hX h1.1 h1.2, rescaledResolvent_eq hX h2.1 h2.2,
      ← ContinuousLinearMap.star_eq_adjoint, star_smul, ContinuousLinearMap.star_eq_adjoint,
      RCLike.star_def, Complex.conj_ofReal, hX.adjoint_resolvent hw]
    congr 2
    simp
  · exact False.elim (h2 ⟨h1.1, by simp [h1.2]⟩)
  · exact False.elim (h1 ⟨h2.1, by simpa using h2.2⟩)
  · have hL : rescaledResolvent X hX a s z = 0 := by
      rw [rescaledResolvent_def]
      exact dite_eq_right_of_eq_false (eq_false h1)
    have hR : rescaledResolvent X hX a s (starRingEnd ℂ z) = 0 := by
      rw [rescaledResolvent_def]
      exact dite_eq_right_of_eq_false (eq_false h2)
    rw [hL, hR, ← ContinuousLinearMap.star_eq_adjoint, star_zero]

theorem continuousOn_rescaledResolvent_upper (X : E →ₗ.[ℂ] E) (hX : IsSelfAdjoint X)
    (a s : ℝ) (hs : 0 < s) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ rescaledResolvent X hX a s ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
      {p : ℝ × ℝ | 0 < p.2} := by
  intro p (hp : 0 < p.2)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hp_im : ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im ≠ 0 := by simpa using hp.ne'
  refine ⟨min (p.2 / 2) ((ε / 2) * p.2 * (p.2 / 2)),
    lt_min (half_pos hp) (mul_pos (mul_pos (half_pos hε) hp) (half_pos hp)),
    fun q (hq : 0 < q.2) hdist ↦ ?_⟩
  have hq_im : ((q.1 : ℂ) + (q.2 : ℂ) * Complex.I).im ≠ 0 := by simpa using hq.ne'
  set z₁ : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  set z₂ : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I
  have hw₁ : (s : ℂ) * z₁ + (a : ℂ) ∈ X.resolventSet :=
    hX.mem_resolventSet_of_im_ne_zero (im_mul_add_ofReal_ne_zero hs hp_im)
  have hw₂ : (s : ℂ) * z₂ + (a : ℂ) ∈ X.resolventSet :=
    hX.mem_resolventSet_of_im_ne_zero (im_mul_add_ofReal_ne_zero hs hq_im)
  have hid := LinearPMap.resolvent_sub_resolvent hw₂ hw₁
  have hdiff : rescaledResolvent X hX a s z₂ - rescaledResolvent X hX a s z₁ =
      (z₁ - z₂) • (rescaledResolvent X hX a s z₂ * rescaledResolvent X hX a s z₁) := by
    rw [rescaledResolvent_eq hX hs hq_im, rescaledResolvent_eq hX hs hp_im, ← smul_sub, hid]
    ext v
    simp only [_root_.smul_apply, mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    have hcoeff : ((s : ℂ) * z₁ + (a : ℂ)) - ((s : ℂ) * z₂ + (a : ℂ)) = (s : ℂ) * (z₁ - z₂) := by
      ring
    rw [hcoeff, ContinuousLinearMap.map_smul]
    module
  have hz_dist : ‖z₁ - z₂‖ ≤ 2 * dist q p := by
    have h1 : z₁ - z₂ = ((p.1 - q.1 : ℝ) : ℂ) + ((p.2 - q.2 : ℝ) : ℂ) * Complex.I := by
      simp [z₁, z₂]; ring
    have hd1 : |p.1 - q.1| ≤ dist q p := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact le_trans (le_max_left _ _) (Prod.dist_eq (x := q) (y := p)).symm.le
    have hd2 : |p.2 - q.2| ≤ dist q p := by
      rw [abs_sub_comm, ← Real.dist_eq]
      exact le_trans (le_max_right _ _) (Prod.dist_eq (x := q) (y := p)).symm.le
    calc ‖z₁ - z₂‖
        = ‖((p.1 - q.1 : ℝ) : ℂ) + ((p.2 - q.2 : ℝ) : ℂ) * Complex.I‖ := by rw [h1]
      _ ≤ ‖((p.1 - q.1 : ℝ) : ℂ)‖ + ‖((p.2 - q.2 : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |p.1 - q.1| + |p.2 - q.2| := by
          simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
      _ ≤ dist q p + dist q p := add_le_add hd1 hd2
      _ = 2 * dist q p := by ring
  have hq2_lb : p.2 / 2 ≤ q.2 := by
    have hd2 : dist q.2 p.2 < p.2 / 2 :=
      ((le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_eq
        (Prod.dist_eq (x := q) (y := p)).symm).trans_lt (hdist.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at hd2
    linarith [(abs_lt.mp hd2).1]
  have hR₁ : ‖rescaledResolvent X hX a s z₁‖ ≤ p.2⁻¹ := by
    have hle := norm_rescaledResolvent_le hX (a := a) hs hp_im
    simpa [z₁, abs_of_pos hp] using hle
  have hR₂ : ‖rescaledResolvent X hX a s z₂‖ ≤ (p.2 / 2)⁻¹ := by
    have hle := norm_rescaledResolvent_le hX (a := a) hs hq_im
    have him : |z₂.im| = q.2 := by simp [z₂, abs_of_pos hq]
    rw [him] at hle
    exact hle.trans (inv_anti₀ (half_pos hp) hq2_lb)
  rw [dist_eq_norm, hdiff, norm_smul]
  calc ‖z₁ - z₂‖ * ‖rescaledResolvent X hX a s z₂ * rescaledResolvent X hX a s z₁‖
      ≤ (2 * dist q p) * (‖rescaledResolvent X hX a s z₂‖ * ‖rescaledResolvent X hX a s z₁‖) :=
        mul_le_mul hz_dist (norm_mul_le _ _) (norm_nonneg _) (by positivity)
    _ ≤ (2 * dist q p) * ((p.2 / 2)⁻¹ * p.2⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR₂ hR₁ (norm_nonneg _) (by positivity))
          (by positivity)
    _ < (2 * ((ε / 2) * p.2 * (p.2 / 2))) * ((p.2 / 2)⁻¹ * p.2⁻¹) := by
        gcongr
        exact hdist.trans_le (min_le_right _ _)
    _ = ε := by field_simp [hp.ne']

end LowerBoundInvAndResolvent

/-! ### Resolvent domain preservation and iterated resolvent commutator identity -/

section ResolventCommutator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma commutator_lowerSemiboundedOneInv {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    (y : E) (hy : y ∈ A.domain) :
    A ⟨lowerSemiboundedOneInv X hX hX1 y, hTA y hy⟩ -
        lowerSemiboundedOneInv X hX hX1 (A ⟨y, hy⟩) =
      -(lowerSemiboundedOneInv X hX hX1 * B₁ * lowerSemiboundedOneInv X hX hX1) y := by
  set T := lowerSemiboundedOneInv X hX hX1
  have hTsa : IsSelfAdjoint T := isSelfAdjoint_lowerSemiboundedOneInv X hX hX1
  refine hA.dense_domain.eq_of_inner_right ℂ fun x hx ↦ ?_
  have hx' : T x ∈ A.domain := hTA x hx
  have hy' : T y ∈ A.domain := hTA y hy
  have hTx : T x ∈ X.domain := lowerSemiboundedOneInv_mem_domain X hX hX1 x
  have hTy : T y ∈ X.domain := lowerSemiboundedOneInv_mem_domain X hX hX1 y
  have hcomm := (isFormCommutator_iff_of_isSelfAdjoint hA X B₁).mp hB₁ (T x) (T y) hx' hTx hy' hTy
  rw [apply_lowerSemiboundedOneInv X hX hX1 x hTx,
    apply_lowerSemiboundedOneInv X hX hX1 y hTy] at hcomm
  have h1 : ⟪A ⟨T x, hx'⟩, y⟫_ℂ = ⟪x, T (A ⟨y, hy⟩)⟫_ℂ := by
    rw [hA.isFormalAdjoint ⟨T x, hx'⟩ ⟨y, hy⟩, ← ContinuousLinearMap.adjoint_inner_right,
      hTsa.adjoint_eq]
  have h2 : ⟪T x, B₁ (T y)⟫_ℂ = ⟪x, (T * B₁ * T) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hTsa.adjoint_eq]
    rfl
  rw [h1, h2] at hcomm
  rw [inner_sub_right, inner_neg_right]
  change ⟪x, A ⟨T y, hy'⟩⟫_ℂ - ⟪x, T (A ⟨y, hy⟩)⟫_ℂ = -⟪x, (T * B₁ * T) y⟫_ℂ
  rw [hcomm]
  ring

omit [CompleteSpace E] in
private lemma commutator_pow_of_bounded_comm {A : E →ₗ.[ℂ] E} (R K : E →L[ℂ] E)
    (hR_dom : ∀ u ∈ A.domain, R u ∈ A.domain)
    (hR_comm : ∀ (u : E) (hu : u ∈ A.domain), A ⟨R u, hR_dom u hu⟩ - R (A ⟨u, hu⟩) = K u)
    (m : ℕ) :
    ∃ hRm : ∀ u ∈ A.domain, (R ^ m) u ∈ A.domain,
      ∀ (u : E) (hu : u ∈ A.domain),
        A ⟨(R ^ m) u, hRm u hu⟩ - (R ^ m) (A ⟨u, hu⟩) =
          ∑ j ∈ Finset.range m, (R ^ j * K * R ^ (m - 1 - j)) u := by
  induction m with
  | zero =>
    refine ⟨fun u hu ↦ by simpa using hu, fun u hu ↦ ?_⟩
    simp only [pow_zero, one_apply_eq_self, Finset.range_zero, Finset.sum_empty]
    exact sub_self _
  | succ m ih =>
    obtain ⟨hRm, hRm_comm⟩ := ih
    have hRm1 : ∀ u ∈ A.domain, (R ^ (m + 1)) u ∈ A.domain := by
      intro u hu
      rw [pow_succ', mul_apply_eq_comp]
      exact hR_dom _ (hRm u hu)
    refine ⟨hRm1, fun u hu ↦ ?_⟩
    have hstep : (R ^ (m + 1)) u = R ((R ^ m) u) := by
      rw [pow_succ', mul_apply_eq_comp]
    have hsub : (⟨(R ^ (m + 1)) u, hRm1 u hu⟩ : A.domain) =
        ⟨R ((R ^ m) u), hR_dom _ (hRm u hu)⟩ := Subtype.ext hstep
    rw [hsub]
    have hsplit : A ⟨R ((R ^ m) u), hR_dom _ (hRm u hu)⟩ - (R ^ (m + 1)) (A ⟨u, hu⟩) =
        (A ⟨R ((R ^ m) u), hR_dom _ (hRm u hu)⟩ - R (A ⟨(R ^ m) u, hRm u hu⟩)) +
          (R : E →ₗ[ℂ] E) (A ⟨(R ^ m) u, hRm u hu⟩ - (R ^ m) (A ⟨u, hu⟩)) := by
      rw [pow_succ', mul_apply_eq_comp, _root_.map_sub (R : E →ₗ[ℂ] E)]
      change A ⟨R ((R ^ m) u), hR_dom _ (hRm u hu)⟩ - R ((R ^ m) (A ⟨u, hu⟩)) =
        (A ⟨R ((R ^ m) u), hR_dom _ (hRm u hu)⟩ - R (A ⟨(R ^ m) u, hRm u hu⟩)) +
          (R (A ⟨(R ^ m) u, hRm u hu⟩) - R ((R ^ m) (A ⟨u, hu⟩)))
      abel
    rw [hsplit, hR_comm _ (hRm u hu), hRm_comm u hu, _root_.map_sum (R : E →ₗ[ℂ] E),
      Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul, ContinuousLinearMap.coe_coe, mul_apply_eq_comp]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hexp : m - 1 - j = m + 1 - 1 - (j + 1) := by omega
    rw [hexp, pow_succ']
    simp only [mul_apply_eq_comp]

private lemma ringInverse_one_sub_smul_mem_domain_of_closed {A : E →ₗ.[ℂ] E} (hA : A.IsClosed)
    (R K : E →L[ℂ] E) (hR_dom : ∀ u ∈ A.domain, R u ∈ A.domain)
    (hR_comm : ∀ (u : E) (hu : u ∈ A.domain), A ⟨R u, hR_dom u hu⟩ - R (A ⟨u, hu⟩) = K u)
    {c : ℂ} (hc : ‖c • R‖ < 1) (u : E) (hu : u ∈ A.domain) :
    Ring.inverse (1 - c • R) u ∈ A.domain := by
  have hgeom : HasSum (fun m : ℕ ↦ (c • R) ^ m) (Ring.inverse (1 - c • R)) :=
    hasSum_geom_series_inverse (c • R) hc
  have hgeom_u : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((c • R) ^ m) u) atTop
      (𝓝 (Ring.inverse (1 - c • R) u)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, sum_apply] using
      ((ContinuousLinearMap.apply ℂ E u).continuous.tendsto _).comp hgeom.tendsto_sum_nat
  have hgeom_Au : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((c • R) ^ m) (A ⟨u, hu⟩)) atTop
      (𝓝 (Ring.inverse (1 - c • R) (A ⟨u, hu⟩))) := by
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, sum_apply] using
      ((ContinuousLinearMap.apply ℂ E (A ⟨u, hu⟩)).continuous.tendsto _).comp
        hgeom.tendsto_sum_nat
  have hRm : ∀ m : ℕ, ∀ u ∈ A.domain, (R ^ m) u ∈ A.domain :=
    fun m ↦ (commutator_pow_of_bounded_comm R K hR_dom hR_comm m).choose
  have hRm_comm : ∀ (m : ℕ) (u : E) (hu : u ∈ A.domain),
      A ⟨(R ^ m) u, hRm m u hu⟩ - (R ^ m) (A ⟨u, hu⟩) =
        ∑ j ∈ Finset.range m, (R ^ j * K * R ^ (m - 1 - j)) u :=
    fun m ↦ (commutator_pow_of_bounded_comm R K hR_dom hR_comm m).choose_spec
  let C : ℕ → E := fun m ↦ c ^ m • (A ⟨(R ^ m) u, hRm m u hu⟩ - (R ^ m) (A ⟨u, hu⟩))
  have hC_summ : Summable C := by
    have hr : ‖‖c‖ * ‖R‖‖ < 1 := by
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ← norm_smul]
      exact hc
    have hO : (fun m : ℕ ↦ (m : ℝ)) =O[atTop] (fun m : ℕ ↦ ((m ^ 1 : ℕ) : ℝ)) :=
      Asymptotics.isBigO_of_le atTop fun m ↦ by simp
    have hsum_num := (summable_norm_mul_geometric_of_norm_lt_one (k := 1) hr hO).comp_injective
      (fun a b hab ↦ Nat.add_right_cancel hab : Function.Injective (fun m : ℕ ↦ m + 2))
    rw [← summable_nat_add_iff 2]
    refine Summable.of_norm_bounded
      (g := fun m : ℕ ↦ (‖R‖⁻¹ * ‖K‖ * ‖u‖) * ‖((m + 2 : ℕ) : ℝ) * (‖c‖ * ‖R‖) ^ (m + 2)‖)
      (hsum_num.const_smul (‖R‖⁻¹ * ‖K‖ * ‖u‖)) fun m ↦ ?_
    simp only [C, norm_smul, norm_pow, hRm_comm (m + 2) u hu,
      Real.norm_of_nonneg (by positivity : 0 ≤ ((m + 2 : ℕ) : ℝ) * (‖c‖ * ‖R‖) ^ (m + 2))]
    have hR_pow_le : ∀ k : ℕ, ‖R ^ k‖ ≤ ‖R‖ ^ k := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
      | succ k ih =>
        rw [pow_succ']
        exact (norm_mul_le _ _).trans (by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left ih (norm_nonneg _))
    have hsum_le : ‖∑ j ∈ Finset.range (m + 2), (R ^ j * K * R ^ (m + 1 - j)) u‖ ≤
        ((m + 2 : ℕ) : ℝ) * (‖R‖ ^ (m + 1) * (‖K‖ * ‖u‖)) := by
      calc ‖∑ j ∈ Finset.range (m + 2), (R ^ j * K * R ^ (m + 1 - j)) u‖
          ≤ ∑ j ∈ Finset.range (m + 2), ‖(R ^ j * K * R ^ (m + 1 - j)) u‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (m + 2), ‖R‖ ^ (m + 1) * (‖K‖ * ‖u‖) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            calc ‖(R ^ j * K * R ^ (m + 1 - j)) u‖
                ≤ ‖R ^ j * K * R ^ (m + 1 - j)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖R ^ j‖ * ‖K‖ * ‖R ^ (m + 1 - j)‖) * ‖u‖ :=
                  mul_le_mul_of_nonneg_right
                    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
                      (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _)
              _ ≤ (‖R‖ ^ j * ‖K‖ * ‖R‖ ^ (m + 1 - j)) * ‖u‖ := by
                  gcongr
                  · exact hR_pow_le j
                  · exact hR_pow_le (m + 1 - j)
              _ = ‖R‖ ^ (m + 1) * (‖K‖ * ‖u‖) := by
                  have hpow : ‖R‖ ^ j * ‖R‖ ^ (m + 1 - j) = ‖R‖ ^ (m + 1) := by
                    rw [← pow_add, Nat.add_sub_cancel' hj_le]
                  linear_combination (‖K‖ * ‖u‖) * hpow
        _ = ((m + 2 : ℕ) : ℝ) * (‖R‖ ^ (m + 1) * (‖K‖ * ‖u‖)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hRinv : ‖R‖ ^ (m + 1) = ‖R‖⁻¹ * ‖R‖ ^ (m + 2) := by
      by_cases hR0 : ‖R‖ = 0
      · simp [hR0]
      · field_simp [hR0]
        ring
    calc ‖c‖ ^ (m + 2) * ‖∑ j ∈ Finset.range (m + 2), (R ^ j * K * R ^ (m + 2 - 1 - j)) u‖
        ≤ ‖c‖ ^ (m + 2) * (((m + 2 : ℕ) : ℝ) * (‖R‖ ^ (m + 1) * (‖K‖ * ‖u‖))) :=
          mul_le_mul_of_nonneg_left (by simpa using hsum_le) (by positivity)
      _ = (‖R‖⁻¹ * ‖K‖ * ‖u‖) * (((m + 2 : ℕ) : ℝ) * (‖c‖ * ‖R‖) ^ (m + 2)) := by
          rw [hRinv, mul_pow]; ring
  obtain ⟨L, hL⟩ := hC_summ
  let P : ℕ → E := fun N ↦ ∑ m ∈ Finset.range N, ((c • R) ^ m) u
  have hP_mem : ∀ N : ℕ, P N ∈ A.domain := fun N ↦ A.domain.sum_mem fun m _ ↦ by
    rw [smul_pow, _root_.smul_apply]
    exact A.domain.smul_mem _ (hRm m u hu)
  have hAP_eq : ∀ N : ℕ, A ⟨P N, hP_mem N⟩ =
      (∑ m ∈ Finset.range N, ((c • R) ^ m) (A ⟨u, hu⟩)) + ∑ m ∈ Finset.range N, C m := by
    intro N
    have hP_sub : (⟨P N, hP_mem N⟩ : A.domain) =
        ∑ m ∈ Finset.range N, c ^ m • ⟨(R ^ m) u, hRm m u hu⟩ := by
      ext
      simp only [P, Submodule.coe_sum, SetLike.val_smul, smul_pow, _root_.smul_apply]
    rw [hP_sub]
    change A.toFun (∑ m ∈ Finset.range N, c ^ m • ⟨(R ^ m) u, hRm m u hu⟩) = _
    rw [_root_.map_sum A.toFun]
    simp_rw [_root_.map_smul A.toFun]
    change (∑ m ∈ Finset.range N, c ^ m • A ⟨(R ^ m) u, hRm m u hu⟩) = _
    simp_rw [C, smul_sub, Finset.sum_sub_distrib, smul_pow, _root_.smul_apply]
    abel
  have hAP_tend : Tendsto (fun N : ℕ ↦ A ⟨P N, hP_mem N⟩) atTop
      (𝓝 (Ring.inverse (1 - c • R) (A ⟨u, hu⟩) + L)) := by
    simp_rw [hAP_eq]
    exact hgeom_Au.add hL.tendsto_sum_nat
  have hgraph : (Ring.inverse (1 - c • R) u, Ring.inverse (1 - c • R) (A ⟨u, hu⟩) + L) ∈
      A.graph :=
    hA.mem_of_tendsto (hgeom_u.prodMk_nhds hAP_tend)
      (Eventually.of_forall fun N ↦ A.mem_graph ⟨P N, hP_mem N⟩)
  obtain ⟨⟨v, hv⟩, hv1, _⟩ := (A.mem_graph_iff).mp hgraph
  change v = Ring.inverse (1 - c • R) u at hv1
  exact hv1 ▸ hv

private lemma resolvent_half_I_mem_domain {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    {z : ℂ} (hz : z = Complex.I / 2 ∨ z = -(Complex.I / 2))
    (u : E) (hu : u ∈ A.domain) :
    X.resolvent z u ∈ A.domain := by
  set T := lowerSemiboundedOneInv X hX hX1
  have hz_norm : ‖z‖ ≤ 1 / 2 := by
    rcases hz with rfl | rfl <;> simp [Complex.norm_I]
  have hcz : ‖z • T‖ < 1 := by
    rw [norm_smul]
    calc ‖z‖ * ‖T‖ ≤ (1 / 2) * 1 :=
          mul_le_mul hz_norm (norm_lowerSemiboundedOneInv_le_one X hX hX1) (norm_nonneg _)
            (by norm_num)
      _ < 1 := by norm_num
  set S := Ring.inverse (1 - z • T)
  have hS_dom : S u ∈ A.domain :=
    ringInverse_one_sub_smul_mem_domain_of_closed hA.isClosed T (-(T * B₁ * T)) hTA
      (commutator_lowerSemiboundedOneInv hA hX hX1 hB₁ hTA) hcz u hu
  have hTS_eq : X.resolvent z = -(T * S) := by
    refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [_root_.neg_apply, mul_apply_eq_comp]
      exact X.domain.neg_mem (lowerSemiboundedOneInv_mem_domain X hX hX1 (S y))
    · have hTy : T (S y) ∈ X.domain := lowerSemiboundedOneInv_mem_domain X hX hX1 (S y)
      have hneg : (⟨(-(T * S)) y, X.domain.neg_mem hTy⟩ : X.domain) = -⟨T (S y), hTy⟩ :=
        Subtype.ext rfl
      change z • (-(T (S y))) - X ⟨(-(T * S)) y, X.domain.neg_mem hTy⟩ = y
      rw [hneg, X.map_neg, apply_lowerSemiboundedOneInv X hX hX1 (S y) hTy]
      have hinv := congrArg (fun M : E →L[ℂ] E ↦ M y) (Ring.mul_inverse_cancel (1 - z • T)
        (isUnit_one_sub_of_norm_lt_one hcz))
      simp only [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply] at hinv
      calc z • (-T (S y)) - (-S y) = S y - z • T (S y) := by module
        _ = y := hinv
    · rw [_root_.neg_apply, mul_apply_eq_comp]
      have hinv := congrArg (fun M : E →L[ℂ] E ↦ M (X x)) (Ring.inverse_mul_cancel (1 - z • T)
        (isUnit_one_sub_of_norm_lt_one hcz))
      simp only [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply] at hinv
      have hsub : z • (x : E) - X x = -(X x - z • T (X x)) := by
        rw [lowerSemiboundedOneInv_apply X hX hX1 x]; module
      rw [hsub, ContinuousLinearMap.map_neg, hinv, ContinuousLinearMap.map_neg,
        lowerSemiboundedOneInv_apply X hX hX1 x, neg_neg]
  rw [hTS_eq, _root_.neg_apply, mul_apply_eq_comp]
  exact A.domain.neg_mem (hTA (S u) hS_dom)

private lemma resolvent_commutator_of_mem_domain {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    {z : ℂ} (hz : z.im ≠ 0)
    (hRz : ∀ u ∈ A.domain, X.resolvent z u ∈ A.domain)
    (hRz_conj : ∀ u ∈ A.domain, X.resolvent (starRingEnd ℂ z) u ∈ A.domain)
    (u : E) (hu : u ∈ A.domain) :
    A ⟨X.resolvent z u, hRz u hu⟩ - X.resolvent z (A ⟨u, hu⟩) =
      (X.resolvent z * B₁ * X.resolvent z) u := by
  have hz_mem : z ∈ X.resolventSet := hX.mem_resolventSet_of_im_ne_zero hz
  have hz_conj_im : (starRingEnd ℂ z).im ≠ 0 := by simp [hz]
  have hz_conj_mem : starRingEnd ℂ z ∈ X.resolventSet :=
    hX.mem_resolventSet_of_im_ne_zero hz_conj_im
  refine hA.dense_domain.eq_of_inner_right ℂ fun v hv ↦ ?_
  set u' : X.domain := ⟨X.resolvent z u, LinearPMap.resolvent_mem_domain hz_mem u⟩
  set v' : X.domain := ⟨X.resolvent (starRingEnd ℂ z) v,
    LinearPMap.resolvent_mem_domain hz_conj_mem v⟩
  have hu'A : (u' : E) ∈ A.domain := hRz u hu
  have hv'A : (v' : E) ∈ A.domain := hRz_conj v hv
  have hu_eq : z • (u' : E) - X u' = u := LinearPMap.smul_sub_apply_resolvent hz_mem u
  have hv_eq : (starRingEnd ℂ z) • (v' : E) - X v' = v :=
    LinearPMap.smul_sub_apply_resolvent hz_conj_mem v
  have h1 : ⟪v, A ⟨X.resolvent z u, hRz u hu⟩⟫_ℂ =
      z * ⟪(v' : E), A ⟨(u' : E), hu'A⟩ ⟫_ℂ - ⟪X v', A ⟨(u' : E), hu'A⟩ ⟫_ℂ := by
    have hsub : (⟨X.resolvent z u, hRz u hu⟩ : A.domain) = ⟨(u' : E), hu'A⟩ := rfl
    rw [hsub, ← hv_eq, inner_sub_left, inner_smul_left]
    simp only [starRingEnd_self_apply]
  have h2 : ⟪v, X.resolvent z (A ⟨u, hu⟩)⟫_ℂ =
      z * ⟪(v' : E), A ⟨(u' : E), hu'A⟩ ⟫_ℂ - ⟪A ⟨(v' : E), hv'A⟩, X u'⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hX.adjoint_resolvent hz_mem,
      ← hA.isFormalAdjoint ⟨(v' : E), hv'A⟩ ⟨u, hu⟩]
    change ⟪A ⟨(v' : E), hv'A⟩, u⟫_ℂ =
      z * ⟪(v' : E), A ⟨(u' : E), hu'A⟩ ⟫_ℂ - ⟪A ⟨(v' : E), hv'A⟩, X u'⟫_ℂ
    rw [← hu_eq, inner_sub_right, inner_smul_right,
      hA.isFormalAdjoint ⟨(v' : E), hv'A⟩ ⟨(u' : E), hu'A⟩]
  have hcomm := (isFormCommutator_iff_of_isSelfAdjoint hA X B₁).mp hB₁ (v' : E) (u' : E)
    hv'A v'.2 hu'A u'.2
  have h3 : ⟪(v' : E), B₁ (u' : E)⟫_ℂ = ⟪v, (X.resolvent z * B₁ * X.resolvent z) u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hX.adjoint_resolvent hz_conj_mem]
    simp only [starRingEnd_self_apply]
    rfl
  rw [inner_sub_right, h1, h2, ← h3, hcomm]
  ring

private lemma resolvent_step_mem_domain {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    {z₀ z : ℂ} (hz₀ : z₀.im ≠ 0) (hstep : ‖z - z₀‖ < |z₀.im|)
    (hRz₀ : ∀ u ∈ A.domain, X.resolvent z₀ u ∈ A.domain)
    (hRz₀_conj : ∀ u ∈ A.domain, X.resolvent (starRingEnd ℂ z₀) u ∈ A.domain)
    (u : E) (hu : u ∈ A.domain) :
    X.resolvent z u ∈ A.domain := by
  have hz₀_mem : z₀ ∈ X.resolventSet := hX.mem_resolventSet_of_im_ne_zero hz₀
  have hmul_lt : ‖z - z₀‖ * ‖X.resolvent z₀‖ < 1 := by
    have hle := hX.norm_resolvent_le (z := z₀) hz₀
    change ‖X.resolvent z₀‖ ≤ |z₀.im|⁻¹ at hle
    calc ‖z - z₀‖ * ‖X.resolvent z₀‖
        ≤ ‖z - z₀‖ * |z₀.im|⁻¹ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      _ < |z₀.im| * |z₀.im|⁻¹ := mul_lt_mul_of_pos_right hstep (inv_pos.mpr (abs_pos.mpr hz₀))
      _ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hz₀)
  rw [TauCeti.LinearPMap.resolvent_eq_mul_inverse_one_sub hz₀_mem hmul_lt, mul_apply_eq_comp]
  have hcz : ‖(z₀ - z) • X.resolvent z₀‖ < 1 := by
    rw [norm_smul, norm_sub_rev]
    exact hmul_lt
  exact hRz₀ _ (ringInverse_one_sub_smul_mem_domain_of_closed hA.isClosed (X.resolvent z₀)
    (X.resolvent z₀ * B₁ * X.resolvent z₀) hRz₀
    (resolvent_commutator_of_mem_domain hA hX hB₁ hz₀ hRz₀ hRz₀_conj) hcz u hu)

private lemma resolvent_mem_domain_of_im_pos {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    {w : ℂ} (hw : 0 < w.im) :
    (∀ u ∈ A.domain, X.resolvent w u ∈ A.domain) ∧
      (∀ u ∈ A.domain, X.resolvent (starRingEnd ℂ w) u ∈ A.domain) := by
  set z₀ : ℂ := Complex.I / 2
  set δ : ℝ := min (1 / 2) w.im
  have hδ : 0 < δ := lt_min (by norm_num) hw
  obtain ⟨N, hN⟩ := exists_nat_gt (‖w - z₀‖ / δ)
  let γ : ℕ → ℂ := fun k ↦ z₀ + ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) • (w - z₀)
  have hclaim : ∀ k : ℕ, k ≤ N + 1 →
      (∀ u ∈ A.domain, X.resolvent (γ k) u ∈ A.domain) ∧
        (∀ u ∈ A.domain, X.resolvent (starRingEnd ℂ (γ k)) u ∈ A.domain) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hγ0 : γ 0 = z₀ := by simp [γ]
      have hγ0c : starRingEnd ℂ (γ 0) = -(Complex.I / 2) := by
        rw [hγ0]
        simp only [z₀, map_div₀, Complex.conj_I, map_ofNat, neg_div]
      rw [hγ0c, hγ0]
      exact ⟨resolvent_half_I_mem_domain hA hX hX1 hB₁ hTA (Or.inl rfl),
        resolvent_half_I_mem_domain hA hX hX1 hB₁ hTA (Or.inr rfl)⟩
    | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hk)
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hk_le : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_of_succ_le hk)
      have ht_nonneg : 0 ≤ (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by positivity
      have ht_le_one : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hN1_pos).mpr hk_le
      have hγk_im : δ ≤ (γ k).im := by
        have hz0_im : z₀.im = 1 / 2 := by simp [z₀]
        have him : (γ k).im =
            (1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ)) * (1 / 2) +
              ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) * w.im := by
          dsimp only [γ]
          rw [Complex.add_im, Complex.smul_im, Complex.sub_im, hz0_im]
          ring
        rw [him]
        nlinarith [min_le_left (1 / 2 : ℝ) w.im, min_le_right (1 / 2 : ℝ) w.im]
      have hγk_im_ne : (γ k).im ≠ 0 := (hδ.trans_le hγk_im).ne'
      have hγkc_im_ne : (starRingEnd ℂ (γ k)).im ≠ 0 := by simp [hγk_im_ne]
      have hstep_eq : γ (k + 1) - γ k = (((N + 1 : ℕ) : ℝ)⁻¹) • (w - z₀) := by
        dsimp only [γ]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        push_cast
        field_simp
        ring
      have hstep1 : ‖γ (k + 1) - γ k‖ < |(γ k).im| := by
        rw [hstep_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN1_pos.le),
          inv_mul_lt_iff₀ hN1_pos, abs_of_pos (hδ.trans_le hγk_im)]
        calc ‖w - z₀‖ = (‖w - z₀‖ / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ < (N : ℝ) * δ := mul_lt_mul_of_pos_right hN hδ
          _ ≤ ((N + 1 : ℕ) : ℝ) * δ := by
              gcongr; exact Nat.cast_le.mpr (Nat.le_succ N)
          _ ≤ ((N + 1 : ℕ) : ℝ) * (γ k).im := mul_le_mul_of_nonneg_left hγk_im hN1_pos.le
      have hstep2 : ‖starRingEnd ℂ (γ (k + 1)) - starRingEnd ℂ (γ k)‖ <
          |(starRingEnd ℂ (γ k)).im| := by
        rw [← (starRingEnd ℂ).map_sub, Complex.norm_conj, Complex.conj_im, abs_neg]
        exact hstep1
      have hcc : ∀ x ∈ A.domain,
          X.resolvent (starRingEnd ℂ (starRingEnd ℂ (γ k))) x ∈ A.domain := by
        simpa only [RingHom.id_apply, starRingEnd_self_apply] using ih1
      exact ⟨resolvent_step_mem_domain hA hX hB₁ hγk_im_ne hstep1 ih1 ih2,
        resolvent_step_mem_domain hA hX hB₁ hγkc_im_ne hstep2 ih2 hcc⟩
  have hγN : γ (N + 1) = w := by
    dsimp only [γ]
    have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    rw [div_self hN1_ne, one_smul, add_sub_cancel]
  simpa [hγN] using hclaim (N + 1) le_rfl

/-- For a self-adjoint operator `A` whose domain is preserved by `lowerSemiboundedOneInv X hX hX1`
and whose quadratic-form commutator with `X` is bounded, every off-real rescaled resolvent
`rescaledResolvent X hX a s z` preserves `A.domain`. -/
theorem rescaledResolvent_mem_domain_of_isSelfAdjoint {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    (a : ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ u ∈ A.domain, rescaledResolvent X hX a s z u ∈ A.domain := by
  set w : ℂ := (s : ℂ) * z + (a : ℂ)
  have hw : w.im ≠ 0 := im_mul_add_ofReal_ne_zero hs hz
  have hRw : ∀ u ∈ A.domain, X.resolvent w u ∈ A.domain := by
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have hw_conj : 0 < (starRingEnd ℂ w).im := by
        rw [Complex.conj_im]
        exact neg_pos.mpr hw_neg
      simpa only [RingHom.id_apply, starRingEnd_self_apply] using
        (resolvent_mem_domain_of_im_pos hA hX hX1 hB₁ hTA hw_conj).2
    · exact (resolvent_mem_domain_of_im_pos hA hX hX1 hB₁ hTA hw_pos).1
  intro u hu
  rw [rescaledResolvent_eq hX hs hz, _root_.smul_apply]
  exact A.domain.smul_mem _ (hRw u hu)

/-- Resolvent commutator identity for an unbounded self-adjoint operator `A` whose domain is
preserved by `lowerSemiboundedOneInv X hX hX1`:
`[A, R(z)] u = s⁻¹ (R(z) * B₁ * R(z)) u` for `u ∈ A.domain`. -/
theorem commutator_rescaledResolvent_of_isSelfAdjoint {A X : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (hX : IsSelfAdjoint X) (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    {B₁ : E →L[ℂ] E} (hB₁ : IsFormCommutator A X B₁)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    (a : ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0)
    (u : E) (hu : u ∈ A.domain) :
    A ⟨rescaledResolvent X hX a s z u,
        rescaledResolvent_mem_domain_of_isSelfAdjoint hA hX hX1 hB₁ hTA a hs hz u hu⟩ -
      rescaledResolvent X hX a s z (A ⟨u, hu⟩) =
      (s⁻¹ : ℂ) • (rescaledResolvent X hX a s z * B₁ * rescaledResolvent X hX a s z) u := by
  set w : ℂ := (s : ℂ) * z + (a : ℂ)
  have hw : w.im ≠ 0 := im_mul_add_ofReal_ne_zero hs hz
  have hRw : ∀ v ∈ A.domain, X.resolvent w v ∈ A.domain := by
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have hw_conj : 0 < (starRingEnd ℂ w).im := by
        rw [Complex.conj_im]
        exact neg_pos.mpr hw_neg
      simpa only [RingHom.id_apply, starRingEnd_self_apply] using
        (resolvent_mem_domain_of_im_pos hA hX hX1 hB₁ hTA hw_conj).2
    · exact (resolvent_mem_domain_of_im_pos hA hX hX1 hB₁ hTA hw_pos).1
  have hRwc : ∀ v ∈ A.domain, X.resolvent (starRingEnd ℂ w) v ∈ A.domain := by
    rcases lt_or_gt_of_ne hw with hw_neg | hw_pos
    · have hw_conj : 0 < (starRingEnd ℂ w).im := by
        rw [Complex.conj_im]
        exact neg_pos.mpr hw_neg
      exact (resolvent_mem_domain_of_im_pos hA hX hX1 hB₁ hTA hw_conj).1
    · exact (resolvent_mem_domain_of_im_pos hA hX hX1 hB₁ hTA hw_pos).2
  have hcomm := resolvent_commutator_of_mem_domain hA hX hB₁ hw hRw hRwc u hu
  have hsub : (⟨rescaledResolvent X hX a s z u,
      rescaledResolvent_mem_domain_of_isSelfAdjoint hA hX hX1 hB₁ hTA a hs hz u hu⟩ :
      A.domain) = (s : ℂ) • ⟨X.resolvent w u, hRw u hu⟩ :=
    Subtype.ext (by simp [rescaledResolvent_eq hX hs hz, w])
  rw [hsub, A.map_smul, rescaledResolvent_eq hX hs hz, _root_.smul_apply, ← smul_sub, hcomm]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  change (s : ℂ) • (X.resolvent w * B₁ * X.resolvent w) u =
    (s⁻¹ : ℂ) • (((s : ℂ) • X.resolvent w) * B₁ * ((s : ℂ) • X.resolvent w)) u
  simp only [mul_apply_eq_comp, _root_.smul_apply, ContinuousLinearMap.map_smul, smul_smul]
  rw [← mul_assoc (s⁻¹ : ℂ), inv_mul_cancel₀ hsC, one_mul]

private lemma rescaledResolvent_sub_apply {X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {a s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) (v : E) :
    z • rescaledResolvent X hX a s z v -
      (s⁻¹ : ℂ) • (X ⟨rescaledResolvent X hX a s z v,
        rescaledResolvent_mem_domain hX hs hz v⟩ -
        (a : ℂ) • rescaledResolvent X hX a s z v) = v := by
  have hw : ((s : ℂ) * z + (a : ℂ)).im ≠ 0 := im_mul_add_ofReal_ne_zero hs hz
  have hmem : (s : ℂ) * z + (a : ℂ) ∈ X.resolventSet := hX.mem_resolventSet_of_im_ne_zero hw
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hsol := LinearPMap.smul_sub_apply_resolvent hmem v
  set u : X.domain := ⟨X.resolvent ((s : ℂ) * z + (a : ℂ)) v,
    LinearPMap.resolvent_mem_domain hmem v⟩
  have hdom : (⟨rescaledResolvent X hX a s z v,
      rescaledResolvent_mem_domain hX hs hz v⟩ : X.domain) = (s : ℂ) • u :=
    Subtype.ext (by simp [rescaledResolvent_eq hX hs hz, u])
  rw [hdom, X.map_smul, rescaledResolvent_eq hX hs hz]
  simp only [u, _root_.smul_apply, smul_sub, smul_smul, inv_mul_cancel₀ hsC, one_smul]
  rw [mul_left_comm (s⁻¹ : ℂ) (a : ℂ) (s : ℂ), inv_mul_cancel₀ hsC, mul_one]
  have hrew : (z * (s : ℂ)) • X.resolvent ((s : ℂ) * z + (a : ℂ)) v -
      (X ⟨X.resolvent ((s : ℂ) * z + (a : ℂ)) v,
        LinearPMap.resolvent_mem_domain hmem v⟩ -
        (a : ℂ) • X.resolvent ((s : ℂ) * z + (a : ℂ)) v) =
      ((s : ℂ) * z + (a : ℂ)) • X.resolvent ((s : ℂ) * z + (a : ℂ)) v -
        X ⟨X.resolvent ((s : ℂ) * z + (a : ℂ)) v,
          LinearPMap.resolvent_mem_domain hmem v⟩ := by
    module
  exact hrew.trans hsol

/-- Resolvent commutator identity for an arbitrary bounded operator `W : E →L[ℂ] E`:
`W * R(z) - R(z) * W = s⁻¹ • (R(z) * B₁ * R(z))`. -/
theorem commutator_rescaledResolvent_clm {W B₁ : E →L[ℂ] E} {X : E →ₗ.[ℂ] E}
    (hX : IsSelfAdjoint X) (hB₁ : IsFormCommutator ((W : E →ₗ[ℂ] E).toPMap ⊤) X B₁)
    (a : ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) :
    W * rescaledResolvent X hX a s z - rescaledResolvent X hX a s z * W =
      (s⁻¹ : ℂ) • (rescaledResolvent X hX a s z * B₁ * rescaledResolvent X hX a s z) := by
  set R := rescaledResolvent X hX a s z
  set R' := rescaledResolvent X hX a s (starRingEnd ℂ z)
  have hz' : (starRingEnd ℂ z).im ≠ 0 := by simp [hz]
  have hR_adj : R.adjoint = R' := adjoint_rescaledResolvent X hX a s z
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  have hRv_mem : R v ∈ X.domain := rescaledResolvent_mem_domain hX hs hz v
  have hR'u_mem : R' u ∈ X.domain := rescaledResolvent_mem_domain hX hs hz' u
  set v' : X.domain := ⟨R v, hRv_mem⟩
  set u' : X.domain := ⟨R' u, hR'u_mem⟩
  have hv_id : z • (v' : E) - (s⁻¹ : ℂ) • (X v' - (a : ℂ) • (v' : E)) = v :=
    rescaledResolvent_sub_apply hX hs hz v
  have hu_id : (starRingEnd ℂ z) • (u' : E) - (s⁻¹ : ℂ) • (X u' - (a : ℂ) • (u' : E)) = u :=
    rescaledResolvent_sub_apply hX hs hz' u
  have h1 : ⟪u, (W * R) v⟫_ℂ =
      z * ⟪(u' : E), W (v' : E)⟫_ℂ - (s⁻¹ : ℂ) * ⟪X u', W (v' : E)⟫_ℂ +
        (s⁻¹ : ℂ) * (a : ℂ) * ⟪(u' : E), W (v' : E)⟫_ℂ := by
    rw [mul_apply_eq_comp]
    change ⟪u, W (v' : E)⟫_ℂ = _
    conv_lhs => rw [← hu_id]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_conj, ← Complex.ofReal_inv,
      Complex.conj_ofReal]
    ring
  have h2 : ⟪u, (R * W) v⟫_ℂ =
      z * ⟪(u' : E), W (v' : E)⟫_ℂ - (s⁻¹ : ℂ) * ⟪ContinuousLinearMap.adjoint W (u' : E), X v'⟫_ℂ +
        (s⁻¹ : ℂ) * (a : ℂ) * ⟪(u' : E), W (v' : E)⟫_ℂ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left, hR_adj]
    change ⟪(u' : E), W v⟫_ℂ = _
    conv_lhs => rw [← hv_id]
    simp only [W.map_sub, W.map_smul, inner_sub_right, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  have hcomm := (isFormCommutator_toPMap_top_iff W X B₁).mp hB₁ (u' : E) (v' : E) hR'u_mem hRv_mem
  have h4 : ⟪u, ((s⁻¹ : ℂ) • (R * B₁ * R)) v⟫_ℂ = (s⁻¹ : ℂ) * ⟪(u' : E), B₁ (v' : E)⟫_ℂ := by
    simp only [_root_.smul_apply, mul_apply_eq_comp, inner_smul_right]
    rw [← ContinuousLinearMap.adjoint_inner_left, hR_adj]
  rw [_root_.sub_apply, inner_sub_right, h1, h2, h4, hcomm]
  ring

/-- **Iterated resolvent commutator identity**: for `1 ≤ m ≤ n`,
`[A, R(z)] u = (∑ k ∈ Finset.Ico 1 m, (-1)^(k-1) s^(-k) (B k * R(z)^(k+1)) u)`
`+ (-1)^(m-1) s^(-m) (R(z) * B m * R(z)^m) u`. -/
theorem iterated_commutator_rescaledResolvent {A X : E →ₗ.[ℂ] E} (hX : IsSelfAdjoint X)
    {n : ℕ} {B : ℕ → (E →L[ℂ] E)} (hB : HasBoundedIteratedCommutators A X n B)
    (a : ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0)
    (hR_dom : ∀ u ∈ A.domain, rescaledResolvent X hX a s z u ∈ A.domain)
    (hR_comm : ∀ (u : E) (hu : u ∈ A.domain),
      A ⟨rescaledResolvent X hX a s z u, hR_dom u hu⟩ - rescaledResolvent X hX a s z (A ⟨u, hu⟩) =
        (s⁻¹ : ℂ) • (rescaledResolvent X hX a s z * B 1 * rescaledResolvent X hX a s z) u)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (u : E) (hu : u ∈ A.domain) :
    A ⟨rescaledResolvent X hX a s z u, hR_dom u hu⟩ - rescaledResolvent X hX a s z (A ⟨u, hu⟩) =
      (∑ k ∈ Finset.Ico 1 m,
        ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k) •
          (B k * rescaledResolvent X hX a s z ^ (k + 1)) u) +
        ((-1 : ℂ) ^ (m - 1) * (s⁻¹ : ℂ) ^ m) •
          (rescaledResolvent X hX a s z * B m * rescaledResolvent X hX a s z ^ m) u := by
  set R := rescaledResolvent X hX a s z
  have hB_succ := (hasBoundedIteratedCommutators_def A X n B).mp hB |>.2
  induction m with
  | zero => omega
  | succ m ih =>
    obtain h_eq | hm_gt := Nat.eq_or_lt_of_le hm1
    · have hm0 : m = 0 := by omega
      subst hm0
      simp only [Finset.Ico_self, Finset.sum_empty, zero_add, Nat.sub_self, pow_zero, one_mul,
        pow_one]
      exact hR_comm u hu
    · have hm1' : 1 ≤ m := Nat.lt_succ_iff.mp hm_gt
      have hmn' : m ≤ n := (Nat.le_succ m).trans hmn
      have hmlt : m < n := hmn
      rw [ih hm1' hmn', Finset.sum_Ico_succ_top hm1']
      have hBm_comm := commutator_rescaledResolvent_clm hX (hB_succ m hm1' hmlt) a hs hz
      have hRBm : R * B m = B m * R - (s⁻¹ : ℂ) • (R * B (m + 1) * R) :=
        eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (by simpa [R] using hBm_comm)).symm
      have hrem : (R * B m * R ^ m) u =
          (B m * R ^ (m + 1)) u - (s⁻¹ : ℂ) • (R * B (m + 1) * R ^ (m + 1)) u := by
        calc (R * B m * R ^ m) u
            = ((R * B m) * R ^ m) u := rfl
          _ = ((B m * R - (s⁻¹ : ℂ) • (R * B (m + 1) * R)) * R ^ m) u := by rw [hRBm]
          _ = (B m * (R * R ^ m) - (s⁻¹ : ℂ) • (R * B (m + 1) * (R * R ^ m))) u := by
              rw [sub_mul, smul_mul_assoc, mul_assoc (B m) R (R ^ m),
                mul_assoc (R * B (m + 1)) R (R ^ m)]
          _ = (B m * R ^ (m + 1)) u - (s⁻¹ : ℂ) • (R * B (m + 1) * R ^ (m + 1)) u := by
              rw [← pow_succ', _root_.sub_apply, _root_.smul_apply]
      rw [hrem, smul_sub, smul_smul]
      have hsign1 : (-1 : ℂ) ^ (m - 1) * (s⁻¹ : ℂ) ^ m * (s⁻¹ : ℂ) =
          -((-1 : ℂ) ^ m * (s⁻¹ : ℂ) ^ (m + 1)) := by
        have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm1'
        calc (-1 : ℂ) ^ (m - 1) * (s⁻¹ : ℂ) ^ m * (s⁻¹ : ℂ)
            = (-1 : ℂ) ^ (m - 1) * (s⁻¹ : ℂ) ^ (m + 1) := by rw [pow_succ]; ring
          _ = -((-1 : ℂ) ^ (m - 1 + 1) * (s⁻¹ : ℂ) ^ (m + 1)) := by rw [pow_succ]; ring
          _ = -((-1 : ℂ) ^ m * (s⁻¹ : ℂ) ^ (m + 1)) := by rw [hm_sub]
      rw [hsign1, Nat.add_sub_cancel, neg_smul, sub_neg_eq_add, add_assoc]

/-- Iterated resolvent commutator identity specialized to an unbounded self-adjoint operator `A`. -/
theorem iterated_commutator_rescaledResolvent_of_isSelfAdjoint {A X : E →ₗ.[ℂ] E}
    (hA : IsSelfAdjoint A) (hX : IsSelfAdjoint X)
    (hX1 : ∀ u : X.domain, ‖(u : E)‖ ^ 2 ≤ RCLike.re ⟪(u : E), X u⟫_ℂ)
    {n : ℕ} {B : ℕ → (E →L[ℂ] E)} (hB : HasBoundedIteratedCommutators A X n B)
    (hTA : ∀ u ∈ A.domain, lowerSemiboundedOneInv X hX hX1 u ∈ A.domain)
    (a : ℝ) {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0)
    {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (u : E) (hu : u ∈ A.domain) :
    A ⟨rescaledResolvent X hX a s z u,
        rescaledResolvent_mem_domain_of_isSelfAdjoint hA hX hX1
          ((hasBoundedIteratedCommutators_def A X n B).mp hB).1 hTA a hs hz u hu⟩ -
      rescaledResolvent X hX a s z (A ⟨u, hu⟩) =
      (∑ k ∈ Finset.Ico 1 m,
        ((-1 : ℂ) ^ (k - 1) * (s⁻¹ : ℂ) ^ k) •
          (B k * rescaledResolvent X hX a s z ^ (k + 1)) u) +
        ((-1 : ℂ) ^ (m - 1) * (s⁻¹ : ℂ) ^ m) •
          (rescaledResolvent X hX a s z * B m * rescaledResolvent X hX a s z ^ m) u :=
  iterated_commutator_rescaledResolvent hX hB a hs hz
    (rescaledResolvent_mem_domain_of_isSelfAdjoint hA hX hX1
      ((hasBoundedIteratedCommutators_def A X n B).mp hB).1 hTA a hs hz)
    (commutator_rescaledResolvent_of_isSelfAdjoint hA hX hX1
      ((hasBoundedIteratedCommutators_def A X n B).mp hB).1 hTA a hs hz)
    hm1 hmn u hu

end ResolventCommutator

end LinearPMap
