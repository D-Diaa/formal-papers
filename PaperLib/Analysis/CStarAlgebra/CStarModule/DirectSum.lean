/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Operator Order, Surjectivity, `ℓ²`-Direct Sums, and Central Scaling on Hilbert `C*`-Modules

This module develops the operator-order, surjectivity, direct-sum, and central multiplier
foundations for frames and generalized frames in Hilbert `C*`-modules (`CStarModule A E`).

## Main declarations

* `PaperLib.CStarModule.AdjointableMap.inner_apply_self_le`: Paschke's operator positivity
  inequality `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A` for arbitrary `T : AdjointableMap A E F` between
  complete Hilbert `C*`-modules.
* `PaperLib.CStarModule.AdjointableEnd.eq_zero_iff_forall_inner_self`,
  `PaperLib.CStarModule.AdjointableEnd.isSelfAdjoint_iff_forall_inner_self`,
  `PaperLib.CStarModule.AdjointableEnd.IsPositive`,
  `PaperLib.CStarModule.AdjointableEnd.isPositive_iff_spectralNonneg`,
  `PaperLib.CStarModule.AdjointableEnd.IsStrictlyPositive`, and
  `PaperLib.CStarModule.AdjointableEnd.isStrictlyPositive_iff_isPositive_and_isUnit`: complex
  polarization and quadratic-form characterizations of self-adjointness, spectral positivity, and
  strict positivity in `AdjointableEnd A E`.
* `PaperLib.CStarModule.AdjointableEnd.inner_ge_of_isPositive_of_norm_le`,
  `PaperLib.CStarModule.AdjointableMap.inner_symm_self_ge_of_norm_le`, and
  `PaperLib.CStarModule.AdjointableMap.surjective_tfae`: Arambašić's four-way surjectivity and
  bounded-below equivalence with sharp constant `m' = m ^ 2`.
* `PaperLib.CStarModule.DirectSum`, `PaperLib.CStarModule.DirectSum.proj`,
  `PaperLib.CStarModule.DirectSum.single`, and `PaperLib.CStarModule.DirectSum.hasSum_single`:
  infinite `ℓ²`-direct sum `⨁ i, K i` of Hilbert `C*`-modules, its `CStarModule` and Banach space
  structures, completeness, adjointable coordinate projections and inclusions, and unconditional
  series expansion.
* `PaperLib.CStarModule.AdjointableMap.centerSMul`: scaling of adjointable operators by elements of
  the center `Subring.center A` of a unital `C*`-algebra `A`.

## Source correspondence

* `lem:hmf-paschke` — `PaperLib.CStarModule.AdjointableMap.inner_apply_self_le`.
* `prop:hmf-quadratic-order` — `PaperLib.CStarModule.AdjointableEnd.eq_zero_iff_forall_inner_self`,
  `PaperLib.CStarModule.AdjointableEnd.isSelfAdjoint_iff_forall_inner_self`,
  `PaperLib.CStarModule.AdjointableEnd.IsPositive`,
  `PaperLib.CStarModule.AdjointableEnd.IsPositive.isSelfAdjoint`,
  `PaperLib.CStarModule.AdjointableEnd.isPositive_iff_spectralNonneg`,
  `PaperLib.CStarModule.AdjointableEnd.IsStrictlyPositive`,
  `PaperLib.CStarModule.AdjointableEnd.isStrictlyPositive_iff_isPositive_and_isUnit`.
* `lem:hmf-positive-norm-lower` —
  `PaperLib.CStarModule.AdjointableEnd.inner_ge_of_isPositive_of_norm_le`,
  `PaperLib.CStarModule.AdjointableEnd.isUnit_of_isPositive_of_norm_le`.
* `thm:hmf-arambasic-surjective` —
  `PaperLib.CStarModule.AdjointableMap.inner_symm_self_ge_of_norm_le`,
  `PaperLib.CStarModule.AdjointableMap.surjective_tfae`.
* `def:hmf-l2-direct-sum` — `PaperLib.CStarModule.DirectSum`.
* `thm:hmf-l2-direct-sum-complete` — `PaperLib.CStarModule.DirectSum.norm_sum_inner_le`,
  `PaperLib.CStarModule.DirectSum.summable_inner_pair`,
  `PaperLib.CStarModule.DirectSum.instCStarModule`,
  `PaperLib.CStarModule.DirectSum.instCompleteSpace`, `PaperLib.CStarModule.DirectSum.proj`,
  `PaperLib.CStarModule.DirectSum.single`, `PaperLib.CStarModule.DirectSum.hasSum_single`,
  `PaperLib.CStarModule.AdjointableMap.centerSMul`,
  `PaperLib.CStarModule.AdjointableMap.inner_centerSMul_self`.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology

namespace PaperLib.CStarModule
open _root_.CStarModule

/-! ### 1. Paschke's Operator Positivity Inequality for General Adjointable Maps -/

namespace AdjointableMap

section Paschke
open WithCStarModule
variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F] [CompleteSpace F]

/-- Paschke's `A`-valued operator positivity inequality `⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A`
for any bundled adjointable operator `T : AdjointableMap A E F` between complete Hilbert
`C*`-modules. -/
theorem inner_apply_self_le (T : AdjointableMap A E F) (x : E) :
    ⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A := by
  let eL : C⋆ᵐᵒᵈ(A, E × F) ≃L[ℂ] E × F := equivL (R := ℂ) (A := A) (E := E × F)
  let fwd : C⋆ᵐᵒᵈ(A, E × F) →L[ℂ] C⋆ᵐᵒᵈ(A, E × F) :=
    (eL.symm : E × F →L[ℂ] C⋆ᵐᵒᵈ(A, E × F)) ∘L
      (ContinuousLinearMap.inr ℂ E F ∘L
        (T.toContinuousLinearMap ∘L
          (ContinuousLinearMap.fst ℂ E F ∘L (eL : C⋆ᵐᵒᵈ(A, E × F) →L[ℂ] E × F))))
  let adj : C⋆ᵐᵒᵈ(A, E × F) →L[ℂ] C⋆ᵐᵒᵈ(A, E × F) :=
    (eL.symm : E × F →L[ℂ] C⋆ᵐᵒᵈ(A, E × F)) ∘L
      (ContinuousLinearMap.inl ℂ E F ∘L
        (T.adjoint ∘L
          (ContinuousLinearMap.snd ℂ E F ∘L (eL : C⋆ᵐᵒᵈ(A, E × F) →L[ℂ] E × F))))
  let M : AdjointableEnd A C⋆ᵐᵒᵈ(A, E × F) :=
    { toContinuousLinearMap := fwd
      adjoint := adj
      inner_map_left' := fun p q ↦ by
        simp [fwd, adj, eL, WithCStarModule.prod_inner, T.inner_map_left] }
  have hM_apply : ∀ q : C⋆ᵐᵒᵈ(A, E × F), M q = fwd q := fun _ ↦ rfl
  have hM_norm : ‖M‖ ≤ ‖T‖ := by
    refine M.opNorm_le_bound (norm_nonneg T) fun p ↦ ?_
    have hp_eq : ‖M p‖ = ‖T p.fst‖ := by
      rw [hM_apply p, WithCStarModule.prod_norm]
      simp [fwd, eL, ← norm_eq_sqrt_norm_inner_self (A := A)]
    rw [hp_eq]
    calc ‖T p.fst‖ ≤ ‖T‖ * ‖p.fst‖ := T.le_opNorm p.fst
      _ ≤ ‖T‖ * ‖p‖ := by
        gcongr
        exact (le_max_left ‖p.fst‖ ‖p.snd‖).trans (max_le_prod_norm p)
  have hM_sq : ‖M‖ ^ 2 ≤ ‖T‖ ^ 2 := by gcongr
  let x₀ : C⋆ᵐᵒᵈ(A, E × F) := (equiv A (E × F)).symm (x, 0)
  have hstep := M.inner_map_self_le x₀
  have hlhs : ⟪M x₀, M x₀⟫_A = ⟪T x, T x⟫_A := by
    rw [hM_apply x₀]
    simp [fwd, eL, x₀, WithCStarModule.prod_inner]
  have hrhs : ‖M‖ ^ 2 • ⟪x₀, x₀⟫_A = ‖M‖ ^ 2 • ⟪x, x⟫_A := by
    simp [x₀, WithCStarModule.prod_inner]
  rw [hlhs, hrhs] at hstep
  refine hstep.trans ?_
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr hM_sq) inner_self_nonneg

end Paschke
end AdjointableMap

/-! ### 2. Polarization, Self-Adjointness, Positivity, and Strict Positivity -/

namespace AdjointableEnd

section Polarization
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]

/-- Complex polarization criterion: an adjointable endomorphism `T : AdjointableEnd A E` vanishes
if and only if its `A`-valued quadratic form `x ↦ ⟪x, T x⟫_A` vanishes identically. -/
theorem eq_zero_iff_forall_inner_self {T : AdjointableEnd A E} :
    T = 0 ↔ ∀ x : E, ⟪x, T x⟫_A = 0 := by
  refine ⟨fun h x ↦ by simp [h], fun h ↦ _root_.CStarModule.AdjointableMap.ext fun y ↦ ?_⟩
  have hsym : ∀ x w : E, ⟪x, T w⟫_A + ⟪w, T x⟫_A = 0 := fun x w ↦ by
    have hxw := h (x + w)
    rw [map_add, _root_.CStarModule.inner_add_left, _root_.CStarModule.inner_add_right,
      _root_.CStarModule.inner_add_right, h x, h w, zero_add, add_zero] at hxw
    exact hxw
  have hskew : ∀ x w : E, ⟪w, T x⟫_A = ⟪x, T w⟫_A := fun x w ↦ by
    have hi := hsym x (Complex.I • w)
    rw [map_smul, inner_smul_right_complex, inner_smul_left_complex,
      Complex.star_def, Complex.conj_I] at hi
    have hi' := congrArg ((-Complex.I) • ·) hi
    rw [smul_add, smul_smul, smul_smul, smul_zero] at hi'
    have hI₁ : (-Complex.I) * Complex.I = 1 := by simp
    have hI₂ : (-Complex.I) * (-Complex.I) = -1 := by simp
    rw [hI₁, hI₂, one_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hi'
    exact hi'.symm
  refine ext_inner_left A fun x ↦ ?_
  rw [_root_.CStarModule.AdjointableMap.zero_apply, _root_.CStarModule.inner_zero_right]
  have h2 := hsym x y
  rw [hskew x y, ← two_smul ℂ ⟪x, T y⟫_A] at h2
  have hhalf := congrArg ((2 : ℂ)⁻¹ • ·) h2
  simpa [smul_smul] using hhalf

/-- Extensionality of adjointable endomorphisms via their `A`-valued quadratic forms. -/
theorem ext_inner_self {T S : AdjointableEnd A E}
    (h : ∀ x : E, ⟪x, T x⟫_A = ⟪x, S x⟫_A) : T = S :=
  sub_eq_zero.mp <| eq_zero_iff_forall_inner_self.mpr fun x ↦ by
    rw [_root_.CStarModule.AdjointableMap.sub_apply', _root_.CStarModule.inner_sub_right,
      h x, sub_self]

/-- An adjointable endomorphism `T : AdjointableEnd A E` is self-adjoint if and only if
`⟪x, T x⟫_A` is self-adjoint in `A` for every `x : E`. -/
theorem isSelfAdjoint_iff_forall_inner_self {T : AdjointableEnd A E} :
    IsSelfAdjoint T ↔ ∀ x : E, IsSelfAdjoint ⟪x, T x⟫_A := by
  rw [IsSelfAdjoint, ← sub_eq_zero, eq_zero_iff_forall_inner_self]
  refine forall_congr' fun x ↦ ?_
  rw [_root_.CStarModule.AdjointableMap.sub_apply', _root_.CStarModule.inner_sub_right,
    _root_.CStarModule.AdjointableMap.star_apply,
    ← T.inner_map_left, ← star_inner, sub_eq_zero, IsSelfAdjoint]

/-- An adjointable endomorphism `T : AdjointableEnd A E` is positive if `0 ≤ ⟪x, T x⟫_A` in `A`
for every `x : E`. -/
@[expose] def IsPositive (T : AdjointableEnd A E) : Prop := ∀ x : E, 0 ≤ ⟪x, T x⟫_A

lemma isPositive_def (T : AdjointableEnd A E) :
    IsPositive T = ∀ x : E, 0 ≤ ⟪x, T x⟫_A := rfl

@[grind =] lemma isPositive_iff {T : AdjointableEnd A E} :
    IsPositive T ↔ ∀ x : E, 0 ≤ ⟪x, T x⟫_A := Iff.rfl

/-- An adjointable endomorphism `T : AdjointableEnd A E` is strictly positive if there exists
`α > 0` such that `α • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A` for every `x : E`. -/
@[expose] def IsStrictlyPositive (T : AdjointableEnd A E) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ x : E, α • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A

lemma isStrictlyPositive_def (T : AdjointableEnd A E) :
    IsStrictlyPositive T = ∃ α : ℝ, 0 < α ∧ ∀ x : E, α • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A := rfl

@[grind =] lemma isStrictlyPositive_iff {T : AdjointableEnd A E} :
    IsStrictlyPositive T ↔ ∃ α : ℝ, 0 < α ∧ ∀ x : E, α • ⟪x, x⟫_A ≤ ⟪x, T x⟫_A := Iff.rfl

/-- For any `T : AdjointableMap A F E`, the composition `T.comp T.symm` is positive in
`AdjointableEnd A E`. -/
lemma isPositive_comp_symm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F]
    (T : AdjointableMap A F E) : IsPositive (T.comp T.symm) := fun x ↦ by
  rw [_root_.CStarModule.AdjointableMap.comp_apply, _root_.CStarModule.AdjointableMap.symm_apply,
    T.inner_map_right]
  exact inner_self_nonneg

/-- For any `T : AdjointableMap A E F`, the composition `T.symm.comp T` is positive in
`AdjointableEnd A E`. -/
lemma isPositive_symm_comp {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F]
    (T : AdjointableMap A E F) : IsPositive (T.symm.comp T) := by
  simpa using isPositive_comp_symm T.symm

private lemma algebraMap_real_apply (r : ℝ) (x : E) :
    (algebraMap ℝ (AdjointableEnd A E) r) x = r • x := by
  rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
    _root_.CStarModule.AdjointableMap.smul_apply', _root_.CStarModule.AdjointableMap.one_apply,
    Complex.coe_smul]

end Polarization

section OrderCharacterization
variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]

/-- Every positive adjointable endomorphism is self-adjoint. -/
theorem IsPositive.isSelfAdjoint {T : AdjointableEnd A E} (hT : IsPositive T) :
    IsSelfAdjoint T :=
  isSelfAdjoint_iff_forall_inner_self.mpr fun x ↦ .of_nonneg (hT x)

/-- Every strictly positive adjointable endomorphism is positive. -/
theorem IsStrictlyPositive.isPositive {T : AdjointableEnd A E} (hT : IsStrictlyPositive T) :
    IsPositive T := by
  rcases hT with ⟨α, hα, hle⟩
  intro x
  exact (smul_nonneg hα.le _root_.CStarModule.inner_self_nonneg).trans (hle x)

/-- Every strictly positive adjointable endomorphism is self-adjoint. -/
theorem IsStrictlyPositive.isSelfAdjoint {T : AdjointableEnd A E} (hT : IsStrictlyPositive T) :
    IsSelfAdjoint T := hT.isPositive.isSelfAdjoint

section CompleteOrder
variable [CompleteSpace E]

/-- Equivalence between quadratic-form positivity (`IsPositive T`) and spectral nonnegativity
`0 ≤ T` in the unital `C*`-algebra `AdjointableEnd A E`. -/
theorem isPositive_iff_spectralNonneg {T : AdjointableEnd A E} :
    IsPositive T ↔
      @LE.le (AdjointableEnd A E) (CStarAlgebra.spectralOrder (AdjointableEnd A E)).toLE 0 T := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  refine ⟨fun hT ↦ ?_, fun hT x ↦ ?_⟩
  · have hTsa : IsSelfAdjoint T := hT.isSelfAdjoint
    let U : AdjointableEnd A E := T⁻
    have hU : 0 ≤ U := CFC.negPart_nonneg T
    have hUsa : IsSelfAdjoint U := .of_nonneg hU
    have hTU : T * U = -(U * U) := by
      have hdecomp : T⁺ - U = T := CFC.posPart_sub_negPart T
      rw [← hdecomp, sub_mul, CFC.posPart_mul_negPart T, zero_sub]
    let V : AdjointableEnd A E := CFC.sqrt U
    have hVsa : IsSelfAdjoint V := .of_nonneg (CFC.sqrt_nonneg U)
    have hVV : V * V = U := CFC.sqrt_mul_sqrt_self U
    have hVU : ∀ x : E, V (U x) = 0 := fun x ↦ by
      have hpos : 0 ≤ ⟪U x, T (U x)⟫_A := hT (U x)
      have heq : ⟪U x, T (U x)⟫_A = -⟪V (U x), V (U x)⟫_A := by
        calc ⟪U x, T (U x)⟫_A
            = ⟪U x, (T * U) x⟫_A := rfl
          _ = ⟪U x, (-(U * U)) x⟫_A := by rw [hTU]
          _ = -⟪U x, U (U x)⟫_A := by
            rw [_root_.CStarModule.AdjointableMap.neg_apply, _root_.CStarModule.inner_neg_right]
            rfl
          _ = -⟪U x, (V * V) (U x)⟫_A := by rw [hVV]
          _ = -⟪V (U x), V (U x)⟫_A := by
            rw [_root_.CStarModule.AdjointableMap.mul_apply, V.inner_map_left,
              ← _root_.CStarModule.AdjointableMap.star_apply, hVsa.star_eq]
      rw [heq, le_neg, neg_zero] at hpos
      exact inner_self.mp (le_antisymm hpos inner_self_nonneg)
    have hUU : star U * U = 0 := by
      ext x
      rw [hUsa.star_eq, _root_.CStarModule.AdjointableMap.mul_apply,
        _root_.CStarModule.AdjointableMap.zero_apply]
      calc U (U x) = (V * V) (U x) := by rw [hVV]
        _ = V (V (U x)) := rfl
        _ = 0 := by rw [hVU x, map_zero]
    have hU0 : U = 0 := by
      have hnorm : ‖U‖ * ‖U‖ = 0 := by rw [← CStarRing.norm_star_mul_self, hUU, norm_zero]
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
    rw [← CFC.posPart_sub_negPart T]
    change 0 ≤ T⁺ - U
    rw [hU0, sub_zero]
    exact CFC.posPart_nonneg T
  · let R : AdjointableEnd A E := CFC.sqrt T
    have hRsa : IsSelfAdjoint R := .of_nonneg (CFC.sqrt_nonneg T)
    have hRR : R * R = T := CFC.sqrt_mul_sqrt_self T
    calc (0 : A) ≤ ⟪R x, R x⟫_A := inner_self_nonneg
      _ = ⟪x, (R * R) x⟫_A := by
        rw [R.inner_map_left, ← _root_.CStarModule.AdjointableMap.star_apply, hRsa.star_eq]; rfl
      _ = ⟪x, T x⟫_A := by rw [hRR]

/-- Spectral order comparison `S ≤ T` in `AdjointableEnd A E` is equivalent to the pointwise
`A`-valued quadratic-form inequality `∀ x : E, ⟪x, S x⟫_A ≤ ⟪x, T x⟫_A`. -/
theorem spectralLE_iff_forall_inner_le {S T : AdjointableEnd A E} :
    @LE.le (AdjointableEnd A E) (CStarAlgebra.spectralOrder (AdjointableEnd A E)).toLE S T ↔
      ∀ x : E, ⟪x, S x⟫_A ≤ ⟪x, T x⟫_A := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  rw [← sub_nonneg, ← isPositive_iff_spectralNonneg, isPositive_iff]
  refine forall_congr' fun x ↦ ?_
  rw [_root_.CStarModule.AdjointableMap.sub_apply', _root_.CStarModule.inner_sub_right, sub_nonneg]

/-- An adjointable endomorphism `T : AdjointableEnd A E` on a complete Hilbert `C*`-module is
strictly positive if and only if it is positive and invertible in `AdjointableEnd A E`. -/
theorem isStrictlyPositive_iff_isPositive_and_isUnit {T : AdjointableEnd A E} :
    IsStrictlyPositive T ↔ IsPositive T ∧ IsUnit T := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  refine ⟨fun hT ↦ ⟨hT.isPositive, ?_⟩, fun ⟨hpos, hunit⟩ ↦ ?_⟩
  · rcases hT with ⟨α, hα, hle⟩
    have halg_le : algebraMap ℝ (AdjointableEnd A E) α ≤ T := by
      rw [spectralLE_iff_forall_inner_le]
      intro x
      rw [algebraMap_real_apply, inner_smul_right_real]
      exact hle x
    have halg_pos : 0 ≤ algebraMap ℝ (AdjointableEnd A E) α := by
      rw [← isPositive_iff_spectralNonneg, isPositive_iff]
      intro x
      rw [algebraMap_real_apply, inner_smul_right_real]
      exact smul_nonneg hα.le inner_self_nonneg
    have halg_unit : IsUnit (algebraMap ℝ (AdjointableEnd A E) α) :=
      (isUnit_iff_ne_zero.mpr hα.ne').map (algebraMap ℝ (AdjointableEnd A E))
    have halg_sp : _root_.IsStrictlyPositive (algebraMap ℝ (AdjointableEnd A E) α) :=
      ⟨halg_pos, halg_unit⟩
    exact CStarAlgebra.isUnit_of_le (algebraMap ℝ (AdjointableEnd A E) α) halg_le
  · obtain (hsub | hnontriv) := subsingleton_or_nontrivial (AdjointableEnd A E)
    · refine ⟨1, one_pos, fun x ↦ ?_⟩
      have hx0 : x = 0 := by
        calc x = (1 : AdjointableEnd A E) x := rfl
          _ = (0 : AdjointableEnd A E) x := by rw [Subsingleton.elim (1 : AdjointableEnd A E) 0]
          _ = 0 := rfl
      simp [hx0]
    · obtain ⟨u, rfl⟩ := hunit
      have hu_nonneg : (0 : AdjointableEnd A E) ≤ u := isPositive_iff_spectralNonneg.mp hpos
      have huinv_nonneg : (0 : AdjointableEnd A E) ≤ (↑u⁻¹ : AdjointableEnd A E) :=
        CFC.inv_nonneg_of_nonneg u hu_nonneg
      have huinv_ne : (↑u⁻¹ : AdjointableEnd A E) ≠ 0 := Units.ne_zero u⁻¹
      have hnorm_pos : 0 < ‖(↑u⁻¹ : AdjointableEnd A E)‖ := norm_pos_iff.mpr huinv_ne
      let r : ℝ := ‖(↑u⁻¹ : AdjointableEnd A E)‖
      have huinv_le : (↑u⁻¹ : AdjointableEnd A E) ≤ algebraMap ℝ (AdjointableEnd A E) r :=
        IsSelfAdjoint.le_algebraMap_norm_self _
      let v : (AdjointableEnd A E)ˣ :=
        Units.map (algebraMap ℝ (AdjointableEnd A E)).toMonoidHom (Units.mk0 r hnorm_pos.ne')
      have hv_coe : (v : AdjointableEnd A E) = algebraMap ℝ (AdjointableEnd A E) r := rfl
      have hvinv_coe : (↑v⁻¹ : AdjointableEnd A E) = algebraMap ℝ (AdjointableEnd A E) r⁻¹ := by
        change algebraMap ℝ (AdjointableEnd A E) (↑(Units.mk0 r hnorm_pos.ne')⁻¹ : ℝ) = _
        simp
      have hinv_le : (↑v⁻¹ : AdjointableEnd A E) ≤ (↑(u⁻¹)⁻¹ : AdjointableEnd A E) :=
        CStarAlgebra.inv_le_inv huinv_nonneg (hv_coe ▸ huinv_le)
      rw [inv_inv, hvinv_coe, spectralLE_iff_forall_inner_le] at hinv_le
      refine ⟨r⁻¹, inv_pos.mpr hnorm_pos, fun x ↦ ?_⟩
      have hx := hinv_le x
      rwa [algebraMap_real_apply, inner_smul_right_real] at hx

/-- Every strictly positive adjointable endomorphism on a complete Hilbert `C*`-module is a unit. -/
theorem IsStrictlyPositive.isUnit {T : AdjointableEnd A E} (hT : IsStrictlyPositive T) :
    IsUnit T := (isStrictlyPositive_iff_isPositive_and_isUnit.mp hT).2

/-! ### 3. Sharp Norm-to-Order Lower Bound and Arambašić's Surjectivity Equivalence -/

/-- Sharp norm-to-order lower bound for positive adjointable endomorphisms: if `S` is positive and
bounded below in norm by `m > 0` (`∀ y, m * ‖y‖ ≤ ‖S y‖`), then `m • ⟪y, y⟫_A ≤ ⟪y, S y⟫_A`
for every `y : E`. -/
theorem inner_ge_of_isPositive_of_norm_le {S : AdjointableEnd A E}
    (hS : IsPositive S) {m : ℝ} (hm : 0 < m) (hnorm : ∀ y : E, m * ‖y‖ ≤ ‖S y‖) (y : E) :
    m • ⟪y, y⟫_A ≤ ⟪y, S y⟫_A := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  have hS_nonneg : (0 : AdjointableEnd A E) ≤ S := isPositive_iff_spectralNonneg.mp hS
  have h_open : ∀ r : ℝ, 0 < r → r < m → r • ⟪y, y⟫_A ≤ ⟪y, S y⟫_A := by
    intro r hr0 hrm
    let R₀ : AdjointableEnd A E := algebraMap ℝ (AdjointableEnd A E) r
    have hR₀_nonneg : 0 ≤ R₀ := by
      rw [← isPositive_iff_spectralNonneg, isPositive_iff]
      intro z
      rw [algebraMap_real_apply, inner_smul_right_real]
      exact smul_nonneg hr0.le inner_self_nonneg
    have hR₀_norm : ‖R₀‖ ≤ r := by
      refine R₀.opNorm_le_bound hr0.le fun z ↦ ?_
      rw [algebraMap_real_apply, norm_smul, Real.norm_of_nonneg hr0.le]
    let X : AdjointableEnd A E := R₀ - S
    have hXsa : IsSelfAdjoint X :=
      (IsSelfAdjoint.of_nonneg hR₀_nonneg).sub (IsSelfAdjoint.of_nonneg hS_nonneg)
    have hX_le : X ≤ R₀ := sub_le_self R₀ hS_nonneg
    let U : AdjointableEnd A E := X⁺
    have hU_nonneg : 0 ≤ U := CFC.posPart_nonneg X
    have hU_norm : ‖U‖ ≤ r := by
      calc ‖U‖ = ‖X⁺‖ := rfl
        _ ≤ ‖R₀⁺‖ := CStarAlgebra.norm_posPart_mono hX_le
        _ = ‖R₀‖ := by rw [(CFC.posPart_eq_self R₀).mpr hR₀_nonneg]
        _ ≤ r := hR₀_norm
    have hU_le_R₀ : U ≤ R₀ := by
      refine (IsSelfAdjoint.le_algebraMap_norm_self U).trans ?_
      rw [spectralLE_iff_forall_inner_le]
      intro z
      rw [algebraMap_real_apply, algebraMap_real_apply, inner_smul_right_real,
        inner_smul_right_real, ← sub_nonneg, ← sub_smul]
      exact smul_nonneg (sub_nonneg.mpr hU_norm) inner_self_nonneg
    have hdiff_nonneg : 0 ≤ R₀ - U := sub_nonneg.mpr hU_le_R₀
    have hdiff_le : R₀ - U ≤ R₀ := sub_le_self R₀ hU_nonneg
    have hdiff_norm : ‖R₀ - U‖ ≤ r :=
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg hdiff_le hdiff_nonneg).trans hR₀_norm
    have hSU : S * U = (R₀ - U) * U := by
      have hS_eq : S = R₀ - X := (sub_sub_cancel R₀ S).symm
      have hX_eq : X = U - X⁻ := (CFC.posPart_sub_negPart X).symm
      have hlin : R₀ - (U - X⁻) = (R₀ - U) + X⁻ := by abel
      rw [hS_eq, hX_eq, hlin, add_mul, CFC.negPart_mul_posPart X, add_zero]
    have hU_zero : U = 0 := by
      ext z
      rw [_root_.CStarModule.AdjointableMap.zero_apply]
      have hz_bound : m * ‖U z‖ ≤ r * ‖U z‖ := by
        calc m * ‖U z‖ ≤ ‖S (U z)‖ := hnorm (U z)
          _ = ‖(S * U) z‖ := rfl
          _ = ‖((R₀ - U) * U) z‖ := by rw [hSU]
          _ = ‖(R₀ - U) (U z)‖ := rfl
          _ ≤ ‖R₀ - U‖ * ‖U z‖ := (R₀ - U).le_opNorm (U z)
          _ ≤ r * ‖U z‖ := by gcongr
      have h0 : ‖U z‖ ≤ 0 := by nlinarith
      exact norm_le_zero_iff.mp h0
    have hR₀_le_S : R₀ ≤ S := by
      have hX_nonpos : X ≤ 0 := (CFC.posPart_eq_zero_iff X).mp hU_zero
      exact sub_nonpos.mp hX_nonpos
    have hy := spectralLE_iff_forall_inner_le.mp hR₀_le_S y
    rwa [algebraMap_real_apply, inner_smul_right_real] at hy
  let seq : ℕ → ℝ := fun n ↦ m * (1 - ((n : ℝ) + 2)⁻¹)
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by
    refine mul_pos hm ?_
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hn)
  have hseq_lt : ∀ n, seq n < m := fun n ↦ by
    dsimp [seq]
    have hinv : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity)
    nlinarith
  have hseq_tendsto : Tendsto seq atTop (𝓝 m) := by
    have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((n : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hinv0
    simpa [seq] using h1.const_mul m
  have hlim : Tendsto (fun n ↦ seq n • ⟪y, y⟫_A) atTop (𝓝 (m • ⟪y, y⟫_A)) :=
    hseq_tendsto.smul_const ⟪y, y⟫_A
  have hdiff_lim : Tendsto (fun n ↦ ⟪y, S y⟫_A - seq n • ⟪y, y⟫_A) atTop
      (𝓝 (⟪y, S y⟫_A - m • ⟪y, y⟫_A)) := tendsto_const_nhds.sub hlim
  exact sub_nonneg.mp <| IsClosed.mem_of_tendsto CStarAlgebra.isClosed_nonneg hdiff_lim <|
    Eventually.of_forall fun n ↦ sub_nonneg.mpr (h_open (seq n) (hseq_pos n) (hseq_lt n))

/-- Any positive adjointable endomorphism on a complete Hilbert `C*`-module that is bounded below
in norm by `m > 0` is strictly positive and invertible in `AdjointableEnd A E`. -/
theorem isUnit_of_isPositive_of_norm_le {S : AdjointableEnd A E}
    (hS : IsPositive S) {m : ℝ} (hm : 0 < m) (hnorm : ∀ y : E, m * ‖y‖ ≤ ‖S y‖) :
    IsUnit S :=
  IsStrictlyPositive.isUnit ⟨m, hm, inner_ge_of_isPositive_of_norm_le hS hm hnorm⟩

end CompleteOrder
end OrderCharacterization
end AdjointableEnd

namespace AdjointableMap

section Arambasic
open _root_.CStarModule.AdjointableMap
variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F] [CompleteSpace F]

/-- Arambašić's sharp quantitative lower-bound transfer: if `0 < m` and
`∀ y : F, m * ‖y‖ ≤ ‖T.symm y‖`, then `∀ y : F, m ^ 2 • ⟪y, y⟫_A ≤ ⟪T.symm y, T.symm y⟫_A`. -/
theorem inner_symm_self_ge_of_norm_le (T : AdjointableMap A E F) {m : ℝ} (hm : 0 < m)
    (hnorm : ∀ y : F, m * ‖y‖ ≤ ‖T.symm y‖) (y : F) :
    m ^ 2 • ⟪y, y⟫_A ≤ ⟪T.symm y, T.symm y⟫_A := by
  let S : AdjointableEnd A F := T.comp T.symm
  have hS_pos : AdjointableEnd.IsPositive S := AdjointableEnd.isPositive_comp_symm T
  have hS_norm : ∀ z : F, m ^ 2 * ‖z‖ ≤ ‖S z‖ := fun z ↦ by
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hsq : (m * ‖z‖) ^ 2 ≤ ‖z‖ * ‖S z‖ := by
        calc (m * ‖z‖) ^ 2 ≤ ‖T.symm z‖ ^ 2 :=
              pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg z)) (hnorm z) 2
          _ = ‖⟪T.symm z, T.symm z⟫_A‖ := norm_sq_eq A
          _ = ‖⟪z, S z⟫_A‖ := by
              rw [comp_apply, symm_apply, T.inner_map_right]
          _ ≤ ‖z‖ * ‖S z‖ := norm_inner_le F
      nlinarith
  have hge := AdjointableEnd.inner_ge_of_isPositive_of_norm_le hS_pos (sq_pos_of_pos hm) hS_norm y
  rwa [comp_apply, symm_apply, T.inner_map_right] at hge

variable [CompleteSpace E]

/-- Arambašić's four-way surjectivity equivalence for an adjointable map
`T : AdjointableMap A E F` between complete Hilbert `C*`-modules:
1. `Function.Surjective T`;
2. `∃ m : ℝ, 0 < m ∧ ∀ y : F, m * ‖y‖ ≤ ‖T.symm y‖`;
3. `∃ m' : ℝ, 0 < m' ∧ ∀ y : F, m' • ⟪y, y⟫_A ≤ ⟪T.symm y, T.symm y⟫_A`;
4. `AdjointableEnd.IsStrictlyPositive (T.comp T.symm)`. -/
theorem surjective_tfae (T : AdjointableMap A E F) :
    List.TFAE
      [Function.Surjective T,
       ∃ m : ℝ, 0 < m ∧ ∀ y : F, m * ‖y‖ ≤ ‖T.symm y‖,
       ∃ m' : ℝ, 0 < m' ∧ ∀ y : F, m' • ⟪y, y⟫_A ≤ ⟪T.symm y, T.symm y⟫_A,
       AdjointableEnd.IsStrictlyPositive (T.comp T.symm)] := by
  tfae_have 1 → 2 := fun hsurj ↦ by
    obtain ⟨C, hC, hpre⟩ := T.toContinuousLinearMap.exists_preimage_norm_le hsurj
    refine ⟨C⁻¹, inv_pos.mpr hC, fun y ↦ ?_⟩
    by_cases hy : y = 0
    · simp [hy]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      obtain ⟨x, hTx, hx_norm⟩ := hpre y
      have hsq : ‖y‖ ^ 2 ≤ C * ‖y‖ * ‖T.symm y‖ := by
        calc ‖y‖ ^ 2 = ‖⟪y, y⟫_A‖ := norm_sq_eq A
          _ = ‖⟪T x, y⟫_A‖ := by rw [← hTx]; rfl
          _ = ‖⟪x, T.symm y⟫_A‖ := by rw [T.inner_map_left]; rfl
          _ ≤ ‖x‖ * ‖T.symm y‖ := norm_inner_le E
          _ ≤ (C * ‖y‖) * ‖T.symm y‖ := by gcongr
      have hmul : ‖y‖ ≤ C * ‖T.symm y‖ := by nlinarith
      exact (inv_mul_le_iff₀' hC).mpr (by linarith)
  tfae_have 2 → 3 := fun ⟨m, hm, hnorm⟩ ↦
    ⟨m ^ 2, sq_pos_of_pos hm, inner_symm_self_ge_of_norm_le T hm hnorm⟩
  tfae_have 3 ↔ 4 := by
    rw [AdjointableEnd.isStrictlyPositive_iff]
    refine exists_congr fun m' ↦ and_congr_right fun _ ↦ forall_congr' fun y ↦ ?_
    rw [comp_apply, symm_apply, T.inner_map_right]
  tfae_have 4 → 1 := fun hsp y ↦ by
    obtain ⟨u, hu⟩ := hsp.isUnit
    let w : AdjointableEnd A F := ↑u⁻¹
    refine ⟨T.symm (w y), ?_⟩
    have hmul : (T.comp T.symm) (w y) = y := by
      calc (T.comp T.symm) (w y) = ((u : AdjointableEnd A F) * w) y := by rw [hu]; rfl
        _ = (1 : AdjointableEnd A F) y := by rw [Units.mul_inv]
        _ = y := rfl
    exact hmul
  tfae_finish

/-- An adjointable map between complete Hilbert `C*`-modules is surjective if and only if its
composition with its adjoint `T.comp T.symm` is strictly positive. -/
theorem surjective_iff_isStrictlyPositive_comp_symm (T : AdjointableMap A E F) :
    Function.Surjective T ↔ AdjointableEnd.IsStrictlyPositive (T.comp T.symm) :=
  (surjective_tfae T).out 1 4

end Arambasic
end AdjointableMap

/-! ### 4. Infinite `ℓ²`-Direct Sum `PaperLib.CStarModule.DirectSum A K` -/

/-- The infinite Hilbert `ℓ²`-direct sum `⨁ i, K i` of a family `K : ι → Type*` of Hilbert
`C*`-modules over `A`, consisting of coordinate families `y : ∀ i : ι, K i` whose self-inner
products `fun i ↦ ⟪y i, y i⟫_A` are unconditionally summable in `A`. -/
structure DirectSum (A : Type*) {ι : Type*} (K : ι → Type*)
    [TopologicalSpace A] [AddCommMonoid A] [∀ i, Inner A (K i)] where
  /-- Underlying coordinate family `∀ i : ι, K i`. -/
  toFun : ∀ i : ι, K i
  /-- Unconditional summability in `A` of `fun i ↦ ⟪toFun i, toFun i⟫_A`. -/
  summable_inner' : Summable (fun i ↦ ⟪toFun i, toFun i⟫_A)

namespace DirectSum

section Coercion
variable {A ι : Type*} {K : ι → Type*} [TopologicalSpace A] [AddCommMonoid A] [∀ i, Inner A (K i)]

/-- Coordinatewise function coercion on `DirectSum A K`. -/
instance instDFunLike : DFunLike (DirectSum A K) ι K where
  coe := toFun
  coe_injective y z h := by cases y; cases z; congr

@[ext]
theorem ext {y z : DirectSum A K} (h : ∀ i, y i = z i) : y = z := DFunLike.ext y z h

@[simp, grind =]
lemma toFun_eq_coe (y : DirectSum A K) : y.toFun = ⇑y := rfl

@[simp, grind =]
lemma mk_apply (f : ∀ i, K i) (hf : Summable (fun i ↦ ⟪f i, f i⟫_A)) (i : ι) :
    (⟨f, hf⟩ : DirectSum A K) i = f i := rfl

/-- Coordinate self-inner products `fun i ↦ ⟪y i, y i⟫_A` of `y : DirectSum A K` are
unconditionally summable in `A`. -/
theorem summable_inner (y : DirectSum A K) : Summable (fun i ↦ ⟪y i, y i⟫_A) :=
  y.summable_inner'

end Coercion

section BasicOps
variable {A ι : Type*} {K : ι → Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℂ (K i)] [∀ i, SMul A (K i)]
  [∀ i, _root_.CStarModule A (K i)]

/-- Zero element of `DirectSum A K`. -/
instance instZero : Zero (DirectSum A K) where
  zero := ⟨0, by simp⟩

/-- Coordinatewise negation on `DirectSum A K`. -/
instance instNeg : Neg (DirectSum A K) where
  neg y := ⟨fun i ↦ -y i, by simpa using y.summable_inner⟩

/-- Coordinatewise `ℕ`-action on `DirectSum A K`. -/
instance instSMulNat : SMul ℕ (DirectSum A K) where
  smul n y :=
    ⟨fun i ↦ n • y i, by
      have heq : (fun i ↦ ⟪n • y i, n • y i⟫_A) = fun i ↦ ((n : ℂ) * (n : ℂ)) • ⟪y i, y i⟫_A := by
        ext i
        rw [← Nat.cast_smul_eq_nsmul ℂ, inner_smul_left_complex, inner_smul_right_complex,
          smul_smul]
        simp
      rw [heq]
      exact y.summable_inner.const_smul _⟩

/-- Coordinatewise `ℤ`-action on `DirectSum A K`. -/
instance instSMulInt : SMul ℤ (DirectSum A K) where
  smul n y :=
    ⟨fun i ↦ n • y i, by
      have heq : (fun i ↦ ⟪n • y i, n • y i⟫_A) = fun i ↦ ((n : ℂ) * (n : ℂ)) • ⟪y i, y i⟫_A := by
        ext i
        rw [← Int.cast_smul_eq_zsmul ℂ, inner_smul_left_complex, inner_smul_right_complex,
          smul_smul]
        simp
      rw [heq]
      exact y.summable_inner.const_smul _⟩

/-- Coordinatewise `ℂ`-scalar multiplication on `DirectSum A K`. -/
instance instSMulComplex : SMul ℂ (DirectSum A K) where
  smul c y :=
    ⟨fun i ↦ c • y i, by
      have heq : (fun i ↦ ⟪c • y i, c • y i⟫_A) = fun i ↦ (star c * c) • ⟪y i, y i⟫_A := by
        ext i; rw [inner_smul_left_complex, inner_smul_right_complex, smul_smul]
      rw [heq]
      exact y.summable_inner.const_smul _⟩

/-- Coordinatewise `A`-scalar multiplication on `DirectSum A K`. -/
instance instSMulCStar : SMul A (DirectSum A K) where
  smul a y :=
    ⟨fun i ↦ a • y i, by
      have heq : (fun i ↦ ⟪a • y i, a • y i⟫_A) = fun i ↦ (a * ⟪y i, y i⟫_A) * star a := by
        ext i; rw [inner_op_smul_right, inner_op_smul_left, mul_assoc]
      rw [heq]
      exact ((y.summable_inner.hasSum.mul_left a).mul_right (star a)).summable⟩

@[simp, grind =] lemma zero_apply (i : ι) : (0 : DirectSum A K) i = 0 := rfl

@[simp, grind =] lemma neg_apply (y : DirectSum A K) (i : ι) : (-y) i = -y i := rfl

@[simp, grind =] lemma nsmul_apply (n : ℕ) (y : DirectSum A K) (i : ι) : (n • y) i = n • y i := rfl

@[simp, grind =] lemma zsmul_apply (n : ℤ) (y : DirectSum A K) (i : ι) : (n • y) i = n • y i := rfl

@[simp, grind =] lemma smul_apply (c : ℂ) (y : DirectSum A K) (i : ι) : (c • y) i = c • y i := rfl

@[simp, grind =] lemma op_smul_apply (a : A) (y : DirectSum A K) (i : ι) :
    (a • y) i = a • y i := rfl

/-- The `A`-valued inner product `⟪y, z⟫_A = ∑' i, ⟪y i, z i⟫_A` on `DirectSum A K`. -/
noncomputable instance instInner : Inner A (DirectSum A K) where
  inner y z := ∑' i, ⟪y i, z i⟫_A

lemma inner_def (y z : DirectSum A K) : ⟪y, z⟫_A = ∑' i, ⟪y i, z i⟫_A := rfl

/-- Norm `‖y‖ = √‖⟪y, y⟫_A‖` on `DirectSum A K`. -/
noncomputable instance instNorm : Norm (DirectSum A K) := _root_.CStarModule.norm A

lemma norm_def (y : DirectSum A K) : ‖y‖ = √‖⟪y, y⟫_A‖ := rfl

/-- Vector in `DirectSum A K` supported at a single coordinate `i : ι` with value `x : K i`. -/
@[expose] noncomputable def ofSingle (i : ι) (x : K i) : DirectSum A K :=
  ⟨by classical exact Pi.single i x, by
    classical
    refine summable_of_ne_finset_zero (s := {i}) fun j hj ↦ ?_
    rw [Finset.mem_singleton] at hj
    simp [Pi.single_eq_of_ne hj]⟩

@[simp, grind =] lemma ofSingle_apply_same (i : ι) (x : K i) :
    ofSingle (A := A) i x i = x := by
  dsimp [ofSingle]; classical exact Pi.single_eq_same i x

@[grind =] lemma ofSingle_apply_of_ne {i j : ι} (x : K i) (h : j ≠ i) :
    ofSingle (A := A) i x j = 0 := by
  dsimp [ofSingle]; classical exact Pi.single_eq_of_ne h x

@[simp, grind =] lemma inner_ofSingle_left (i : ι) (x : K i) (y : DirectSum A K) :
    ⟪ofSingle (A := A) i x, y⟫_A = ⟪x, y i⟫_A := by
  rw [inner_def]
  have hsum : HasSum (fun j ↦ ⟪ofSingle (A := A) i x j, y j⟫_A)
      ⟪ofSingle (A := A) i x i, y i⟫_A := by
    refine hasSum_single (α := A) i fun j hj ↦ ?_
    rw [ofSingle_apply_of_ne x hj, _root_.CStarModule.inner_zero_left]
  rw [ofSingle_apply_same] at hsum
  exact hsum.tsum_eq

end BasicOps

section FiniteCauchySchwarz
open WithCStarModule
variable {A ι : Type*} {K : ι → Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, Module ℂ (K i)] [∀ i, SMul A (K i)]
  [∀ i, _root_.CStarModule A (K i)]

private lemma pi_finset_norm (y : ∀ i, K i) (s : Finset ι) :
    ‖(equiv A (∀ j : s, K j)).symm (fun j ↦ y j)‖ = √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ := by
  rw [WithCStarModule.pi_norm]
  congr 2
  exact s.sum_attach (fun i ↦ ⟪y i, y i⟫_A)

variable [StarOrderedRing A]

/-- Finite-sum Cauchy–Schwarz inequality for arbitrary coordinate families `y, z : ∀ i, K i`
over any finite index set `s : Finset ι`. -/
theorem norm_sum_inner_le (y z : ∀ i, K i) (s : Finset ι) :
    ‖∑ i ∈ s, ⟪y i, z i⟫_A‖ ≤
      √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ * √‖∑ i ∈ s, ⟪z i, z i⟫_A‖ := by
  let y' : C⋆ᵐᵒᵈ(A, ∀ j : s, K j) := (equiv A (∀ j : s, K j)).symm (fun j ↦ y j)
  let z' : C⋆ᵐᵒᵈ(A, ∀ j : s, K j) := (equiv A (∀ j : s, K j)).symm (fun j ↦ z j)
  have hcs := norm_inner_le (A := A) C⋆ᵐᵒᵈ(A, ∀ j : s, K j) (x := y') (y := z')
  have hinner : ⟪y', z'⟫_A = ∑ i ∈ s, ⟪y i, z i⟫_A :=
    s.sum_attach (fun i ↦ ⟪y i, z i⟫_A)
  rwa [hinner, pi_finset_norm y s, pi_finset_norm z s] at hcs

/-- Finite-sum `C*`-module triangle inequality for arbitrary coordinate families `y, z : ∀ i, K i`
over any finite index set `s : Finset ι`. -/
theorem sqrt_norm_sum_inner_add_le (y z : ∀ i, K i) (s : Finset ι) :
    √‖∑ i ∈ s, ⟪y i + z i, y i + z i⟫_A‖ ≤
      √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ + √‖∑ i ∈ s, ⟪z i, z i⟫_A‖ := by
  let y' : C⋆ᵐᵒᵈ(A, ∀ j : s, K j) := (equiv A (∀ j : s, K j)).symm (fun j ↦ y j)
  let z' : C⋆ᵐᵒᵈ(A, ∀ j : s, K j) := (equiv A (∀ j : s, K j)).symm (fun j ↦ z j)
  have htri := _root_.CStarModule.norm_triangle A y' z'
  have hyz : y' + z' = (equiv A (∀ j : s, K j)).symm (fun j ↦ y j + z j) := rfl
  rwa [hyz, pi_finset_norm (fun i ↦ y i + z i) s, pi_finset_norm y s, pi_finset_norm z s] at htri

/-- Unconditional summability of `fun i ↦ ⟪y i, z i⟫_A` in `A` for any `y, z : DirectSum A K`. -/
theorem summable_inner_pair (y z : DirectSum A K) :
    Summable (fun i ↦ ⟪y i, z i⟫_A) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s₁, hs₁⟩ := summable_iff_vanishing_norm.mp y.summable_inner ε hε
  obtain ⟨s₂, hs₂⟩ := summable_iff_vanishing_norm.mp z.summable_inner ε hε
  classical
  refine ⟨s₁ ∪ s₂, fun t ht ↦ ?_⟩
  rw [Finset.disjoint_union_right] at ht
  have hy_lt : √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ < √ε :=
    Real.sqrt_lt_sqrt (norm_nonneg _) (hs₁ t ht.1)
  have hz_lt : √‖∑ i ∈ t, ⟪z i, z i⟫_A‖ < √ε :=
    Real.sqrt_lt_sqrt (norm_nonneg _) (hs₂ t ht.2)
  calc ‖∑ i ∈ t, ⟪y i, z i⟫_A‖
      ≤ √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ * √‖∑ i ∈ t, ⟪z i, z i⟫_A‖ := norm_sum_inner_le y z t
    _ < √ε * √ε := mul_lt_mul'' hy_lt hz_lt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = ε := Real.mul_self_sqrt hε.le

end FiniteCauchySchwarz

section ModuleStructure
variable {A ι : Type*} {K : ι → Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℂ (K i)] [∀ i, SMul A (K i)]
  [∀ i, _root_.CStarModule A (K i)]

/-- Coordinatewise addition on `DirectSum A K`. -/
instance instAdd : Add (DirectSum A K) where
  add y z :=
    ⟨fun i ↦ y i + z i, by
      have heq : (fun i ↦ ⟪y i + z i, y i + z i⟫_A) =
          fun i ↦ (⟪y i, y i⟫_A + ⟪y i, z i⟫_A) + (⟪z i, y i⟫_A + ⟪z i, z i⟫_A) := by
        ext i
        simp only [_root_.CStarModule.inner_add_left, _root_.CStarModule.inner_add_right]
        abel
      rw [heq]
      exact (y.summable_inner.add (summable_inner_pair y z)).add
        ((summable_inner_pair z y).add z.summable_inner)⟩

/-- Coordinatewise subtraction on `DirectSum A K`. -/
instance instSub : Sub (DirectSum A K) where
  sub y z :=
    ⟨fun i ↦ y i - z i, by
      have heq : (fun i ↦ ⟪y i - z i, y i - z i⟫_A) =
          fun i ↦ (⟪y i, y i⟫_A - ⟪y i, z i⟫_A) - (⟪z i, y i⟫_A - ⟪z i, z i⟫_A) := by
        ext i
        simp only [_root_.CStarModule.inner_sub_left, _root_.CStarModule.inner_sub_right]
        abel
      rw [heq]
      exact (y.summable_inner.sub (summable_inner_pair y z)).sub
        ((summable_inner_pair z y).sub z.summable_inner)⟩

@[simp, grind =] lemma add_apply (y z : DirectSum A K) (i : ι) : (y + z) i = y i + z i := rfl

@[simp, grind =] lemma sub_apply (y z : DirectSum A K) (i : ι) : (y - z) i = y i - z i := rfl

/-- Additive commutative group structure on `DirectSum A K`. -/
instance instAddCommGroup : AddCommGroup (DirectSum A K) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] lemma sum_apply {α : Type*} (s : Finset α) (f : α → DirectSum A K) (i : ι) :
    (∑ a ∈ s, f a) i = ∑ a ∈ s, f a i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Complex vector space structure on `DirectSum A K`. -/
instance instModuleComplex : Module ℂ (DirectSum A K) :=
  Function.Injective.module ℂ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    DFunLike.coe_injective (fun _ _ ↦ rfl)

/-- Unconditional convergence `HasSum (fun i ↦ ⟪y i, z i⟫_A) ⟪y, z⟫_A` for
`y, z : DirectSum A K`. -/
theorem hasSum_inner (y z : DirectSum A K) : HasSum (fun i ↦ ⟪y i, z i⟫_A) ⟪y, z⟫_A :=
  (summable_inner_pair y z).hasSum

/-- Every finite partial sum of self-inner products of `y : DirectSum A K` is bounded above by
`⟪y, y⟫_A` in the positive cone of `A`. -/
theorem sum_inner_self_le (y : DirectSum A K) (s : Finset ι) :
    ∑ i ∈ s, ⟪y i, y i⟫_A ≤ ⟪y, y⟫_A := by
  have hlim : Tendsto (fun t : Finset ι ↦ (∑ j ∈ t, ⟪y j, y j⟫_A) - ∑ i ∈ s, ⟪y i, y i⟫_A)
      atTop (𝓝 (⟪y, y⟫_A - ∑ i ∈ s, ⟪y i, y i⟫_A)) :=
    Filter.Tendsto.sub (hasSum_inner y y) tendsto_const_nhds
  refine sub_nonneg.mp (IsClosed.mem_of_tendsto CStarAlgebra.isClosed_nonneg hlim ?_)
  filter_upwards [Filter.eventually_ge_atTop s] with t hst
  rw [sub_nonneg]
  classical
  rw [← Finset.sum_sdiff hst]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)

/-- Coordinate self-inner product bound `⟪y i, y i⟫_A ≤ ⟪y, y⟫_A` on `DirectSum A K`. -/
theorem inner_apply_self_le (y : DirectSum A K) (i : ι) :
    ⟪y i, y i⟫_A ≤ ⟪y, y⟫_A := by
  simpa using sum_inner_self_le y {i}

/-- Self-inner products `⟪x, x⟫_A` in `DirectSum A K` are nonnegative in `A`. -/
theorem inner_self_nonneg' (x : DirectSum A K) : 0 ≤ ⟪x, x⟫_A :=
  IsClosed.mem_of_tendsto CStarAlgebra.isClosed_nonneg (hasSum_inner x x)
    (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)

/-- Hilbert `C*`-module structure on the infinite `ℓ²`-direct sum `DirectSum A K`. -/
noncomputable instance instCStarModule : _root_.CStarModule A (DirectSum A K) where
  inner_add_right {x y z} := by
    simp only [inner_def, add_apply, _root_.CStarModule.inner_add_right]
    exact (summable_inner_pair x y).tsum_add (summable_inner_pair x z)
  inner_self_nonneg {x} := inner_self_nonneg' x
  inner_self {x} := by
    refine ⟨fun h ↦ ext fun i ↦ ?_, fun h ↦ by simp [h, inner_def]⟩
    exact inner_self.mp <| le_antisymm (h ▸ inner_apply_self_le x i) inner_self_nonneg
  inner_op_smul_right {a x y} := by
    simp only [inner_def, op_smul_apply, inner_op_smul_right]
    exact ((summable_inner_pair x y).hasSum.mul_left a).tsum_eq
  inner_smul_right_complex {z x y} := by
    simp only [inner_def, smul_apply, inner_smul_right_complex]
    exact ((summable_inner_pair x y).hasSum.const_smul z).tsum_eq
  star_inner x y := by
    have hstar : HasSum (fun i ↦ star ⟪x i, y i⟫_A) (star ⟪x, y⟫_A) :=
      (hasSum_inner x y).map (starAddEquiv : A ≃+ A) continuous_star
    simp only [star_inner] at hstar
    exact hstar.tsum_eq.symm
  norm_eq_sqrt_norm_inner_self _ := rfl

/-- Normed additive commutative group structure on `DirectSum A K`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (DirectSum A K) :=
  fast_instance% .ofCore (_root_.CStarModule.normedSpaceCore A)

/-- Normed `ℂ`-vector space structure on `DirectSum A K`. -/
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (DirectSum A K) :=
  .ofCore (_root_.CStarModule.normedSpaceCore A)

/-- Coordinate norm inequality `‖y i‖ ≤ ‖y‖` for `y : DirectSum A K`. -/
theorem norm_apply_le (y : DirectSum A K) (i : ι) : ‖y i‖ ≤ ‖y‖ := by
  rw [norm_eq_sqrt_norm_inner_self (A := A) (x := y i), norm_def]
  exact Real.sqrt_le_sqrt
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (inner_apply_self_le y i) inner_self_nonneg)

/-- Finite-sum norm bound `√‖∑ i ∈ s, ⟪y i, y i⟫_A‖ ≤ ‖y‖` for `y : DirectSum A K`. -/
theorem sqrt_norm_sum_inner_self_le (y : DirectSum A K) (s : Finset ι) :
    √‖∑ i ∈ s, ⟪y i, y i⟫_A‖ ≤ ‖y‖ := by
  rw [norm_def]
  refine Real.sqrt_le_sqrt (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sum_inner_self_le y s) ?_)
  exact Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg

/-! ### Completeness of `DirectSum A K` -/

/-- When every fiber `K i` is complete, the infinite Hilbert `ℓ²`-direct sum `DirectSum A K` is
complete. -/
noncomputable instance instCompleteSpace [∀ i, CompleteSpace (K i)] :
    CompleteSpace (DirectSum A K) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hu_coord : ∀ i : ι, CauchySeq (fun n ↦ u n i) := fun i ↦ by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← sub_apply]
    exact (norm_apply_le (u m - u n) i).trans_lt (dist_eq_norm (u m) (u n) ▸ hN m hm n hn)
  choose y hy using fun i ↦ cauchySeq_tendsto_of_complete (hu_coord i)
  have htail : ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ t : Finset ι,
      √‖∑ i ∈ t, ⟪y i - u n i, y i - u n i⟫_A‖ ≤ δ := by
    intro δ hδ
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu δ hδ
    refine ⟨N, fun n hn t ↦ ?_⟩
    have hsum_lim : ∀ s : Finset ι,
        Tendsto (fun m ↦ ∑ i ∈ s, ⟪u m i - u n i, u m i - u n i⟫_A)
          atTop (𝓝 (∑ i ∈ s, ⟪y i - u n i, y i - u n i⟫_A)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        simp_rw [Finset.sum_insert hi]
        have hsub : Tendsto (fun m ↦ u m i - u n i) atTop (𝓝 (y i - u n i)) :=
          (hy i).sub tendsto_const_nhds
        exact ((continuous_inner.tendsto _).comp (hsub.prodMk_nhds hsub)).add ih
    have hlim_t : Tendsto
        (fun m ↦ √‖∑ i ∈ t, ⟪u m i - u n i, u m i - u n i⟫_A‖)
        atTop (𝓝 √‖∑ i ∈ t, ⟪y i - u n i, y i - u n i⟫_A‖) :=
      (Real.continuous_sqrt.tendsto _).comp ((continuous_norm.tendsto _).comp (hsum_lim t))
    refine le_of_tendsto hlim_t ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    calc √‖∑ i ∈ t, ⟪u m i - u n i, u m i - u n i⟫_A‖
        ≤ ‖u m - u n‖ := sqrt_norm_sum_inner_self_le (u m - u n) t
      _ ≤ δ := (dist_eq_norm (u m) (u n) ▸ hN m hm n hn).le
  have hy_sum : Summable (fun i ↦ ⟪y i, y i⟫_A) := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    let η : ℝ := √ε / 3
    have hη : 0 < η := div_pos (Real.sqrt_pos.mpr hε) (by norm_num)
    obtain ⟨N, hN⟩ := htail η hη
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp (u N).summable_inner (η ^ 2) (sq_pos_of_pos hη)
    refine ⟨s, fun t ht ↦ ?_⟩
    have huN_le : √‖∑ i ∈ t, ⟪u N i, u N i⟫_A‖ ≤ η := by
      rw [← Real.sqrt_sq hη.le]
      exact Real.sqrt_le_sqrt (hs t ht).le
    have hy_sqrt : √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ ≤ 2 * η := by
      have heq : (∑ i ∈ t, ⟪y i, y i⟫_A) =
          ∑ i ∈ t, ⟪(y i - u N i) + u N i, (y i - u N i) + u N i⟫_A := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sub_add_cancel]
      rw [heq]
      calc √‖∑ i ∈ t, ⟪(y i - u N i) + u N i, (y i - u N i) + u N i⟫_A‖
          ≤ √‖∑ i ∈ t, ⟪y i - u N i, y i - u N i⟫_A‖ + √‖∑ i ∈ t, ⟪u N i, u N i⟫_A‖ :=
            sqrt_norm_sum_inner_add_le (fun i ↦ y i - u N i) (u N) t
        _ ≤ η + η := add_le_add (hN N le_rfl t) huN_le
        _ = 2 * η := by ring
    have hsq : ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ ≤ (2 * η) ^ 2 := by
      calc ‖∑ i ∈ t, ⟪y i, y i⟫_A‖ = (√‖∑ i ∈ t, ⟪y i, y i⟫_A‖) ^ 2 :=
            (Real.sq_sqrt (norm_nonneg _)).symm
        _ ≤ (2 * η) ^ 2 := by gcongr
    have hlt : (2 * η) ^ 2 < ε := by
      dsimp [η]
      calc (2 * (√ε / 3)) ^ 2 = 4 / 9 * (√ε) ^ 2 := by ring
        _ = 4 / 9 * ε := by rw [Real.sq_sqrt hε.le]
        _ < ε := by linarith
    exact hsq.trans_lt hlt
  let y₀ : DirectSum A K := ⟨y, hy_sum⟩
  refine ⟨y₀, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def]
  have hlim_n : Tendsto
      (fun t : Finset ι ↦ √‖∑ i ∈ t, ⟪(y₀ - u n) i, (y₀ - u n) i⟫_A‖)
      atTop (𝓝 √‖⟪y₀ - u n, y₀ - u n⟫_A‖) :=
    (Real.continuous_sqrt.tendsto _).comp ((continuous_norm.tendsto _).comp
      (hasSum_inner (y₀ - u n) (y₀ - u n)))
  have hle_half : √‖⟪y₀ - u n, y₀ - u n⟫_A‖ ≤ ε / 2 :=
    le_of_tendsto hlim_n (Eventually.of_forall fun t ↦ hN n hn t)
  linarith

/-! ### Bundled Coordinate Projections, Inclusions, and Unconditional Expansion -/

/-- Underlying continuous `ℂ`-linear map of the `i`-th coordinate projection on `DirectSum A K`. -/
@[expose] noncomputable def projCLM (i : ι) : DirectSum A K →L[ℂ] K i :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ y i
      map_add' := fun y z ↦ add_apply y z i
      map_smul' := fun c y ↦ smul_apply c y i }
    1 (fun y ↦ by simpa using norm_apply_le y i)

@[simp, grind =] lemma projCLM_apply (i : ι) (y : DirectSum A K) :
    projCLM i y = y i := rfl

/-- Underlying continuous `ℂ`-linear map of the `i`-th coordinate inclusion into `DirectSum A K`. -/
@[expose] noncomputable def singleCLM (i : ι) : K i →L[ℂ] DirectSum A K :=
  LinearMap.mkContinuous
    { toFun := ofSingle i
      map_add' := fun x₁ x₂ ↦ ext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [ofSingle_apply_same]
        · simp [ofSingle_apply_of_ne _ hj]
      map_smul' := fun c x ↦ ext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp [ofSingle_apply_same]
        · simp [ofSingle_apply_of_ne _ hj] }
    1 (fun x ↦ by
      change √‖⟪ofSingle (A := A) i x, ofSingle (A := A) i x⟫_A‖ ≤ 1 * ‖x‖
      rw [one_mul, inner_ofSingle_left, ofSingle_apply_same,
        ← norm_eq_sqrt_norm_inner_self (A := A)])

@[simp, grind =] lemma singleCLM_apply (i : ι) (x : K i) :
    singleCLM (A := A) (K := K) i x = ofSingle i x := rfl

/-- Bundled `i`-th coordinate projection `proj i : AdjointableMap A (DirectSum A K) (K i)`
mapping `y ↦ y i`, with adjoint `single i`. -/
@[expose] noncomputable def proj (i : ι) : AdjointableMap A (DirectSum A K) (K i) where
  toContinuousLinearMap := projCLM i
  adjoint := singleCLM i
  inner_map_left' y x := by
    change ⟪y i, x⟫_A = ⟪y, ofSingle (A := A) i x⟫_A
    calc ⟪y i, x⟫_A = star ⟪x, y i⟫_A := (star_inner (A := A) x (y i)).symm
      _ = star ⟪ofSingle (A := A) i x, y⟫_A := by rw [inner_ofSingle_left]
      _ = ⟪y, ofSingle (A := A) i x⟫_A := star_inner (A := A) (ofSingle (A := A) i x) y

/-- Bundled `i`-th coordinate inclusion `single i : AdjointableMap A (K i) (DirectSum A K)`
mapping `x : K i` to the vector supported at `i`, with adjoint `proj i`. -/
@[expose] noncomputable def single (i : ι) : AdjointableMap A (K i) (DirectSum A K) where
  toContinuousLinearMap := singleCLM i
  adjoint := projCLM i
  inner_map_left' x y := inner_ofSingle_left i x y

lemma proj_def (i : ι) : ⇑(proj (A := A) (K := K) i) = fun y ↦ y i := rfl

@[simp, grind =] lemma proj_apply (i : ι) (y : DirectSum A K) :
    proj (A := A) (K := K) i y = y i := rfl

lemma single_def (i : ι) (x : K i) : single (A := A) (K := K) i x = ofSingle i x := rfl

@[simp, grind =] lemma single_apply_same (i : ι) (x : K i) :
    single (A := A) (K := K) i x i = x := ofSingle_apply_same i x

@[grind =] lemma single_apply_of_ne {i j : ι} (x : K i) (h : j ≠ i) :
    single (A := A) (K := K) i x j = 0 := ofSingle_apply_of_ne x h

@[simp, grind =] lemma symm_proj (i : ι) :
    (proj (A := A) (K := K) i).symm = single i := _root_.CStarModule.AdjointableMap.ext fun _ ↦ rfl

@[simp, grind =] lemma symm_single (i : ι) :
    (single (A := A) (K := K) i).symm = proj i := _root_.CStarModule.AdjointableMap.ext fun _ ↦ rfl

@[simp, grind =] lemma inner_single_left (i : ι) (x : K i) (y : DirectSum A K) :
    ⟪single (A := A) (K := K) i x, y⟫_A = ⟪x, y i⟫_A := inner_ofSingle_left i x y

@[simp, grind =] lemma inner_single_right (i : ι) (y : DirectSum A K) (x : K i) :
    ⟪y, single (A := A) (K := K) i x⟫_A = ⟪y i, x⟫_A := by
  calc ⟪y, single (A := A) (K := K) i x⟫_A
      = star ⟪single (A := A) (K := K) i x, y⟫_A :=
        (star_inner (A := A) (single (A := A) (K := K) i x) y).symm
    _ = star ⟪x, y i⟫_A := by rw [inner_single_left]
    _ = ⟪y i, x⟫_A := star_inner (A := A) x (y i)

@[simp, grind =] lemma norm_single (i : ι) (x : K i) :
    ‖single (A := A) (K := K) i x‖ = ‖x‖ := by
  rw [norm_def, inner_single_left, single_apply_same, ← norm_eq_sqrt_norm_inner_self (A := A)]

@[simp, grind =] lemma proj_comp_single_same (i : ι) :
    (proj (A := A) (K := K) i).comp (single i) = .id :=
  _root_.CStarModule.AdjointableMap.ext fun x ↦ by
    rw [_root_.CStarModule.AdjointableMap.comp_apply, proj_apply, single_apply_same,
      _root_.CStarModule.AdjointableMap.id_apply]

/-- Orthogonality `(proj i).comp (single j) = 0` for distinct coordinates `i ≠ j`. -/
lemma proj_comp_single_of_ne {i j : ι} (h : i ≠ j) :
    (proj (A := A) (K := K) i).comp (single j) = 0 :=
  _root_.CStarModule.AdjointableMap.ext fun x ↦ by
    rw [_root_.CStarModule.AdjointableMap.comp_apply, proj_apply, single_apply_of_ne x h,
      _root_.CStarModule.AdjointableMap.zero_apply]

/-- Unconditional coordinate expansion `y = ∑' i, single i (y i)` in the norm topology of
`DirectSum A K`. -/
theorem hasSum_single (y : DirectSum A K) :
    HasSum (fun i ↦ single (A := A) (K := K) i (y i)) y := by
  classical
  let sMap := fun i : ι ↦ single (A := A) (K := K) i (y i)
  change Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, sMap i) atTop (𝓝 y)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_apply : ∀ (s : Finset ι) (j : ι),
      (∑ i ∈ s, sMap i - y) j = if j ∈ s then 0 else -y j := by
    intro s j
    rw [sub_apply, sum_apply]
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · dsimp [sMap]; rw [single_apply_same, sub_self]
      · intro i _ hij; exact single_apply_of_ne (y i) hij.symm
      · intro hnot; exact absurd hj hnot
    · rw [ite_eq_right hj, Finset.sum_eq_zero, zero_sub]
      intro i hi
      exact single_apply_of_ne (y i) (fun hji ↦ hj (hji ▸ hi))
  have hinner_diff : ∀ s : Finset ι,
      ⟪∑ i ∈ s, sMap i - y, ∑ i ∈ s, sMap i - y⟫_A =
        ⟪y, y⟫_A - ∑ i ∈ s, ⟪y i, y i⟫_A := by
    intro s
    let g : ι → A := fun j ↦ if j ∈ s then ⟪y j, y j⟫_A else 0
    have hg_sum : HasSum g (∑ i ∈ s, ⟪y i, y i⟫_A) := by
      have hg0 : HasSum g (∑ i ∈ s, g i) :=
        hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ι)
          fun j hj ↦ ite_eq_right hj
      have hgs : (∑ i ∈ s, g i) = ∑ i ∈ s, ⟪y i, y i⟫_A :=
        Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
      rwa [hgs] at hg0
    have hpt : ∀ j : ι,
        ⟪(∑ i ∈ s, sMap i - y) j, (∑ i ∈ s, sMap i - y) j⟫_A + g j = ⟪y j, y j⟫_A := by
      intro j
      rw [hsum_apply s j]
      by_cases hj : j ∈ s
      · rw [ite_eq_left hj, _root_.CStarModule.inner_zero_left, zero_add]; exact ite_eq_left hj
      · rw [ite_eq_right hj, _root_.CStarModule.inner_neg_left,
          _root_.CStarModule.inner_neg_right, neg_neg]
        dsimp [g]; rw [ite_eq_right hj, add_zero]
    let d : DirectSum A K := ∑ i ∈ s, sMap i - y
    have hadd := (hasSum_inner d d).add hg_sum
    have hadd' : HasSum (fun j ↦ ⟪y j, y j⟫_A) (⟪d, d⟫_A + ∑ i ∈ s, ⟪y i, y i⟫_A) := by
      simpa only [Pi.add_apply, d, hpt] using hadd
    exact eq_sub_of_add_eq (hadd'.unique (hasSum_inner y y))
  have hnorm_eq : (fun s : Finset ι ↦ ‖∑ i ∈ s, sMap i - y‖) =
      fun s ↦ √‖⟪y, y⟫_A - ∑ i ∈ s, ⟪y i, y i⟫_A‖ := by
    ext s; rw [norm_def, hinner_diff s]
  rw [hnorm_eq]
  have hdiff0 : Tendsto (fun s : Finset ι ↦ ⟪y, y⟫_A - ∑ i ∈ s, ⟪y i, y i⟫_A) atTop (𝓝 0) := by
    rw [← sub_self ⟪y, y⟫_A]
    exact Filter.Tendsto.sub tendsto_const_nhds (hasSum_inner y y)
  have hnorm0 : Tendsto (fun s : Finset ι ↦ ‖⟪y, y⟫_A - ∑ i ∈ s, ⟪y i, y i⟫_A‖) atTop (𝓝 0) := by
    rw [← norm_zero (E := A)]
    exact (continuous_norm.tendsto 0).comp hdiff0
  rw [← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp hnorm0

/-- Unconditional summability of `fun i ↦ single i (y i)` in `DirectSum A K`. -/
theorem summable_single (y : DirectSum A K) :
    Summable (fun i ↦ single (A := A) (K := K) i (y i)) :=
  (hasSum_single y).summable

@[simp] lemma tsum_single (y : DirectSum A K) :
    ∑' i, single (A := A) (K := K) i (y i) = y :=
  (hasSum_single y).tsum_eq

end ModuleStructure
end DirectSum

/-! ### 5. Central `A`-Multiplier Scaling on `AdjointableMap A E F` -/

/-- Involution on the ring center `Subring.center R` of a `⋆`-ring. -/
scoped instance instStarSubringCenter {R : Type*} [Ring R] [StarRing R] :
    Star (Subring.center R) where
  star z := ⟨star (z : R), Set.star_mem_center z.prop⟩

@[scoped simp, scoped norm_cast]
lemma coe_center_star {R : Type*} [Ring R] [StarRing R] (z : Subring.center R) :
    ((star z : Subring.center R) : R) = star (z : R) := rfl

/-- `⋆`-ring structure on `Subring.center R`. -/
scoped instance instStarRingSubringCenter {R : Type*} [Ring R] [StarRing R] :
    StarRing (Subring.center R) where
  star_involutive z := Subtype.ext (star_star (z : R))
  star_mul z w := Subtype.ext (star_mul (z : R) (w : R))
  star_add z w := Subtype.ext (star_add (z : R) (w : R))

namespace AdjointableMap

section OpSMulCLM
variable {A E F : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F]

/-- Underlying continuous `ℂ`-linear map `x ↦ a • T x` for scalar action by `a : A` on the output
of `T : E →L[ℂ] F`. -/
@[expose] noncomputable def opSMulCLM (a : A) (T : E →L[ℂ] F) : E →L[ℂ] F :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ a • T x
      map_add' := fun x₁ x₂ ↦ by rw [map_add, op_smul_add]
      map_smul' := fun c x ↦ by rw [map_smul, RingHom.id_apply, op_smul_comm_complex] }
    (‖a‖ * ‖T‖) fun x ↦
      (norm_op_smul_le a (T x)).trans <| by
        rw [mul_assoc]; gcongr; exact T.le_opNorm x

@[simp, grind =] lemma opSMulCLM_apply (a : A) (T : E →L[ℂ] F) (x : E) :
    opSMulCLM a T x = a • T x := rfl

end OpSMulCLM

section CenterSMul
open _root_.CStarModule.AdjointableMap
variable {A E F : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F]

/-- Central `A`-multiplier scaling `centerSMul z T : AdjointableMap A E F` of an adjointable
operator `T` by a central element `z : Subring.center A`, mapping `x ↦ (z : A) • T x` with
adjoint `y ↦ star (z : A) • T.symm y`. -/
@[expose] noncomputable def centerSMul (z : Subring.center A) (T : AdjointableMap A E F) :
    AdjointableMap A E F where
  toContinuousLinearMap := opSMulCLM (z : A) T.toContinuousLinearMap
  adjoint := opSMulCLM (star (z : A)) T.adjoint
  inner_map_left' x y := by
    change ⟪(z : A) • T x, y⟫_A = ⟪x, star (z : A) • T.adjoint y⟫_A
    have hsz : star (z : A) ∈ Subring.center A := Set.star_mem_center z.prop
    rw [inner_op_smul_left, T.inner_map_left, inner_op_smul_right,
      Subring.mem_center_iff.mp hsz ⟪x, T.adjoint y⟫_A]

lemma centerSMul_def (z : Subring.center A) (T : AdjointableMap A E F) :
    ⇑(centerSMul z T) = fun x ↦ (z : A) • T x := rfl

@[simp, grind =] lemma centerSMul_apply (z : Subring.center A) (T : AdjointableMap A E F)
    (x : E) : centerSMul z T x = (z : A) • T x := rfl

@[simp, grind =] lemma adjoint_centerSMul_apply (z : Subring.center A)
    (T : AdjointableMap A E F) (y : F) :
    (centerSMul z T).adjoint y = star (z : A) • T.adjoint y := rfl

@[simp, grind =] lemma symm_centerSMul (z : Subring.center A) (T : AdjointableMap A E F) :
    (centerSMul z T).symm = centerSMul (star z) T.symm := ext fun _ ↦ rfl

/-- Self-inner product identity
`⟪centerSMul z T x, centerSMul z T x⟫_A = (star (z : A) * (z : A)) * ⟪T x, T x⟫_A` for central
multiplier scaling. -/
@[grind =] theorem inner_centerSMul_self (z : Subring.center A) (T : AdjointableMap A E F)
    (x : E) :
    ⟪centerSMul z T x, centerSMul z T x⟫_A = (star (z : A) * (z : A)) * ⟪T x, T x⟫_A := by
  have hsz : star (z : A) ∈ Subring.center A := Set.star_mem_center z.prop
  rw [centerSMul_apply, inner_op_smul_right, inner_op_smul_left, ← mul_assoc,
    Subring.mem_center_iff.mp hsz ((z : A) * ⟪T x, T x⟫_A), ← mul_assoc]

/-- Operator norm bound `‖centerSMul z T‖ ≤ ‖(z : A)‖ * ‖T‖` for central multiplier scaling. -/
theorem norm_centerSMul_le (z : Subring.center A) (T : AdjointableMap A E F) :
    ‖centerSMul z T‖ ≤ ‖(z : A)‖ * ‖T‖ :=
  opNorm_le_bound _ (by positivity) fun x ↦
    (norm_op_smul_le (z : A) (T x)).trans <| by
      rw [mul_assoc]; gcongr; exact T.le_opNorm x

end CenterSMul
end AdjointableMap
end PaperLib.CStarModule
