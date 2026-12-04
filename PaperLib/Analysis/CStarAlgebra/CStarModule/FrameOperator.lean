/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.CStarModule.DirectSum

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Frames, Generalized Bessel Families, Frame Operators, and Duals in Hilbert `C*`-Modules

This module develops the foundational theory of vector frames and generalized operator-valued
frames (`g`-frames) in Hilbert `C*`-modules (`CStarModule A E`), including:

## Main declarations

* `PaperLib.CStarModule.IsBesselFamilyBound`, `PaperLib.CStarModule.IsBesselFamily`,
  `PaperLib.CStarModule.IsFrameBounds`, `PaperLib.CStarModule.IsFrame`,
  `PaperLib.CStarModule.IsTightFrame`, `PaperLib.CStarModule.IsParsevalFrame`: vector Bessel and
  frame predicates in Hilbert `C*`-modules.
* `PaperLib.CStarModule.scalarEval`, `PaperLib.CStarModule.isGBesselFamilyBound_scalarEval_iff`,
  `PaperLib.CStarModule.isGFrameBounds_scalarEval_iff`: the scalar-evaluation operator
  `x ↦ ⟪w, x⟫_A` and the equivalence between vector frames and scalar-valued `g`-frames.
* `PaperLib.CStarModule.IsPointwiseUnconditionallySummable`,
  `PaperLib.CStarModule.IsGBesselFamilyBound`, `PaperLib.CStarModule.IsGBesselFamily`,
  `PaperLib.CStarModule.IsGFrameBounds`, `PaperLib.CStarModule.IsGFrame`,
  `PaperLib.CStarModule.IsTightGFrame`, `PaperLib.CStarModule.IsParsevalGFrame`: generalized
  Bessel and frame predicates for families `Ψ : ∀ i : ι, AdjointableMap A E (K i)`.
* `PaperLib.CStarModule.IsPointwiseUnconditionallySummable.isGBesselFamily`,
  `PaperLib.CStarModule.isGBesselFamilyBound_iff_norm_le`,
  `PaperLib.CStarModule.isGFrameBounds_iff_norm_bounds`: automatic `g`-Bessel boundedness via the
  closed graph theorem and exact equivalence of real-norm and `A`-valued frame bounds with
  identical constants.
* `PaperLib.CStarModule.analysisOp`, `PaperLib.CStarModule.synthesisOp`,
  `PaperLib.CStarModule.frameOp`, `PaperLib.CStarModule.mixedFrameOp`, and
  `PaperLib.CStarModule.isGFrame_tfae`: bundled analysis, synthesis, frame, and mixed frame
  operators, unconditional series representations, and the four-way operator characterization of
  `g`-frames.
* `PaperLib.CStarModule.dualGFrame`, `PaperLib.CStarModule.dualGFrame_isGFrameBounds`,
  `PaperLib.CStarModule.hasSum_reconstruction_left`, and
  `PaperLib.CStarModule.hasSum_reconstruction_right`: the canonical dual `g`-frame and
  unconditional reconstruction identities.

## Source correspondence

* `def:hmf-vector-frame` — `PaperLib.CStarModule.IsBesselFamilyBound`,
  `PaperLib.CStarModule.IsBesselFamily`, `PaperLib.CStarModule.IsFrameBounds`,
  `PaperLib.CStarModule.IsFrame`, `PaperLib.CStarModule.IsTightFrame`,
  `PaperLib.CStarModule.IsParsevalFrame`, `PaperLib.CStarModule.scalarEval`.
* `def:hmf-gframe` — `PaperLib.CStarModule.IsPointwiseUnconditionallySummable`,
  `PaperLib.CStarModule.IsGBesselFamilyBound`, `PaperLib.CStarModule.IsGBesselFamily`,
  `PaperLib.CStarModule.IsGFrameBounds`, `PaperLib.CStarModule.IsGFrame`,
  `PaperLib.CStarModule.IsTightGFrame`, `PaperLib.CStarModule.IsParsevalGFrame`.
* `prop:hmf-scalar-gframe` — `PaperLib.CStarModule.isGBesselFamily_scalarEval_iff`,
  `PaperLib.CStarModule.isGFrame_scalarEval_iff`,
  `PaperLib.CStarModule.isTightGFrame_scalarEval_iff`,
  `PaperLib.CStarModule.isParsevalGFrame_scalarEval_iff`.
* `thm:hmf-norm-inner-equiv` —
  `PaperLib.CStarModule.IsPointwiseUnconditionallySummable.isGBesselFamily`,
  `PaperLib.CStarModule.isGBesselFamilyBound_iff_norm_le`,
  `PaperLib.CStarModule.isGFrameBounds_iff_norm_bounds`.
* `def:hmf-operators` — `PaperLib.CStarModule.analysisOp`, `PaperLib.CStarModule.synthesisOp`,
  `PaperLib.CStarModule.frameOp`, `PaperLib.CStarModule.mixedFrameOp`.
* `thm:hmf-frame-op-char` — `PaperLib.CStarModule.hasSum_synthesisOp`,
  `PaperLib.CStarModule.hasSum_frameOp`, `PaperLib.CStarModule.hasSum_mixedFrameOp`,
  `PaperLib.CStarModule.inner_mixedFrameOp`, `PaperLib.CStarModule.frameOp_isPositive`,
  `PaperLib.CStarModule.isGFrame_tfae`.
* `cor:hmf-canonical-dual` — `PaperLib.CStarModule.dualGFrame`,
  `PaperLib.CStarModule.dualGFrame_isGFrameBounds`, `PaperLib.CStarModule.dualGFrame_isGFrame`,
  `PaperLib.CStarModule.hasSum_reconstruction_left`,
  `PaperLib.CStarModule.hasSum_reconstruction_right`.
-/

public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology

namespace PaperLib.CStarModule
open _root_.CStarModule

/-! ### 1. Vector Frames and the Scalar-Evaluation Bridge -/

section VectorFrame
variable (A : Type*) {E ι : Type*} [TopologicalSpace A] [AddCommMonoid A] [Mul A]
  [PartialOrder A] [Module ℝ A] [Inner A E]

/-- `IsBesselFamilyBound A v B₀` asserts that `0 ≤ B₀` and for every `x : E`, the family
`fun i ↦ ⟪v i, x⟫_A * ⟪x, v i⟫_A` is unconditionally summable in `A` with sum bounded above by
`B₀ • ⟪x, x⟫_A`. -/
@[expose] def IsBesselFamilyBound (v : ι → E) (B₀ : ℝ) : Prop :=
  0 ≤ B₀ ∧
    ∀ x : E, Summable (fun i ↦ ⟪v i, x⟫_A * ⟪x, v i⟫_A) ∧
      ∑' i, ⟪v i, x⟫_A * ⟪x, v i⟫_A ≤ B₀ • ⟪x, x⟫_A

/-- `IsBesselFamily A v` asserts that `v : ι → E` is a `B₀`-Bessel family for some `B₀ ≥ 0`. -/
@[expose] def IsBesselFamily (v : ι → E) : Prop := ∃ B₀ : ℝ, IsBesselFamilyBound A v B₀

/-- `IsFrameBounds A v A₀ B₀` asserts that `0 < A₀ ≤ B₀` and for every `x : E`, the family
`fun i ↦ ⟪v i, x⟫_A * ⟪x, v i⟫_A` is unconditionally summable in `A` with sum sandwiched between
`A₀ • ⟪x, x⟫_A` and `B₀ • ⟪x, x⟫_A`. -/
@[expose] def IsFrameBounds (v : ι → E) (A₀ B₀ : ℝ) : Prop :=
  0 < A₀ ∧ A₀ ≤ B₀ ∧
    ∀ x : E, Summable (fun i ↦ ⟪v i, x⟫_A * ⟪x, v i⟫_A) ∧
      A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪v i, x⟫_A * ⟪x, v i⟫_A ∧
      ∑' i, ⟪v i, x⟫_A * ⟪x, v i⟫_A ≤ B₀ • ⟪x, x⟫_A

/-- `IsFrame A v` asserts that `v : ι → E` is an `(A₀, B₀)`-frame for some `0 < A₀ ≤ B₀`. -/
@[expose] def IsFrame (v : ι → E) : Prop := ∃ A₀ B₀ : ℝ, IsFrameBounds A v A₀ B₀

/-- `IsTightFrame A v ν` asserts that `0 < ν` and `v : ι → E` is a `(ν, ν)`-frame. -/
@[expose] def IsTightFrame (v : ι → E) (ν : ℝ) : Prop := 0 < ν ∧ IsFrameBounds A v ν ν

/-- `IsParsevalFrame A v` asserts that `v : ι → E` is a `1`-tight frame. -/
@[expose] def IsParsevalFrame (v : ι → E) : Prop := IsTightFrame A v 1

lemma isBesselFamilyBound_def (v : ι → E) (B₀ : ℝ) :
    IsBesselFamilyBound A v B₀ =
      (0 ≤ B₀ ∧ ∀ x : E, Summable (fun i ↦ ⟪v i, x⟫_A * ⟪x, v i⟫_A) ∧
        ∑' i, ⟪v i, x⟫_A * ⟪x, v i⟫_A ≤ B₀ • ⟪x, x⟫_A) := rfl

lemma isBesselFamily_def (v : ι → E) :
    IsBesselFamily A v = ∃ B₀ : ℝ, IsBesselFamilyBound A v B₀ := rfl

lemma isFrameBounds_def (v : ι → E) (A₀ B₀ : ℝ) :
    IsFrameBounds A v A₀ B₀ =
      (0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ x : E, Summable (fun i ↦ ⟪v i, x⟫_A * ⟪x, v i⟫_A) ∧
        A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪v i, x⟫_A * ⟪x, v i⟫_A ∧
        ∑' i, ⟪v i, x⟫_A * ⟪x, v i⟫_A ≤ B₀ • ⟪x, x⟫_A) := rfl

lemma isFrame_def (v : ι → E) :
    IsFrame A v = ∃ A₀ B₀ : ℝ, IsFrameBounds A v A₀ B₀ := rfl

lemma isTightFrame_def (v : ι → E) (ν : ℝ) :
    IsTightFrame A v ν = (0 < ν ∧ IsFrameBounds A v ν ν) := rfl

lemma isParsevalFrame_def (v : ι → E) :
    IsParsevalFrame A v = IsTightFrame A v 1 := rfl

end VectorFrame

section ScalarEval
variable (A : Type*) {E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]

/-- Underlying continuous `ℂ`-linear map `x ↦ ⟪w, x⟫_A` of the scalar-evaluation operator on a
Hilbert `C*`-module `E`. -/
@[expose] noncomputable def scalarEvalCLM (w : E) : E →L[ℂ] A :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟪w, x⟫_A
      map_add' := fun _ _ ↦ _root_.CStarModule.inner_add_right
      map_smul' := fun _ _ ↦ inner_smul_right_complex }
    ‖w‖ fun _ ↦ norm_inner_le E

/-- Underlying continuous `ℂ`-linear map `b ↦ b • w` of the adjoint of `scalarEval A w`. -/
@[expose] noncomputable def scalarEvalAdjCLM (w : E) : A →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun b : A ↦ b • w
      map_add' := fun _ _ ↦ add_op_smul _ _ w
      map_smul' := fun c _ ↦ complex_smul_op_smul c _ w }
    ‖w‖ fun b ↦ by
      rw [mul_comm]
      exact norm_op_smul_le b w

/-- The scalar-evaluation operator `scalarEval A w : AdjointableMap A E A` mapping `x ↦ ⟪w, x⟫_A`
with adjoint `b ↦ b • w`. -/
@[expose] noncomputable def scalarEval (w : E) : AdjointableMap A E A where
  toContinuousLinearMap := scalarEvalCLM A w
  adjoint := scalarEvalAdjCLM A w
  inner_map_left' x b := by
    change b * star ⟪w, x⟫_A = ⟪x, b • w⟫_A
    rw [star_inner, inner_op_smul_right]

lemma scalarEval_def (w : E) : ⇑(scalarEval A w) = fun x ↦ ⟪w, x⟫_A := rfl

@[simp, grind =] lemma scalarEval_apply (w x : E) : scalarEval A w x = ⟪w, x⟫_A := rfl

@[simp, grind =] lemma adjoint_scalarEval_apply (w : E) (b : A) :
    (scalarEval A w).adjoint b = b • w := rfl

@[simp, grind =] lemma symm_scalarEval_apply (w : E) (b : A) :
    (scalarEval A w).symm b = b • w := rfl

lemma inner_scalarEval_self (w x : E) :
    ⟪scalarEval A w x, scalarEval A w x⟫_A = ⟪w, x⟫_A * ⟪x, w⟫_A := by
  change ⟪w, x⟫_A * star ⟪w, x⟫_A = ⟪w, x⟫_A * ⟪x, w⟫_A
  rw [star_inner]

end ScalarEval

/-! ### 2. Generalized Bessel Families and Generalized Frames (`g`-Frames) -/

section GFrameDefs
variable (A : Type*) {E ι : Type*} {K : ι → Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℂ (K i)] [∀ i, SMul A (K i)]
  [∀ i, _root_.CStarModule A (K i)]

/-- `IsPointwiseUnconditionallySummable A Ψ` asserts that for every `x : E`, the family
`fun i ↦ ⟪Ψ i x, Ψ i x⟫_A` is unconditionally summable in `A`. -/
@[expose] def IsPointwiseUnconditionallySummable
    (Ψ : ∀ i : ι, AdjointableMap A E (K i)) : Prop :=
  ∀ x : E, Summable (fun i ↦ ⟪Ψ i x, Ψ i x⟫_A)

/-- `IsGBesselFamilyBound A Ψ B₀` asserts that `0 ≤ B₀`, `Ψ` is pointwise unconditionally
summable, and `∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A` for every `x : E`. -/
@[expose] def IsGBesselFamilyBound (Ψ : ∀ i : ι, AdjointableMap A E (K i)) (B₀ : ℝ) : Prop :=
  0 ≤ B₀ ∧ IsPointwiseUnconditionallySummable A Ψ ∧
    ∀ x : E, ∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A

/-- `IsGBesselFamily A Ψ` asserts that `Ψ` is a `B₀`-`g`-Bessel family for some `B₀ ≥ 0`. -/
@[expose] def IsGBesselFamily (Ψ : ∀ i : ι, AdjointableMap A E (K i)) : Prop :=
  ∃ B₀ : ℝ, IsGBesselFamilyBound A Ψ B₀

/-- `IsGFrameBounds A Ψ A₀ B₀` asserts that `0 < A₀ ≤ B₀`, `Ψ` is pointwise unconditionally
summable, and `A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A` for every `x : E`. -/
@[expose] def IsGFrameBounds (Ψ : ∀ i : ι, AdjointableMap A E (K i)) (A₀ B₀ : ℝ) : Prop :=
  0 < A₀ ∧ A₀ ≤ B₀ ∧ IsPointwiseUnconditionallySummable A Ψ ∧
    ∀ x : E, A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪Ψ i x, Ψ i x⟫_A ∧
      ∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A

/-- `IsGFrame A Ψ` asserts that `Ψ` is an `(A₀, B₀)`-`g`-frame for some `0 < A₀ ≤ B₀`. -/
@[expose] def IsGFrame (Ψ : ∀ i : ι, AdjointableMap A E (K i)) : Prop :=
  ∃ A₀ B₀ : ℝ, IsGFrameBounds A Ψ A₀ B₀

/-- `IsTightGFrame A Ψ ν` asserts that `0 < ν` and `Ψ` is a `(ν, ν)`-`g`-frame. -/
@[expose] def IsTightGFrame (Ψ : ∀ i : ι, AdjointableMap A E (K i)) (ν : ℝ) : Prop :=
  0 < ν ∧ IsGFrameBounds A Ψ ν ν

/-- `IsParsevalGFrame A Ψ` asserts that `Ψ` is a `1`-tight `g`-frame. -/
@[expose] def IsParsevalGFrame (Ψ : ∀ i : ι, AdjointableMap A E (K i)) : Prop :=
  IsTightGFrame A Ψ 1

lemma isPointwiseUnconditionallySummable_def (Ψ : ∀ i : ι, AdjointableMap A E (K i)) :
    IsPointwiseUnconditionallySummable A Ψ = ∀ x : E, Summable (fun i ↦ ⟪Ψ i x, Ψ i x⟫_A) := rfl

lemma isGBesselFamilyBound_def (Ψ : ∀ i : ι, AdjointableMap A E (K i)) (B₀ : ℝ) :
    IsGBesselFamilyBound A Ψ B₀ =
      (0 ≤ B₀ ∧ IsPointwiseUnconditionallySummable A Ψ ∧
        ∀ x : E, ∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A) := rfl

lemma isGBesselFamily_def (Ψ : ∀ i : ι, AdjointableMap A E (K i)) :
    IsGBesselFamily A Ψ = ∃ B₀ : ℝ, IsGBesselFamilyBound A Ψ B₀ := rfl

lemma isGFrameBounds_def (Ψ : ∀ i : ι, AdjointableMap A E (K i)) (A₀ B₀ : ℝ) :
    IsGFrameBounds A Ψ A₀ B₀ =
      (0 < A₀ ∧ A₀ ≤ B₀ ∧ IsPointwiseUnconditionallySummable A Ψ ∧
        ∀ x : E, A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪Ψ i x, Ψ i x⟫_A ∧
          ∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A) := rfl

lemma isGFrame_def (Ψ : ∀ i : ι, AdjointableMap A E (K i)) :
    IsGFrame A Ψ = ∃ A₀ B₀ : ℝ, IsGFrameBounds A Ψ A₀ B₀ := rfl

lemma isTightGFrame_def (Ψ : ∀ i : ι, AdjointableMap A E (K i)) (ν : ℝ) :
    IsTightGFrame A Ψ ν = (0 < ν ∧ IsGFrameBounds A Ψ ν ν) := rfl

lemma isParsevalGFrame_def (Ψ : ∀ i : ι, AdjointableMap A E (K i)) :
    IsParsevalGFrame A Ψ = IsTightGFrame A Ψ 1 := rfl

variable {A}

lemma IsGBesselFamilyBound.nonneg {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {B₀ : ℝ}
    (h : IsGBesselFamilyBound A Ψ B₀) : 0 ≤ B₀ := h.1

lemma IsGBesselFamilyBound.pointwiseSummable {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {B₀ : ℝ}
    (h : IsGBesselFamilyBound A Ψ B₀) : IsPointwiseUnconditionallySummable A Ψ := h.2.1

lemma IsGBesselFamilyBound.tsum_inner_le {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {B₀ : ℝ}
    (h : IsGBesselFamilyBound A Ψ B₀) (x : E) :
    ∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A := h.2.2 x

lemma IsGBesselFamilyBound.isGBesselFamily {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {B₀ : ℝ}
    (h : IsGBesselFamilyBound A Ψ B₀) : IsGBesselFamily A Ψ := ⟨B₀, h⟩

lemma IsGBesselFamily.isPointwiseUnconditionallySummable
    {Ψ : ∀ i : ι, AdjointableMap A E (K i)} (h : IsGBesselFamily A Ψ) :
    IsPointwiseUnconditionallySummable A Ψ := by
  rcases h with ⟨_, hB⟩
  exact hB.pointwiseSummable

lemma IsGFrameBounds.lower_pos {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) : 0 < A₀ := h.1

lemma IsGFrameBounds.lower_le_upper {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) : A₀ ≤ B₀ := h.2.1

lemma IsGFrameBounds.upper_pos {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) : 0 < B₀ := h.lower_pos.trans_le h.lower_le_upper

lemma IsGFrameBounds.pointwiseSummable {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) : IsPointwiseUnconditionallySummable A Ψ := h.2.2.1

lemma IsGFrameBounds.le_tsum_inner {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) (x : E) :
    A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪Ψ i x, Ψ i x⟫_A := (h.2.2.2 x).1

lemma IsGFrameBounds.tsum_inner_le {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) (x : E) :
    ∑' i, ⟪Ψ i x, Ψ i x⟫_A ≤ B₀ • ⟪x, x⟫_A := (h.2.2.2 x).2

lemma IsGFrameBounds.isGBesselFamilyBound {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) : IsGBesselFamilyBound A Ψ B₀ :=
  ⟨h.upper_pos.le, h.pointwiseSummable, h.tsum_inner_le⟩

lemma IsGFrameBounds.isGFrame {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (h : IsGFrameBounds A Ψ A₀ B₀) : IsGFrame A Ψ := ⟨A₀, B₀, h⟩

lemma IsGFrame.isGBesselFamily {Ψ : ∀ i : ι, AdjointableMap A E (K i)} (h : IsGFrame A Ψ) :
    IsGBesselFamily A Ψ := by
  rcases h with ⟨_, B₀, hAB⟩
  exact ⟨B₀, hAB.isGBesselFamilyBound⟩

lemma IsGFrame.isPointwiseUnconditionallySummable {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (h : IsGFrame A Ψ) : IsPointwiseUnconditionallySummable A Ψ :=
  h.isGBesselFamily.isPointwiseUnconditionallySummable

lemma IsTightGFrame.tsum_inner_self {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {ν : ℝ}
    (h : IsTightGFrame A Ψ ν) (x : E) :
    ∑' i, ⟪Ψ i x, Ψ i x⟫_A = ν • ⟪x, x⟫_A :=
  le_antisymm (h.2.tsum_inner_le x) (h.2.le_tsum_inner x)

theorem isTightGFrame_iff_tsum_inner_self {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {ν : ℝ} :
    IsTightGFrame A Ψ ν ↔
      0 < ν ∧ IsPointwiseUnconditionallySummable A Ψ ∧
        ∀ x : E, ∑' i, ⟪Ψ i x, Ψ i x⟫_A = ν • ⟪x, x⟫_A := by
  refine ⟨fun h ↦ ⟨h.1, h.2.pointwiseSummable, IsTightGFrame.tsum_inner_self h⟩,
    fun ⟨hν, hsum, heq⟩ ↦ ⟨hν, hν, le_rfl, hsum, fun x ↦ ⟨(heq x).ge, (heq x).le⟩⟩⟩

end GFrameDefs

section ScalarBridge
variable (A : Type*) {E ι : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E]

/-- Equivalence between `B₀`-Bessel vector families and `B₀`-`g`-Bessel scalar-evaluation
families. -/
theorem isGBesselFamilyBound_scalarEval_iff (v : ι → E) (B₀ : ℝ) :
    IsGBesselFamilyBound A (K := fun _ ↦ A) (fun i ↦ scalarEval A (v i)) B₀ ↔
      IsBesselFamilyBound A v B₀ := by
  simp only [isGBesselFamilyBound_def, isPointwiseUnconditionallySummable_def,
    isBesselFamilyBound_def, inner_scalarEval_self, forall_and]

/-- Equivalence between Bessel vector families and `g`-Bessel scalar-evaluation families. -/
theorem isGBesselFamily_scalarEval_iff (v : ι → E) :
    IsGBesselFamily A (K := fun _ ↦ A) (fun i ↦ scalarEval A (v i)) ↔ IsBesselFamily A v :=
  exists_congr fun B₀ ↦ isGBesselFamilyBound_scalarEval_iff A v B₀

/-- Equivalence between `(A₀, B₀)`-frames and `(A₀, B₀)`-`g`-frames via `scalarEval`. -/
theorem isGFrameBounds_scalarEval_iff (v : ι → E) (A₀ B₀ : ℝ) :
    IsGFrameBounds A (K := fun _ ↦ A) (fun i ↦ scalarEval A (v i)) A₀ B₀ ↔
      IsFrameBounds A v A₀ B₀ := by
  simp only [isGFrameBounds_def, isPointwiseUnconditionallySummable_def,
    isFrameBounds_def, inner_scalarEval_self, forall_and]

/-- Equivalence between vector frames and scalar-evaluation `g`-frames. -/
theorem isGFrame_scalarEval_iff (v : ι → E) :
    IsGFrame A (K := fun _ ↦ A) (fun i ↦ scalarEval A (v i)) ↔ IsFrame A v :=
  exists_congr fun A₀ ↦ exists_congr fun B₀ ↦ isGFrameBounds_scalarEval_iff A v A₀ B₀

/-- Equivalence between `ν`-tight vector frames and `ν`-tight scalar-evaluation `g`-frames. -/
theorem isTightGFrame_scalarEval_iff (v : ι → E) (ν : ℝ) :
    IsTightGFrame A (K := fun _ ↦ A) (fun i ↦ scalarEval A (v i)) ν ↔ IsTightFrame A v ν :=
  and_congr_right fun _ ↦ isGFrameBounds_scalarEval_iff A v ν ν

/-- Equivalence between Parseval vector frames and Parseval scalar-evaluation `g`-frames. -/
theorem isParsevalGFrame_scalarEval_iff (v : ι → E) :
    IsParsevalGFrame A (K := fun _ ↦ A) (fun i ↦ scalarEval A (v i)) ↔ IsParsevalFrame A v :=
  isTightGFrame_scalarEval_iff A v 1

end ScalarBridge

/-! ### 3. Automatic `g`-Bessel Boundedness and Norm--Inner-Product Equivalence -/

section AutomaticBessel
variable {A E ι : Type*} {K : ι → Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℂ (K i)] [∀ i, SMul A (K i)]
  [∀ i, _root_.CStarModule A (K i)] [∀ i, CompleteSpace (K i)]

/-- Underlying analysis function `x ↦ (Ψ i x)_{i : ι}` into `DirectSum A K`. -/
@[expose] def rawAnalysisFun (Ψ : ∀ i : ι, AdjointableMap A E (K i))
    (hΨ : IsPointwiseUnconditionallySummable A Ψ) (x : E) : DirectSum A K :=
  ⟨fun i ↦ Ψ i x, hΨ x⟩

/-- Underlying synthesis function `y ↦ ∑' i, (Ψ i).symm (y i)` from `DirectSum A K` to `E`. -/
@[expose] noncomputable def rawSynthesisFun (Ψ : ∀ i : ι, AdjointableMap A E (K i))
    (y : DirectSum A K) : E :=
  ∑' i, (Ψ i).symm (y i)

private lemma rawAnalysis_closedGraph (Ψ : ∀ i : ι, AdjointableMap A E (K i))
    (hΨ : IsPointwiseUnconditionallySummable A Ψ) :
    Continuous (rawAnalysisFun Ψ hΨ) := by
  let L : E →ₗ[ℂ] DirectSum A K :=
    { toFun := rawAnalysisFun Ψ hΨ
      map_add' := fun x₁ x₂ ↦ DirectSum.ext fun i ↦ map_add (Ψ i) x₁ x₂
      map_smul' := fun c x ↦ DirectSum.ext fun i ↦ map_smul (Ψ i) c x }
  change Continuous L
  refine L.continuous_of_seq_closed_graph fun u x y hu hy ↦ DirectSum.ext fun i ↦ ?_
  have h1 : Tendsto (fun n ↦ Ψ i (u n)) atTop (𝓝 (Ψ i x)) :=
    ((Ψ i).toContinuousLinearMap.continuous.tendsto x).comp hu
  have h2 : Tendsto (fun n ↦ (L (u n)) i) atTop (𝓝 (y i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hy ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hy
    rw [← DirectSum.sub_apply]
    exact DirectSum.norm_apply_le (L (u n) - y) i
  exact tendsto_nhds_unique h2 h1

private lemma rawSynthesis_summable (Ψ : ∀ i : ι, AdjointableMap A E (K i))
    (hΨ : IsPointwiseUnconditionallySummable A Ψ) (y : DirectSum A K) :
    Summable (fun i ↦ (Ψ i).symm (y i)) := by
  let U_clm : E →L[ℂ] DirectSum A K :=
    ⟨{ toFun := rawAnalysisFun Ψ hΨ
       map_add' := fun x₁ x₂ ↦ DirectSum.ext fun i ↦ map_add (Ψ i) x₁ x₂
       map_smul' := fun c x ↦ DirectSum.ext fun i ↦ map_smul (Ψ i) c x },
     rawAnalysis_closedGraph Ψ hΨ⟩
  rw [summable_iff_vanishing_norm]
  intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp y.summable_inner
    ((ε / (‖U_clm‖ + 1)) ^ 2) (by positivity)
  refine ⟨s, fun t ht ↦ ?_⟩
  let w : E := ∑ i ∈ t, (Ψ i).symm (y i)
  have hinner_w : ⟪w, w⟫_A = ∑ i ∈ t, ⟪w, (Ψ i).symm (y i)⟫_A := by
    have haux : ∀ u : Finset ι, ⟪w, ∑ i ∈ u, (Ψ i).symm (y i)⟫_A =
        ∑ i ∈ u, ⟪w, (Ψ i).symm (y i)⟫_A := by
      intro u
      classical
      induction u using Finset.induction_on with
      | empty => simp
      | insert j r hj ih =>
        rw [Finset.sum_insert hj, _root_.CStarModule.inner_add_right, Finset.sum_insert hj, ih]
    exact haux t
  have hw_le : ‖w‖ ≤ ‖U_clm‖ * √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := by
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hsq : ‖w‖ ^ 2 ≤ (‖U_clm‖ * √‖∑ i ∈ t, ⟪y i, y i⟫_A‖) * ‖w‖ := by
        calc ‖w‖ ^ 2 = ‖⟪w, w⟫_A‖ := _root_.CStarModule.norm_sq_eq A
          _ = ‖∑ i ∈ t, ⟪w, (Ψ i).symm (y i)⟫_A‖ := by rw [hinner_w]
          _ = ‖∑ i ∈ t, ⟪Ψ i w, y i⟫_A‖ := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [_root_.CStarModule.AdjointableMap.symm_apply, ← (Ψ i).inner_map_left]
          _ ≤ √‖∑ i ∈ t, ⟪Ψ i w, Ψ i w⟫_A‖ * √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ :=
              DirectSum.norm_sum_inner_le (fun i ↦ Ψ i w) y t
          _ ≤ ‖U_clm w‖ * √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := by
              gcongr
              exact DirectSum.sqrt_norm_sum_inner_self_le (U_clm w) t
          _ ≤ (‖U_clm‖ * ‖w‖) * √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ := by
              gcongr; exact U_clm.le_opNorm w
          _ = (‖U_clm‖ * √‖∑ i ∈ t, ⟪y i, y i⟫_A‖) * ‖w‖ := by ring
      nlinarith
  have htail_lt : √‖∑ i ∈ t, ⟪y i, y i⟫_A‖ < ε / (‖U_clm‖ + 1) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ε / (‖U_clm‖ + 1))]
    exact Real.sqrt_lt_sqrt (norm_nonneg _) (hs t ht)
  calc ‖w‖ ≤ ‖U_clm‖ * √‖‖∑ i ∈ t, ⟪y i, y i⟫_A‖‖ := by simpa using hw_le
    _ < (‖U_clm‖ + 1) * (ε / (‖U_clm‖ + 1)) := by
        have hlt1 : ‖U_clm‖ < ‖U_clm‖ + 1 := lt_add_one ‖U_clm‖
        have htail' : √‖‖∑ i ∈ t, ⟪y i, y i⟫_A‖‖ < ε / (‖U_clm‖ + 1) := by simpa using htail_lt
        exact mul_lt_mul'' hlt1 htail' (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Adjoint pair relation between `rawAnalysisFun Ψ hΨ` and `rawSynthesisFun Ψ`. -/
theorem rawAnalysis_isAdjointPair (Ψ : ∀ i : ι, AdjointableMap A E (K i))
    (hΨ : IsPointwiseUnconditionallySummable A Ψ) :
    IsAdjointPair A (rawAnalysisFun Ψ hΨ) (rawSynthesisFun Ψ) := by
  intro x y
  rw [DirectSum.inner_def]
  have hsum_y : HasSum (fun i ↦ (Ψ i).symm (y i)) (rawSynthesisFun Ψ y) :=
    (rawSynthesis_summable Ψ hΨ y).hasSum
  let innerR : E →L[ℂ] A :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ ⟪x, z⟫_A
        map_add' := fun _ _ ↦ _root_.CStarModule.inner_add_right
        map_smul' := fun c z ↦ inner_smul_right_complex }
      ‖x‖ fun z ↦ norm_inner_le E
  have hinner : HasSum (fun i ↦ ⟪x, (Ψ i).symm (y i)⟫_A) ⟪x, rawSynthesisFun Ψ y⟫_A :=
    hsum_y.map innerR innerR.continuous
  have heq : (fun i ↦ ⟪(rawAnalysisFun Ψ hΨ x) i, y i⟫_A) = fun i ↦ ⟪x, (Ψ i).symm (y i)⟫_A := by
    ext i
    exact (Ψ i).inner_map_left x (y i)
  rw [heq]
  exact hinner.tsum_eq

/-- Automatic `g`-Bessel boundedness: every pointwise unconditionally summable family
`Ψ : ∀ i : ι, AdjointableMap A E (K i)` between complete Hilbert `C*`-modules is automatically
a `g`-Bessel family. -/
theorem IsPointwiseUnconditionallySummable.isGBesselFamily
    {Ψ : ∀ i : ι, AdjointableMap A E (K i)} (hΨ : IsPointwiseUnconditionallySummable A Ψ) :
    IsGBesselFamily A Ψ := by
  let U := _root_.CStarModule.AdjointableMap.ofIsAdjointPair _ _ (rawAnalysis_isAdjointPair Ψ hΨ)
  refine ⟨‖U‖ ^ 2, sq_nonneg _, hΨ, fun x ↦ ?_⟩
  have hinner : ∑' i, ⟪Ψ i x, Ψ i x⟫_A = ⟪U x, U x⟫_A := by
    rw [DirectSum.inner_def]
    simp only [U, _root_.CStarModule.AdjointableMap.ofIsAdjointPair_apply, rawAnalysisFun]
    rfl
  rw [hinner]
  exact AdjointableMap.inner_apply_self_le U x

/-- Equivalence between `A`-valued `B₀`-`g`-Bessel boundedness and the real norm inequality
`‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ ≤ B₀ * ‖x‖ ^ 2` with identical constant `B₀`. -/
theorem isGBesselFamilyBound_iff_norm_le {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {B₀ : ℝ} :
    IsGBesselFamilyBound A Ψ B₀ ↔
      0 ≤ B₀ ∧ IsPointwiseUnconditionallySummable A Ψ ∧
        ∀ x : E, ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ ≤ B₀ * ‖x‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.nonneg, h.pointwiseSummable, fun x ↦ ?_⟩, fun ⟨hB₀, hΨ, hnorm⟩ ↦ ?_⟩
  · have hnonneg : 0 ≤ ∑' i, ⟪Ψ i x, Ψ i x⟫_A :=
      IsClosed.mem_of_tendsto CStarAlgebra.isClosed_nonneg (h.pointwiseSummable x).hasSum
        (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg)
    calc ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ ≤ ‖B₀ • ⟪x, x⟫_A‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg (h.tsum_inner_le x) hnonneg
      _ = B₀ * ‖⟪x, x⟫_A‖ := by rw [norm_smul, Real.norm_of_nonneg h.nonneg]
      _ = B₀ * ‖x‖ ^ 2 := by rw [_root_.CStarModule.norm_sq_eq A]
  · let U := _root_.CStarModule.AdjointableMap.ofIsAdjointPair _ _ (rawAnalysis_isAdjointPair Ψ hΨ)
    have hU_apply : ∀ x i, U x i = Ψ i x := fun x i ↦ by
      rw [_root_.CStarModule.AdjointableMap.ofIsAdjointPair_apply]; rfl
    have hU_norm : ‖U‖ ≤ √B₀ := by
      refine U.opNorm_le_bound (Real.sqrt_nonneg B₀) fun x ↦ ?_
      have hsq : ‖U x‖ ^ 2 ≤ (√B₀ * ‖x‖) ^ 2 := by
        calc ‖U x‖ ^ 2 = ‖⟪U x, U x⟫_A‖ := _root_.CStarModule.norm_sq_eq A
          _ = ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ := by simp only [DirectSum.inner_def, hU_apply]
          _ ≤ B₀ * ‖x‖ ^ 2 := hnorm x
          _ = (√B₀ * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
    have hU_sq : ‖U‖ ^ 2 ≤ B₀ := by
      calc ‖U‖ ^ 2 ≤ (√B₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU_norm 2
        _ = B₀ := Real.sq_sqrt hB₀
    refine ⟨hB₀, hΨ, fun x ↦ ?_⟩
    have hinner : ∑' i, ⟪Ψ i x, Ψ i x⟫_A = ⟪U x, U x⟫_A := by
      simp only [DirectSum.inner_def, hU_apply]
    rw [hinner]
    refine (AdjointableMap.inner_apply_self_le U x).trans ?_
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr hU_sq) inner_self_nonneg

/-- Lower-bound transfer from the scalar norm inequality `A₀ * ‖x‖ ^ 2 ≤ ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖`
to the `A`-valued lower `g`-frame bound `A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪Ψ i x, Ψ i x⟫_A` with identical
constant `A₀ > 0`. -/
theorem le_tsum_inner_of_norm_ge {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsPointwiseUnconditionallySummable A Ψ) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hnorm : ∀ x : E, A₀ * ‖x‖ ^ 2 ≤ ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖) (x : E) :
    A₀ • ⟪x, x⟫_A ≤ ∑' i, ⟪Ψ i x, Ψ i x⟫_A := by
  let U := _root_.CStarModule.AdjointableMap.ofIsAdjointPair _ _ (rawAnalysis_isAdjointPair Ψ hΨ)
  have hU_apply : ∀ z i, U z i = Ψ i z := fun z i ↦ by
    rw [_root_.CStarModule.AdjointableMap.ofIsAdjointPair_apply]; rfl
  let T : AdjointableMap A (DirectSum A K) E := U.symm
  have hT_norm : ∀ z : E, √A₀ * ‖z‖ ≤ ‖T.symm z‖ := fun z ↦ by
    have hsq : (√A₀ * ‖z‖) ^ 2 ≤ ‖T.symm z‖ ^ 2 := by
      calc (√A₀ * ‖z‖) ^ 2 = A₀ * ‖z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hA₀.le]
        _ ≤ ‖∑' i, ⟪Ψ i z, Ψ i z⟫_A‖ := hnorm z
        _ = ‖⟪U z, U z⟫_A‖ := by simp only [DirectSum.inner_def, hU_apply]
        _ = ‖U z‖ ^ 2 := (_root_.CStarModule.norm_sq_eq A).symm
        _ = ‖T.symm z‖ ^ 2 := by simp [T]
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq
  have hge := AdjointableMap.inner_symm_self_ge_of_norm_le T (Real.sqrt_pos.mpr hA₀) hT_norm x
  rw [Real.sq_sqrt hA₀.le] at hge
  have hrhs : ⟪T.symm x, T.symm x⟫_A = ∑' i, ⟪Ψ i x, Ψ i x⟫_A := by
    simp only [T, _root_.CStarModule.AdjointableMap.symm_symm, DirectSum.inner_def, hU_apply]
  rwa [hrhs] at hge

/-- Equivalence between `(A₀, B₀)`-`g`-frame bounds in `A` and the real norm inequalities
`A₀ * ‖x‖ ^ 2 ≤ ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ ≤ B₀ * ‖x‖ ^ 2` with identical constants `0 < A₀ ≤ B₀`. -/
theorem isGFrameBounds_iff_norm_bounds {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ} :
    IsGFrameBounds A Ψ A₀ B₀ ↔
      0 < A₀ ∧ A₀ ≤ B₀ ∧ IsPointwiseUnconditionallySummable A Ψ ∧
        ∀ x : E, A₀ * ‖x‖ ^ 2 ≤ ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ ∧
          ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ ≤ B₀ * ‖x‖ ^ 2 := by
  refine ⟨fun h ↦ ⟨h.lower_pos, h.lower_le_upper, h.pointwiseSummable, fun x ↦ ?_⟩,
    fun ⟨hA₀, hAB, hΨ, hnorm⟩ ↦ ?_⟩
  · refine ⟨?_, (isGBesselFamilyBound_iff_norm_le.mp h.isGBesselFamilyBound).2.2 x⟩
    calc A₀ * ‖x‖ ^ 2 = ‖A₀ • ⟪x, x⟫_A‖ := by
          rw [norm_smul, Real.norm_of_nonneg h.lower_pos.le, _root_.CStarModule.norm_sq_eq A]
      _ ≤ ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg (h.le_tsum_inner x)
            (smul_nonneg h.lower_pos.le inner_self_nonneg)
  · have hupper := (isGBesselFamilyBound_iff_norm_le.mpr
      ⟨hA₀.le.trans hAB, hΨ, fun x ↦ (hnorm x).2⟩).tsum_inner_le
    exact ⟨hA₀, hAB, hΨ, fun x ↦
      ⟨le_tsum_inner_of_norm_ge hΨ hA₀ (fun z ↦ (hnorm z).1) x, hupper x⟩⟩

/-- Any pointwise unconditionally summable family satisfying a lower scalar norm bound
`A₀ * ‖x‖ ^ 2 ≤ ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖` for some `A₀ > 0` is a `g`-frame with lower bound
`A₀`. -/
theorem isGFrame_of_norm_lower_bound {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsPointwiseUnconditionallySummable A Ψ) {A₀ : ℝ} (hA₀ : 0 < A₀)
    (hnorm : ∀ x : E, A₀ * ‖x‖ ^ 2 ≤ ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖) :
    IsGFrame A Ψ := by
  obtain ⟨B₀, hB₀⟩ := hΨ.isGBesselFamily
  let B₁ := max B₀ A₀
  refine ⟨A₀, B₁, hA₀, le_max_right B₀ A₀, hΨ, fun x ↦ ?_⟩
  refine ⟨le_tsum_inner_of_norm_ge hΨ hA₀ hnorm x, (hB₀.tsum_inner_le x).trans ?_⟩
  rw [← sub_nonneg, ← sub_smul]
  exact smul_nonneg (sub_nonneg.mpr (le_max_left B₀ A₀)) inner_self_nonneg

end AutomaticBessel

/-! ### 4. Analysis, Synthesis, Frame, and Mixed Frame Operators -/

section FrameOperators
variable (A : Type*) {E ι : Type*} {K : ι → Type*}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [_root_.CStarModule A E] [CompleteSpace E]
  [∀ i, NormedAddCommGroup (K i)] [∀ i, NormedSpace ℂ (K i)] [∀ i, SMul A (K i)]
  [∀ i, _root_.CStarModule A (K i)] [∀ i, CompleteSpace (K i)]

/-- The bundled analysis operator `analysisOp A hΨ : AdjointableMap A E (DirectSum A K)` of a
`g`-Bessel family `Ψ`, mapping `x ↦ (Ψ i x)_{i : ι}` with adjoint `y ↦ ∑' i, (Ψ i).symm (y i)`. -/
@[expose] noncomputable def analysisOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) : AdjointableMap A E (DirectSum A K) :=
  _root_.CStarModule.AdjointableMap.ofIsAdjointPair _ _
    (rawAnalysis_isAdjointPair Ψ hΨ.isPointwiseUnconditionallySummable)

/-- The bundled synthesis (pre-frame) operator
`synthesisOp A hΨ : AdjointableMap A (DirectSum A K) E` of a `g`-Bessel family `Ψ`, defined as
`(analysisOp A hΨ).symm`. -/
@[expose] noncomputable def synthesisOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) : AdjointableMap A (DirectSum A K) E :=
  (analysisOp A hΨ).symm

/-- The `g`-frame operator `frameOp A hΨ = (synthesisOp A hΨ).comp (analysisOp A hΨ)` in
`AdjointableEnd A E`. -/
@[expose] noncomputable def frameOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) : AdjointableEnd A E :=
  (synthesisOp A hΨ).comp (analysisOp A hΨ)

/-- The mixed `g`-frame operator `mixedFrameOp A hΨ hΦ = (synthesisOp A hΨ).comp (analysisOp A hΦ)`
in `AdjointableEnd A E`. -/
@[expose] noncomputable def mixedFrameOp {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) : AdjointableEnd A E :=
  (synthesisOp A hΨ).comp (analysisOp A hΦ)

variable {A}

@[simp, grind =] lemma analysisOp_apply {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (x : E) (i : ι) :
    analysisOp A hΨ x i = Ψ i x := by
  rw [analysisOp, _root_.CStarModule.AdjointableMap.ofIsAdjointPair_apply]
  rfl

@[simp, grind =] lemma symm_analysisOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) :
    (analysisOp A hΨ).symm = synthesisOp A hΨ := rfl

@[simp, grind =] lemma symm_synthesisOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) :
    (synthesisOp A hΨ).symm = analysisOp A hΨ :=
  (analysisOp A hΨ).symm_symm

lemma synthesisOp_apply {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (y : DirectSum A K) :
    synthesisOp A hΨ y = ∑' i, (Ψ i).symm (y i) := by
  rw [synthesisOp, _root_.CStarModule.AdjointableMap.symm_apply, analysisOp,
    _root_.CStarModule.AdjointableMap.adjoint_ofIsAdjointPair_apply]
  rfl

/-- Unconditional series representation `HasSum (fun i ↦ (Ψ i).symm (y i)) (synthesisOp A hΨ y)`
in `E`. -/
theorem hasSum_synthesisOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (y : DirectSum A K) :
    HasSum (fun i ↦ (Ψ i).symm (y i)) (synthesisOp A hΨ y) := by
  rw [synthesisOp_apply]
  exact (rawSynthesis_summable Ψ hΨ.isPointwiseUnconditionallySummable y).hasSum

@[simp, grind =] lemma synthesisOp_single {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (i : ι) (w : K i) :
    synthesisOp A hΨ (DirectSum.single (A := A) i w) = (Ψ i).symm w := by
  refine ext_inner_left A fun x ↦ ?_
  rw [synthesisOp, _root_.CStarModule.AdjointableMap.symm_apply,
    ← (analysisOp A hΨ).inner_map_left, DirectSum.inner_single_right, analysisOp_apply,
    (Ψ i).inner_map_left]
  rfl

@[simp, grind =] lemma proj_comp_analysisOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (i : ι) :
    (DirectSum.proj (A := A) i).comp (analysisOp A hΨ) = Ψ i :=
  _root_.CStarModule.AdjointableMap.ext fun x ↦ by
    rw [_root_.CStarModule.AdjointableMap.comp_apply, DirectSum.proj_apply, analysisOp_apply]

@[simp, grind =] lemma synthesisOp_comp_single {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (i : ι) :
    (synthesisOp A hΨ).comp (DirectSum.single (A := A) i) = (Ψ i).symm :=
  _root_.CStarModule.AdjointableMap.ext fun w ↦ synthesisOp_single hΨ i w

/-- Unconditional series representation
`HasSum (fun i ↦ (Ψ i).symm (Φ i x)) (mixedFrameOp A hΨ hΦ x)` in `E`. -/
theorem hasSum_mixedFrameOp {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) (x : E) :
    HasSum (fun i ↦ (Ψ i).symm (Φ i x)) (mixedFrameOp A hΨ hΦ x) := by
  have h := hasSum_synthesisOp hΨ (analysisOp A hΦ x)
  have hpt : (fun i ↦ (Ψ i).symm (analysisOp A hΦ x i)) = fun i ↦ (Ψ i).symm (Φ i x) :=
    funext fun i ↦ by rw [analysisOp_apply]
  rwa [hpt] at h

/-- Unconditional series representation `HasSum (fun i ↦ (Ψ i).symm (Ψ i x)) (frameOp A hΨ x)`
in `E`. -/
theorem hasSum_frameOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (x : E) :
    HasSum (fun i ↦ (Ψ i).symm (Ψ i x)) (frameOp A hΨ x) :=
  hasSum_mixedFrameOp hΨ hΨ x

@[simp, grind =] lemma star_mixedFrameOp {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) :
    star (mixedFrameOp A hΨ hΦ) = mixedFrameOp A hΦ hΨ :=
  _root_.CStarModule.AdjointableMap.ext fun _ ↦ rfl

@[simp, grind =] lemma mixedFrameOp_self {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) :
    mixedFrameOp A hΨ hΨ = frameOp A hΨ := rfl

/-- Inner-product identity `⟪x, mixedFrameOp A hΨ hΦ z⟫_A = ∑' i, ⟪Ψ i x, Φ i z⟫_A`. -/
theorem inner_mixedFrameOp {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) (x z : E) :
    ⟪x, mixedFrameOp A hΨ hΦ z⟫_A = ∑' i, ⟪Ψ i x, Φ i z⟫_A := by
  change ⟪x, (analysisOp A hΨ).symm (analysisOp A hΦ z)⟫_A = _
  rw [_root_.CStarModule.AdjointableMap.symm_apply, ← (analysisOp A hΨ).inner_map_left,
    DirectSum.inner_def]
  simp only [analysisOp_apply]

/-- Quadratic-form identity `⟪x, frameOp A hΨ x⟫_A = ∑' i, ⟪Ψ i x, Ψ i x⟫_A`. -/
theorem inner_frameOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (x : E) :
    ⟪x, frameOp A hΨ x⟫_A = ∑' i, ⟪Ψ i x, Ψ i x⟫_A :=
  inner_mixedFrameOp hΨ hΨ x x

/-- The `g`-frame operator `frameOp A hΨ` is positive in `AdjointableEnd A E`. -/
theorem frameOp_isPositive {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) :
    AdjointableEnd.IsPositive (frameOp A hΨ) :=
  AdjointableEnd.isPositive_symm_comp (analysisOp A hΨ)

/-- The `g`-frame operator `frameOp A hΨ` is self-adjoint in `AdjointableEnd A E`. -/
theorem frameOp_isSelfAdjoint {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) :
    IsSelfAdjoint (frameOp A hΨ) :=
  (frameOp_isPositive hΨ).isSelfAdjoint

/-- Operator norm bound `‖analysisOp A hΨ‖ ≤ √B₀` for a `B₀`-`g`-Bessel family. -/
theorem IsGBesselFamilyBound.opNorm_analysisOp_le {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    {B₀ : ℝ} (hB₀ : IsGBesselFamilyBound A Ψ B₀) :
    ‖analysisOp A hB₀.isGBesselFamily‖ ≤ √B₀ := by
  refine (analysisOp A hB₀.isGBesselFamily).opNorm_le_bound (Real.sqrt_nonneg B₀) fun x ↦ ?_
  have hsq : ‖analysisOp A hB₀.isGBesselFamily x‖ ^ 2 ≤ (√B₀ * ‖x‖) ^ 2 := by
    calc ‖analysisOp A hB₀.isGBesselFamily x‖ ^ 2
        = ‖⟪analysisOp A hB₀.isGBesselFamily x, analysisOp A hB₀.isGBesselFamily x⟫_A‖ :=
          _root_.CStarModule.norm_sq_eq A
      _ = ‖∑' i, ⟪Ψ i x, Ψ i x⟫_A‖ := by simp only [DirectSum.inner_def, analysisOp_apply]
      _ ≤ B₀ * ‖x‖ ^ 2 := (isGBesselFamilyBound_iff_norm_le.mp hB₀).2.2 x
      _ = (√B₀ * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hB₀.nonneg]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Operator norm bound `‖synthesisOp A hΨ‖ ≤ √B₀` for a `B₀`-`g`-Bessel family. -/
theorem IsGBesselFamilyBound.opNorm_synthesisOp_le {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    {B₀ : ℝ} (hB₀ : IsGBesselFamilyBound A Ψ B₀) :
    ‖synthesisOp A hB₀.isGBesselFamily‖ ≤ √B₀ := by
  rw [synthesisOp, _root_.CStarModule.AdjointableMap.norm_symm]
  exact hB₀.opNorm_analysisOp_le

/-- Operator norm bound `‖frameOp A hΨ‖ ≤ B₀` for a `B₀`-`g`-Bessel family. -/
theorem IsGBesselFamilyBound.opNorm_frameOp_le {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    {B₀ : ℝ} (hB₀ : IsGBesselFamilyBound A Ψ B₀) :
    ‖frameOp A hB₀.isGBesselFamily‖ ≤ B₀ := by
  calc ‖frameOp A hB₀.isGBesselFamily‖
      ≤ ‖synthesisOp A hB₀.isGBesselFamily‖ * ‖analysisOp A hB₀.isGBesselFamily‖ :=
        _root_.CStarModule.AdjointableMap.norm_comp_le _ _
    _ ≤ √B₀ * √B₀ :=
        mul_le_mul hB₀.opNorm_synthesisOp_le hB₀.opNorm_analysisOp_le
          (norm_nonneg (analysisOp A hB₀.isGBesselFamily)) (Real.sqrt_nonneg _)
    _ = B₀ := Real.mul_self_sqrt hB₀.nonneg

/-- Spectral order upper bound `frameOp A hΨ ≤ algebraMap ℝ (AdjointableEnd A E) B₀` for a
`B₀`-`g`-Bessel family. -/
theorem IsGBesselFamilyBound.frameOp_le_algebraMap {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    {B₀ : ℝ} (hB₀ : IsGBesselFamilyBound A Ψ B₀) :
    @LE.le (AdjointableEnd A E) (CStarAlgebra.spectralOrder (AdjointableEnd A E)).toLE
      (frameOp A hB₀.isGBesselFamily) (algebraMap ℝ (AdjointableEnd A E) B₀) := by
  rw [AdjointableEnd.spectralLE_iff_forall_inner_le]
  intro x
  have halg : (algebraMap ℝ (AdjointableEnd A E) B₀) x = B₀ • x := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
      _root_.CStarModule.AdjointableMap.smul_apply',
      _root_.CStarModule.AdjointableMap.one_apply, Complex.coe_smul]
  rw [halg, inner_smul_right_real, inner_frameOp]
  exact hB₀.tsum_inner_le x

/-- Spectral order lower bound `algebraMap ℝ (AdjointableEnd A E) A₀ ≤ frameOp A hΨ` for an
`(A₀, B₀)`-`g`-frame. -/
theorem IsGFrameBounds.algebraMap_le_frameOp {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    {A₀ B₀ : ℝ} (hAB : IsGFrameBounds A Ψ A₀ B₀) :
    @LE.le (AdjointableEnd A E) (CStarAlgebra.spectralOrder (AdjointableEnd A E)).toLE
      (algebraMap ℝ (AdjointableEnd A E) A₀) (frameOp A hAB.isGFrame.isGBesselFamily) := by
  rw [AdjointableEnd.spectralLE_iff_forall_inner_le]
  intro x
  have halg : (algebraMap ℝ (AdjointableEnd A E) A₀) x = A₀ • x := by
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
      _root_.CStarModule.AdjointableMap.smul_apply',
      _root_.CStarModule.AdjointableMap.one_apply, Complex.coe_smul]
  rw [halg, inner_smul_right_real, inner_frameOp]
  exact hAB.le_tsum_inner x

/-- Four-way operator characterization of `g`-frames for a `g`-Bessel family `Ψ`:
1. `IsGFrame A Ψ`;
2. `∃ α : ℝ, 0 < α ∧ ∀ x : E, α • ⟪x, x⟫_A ≤ ⟪x, frameOp A hΨ x⟫_A`;
3. `AdjointableEnd.IsStrictlyPositive (frameOp A hΨ)`;
4. `Function.Surjective (synthesisOp A hΨ)`. -/
theorem isGFrame_tfae {Ψ : ∀ i : ι, AdjointableMap A E (K i)} (hΨ : IsGBesselFamily A Ψ) :
    List.TFAE
      [IsGFrame A Ψ,
       ∃ α : ℝ, 0 < α ∧ ∀ x : E, α • ⟪x, x⟫_A ≤ ⟪x, frameOp A hΨ x⟫_A,
       AdjointableEnd.IsStrictlyPositive (frameOp A hΨ),
       Function.Surjective (synthesisOp A hΨ)] := by
  tfae_have 1 → 2 := fun ⟨A₀, B₀, hAB⟩ ↦
    ⟨A₀, hAB.lower_pos, fun x ↦ by rw [inner_frameOp]; exact hAB.le_tsum_inner x⟩
  tfae_have 2 → 1 := fun ⟨α, hα, hle⟩ ↦ by
    obtain ⟨B₀, hB₀⟩ := hΨ
    let B₁ := max B₀ α
    refine ⟨α, B₁, hα, le_max_right B₀ α, hB₀.pointwiseSummable, fun x ↦ ?_⟩
    refine ⟨by rw [← inner_frameOp]; exact hle x, (hB₀.tsum_inner_le x).trans ?_⟩
    rw [← sub_nonneg, ← sub_smul]
    exact smul_nonneg (sub_nonneg.mpr (le_max_left B₀ α)) inner_self_nonneg
  tfae_have 2 ↔ 3 := AdjointableEnd.isStrictlyPositive_iff.symm
  tfae_have 4 ↔ 3 := AdjointableMap.surjective_iff_isStrictlyPositive_comp_symm (synthesisOp A hΨ)
  tfae_finish

/-- A `g`-Bessel family `Ψ` is a `g`-frame if and only if its `g`-frame operator is strictly
positive (positive and invertible in `AdjointableEnd A E`). -/
theorem isGFrame_iff_frameOp_isStrictlyPositive {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) :
    IsGFrame A Ψ ↔ AdjointableEnd.IsStrictlyPositive (frameOp A hΨ) :=
  (isGFrame_tfae hΨ).out 1 3

/-- For a `g`-Bessel family `Ψ`, the synthesis operator `synthesisOp A hΨ` is surjective if and
only if the `g`-frame operator `frameOp A hΨ` is strictly positive. -/
theorem synthesisOp_surjective_iff_frameOp_isStrictlyPositive
    {Ψ : ∀ i : ι, AdjointableMap A E (K i)} (hΨ : IsGBesselFamily A Ψ) :
    Function.Surjective (synthesisOp A hΨ) ↔
      AdjointableEnd.IsStrictlyPositive (frameOp A hΨ) :=
  (isGFrame_tfae hΨ).out 4 3

/-! ### 5. Algebraic Operations on `g`-Bessel Families and Canonical Dual `g`-Frames -/

omit [∀ i, CompleteSpace (K i)] in
/-- Right-composing a `B₀`-`g`-Bessel family `Ψ` with an adjointable operator
`M : AdjointableMap A F E` yields a `(B₀ * ‖M‖ ^ 2)`-`g`-Bessel family. -/
theorem IsGBesselFamilyBound.comp_right {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F] [CompleteSpace F]
    {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {B₀ : ℝ}
    (hB₀ : IsGBesselFamilyBound A Ψ B₀) (M : AdjointableMap A F E) :
    IsGBesselFamilyBound A (fun i ↦ (Ψ i).comp M) (B₀ * ‖M‖ ^ 2) := by
  refine ⟨mul_nonneg hB₀.nonneg (sq_nonneg _), fun x ↦ hB₀.pointwiseSummable (M x), fun x ↦ ?_⟩
  calc ∑' i, ⟪((Ψ i).comp M) x, ((Ψ i).comp M) x⟫_A
      = ∑' i, ⟪Ψ i (M x), Ψ i (M x)⟫_A := rfl
    _ ≤ B₀ • ⟪M x, M x⟫_A := hB₀.tsum_inner_le (M x)
    _ ≤ B₀ • (‖M‖ ^ 2 • ⟪x, x⟫_A) := by
        rw [← sub_nonneg, ← smul_sub]
        exact smul_nonneg hB₀.nonneg
          (sub_nonneg.mpr (AdjointableMap.inner_apply_self_le M x))
    _ = (B₀ * ‖M‖ ^ 2) • ⟪x, x⟫_A := by rw [smul_smul]

omit [∀ i, CompleteSpace (K i)] in
/-- Right-composing a `g`-Bessel family `Ψ` with an adjointable operator `M` yields a `g`-Bessel
family. -/
theorem IsGBesselFamily.comp_right {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [_root_.CStarModule A F] [CompleteSpace F]
    {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (M : AdjointableMap A F E) :
    IsGBesselFamily A (fun i ↦ (Ψ i).comp M) := by
  rcases hΨ with ⟨B₀, hB₀⟩
  exact ⟨_, hB₀.comp_right M⟩

omit [CompleteSpace E] [∀ i, CompleteSpace (K i)] in
/-- Termwise addition of a `B₁`-`g`-Bessel family and a `B₂`-`g`-Bessel family is a
`(2 * (B₁ + B₂))`-`g`-Bessel family. -/
theorem IsGBesselFamilyBound.add {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)} {B₁ B₂ : ℝ}
    (hΨ : IsGBesselFamilyBound A Ψ B₁) (hΦ : IsGBesselFamilyBound A Φ B₂) :
    IsGBesselFamilyBound A (fun i ↦ Ψ i + Φ i) (2 * (B₁ + B₂)) := by
  have hsum : IsPointwiseUnconditionallySummable A (fun i ↦ Ψ i + Φ i) := by
    rw [isPointwiseUnconditionallySummable_def]
    intro x
    have hpt : ∀ i, ⟪(Ψ i + Φ i) x, (Ψ i + Φ i) x⟫_A ≤
        (2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A := by
      intro i
      have hnonneg : (0 : A) ≤ ⟪Ψ i x - Φ i x, Ψ i x - Φ i x⟫_A := inner_self_nonneg
      have hid : ⟪(Ψ i + Φ i) x, (Ψ i + Φ i) x⟫_A + ⟪Ψ i x - Φ i x, Ψ i x - Φ i x⟫_A =
          (2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A := by
        rw [_root_.CStarModule.AdjointableMap.add_apply, _root_.CStarModule.inner_add_left,
          _root_.CStarModule.inner_add_right, _root_.CStarModule.inner_add_right,
          _root_.CStarModule.inner_sub_left, _root_.CStarModule.inner_sub_right,
          _root_.CStarModule.inner_sub_right, two_smul, two_smul]
        abel
      rw [← hid]
      exact le_add_of_nonneg_right hnonneg
    have hmaj : Summable (fun i ↦ (2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A) :=
      ((hΨ.pointwiseSummable x).const_smul (2 : ℝ)).add
        ((hΦ.pointwiseSummable x).const_smul (2 : ℝ))
    rw [summable_iff_vanishing_norm] at hmaj ⊢
    intro ε hε
    obtain ⟨s, hs⟩ := hmaj ε hε
    refine ⟨s, fun t ht ↦ ?_⟩
    have hle_sum : ∑ i ∈ t, ⟪(Ψ i + Φ i) x, (Ψ i + Φ i) x⟫_A ≤
        ∑ i ∈ t, ((2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A) :=
      Finset.sum_le_sum fun i _ ↦ hpt i
    have hnonneg_sum : 0 ≤ ∑ i ∈ t, ⟪(Ψ i + Φ i) x, (Ψ i + Φ i) x⟫_A :=
      Finset.sum_nonneg fun _ _ ↦ inner_self_nonneg
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_sum hnonneg_sum).trans_lt (hs t ht)
  refine ⟨by linarith [hΨ.nonneg, hΦ.nonneg], hsum, fun x ↦ ?_⟩
  have hpt : ∀ i, ⟪(Ψ i + Φ i) x, (Ψ i + Φ i) x⟫_A ≤
      (2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A := by
    intro i
    have hnonneg : (0 : A) ≤ ⟪Ψ i x - Φ i x, Ψ i x - Φ i x⟫_A := inner_self_nonneg
    have hid : ⟪(Ψ i + Φ i) x, (Ψ i + Φ i) x⟫_A + ⟪Ψ i x - Φ i x, Ψ i x - Φ i x⟫_A =
        (2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A := by
      rw [_root_.CStarModule.AdjointableMap.add_apply, _root_.CStarModule.inner_add_left,
        _root_.CStarModule.inner_add_right, _root_.CStarModule.inner_add_right,
        _root_.CStarModule.inner_sub_left, _root_.CStarModule.inner_sub_right,
        _root_.CStarModule.inner_sub_right, two_smul, two_smul]
      abel
    rw [← hid]
    exact le_add_of_nonneg_right hnonneg
  have hmaj : Summable (fun i ↦ (2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A) :=
    ((hΨ.pointwiseSummable x).const_smul (2 : ℝ)).add
      ((hΦ.pointwiseSummable x).const_smul (2 : ℝ))
  have hsmul1 : ∑' i, (2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A = (2 : ℝ) • ∑' i, ⟪Ψ i x, Ψ i x⟫_A :=
    ((hΨ.pointwiseSummable x).hasSum.const_smul (2 : ℝ)).tsum_eq
  have hsmul2 : ∑' i, (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A = (2 : ℝ) • ∑' i, ⟪Φ i x, Φ i x⟫_A :=
    ((hΦ.pointwiseSummable x).hasSum.const_smul (2 : ℝ)).tsum_eq
  calc ∑' i, ⟪(Ψ i + Φ i) x, (Ψ i + Φ i) x⟫_A
      ≤ ∑' i, ((2 : ℝ) • ⟪Ψ i x, Ψ i x⟫_A + (2 : ℝ) • ⟪Φ i x, Φ i x⟫_A) :=
        (hsum x).tsum_le_tsum hpt hmaj
    _ = (2 : ℝ) • (∑' i, ⟪Ψ i x, Ψ i x⟫_A) + (2 : ℝ) • (∑' i, ⟪Φ i x, Φ i x⟫_A) := by
        rw [((hΨ.pointwiseSummable x).const_smul (2 : ℝ)).tsum_add
          ((hΦ.pointwiseSummable x).const_smul (2 : ℝ)), hsmul1, hsmul2]
    _ ≤ (2 : ℝ) • (B₁ • ⟪x, x⟫_A) + (2 : ℝ) • (B₂ • ⟪x, x⟫_A) := by
        refine add_le_add ?_ ?_
        · rw [← sub_nonneg, ← smul_sub]
          exact smul_nonneg zero_le_two (sub_nonneg.mpr (hΨ.tsum_inner_le x))
        · rw [← sub_nonneg, ← smul_sub]
          exact smul_nonneg zero_le_two (sub_nonneg.mpr (hΦ.tsum_inner_le x))
    _ = (2 * (B₁ + B₂)) • ⟪x, x⟫_A := by
        rw [smul_smul, smul_smul, ← add_smul, mul_add]

omit [CompleteSpace E] [∀ i, CompleteSpace (K i)] in
/-- Termwise addition of two `g`-Bessel families is a `g`-Bessel family. -/
theorem IsGBesselFamily.add {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) :
    IsGBesselFamily A (fun i ↦ Ψ i + Φ i) := by
  rcases hΨ with ⟨B₁, hB₁⟩
  rcases hΦ with ⟨B₂, hB₂⟩
  exact ⟨_, hB₁.add hB₂⟩

lemma analysisOp_comp_right {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (M : AdjointableEnd A E) :
    analysisOp A (hΨ.comp_right M) = (analysisOp A hΨ).comp M :=
  _root_.CStarModule.AdjointableMap.ext fun x ↦ DirectSum.ext fun i ↦ by
    simp only [analysisOp_apply, _root_.CStarModule.AdjointableMap.comp_apply]

lemma synthesisOp_comp_right {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (M : AdjointableEnd A E) :
    synthesisOp A (hΨ.comp_right M) = M.symm.comp (synthesisOp A hΨ) := by
  rw [synthesisOp, analysisOp_comp_right, _root_.CStarModule.AdjointableMap.symm_comp]; rfl

lemma analysisOp_add {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) :
    analysisOp A (hΨ.add hΦ) = analysisOp A hΨ + analysisOp A hΦ :=
  _root_.CStarModule.AdjointableMap.ext fun x ↦ DirectSum.ext fun i ↦ by
    simp only [analysisOp_apply, _root_.CStarModule.AdjointableMap.add_apply, DirectSum.add_apply]

lemma synthesisOp_add {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) :
    synthesisOp A (hΨ.add hΦ) = synthesisOp A hΨ + synthesisOp A hΦ := by
  rw [synthesisOp, analysisOp_add hΨ hΦ]
  exact _root_.CStarModule.AdjointableMap.ext fun _ ↦ rfl

/-- Frame operator expansion `frameOp A (hΨ.comp_right M) = star M * frameOp A hΨ * M`. -/
theorem frameOp_comp_right {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (M : AdjointableEnd A E) :
    frameOp A (hΨ.comp_right M) = star M * frameOp A hΨ * M := by
  dsimp [frameOp]
  rw [synthesisOp_comp_right hΨ M, analysisOp_comp_right hΨ M]
  exact _root_.CStarModule.AdjointableMap.ext fun _ ↦ rfl

/-- Frame operator expansion for a linear combination `fun i ↦ (Ψ i).comp M + (Φ i).comp N`:
`frameOp = star M * frameOp A hΨ * M + star M * mixedFrameOp A hΨ hΦ * N +
star N * mixedFrameOp A hΦ hΨ * M + star N * frameOp A hΦ * N`. -/
theorem frameOp_linearComb {Ψ Φ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGBesselFamily A Ψ) (hΦ : IsGBesselFamily A Φ) (M N : AdjointableEnd A E) :
    frameOp A ((hΨ.comp_right M).add (hΦ.comp_right N)) =
      star M * frameOp A hΨ * M + star M * mixedFrameOp A hΨ hΦ * N +
        star N * mixedFrameOp A hΦ hΨ * M + star N * frameOp A hΦ * N := by
  dsimp [frameOp, mixedFrameOp]
  rw [synthesisOp_add (hΨ.comp_right M) (hΦ.comp_right N),
    analysisOp_add (hΨ.comp_right M) (hΦ.comp_right N),
    synthesisOp_comp_right hΨ M, synthesisOp_comp_right hΦ N,
    analysisOp_comp_right hΨ M, analysisOp_comp_right hΦ N]
  refine _root_.CStarModule.AdjointableMap.ext fun x ↦ ?_
  simp only [_root_.CStarModule.AdjointableMap.add_apply,
    _root_.CStarModule.AdjointableMap.comp_apply, _root_.CStarModule.AdjointableMap.mul_apply,
    _root_.CStarModule.AdjointableMap.star_apply, _root_.CStarModule.AdjointableMap.symm_apply,
    map_add]
  abel

/-- The canonical dual `g`-frame `dualGFrame A hΨ i = (Ψ i).comp (↑(hsp.isUnit.unit)⁻¹)` of a
`g`-frame `Ψ`. -/
@[expose] noncomputable def dualGFrame {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGFrame A Ψ) (i : ι) : AdjointableMap A E (K i) :=
  let hsp := (isGFrame_iff_frameOp_isStrictlyPositive hΨ.isGBesselFamily).mp hΨ
  (Ψ i).comp (↑hsp.isUnit.unit⁻¹ : AdjointableEnd A E)

/-- The canonical dual of an `(A₀, B₀)`-`g`-frame is a `(B₀⁻¹, A₀⁻¹)`-`g`-frame. -/
theorem dualGFrame_isGFrameBounds {Ψ : ∀ i : ι, AdjointableMap A E (K i)} {A₀ B₀ : ℝ}
    (hAB : IsGFrameBounds A Ψ A₀ B₀) :
    IsGFrameBounds A (dualGFrame hAB.isGFrame) B₀⁻¹ A₀⁻¹ := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  let hΨ := hAB.isGFrame
  let hsp := (isGFrame_iff_frameOp_isStrictlyPositive hΨ.isGBesselFamily).mp hΨ
  let u : (AdjointableEnd A E)ˣ := hsp.isUnit.unit
  have hu_eq : (u : AdjointableEnd A E) = frameOp A hΨ.isGBesselFamily := hsp.isUnit.unit_spec
  have hS_pos : (0 : AdjointableEnd A E) ≤ frameOp A hΨ.isGBesselFamily :=
    AdjointableEnd.isPositive_iff_spectralNonneg.mp (frameOp_isPositive hΨ.isGBesselFamily)
  have hu_nonneg : (0 : AdjointableEnd A E) ≤ (u : AdjointableEnd A E) := hu_eq ▸ hS_pos
  have huinv_nonneg : (0 : AdjointableEnd A E) ≤ (↑u⁻¹ : AdjointableEnd A E) :=
    CFC.inv_nonneg_of_nonneg u hu_nonneg
  have huinv_sa : IsSelfAdjoint (↑u⁻¹ : AdjointableEnd A E) := .of_nonneg huinv_nonneg
  let vA : (AdjointableEnd A E)ˣ :=
    Units.map (algebraMap ℝ (AdjointableEnd A E)).toMonoidHom
      (Units.mk0 A₀ hAB.lower_pos.ne')
  let vB : (AdjointableEnd A E)ˣ :=
    Units.map (algebraMap ℝ (AdjointableEnd A E)).toMonoidHom
      (Units.mk0 B₀ hAB.upper_pos.ne')
  have hvA_nonneg : (0 : AdjointableEnd A E) ≤ (vA : AdjointableEnd A E) := by
    rw [← AdjointableEnd.isPositive_iff_spectralNonneg, AdjointableEnd.isPositive_iff]
    intro x
    change 0 ≤ ⟪x, (algebraMap ℝ (AdjointableEnd A E) A₀) x⟫_A
    have halg : (algebraMap ℝ (AdjointableEnd A E) A₀) x = A₀ • x := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
        _root_.CStarModule.AdjointableMap.smul_apply',
        _root_.CStarModule.AdjointableMap.one_apply, Complex.coe_smul]
    rw [halg, inner_smul_right_real]
    exact smul_nonneg hAB.lower_pos.le inner_self_nonneg
  have hvB_nonneg : (0 : AdjointableEnd A E) ≤ (vB : AdjointableEnd A E) := by
    rw [← AdjointableEnd.isPositive_iff_spectralNonneg, AdjointableEnd.isPositive_iff]
    intro x
    change 0 ≤ ⟪x, (algebraMap ℝ (AdjointableEnd A E) B₀) x⟫_A
    have halg : (algebraMap ℝ (AdjointableEnd A E) B₀) x = B₀ • x := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
        _root_.CStarModule.AdjointableMap.smul_apply',
        _root_.CStarModule.AdjointableMap.one_apply, Complex.coe_smul]
    rw [halg, inner_smul_right_real]
    exact smul_nonneg hAB.upper_pos.le inner_self_nonneg
  have hinv_upper : (↑u⁻¹ : AdjointableEnd A E) ≤ (↑vA⁻¹ : AdjointableEnd A E) :=
    CStarAlgebra.inv_le_inv hvA_nonneg (hu_eq.symm ▸ hAB.algebraMap_le_frameOp)
  have hinv_lower : (↑vB⁻¹ : AdjointableEnd A E) ≤ (↑u⁻¹ : AdjointableEnd A E) :=
    CStarAlgebra.inv_le_inv hu_nonneg
      (hu_eq.symm ▸ hAB.isGBesselFamilyBound.frameOp_le_algebraMap)
  have hdual_eq : ∀ x : E,
      ∑' i, ⟪dualGFrame hΨ i x, dualGFrame hΨ i x⟫_A = ⟪x, (↑u⁻¹ : AdjointableEnd A E) x⟫_A := by
    intro x
    let w : E := (↑u⁻¹ : AdjointableEnd A E) x
    have h1 : ∑' i, ⟪dualGFrame hΨ i x, dualGFrame hΨ i x⟫_A =
        ⟪w, frameOp A hΨ.isGBesselFamily w⟫_A :=
      (inner_frameOp hΨ.isGBesselFamily w).symm
    rw [h1, ← hu_eq]
    have hmul : (u : AdjointableEnd A E) w = x := by
      change ((u : AdjointableEnd A E) * (↑u⁻¹ : AdjointableEnd A E)) x = x
      rw [Units.mul_inv]; rfl
    rw [hmul]
    change ⟪(↑u⁻¹ : AdjointableEnd A E) x, x⟫_A = ⟪x, (↑u⁻¹ : AdjointableEnd A E) x⟫_A
    rw [(↑u⁻¹ : AdjointableEnd A E).inner_map_left,
      ← _root_.CStarModule.AdjointableMap.star_apply, huinv_sa.star_eq]
  refine ⟨inv_pos.mpr hAB.upper_pos, inv_anti₀ hAB.lower_pos hAB.lower_le_upper,
    fun x ↦ hAB.pointwiseSummable ((↑u⁻¹ : AdjointableEnd A E) x), fun x ↦ ?_⟩
  rw [hdual_eq x]
  have hlo := AdjointableEnd.spectralLE_iff_forall_inner_le.mp hinv_lower x
  have hhi := AdjointableEnd.spectralLE_iff_forall_inner_le.mp hinv_upper x
  have hvB_eq : (↑vB⁻¹ : AdjointableEnd A E) x = B₀⁻¹ • x := by
    change (algebraMap ℝ (AdjointableEnd A E) B₀⁻¹) x = B₀⁻¹ • x
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
      _root_.CStarModule.AdjointableMap.smul_apply',
      _root_.CStarModule.AdjointableMap.one_apply, Complex.coe_smul]
  have hvA_eq : (↑vA⁻¹ : AdjointableEnd A E) x = A₀⁻¹ • x := by
    change (algebraMap ℝ (AdjointableEnd A E) A₀⁻¹) x = A₀⁻¹ • x
    rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
      _root_.CStarModule.AdjointableMap.smul_apply',
      _root_.CStarModule.AdjointableMap.one_apply, Complex.coe_smul]
  rw [hvB_eq, inner_smul_right_real] at hlo
  rw [hvA_eq, inner_smul_right_real] at hhi
  exact ⟨hlo, hhi⟩

/-- The canonical dual `dualGFrame hΨ` of a `g`-frame `Ψ` is a `g`-frame. -/
theorem dualGFrame_isGFrame {Ψ : ∀ i : ι, AdjointableMap A E (K i)} (hΨ : IsGFrame A Ψ) :
    IsGFrame A (dualGFrame hΨ) := by
  rcases hΨ with ⟨A₀, B₀, hAB⟩
  exact (dualGFrame_isGFrameBounds hAB).isGFrame

/-- Unconditional left reconstruction `HasSum (fun i ↦ (Ψ i).symm (dualGFrame hΨ i x)) x` for
any `g`-frame `Ψ`. -/
theorem hasSum_reconstruction_left {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGFrame A Ψ) (x : E) :
    HasSum (fun i ↦ (Ψ i).symm (dualGFrame hΨ i x)) x := by
  let hsp := (isGFrame_iff_frameOp_isStrictlyPositive hΨ.isGBesselFamily).mp hΨ
  let u : (AdjointableEnd A E)ˣ := hsp.isUnit.unit
  have hu_eq : (u : AdjointableEnd A E) = frameOp A hΨ.isGBesselFamily := hsp.isUnit.unit_spec
  have hsum := hasSum_frameOp hΨ.isGBesselFamily ((↑u⁻¹ : AdjointableEnd A E) x)
  have hmul : frameOp A hΨ.isGBesselFamily ((↑u⁻¹ : AdjointableEnd A E) x) = x := by
    rw [← hu_eq]
    change ((u : AdjointableEnd A E) * (↑u⁻¹ : AdjointableEnd A E)) x = x
    rw [Units.mul_inv]; rfl
  rwa [hmul] at hsum

/-- Unconditional right reconstruction `HasSum (fun i ↦ (dualGFrame hΨ i).symm (Ψ i x)) x` for
any `g`-frame `Ψ`. -/
theorem hasSum_reconstruction_right {Ψ : ∀ i : ι, AdjointableMap A E (K i)}
    (hΨ : IsGFrame A Ψ) (x : E) :
    HasSum (fun i ↦ (dualGFrame hΨ i).symm (Ψ i x)) x := by
  let _ : PartialOrder (AdjointableEnd A E) := CStarAlgebra.spectralOrder (AdjointableEnd A E)
  have _ : StarOrderedRing (AdjointableEnd A E) :=
    CStarAlgebra.spectralOrderedRing (AdjointableEnd A E)
  let hsp := (isGFrame_iff_frameOp_isStrictlyPositive hΨ.isGBesselFamily).mp hΨ
  let u : (AdjointableEnd A E)ˣ := hsp.isUnit.unit
  have hu_eq : (u : AdjointableEnd A E) = frameOp A hΨ.isGBesselFamily := hsp.isUnit.unit_spec
  have hS_pos : (0 : AdjointableEnd A E) ≤ frameOp A hΨ.isGBesselFamily :=
    AdjointableEnd.isPositive_iff_spectralNonneg.mp (frameOp_isPositive hΨ.isGBesselFamily)
  have huinv_sa : IsSelfAdjoint (↑u⁻¹ : AdjointableEnd A E) :=
    .of_nonneg (CFC.inv_nonneg_of_nonneg u (hu_eq ▸ hS_pos))
  have hsum : HasSum (fun i ↦ (↑u⁻¹ : AdjointableEnd A E) ((Ψ i).symm (Ψ i x)))
      ((↑u⁻¹ : AdjointableEnd A E) (frameOp A hΨ.isGBesselFamily x)) :=
    (hasSum_frameOp hΨ.isGBesselFamily x).map
      (↑u⁻¹ : AdjointableEnd A E).toContinuousLinearMap
      (↑u⁻¹ : AdjointableEnd A E).toContinuousLinearMap.continuous
  have hpt : (fun i ↦ (↑u⁻¹ : AdjointableEnd A E) ((Ψ i).symm (Ψ i x))) =
      fun i ↦ (dualGFrame hΨ i).symm (Ψ i x) := by
    ext i
    have hsymm : (dualGFrame hΨ i).symm = (↑u⁻¹ : AdjointableEnd A E).comp (Ψ i).symm := by
      dsimp [dualGFrame]
      rw [_root_.CStarModule.AdjointableMap.symm_comp]
      change (star (↑u⁻¹ : AdjointableEnd A E)).comp (Ψ i).symm =
        (↑u⁻¹ : AdjointableEnd A E).comp (Ψ i).symm
      rw [huinv_sa.star_eq]
    rw [hsymm, _root_.CStarModule.AdjointableMap.comp_apply]
  have hmul : (↑u⁻¹ : AdjointableEnd A E) (frameOp A hΨ.isGBesselFamily x) = x := by
    rw [← hu_eq]
    change ((↑u⁻¹ : AdjointableEnd A E) * (u : AdjointableEnd A E)) x = x
    rw [Units.inv_mul]; rfl
  rwa [hpt, hmul] at hsum

end FrameOperators
end PaperLib.CStarModule
