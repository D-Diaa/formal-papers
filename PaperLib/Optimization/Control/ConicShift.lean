/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.Representation
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Reindex

import PaperLib.Optimization.IntegerProgramming.Basic
import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Hilbert Sequence Shifts, Positive Sequence Cones, and Conic Alternatives

This module develops Hilbert-space bilateral shift operators, bounded Laurent matrix operators,
positive sequence cones, conic Farkas alternatives, and finite-dimensional matrix Farkas
duality on $\ell^2(\mathbb{Z}; \mathbb{R}^\iota)$:

1. **Hilbert sequence space, bilateral shifts, and Laurent matrix operators**: `L2Seq`,
   `inner_l2Seq_eq_tsum`, `summable_inner_l2Seq`, the unitary bilateral shift `l2Shift`,
   coordinate maps `coordLift` and `coordEmbed`, scalar Laurent operators `laurentScalarCLM`,
   and bounded Laurent matrix operators `laurentMatrixCLM` with adjoints via `laurentAdjointMat`.
2. **Positive sequence cone**: `nonnegSeqCone`, proving salience (`isSalient_nonnegSeqCone`),
   self-duality (`isSelfDual_nonnegSeqCone`), and empty topological interior when `ι` is nonempty
   (`not_isSolid_nonnegSeqCone`).
3. **Closed-sum Hilbert conic Farkas and finite-matrix Farkas**: unconditional necessity
   (`conic_farkas_necessity`), closure characterization (`conic_farkas_closure_iff`), closed-sum
   equivalence (`conic_farkas_of_isClosed_add`), $\ell^2$ Laurent specializations
   (`l2_farkas_necessity`, `l2_farkas_of_isClosed`), and finite-matrix Farkas equivalence
   (`finiteMatrix_farkas_iff`).
4. **Nontrivial separation witnesses**: empty interior on `L2Seq (Fin 1)`, closed-sum $\ell^2$
   conic Farkas separation on `L2Seq (Fin 2)`, and finite-matrix Farkas separation on `Fin 2 → ℝ`.

## Main declarations

- `PaperLib.BehavioralControl.L2Seq`, `PaperLib.BehavioralControl.inner_l2Seq_eq_tsum`,
  `PaperLib.BehavioralControl.summable_inner_l2Seq`, `PaperLib.BehavioralControl.l2Shift`,
  `PaperLib.BehavioralControl.adjoint_l2Shift`, `PaperLib.BehavioralControl.coordLift`,
  `PaperLib.BehavioralControl.coordEmbed`, `PaperLib.BehavioralControl.realL2ShiftUnit`,
  `PaperLib.BehavioralControl.laurentScalarCLM`,
  `PaperLib.BehavioralControl.adjoint_laurentScalarCLM`,
  `PaperLib.BehavioralControl.laurentMatrixCLM`,
  `PaperLib.BehavioralControl.adjoint_laurentMatrixCLM`,
  `PaperLib.BehavioralControl.laurentMatrixCLM_apply_eq_zero_of_vanish_window`,
  `PaperLib.BehavioralControl.exists_laurentMatrix_stencil_radius`.
- `PaperLib.BehavioralControl.nonnegSeqCone`,
  `PaperLib.BehavioralControl.isSalient_nonnegSeqCone`,
  `PaperLib.BehavioralControl.isSelfDual_nonnegSeqCone`,
  `PaperLib.BehavioralControl.not_isSolid_nonnegSeqCone`.
- `PaperLib.BehavioralControl.conic_farkas_necessity`,
  `PaperLib.BehavioralControl.conic_farkas_closure_iff`,
  `PaperLib.BehavioralControl.conic_farkas_of_isClosed_add`,
  `PaperLib.BehavioralControl.l2_farkas_necessity`,
  `PaperLib.BehavioralControl.l2_farkas_of_isClosed`,
  `PaperLib.BehavioralControl.finiteMatrix_farkas_iff`,
- `PaperLib.BehavioralControl.not_isSolid_nonnegSeqCone_fin1`,
  `PaperLib.BehavioralControl.exists_nontrivial_l2_farkas_separation`,
  `PaperLib.BehavioralControl.exists_nontrivial_finiteMatrix_farkas_separation`.
-/

public section

open scoped ENNReal InnerProductSpace BigOperators LaurentPolynomial Pointwise

namespace PaperLib.BehavioralControl

/-! ### Hilbert Sequence Space, Bilateral Shift, and Coordinate Maps -/

section L2SeqAndShift

/-- The real Hilbert sequence space $\ell^2(\mathbb{Z}; \mathbb{R}^\iota)$ with Euclidean fibers. -/
noncomputable abbrev L2Seq (ι : Type*) [Fintype ι] := lp (fun _ : ℤ ↦ EuclideanSpace ℝ ι) 2

/-- Summability of the pointwise inner products of two sequences in `L2Seq ι`. -/
theorem summable_inner_l2Seq {ι : Type*} [Fintype ι] (x y : L2Seq ι) :
    Summable fun t : ℤ ↦ ⟪x t, y t⟫_ℝ :=
  lp.summable_inner x y

/-- Inner product identity on `L2Seq ι` as the unconditional sum of pointwise Euclidean inner
products over `ℤ`. -/
theorem inner_l2Seq_eq_tsum {ι : Type*} [Fintype ι] (x y : L2Seq ι) :
    ⟪x, y⟫_ℝ = ∑' t : ℤ, ⟪x t, y t⟫_ℝ :=
  lp.inner_eq_tsum x y

/-- Shifting a square-summable `ℤ`-indexed sequence preserves `Memℓp · 2`. -/
lemma memℓp_shift_general {E : Type*} [NormedAddCommGroup E]
    (x : lp (fun _ : ℤ ↦ E) 2) (k : ℤ) : Memℓp (fun t : ℤ ↦ x (t + k)) 2 := by
  have h := (lp.memℓp x).indicator_comp (s := Set.univ) (g := fun t : ℤ ↦ t + k)
    fun _ _ _ _ h ↦ add_right_cancel h
  rwa [Set.indicator_univ] at h

/-- The unitary bilateral shift operator on `L2Seq ι` acting by `(l2Shift k x) t = x (t + k)`,
with inverse `t ↦ x (t - k)`. -/
noncomputable def l2Shift {ι : Type*} [Fintype ι] (k : ℤ) : L2Seq ι ≃ₗᵢ[ℝ] L2Seq ι :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun x ↦ ⟨fun t ↦ x (t + k), memℓp_shift_general x k⟩
      invFun := fun x ↦ ⟨fun t ↦ x (t - k), by
        change Memℓp (fun t : ℤ ↦ x (t - k)) 2
        simpa only [sub_eq_add_neg] using memℓp_shift_general x (-k)⟩
      left_inv := fun x ↦ by ext t; simp
      right_inv := fun x ↦ by ext t; simp
      map_add' := fun x y ↦ by ext t; rfl
      map_smul' := fun c x ↦ by ext t; rfl }
    (fun x ↦ lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
      (g := fun t : ℤ ↦ t + k) (fun _ _ _ _ h ↦ add_right_cancel h) fun t ↦ by simp)
    (fun x ↦ lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
      (g := fun t : ℤ ↦ t - k) (fun _ _ _ _ h ↦ sub_left_inj.mp h) fun t ↦ by simp)

/-- Definitional equality for the underlying sequence of `l2Shift`. -/
lemma l2Shift_def {ι : Type*} [Fintype ι] (k : ℤ) (x : L2Seq ι) :
    (l2Shift k x : ℤ → EuclideanSpace ℝ ι) = fun t ↦ x (t + k) := by rfl

/-- Evaluation of `l2Shift k x` at time `t : ℤ`. -/
@[simp, grind =] lemma l2Shift_apply {ι : Type*} [Fintype ι] (k : ℤ) (x : L2Seq ι) (t : ℤ) :
    l2Shift k x t = x (t + k) := by rfl

/-- Evaluation of `(l2Shift k).symm x` at time `t : ℤ`. -/
@[simp, grind =] lemma l2Shift_symm_apply {ι : Type*} [Fintype ι] (k : ℤ) (x : L2Seq ι) (t : ℤ) :
    (l2Shift k).symm x t = x (t - k) := by rfl

/-- Shifting by `0` is the identity linear isometry equivalence. -/
@[simp] theorem l2Shift_zero {ι : Type*} [Fintype ι] :
    l2Shift (ι := ι) 0 = LinearIsometryEquiv.refl ℝ (L2Seq ι) := by
  ext x t; simp

/-- Additive composition law `l2Shift (k + l) x = l2Shift k (l2Shift l x)`. -/
theorem l2Shift_add {ι : Type*} [Fintype ι] (k l : ℤ) (x : L2Seq ι) :
    l2Shift (k + l) x = l2Shift k (l2Shift l x) := by
  ext t; simp [add_assoc]

/-- Action of `l2Shift k` on a single-time impulse `lp.single 2 t v`. -/
theorem l2Shift_single {ι : Type*} [Fintype ι] (k t : ℤ) (v : EuclideanSpace ℝ ι) :
    l2Shift k (lp.single 2 t v) = lp.single 2 (t - k) v := by
  ext s i
  rw [l2Shift_apply]
  by_cases h : s = t - k
  · subst h; simp
  · have h' : s + k ≠ t := fun hsk ↦ h (eq_sub_of_add_eq hsk)
    simp [lp.single_apply, h, h']

/-- The Hilbert-space adjoint of `l2Shift k` is `l2Shift (-k)`. -/
@[simp] theorem adjoint_l2Shift {ι : Type*} [Fintype ι] (k : ℤ) :
    ContinuousLinearMap.adjoint (l2Shift (ι := ι) k).toLinearIsometry.toContinuousLinearMap =
      (l2Shift (-k)).toLinearIsometry.toContinuousLinearMap := by
  have hsymm : (l2Shift (ι := ι) k).symm = l2Shift (-k) := by
    ext x t; simp [sub_eq_add_neg]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp only [LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [← hsymm, ← real_inner_comm ((l2Shift k).symm x) y,
    ← (l2Shift k).inner_map_eq_flip y x, real_inner_comm]

/-- Extracting a single fiber coordinate from `x : L2Seq ι` preserves `Memℓp · 2`. -/
lemma memℓp_coordLift {ι : Type*} [Fintype ι] (j : ι) (x : L2Seq ι) :
    Memℓp (fun t : ℤ ↦ (x t).ofLp j) 2 := by
  refine memℓp_gen' (C := ∑' t : ℤ, ‖x t‖ ^ (2 : ℝ≥0∞).toReal) fun s ↦ ?_
  calc ∑ t ∈ s, ‖(x t).ofLp j‖ ^ (2 : ℝ≥0∞).toReal
      ≤ ∑ t ∈ s, ‖x t‖ ^ (2 : ℝ≥0∞).toReal := Finset.sum_le_sum fun t _ ↦
        Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le (x t) j) (by norm_num)
    _ ≤ ∑' t : ℤ, ‖x t‖ ^ (2 : ℝ≥0∞).toReal :=
        ((lp.memℓp x).summable (by norm_num)).sum_le_tsum s fun t _ ↦ by positivity

/-- Coordinate extraction `coordLift j : L2Seq ι →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2` mapping `x` to its
`j`-th scalar coordinate sequence `t ↦ (x t).ofLp j`. -/
noncomputable def coordLift {ι : Type*} [Fintype ι] (j : ι) :
    L2Seq ι →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun t ↦ (x t).ofLp j, memℓp_coordLift j x⟩
      map_add' := fun x y ↦ by ext t; rfl
      map_smul' := fun c x ↦ by ext t; rfl }
    1
    (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_forall_sum_le (by norm_num) (lp.norm_nonneg' x) fun s ↦ ?_
      calc ∑ t ∈ s, ‖(x t).ofLp j‖ ^ (2 : ℝ≥0∞).toReal
          ≤ ∑ t ∈ s, ‖x t‖ ^ (2 : ℝ≥0∞).toReal := Finset.sum_le_sum fun t _ ↦
            Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le (x t) j) (by norm_num)
        _ ≤ ‖x‖ ^ (2 : ℝ≥0∞).toReal := lp.sum_rpow_le_norm_rpow (by norm_num) x s)

/-- Definitional equality for the underlying scalar sequence of `coordLift`. -/
lemma coordLift_def {ι : Type*} [Fintype ι] (j : ι) (x : L2Seq ι) :
    (coordLift j x : ℤ → ℝ) = fun t ↦ (x t).ofLp j := by rfl

/-- Evaluation of `coordLift j x` at time `t : ℤ`. -/
@[simp, grind =] lemma coordLift_apply {ι : Type*} [Fintype ι] (j : ι) (x : L2Seq ι) (t : ℤ) :
    coordLift j x t = (x t).ofLp j := by rfl

/-- Coordinate embedding `coordEmbed i : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] L2Seq ι` placing a scalar
sequence into the `i`-th fiber coordinate, defined as the Hilbert adjoint of `coordLift i`. -/
noncomputable def coordEmbed {ι : Type*} [Fintype ι] (i : ι) :
    lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] L2Seq ι :=
  (coordLift i).adjoint

/-- Definitional equality for `coordEmbed` as the adjoint of `coordLift`. -/
lemma coordEmbed_def {ι : Type*} [Fintype ι] (i : ι) :
    coordEmbed i = (coordLift i).adjoint := by rfl

/-- The Hilbert-space adjoint of `coordLift j` is `coordEmbed j`. -/
@[simp] theorem adjoint_coordLift {ι : Type*} [Fintype ι] (j : ι) :
    (coordLift j).adjoint = coordEmbed j := by rfl

/-- The Hilbert-space adjoint of `coordEmbed i` is `coordLift i`. -/
@[simp] theorem adjoint_coordEmbed {ι : Type*} [Fintype ι] (i : ι) :
    (coordEmbed i).adjoint = coordLift i := by
  rw [coordEmbed_def]
  exact ContinuousLinearMap.adjoint_adjoint (coordLift i)

/-- Evaluation of `coordEmbed i y` at time `t : ℤ`. -/
@[simp, grind =] theorem coordEmbed_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    coordEmbed i y t = EuclideanSpace.single i (y t) := by
  refine ext_inner_left ℝ fun v ↦ ?_
  have h1 : ⟪v, coordEmbed i y t⟫_ℝ = ⟪lp.single 2 t v, coordEmbed i y⟫_ℝ :=
    (lp.inner_single_left t v (coordEmbed i y)).symm
  rw [h1, coordEmbed_def, ContinuousLinearMap.adjoint_inner_right]
  have h2 : coordLift i (lp.single 2 t v) = lp.single 2 t (v.ofLp i) := by
    ext s
    by_cases hst : s = t
    · subst hst; simp
    · simp [lp.single_apply, hst]
  rw [h2, lp.inner_single_left, EuclideanSpace.inner_single_right]
  simp [RCLike.inner_apply]

/-- Reading the `i`-th coordinate of `coordEmbed i y t` recovers `y t`. -/
@[simp] theorem coordEmbed_apply_ofLp_self {ι : Type*} [Fintype ι]
    (i : ι) (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    (coordEmbed i y t).ofLp i = y t := by
  classical
  simp [coordEmbed_apply]

/-- Reading a distinct coordinate `j ≠ i` of `coordEmbed i y t` yields `0`. -/
theorem coordEmbed_apply_ofLp_ne {ι : Type*} [Fintype ι] {i j : ι} (h : j ≠ i)
    (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    (coordEmbed i y t).ofLp j = 0 := by
  classical
  simp [coordEmbed_apply, h]

/-- Composing `coordLift i` with `coordEmbed i` gives the identity on `lp (fun _ : ℤ ↦ ℝ) 2`. -/
@[simp] theorem coordLift_comp_coordEmbed_self {ι : Type*} [Fintype ι] (i : ι) :
    (coordLift i).comp (coordEmbed i) = ContinuousLinearMap.id ℝ (lp (fun _ : ℤ ↦ ℝ) 2) := by
  ext y t; simp

/-- Composing `coordLift i` with `coordEmbed j` vanishes whenever `i ≠ j`. -/
theorem coordLift_comp_coordEmbed_ne {ι : Type*} [Fintype ι] {i j : ι} (h : i ≠ j) :
    (coordLift i).comp (coordEmbed j) = 0 := by
  ext y t; simp [coordEmbed_apply_ofLp_ne h]

end L2SeqAndShift

/-! ### Scalar and Matrix Laurent Continuous Linear Operators -/

section LaurentCLM

/-- The unitary bilateral left-shift on `lp (fun _ : ℤ ↦ ℝ) 2` packaged as a unit of the operator
algebra `lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2`. -/
noncomputable def realL2ShiftUnit :
    (lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2)ˣ :=
  let e : lp (fun _ : ℤ ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
    LinearIsometryEquiv.ofBounds
      { toFun := fun y ↦ ⟨fun t ↦ y (t + 1), memℓp_shift_general y 1⟩
        invFun := fun y ↦ ⟨fun t ↦ y (t - 1), by
          change Memℓp (fun t : ℤ ↦ y (t - 1)) 2
          simpa only [sub_eq_add_neg] using memℓp_shift_general y (-1)⟩
        left_inv := fun y ↦ by ext t; simp
        right_inv := fun y ↦ by ext t; simp
        map_add' := fun y z ↦ by ext t; rfl
        map_smul' := fun c y ↦ by ext t; rfl }
      (fun y ↦ lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := fun t : ℤ ↦ t + 1) (fun _ _ _ _ h ↦ add_right_cancel h) fun t ↦ by simp)
      (fun y ↦ lp.norm_le_of_forall_eq_indicator_comp (s := Set.univ)
        (g := fun t : ℤ ↦ t - 1) (fun _ _ _ _ h ↦ sub_left_inj.mp h) fun t ↦ by simp)
  { val := e.toLinearIsometry.toContinuousLinearMap
    inv := e.symm.toLinearIsometry.toContinuousLinearMap
    val_inv := by ext y t; exact congrArg y (add_sub_cancel_right t 1)
    inv_val := by ext y t; exact congrArg y (sub_add_cancel t 1) }

private lemma realL2ShiftUnit_val_apply (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    ((realL2ShiftUnit : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) y) t = y (t + 1) := rfl

private lemma realL2ShiftUnit_inv_apply (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    (((realL2ShiftUnit⁻¹ : _) : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) y) t =
      y (t - 1) := rfl

private lemma realL2ShiftUnit_zpow_apply (k : ℤ) (y : lp (fun _ : ℤ ↦ ℝ) 2) (t : ℤ) :
    (((realL2ShiftUnit ^ k : _) : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) y) t =
      y (t + k) := by
  induction k using Int.induction_on generalizing y t with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      ih (realL2ShiftUnit.val y) t, realL2ShiftUnit_val_apply]
    exact congrArg y (by ring)
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Units.val_mul, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ih (realL2ShiftUnit⁻¹.val y) t, realL2ShiftUnit_inv_apply]
    exact congrArg y (by ring)

private lemma adjoint_realL2ShiftUnit_zpow (k : ℤ) :
    ContinuousLinearMap.adjoint
        ((realL2ShiftUnit ^ k : _) : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) =
      ((realL2ShiftUnit ^ (-k) : _) : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp_rw [realL2ShiftUnit_zpow_apply]
  refine ((Equiv.addRight k).tsum_eq fun s ↦ ⟪x (s + -k), y s⟫_ℝ).symm.trans ?_
  exact tsum_congr fun t ↦ by simp

/-- Scalar Laurent polynomial shift operator on `lp (fun _ : ℤ ↦ ℝ) 2`, defined via
`TauCeti.laurentEval realL2ShiftUnit`. -/
noncomputable def laurentScalarCLM (p : ℝ[T;T⁻¹]) :
    lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2 :=
  TauCeti.laurentEval realL2ShiftUnit p

/-- Definitional equality for `laurentScalarCLM`. -/
lemma laurentScalarCLM_def (p : ℝ[T;T⁻¹]) :
    laurentScalarCLM p = TauCeti.laurentEval realL2ShiftUnit p := by rfl

/-- Constant Laurent polynomials act by scalar multiplication. -/
@[simp] theorem laurentScalarCLM_C (c : ℝ) :
    laurentScalarCLM (LaurentPolynomial.C c) =
      c • ContinuousLinearMap.id ℝ (lp (fun _ : ℤ ↦ ℝ) 2) := by
  rw [laurentScalarCLM_def, AlgHom.apply_laurentPolynomial_C]; rfl

/-- Laurent monomials `T k` act by the `k`-fold bilateral shift. -/
@[simp] theorem laurentScalarCLM_T (k : ℤ) :
    laurentScalarCLM (LaurentPolynomial.T k) =
      ((realL2ShiftUnit ^ k : _) : lp (fun _ : ℤ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℤ ↦ ℝ) 2) := by
  rw [laurentScalarCLM_def, TauCeti.laurentEval_T]

/-- `laurentScalarCLM` sends `0` to the zero operator. -/
@[simp] theorem laurentScalarCLM_zero : laurentScalarCLM 0 = 0 := by
  rw [laurentScalarCLM_def]
  exact map_zero (TauCeti.laurentEval realL2ShiftUnit)

/-- `laurentScalarCLM` sends `1` to the identity operator. -/
@[simp] theorem laurentScalarCLM_one :
    laurentScalarCLM 1 = ContinuousLinearMap.id ℝ (lp (fun _ : ℤ ↦ ℝ) 2) := by
  rw [laurentScalarCLM_def]
  exact map_one (TauCeti.laurentEval realL2ShiftUnit)

/-- Additivity of `laurentScalarCLM`. -/
theorem laurentScalarCLM_add (p q : ℝ[T;T⁻¹]) :
    laurentScalarCLM (p + q) = laurentScalarCLM p + laurentScalarCLM q := by
  simp only [laurentScalarCLM_def]
  exact map_add (TauCeti.laurentEval realL2ShiftUnit) p q

/-- Subtraction law for `laurentScalarCLM`. -/
theorem laurentScalarCLM_sub (p q : ℝ[T;T⁻¹]) :
    laurentScalarCLM (p - q) = laurentScalarCLM p - laurentScalarCLM q := by
  simp only [laurentScalarCLM_def]
  exact map_sub (TauCeti.laurentEval realL2ShiftUnit) p q

/-- Scalar homogeneity of `laurentScalarCLM`. -/
theorem laurentScalarCLM_smul (c : ℝ) (p : ℝ[T;T⁻¹]) :
    laurentScalarCLM (c • p) = c • laurentScalarCLM p := by
  simp only [laurentScalarCLM_def]
  exact map_smul (TauCeti.laurentEval realL2ShiftUnit) c p

/-- Multiplicativity of `laurentScalarCLM`: polynomial product corresponds to operator
composition. -/
theorem laurentScalarCLM_mul (p q : ℝ[T;T⁻¹]) :
    laurentScalarCLM (p * q) = (laurentScalarCLM p).comp (laurentScalarCLM q) := by
  simp only [laurentScalarCLM_def]
  exact map_mul (TauCeti.laurentEval realL2ShiftUnit) p q

/-- Pointwise evaluation formula for `laurentScalarCLM p y` at time `t : ℤ`. -/
@[simp, grind =] theorem laurentScalarCLM_apply (p : ℝ[T;T⁻¹]) (y : lp (fun _ : ℤ ↦ ℝ) 2)
    (t : ℤ) :
    laurentScalarCLM p y t = p.coeff.sum fun k c ↦ c * y (t + k) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [laurentScalarCLM_add, add_apply, lp.coeFn_add, Pi.add_apply, hp, hq]
    symm; rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  | C_mul_T k a =>
    rw [laurentScalarCLM_mul, ContinuousLinearMap.comp_apply, laurentScalarCLM_C,
      laurentScalarCLM_T, smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, realL2ShiftUnit_zpow_apply,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change a * y (t + k) = (AddMonoidAlgebra.single k a).coeff.sum fun k' c ↦ c * y (t + k')
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]

/-- The Hilbert-space adjoint of `laurentScalarCLM p` is `laurentScalarCLM (invert p)`. -/
@[simp] theorem adjoint_laurentScalarCLM (p : ℝ[T;T⁻¹]) :
    (laurentScalarCLM p).adjoint = laurentScalarCLM (LaurentPolynomial.invert p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [laurentScalarCLM_add, map_add, map_add, laurentScalarCLM_add, hp, hq]
  | C_mul_T k a =>
    rw [laurentScalarCLM_mul, laurentScalarCLM_C, laurentScalarCLM_T,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, map_smul,
      adjoint_realL2ShiftUnit_zpow, map_mul, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T, laurentScalarCLM_mul, laurentScalarCLM_C,
      laurentScalarCLM_T, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]

/-- Bounded Laurent matrix operator `laurentMatrixCLM H : L2Seq ι →L[ℝ] L2Seq κ` acting by
coordinatewise Laurent shifts summed over input channels. -/
noncomputable def laurentMatrixCLM {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) : L2Seq ι →L[ℝ] L2Seq κ :=
  ∑ i : κ, ∑ j : ι, (coordEmbed i).comp ((laurentScalarCLM (H i j)).comp (coordLift j))

/-- Definitional equality for `laurentMatrixCLM`. -/
lemma laurentMatrixCLM_def {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) :
    laurentMatrixCLM H =
      ∑ i : κ, ∑ j : ι,
        (coordEmbed i).comp ((laurentScalarCLM (H i j)).comp (coordLift j)) := by rfl

/-- Coordinate evaluation of `laurentMatrixCLM H x` at time `t : ℤ` and output channel `i : κ`. -/
@[simp, grind =] theorem laurentMatrixCLM_apply_ofLp {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) (x : L2Seq ι) (t : ℤ) (i : κ) :
    (laurentMatrixCLM H x t).ofLp i =
      ∑ j : ι, (H i j).coeff.sum fun k c ↦ c * (x (t + k)).ofLp j := by
  classical
  rw [laurentMatrixCLM_def, sum_apply, lp.coeFn_sum, Finset.sum_apply, WithLp.ofLp_sum,
    Finset.sum_apply]
  have hterm : ∀ i' : κ,
      ((∑ j : ι, (coordEmbed i').comp ((laurentScalarCLM (H i' j)).comp (coordLift j))) x t).ofLp
        i = if i' = i then ∑ j : ι, (H i j).coeff.sum fun k c ↦ c * (x (t + k)).ofLp j else 0 :=
    fun i' ↦ by
      rw [sum_apply, lp.coeFn_sum, Finset.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hi : i' = i
      · subst hi; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [laurentScalarCLM_apply]
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ ↦ coordEmbed_apply_ofLp_ne (Ne.symm hi) _ t
  simp_rw [hterm]
  simp

/-- `laurentMatrixCLM` sends the zero matrix to the zero operator. -/
@[simp] theorem laurentMatrixCLM_zero {κ ι : Type*} [Fintype κ] [Fintype ι] :
    laurentMatrixCLM (0 : Matrix κ ι ℝ[T;T⁻¹]) = 0 := by
  ext x t i; simp

/-- `laurentMatrixCLM` sends the identity matrix to the identity operator. -/
@[simp] theorem laurentMatrixCLM_one {ι : Type*} [DecidableEq ι] [Fintype ι] :
    laurentMatrixCLM (1 : Matrix ι ι ℝ[T;T⁻¹]) = ContinuousLinearMap.id ℝ (L2Seq ι) := by
  ext x t i
  rw [laurentMatrixCLM_apply_ofLp]
  simp only [ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply_eq, ← LaurentPolynomial.T_zero]
    change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℝ)).coeff.sum (fun k c ↦ c * (x (t + k)).ofLp i) =
      (x t).ofLp i
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
    simp
  · intro j _ hji; rw [Matrix.one_apply_ne hji.symm]; simp
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Additivity of `laurentMatrixCLM`. -/
theorem laurentMatrixCLM_add {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A B : Matrix κ ι ℝ[T;T⁻¹]) :
    laurentMatrixCLM (A + B) = laurentMatrixCLM A + laurentMatrixCLM B := by
  rw [laurentMatrixCLM_def, laurentMatrixCLM_def, laurentMatrixCLM_def]
  simp_rw [Matrix.add_apply, laurentScalarCLM_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add, Finset.sum_add_distrib]

/-- Subtraction law for `laurentMatrixCLM`. -/
theorem laurentMatrixCLM_sub {κ ι : Type*} [Fintype κ] [Fintype ι]
    (A B : Matrix κ ι ℝ[T;T⁻¹]) :
    laurentMatrixCLM (A - B) = laurentMatrixCLM A - laurentMatrixCLM B := by
  rw [laurentMatrixCLM_def, laurentMatrixCLM_def, laurentMatrixCLM_def]
  simp_rw [Matrix.sub_apply, laurentScalarCLM_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `laurentMatrixCLM`. -/
theorem laurentMatrixCLM_smul {κ ι : Type*} [Fintype κ] [Fintype ι]
    (c : ℝ) (H : Matrix κ ι ℝ[T;T⁻¹]) :
    laurentMatrixCLM (c • H) = c • laurentMatrixCLM H := by
  rw [laurentMatrixCLM_def, laurentMatrixCLM_def]
  simp_rw [Matrix.smul_apply, laurentScalarCLM_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, ← Finset.smul_sum]

private lemma comp_sum_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : Type*} (s : Finset α) (f : F →L[ℝ] G) (g : α → E →L[ℝ] F) :
    f.comp (∑ a ∈ s, g a) = ∑ a ∈ s, f.comp (g a) := by
  ext x; simp [sum_apply]

private lemma sum_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : Type*} (s : Finset α) (f : α → F →L[ℝ] G) (g : E →L[ℝ] F) :
    (∑ a ∈ s, f a).comp g = ∑ a ∈ s, (f a).comp g := by
  ext x; simp [sum_apply]

/-- Multiplicativity of `laurentMatrixCLM`: matrix multiplication corresponds to composition. -/
theorem laurentMatrixCLM_mul {κ ι ν : Type*} [Fintype κ] [Fintype ι] [Fintype ν]
    (A : Matrix κ ι ℝ[T;T⁻¹]) (B : Matrix ι ν ℝ[T;T⁻¹]) :
    laurentMatrixCLM (A * B) = (laurentMatrixCLM A).comp (laurentMatrixCLM B) := by
  classical
  rw [laurentMatrixCLM_def, laurentMatrixCLM_def, laurentMatrixCLM_def, sum_comp_clm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_comp_clm]
  have hkill : ∀ (l l' : ι) (j : ν),
      ((coordEmbed i).comp ((laurentScalarCLM (A i l)).comp (coordLift l))).comp
        ((coordEmbed l').comp ((laurentScalarCLM (B l' j)).comp (coordLift j))) =
      if l' = l then
        (coordEmbed i).comp (((laurentScalarCLM (A i l)).comp (laurentScalarCLM (B l j))).comp
          (coordLift j))
      else 0 := fun l l' j ↦ by
    have hassoc :
        ((coordEmbed i).comp ((laurentScalarCLM (A i l)).comp (coordLift l))).comp
          ((coordEmbed l').comp ((laurentScalarCLM (B l' j)).comp (coordLift j))) =
        (coordEmbed i).comp ((laurentScalarCLM (A i l)).comp
          (((coordLift l).comp (coordEmbed l')).comp
            ((laurentScalarCLM (B l' j)).comp (coordLift j)))) := by
      ext x t k; rfl
    rw [hassoc]
    by_cases hl : l' = l
    · subst hl
      simp only [↓reduceIte, coordLift_comp_coordEmbed_self, ContinuousLinearMap.id_comp]
      ext x t k; rfl
    · simp only [hl, ↓reduceIte, coordLift_comp_coordEmbed_ne (Ne.symm hl),
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  calc ∑ j : ν, (coordEmbed i).comp ((laurentScalarCLM ((A * B) i j)).comp (coordLift j))
      = ∑ j : ν, ∑ l : ι, (coordEmbed i).comp
          (((laurentScalarCLM (A i l)).comp (laurentScalarCLM (B l j))).comp (coordLift j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul : laurentScalarCLM ((A * B) i j) =
            ∑ l : ι, (laurentScalarCLM (A i l)).comp (laurentScalarCLM (B l j)) := by
          rw [Matrix.mul_apply, laurentScalarCLM_def, map_sum]
          exact Finset.sum_congr rfl fun l _ ↦ laurentScalarCLM_mul (A i l) (B l j)
        rw [hmul, sum_comp_clm, comp_sum_clm]
    _ = ∑ l : ι, ∑ j : ν, (coordEmbed i).comp
          (((laurentScalarCLM (A i l)).comp (laurentScalarCLM (B l j))).comp (coordLift j)) :=
        Finset.sum_comm
    _ = ∑ l : ι, ((coordEmbed i).comp ((laurentScalarCLM (A i l)).comp (coordLift l))).comp
          (∑ l' : ι, ∑ j : ν,
            (coordEmbed l').comp ((laurentScalarCLM (B l' j)).comp (coordLift j))) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [comp_sum_clm]
        simp_rw [comp_sum_clm, hkill]
        rw [Finset.sum_comm]
        simp

/-- The Hilbert-space adjoint of `laurentMatrixCLM H` is
`laurentMatrixCLM (laurentAdjointMat H)`. -/
@[simp] theorem adjoint_laurentMatrixCLM {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) :
    (laurentMatrixCLM H).adjoint = laurentMatrixCLM (laurentAdjointMat H) := by
  rw [laurentMatrixCLM_def, laurentMatrixCLM_def, map_sum]
  simp_rw [map_sum, ContinuousLinearMap.adjoint_comp, adjoint_coordEmbed, adjoint_coordLift,
    adjoint_laurentScalarCLM, ContinuousLinearMap.comp_assoc, laurentAdjointMat_apply]
  rw [Finset.sum_comm]

/-- Support locality of `laurentMatrixCLM H`: if `x` vanishes at every stencil site `t + k` for
`k ∈ (H i j).coeff.support`, then `laurentMatrixCLM H x t = 0`. -/
theorem laurentMatrixCLM_apply_eq_zero_of_vanish_window {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) (x : L2Seq ι) (t : ℤ)
    (hx : ∀ (i : κ) (j : ι), ∀ k ∈ (H i j).coeff.support, x (t + k) = 0) :
    laurentMatrixCLM H x t = 0 := by
  ext i
  rw [laurentMatrixCLM_apply_ofLp]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [Finsupp.sum]
  exact Finset.sum_eq_zero fun k hk ↦ by rw [hx i j k hk]; simp

/-- Every finite Laurent polynomial matrix has a finite stencil radius `S : ℕ` bounding `k.natAbs`
over all exponents `k` in all entry supports. -/
theorem exists_laurentMatrix_stencil_radius {κ ι : Type*} [Finite κ] [Finite ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) :
    ∃ S : ℕ, ∀ (i : κ) (j : ι), ∀ k ∈ (H i j).coeff.support, k.natAbs ≤ S := by
  let _ := Fintype.ofFinite κ
  let _ := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup fun p : κ × ι ↦ (H p.1 p.2).coeff.support.sup Int.natAbs,
    fun i j k hk ↦ ?_⟩
  exact le_trans (Finset.le_sup (f := Int.natAbs) hk)
    (Finset.le_sup (f := fun p : κ × ι ↦ (H p.1 p.2).coeff.support.sup Int.natAbs)
      (Finset.mem_univ (i, j)))

end LaurentCLM

/-! ### Positive Sequence Cone in $\ell^2(\mathbb{Z}; \mathbb{R}^\iota)$ -/

section NonnegSeqCone

private lemma continuous_l2Seq_eval_ofLp {ι : Type*} [Fintype ι] (t : ℤ) (i : ι) :
    Continuous fun x : L2Seq ι ↦ (x t).ofLp i := by
  have hlip : LipschitzWith 1 (fun x : L2Seq ι ↦ x t) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      simpa using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x - y) t
  exact (PiLp.continuous_apply 2 _ i).comp hlip.continuous

/-- The nonnegative sequence cone `{x : L2Seq ι | ∀ t i, 0 ≤ (x t).ofLp i}` as a proper cone in
`L2Seq ι`. -/
noncomputable def nonnegSeqCone (ι : Type*) [Fintype ι] : ProperCone ℝ (L2Seq ι) where
  carrier := {x | ∀ t i, 0 ≤ (x t).ofLp i}
  add_mem' ha hb t i := add_nonneg (ha t i) (hb t i)
  zero_mem' _ _ := le_rfl
  smul_mem' c _ ha t i := mul_nonneg c.2 (ha t i)
  isClosed' := by
    rw [show {x : L2Seq ι | ∀ t i, 0 ≤ (x t).ofLp i} =
      ⋂ (t : ℤ) (i : ι), {x : L2Seq ι | 0 ≤ (x t).ofLp i} by ext x; simp]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun i ↦
      isClosed_Ici.preimage (continuous_l2Seq_eval_ofLp t i)

/-- Definitional carrier equality for `nonnegSeqCone`. -/
lemma nonnegSeqCone_def (ι : Type*) [Fintype ι] :
    (nonnegSeqCone ι : Set (L2Seq ι)) = {x | ∀ t i, 0 ≤ (x t).ofLp i} := by rfl

/-- Membership in `nonnegSeqCone ι` means every time-channel coordinate is nonnegative. -/
@[grind =] lemma mem_nonnegSeqCone_iff {ι : Type*} [Fintype ι] {x : L2Seq ι} :
    x ∈ nonnegSeqCone ι ↔ ∀ t i, 0 ≤ (x t).ofLp i := by rfl

/-- The positive sequence cone `nonnegSeqCone ι` is self-dual in `L2Seq ι`. -/
theorem isSelfDual_nonnegSeqCone (ι : Type*) [Fintype ι] : (nonnegSeqCone ι).IsSelfDual := by
  classical
  ext x
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_nonnegSeqCone_iff]
  refine ⟨fun h t i ↦ ?_, fun hx y hy ↦ ?_⟩
  · let e : L2Seq ι := lp.single 2 t (EuclideanSpace.single i (1 : ℝ))
    have he : e ∈ nonnegSeqCone ι := fun s j ↦ by
      by_cases hst : s = t
      · subst hst; simp only [e, lp.single_apply_self, PiLp.single_apply]; split_ifs <;> norm_num
      · simp [e, lp.single_apply, hst]
    simpa [e, lp.inner_single_left, EuclideanSpace.inner_single_left] using h he
  · change 0 ≤ ⟪y, x⟫_ℝ
    rw [inner_l2Seq_eq_tsum]
    refine tsum_nonneg fun t ↦ ?_
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx t i) (hy t i)

/-- The positive sequence cone `nonnegSeqCone ι` is salient. -/
theorem isSalient_nonnegSeqCone (ι : Type*) [Fintype ι] : (nonnegSeqCone ι).IsSalient :=
  (isSelfDual_nonnegSeqCone ι).isSalient

/-- Whenever `ι` is nonempty, `nonnegSeqCone ι` has empty topological interior (`¬ IsSolid`). -/
theorem not_isSolid_nonnegSeqCone (ι : Type*) [Fintype ι] [Nonempty ι] :
    ¬ (nonnegSeqCone ι).IsSolid := by
  classical
  rintro ⟨x, hx⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hsum : Summable fun t : ℤ ↦ ‖x t‖ ^ (2 : ℝ) := by
    simpa using (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ‖x (n : ℤ)‖ ^ (2 : ℝ)) Filter.atTop (nhds 0) :=
    hsum.tendsto_cofinite_zero.comp (Nat.cast_injective.tendsto_cofinite.mono_left
      Filter.atTop_le_cofinite)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (r / 2) ^ 2))).exists
  have hxn : ‖x (n : ℤ)‖ < r / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by simpa [Real.rpow_two] using hn)
  have hcoord : (x (n : ℤ)).ofLp i₀ < r / 2 := by
    have habs : |(x (n : ℤ)).ofLp i₀| ≤ ‖x (n : ℤ)‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x (n : ℤ)) i₀
    exact (le_abs_self _).trans_lt (habs.trans_lt hxn)
  let d : L2Seq ι := lp.single 2 (n : ℤ) (EuclideanSpace.single i₀ (r / 2))
  have hd_norm : ‖d‖ = r / 2 := by
    simp [d, lp.norm_single, Real.norm_of_nonneg (by linarith : 0 ≤ r / 2)]
  have hmem : x - d ∈ nonnegSeqCone ι := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hd_norm]; linarith)
  have hnonneg : 0 ≤ ((x - d) (n : ℤ)).ofLp i₀ := hmem (n : ℤ) i₀
  have hval : ((x - d) (n : ℤ)).ofLp i₀ = (x (n : ℤ)).ofLp i₀ - r / 2 := by simp [d]
  linarith

end NonnegSeqCone

/-! ### Closed-Sum Hilbert Conic Farkas and Finite-Horizon Toeplitz Farkas -/

section ConicFarkas

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Unconditional necessity in the Hilbert-space conic Farkas alternative: if `g - A w ∈ K`, then
`0 ≤ ⟪y, g⟫_ℝ` for every dual cone element `y ∈ ProperCone.innerDual K` with `A.adjoint y = 0`. -/
theorem conic_farkas_necessity (K : ProperCone ℝ F) (A : E →L[ℝ] F) (g : F)
    (h : ∃ w : E, g - A w ∈ K) :
    ∀ y : F, y ∈ ProperCone.innerDual (K : Set F) → A.adjoint y = 0 → 0 ≤ ⟪y, g⟫_ℝ := by
  rcases h with ⟨w, hw⟩
  intro y hy hAy
  have h0 : 0 ≤ ⟪g - A w, y⟫_ℝ := hy hw
  rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hAy, inner_zero_right, sub_zero,
    real_inner_comm] at h0
  exact h0

/-- Closure characterization in Hilbert-space conic Farkas: `g` lies in the closure of
`range A + K` if and only if `0 ≤ ⟪y, g⟫_ℝ` for every `y ∈ ProperCone.innerDual K` with
`A.adjoint y = 0`. -/
theorem conic_farkas_closure_iff (K : ProperCone ℝ F) (A : E →L[ℝ] F) (g : F) :
    g ∈ closure ((LinearMap.range A.toLinearMap : Set F) + (K : Set F)) ↔
      ∀ y : F, y ∈ ProperCone.innerDual (K : Set F) → A.adjoint y = 0 → 0 ≤ ⟪y, g⟫_ℝ := by
  let S : Set F := (LinearMap.range A.toLinearMap : Set F) + (K : Set F)
  have hS_conv : Convex ℝ S := (LinearMap.range A.toLinearMap).convex.add K.convex
  constructor
  · intro hg y hy hAy
    have hsub : S ⊆ {z : F | 0 ≤ ⟪y, z⟫_ℝ} := by
      rintro z ⟨_, ⟨w, rfl⟩, k, hk, rfl⟩
      change 0 ≤ ⟪y, A w + k⟫_ℝ
      rw [inner_add_right, ← ContinuousLinearMap.adjoint_inner_left, hAy, inner_zero_left,
        zero_add, real_inner_comm]
      exact hy hk
    have hclosed : IsClosed {z : F | 0 ≤ ⟪y, z⟫_ℝ} :=
      isClosed_le continuous_const ((continuous_const (y := y)).inner continuous_id)
    exact closure_minimal hsub hclosed hg
  · intro hdual
    by_contra hg
    obtain ⟨f, u, hfg, hfu⟩ :=
      geometric_hahn_banach_point_closed hS_conv.closure isClosed_closure hg
    let y : F := (InnerProductSpace.toDual ℝ F).symm f
    have hf_eq : ∀ z : F, f z = ⟪y, z⟫_ℝ := fun z ↦ by
      have h1 : (InnerProductSpace.toDual ℝ F) y z = f z := by simp [y]
      simpa [InnerProductSpace.toDual_apply_apply] using h1.symm
    have h0S : (0 : F) ∈ S := ⟨0, ⟨0, map_zero A⟩, 0, K.zero_mem, add_zero 0⟩
    have hu_neg : u < 0 := by
      have h0 := hfu 0 (subset_closure h0S)
      rwa [hf_eq, inner_zero_right] at h0
    have hy_mem : y ∈ ProperCone.innerDual (K : Set F) := by
      rw [ProperCone.mem_innerDual]
      intro k hk
      by_contra hneg
      have hlt : ⟪k, y⟫_ℝ < 0 := lt_of_not_ge hneg
      let t : ℝ := (|u| + 1) / (-⟪k, y⟫_ℝ)
      have ht_pos : 0 < t := div_pos (by positivity) (neg_pos.mpr hlt)
      have htkS : t • k ∈ S := ⟨0, ⟨0, map_zero A⟩, t • k, K.smul_mem hk ht_pos.le, zero_add _⟩
      have hsep := hfu (t • k) (subset_closure htkS)
      rw [hf_eq, inner_smul_right, real_inner_comm] at hsep
      have hval : t * ⟪k, y⟫_ℝ = -(|u| + 1) := by
        dsimp only [t]; field_simp [hlt.ne]
      rw [hval] at hsep
      linarith [neg_abs_le u]
    have hAy : A.adjoint y = 0 := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_zero_left]
      by_contra hne
      let t : ℝ := (u - 1) / ⟪A.adjoint y, w⟫_ℝ
      have hAwS : A (t • w) ∈ S := ⟨A (t • w), ⟨t • w, rfl⟩, 0, K.zero_mem, add_zero _⟩
      have hsep := hfu (A (t • w)) (subset_closure hAwS)
      rw [hf_eq, map_smul, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left] at hsep
      have hval : t * ⟪A.adjoint y, w⟫_ℝ = u - 1 := div_mul_cancel₀ (u - 1) hne
      linarith
    have hge := hdual y hy_mem hAy
    rw [hf_eq] at hfg
    linarith

/-- **Closed-sum Hilbert conic Farkas theorem**: when `range A + K` is closed, `∃ w, g - A w ∈ K`
holds if and only if `0 ≤ ⟪y, g⟫_ℝ` for every `y ∈ ProperCone.innerDual K` with
`A.adjoint y = 0`. -/
theorem conic_farkas_of_isClosed_add (K : ProperCone ℝ F) (A : E →L[ℝ] F) (g : F)
    (hclosed : IsClosed ((LinearMap.range A.toLinearMap : Set F) + (K : Set F))) :
    (∃ w : E, g - A w ∈ K) ↔
      ∀ y : F, y ∈ ProperCone.innerDual (K : Set F) → A.adjoint y = 0 → 0 ≤ ⟪y, g⟫_ℝ := by
  have hmem : (∃ w : E, g - A w ∈ K) ↔
      g ∈ (LinearMap.range A.toLinearMap : Set F) + (K : Set F) :=
    ⟨fun ⟨w, hw⟩ ↦ ⟨A w, ⟨w, rfl⟩, g - A w, hw, add_sub_cancel _ _⟩,
      fun ⟨_, ⟨w, rfl⟩, k, hk, hgk⟩ ↦ ⟨w, by simpa [← hgk, add_sub_cancel_left] using hk⟩⟩
  rw [hmem, ← hclosed.closure_eq, conic_farkas_closure_iff]

/-- Unconditional necessity in the $\ell^2$ Laurent conic Farkas alternative. -/
theorem l2_farkas_necessity {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) (g : L2Seq κ)
    (h : ∃ w : L2Seq ι, g - laurentMatrixCLM H w ∈ nonnegSeqCone κ) :
    ∀ y : L2Seq κ, y ∈ nonnegSeqCone κ →
      laurentMatrixCLM (laurentAdjointMat H) y = 0 → 0 ≤ ⟪y, g⟫_ℝ := by
  intro y hy hHy
  have hy' : y ∈ ProperCone.innerDual (nonnegSeqCone κ : Set (L2Seq κ)) := by
    rwa [(isSelfDual_nonnegSeqCone κ).innerDual_eq]
  have hAdj : (laurentMatrixCLM H).adjoint y = 0 := by rwa [adjoint_laurentMatrixCLM]
  exact conic_farkas_necessity (nonnegSeqCone κ) (laurentMatrixCLM H) g h y hy' hAdj

/-- Closed-sum $\ell^2$ Laurent conic Farkas theorem: under closedness of
`range (laurentMatrixCLM H) + nonnegSeqCone κ`, primal feasibility `∃ w, g - H w ∈ nonnegSeqCone κ`
is equivalent to `0 ≤ ⟪y, g⟫_ℝ` for every `y ∈ nonnegSeqCone κ` with `H* y = 0`. -/
theorem l2_farkas_of_isClosed {κ ι : Type*} [Fintype κ] [Fintype ι]
    (H : Matrix κ ι ℝ[T;T⁻¹]) (g : L2Seq κ)
    (hclosed : IsClosed
      ((LinearMap.range (laurentMatrixCLM H).toLinearMap : Set (L2Seq κ)) +
        (nonnegSeqCone κ : Set (L2Seq κ)))) :
    (∃ w : L2Seq ι, g - laurentMatrixCLM H w ∈ nonnegSeqCone κ) ↔
      ∀ y : L2Seq κ, y ∈ nonnegSeqCone κ →
        laurentMatrixCLM (laurentAdjointMat H) y = 0 → 0 ≤ ⟪y, g⟫_ℝ := by
  rw [conic_farkas_of_isClosed_add (nonnegSeqCone κ) (laurentMatrixCLM H) g hclosed,
    (isSelfDual_nonnegSeqCone κ).innerDual_eq, adjoint_laurentMatrixCLM]

end ConicFarkas

section FiniteHorizonFarkas

open scoped Matrix

/-- Finite-dimensional matrix Farkas alternative for sign-unconstrained variables: `∃ x, A *ᵥ x ≤ b`
holds if and only if every `y ≥ 0` with `Aᵀ *ᵥ y = 0` satisfies `0 ≤ b ⬝ᵥ y`. -/
theorem finiteMatrix_farkas_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (∃ x : n → ℝ, A *ᵥ x ≤ b) ↔
      ∀ y : m → ℝ, 0 ≤ y → Aᵀ *ᵥ y = 0 → 0 ≤ b ⬝ᵥ y := by
  rw [A.exists_mulVec_le_iff_not_exists_dual b]
  push Not
  exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by
    rw [dotProduct_comm]

end FiniteHorizonFarkas

/-! ### Nontrivial Separation Witnesses -/

section Witnesses

open scoped Matrix

/-- Even in fiber dimension `1`, the positive sequence cone `nonnegSeqCone (Fin 1)` in the
nontrivial Hilbert space `L2Seq (Fin 1)` is salient and self-dual yet fails to be solid. -/
theorem not_isSolid_nonnegSeqCone_fin1 :
    Nontrivial (L2Seq (Fin 1)) ∧
      (nonnegSeqCone (Fin 1)).IsSalient ∧
      (nonnegSeqCone (Fin 1)).IsSelfDual ∧
      ¬ (nonnegSeqCone (Fin 1)).IsSolid := by
  have hnt : Nontrivial (L2Seq (Fin 1)) :=
    ⟨⟨lp.single 2 (0 : ℤ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)), 0, fun h ↦ by
      have h0 := congrArg (fun x : L2Seq (Fin 1) ↦ (x 0).ofLp 0) h
      simp at h0⟩⟩
  exact ⟨hnt, isSalient_nonnegSeqCone (Fin 1), isSelfDual_nonnegSeqCone (Fin 1),
    not_isSolid_nonnegSeqCone (Fin 1)⟩

/-- Nontrivial positive and negative separation witness for the closed-sum $\ell^2$ Laurent conic
Farkas alternative on `L2Seq (Fin 2)`: exhibits a Laurent matrix `H` for which
`range (laurentMatrixCLM H) + nonnegSeqCone (Fin 2)` is closed, a feasible target `g₁` outside
`nonnegSeqCone (Fin 2)`, and an infeasible target `g₂` certified by an explicit dual sequence
`y ∈ nonnegSeqCone (Fin 2)` with `laurentMatrixCLM (laurentAdjointMat H) y = 0` and
`⟪y, g₂⟫_ℝ < 0`. -/
theorem exists_nontrivial_l2_farkas_separation :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹]) (g₁ g₂ : L2Seq (Fin 2)),
      Nontrivial (L2Seq (Fin 2)) ∧
      IsClosed ((LinearMap.range (laurentMatrixCLM H).toLinearMap : Set (L2Seq (Fin 2))) +
        (nonnegSeqCone (Fin 2) : Set (L2Seq (Fin 2)))) ∧
      (∃ w : L2Seq (Fin 2), g₁ - laurentMatrixCLM H w ∈ nonnegSeqCone (Fin 2)) ∧
      (¬ ∃ w : L2Seq (Fin 2), g₂ - laurentMatrixCLM H w ∈ nonnegSeqCone (Fin 2)) ∧
      (∃ y : L2Seq (Fin 2), y ∈ nonnegSeqCone (Fin 2) ∧
        laurentMatrixCLM (laurentAdjointMat H) y = 0 ∧ ⟪y, g₂⟫_ℝ < 0) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ[T;T⁻¹] :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hH_apply : ∀ (w : L2Seq (Fin 2)) (t : ℤ),
      ((laurentMatrixCLM H w t).ofLp 0 = (w t).ofLp 0) ∧
        ((laurentMatrixCLM H w t).ofLp 1 = 0) := fun w t ↦ by
    have hsum0 : (1 : ℝ[T;T⁻¹]).coeff.sum (fun k c ↦ c * (w (t + k)).ofLp 0) = (w t).ofLp 0 := by
      change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℝ)).coeff.sum
        (fun k c ↦ c * (w (t + k)).ofLp 0) = (w t).ofLp 0
      rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _)]
      simp
    constructor
    · simp [H, laurentMatrixCLM_apply_ofLp, hsum0]
    · simp [H, laurentMatrixCLM_apply_ofLp]
  have hsum_eq :
      ((LinearMap.range (laurentMatrixCLM H).toLinearMap : Set (L2Seq (Fin 2))) +
        (nonnegSeqCone (Fin 2) : Set (L2Seq (Fin 2)))) =
      {g : L2Seq (Fin 2) | ∀ t : ℤ, 0 ≤ (g t).ofLp 1} := by
    ext g
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, k, hk, rfl⟩ t
      have h1 := (hH_apply w t).2; have hk1 := hk t 1
      change 0 ≤ (laurentMatrixCLM H w t).ofLp 1 + (k t).ofLp 1; linarith
    · intro hg
      refine ⟨laurentMatrixCLM H g, ⟨g, rfl⟩, g - laurentMatrixCLM H g, ?_, add_sub_cancel _ _⟩
      intro t i
      fin_cases i
      · change 0 ≤ (g t).ofLp 0 - (laurentMatrixCLM H g t).ofLp 0
        rw [(hH_apply g t).1, sub_self]
      · change 0 ≤ (g t).ofLp 1 - (laurentMatrixCLM H g t).ofLp 1
        rw [(hH_apply g t).2, sub_zero]; exact hg t
  have hclosed :
      IsClosed ((LinearMap.range (laurentMatrixCLM H).toLinearMap : Set (L2Seq (Fin 2))) +
        (nonnegSeqCone (Fin 2) : Set (L2Seq (Fin 2)))) := by
    rw [hsum_eq, show {g : L2Seq (Fin 2) | ∀ t : ℤ, 0 ≤ (g t).ofLp 1} =
      ⋂ t : ℤ, {g : L2Seq (Fin 2) | 0 ≤ (g t).ofLp 1} by ext g; simp]
    exact isClosed_iInter fun t ↦ isClosed_Ici.preimage (continuous_l2Seq_eval_ofLp t 1)
  let g₁ : L2Seq (Fin 2) := lp.single 2 (0 : ℤ) (WithLp.toLp 2 ![-1, 1])
  let g₂ : L2Seq (Fin 2) := lp.single 2 (0 : ℤ) (WithLp.toLp 2 ![1, -1])
  let y : L2Seq (Fin 2) := lp.single 2 (0 : ℤ) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hnt : Nontrivial (L2Seq (Fin 2)) :=
    ⟨⟨y, 0, fun h ↦ by
      have h0 := congrArg (fun x : L2Seq (Fin 2) ↦ (x 0).ofLp 1) h; simp [y] at h0⟩⟩
  have hfeas : ∃ w : L2Seq (Fin 2), g₁ - laurentMatrixCLM H w ∈ nonnegSeqCone (Fin 2) := by
    refine ⟨g₁, fun t i ↦ ?_⟩
    fin_cases i
    · change 0 ≤ (g₁ t).ofLp 0 - (laurentMatrixCLM H g₁ t).ofLp 0
      rw [(hH_apply g₁ t).1, sub_self]
    · change 0 ≤ (g₁ t).ofLp 1 - (laurentMatrixCLM H g₁ t).ofLp 1
      rw [(hH_apply g₁ t).2, sub_zero]
      by_cases ht : t = 0
      · subst ht; simp [g₁]
      · simp [g₁, lp.single_apply, ht]
  have hy_cone : y ∈ nonnegSeqCone (Fin 2) := fun t i ↦ by
    by_cases ht : t = 0
    · subst ht; fin_cases i <;> simp [y]
    · simp [y, lp.single_apply, ht]
  have hy_adj : laurentMatrixCLM (laurentAdjointMat H) y = 0 := by
    ext t i
    have hsum_y0 : ∀ k : ℤ, (y (t + k)).ofLp 0 = 0 := fun k ↦ by
      by_cases htk : t + k = 0
      · simp [y, htk]
      · simp [y, lp.single_apply, htk]
    rw [laurentMatrixCLM_apply_ofLp]
    fin_cases i
    · rw [Fin.sum_univ_two]
      have h00 : (laurentAdjointMat H 0 0).coeff.sum (fun k c ↦ c * (y (t + k)).ofLp 0) = 0 := by
        rw [Finsupp.sum]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hsum_y0 k, mul_zero]
      have h01 : laurentAdjointMat H 0 1 = 0 := by simp [laurentAdjointMat_apply, H]
      change (laurentAdjointMat H 0 0).coeff.sum (fun k c ↦ c * (y (t + k)).ofLp 0) +
        (laurentAdjointMat H 0 1).coeff.sum (fun k c ↦ c * (y (t + k)).ofLp 1) = 0
      rw [h00, h01]
      simp
    · simp [laurentAdjointMat_apply, H]
  have hy_neg : ⟪y, g₂⟫_ℝ < 0 := by
    simp [y, g₂, lp.inner_single_left, EuclideanSpace.inner_single_left]
  have hinfeas : ¬ ∃ w : L2Seq (Fin 2), g₂ - laurentMatrixCLM H w ∈ nonnegSeqCone (Fin 2) :=
    fun h ↦ not_lt_of_ge (l2_farkas_necessity H g₂ h y hy_cone hy_adj) hy_neg
  exact ⟨H, g₁, g₂, hnt, hclosed, hfeas, hinfeas, ⟨y, hy_cone, hy_adj, hy_neg⟩⟩

/-- Nontrivial positive and negative separation witness on `Fin 2 → ℝ` for
`finiteMatrix_farkas_iff`. -/
theorem exists_nontrivial_finiteMatrix_farkas_separation :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b₁ b₂ : Fin 2 → ℝ),
      Nontrivial (Fin 2 → ℝ) ∧
      (∃ x : Fin 2 → ℝ, A *ᵥ x ≤ b₁) ∧
      (¬ ∃ x : Fin 2 → ℝ, A *ᵥ x ≤ b₂) ∧
      (∃ y : Fin 2 → ℝ, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b₂ ⬝ᵥ y < 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else -1
  let b₁ : Fin 2 → ℝ := ![1, 0]
  let b₂ : Fin 2 → ℝ := ![1, -2]
  have hfeas : ∃ x : Fin 2 → ℝ, A *ᵥ x ≤ b₁ := by
    refine ⟨0, fun i ↦ ?_⟩; fin_cases i <;> norm_num [A, b₁]
  have hcert : ∃ y : Fin 2 → ℝ, 0 ≤ y ∧ Aᵀ *ᵥ y = 0 ∧ b₂ ⬝ᵥ y < 0 := by
    refine ⟨![1, 1], fun i ↦ by fin_cases i <;> norm_num, funext fun j ↦ ?_, ?_⟩
    · fin_cases j <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · norm_num [b₂, dotProduct, Fin.sum_univ_two]
  have hinfeas : ¬ ∃ x : Fin 2 → ℝ, A *ᵥ x ≤ b₂ := by
    rw [finiteMatrix_farkas_iff]; push Not; exact hcert
  exact ⟨A, b₁, b₂, inferInstance, hfeas, hinfeas, hcert⟩

end Witnesses

end PaperLib.BehavioralControl
