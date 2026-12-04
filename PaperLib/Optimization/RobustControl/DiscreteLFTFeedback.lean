module

public import PaperLib.Optimization.RobustControl.DiscreteLFTStability

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-!
# `ℓ₂` Well-Posedness, Star-Product Expansions, and Sharpness Witnesses for Discrete LFTs

Operator-valued `ℓ₂` signal spaces, lifted scalar uncertainty operators, lifted matrix operators,
block-diagonal structured perturbations, `ℓ₂` feedback well-posedness and star-product expansions
under blockwise quadratic stability (`DiscreteLFT.IsStable`), together with a Kalman-reduction
`ℓ₂` witness and a 4-block Hadamard sharpness witness separating homogeneous degree-series
convergence from unordered noncommutative word-series convergence.

All declarations are proved under standard Lean axioms.
-/

public section

open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace RobustControl

universe u u₁ u₂ u₃ u₄

/-! ### 1. Signal spaces and lifted operators -/

section SignalSpacesAndOperators

/-- Square-summable vector-valued discrete-time signal space `ℓ₂(ℕ, ℝ^α)`. -/
abbrev L2Signal (α : Type u) [Fintype α] : Type u := lp (fun _ : ℕ ↦ EuclideanSpace ℝ α) 2

/-- Square-summable scalar discrete-time signal space `ℓ₂(ℕ, ℝ)`. -/
abbrev ScalarL2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma mem_lp2_of_sum_sq_le {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {C : ℝ}
    (h : ∀ s : Finset ℕ, ∑ t ∈ s, ‖f t‖ ^ 2 ≤ C) : f ∈ lp (fun _ : ℕ ↦ E) 2 :=
  memℓp_gen' (C := C) fun s ↦ by simpa using h s

private lemma norm_lp2_le_of_sum_sq_le {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : f ∈ lp (fun _ : ℕ ↦ E) 2) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset ℕ, ∑ t ∈ s, ‖f t‖ ^ 2 ≤ C ^ 2) :
    ‖(⟨f, hf⟩ : lp (fun _ : ℕ ↦ E) 2)‖ ≤ C :=
  lp.norm_le_of_forall_sum_le two_toReal_pos hC fun s ↦ by simpa using h s

private lemma coord_sum_sq_le {α : Type u} [Fintype α] (a : α) (x : L2Signal α)
    (s : Finset ℕ) : ∑ t ∈ s, ‖(x t) a‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  calc ∑ t ∈ s, ‖(x t) a‖ ^ 2
      ≤ ∑ t ∈ s, ‖x t‖ ^ 2 := Finset.sum_le_sum fun t _ ↦ by
          rw [EuclideanSpace.norm_sq_eq (x t)]
          exact Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖(x t) b‖) (Finset.mem_univ a)
    _ ≤ ‖x‖ ^ 2 := by simpa using lp.sum_rpow_le_norm_rpow two_toReal_pos x s

/-- Canonical coordinate projection from `L2Signal α` to `ScalarL2`. -/
noncomputable def L2Signal.coord {α : Type u} [Fintype α] (a : α) :
    L2Signal α →L[ℝ] ScalarL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun t ↦ (x t) a, mem_lp2_of_sum_sq_le (coord_sum_sq_le a x)⟩
      map_add' := fun x y ↦ by ext t; rfl
      map_smul' := fun c x ↦ by ext t; rfl }
    1 fun x ↦ by
      rw [one_mul]
      exact norm_lp2_le_of_sum_sq_le _ (norm_nonneg x) (coord_sum_sq_le a x)

theorem L2Signal.coord_def {α : Type u} [Fintype α] (a : α) (x : L2Signal α) :
    ⇑(L2Signal.coord a x) = fun t ↦ (x t) a := by rfl

@[simp]
lemma L2Signal.coord_apply {α : Type u} [Fintype α] (a : α) (x : L2Signal α) (t : ℕ) :
    L2Signal.coord a x t = (x t) a := by rfl

/-- Operator-norm contraction bound `‖L2Signal.coord a‖ ≤ 1`. -/
theorem L2Signal.norm_coord_le {α : Type u} [Fintype α] (a : α) :
    ‖L2Signal.coord (α := α) a‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Parseval-type coordinate energy identity `∑ a, ‖coord a x‖ ^ 2 = ‖x‖ ^ 2`. -/
theorem L2Signal.sum_norm_coord_sq {α : Type u} [Fintype α] (x : L2Signal α) :
    ∑ a : α, ‖L2Signal.coord a x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : ∀ a : α, Summable (fun t : ℕ ↦ ‖(x t) a‖ ^ 2) := fun a ↦ by
    simpa using (lp.memℓp (L2Signal.coord a x)).summable two_toReal_pos
  have hcoord : ∀ a : α, ‖L2Signal.coord a x‖ ^ 2 = ∑' t : ℕ, ‖(x t) a‖ ^ 2 := fun a ↦ by
    simpa using lp.norm_rpow_eq_tsum two_toReal_pos (L2Signal.coord a x)
  have hx : ‖x‖ ^ 2 = ∑' t : ℕ, ‖x t‖ ^ 2 := by
    simpa using lp.norm_rpow_eq_tsum two_toReal_pos x
  calc ∑ a : α, ‖L2Signal.coord a x‖ ^ 2
      = ∑ a : α, ∑' t : ℕ, ‖(x t) a‖ ^ 2 := Finset.sum_congr rfl fun a _ ↦ hcoord a
    _ = ∑' t : ℕ, ∑ a : α, ‖(x t) a‖ ^ 2 := (Summable.tsum_finsetSum (fun a _ ↦ hsum a)).symm
    _ = ∑' t : ℕ, ‖x t‖ ^ 2 := tsum_congr fun t ↦ (EuclideanSpace.norm_sq_eq (x t)).symm
    _ = ‖x‖ ^ 2 := hx.symm

private lemma single_sum_sq_le {α : Type u} [Fintype α] [DecidableEq α] (a : α) (s : ScalarL2)
    (S : Finset ℕ) : ∑ t ∈ S, ‖EuclideanSpace.single (𝕜 := ℝ) a (s t)‖ ^ 2 ≤ ‖s‖ ^ 2 :=
  calc ∑ t ∈ S, ‖EuclideanSpace.single (𝕜 := ℝ) a (s t)‖ ^ 2
      = ∑ t ∈ S, ‖s t‖ ^ 2 := by simp [PiLp.norm_single]
    _ ≤ ‖s‖ ^ 2 := by simpa using lp.sum_rpow_le_norm_rpow two_toReal_pos s S

/-- Canonical coordinate embedding from `ScalarL2` into `L2Signal α`. -/
noncomputable def L2Signal.single {α : Type u} [Fintype α] [DecidableEq α] (a : α) :
    ScalarL2 →L[ℝ] L2Signal α :=
  LinearMap.mkContinuous
    { toFun := fun s ↦
        ⟨fun t ↦ EuclideanSpace.single a (s t), mem_lp2_of_sum_sq_le (single_sum_sq_le a s)⟩
      map_add' := fun s₁ s₂ ↦ by
        ext t b
        simp only [lp.coeFn_add, Pi.add_apply, PiLp.add_apply, PiLp.single_apply]
        split_ifs <;> simp
      map_smul' := fun c s ↦ by
        ext t b
        simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, PiLp.single_apply,
          smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1 fun s ↦ by
      rw [one_mul]
      exact norm_lp2_le_of_sum_sq_le _ (norm_nonneg s) (single_sum_sq_le a s)

theorem L2Signal.single_def {α : Type u} [Fintype α] [DecidableEq α] (a : α) (s : ScalarL2) :
    ⇑(L2Signal.single a s) = fun t ↦ EuclideanSpace.single a (s t) := by rfl

@[simp]
lemma L2Signal.single_apply {α : Type u} [Fintype α] [DecidableEq α] (a : α)
    (s : ScalarL2) (t : ℕ) :
    L2Signal.single a s t = EuclideanSpace.single a (s t) := by rfl

/-- `L2Signal.single a` is an isometry: `‖L2Signal.single a s‖ = ‖s‖`. -/
theorem L2Signal.norm_single_apply {α : Type u} [Fintype α] [DecidableEq α] (a : α)
    (s : ScalarL2) : ‖L2Signal.single a s‖ = ‖s‖ := by
  have h1 : ‖L2Signal.single a s‖ ^ 2 = ‖s‖ ^ 2 := by
    have hl : ‖L2Signal.single a s‖ ^ 2 = ∑' t : ℕ, ‖L2Signal.single a s t‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum two_toReal_pos (L2Signal.single a s)
    have hr : ‖s‖ ^ 2 = ∑' t : ℕ, ‖s t‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum two_toReal_pos s
    rw [hl, hr]
    refine tsum_congr fun t ↦ ?_
    simp [PiLp.norm_single]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

/-- Operator-norm bound `‖L2Signal.single a‖ ≤ 1`. -/
theorem L2Signal.norm_single_le {α : Type u} [Fintype α] [DecidableEq α] (a : α) :
    ‖L2Signal.single (α := α) a‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
lemma L2Signal.coord_single_self {α : Type u} [Fintype α] [DecidableEq α] (a : α) :
    L2Signal.coord a ∘L L2Signal.single a = 1 := by
  ext s t; simp

@[simp]
lemma L2Signal.coord_single_ne {α : Type u} [Fintype α] [DecidableEq α] {a b : α}
    (h : a ≠ b) : L2Signal.coord a ∘L L2Signal.single b = 0 := by
  ext s t; simp [h]

private lemma liftScalarOp_sum_sq_le (α : Type u) [Fintype α]
    (δ : ScalarL2 →L[ℝ] ScalarL2) (x : L2Signal α) (s : Finset ℕ) :
    ∑ t ∈ s, ‖WithLp.toLp 2 (fun a ↦ (δ (L2Signal.coord a x)) t)‖ ^ 2 ≤ (‖δ‖ * ‖x‖) ^ 2 :=
  calc ∑ t ∈ s, ‖WithLp.toLp 2 (fun a ↦ (δ (L2Signal.coord a x)) t)‖ ^ 2
      = ∑ t ∈ s, ∑ a : α, ‖(δ (L2Signal.coord a x)) t‖ ^ 2 :=
        Finset.sum_congr rfl fun t _ ↦ EuclideanSpace.norm_sq_eq _
    _ = ∑ a : α, ∑ t ∈ s, ‖(δ (L2Signal.coord a x)) t‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ a : α, ‖δ (L2Signal.coord a x)‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
        simpa using lp.sum_rpow_le_norm_rpow two_toReal_pos (δ (L2Signal.coord a x)) s
    _ ≤ ∑ a : α, (‖δ‖ * ‖L2Signal.coord a x‖) ^ 2 := Finset.sum_le_sum fun a _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (δ.le_opNorm _) 2
    _ = ‖δ‖ ^ 2 * ∑ a : α, ‖L2Signal.coord a x‖ ^ 2 := by simp only [mul_pow, ← Finset.mul_sum]
    _ = (‖δ‖ * ‖x‖) ^ 2 := by rw [L2Signal.sum_norm_coord_sq, mul_pow]

/-- Tensor lifting `I_α ⊗ δ` of a scalar `ℓ₂` operator `δ` onto `L2Signal α`. -/
noncomputable def liftScalarOp (α : Type u) [Fintype α]
    (δ : ScalarL2 →L[ℝ] ScalarL2) : L2Signal α →L[ℝ] L2Signal α :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun t ↦ WithLp.toLp 2 fun a ↦ (δ (L2Signal.coord a x)) t,
          mem_lp2_of_sum_sq_le (liftScalarOp_sum_sq_le α δ x)⟩
      map_add' := fun x y ↦ by
        ext t a; simp only [lp.coeFn_add, Pi.add_apply, PiLp.add_apply, map_add]
      map_smul' := fun c x ↦ by
        ext t a
        simp only [lp.coeFn_smul, Pi.smul_apply, PiLp.smul_apply, map_smul, RingHom.id_apply] }
    ‖δ‖ fun x ↦ norm_lp2_le_of_sum_sq_le _ (mul_nonneg (norm_nonneg δ) (norm_nonneg x))
      (liftScalarOp_sum_sq_le α δ x)

theorem liftScalarOp_def (α : Type u) [Fintype α] (δ : ScalarL2 →L[ℝ] ScalarL2)
    (x : L2Signal α) :
    ⇑(liftScalarOp α δ x) =
      fun t ↦ WithLp.toLp 2 fun a ↦ (δ (L2Signal.coord a x)) t := by rfl

@[simp]
lemma liftScalarOp_apply {α : Type u} [Fintype α] (δ : ScalarL2 →L[ℝ] ScalarL2)
    (x : L2Signal α) (t : ℕ) (a : α) :
    ((liftScalarOp α δ x) t) a = (δ (L2Signal.coord a x)) t := by rfl

@[simp]
lemma liftScalarOp_coord {α : Type u} [Fintype α] (δ : ScalarL2 →L[ℝ] ScalarL2)
    (a : α) (x : L2Signal α) :
    L2Signal.coord a (liftScalarOp α δ x) = δ (L2Signal.coord a x) := by
  ext t; simp

@[simp]
lemma liftScalarOp_one (α : Type u) [Fintype α] :
    liftScalarOp α (1 : ScalarL2 →L[ℝ] ScalarL2) = 1 := by
  ext x t a; simp

@[simp]
lemma liftScalarOp_zero (α : Type u) [Fintype α] :
    liftScalarOp α (0 : ScalarL2 →L[ℝ] ScalarL2) = 0 := by
  ext x t a; simp

theorem liftScalarOp_add (α : Type u) [Fintype α] (δ₁ δ₂ : ScalarL2 →L[ℝ] ScalarL2) :
    liftScalarOp α (δ₁ + δ₂) = liftScalarOp α δ₁ + liftScalarOp α δ₂ := by
  ext x t a; simp

theorem liftScalarOp_smul (α : Type u) [Fintype α] (c : ℝ) (δ : ScalarL2 →L[ℝ] ScalarL2) :
    liftScalarOp α (c • δ) = c • liftScalarOp α δ := by
  ext x t a; simp

theorem liftScalarOp_comp (α : Type u) [Fintype α] (δ₁ δ₂ : ScalarL2 →L[ℝ] ScalarL2) :
    liftScalarOp α (δ₁ ∘L δ₂) = liftScalarOp α δ₁ ∘L liftScalarOp α δ₂ := by
  ext x t a; simp

/-- Operator-norm bound `‖liftScalarOp α δ‖ ≤ ‖δ‖`. -/
theorem norm_liftScalarOp_le (α : Type u) [Fintype α] (δ : ScalarL2 →L[ℝ] ScalarL2) :
    ‖liftScalarOp α δ‖ ≤ ‖δ‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg δ) _

private lemma liftCLM_sum_sq_le {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (T : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α) (x : L2Signal β) (s : Finset ℕ) :
    ∑ t ∈ s, ‖T (x t)‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 :=
  calc ∑ t ∈ s, ‖T (x t)‖ ^ 2
      ≤ ∑ t ∈ s, (‖T‖ * ‖x t‖) ^ 2 := Finset.sum_le_sum fun t _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x t)) 2
    _ = ‖T‖ ^ 2 * ∑ t ∈ s, ‖x t‖ ^ 2 := by simp [mul_pow, Finset.mul_sum]
    _ ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (by simpa using lp.sum_rpow_le_norm_rpow two_toReal_pos x s) (sq_nonneg _)
    _ = (‖T‖ * ‖x‖) ^ 2 := by simp [mul_pow]

/-- Pointwise lifting of a real matrix `M : Matrix α β ℝ` to `L2Signal β →L[ℝ] L2Signal α`. -/
noncomputable def liftMatrixOp {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) : L2Signal β →L[ℝ] L2Signal α :=
  let L : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α :=
    (WithLp.linearEquiv 2 ℝ (α → ℝ)).symm.toLinearMap.comp
      (M.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (β → ℝ)).toLinearMap)
  let T : EuclideanSpace ℝ β →L[ℝ] EuclideanSpace ℝ α := L.toContinuousLinearMap
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun t ↦ T (x t), mem_lp2_of_sum_sq_le (liftCLM_sum_sq_le T x)⟩
      map_add' := fun x y ↦ by ext t; simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x ↦ by
        ext t; simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
    ‖T‖ fun x ↦
      norm_lp2_le_of_sum_sq_le _ (mul_nonneg (norm_nonneg T) (norm_nonneg x))
        (liftCLM_sum_sq_le T x)

theorem liftMatrixOp_def {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : L2Signal β) :
    ⇑(liftMatrixOp M x) = fun t ↦ WithLp.toLp 2 (M *ᵥ (x t).ofLp) := by rfl

@[simp]
lemma liftMatrixOp_apply {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (x : L2Signal β) (t : ℕ) :
    liftMatrixOp M x t = WithLp.toLp 2 (M *ᵥ (x t).ofLp) := by rfl

/-- When `β` has decidable equality, `liftMatrixOp M` acts pointwise via `M.toEuclideanLin`. -/
lemma liftMatrixOp_apply_toEuclideanLin {α : Type u₁} {β : Type u₂}
    [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (x : L2Signal β) (t : ℕ) :
    liftMatrixOp M x t = M.toEuclideanLin (x t) := by rfl

@[simp]
lemma liftMatrixOp_zero {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β] :
    liftMatrixOp (0 : Matrix α β ℝ) = 0 := by
  ext x t a; simp

@[simp]
lemma liftMatrixOp_one {α : Type u} [Fintype α] [DecidableEq α] :
    liftMatrixOp (1 : Matrix α α ℝ) = 1 := by
  ext x t a; simp

theorem liftMatrixOp_add {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (M₁ M₂ : Matrix α β ℝ) : liftMatrixOp (M₁ + M₂) = liftMatrixOp M₁ + liftMatrixOp M₂ := by
  ext x t a; simp [Matrix.add_mulVec]

theorem liftMatrixOp_smul {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (c : ℝ) (M : Matrix α β ℝ) : liftMatrixOp (c • M) = c • liftMatrixOp M := by
  ext x t a; simp [Matrix.smul_mulVec]

theorem liftMatrixOp_mul {α : Type u₁} {β : Type u₂} {γ : Type u₃}
    [Fintype α] [Fintype β] [Fintype γ]
    (M₁ : Matrix α β ℝ) (M₂ : Matrix β γ ℝ) :
    liftMatrixOp (M₁ * M₂) = liftMatrixOp M₁ ∘L liftMatrixOp M₂ := by
  ext x t a; simp [Matrix.mulVec_mulVec]

/-- Operator-norm bound `‖liftMatrixOp A‖ ≤ ‖A‖` for square real matrices. -/
theorem norm_liftMatrixOp_le {α : Type u} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    ‖liftMatrixOp A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine lp.norm_le_of_forall_sum_le two_toReal_pos
    (mul_nonneg (norm_nonneg A) (norm_nonneg x)) fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc ∑ t ∈ s, ‖liftMatrixOp A x t‖ ^ 2
      ≤ ∑ t ∈ s, (‖A‖ * ‖x t‖) ^ 2 := Finset.sum_le_sum fun t _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (by simpa using A.l2_opNorm_mulVec (x t)) 2
    _ = ‖A‖ ^ 2 * ∑ t ∈ s, ‖x t‖ ^ 2 := by simp [mul_pow, Finset.mul_sum]
    _ ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (by simpa using lp.sum_rpow_le_norm_rpow two_toReal_pos x s) (sq_nonneg _)
    _ = (‖A‖ * ‖x‖) ^ 2 := by simp [mul_pow]

private lemma coord_liftMatrixOp {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (a : α) (x : L2Signal β) :
    L2Signal.coord a (liftMatrixOp M x) = ∑ b : β, M a b • L2Signal.coord b x := by
  ext t
  rw [L2Signal.coord_apply, liftMatrixOp_apply, lp.coeFn_sum, Finset.sum_apply]
  simp [Matrix.mulVec, dotProduct]

/-- Pointwise matrix lifting commutes with lifted scalar operators. -/
theorem liftMatrixOp_comp_liftScalarOp {α : Type u₁} {β : Type u₂} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (δ : ScalarL2 →L[ℝ] ScalarL2) :
    liftMatrixOp M ∘L liftScalarOp β δ = liftScalarOp α δ ∘L liftMatrixOp M := by
  ext x t a
  simp only [ContinuousLinearMap.comp_apply, liftMatrixOp_apply, liftScalarOp_apply]
  rw [coord_liftMatrixOp M a x, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp [Matrix.mulVec, dotProduct]

/-- Block-diagonal structured uncertainty operator acting coordinatewise by `δ i` on block `i`. -/
noncomputable def blockDiagScalarOp {ι : Type u₁} (S : ι → Type u₂)
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    L2Signal (Σ i, S i) →L[ℝ] L2Signal (Σ i, S i) :=
  ∑ i : ι, liftMatrixOp (blockProjMat (S := S) (R := ℝ) i) ∘L liftScalarOp (Σ k, S k) (δ i)

theorem blockDiagScalarOp_def {ι : Type u₁} (S : ι → Type u₂)
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    blockDiagScalarOp S δ =
      ∑ i : ι, liftMatrixOp (blockProjMat (S := S) (R := ℝ) i) ∘L
        liftScalarOp (Σ k, S k) (δ i) := by
  rfl

@[simp]
lemma blockDiagScalarOp_apply_coord {ι : Type u₁} (S : ι → Type u₂)
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) (x : L2Signal (Σ i, S i)) (t : ℕ) (i : ι) (a : S i) :
    ((blockDiagScalarOp S δ x) t) ⟨i, a⟩ = (δ i (L2Signal.coord ⟨i, a⟩ x)) t := by
  rw [blockDiagScalarOp_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, lp.coeFn_sum,
    WithLp.ofLp_sum, ContinuousLinearMap.comp_apply, liftMatrixOp_apply]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.mulVec, dotProduct, blockProjMat_apply]
    rw [Fintype.sum_eq_single (⟨i, a⟩ : Σ m, S m)]
    · simp
    · intro q hq; simp [hq.symm]
  · intro k _ hki
    simp [Matrix.mulVec, dotProduct, blockProjMat_apply, hki.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Operator-norm bound `‖blockDiagScalarOp S δ‖ ≤ B` from blockwise bounds `‖δ i‖ ≤ B`. -/
theorem norm_blockDiagScalarOp_le {ι : Type u₁} (S : ι → Type u₂)
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} {B : ℝ} (hB : 0 ≤ B) (hδ : ∀ i, ‖δ i‖ ≤ B) :
    ‖blockDiagScalarOp S δ‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦ ?_
  refine lp.norm_le_of_forall_sum_le two_toReal_pos (mul_nonneg hB (norm_nonneg x)) fun s ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  calc ∑ t ∈ s, ‖(blockDiagScalarOp S δ x) t‖ ^ 2
      = ∑ t ∈ s, ∑ q : Σ i, S i, ‖((blockDiagScalarOp S δ x) t) q‖ ^ 2 :=
        Finset.sum_congr rfl fun t _ ↦ EuclideanSpace.norm_sq_eq _
    _ = ∑ q : Σ i, S i, ∑ t ∈ s, ‖((blockDiagScalarOp S δ x) t) q‖ ^ 2 := Finset.sum_comm
    _ = ∑ q : Σ i, S i, ∑ t ∈ s, ‖(δ q.1 (L2Signal.coord q x)) t‖ ^ 2 :=
        Finset.sum_congr rfl fun ⟨i, a⟩ _ ↦ Finset.sum_congr rfl fun t _ ↦ by
          rw [blockDiagScalarOp_apply_coord]
    _ ≤ ∑ q : Σ i, S i, ‖δ q.1 (L2Signal.coord q x)‖ ^ 2 :=
        Finset.sum_le_sum fun q _ ↦ by
          simpa using lp.sum_rpow_le_norm_rpow two_toReal_pos (δ q.1 (L2Signal.coord q x)) s
    _ ≤ ∑ q : Σ i, S i, (B * ‖L2Signal.coord q x‖) ^ 2 :=
        Finset.sum_le_sum fun q _ ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (((δ q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hδ q.1) (norm_nonneg _))) 2
    _ = B ^ 2 * ∑ q : Σ i, S i, ‖L2Signal.coord q x‖ ^ 2 := by simp only [mul_pow, ← Finset.mul_sum]
    _ = (B * ‖x‖) ^ 2 := by rw [L2Signal.sum_norm_coord_sq, mul_pow]

/-- Block-diagonal lifted matrices commute with `blockDiagScalarOp`. -/
theorem liftMatrixOp_blockDiagonal'_comp_blockDiagScalarOp {ι : Type u₁} (S : ι → Type u₂)
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (C : ∀ i, Matrix (S i) (S i) ℝ) (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    liftMatrixOp (Matrix.blockDiagonal' C) ∘L blockDiagScalarOp S δ =
      blockDiagScalarOp S δ ∘L liftMatrixOp (Matrix.blockDiagonal' C) := by
  ext x t ⟨i, a⟩
  simp only [ContinuousLinearMap.comp_apply]
  have hcoord : L2Signal.coord ⟨i, a⟩ (liftMatrixOp (Matrix.blockDiagonal' C) x) =
      ∑ b : S i, C i a b • L2Signal.coord ⟨i, b⟩ x := by
    rw [coord_liftMatrixOp, Fintype.sum_sigma, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun b _ ↦ by simp [Matrix.blockDiagonal'_apply]
    · intro k _ hki
      exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  change (liftMatrixOp (Matrix.blockDiagonal' C) (blockDiagScalarOp S δ x) t) ⟨i, a⟩ =
    ((blockDiagScalarOp S δ (liftMatrixOp (Matrix.blockDiagonal' C) x)) t) ⟨i, a⟩
  rw [blockDiagScalarOp_apply_coord, hcoord, map_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_smul]
  simp only [liftMatrixOp_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [Matrix.blockDiagonal'_apply, blockDiagScalarOp_apply_coord]
  · intro k _ hki
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Matrix.blockDiagonal'_apply_ne _ _ _ hki.symm]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma shiftL2_sum_sq_le (x : ScalarL2) (s : Finset ℕ) :
    ∑ n ∈ s, ‖(match n with | 0 => (0 : ℝ) | m + 1 => x m)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let f : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | n + 1 => ‖x n‖ ^ 2
  have hsum_x : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm two_toReal_pos x
  have hsum_f : HasSum f (‖x‖ ^ 2) := by
    have h1 := (hasSum_nat_add_iff (f := f) 1).mp (by simpa [f] using hsum_x)
    simpa [f] using h1
  calc ∑ n ∈ s, ‖(match n with | 0 => (0 : ℝ) | m + 1 => x m)‖ ^ 2
      = ∑ n ∈ s, f n := Finset.sum_congr rfl fun n _ ↦ by cases n <;> simp [f]
    _ ≤ ∑' n, f n := Summable.sum_le_tsum s (fun n _ ↦ by cases n <;> positivity) hsum_f.summable
    _ = ‖x‖ ^ 2 := hsum_f.tsum_eq

/-- Unilateral discrete-time right-shift delay operator `(shiftL2 x)(n + 1) = x n` on
`ScalarL2`. -/
noncomputable def shiftL2 : ScalarL2 →L[ℝ] ScalarL2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        ⟨fun n ↦ match n with | 0 => 0 | n + 1 => x n,
          mem_lp2_of_sum_sq_le (shiftL2_sum_sq_le x)⟩
      map_add' := fun x y ↦ by
        ext n; cases n <;> simp only [lp.coeFn_add, Pi.add_apply, zero_add]
      map_smul' := fun c x ↦ by
        ext n
        cases n <;> simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_zero,
          RingHom.id_apply] }
    1 fun x ↦ by
      rw [one_mul]; exact norm_lp2_le_of_sum_sq_le _ (norm_nonneg x) (shiftL2_sum_sq_le x)

theorem shiftL2_def (x : ScalarL2) :
    ⇑(shiftL2 x) = fun n ↦ match n with | 0 => 0 | n + 1 => x n := by rfl

@[simp]
lemma shiftL2_apply_zero (x : ScalarL2) : shiftL2 x 0 = 0 := by rfl

@[simp]
lemma shiftL2_apply_succ (x : ScalarL2) (n : ℕ) : shiftL2 x (n + 1) = x n := by rfl

/-- `shiftL2` is an isometry on `ScalarL2`. -/
theorem norm_shiftL2_apply (x : ScalarL2) : ‖shiftL2 x‖ = ‖x‖ := by
  let f : ℕ → ℝ := fun n ↦ ‖shiftL2 x n‖ ^ 2
  have hf_succ : ∀ n, f (n + 1) = ‖x n‖ ^ 2 := fun n ↦ by simp [f]
  have hf0 : f 0 = 0 := by simp [f]
  have hsum_x : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm two_toReal_pos x
  have hsum_f : HasSum f (‖x‖ ^ 2) := by
    have h1 := (hasSum_nat_add_iff (f := f) 1).mp (by simpa [hf_succ] using hsum_x)
    simpa [hf0] using h1
  have hsum_l : HasSum f (‖shiftL2 x‖ ^ 2) := by
    simpa [f] using lp.hasSum_norm two_toReal_pos (shiftL2 x)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsum_l.unique hsum_f)

/-- Operator-norm bound `‖shiftL2‖ ≤ 1`. -/
theorem norm_shiftL2_le : ‖shiftL2‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end SignalSpacesAndOperators

/-! ### 2. Well-posedness and star-product expansion (`[Beck1999, Thm 4]`, `(eq:star1)`) -/

section WellPosednessAndStarProduct

variable {ι : Type u₁} {S : ι → Type u₂} {U : Type u₃} {Y : Type u₄}

/-- Ordered operator word composition `w = [i₁, ..., i_k] ↦ δ i_k ∘L ... ∘L δ i₁`.
Notice the reversal relative to left-to-right list order: input passes first through
`δ i₁` (feeding `B_{i₁}`), then through `A_{i₂, i₁}` and `δ i₂`, and so on up to `C_{i_k}`.
Since `ScalarL2` operators need not commute (e.g., `shiftL2` and a time-varying multiplier),
reversing this to `δ i₁ ∘L ... ∘L δ i_k` fails in general. -/
noncomputable def wordComposeScalarOp (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    List ι → (ScalarL2 →L[ℝ] ScalarL2)
  | w => w.foldl (fun acc i ↦ δ i ∘L acc) (ContinuousLinearMap.id ℝ ScalarL2)

theorem wordComposeScalarOp_def (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    wordComposeScalarOp δ =
      fun w ↦ w.foldl (fun acc i ↦ δ i ∘L acc) (ContinuousLinearMap.id ℝ ScalarL2) := by
  rfl

@[simp]
lemma wordComposeScalarOp_nil (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    wordComposeScalarOp δ [] = 1 := by rfl

@[simp]
lemma wordComposeScalarOp_singleton (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) (i : ι) :
    wordComposeScalarOp δ [i] = δ i := by
  change δ i ∘L ContinuousLinearMap.id ℝ ScalarL2 = δ i
  simp

theorem wordComposeScalarOp_append_singleton (δ : ι → (ScalarL2 →L[ℝ] ScalarL2))
    (w : List ι) (j : ι) :
    wordComposeScalarOp δ (w ++ [j]) = δ j ∘L wordComposeScalarOp δ w := by
  rw [wordComposeScalarOp_def]
  simp [List.foldl_append]

private lemma foldl_comp_right (w : List ι) (δ : ι → (ScalarL2 →L[ℝ] ScalarL2))
    (A B : ScalarL2 →L[ℝ] ScalarL2) :
    w.foldl (fun acc i ↦ δ i ∘L acc) (A ∘L B) =
      w.foldl (fun acc i ↦ δ i ∘L acc) A ∘L B := by
  induction w generalizing A with
  | nil => rfl
  | cons k w ih =>
    simp only [List.foldl_cons]
    rw [← ContinuousLinearMap.comp_assoc, ih]

theorem wordComposeScalarOp_cons (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) (i : ι) (w : List ι) :
    wordComposeScalarOp δ (i :: w) = wordComposeScalarOp δ w ∘L δ i := by
  simp only [wordComposeScalarOp_def, List.foldl_cons, ContinuousLinearMap.comp_id]
  simpa [ContinuousLinearMap.id_comp] using
    foldl_comp_right w δ (ContinuousLinearMap.id ℝ ScalarL2) (δ i)

/-- Closed-loop operator star product `D + C ∘ Δ ∘ (1 - A ∘ Δ)⁻¹ ∘ B` on `L2Signal`. -/
noncomputable def DiscreteLFT.starProductOp
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    (M : DiscreteLFT ι S U Y ℝ) (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    L2Signal U →L[ℝ] L2Signal Y :=
  liftMatrixOp M.D +
    liftMatrixOp M.C ∘L blockDiagScalarOp S δ ∘L
      Ring.inverse (1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L liftMatrixOp M.B

theorem DiscreteLFT.starProductOp_def
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    (M : DiscreteLFT ι S U Y ℝ) (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) :
    M.starProductOp δ =
      liftMatrixOp M.D +
        liftMatrixOp M.C ∘L blockDiagScalarOp S δ ∘L
          Ring.inverse (1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L liftMatrixOp M.B := by
  rfl

@[simp]
lemma DiscreteLFT.starProductOp_apply
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    (M : DiscreteLFT ι S U Y ℝ) (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) (u : L2Signal U) :
    M.starProductOp δ u =
      liftMatrixOp M.D u +
        liftMatrixOp M.C (blockDiagScalarOp S δ
          (Ring.inverse (1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ) (liftMatrixOp M.B u))) := by
  rfl

private lemma isUnit_of_conj_ring {R : Type*} [Ring R] {c cinv x : R}
    (hLR : cinv * c = 1) (_hRL : c * cinv = 1) (hu : IsUnit (c * x * cinv)) : IsUnit x := by
  rcases hu with ⟨v, hv⟩
  refine ⟨⟨x, cinv * ↑(v⁻¹) * c, ?_, ?_⟩, rfl⟩
  · calc x * (cinv * ↑(v⁻¹) * c)
        = (1 * x) * (cinv * ↑(v⁻¹) * c) := by rw [one_mul]
      _ = cinv * ((c * x * cinv) * ↑(v⁻¹)) * c := by
          rw [← hLR]; simp only [mul_assoc]
      _ = 1 := by rw [← hv, v.mul_inv, mul_one, hLR]
  · calc (cinv * ↑(v⁻¹) * c) * x
        = (cinv * ↑(v⁻¹) * c) * (x * 1) := by rw [mul_one]
      _ = cinv * (↑(v⁻¹) * (c * x * cinv)) * c := by
          rw [← hLR]; simp only [mul_assoc]
      _ = 1 := by rw [← hv, v.inv_mul, mul_one, hLR]

private lemma ring_inverse_conj {R : Type*} [Ring R] {c cinv x : R}
    (hLR : cinv * c = 1) (hRL : c * cinv = 1) (hu : IsUnit (c * x * cinv)) :
    Ring.inverse x = cinv * Ring.inverse (c * x * cinv) * c := by
  have hx := isUnit_of_conj_ring hLR hRL hu
  let y : R := cinv * Ring.inverse (c * x * cinv) * c
  have hxy : x * y = 1 := by
    calc x * y
        = (1 * x) * (cinv * Ring.inverse (c * x * cinv) * c) := by
          dsimp only [y]; rw [one_mul]
      _ = cinv * ((c * x * cinv) * Ring.inverse (c * x * cinv)) * c := by
          rw [← hLR]; simp only [mul_assoc]
      _ = 1 := by rw [Ring.mul_inverse_cancel _ hu, mul_one, hLR]
  calc Ring.inverse x
      = Ring.inverse x * 1 := (mul_one _).symm
    _ = Ring.inverse x * (x * y) := by rw [hxy]
    _ = (Ring.inverse x * x) * y := (mul_assoc _ _ _).symm
    _ = y := by rw [Ring.inverse_mul_cancel x hx, one_mul]

private lemma conj_pow_ring {R : Type*} [Ring R] {c cinv x : R}
    (hLR : cinv * c = 1) (hRL : c * cinv = 1) (k : ℕ) :
    (c * x * cinv) ^ k = c * x ^ k * cinv := by
  induction k with
  | zero => simpa using hRL.symm
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc c * x ^ k * cinv * (c * x * cinv)
        = c * (x ^ k * ((cinv * c) * x)) * cinv := by simp only [mul_assoc]
      _ = c * (x ^ k * x) * cinv := by rw [hLR, one_mul]

private lemma stable_conj_l2_contraction
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable)
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} (hδ : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ C : ∀ i, Matrix (S i) (S i) ℝ,
      let P_C := liftMatrixOp (Matrix.blockDiagonal' C)
      let P_Cinv := liftMatrixOp (Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹))
      P_Cinv ∘L P_C = 1 ∧ P_C ∘L P_Cinv = 1 ∧
        ‖P_C ∘L (liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L P_Cinv‖ < 1 := by
  obtain ⟨C, hC, _, _, hCinv, hAnorm⟩ := hS.opNorm_conj_lt_one
  have hdet : ∀ i, IsUnit (C i).det := fun i ↦ (Matrix.isUnit_iff_isUnit_det (C i)).mp (hC i).1
  have hLR_mat : Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹) * Matrix.blockDiagonal' C = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.nonsing_inv_mul (C i) (hdet i)]
    exact Matrix.blockDiagonal'_one
  have hRL_mat : Matrix.blockDiagonal' C * Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹) = 1 := by
    rw [← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.mul_nonsing_inv (C i) (hdet i)]
    exact Matrix.blockDiagonal'_one
  let P_C := liftMatrixOp (Matrix.blockDiagonal' C)
  let P_Cinv := liftMatrixOp (Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹))
  have hLR : P_Cinv ∘L P_C = 1 := by
    dsimp only [P_Cinv, P_C]; rw [← liftMatrixOp_mul, hLR_mat, liftMatrixOp_one]
  have hRL : P_C ∘L P_Cinv = 1 := by
    dsimp only [P_Cinv, P_C]; rw [← liftMatrixOp_mul, hRL_mat, liftMatrixOp_one]
  have hΔ_comm : P_C ∘L blockDiagScalarOp S δ ∘L P_Cinv = blockDiagScalarOp S δ := by
    rw [← ContinuousLinearMap.comp_assoc,
      liftMatrixOp_blockDiagonal'_comp_blockDiagScalarOp, ContinuousLinearMap.comp_assoc,
      hRL, ← ContinuousLinearMap.mul_def, mul_one]
  have heq :
      P_C ∘L (liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L P_Cinv =
        liftMatrixOp (Matrix.blockDiagonal' C * M.A * (Matrix.blockDiagonal' C)⁻¹) ∘L
          blockDiagScalarOp S δ := by
    calc P_C ∘L (liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L P_Cinv
        = P_C ∘L liftMatrixOp M.A ∘L (1 ∘L blockDiagScalarOp S δ) ∘L P_Cinv := by
            rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = P_C ∘L liftMatrixOp M.A ∘L ((P_Cinv ∘L P_C) ∘L blockDiagScalarOp S δ) ∘L P_Cinv := by
            rw [hLR]
      _ = (P_C ∘L liftMatrixOp M.A ∘L P_Cinv) ∘L (P_C ∘L blockDiagScalarOp S δ ∘L P_Cinv) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = liftMatrixOp (Matrix.blockDiagonal' C * M.A * (Matrix.blockDiagonal' C)⁻¹) ∘L
            blockDiagScalarOp S δ := by
            rw [hΔ_comm, hCinv]; dsimp only [P_C, P_Cinv]
            rw [← liftMatrixOp_mul, ← liftMatrixOp_mul, Matrix.mul_assoc]
  have hΔ_norm : ‖blockDiagScalarOp S δ‖ ≤ 1 := norm_blockDiagScalarOp_le S zero_le_one hδ
  have hlt : ‖P_C ∘L (liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L P_Cinv‖ < 1 := by
    rw [heq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt
      ((mul_le_mul (norm_liftMatrixOp_le _) hΔ_norm (norm_nonneg _) (norm_nonneg _)).trans_lt
        (by simpa using hAnorm))
  exact ⟨C, hLR, hRL, hlt⟩

/-- Operator-level closed-loop well-posedness on `L2Signal`: if `M.IsStable` and
`∀ i, ‖δ i‖ ≤ 1`, then `1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ` is invertible. -/
theorem DiscreteLFT.IsStable.isUnit_one_sub_liftMatrixOp_comp_blockDiagScalarOp
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable)
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} (hδ : ∀ i, ‖δ i‖ ≤ 1) :
    IsUnit (1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ) := by
  obtain ⟨C, hLR, hRL, hlt⟩ := stable_conj_l2_contraction hS hδ
  let P_C := liftMatrixOp (Matrix.blockDiagonal' C)
  let P_Cinv := liftMatrixOp (Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹))
  have hLR_mul : P_Cinv * P_C = 1 := by rw [ContinuousLinearMap.mul_def]; exact hLR
  have hRL_mul : P_C * P_Cinv = 1 := by rw [ContinuousLinearMap.mul_def]; exact hRL
  have hconj :
      IsUnit (P_C * (1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ) * P_Cinv) := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, hRL,
      ContinuousLinearMap.comp_assoc]
    exact isUnit_one_sub_of_norm_lt_one hlt
  exact isUnit_of_conj_ring hLR_mul hRL_mul hconj

/-- Any solution `(z, w, y)` to the `ℓ₂` feedback equations equals `y = M.starProductOp δ u`
when `1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ` is invertible. -/
theorem DiscreteLFT.IsStable.l2_solution_eq_starProductOp
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable)
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} (hδ : ∀ i, ‖δ i‖ ≤ 1)
    {u : L2Signal U} {z w : L2Signal (Σ i, S i)} {y : L2Signal Y}
    (hz : z = liftMatrixOp M.A w + liftMatrixOp M.B u)
    (hy : y = liftMatrixOp M.C w + liftMatrixOp M.D u)
    (hw : w = blockDiagScalarOp S δ z) :
    y = M.starProductOp δ u := by
  let X : L2Signal (Σ i, S i) →L[ℝ] L2Signal (Σ i, S i) :=
    1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ
  have hu : IsUnit X := hS.isUnit_one_sub_liftMatrixOp_comp_blockDiagScalarOp hδ
  have hsub : X z = liftMatrixOp M.B u := by
    change z - liftMatrixOp M.A (blockDiagScalarOp S δ z) = liftMatrixOp M.B u
    rw [← hw, hz, add_sub_cancel_left]
  have hz_eq : z = Ring.inverse X (liftMatrixOp M.B u) := by
    have hL := congrArg (fun v ↦ Ring.inverse X v) hsub
    have hinv : Ring.inverse X * X = 1 := Ring.inverse_mul_cancel X hu
    have hcomp : Ring.inverse X (X z) = z := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hinv]; rfl
    exact hcomp.symm.trans hL
  rw [hy, hw, hz_eq, DiscreteLFT.starProductOp_apply, add_comm]

/-- Existence and uniqueness of `ℓ₂` feedback solutions under `M.IsStable` and
`∀ i, ‖δ i‖ ≤ 1`. -/
theorem DiscreteLFT.IsStable.existsUnique_l2_solution
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable)
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} (hδ : ∀ i, ‖δ i‖ ≤ 1)
    (u : L2Signal U) :
    ∃! sol : L2Signal (Σ i, S i) × L2Signal (Σ i, S i) × L2Signal Y,
      sol.1 = liftMatrixOp M.A sol.2.1 + liftMatrixOp M.B u ∧
      sol.2.2 = liftMatrixOp M.C sol.2.1 + liftMatrixOp M.D u ∧
      sol.2.1 = blockDiagScalarOp S δ sol.1 ∧
      sol.2.2 = M.starProductOp δ u := by
  let X : L2Signal (Σ i, S i) →L[ℝ] L2Signal (Σ i, S i) :=
    1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ
  have hu : IsUnit X := hS.isUnit_one_sub_liftMatrixOp_comp_blockDiagScalarOp hδ
  let R := Ring.inverse X
  let z₀ : L2Signal (Σ i, S i) := R (liftMatrixOp M.B u)
  let w₀ : L2Signal (Σ i, S i) := blockDiagScalarOp S δ z₀
  let y₀ : L2Signal Y := M.starProductOp δ u
  refine ⟨(z₀, w₀, y₀), ⟨?_, ?_, rfl, rfl⟩, ?_⟩
  · dsimp only
    have hmul : X * R = 1 := Ring.mul_inverse_cancel X hu
    have hsub : z₀ - liftMatrixOp M.A w₀ = liftMatrixOp M.B u := by
      change X (R (liftMatrixOp M.B u)) = liftMatrixOp M.B u
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hmul]; rfl
    exact (eq_add_of_sub_eq hsub).trans (add_comm _ _)
  · dsimp only [y₀, w₀, z₀, R, X]; rw [DiscreteLFT.starProductOp_apply, add_comm]
  · rintro ⟨z, w, y⟩ ⟨hz, hy, hw, _⟩
    dsimp only at hz hy hw
    have hsub : X z = liftMatrixOp M.B u := by
      change z - liftMatrixOp M.A (blockDiagScalarOp S δ z) = liftMatrixOp M.B u
      rw [← hw, hz, add_sub_cancel_left]
    have hinv : R * X = 1 := Ring.inverse_mul_cancel X hu
    have hz_eq : z = z₀ := by
      have h1 : R (X z) = z := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, hinv]; rfl
      rw [← h1, hsub]
    have hw_eq : w = w₀ := by rw [hw, hz_eq]
    have hy_eq : y = y₀ := by
      rw [hy, hw_eq]; dsimp only [y₀, w₀, z₀, R, X]; rw [DiscreteLFT.starProductOp_apply, add_comm]
    exact Prod.ext hz_eq (Prod.ext hw_eq hy_eq)

private lemma blockDiagScalarOp_comp_pow_eq_sum
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (M : DiscreteLFT ι S U Y ℝ) (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) (k : ℕ) :
    blockDiagScalarOp S δ ∘L (liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ^ k =
      ∑ v : Fin (k + 1) → ι,
        liftMatrixOp (M.wordAFull (List.ofFn v)) ∘L
          liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v)) := by
  induction k with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, blockDiagScalarOp_def]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Equiv.sum_comp (Equiv.funUnique (Fin 1) ι).symm
        (fun v : Fin 1 → ι ↦ liftMatrixOp (M.wordAFull (List.ofFn v)) ∘L
          liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v))))
    simp [List.ofFn_succ]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ih,
      blockDiagScalarOp_def, ContinuousLinearMap.finsetSum_comp]
    simp_rw [ContinuousLinearMap.comp_finsetSum]
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    have hne : List.ofFn v ≠ [] := by simp
    let sn : Fin (k + 2) → ι := Fin.snoc (α := fun _ ↦ ι) v j
    have hofFn : List.ofFn sn = List.ofFn v ++ [j] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp [sn, Fin.snoc_castSucc, Fin.snoc_last]
    have hsn : Fin.snocEquiv (fun _ : Fin (k + 2) ↦ ι) (j, v) = sn := rfl
    rw [hsn, hofFn, M.wordAFull_append_singleton hne j, wordComposeScalarOp_append_singleton,
      liftScalarOp_comp, liftMatrixOp_mul, liftMatrixOp_mul]
    calc
      (liftMatrixOp (blockProjMat (S := S) (R := ℝ) j) ∘L liftScalarOp (Σ m, S m) (δ j)) ∘L
          liftMatrixOp M.A ∘L liftMatrixOp (M.wordAFull (List.ofFn v)) ∘L
            liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v))
        = liftMatrixOp (blockProjMat (S := S) (R := ℝ) j) ∘L
            ((liftScalarOp (Σ m, S m) (δ j) ∘L liftMatrixOp M.A) ∘L
              liftMatrixOp (M.wordAFull (List.ofFn v))) ∘L
            liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v)) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = liftMatrixOp (blockProjMat (S := S) (R := ℝ) j) ∘L
            (liftMatrixOp M.A ∘L (liftScalarOp (Σ m, S m) (δ j) ∘L
              liftMatrixOp (M.wordAFull (List.ofFn v)))) ∘L
            liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v)) := by
            rw [← liftMatrixOp_comp_liftScalarOp M.A (δ j)]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (liftMatrixOp (blockProjMat (S := S) (R := ℝ) j) ∘L liftMatrixOp M.A ∘L
            liftMatrixOp (M.wordAFull (List.ofFn v))) ∘L
            (liftScalarOp (Σ m, S m) (δ j) ∘L
              liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v))) := by
            rw [← liftMatrixOp_comp_liftScalarOp (M.wordAFull (List.ofFn v)) (δ j)]
            simp only [ContinuousLinearMap.comp_assoc]

/-- Exact homogeneous degree-`k` identity for `C ∘ Δ ∘ (A ∘ Δ)^k ∘ B` on `L2Signal`. -/
theorem DiscreteLFT.liftMatrixOp_C_comp_blockDiag_comp_pow_comp_B
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    (M : DiscreteLFT ι S U Y ℝ) (δ : ι → (ScalarL2 →L[ℝ] ScalarL2)) (k : ℕ) :
    liftMatrixOp M.C ∘L blockDiagScalarOp S δ ∘L
        ((liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ^ k) ∘L liftMatrixOp M.B =
      ∑ v : Fin (k + 1) → ι,
        liftMatrixOp (M.formalIO (List.ofFn v)) ∘L
          liftScalarOp U (wordComposeScalarOp δ (List.ofFn v)) := by
  rw [← ContinuousLinearMap.comp_assoc (blockDiagScalarOp S δ),
    blockDiagScalarOp_comp_pow_eq_sum]
  rw [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  conv_rhs => rw [M.formalIO_def, List.ofFn_succ]; dsimp only; rw [← List.ofFn_succ]
  rw [liftMatrixOp_mul, liftMatrixOp_mul]
  calc
    liftMatrixOp M.C ∘L
        (liftMatrixOp (M.wordAFull (List.ofFn v)) ∘L
          liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v))) ∘L
        liftMatrixOp M.B
      = (liftMatrixOp M.C ∘L liftMatrixOp (M.wordAFull (List.ofFn v))) ∘L
          (liftScalarOp (Σ m, S m) (wordComposeScalarOp δ (List.ofFn v)) ∘L
            liftMatrixOp M.B) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = ((liftMatrixOp M.C ∘L liftMatrixOp (M.wordAFull (List.ofFn v))) ∘L liftMatrixOp M.B) ∘L
          liftScalarOp U (wordComposeScalarOp δ (List.ofFn v)) := by
          rw [← liftMatrixOp_comp_liftScalarOp M.B (wordComposeScalarOp δ (List.ofFn v))]
          simp only [ContinuousLinearMap.comp_assoc]

private lemma hasSum_conj_op_series {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P_C P_Cinv X Δ_op : F →L[ℝ] F) (C_op : F →L[ℝ] G) (B_op : E →L[ℝ] F)
    (hLR : P_Cinv ∘L P_C = 1) (hRL : P_C ∘L P_Cinv = 1)
    (hlt : ‖P_C ∘L X ∘L P_Cinv‖ < 1)
    (T : ℕ → (E →L[ℝ] G))
    (hT : ∀ k : ℕ, C_op ∘L Δ_op ∘L (X ^ k) ∘L B_op = T k) :
    HasSum T (C_op ∘L Δ_op ∘L Ring.inverse (1 - X) ∘L B_op) ∧ Summable (fun k ↦ ‖T k‖) := by
  have hLR_mul : P_Cinv * P_C = 1 := by rw [ContinuousLinearMap.mul_def]; exact hLR
  have hRL_mul : P_C * P_Cinv = 1 := by rw [ContinuousLinearMap.mul_def]; exact hRL
  let Yc := P_C ∘L X ∘L P_Cinv
  have hYc_mul : Yc = P_C * X * P_Cinv := by
    dsimp only [Yc]; rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    exact (ContinuousLinearMap.comp_assoc P_C X P_Cinv).symm
  have h1Yc : 1 - Yc = P_C * (1 - X) * P_Cinv := by
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.one_def,
      hRL, ContinuousLinearMap.comp_assoc]
  have hYc_unit : IsUnit (1 - Yc) := isUnit_one_sub_of_norm_lt_one hlt
  have hinv_eq : Ring.inverse (1 - X) = P_Cinv ∘L Ring.inverse (1 - Yc) ∘L P_C := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← mul_assoc, h1Yc]
    exact ring_inverse_conj hLR_mul hRL_mul (h1Yc ▸ hYc_unit)
  let L : F →L[ℝ] G := C_op ∘L Δ_op ∘L P_Cinv
  let R : E →L[ℝ] F := P_C ∘L B_op
  have hgeom : HasSum (fun k : ℕ ↦ Yc ^ k) (Ring.inverse (1 - Yc)) :=
    hasSum_geom_series_inverse Yc hlt
  have hterm : ∀ k : ℕ, L ∘L (Yc ^ k) ∘L R = T k := fun k ↦ by
    rw [← hT k]
    have hpow : Yc ^ k = P_C * X ^ k * P_Cinv := by
      rw [hYc_mul]; exact conj_pow_ring hLR_mul hRL_mul k
    rw [hpow, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def]
    dsimp only [L, R]; simp only [ContinuousLinearMap.comp_assoc]
    iterate 2
      rw [← ContinuousLinearMap.comp_assoc P_Cinv P_C, hLR,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have hlim :
      L ∘L Ring.inverse (1 - Yc) ∘L R = C_op ∘L Δ_op ∘L Ring.inverse (1 - X) ∘L B_op := by
    rw [hinv_eq]; dsimp only [L, R]; simp only [ContinuousLinearMap.comp_assoc]
  have hsum : HasSum (fun k ↦ L ∘L (Yc ^ k) ∘L R) (L ∘L Ring.inverse (1 - Yc) ∘L R) :=
    ((ContinuousLinearMap.compL ℝ E F G L).comp
      ((ContinuousLinearMap.compL ℝ E F F).flip R)).hasSum hgeom
  simp_rw [hterm, hlim] at hsum
  refine ⟨hsum, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg Yc) hlt).mul_left (‖L‖ * ‖R‖))
  have hpow_norm : ‖Yc ^ k‖ ≤ ‖Yc‖ ^ k := by
    cases k with
    | zero => simpa [ContinuousLinearMap.one_def] using ContinuousLinearMap.norm_id_le
    | succ k => exact norm_pow_le' Yc (Nat.succ_pos k)
  rw [← hterm k]
  calc ‖L ∘L (Yc ^ k) ∘L R‖
      ≤ ‖L‖ * (‖Yc ^ k‖ * ‖R‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖L‖ * (‖Yc‖ ^ k * ‖R‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow_norm (norm_nonneg R)) (norm_nonneg L)
    _ = (‖L‖ * ‖R‖) * ‖Yc‖ ^ k := by ring

/-- Homogeneous degree-series convergence of `M.starProductOp δ` across the entire closed unit
operator ball `∀ i, ‖δ i‖ ≤ 1`. -/
theorem DiscreteLFT.IsStable.hasSum_starProductOp_degree
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable)
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} (hδ : ∀ i, ‖δ i‖ ≤ 1) :
    HasSum
        (fun k : ℕ ↦ ∑ v : Fin (k + 1) → ι,
          liftMatrixOp (M.formalIO (List.ofFn v)) ∘L
            liftScalarOp U (wordComposeScalarOp δ (List.ofFn v)))
        (liftMatrixOp M.C ∘L blockDiagScalarOp S δ ∘L
          Ring.inverse (1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L liftMatrixOp M.B) ∧
      Summable
        (fun k : ℕ ↦ ‖∑ v : Fin (k + 1) → ι,
          liftMatrixOp (M.formalIO (List.ofFn v)) ∘L
            liftScalarOp U (wordComposeScalarOp δ (List.ofFn v))‖) := by
  obtain ⟨C, hLR, hRL, hlt⟩ := stable_conj_l2_contraction hS hδ
  exact hasSum_conj_op_series
    (liftMatrixOp (Matrix.blockDiagonal' C))
    (liftMatrixOp (Matrix.blockDiagonal' (fun i ↦ (C i)⁻¹)))
    (liftMatrixOp M.A ∘L blockDiagScalarOp S δ) (blockDiagScalarOp S δ)
    (liftMatrixOp M.C) (liftMatrixOp M.B) hLR hRL hlt _
    (M.liftMatrixOp_C_comp_blockDiag_comp_pow_comp_B δ)

private lemma blockProjMat_norm_le_one
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] (k : ι) :
    ‖blockProjMat (S := S) (R := ℝ) k‖ ≤ 1 := by
  have hdiag : blockProjMat (S := S) (R := ℝ) k =
      Matrix.diagonal (fun p : Σ i, S i ↦ if p.1 = k then (1 : ℝ) else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hik : i = k <;> by_cases hij : (⟨i, a⟩ : Σ m, S m) = ⟨j, b⟩ <;>
      simp [blockProjMat_apply, hik, hij]
  rw [hdiag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p ↦ by
    by_cases h : p.1 = k <;> simp [h]

private lemma blockDiagonal'_mul_blockProjMat
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (D : ∀ i, Matrix (S i) (S i) ℝ) (k : ι) :
    Matrix.blockDiagonal' D * blockProjMat (S := S) (R := ℝ) k =
      blockProjMat (S := S) (R := ℝ) k * Matrix.blockDiagonal' D := by
  have hdiag : blockProjMat (S := S) (R := ℝ) k =
      Matrix.diagonal (fun p : Σ i, S i ↦ if p.1 = k then (1 : ℝ) else 0) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hik : i = k <;> by_cases hij : (⟨i, a⟩ : Σ m, S m) = ⟨j, b⟩ <;>
      simp [blockProjMat_apply, hik, hij]
  rw [hdiag]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij; simp [Matrix.blockDiagonal'_apply]
  · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hij]

private lemma norm_wordComposeScalarOp_le
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hδ : ∀ i, ‖δ i‖ ≤ ρ) (w : List ι) :
    ‖wordComposeScalarOp δ w‖ ≤ ρ ^ w.length := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [wordComposeScalarOp_nil, List.length_nil, pow_zero, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  | append_singleton w j ih =>
    rw [wordComposeScalarOp_append_singleton, List.length_append, List.length_singleton, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hδ j) ih (norm_nonneg _) hρ).trans_eq (mul_comm _ _))

/-- On a sufficiently small operator ball `∀ i, ‖δ i‖ < ρ`, the unordered noncommutative word
series over `List ι` is norm-summable and converges unconditionally to `M.starProductOp δ`
(`[Beck1999, Thm 4]`, `(eq:star1)`). -/
theorem DiscreteLFT.IsStable.exists_radius_hasSum_starProductOp_words
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    [Fintype U] [Fintype Y]
    {M : DiscreteLFT ι S U Y ℝ} (hS : M.IsStable) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ : ι → (ScalarL2 →L[ℝ] ScalarL2), (∀ i, ‖δ i‖ < ρ) →
      Summable (fun w : List ι ↦
        ‖liftMatrixOp (M.formalIO w) ∘L liftScalarOp U (wordComposeScalarOp δ w)‖) ∧
      HasSum (fun w : List ι ↦
        liftMatrixOp (M.formalIO w) ∘L liftScalarOp U (wordComposeScalarOp δ w))
        (M.starProductOp δ) := by
  obtain ⟨C, hC, _, _, hCinv, hnorm⟩ := hS.opNorm_conj_lt_one
  let Cblk := Matrix.blockDiagonal' C
  let Cinv := Cblk⁻¹
  let M_tilde : DiscreteLFT ι S U Y ℝ :=
    { A := Cblk * M.A * Cinv
      B := Cblk * M.B
      C := M.C * Cinv
      D := M.D }
  have hdet : ∀ i, IsUnit (C i).det := fun i ↦ (Matrix.isUnit_iff_isUnit_det (C i)).mp (hC i).1
  have hLR_blk : Cinv * Cblk = 1 := by
    dsimp only [Cinv, Cblk]; rw [hCinv, ← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.nonsing_inv_mul (C i) (hdet i)]; exact Matrix.blockDiagonal'_one
  have hRL_blk : Cblk * Cinv = 1 := by
    dsimp only [Cinv, Cblk]; rw [hCinv, ← Matrix.blockDiagonal'_mul]
    simp only [fun i ↦ Matrix.mul_nonsing_inv (C i) (hdet i)]; exact Matrix.blockDiagonal'_one
  have hword_conj : ∀ (i : ι) (rest : List ι),
      M_tilde.wordAFull (i :: rest) = Cblk * M.wordAFull (i :: rest) * Cinv := fun i rest ↦ by
    have hfold : ∀ (l : List ι) (acc : Matrix (Σ k, S k) (Σ k, S k) ℝ),
        l.foldl (fun a k ↦ blockProjMat k * M_tilde.A * a) (Cblk * acc * Cinv) =
          Cblk * l.foldl (fun a k ↦ blockProjMat k * M.A * a) acc * Cinv := fun l ↦ by
      induction l with
      | nil => intro acc; rfl
      | cons k l ih =>
        intro acc
        simp only [List.foldl_cons]
        have hstep : blockProjMat (S := S) (R := ℝ) k * M_tilde.A * (Cblk * acc * Cinv) =
            Cblk * (blockProjMat (S := S) (R := ℝ) k * M.A * acc) * Cinv := by
          dsimp only [M_tilde]
          calc blockProjMat (S := S) (R := ℝ) k * (Cblk * M.A * Cinv) * (Cblk * acc * Cinv)
              = (blockProjMat (S := S) (R := ℝ) k * Cblk) * M.A * (Cinv * Cblk) * acc * Cinv := by
                  simp only [Matrix.mul_assoc]
            _ = (Cblk * blockProjMat (S := S) (R := ℝ) k) * M.A * 1 * acc * Cinv := by
                  rw [blockDiagonal'_mul_blockProjMat, hLR_blk]
            _ = Cblk * (blockProjMat (S := S) (R := ℝ) k * M.A * acc) * Cinv := by
                  rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        rw [hstep, ih]
    rw [M_tilde.wordAFull_def, M.wordAFull_def]
    have hPi : Cblk * blockProjMat (S := S) (R := ℝ) i * Cinv =
        blockProjMat (S := S) (R := ℝ) i := by
      rw [blockDiagonal'_mul_blockProjMat, Matrix.mul_assoc, hRL_blk, Matrix.mul_one]
    simpa [hPi] using hfold rest (blockProjMat i)
  have hword_norm :
      ∀ (i : ι) (rest : List ι), ‖M_tilde.wordAFull (i :: rest)‖ ≤ 1 := fun i rest ↦ by
    have hfold : ∀ (l : List ι) (acc : Matrix (Σ k, S k) (Σ k, S k) ℝ), ‖acc‖ ≤ 1 →
        ‖l.foldl (fun a k ↦ blockProjMat k * M_tilde.A * a) acc‖ ≤ 1 := fun l ↦ by
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons k l ih =>
        intro acc hacc
        refine ih _ ?_
        calc
          ‖blockProjMat k * M_tilde.A * acc‖
            ≤ ‖blockProjMat k * M_tilde.A‖ * ‖acc‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (‖blockProjMat k‖ * ‖M_tilde.A‖) * ‖acc‖ :=
              mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg acc)
          _ ≤ (1 * 1) * 1 :=
              mul_le_mul (mul_le_mul (blockProjMat_norm_le_one k) hnorm.le (norm_nonneg _)
                zero_le_one) hacc (norm_nonneg _) (by positivity)
          _ = 1 := by norm_num
    rw [M_tilde.wordAFull_def]; exact hfold rest (blockProjMat i) (blockProjMat_norm_le_one i)
  let K : ℝ := ‖liftMatrixOp M_tilde.C‖ * ‖liftMatrixOp M_tilde.B‖
  let K₀ : ℝ := max ‖liftMatrixOp M.D‖ K
  have hK₀ : 0 ≤ K₀ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hformal_cons : ∀ (i : ι) (rest : List ι),
      M.formalIO (i :: rest) = M_tilde.C * M_tilde.wordAFull (i :: rest) * M_tilde.B := by
    intro i rest
    rw [M.formalIO_def, hword_conj i rest]
    dsimp only [M_tilde]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Cinv Cblk (M.wordAFull (i :: rest) * _), hLR_blk, Matrix.one_mul,
      ← Matrix.mul_assoc Cinv Cblk M.B, hLR_blk, Matrix.one_mul]
  have hformal_le : ∀ w : List ι, w ≠ [] → ‖liftMatrixOp (M.formalIO w)‖ ≤ K := fun w hw ↦ by
    obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hw
    rw [hformal_cons i rest, liftMatrixOp_mul, liftMatrixOp_mul]
    calc
      ‖liftMatrixOp M_tilde.C ∘L liftMatrixOp (M_tilde.wordAFull (i :: rest)) ∘L
          liftMatrixOp M_tilde.B‖
        ≤ ‖liftMatrixOp M_tilde.C‖ *
            (‖liftMatrixOp (M_tilde.wordAFull (i :: rest))‖ * ‖liftMatrixOp M_tilde.B‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖liftMatrixOp M_tilde.C‖ * (1 * ‖liftMatrixOp M_tilde.B‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              ((norm_liftMatrixOp_le _).trans (hword_norm i rest)) (norm_nonneg _))
            (norm_nonneg _)
      _ = K := by ring
  let ρ : ℝ := min 1 ((2 * ((Fintype.card ι : ℝ) + 1))⁻¹)
  have hρ_pos : 0 < ρ := lt_min one_pos (inv_pos.mpr (by positivity))
  have hcard_mul_ρ : (Fintype.card ι : ℝ) * ρ ≤ 1 / 2 := by
    have hne : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
    calc (Fintype.card ι : ℝ) * ρ
        ≤ (Fintype.card ι : ℝ) * (2 * ((Fintype.card ι : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ ((Fintype.card ι : ℝ) + 1) * (2 * ((Fintype.card ι : ℝ) + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [hne]
  refine ⟨ρ, hρ_pos, fun δ hδ ↦ ?_⟩
  have hδ1 : ∀ i, ‖δ i‖ ≤ 1 := fun i ↦ (hδ i).le.trans (min_le_left _ _)
  let f : List ι → (L2Signal U →L[ℝ] L2Signal Y) := fun w ↦
    liftMatrixOp (M.formalIO w) ∘L liftScalarOp U (wordComposeScalarOp δ w)
  let e : (Σ n : ℕ, Fin n → ι) ≃ List ι := List.equivSigmaTuple.symm
  have hf_norm_le : ∀ (n : ℕ) (v : Fin n → ι), ‖f (List.ofFn v)‖ ≤ ρ ^ n * K₀ := fun n v ↦ by
    cases n with
    | zero =>
      have hnil : List.ofFn v = [] := List.ofFn_zero
      simp only [f, hnil, M.formalIO_nil, wordComposeScalarOp_nil, pow_zero, one_mul]
      rw [liftScalarOp_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
      exact le_max_left _ _
    | succ k =>
      have hne : List.ofFn v ≠ [] := by simp
      have hlen : (List.ofFn v).length = k + 1 := by simp
      calc ‖f (List.ofFn v)‖
          ≤ ‖liftMatrixOp (M.formalIO (List.ofFn v))‖ *
              ‖liftScalarOp U (wordComposeScalarOp δ (List.ofFn v))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ K * (ρ ^ (k + 1)) :=
            mul_le_mul (hformal_le _ hne)
              ((norm_liftScalarOp_le U _).trans
                ((norm_wordComposeScalarOp_le hρ_pos.le (fun i ↦ (hδ i).le) _).trans_eq
                  (by rw [hlen])))
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ K₀ * (ρ ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ_pos.le _)
        _ = ρ ^ (k + 1) * K₀ := mul_comm _ _
  have hs_norm_sigma : Summable (fun q : Σ n : ℕ, Fin n → ι ↦ ‖f (e q)‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    refine Summable.of_nonneg_of_le (fun n ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_right K₀)
    rw [tsum_fintype]
    calc ∑ v : Fin n → ι, ‖f (List.ofFn v)‖
        ≤ ∑ _ : Fin n → ι, ρ ^ n * K₀ := Finset.sum_le_sum fun v _ ↦ hf_norm_le n v
      _ = ((Fintype.card ι : ℝ) * ρ) ^ n * K₀ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_assoc]
      _ ≤ (1 / 2 : ℝ) ^ n * K₀ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hρ_pos.le) hcard_mul_ρ n) hK₀
  have hs_sigma : Summable (fun q : Σ n : ℕ, Fin n → ι ↦ f (e q)) :=
    Summable.of_norm hs_norm_sigma
  refine ⟨(Equiv.summable_iff e).mp hs_norm_sigma, ?_⟩
  let g : ℕ → (L2Signal U →L[ℝ] L2Signal Y) := fun n ↦ ∑ v : Fin n → ι, f (e ⟨n, v⟩)
  have hg_succ : ∀ k : ℕ,
      g (k + 1) =
        ∑ v : Fin (k + 1) → ι,
          liftMatrixOp (M.formalIO (List.ofFn v)) ∘L
            liftScalarOp U (wordComposeScalarOp δ (List.ofFn v)) := fun k ↦ rfl
  have hg0 : g 0 = liftMatrixOp M.D := by
    simp only [g, e, f, Fintype.sum_unique, List.equivSigmaTuple_symm_apply, List.ofFn_zero,
      M.formalIO_nil, wordComposeScalarOp_nil]
    rw [liftScalarOp_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  have hg_sum : HasSum g (M.starProductOp δ) := by
    have hdeg' : HasSum (fun k : ℕ ↦ g (k + 1))
        (liftMatrixOp M.C ∘L blockDiagScalarOp S δ ∘L
          Ring.inverse (1 - liftMatrixOp M.A ∘L blockDiagScalarOp S δ) ∘L liftMatrixOp M.B) := by
      simpa only [hg_succ] using (hS.hasSum_starProductOp_degree hδ1).1
    have hshift := (hasSum_nat_add_iff (f := g) 1).mp hdeg'
    simpa [hg0, DiscreteLFT.starProductOp_def, add_comm] using hshift
  exact (Equiv.hasSum_iff e).mp
    (HasSum.sigma_of_hasSum hg_sum (fun n ↦ hasSum_fintype _) hs_sigma)

/-- Minimal/stable realization invariance of `starProductOp` on the closed unit operator ball. -/
theorem DiscreteLFT.IsStable.starProductOp_eq_of_formalIO_eq
    {S₁ : ι → Type u₂} {S₂ : ι → Type*}
    [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S₁ i)] [∀ i, DecidableEq (S₁ i)]
    [∀ i, Fintype (S₂ i)] [∀ i, DecidableEq (S₂ i)]
    [Fintype U] [Fintype Y]
    {M₁ : DiscreteLFT ι S₁ U Y ℝ} {M₂ : DiscreteLFT ι S₂ U Y ℝ}
    (hS₁ : M₁.IsStable) (hS₂ : M₂.IsStable) (hIO : M₁.formalIO = M₂.formalIO)
    {δ : ι → (ScalarL2 →L[ℝ] ScalarL2)} (hδ : ∀ i, ‖δ i‖ ≤ 1) :
    M₁.starProductOp δ = M₂.starProductOp δ := by
  have h1 := (hS₁.hasSum_starProductOp_degree hδ).1
  have h2 := (hS₂.hasSum_starProductOp_degree hδ).1
  have hsum :
      liftMatrixOp M₁.C ∘L blockDiagScalarOp S₁ δ ∘L
          Ring.inverse (1 - liftMatrixOp M₁.A ∘L blockDiagScalarOp S₁ δ) ∘L liftMatrixOp M₁.B =
        liftMatrixOp M₂.C ∘L blockDiagScalarOp S₂ δ ∘L
          Ring.inverse (1 - liftMatrixOp M₂.A ∘L blockDiagScalarOp S₂ δ) ∘L liftMatrixOp M₂.B := by
    simp_rw [hIO] at h1
    exact h1.unique h2
  have hD : M₁.D = M₂.D := by simpa using congrFun hIO []
  rw [DiscreteLFT.starProductOp_def, DiscreteLFT.starProductOp_def, hD, hsum]

end WellPosednessAndStarProduct

/-! ### 3. Base-case and sharpness witnesses -/

section Witnesses

private noncomputable def kalmanRedEx :
    DiscreteLFT (Fin 1) (fun _ ↦ Fin 2) (Fin 1) (Fin 1) ℝ where
  A := Matrix.of fun p q ↦ if p.2 = 0 ∧ q.2 = 0 then (1 / 2 : ℝ) else 0
  B := Matrix.of fun p _ ↦ if p.2 = 0 then (1 : ℝ) else 0
  C := Matrix.of fun _ q ↦ if q.2 = 0 then (1 : ℝ) else 0
  D := 0

private noncomputable def kalmanMinEx :
    DiscreteLFT (Fin 1) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℝ where
  A := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
  B := Matrix.of fun _ _ ↦ (1 : ℝ)
  C := Matrix.of fun _ _ ↦ (1 : ℝ)
  D := 0

private lemma kalmanRedEx_isStable : kalmanRedEx.IsStable := by
  rw [DiscreteLFT.isStable_iff_forall_dotProduct_lt]
  refine ⟨1, fun _ ↦ Matrix.PosDef.one, fun x hx ↦ ?_⟩
  have h1 :
      x ⬝ᵥ (Matrix.blockDiagonal' (1 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) =
        x ⟨0, 0⟩ ^ 2 + x ⟨0, 1⟩ ^ 2 := by
    simp [Matrix.blockDiagonal'_one, dotProduct, Fintype.sum_sigma, Fin.sum_univ_two]
    ring
  have h2 :
      (kalmanRedEx.A *ᵥ x) ⬝ᵥ
        (Matrix.blockDiagonal' (1 : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          (kalmanRedEx.A *ᵥ x)) = (1 / 4 : ℝ) * x ⟨0, 0⟩ ^ 2 := by
    simp [Matrix.blockDiagonal'_one, dotProduct, Matrix.mulVec, Fintype.sum_sigma,
      Fin.sum_univ_two, kalmanRedEx]
    ring
  rw [h1, h2]
  have hne : x ⟨0, 0⟩ ≠ 0 ∨ x ⟨0, 1⟩ ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    ext ⟨i, a⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    fin_cases a <;> [exact h.1; exact h.2]
  rcases hne with h0 | h1p
  · have : 0 < x ⟨0, 0⟩ ^ 2 := sq_pos_of_ne_zero h0
    nlinarith [sq_nonneg (x ⟨0, 1⟩)]
  · have : 0 < x ⟨0, 1⟩ ^ 2 := sq_pos_of_ne_zero h1p
    nlinarith [sq_nonneg (x ⟨0, 0⟩)]

private lemma kalmanMinEx_isStable : kalmanMinEx.IsStable := by
  rw [DiscreteLFT.isStable_iff_forall_dotProduct_lt]
  refine ⟨1, fun _ ↦ Matrix.PosDef.one, fun x hx ↦ ?_⟩
  have h1 :
      x ⬝ᵥ (Matrix.blockDiagonal' (1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x) =
        x ⟨0, 0⟩ ^ 2 := by
    simp [Matrix.blockDiagonal'_one, dotProduct, Fintype.sum_sigma]
    ring
  have h2 :
      (kalmanMinEx.A *ᵥ x) ⬝ᵥ
        (Matrix.blockDiagonal' (1 : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
          (kalmanMinEx.A *ᵥ x)) = (1 / 4 : ℝ) * x ⟨0, 0⟩ ^ 2 := by
    simp [Matrix.blockDiagonal'_one, dotProduct, Matrix.mulVec, Fintype.sum_sigma, kalmanMinEx]
    ring
  rw [h1, h2]
  have h0 : x ⟨0, 0⟩ ≠ 0 := fun hz ↦ hx <| by
    ext ⟨i, a⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : a = 0 := Subsingleton.elim a 0
    exact hz
  exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero h0) (by norm_num)

private lemma kalmanRedEx_obsWord (w : List (Fin 1)) (a : Fin 2) :
    kalmanRedEx.obsWord 0 w 0 a = if a = 0 then (1 / 2 : ℝ) ^ w.length else 0 := by
  induction w generalizing a with
  | nil => fin_cases a <;> simp [kalmanRedEx]
  | cons k w ih =>
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [kalmanRedEx.obsWord_cons, Matrix.mul_apply, Fin.sum_univ_two, ih 0, ih 1]
    fin_cases a <;> simp [kalmanRedEx, pow_succ]

private lemma kalmanMinEx_obsWord (w : List (Fin 1)) :
    kalmanMinEx.obsWord 0 w 0 0 = (1 / 2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [kalmanMinEx]
  | cons k w ih =>
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rw [kalmanMinEx.obsWord_cons, Matrix.mul_apply, Fin.sum_univ_one, ih]
    simp [kalmanMinEx, pow_succ]

/-- Concrete 2-state 1-block reducible stable LFT witness with a minimal `1`-state Kalman
reduction sharing `formalIO` and well-posed `starProductOp` on `0.5 • shiftL2`. -/
theorem exists_kalman_stable_l2_witness :
    ∃ (M : DiscreteLFT (Fin 1) (fun _ ↦ Fin 2) (Fin 1) (Fin 1) ℝ)
      (M_red : DiscreteLFT (Fin 1) (fun _ ↦ Fin 1) (Fin 1) (Fin 1) ℝ),
      M.dim = 2 ∧ M_red.dim = 1 ∧
      ¬ M.IsReachable ∧ ¬ M.IsObservable ∧ ¬ M.IsMinimal ∧
      M.IsStable ∧ M_red.IsMinimal ∧ M_red.IsStable ∧ M_red.formalIO = M.formalIO ∧
      let δ : Fin 1 → (ScalarL2 →L[ℝ] ScalarL2) := fun _ ↦ (1 / 2 : ℝ) • shiftL2
      (∀ i, ‖δ i‖ ≤ 1) ∧
      IsUnit (1 - liftMatrixOp M.A ∘L blockDiagScalarOp (fun _ ↦ Fin 2) δ) ∧
      IsUnit (1 - liftMatrixOp M_red.A ∘L blockDiagScalarOp (fun _ ↦ Fin 1) δ) ∧
      M.starProductOp δ = M_red.starProductOp δ := by
  have hnotR : ¬ kalmanRedEx.IsReachable := by
    intro hR
    rw [kalmanRedEx.isReachable_iff_forall_vecMul_eq_zero] at hR
    let v : Fin 2 → ℝ := fun a ↦ if a = 1 then 1 else 0
    have hv : ∀ w : List (Fin 1), v ᵥ* kalmanRedEx.reachWord w 0 = 0 := fun w ↦ by
      cases w using List.reverseRecOn with
      | nil =>
        ext u; simp [Matrix.vecMul, dotProduct, v, kalmanRedEx]
      | append_singleton w k =>
        obtain rfl : k = 0 := Subsingleton.elim k 0
        ext u
        rw [kalmanRedEx.reachWord_append_singleton]
        simp [Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, v, kalmanRedEx]
    simpa [v] using congrFun (hR 0 v hv) 1
  have hnotO : ¬ kalmanRedEx.IsObservable := by
    intro hO
    rw [kalmanRedEx.isObservable_iff_forall_mulVec_eq_zero] at hO
    let x : Fin 2 → ℝ := fun a ↦ if a = 1 then 1 else 0
    have hx : ∀ w : List (Fin 1), kalmanRedEx.obsWord 0 w *ᵥ x = 0 := fun w ↦ by
      ext y
      obtain rfl : y = 0 := Subsingleton.elim y 0
      simp [Matrix.mulVec, dotProduct, x, kalmanRedEx_obsWord w]
    simpa [x] using congrFun (hO 0 x hx) 1
  have hredR : kalmanMinEx.IsReachable := by
    rw [kalmanMinEx.isReachable_iff_forall_vecMul_eq_zero]
    intro j v hv
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have h0 := congrFun (hv []) 0
    ext a
    obtain rfl : a = 0 := Subsingleton.elim a 0
    simpa [Matrix.vecMul, dotProduct, kalmanMinEx] using h0
  have hredO : kalmanMinEx.IsObservable := by
    rw [kalmanMinEx.isObservable_iff_forall_mulVec_eq_zero]
    intro i x hx
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have h0 := congrFun (hx []) 0
    ext a
    obtain rfl : a = 0 := Subsingleton.elim a 0
    simpa [Matrix.mulVec, dotProduct, kalmanMinEx] using h0
  have hIO : kalmanMinEx.formalIO = kalmanRedEx.formalIO := by
    funext w
    cases w with
    | nil => simp [kalmanMinEx, kalmanRedEx]
    | cons i rest =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      ext y u
      obtain rfl : y = 0 := Subsingleton.elim y 0
      obtain rfl : u = 0 := Subsingleton.elim u 0
      rw [kalmanMinEx.formalIO_cons_eq_obsWord_mul_blockB,
        kalmanRedEx.formalIO_cons_eq_obsWord_mul_blockB, Matrix.mul_apply, Matrix.mul_apply,
        Fin.sum_univ_one, Fin.sum_univ_two, kalmanMinEx_obsWord, kalmanRedEx_obsWord]
      simp [kalmanMinEx, kalmanRedEx]
  let δ : Fin 1 → (ScalarL2 →L[ℝ] ScalarL2) := fun _ ↦ (1 / 2 : ℝ) • shiftL2
  have hδ : ∀ i, ‖δ i‖ ≤ 1 := fun _ ↦ by
    calc ‖(1 / 2 : ℝ) • shiftL2‖
        = |(1 / 2 : ℝ)| * ‖shiftL2‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (1 / 2 : ℝ) * 1 := by
          rw [abs_of_nonneg (by norm_num)]
          exact mul_le_mul_of_nonneg_left norm_shiftL2_le (by norm_num)
      _ ≤ 1 := by norm_num
  refine ⟨kalmanRedEx, kalmanMinEx, by simp [DiscreteLFT.dim_def], by simp [DiscreteLFT.dim_def],
    hnotR, hnotO, fun hm ↦ hnotR ((kalmanRedEx.isMinimal_iff_isReachable_and_isObservable).mp hm).1,
    kalmanRedEx_isStable,
    (kalmanMinEx.isMinimal_iff_isReachable_and_isObservable).mpr ⟨hredR, hredO⟩,
    kalmanMinEx_isStable, hIO, hδ,
    kalmanRedEx_isStable.isUnit_one_sub_liftMatrixOp_comp_blockDiagScalarOp hδ,
    kalmanMinEx_isStable.isUnit_one_sub_liftMatrixOp_comp_blockDiagScalarOp hδ,
    kalmanRedEx_isStable.starProductOp_eq_of_formalIO_eq kalmanMinEx_isStable hIO.symm hδ⟩

private def h4Entry (i j : Fin 4) : ℝ :=
  if ((i.1 / 2) * (j.1 / 2) + (i.1 % 2) * (j.1 % 2)) % 2 = 0 then 1 else -1

private lemma abs_h4Entry (i j : Fin 4) : |h4Entry i j| = 1 := by
  dsimp only [h4Entry]; split_ifs <;> norm_num

private noncomputable def hadamardLFT :
    DiscreteLFT (Fin 4) (fun _ ↦ Unit) (Fin 1) (Fin 1) ℝ where
  A := Matrix.of fun p q ↦ (9 / 20 : ℝ) * h4Entry p.1 q.1
  B := Matrix.of fun _ _ ↦ (1 : ℝ)
  C := Matrix.of fun _ _ ↦ (1 : ℝ)
  D := 0

private lemma hadamardLFT_isStable : hadamardLFT.IsStable := by
  rw [DiscreteLFT.isStable_iff]
  refine ⟨1, fun _ ↦ Matrix.PosDef.one, ?_⟩
  have hmat :
      Matrix.blockDiagonal' (1 : Fin 4 → Matrix Unit Unit ℝ) -
        hadamardLFT.Aᵀ * Matrix.blockDiagonal' (1 : Fin 4 → Matrix Unit Unit ℝ) *
          hadamardLFT.A = (19 / 100 : ℝ) • 1 := by
    rw [Matrix.blockDiagonal'_one, Matrix.mul_one]
    ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.mul_apply, Fintype.sum_sigma]
    simp_rw [Fintype.sum_unique, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [hadamardLFT, h4Entry] <;> norm_num
  rw [hmat]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · change ((19 / 100 : ℝ) • (1 : Matrix (Σ _ : Fin 4, Unit) (Σ _ : Fin 4, Unit) ℝ))ᴴ = _
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul, Matrix.transpose_one]
  · have hpos : 0 < x ⬝ᵥ x := by
      have hne : ∃ p : Σ _ : Fin 4, Unit, x p ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      obtain ⟨p₀, hp₀⟩ := hne
      have hdot : x ⬝ᵥ x = ∑ p : Σ _ : Fin 4, Unit, x p ^ 2 := by simp [dotProduct, sq]
      rw [hdot]
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hp₀)
        (Finset.single_le_sum (fun p _ ↦ sq_nonneg (x p)) (Finset.mem_univ p₀))
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_pos (by norm_num : (0 : ℝ) < 19 / 100) hpos

private lemma abs_hadamardLFT_obsWord (i : Fin 4) (w : List (Fin 4)) :
    |hadamardLFT.obsWord i w 0 ()| = (9 / 20 : ℝ) ^ w.length := by
  induction w generalizing i with
  | nil => simp [hadamardLFT]
  | cons k w ih =>
    rw [hadamardLFT.obsWord_cons, Matrix.mul_apply, Fintype.sum_unique, abs_mul, ih k,
      List.length_cons, pow_succ]
    simp [hadamardLFT, abs_mul, abs_h4Entry]
    norm_num

private lemma abs_hadamardLFT_formalIO (w : List (Fin 4)) (hw : w ≠ []) :
    |hadamardLFT.formalIO w 0 0| = (9 / 20 : ℝ) ^ (w.length - 1) := by
  obtain ⟨i, rest, rfl⟩ := List.exists_cons_of_ne_nil hw
  rw [hadamardLFT.formalIO_cons_eq_obsWord_mul_blockB, Matrix.mul_apply, Fintype.sum_unique]
  simpa [hadamardLFT] using abs_hadamardLFT_obsWord i rest

private lemma not_summable_abs_hadamardLFT_formalIO :
    ¬ Summable (fun w : List (Fin 4) ↦ |hadamardLFT.formalIO w 0 0|) := by
  intro hs
  let e : (Σ n : ℕ, Fin n → Fin 4) ≃ List (Fin 4) := List.equivSigmaTuple.symm
  have hs_sigma := ((summable_sigma_of_nonneg (fun _ ↦ abs_nonneg _)).mp
    ((Equiv.summable_iff e).mpr hs)).2
  let g : ℕ → ℝ := fun n ↦ ∑' v : Fin n → Fin 4, |hadamardLFT.formalIO (List.ofFn v) 0 0|
  have htend : Filter.Tendsto (fun k : ℕ ↦ g (k + 1)) Filter.atTop (nhds 0) :=
    (Summable.tendsto_atTop_zero hs_sigma).comp (Filter.tendsto_add_atTop_nat 1)
  have hge4 : ∀ k : ℕ, (4 : ℝ) ≤ g (k + 1) := fun k ↦ by
    have hg_eq : g (k + 1) = (4 : ℝ) * (9 / 5 : ℝ) ^ k := by
      dsimp only [g]
      rw [tsum_fintype]
      have hterm : ∀ v : Fin (k + 1) → Fin 4,
          |hadamardLFT.formalIO (List.ofFn v) 0 0| = (9 / 20 : ℝ) ^ k := fun v ↦ by
        rw [abs_hadamardLFT_formalIO _ (by simp), List.length_ofFn, Nat.add_sub_cancel]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [pow_succ', mul_assoc (4 : ℝ), ← mul_pow]
      norm_num
    rw [hg_eq]
    have h1 : (1 : ℝ) ≤ (9 / 5 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hle : (4 : ℝ) ≤ 0 := ge_of_tendsto htend (Filter.Eventually.of_forall hge4)
  norm_num at hle

/-- Explicit 4-block Hadamard sharpness witness (`A = (9/20) • H₄`): `M.IsStable` holds (so
`hasSum_evalConst_degree` and `hasSum_starProductOp_degree` converge everywhere on the closed unit
polydisc/operator ball), yet at `p = fun _ ↦ 1` and `δ = fun _ ↦ 1`, the unordered noncommutative
word series fails to be summable. -/
theorem exists_hadamard_word_series_sharpness :
    ∃ M : DiscreteLFT (Fin 4) (fun _ ↦ Unit) (Fin 1) (Fin 1) ℝ,
      M.IsStable ∧
      (∀ w : List (Fin 4), w ≠ [] → (9 / 20 : ℝ) ^ (w.length - 1) ≤ ‖M.formalIO w‖) ∧
      (∀ p : Fin 4 → ℝ, (∀ i, |p i| ≤ 1) →
        HasSum
          (fun k : ℕ ↦ ∑ v : Fin (k + 1) → Fin 4,
            (∏ r : Fin (k + 1), p (v r)) • M.formalIO (List.ofFn v))
          (M.C * deltaConst (fun _ ↦ Unit) p *
            (1 - M.A * deltaConst (fun _ ↦ Unit) p)⁻¹ * M.B)) ∧
      ¬ Summable (fun w : List (Fin 4) ↦
        if w = [] then 0 else (w.map (fun _ : Fin 4 ↦ (1 : ℝ))).prod • M.formalIO w) ∧
      ¬ Summable (fun w : List (Fin 4) ↦
        liftMatrixOp (M.formalIO w) ∘L
          liftScalarOp (Fin 1) (wordComposeScalarOp (fun _ : Fin 4 ↦ 1) w)) := by
  refine ⟨hadamardLFT, hadamardLFT_isStable, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [← abs_hadamardLFT_formalIO w hw, ← Real.norm_eq_abs]
    exact Matrix.norm_apply_le_l2_opNorm (hadamardLFT.formalIO w) 0 0
  · intro p hp
    exact (hadamardLFT_isStable.hasSum_evalConst_degree hp).1
  · intro hs
    let eval00 : Matrix (Fin 1) (Fin 1) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun X ↦ X 0 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1 fun X ↦ by
          rw [one_mul, Real.norm_eq_abs]
          exact Matrix.norm_apply_le_l2_opNorm X 0 0
    have hs00 : Summable (fun w : List (Fin 4) ↦
        (if w = [] then (0 : Matrix (Fin 1) (Fin 1) ℝ)
          else (w.map (fun _ : Fin 4 ↦ (1 : ℝ))).prod • hadamardLFT.formalIO w) 0 0) :=
      eval00.summable hs
    have hs_abs : Summable (fun w : List (Fin 4) ↦ |hadamardLFT.formalIO w 0 0|) := by
      refine hs00.abs.congr fun w ↦ ?_
      by_cases hw : w = []
      · subst hw; simp [hadamardLFT]
      · simp [hw]
    exact not_summable_abs_hadamardLFT_formalIO hs_abs
  · intro hs
    let u₀ : L2Signal (Fin 1) := L2Signal.single 0 (lp.single 2 0 (1 : ℝ))
    let ψ : (L2Signal (Fin 1) →L[ℝ] L2Signal (Fin 1)) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun T ↦ ((T u₀) 0) 0
          map_add' := fun T₁ T₂ ↦ rfl
          map_smul' := fun c T ↦ rfl }
        ‖u₀‖ fun T ↦ by
          have h1 : ‖((T u₀) 0) 0‖ ≤ ‖(T u₀) 0‖ := PiLp.norm_apply_le ((T u₀) 0) 0
          have h2 : ‖(T u₀) 0‖ ≤ ‖T u₀‖ := lp.norm_apply_le_norm two_ne_zero (T u₀) 0
          change ‖((T u₀) 0) 0‖ ≤ ‖u₀‖ * ‖T‖
          exact ((h1.trans h2).trans (T.le_opNorm u₀)).trans_eq (mul_comm _ _)
    have hword1 : ∀ w : List (Fin 4),
        wordComposeScalarOp (fun _ : Fin 4 ↦ (1 : ScalarL2 →L[ℝ] ScalarL2)) w = 1 := fun w ↦ by
      induction w using List.reverseRecOn with
      | nil => simp
      | append_singleton w j ih =>
        rw [wordComposeScalarOp_append_singleton, ih, ContinuousLinearMap.one_def,
          ContinuousLinearMap.id_comp]
    have hu₀ : (u₀ 0).ofLp 0 = 1 := by
      simp [u₀, EuclideanSpace.single]
    have hψ : ∀ w : List (Fin 4),
        ψ (liftMatrixOp (hadamardLFT.formalIO w) ∘L
          liftScalarOp (Fin 1) (wordComposeScalarOp (fun _ : Fin 4 ↦ 1) w)) =
          hadamardLFT.formalIO w 0 0 := fun w ↦ by
      have hsc : liftScalarOp (Fin 1)
          (wordComposeScalarOp (fun _ : Fin 4 ↦ (1 : ScalarL2 →L[ℝ] ScalarL2)) w) = 1 := by
        rw [hword1 w, liftScalarOp_one]
      change ((liftMatrixOp (hadamardLFT.formalIO w) (liftScalarOp (Fin 1) _ u₀)) 0) 0 = _
      rw [hsc]
      change ((liftMatrixOp (hadamardLFT.formalIO w) u₀) 0) 0 = _
      simp [Matrix.mulVec, dotProduct, hu₀]
    have hs_abs : Summable (fun w : List (Fin 4) ↦ |hadamardLFT.formalIO w 0 0|) :=
      ((ψ.summable hs).congr hψ).abs
    exact not_summable_abs_hadamardLFT_formalIO hs_abs

end Witnesses

end RobustControl
