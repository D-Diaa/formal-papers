module

public import PaperLib.Optimization.TrustRegion.SteihaugCG

/-!
# Preconditioned Safeguarded Steihaug–Toint Conjugate Gradient

Layer 3 formalization of block-diagonal and subspace-projected preconditioners together with the
preconditioned safeguarded Steihaug–Toint truncated conjugate gradient (PCG / preconditioned sCG)
method for minimizing `p ↦ quadObj g H p = ⟪g, p⟫ + (1 / 2) * ⟪p, H p⟫` over an arbitrary closed
convex trust-region domain `S : Set E` (containing `0`) in a real inner product space `E`.

## Main declarations

- **Block- and coordinate-diagonal operators**: `Optimization.blockDiagCLM` (`_def`, `_apply`,
  `_id`, `_comp`), `Optimization.inner_blockDiagCLM`, `Optimization.isSymmetric_blockDiagCLM_iff`,
  `Optimization.isSymmetric_blockDiagCLM`, `Optimization.coercive_blockDiagCLM_iff`,
  `Optimization.coercive_blockDiagCLM`, `Optimization.coordDiagCLM` (`_def`, `_apply`, `_one`,
  `_comp`), `Optimization.inner_coordDiagCLM`, `Optimization.isSymmetric_coordDiagCLM`,
  `Optimization.coercive_coordDiagCLM_iff`, `Optimization.coercive_coordDiagCLM`.
- **Subspace-projected preconditioner**: `Optimization.precondReducedCLM` (`_def`, `_apply`,
  `_mem`, `_id`, `_top`), `Optimization.inner_precondReducedCLM`,
  `Optimization.inner_precondReducedCLM_of_mem`, `Optimization.isSymmetric_precondReducedCLM`,
  `Optimization.coercive_precondReducedCLM_proj`, `Optimization.coercive_precondReducedCLM`.
- **State machine**: `Optimization.PrecondCGState` (`mk_p`--`mk_truncated`, `toSteihaug`),
  `Optimization.precondCGInit`, `Optimization.IsPrecondInteriorStep`, `Optimization.precondCGStep`
  (`_def`, `_of_halted`, `_of_nonpos_ry`, `_of_nonpos_curv`, `_of_boundary`, `_of_interior`,
  `_cases`), `Optimization.precondCGIter` (`_zero`, `_succ`, `_eq_of_halted`).
- **Invariants, conjugacy & recurrence**: `Optimization.precondCGIter_residual`,
  `Optimization.precondCGIter_precond_residual`, `Optimization.precondCGIter_halted_of_truncated`,
  `Optimization.precondCGIter_truncated_eq_false_of_not_halted`,
  `Optimization.precondCGIter_lt_norm_residual_of_not_halted`,
  `Optimization.precondCGIter_r_ne_zero_of_not_halted`,
  `Optimization.precondCGIter_halted_iff_of_not_truncated`,
  `Optimization.precondCGIter_norm_residual_le_of_halted_not_truncated`,
  `Optimization.precondCGIter_inner_r_y_pos_of_not_halted`, `Optimization.precondCGIter_mem`,
  `Optimization.precondCGIter_inner_r_d`, `Optimization.precondCGIter_d_ne_zero_of_not_halted`,
  `Optimization.precondCGIter_inner_r_next_d`, `Optimization.precondCGIter_inner_y_H_d`,
  `Optimization.precondCGIter_inner_r_next_y`, `Optimization.precondCGIter_inner_y_next_r`,
  `Optimization.precondCGIter_inner_d_H_d_next`, `Optimization.precondCGIter_curv_recurrence`.
- **Quadratic decrease & unpreconditioned bridge**:
  `Optimization.quadObj_precondCGStep_eq_of_interior`,
  `Optimization.quadObj_precondCGStep_le_of_boundary`,
  `Optimization.quadObj_precondCGStep_le_of_nonpos_curv`,
  `Optimization.quadObj_precondCGStep_le`, `Optimization.quadObj_precondCGIter_succ_le`,
  `Optimization.quadObj_precondCGIter_antitone`, `Optimization.quadObj_precondCGIter_nonpos`,
  `Optimization.precondCGInit_id_toSteihaug`, `Optimization.precondCGIter_id_toSteihaug`.
- **Concrete 2D witnesses**: `Optimization.precondCG_invHess_witness`,
  `Optimization.precondCG_negCurv_witness`, `Optimization.precondCG_nonCoercive_witness`.
-/

@[expose] public section

namespace Optimization

open scoped InnerProductSpace

/-! ### Block-Diagonal and Coordinate-Diagonal Continuous Linear Operators -/

section BlockDiagBasic
variable {ι : Type*} {E : ι → Type*}
  [∀ k, NormedAddCommGroup (E k)] [∀ k, Module ℝ (E k)]

/-- Block-diagonal continuous linear operator acting independently by `M k` on each block
of `PiLp 2 E`. -/
noncomputable def blockDiagCLM (M : ∀ k, E k →L[ℝ] E k) : PiLp 2 E →L[ℝ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k ↦ (M k).comp (PiLp.proj 2 E k))

/-- Definitional unfolding of `blockDiagCLM`. -/
theorem blockDiagCLM_def (M : ∀ k, E k →L[ℝ] E k) :
    blockDiagCLM M =
      (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k ↦ (M k).comp (PiLp.proj 2 E k)) := rfl

@[simp, grind =] theorem blockDiagCLM_apply (M : ∀ k, E k →L[ℝ] E k) (v : PiLp 2 E) (k : ι) :
    blockDiagCLM M v k = M k (v k) := rfl

@[simp, grind =] theorem blockDiagCLM_id :
    blockDiagCLM (fun k ↦ ContinuousLinearMap.id ℝ (E k)) =
      ContinuousLinearMap.id ℝ (PiLp 2 E) := by ext v k; rfl

/-- Composition of block-diagonal operators is blockwise composition. -/
theorem blockDiagCLM_comp (M N : ∀ k, E k →L[ℝ] E k) :
    (blockDiagCLM M).comp (blockDiagCLM N) =
      blockDiagCLM (fun k ↦ (M k).comp (N k)) := by ext v k; rfl
end BlockDiagBasic

section BlockDiagInner
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]

private lemma sum_univ_eq_of_zero {f : ι → ℝ} (k : ι) (h0 : ∀ i, i ≠ k → f i = 0) :
    ∑ i : ι, f i = f k :=
  Finset.sum_eq_single k (fun i _ hik ↦ h0 i hik) (fun hk ↦ absurd (Finset.mem_univ k) hk)

/-- Inner product expansion for a block-diagonal operator on `PiLp 2 E`. -/
theorem inner_blockDiagCLM (M : ∀ k, E k →L[ℝ] E k) (u v : PiLp 2 E) :
    ⟪u, blockDiagCLM M v⟫_ℝ = ∑ k : ι, ⟪u k, M k (v k)⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by rw [blockDiagCLM_apply]

/-- Symmetry characterization: `blockDiagCLM M` is symmetric iff every block `M k` is symmetric. -/
theorem isSymmetric_blockDiagCLM_iff {M : ∀ k, E k →L[ℝ] E k} :
    (blockDiagCLM M : PiLp 2 E →ₗ[ℝ] PiLp 2 E).IsSymmetric ↔
      ∀ k, (M k : E k →ₗ[ℝ] E k).IsSymmetric := by
  classical
  refine ⟨fun hsymm k x y ↦ ?_, fun hM u v ↦ ?_⟩
  · have h := hsymm (PiLp.single 2 k x) (PiLp.single 2 k y)
    simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, blockDiagCLM_apply] at h
    rw [sum_univ_eq_of_zero k fun i hik ↦ by simp [hik],
      sum_univ_eq_of_zero k fun i hik ↦ by simp [hik]] at h
    simpa using h
  · simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, blockDiagCLM_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hM k (u k) (v k)

/-- If every block operator `M k` is symmetric, then `blockDiagCLM M` is symmetric. -/
theorem isSymmetric_blockDiagCLM {M : ∀ k, E k →L[ℝ] E k}
    (hM : ∀ k, (M k : E k →ₗ[ℝ] E k).IsSymmetric) :
    (blockDiagCLM M : PiLp 2 E →ₗ[ℝ] PiLp 2 E).IsSymmetric :=
  isSymmetric_blockDiagCLM_iff.mpr hM

/-- Uniform coercivity characterization for `blockDiagCLM` (for any lower bound `c : ℝ`). -/
theorem coercive_blockDiagCLM_iff {M : ∀ k, E k →L[ℝ] E k} {c : ℝ} :
    (∀ v : PiLp 2 E, c * ‖v‖ ^ 2 ≤ ⟪v, blockDiagCLM M v⟫_ℝ) ↔
      ∀ k (v : E k), c * ‖v‖ ^ 2 ≤ ⟪v, M k v⟫_ℝ := by
  classical
  refine ⟨fun h k v ↦ ?_, fun hM v ↦ ?_⟩
  · have hk := h (PiLp.single 2 k v)
    rw [PiLp.norm_sq_eq_of_L2, inner_blockDiagCLM,
      sum_univ_eq_of_zero k fun i hik ↦ by simp [hik],
      sum_univ_eq_of_zero k fun i hik ↦ by simp [hik]] at hk
    simpa using hk
  · rw [inner_blockDiagCLM, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ hM k (v k)

/-- If every block `M k` satisfies `c * ‖v‖ ^ 2 ≤ ⟪v, M k v⟫`, then so does `blockDiagCLM M`. -/
theorem coercive_blockDiagCLM {M : ∀ k, E k →L[ℝ] E k} {c : ℝ}
    (hM : ∀ k (v : E k), c * ‖v‖ ^ 2 ≤ ⟪v, M k v⟫_ℝ) (v : PiLp 2 E) :
    c * ‖v‖ ^ 2 ≤ ⟪v, blockDiagCLM M v⟫_ℝ :=
  coercive_blockDiagCLM_iff.mpr hM v
end BlockDiagInner

section CoordDiag
variable {ι : Type*}
/-- Coordinate-diagonal scaling operator `diag(w)` on `EuclideanSpace ℝ ι`. -/
noncomputable def coordDiagCLM (w : ι → ℝ) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  blockDiagCLM (E := fun _ : ι ↦ ℝ) fun i ↦ w i • ContinuousLinearMap.id ℝ ℝ

/-- Definitional unfolding of `coordDiagCLM`. -/
theorem coordDiagCLM_def (w : ι → ℝ) :
    coordDiagCLM w =
      blockDiagCLM (E := fun _ : ι ↦ ℝ) fun i ↦ w i • ContinuousLinearMap.id ℝ ℝ := rfl

@[simp, grind =] theorem coordDiagCLM_apply (w : ι → ℝ) (u : EuclideanSpace ℝ ι) (i : ι) :
    coordDiagCLM w u i = w i * u i := rfl

@[simp, grind =] theorem coordDiagCLM_one :
    coordDiagCLM (fun _ : ι ↦ (1 : ℝ)) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) := by
  ext u i; simp

/-- Composition of coordinate-diagonal scaling operators multiplies weights pointwise. -/
theorem coordDiagCLM_comp (w₁ w₂ : ι → ℝ) :
    (coordDiagCLM w₁).comp (coordDiagCLM w₂) = coordDiagCLM (fun i ↦ w₁ i * w₂ i) := by
  ext u i; simp [mul_assoc]

/-- Inner product expansion for `coordDiagCLM` on `EuclideanSpace ℝ ι`. -/
theorem inner_coordDiagCLM [Fintype ι] (w : ι → ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, coordDiagCLM w v⟫_ℝ = ∑ i : ι, w i * u i * v i := by
  rw [coordDiagCLM_def, inner_blockDiagCLM]
  exact Finset.sum_congr rfl fun i _ ↦ by change (w i * v i) * u i = w i * u i * v i; ring

/-- Every coordinate-diagonal scaling operator `coordDiagCLM w` is symmetric. -/
theorem isSymmetric_coordDiagCLM [Fintype ι] (w : ι → ℝ) :
    (coordDiagCLM w : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).IsSymmetric := by
  rw [coordDiagCLM_def]
  exact isSymmetric_blockDiagCLM fun i x y ↦ by change y * (w i * x) = (w i * y) * x; ring

/-- Coercivity characterization: `coordDiagCLM w` is `c`-coercive iff `∀ i, c ≤ w i`. -/
theorem coercive_coordDiagCLM_iff [Fintype ι] {w : ι → ℝ} {c : ℝ} :
    (∀ u : EuclideanSpace ℝ ι, c * ‖u‖ ^ 2 ≤ ⟪u, coordDiagCLM w u⟫_ℝ) ↔ ∀ i, c ≤ w i := by
  rw [coordDiagCLM_def, coercive_blockDiagCLM_iff]
  refine ⟨fun h i ↦ by simpa [Real.norm_eq_abs] using h i (1 : ℝ), fun hw i x ↦ ?_⟩
  change c * ‖x‖ ^ 2 ≤ (w i * x) * x
  rw [Real.norm_eq_abs, sq_abs, show (w i * x) * x = w i * x ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg x)

/-- If `c ≤ w i` for every `i`, then `coordDiagCLM w` is `c`-coercive on `EuclideanSpace ℝ ι`. -/
theorem coercive_coordDiagCLM [Fintype ι] {w : ι → ℝ} {c : ℝ} (hw : ∀ i, c ≤ w i)
    (u : EuclideanSpace ℝ ι) : c * ‖u‖ ^ 2 ≤ ⟪u, coordDiagCLM w u⟫_ℝ :=
  coercive_coordDiagCLM_iff.mpr hw u
end CoordDiag

/-! ### Subspace-Projected Preconditioners -/

section ReducedPrecond
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section
variable (V : Submodule ℝ E) [V.HasOrthogonalProjection]
/-- Subspace-projected preconditioner `P_V ∘ M ∘ P_V` for an orthogonal projection submodule `V`. -/
noncomputable def precondReducedCLM (M : E →L[ℝ] E) : E →L[ℝ] E :=
  V.starProjection.comp (M.comp V.starProjection)

/-- Definitional unfolding of `precondReducedCLM`. -/
theorem precondReducedCLM_def (M : E →L[ℝ] E) :
    precondReducedCLM V M = V.starProjection.comp (M.comp V.starProjection) := rfl

@[simp, grind =] theorem precondReducedCLM_apply (M : E →L[ℝ] E) (v : E) :
    precondReducedCLM V M v = V.starProjection (M (V.starProjection v)) := rfl

/-- The image of `precondReducedCLM V M` always lies in `V`. -/
theorem precondReducedCLM_mem (M : E →L[ℝ] E) (v : E) : precondReducedCLM V M v ∈ V :=
  V.starProjection_apply_mem _

@[simp, grind =] theorem precondReducedCLM_id :
    precondReducedCLM V (ContinuousLinearMap.id ℝ E) = V.starProjection := by
  ext v; exact V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem v)

/-- Bilinear form identity for `precondReducedCLM`. -/
theorem inner_precondReducedCLM (M : E →L[ℝ] E) (u v : E) :
    ⟪u, precondReducedCLM V M v⟫_ℝ = ⟪V.starProjection u, M (V.starProjection v)⟫_ℝ := by
  rw [precondReducedCLM_apply, real_inner_comm (V.starProjection (M (V.starProjection v))) u,
    V.inner_starProjection_left_eq_right, real_inner_comm]

/-- On `V`, the bilinear form of `precondReducedCLM V M` agrees with `M`. -/
theorem inner_precondReducedCLM_of_mem (M : E →L[ℝ] E) {u v : E} (hu : u ∈ V) (hv : v ∈ V) :
    ⟪u, precondReducedCLM V M v⟫_ℝ = ⟪u, M v⟫_ℝ := by
  rw [inner_precondReducedCLM, V.starProjection_eq_self_iff.mpr hu,
    V.starProjection_eq_self_iff.mpr hv]

/-- Symmetry preservation: if `M` is symmetric, then `precondReducedCLM V M` is symmetric. -/
theorem isSymmetric_precondReducedCLM {M : E →L[ℝ] E} (hM : (M : E →ₗ[ℝ] E).IsSymmetric) :
    (precondReducedCLM V M : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v; change ⟪precondReducedCLM V M u, v⟫_ℝ = ⟪u, precondReducedCLM V M v⟫_ℝ
  rw [real_inner_comm v (precondReducedCLM V M u), inner_precondReducedCLM,
    inner_precondReducedCLM, real_inner_comm (M (V.starProjection u)) (V.starProjection v)]
  exact hM (V.starProjection u) (V.starProjection v)

/-- Projected coercivity bound for `precondReducedCLM V M` on all vectors `v : E`. -/
theorem coercive_precondReducedCLM_proj {M : E →L[ℝ] E} {c : ℝ}
    (hM : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, M u⟫_ℝ) (v : E) :
    c * ‖V.starProjection v‖ ^ 2 ≤ ⟪v, precondReducedCLM V M v⟫_ℝ := by
  rw [inner_precondReducedCLM]; exact hM (V.starProjection v)

/-- Subspace coercivity: `c`-coercivity of `M` on `E` implies `c`-coercivity on `V`. -/
theorem coercive_precondReducedCLM {M : E →L[ℝ] E} {c : ℝ}
    (hM : ∀ u, c * ‖u‖ ^ 2 ≤ ⟪u, M u⟫_ℝ) {v : E} (hv : v ∈ V) :
    c * ‖v‖ ^ 2 ≤ ⟪v, precondReducedCLM V M v⟫_ℝ := by
  rw [inner_precondReducedCLM, V.starProjection_eq_self_iff.mpr hv]; exact hM v
end
@[simp, grind =] theorem precondReducedCLM_top (M : E →L[ℝ] E) :
    precondReducedCLM (⊤ : Submodule ℝ E) M = M := by
  ext v; simp only [precondReducedCLM_apply,
    (⊤ : Submodule ℝ E).starProjection_eq_self_iff.mpr Submodule.mem_top]
end ReducedPrecond

/-! ### Preconditioned Steihaug–Toint State Machine -/

/-- State record `(p, r, y, d, halted, truncated)` of the preconditioned safeguarded
Steihaug–Toint truncated conjugate gradient algorithm over a carrier type `E`. -/
@[ext]
structure PrecondCGState (E : Type*) where
  /-- Current iterate vector `p`. -/
  p : E
  /-- Current residual vector `r` (tracking `g + H p`). -/
  r : E
  /-- Current preconditioned residual vector `y` (tracking `M r`). -/
  y : E
  /-- Current search direction `d`. -/
  d : E
  /-- Termination flag: once `true`, subsequent transitions leave the state unchanged. -/
  halted : Bool
  /-- Truncation flag: `true` iff termination occurred via nonpositive curvature or boundary. -/
  truncated : Bool

namespace PrecondCGState
variable {E : Type*}
theorem mk_p (p r y d : E) (h t : Bool) : (PrecondCGState.mk p r y d h t).p = p := rfl

theorem mk_r (p r y d : E) (h t : Bool) : (PrecondCGState.mk p r y d h t).r = r := rfl

theorem mk_y (p r y d : E) (h t : Bool) : (PrecondCGState.mk p r y d h t).y = y := rfl

theorem mk_d (p r y d : E) (h t : Bool) : (PrecondCGState.mk p r y d h t).d = d := rfl

theorem mk_halted (p r y d : E) (h t : Bool) : (PrecondCGState.mk p r y d h t).halted = h := rfl

theorem mk_truncated (p r y d : E) (h t : Bool) :
    (PrecondCGState.mk p r y d h t).truncated = t := rfl

/-- Forgetful projection from `PrecondCGState E` to unpreconditioned `SteihaugState E`. -/
def toSteihaug (st : PrecondCGState E) : SteihaugState E :=
  ⟨st.p, st.r, st.d, st.halted, st.truncated⟩

/-- Definitional unfolding of `PrecondCGState.toSteihaug`. -/
theorem toSteihaug_def (st : PrecondCGState E) :
    st.toSteihaug = ⟨st.p, st.r, st.d, st.halted, st.truncated⟩ := rfl

@[simp, grind =] theorem toSteihaug_p (s : PrecondCGState E) : s.toSteihaug.p = s.p := rfl

@[simp, grind =] theorem toSteihaug_r (s : PrecondCGState E) : s.toSteihaug.r = s.r := rfl

@[simp, grind =] theorem toSteihaug_d (s : PrecondCGState E) : s.toSteihaug.d = s.d := rfl

@[simp, grind =] theorem toSteihaug_halted (s : PrecondCGState E) :
    s.toSteihaug.halted = s.halted := rfl

@[simp, grind =] theorem toSteihaug_truncated (s : PrecondCGState E) :
    s.toSteihaug.truncated = s.truncated := rfl
end PrecondCGState

section PrecondCGInit
variable {E : Type*} [NormedAddCommGroup E] [Module ℝ E] (M : E →L[ℝ] E) (g : E) (tol : ℝ)

/-- Initial preconditioned Steihaug–Toint state at `p₀ = 0`, `r₀ = g`, `y₀ = M g`, `d₀ = -(M g)`,
halted iff `‖g‖ ≤ tol`. -/
noncomputable def precondCGInit : PrecondCGState E :=
  ⟨0, g, M g, -(M g), if ‖g‖ ≤ tol then true else false, false⟩

/-- Definitional unfolding of `precondCGInit`. -/
theorem precondCGInit_def :
    precondCGInit M g tol = ⟨0, g, M g, -(M g), if ‖g‖ ≤ tol then true else false, false⟩ := rfl

@[simp, grind =] theorem precondCGInit_p : (precondCGInit M g tol).p = 0 := rfl

@[simp, grind =] theorem precondCGInit_r : (precondCGInit M g tol).r = g := rfl

@[simp, grind =] theorem precondCGInit_y : (precondCGInit M g tol).y = M g := rfl

@[simp, grind =] theorem precondCGInit_d : (precondCGInit M g tol).d = -(M g) := rfl

@[simp, grind =] theorem precondCGInit_halted :
    (precondCGInit M g tol).halted = if ‖g‖ ≤ tol then true else false := rfl

@[simp, grind =] theorem precondCGInit_truncated : (precondCGInit M g tol).truncated = false := rfl
end PrecondCGInit

section PrecondCGDefs
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Active interior preconditioned CG step predicate: not halted, strictly positive
`M`-weighted residual energy `ry = ⟪st.r, st.y⟫`, strictly positive curvature `κ = ⟪st.d, H st.d⟫`,
and `α = ry / κ < rayExitStep S st.p st.d`. -/
def IsPrecondInteriorStep (H : E →L[ℝ] E) (S : Set E) (st : PrecondCGState E) : Prop :=
  st.halted = false ∧ 0 < ⟪st.r, st.y⟫_ℝ ∧ 0 < ⟪st.d, H st.d⟫_ℝ ∧
    ⟪st.r, st.y⟫_ℝ / ⟪st.d, H st.d⟫_ℝ < rayExitStep S st.p st.d

@[simp, grind =] theorem isPrecondInteriorStep_iff (H : E →L[ℝ] E) (S : Set E)
    (st : PrecondCGState E) :
    IsPrecondInteriorStep H S st ↔
      st.halted = false ∧ 0 < ⟪st.r, st.y⟫_ℝ ∧ 0 < ⟪st.d, H st.d⟫_ℝ ∧
        ⟪st.r, st.y⟫_ℝ / ⟪st.d, H st.d⟫_ℝ < rayExitStep S st.p st.d := Iff.rfl

/-- One transition of the preconditioned safeguarded Steihaug–Toint truncated CG algorithm on `S`.
Halted states stay fixed; nonpositive `M`-weighted energy (`ry = ⟪r, y⟫ ≤ 0`) halts safely without
moving `p` (preserving monotonic decrease even for non-coercive `M`); nonpositive curvature
(`κ ≤ 0`) or boundary hits (`τ ≤ α`) step to `p' = p + τ • d` with `r' = g + H p'`, `y' = M r'`,
`d' = d`, `halted = true`, `truncated = true`; otherwise (`ry > 0`, `κ > 0`, `α < τ`) take an
interior PCG step `p' = p + α • d`, `r' = r + α • H d`, `y' = M r'`,
`d' = -y' + (⟪r', y'⟫ / ry) • d`, halting iff `‖r'‖ ≤ tol`. -/
noncomputable def precondCGStep (g : E) (H M : E →L[ℝ] E) (S : Set E) (tol : ℝ)
    (st : PrecondCGState E) : PrecondCGState E :=
  if st.halted then st
  else let ry := ⟪st.r, st.y⟫_ℝ; if ry ≤ 0 then { st with halted := true }
  else let κ := ⟪st.d, H st.d⟫_ℝ; let τ := rayExitStep S st.p st.d
    if κ ≤ 0 then let p' := st.p + τ • st.d; ⟨p', g + H p', M (g + H p'), st.d, true, true⟩
    else let α := ry / κ
      if τ ≤ α then let p' := st.p + τ • st.d; ⟨p', g + H p', M (g + H p'), st.d, true, true⟩
      else let r' := st.r + α • H st.d; let y' := M r'; let β := ⟪r', y'⟫_ℝ / ry
        ⟨st.p + α • st.d, r', y', -y' + β • st.d, if ‖r'‖ ≤ tol then true else false, false⟩

/-- Definitional unfolding of `precondCGStep`. -/
theorem precondCGStep_def (g : E) (H M : E →L[ℝ] E) (S : Set E) (tol : ℝ)
    (st : PrecondCGState E) :
    precondCGStep g H M S tol st =
      if st.halted then st
      else let ry := ⟪st.r, st.y⟫_ℝ; if ry ≤ 0 then { st with halted := true }
      else let κ := ⟪st.d, H st.d⟫_ℝ; let τ := rayExitStep S st.p st.d
        if κ ≤ 0 then let p' := st.p + τ • st.d; ⟨p', g + H p', M (g + H p'), st.d, true, true⟩
        else let α := ry / κ
          if τ ≤ α then
            let p' := st.p + τ • st.d; ⟨p', g + H p', M (g + H p'), st.d, true, true⟩
          else let r' := st.r + α • H st.d; let y' := M r'; let β := ⟪r', y'⟫_ℝ / ry
            ⟨st.p + α • st.d, r', y', -y' + β • st.d,
              if ‖r'‖ ≤ tol then true else false, false⟩ := rfl
section
variable {g : E} {H M : E →L[ℝ] E} {S : Set E} {tol : ℝ} {st : PrecondCGState E}
@[simp, grind =] theorem precondCGStep_of_halted (h : st.halted = true) :
    precondCGStep g H M S tol st = st := by rw [precondCGStep_def]; simp [h]

/-- Explicit transition formula when `ry = ⟪st.r, st.y⟫ ≤ 0` (safe non-coercive guard). -/
theorem precondCGStep_of_nonpos_ry (hh : st.halted = false) (hry : ⟪st.r, st.y⟫_ℝ ≤ 0) :
    precondCGStep g H M S tol st = { st with halted := true } := by
  rw [precondCGStep_def]; simp [hh, hry]

/-- Explicit transition formula for a nonpositive-curvature truncation step (`ry > 0`, `κ ≤ 0`). -/
theorem precondCGStep_of_nonpos_curv (hh : st.halted = false) (hry : 0 < ⟪st.r, st.y⟫_ℝ)
    (hκ : ⟪st.d, H st.d⟫_ℝ ≤ 0) :
    precondCGStep g H M S tol st =
      let p' := st.p + rayExitStep S st.p st.d • st.d
      ⟨p', g + H p', M (g + H p'), st.d, true, true⟩ := by
  rw [precondCGStep_def]; simp [hh, not_le.mpr hry, hκ]

/-- Explicit transition formula for a positive-curvature boundary-truncation step. -/
theorem precondCGStep_of_boundary (hh : st.halted = false) (hry : 0 < ⟪st.r, st.y⟫_ℝ)
    (hκ : 0 < ⟪st.d, H st.d⟫_ℝ)
    (hb : rayExitStep S st.p st.d ≤ ⟪st.r, st.y⟫_ℝ / ⟪st.d, H st.d⟫_ℝ) :
    precondCGStep g H M S tol st =
      let p' := st.p + rayExitStep S st.p st.d • st.d
      ⟨p', g + H p', M (g + H p'), st.d, true, true⟩ := by
  rw [precondCGStep_def]; simp [hh, not_le.mpr hry, not_le.mpr hκ, hb]

/-- Explicit transition formula for an interior preconditioned conjugate-gradient step. -/
theorem precondCGStep_of_interior (hint : IsPrecondInteriorStep H S st) :
    precondCGStep g H M S tol st =
      let α := ⟪st.r, st.y⟫_ℝ / ⟪st.d, H st.d⟫_ℝ
      let r' := st.r + α • H st.d; let y' := M r'; let β := ⟪r', y'⟫_ℝ / ⟪st.r, st.y⟫_ℝ
      ⟨st.p + α • st.d, r', y', -y' + β • st.d,
        if ‖r'‖ ≤ tol then true else false, false⟩ := by
  rcases hint with ⟨hh, hry, hκ, hα⟩
  rw [precondCGStep_def]; simp [hh, not_le.mpr hry, not_le.mpr hκ, not_le.mpr hα]
end
/-- Exhaustive 5-way branch decomposition for `precondCGStep`. -/
theorem precondCGStep_cases (H : E →L[ℝ] E) (S : Set E) (st : PrecondCGState E) :
    st.halted = true ∨ (st.halted = false ∧ ⟪st.r, st.y⟫_ℝ ≤ 0) ∨
    (st.halted = false ∧ 0 < ⟪st.r, st.y⟫_ℝ ∧ ⟪st.d, H st.d⟫_ℝ ≤ 0) ∨
    (st.halted = false ∧ 0 < ⟪st.r, st.y⟫_ℝ ∧ 0 < ⟪st.d, H st.d⟫_ℝ ∧
      rayExitStep S st.p st.d ≤ ⟪st.r, st.y⟫_ℝ / ⟪st.d, H st.d⟫_ℝ) ∨
    IsPrecondInteriorStep H S st := by
  by_cases hh : st.halted = true; · exact Or.inl hh
  have hf : st.halted = false := Bool.eq_false_iff.mpr hh
  by_cases hry : ⟪st.r, st.y⟫_ℝ ≤ 0; · exact Or.inr (Or.inl ⟨hf, hry⟩)
  have hryp : 0 < ⟪st.r, st.y⟫_ℝ := lt_of_not_ge hry
  by_cases hκ : ⟪st.d, H st.d⟫_ℝ ≤ 0; · exact Or.inr (Or.inr (Or.inl ⟨hf, hryp, hκ⟩))
  have hκp : 0 < ⟪st.d, H st.d⟫_ℝ := lt_of_not_ge hκ
  by_cases hb : rayExitStep S st.p st.d ≤ ⟪st.r, st.y⟫_ℝ / ⟪st.d, H st.d⟫_ℝ
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hryp, hκp, hb⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, hryp, hκp, lt_of_not_ge hb⟩)))

/-- Iterated preconditioned Steihaug–Toint state sequence starting from `precondCGInit M g tol`. -/
noncomputable def precondCGIter (g : E) (H M : E →L[ℝ] E) (S : Set E) (tol : ℝ) :
    ℕ → PrecondCGState E
  | 0 => precondCGInit M g tol
  | k + 1 => precondCGStep g H M S tol (precondCGIter g H M S tol k)

@[simp, grind =] theorem precondCGIter_zero (g : E) (H M : E →L[ℝ] E) (S : Set E) (tol : ℝ) :
    precondCGIter g H M S tol 0 = precondCGInit M g tol := rfl

@[simp, grind =] theorem precondCGIter_succ (g : E) (H M : E →L[ℝ] E) (S : Set E) (tol : ℝ)
    (k : ℕ) : precondCGIter g H M S tol (k + 1) =
      precondCGStep g H M S tol (precondCGIter g H M S tol k) := rfl

/-- Once `precondCGIter` halts at step `k`, all subsequent iterates remain identical. -/
theorem precondCGIter_eq_of_halted {g : E} {H M : E →L[ℝ] E} {S : Set E} {tol : ℝ}
    {k m : ℕ} (hh : (precondCGIter g H M S tol k).halted = true) (hkm : k ≤ m) :
    precondCGIter g H M S tol m = precondCGIter g H M S tol k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ _ _ ih => rw [precondCGIter_succ, ih, precondCGStep_of_halted hh]
end PrecondCGDefs

/-! ### Core Invariants, Orthogonality, Conjugacy, and Curvature Recurrence -/

section PrecondCGInvariants
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
variable (g : E) (H M : E →L[ℝ] E) (S : Set E) (tol : ℝ)

private lemma precondCGIter_ind (Q : PrecondCGState E → Prop) (h0 : Q (precondCGInit M g tol))
    (hry : ∀ k, let st := precondCGIter g H M S tol k
      st.halted = false → ⟪st.r, st.y⟫_ℝ ≤ 0 → Q st → Q { st with halted := true })
    (htrunc : ∀ k, let st := precondCGIter g H M S tol k
      let p' := st.p + rayExitStep S st.p st.d • st.d
      st.halted = false → 0 < ⟪st.r, st.y⟫_ℝ → Q st →
        Q ⟨p', g + H p', M (g + H p'), st.d, true, true⟩)
    (hint : ∀ k, let st := precondCGIter g H M S tol k
      IsPrecondInteriorStep H S st → Q st → Q (precondCGStep g H M S tol st)) :
    ∀ k, Q (precondCGIter g H M S tol k) := by
  intro k; induction k with
  | zero => exact h0
  | succ k ih =>
    set st := precondCGIter g H M S tol k; rw [precondCGIter_succ]
    rcases precondCGStep_cases H S st with
      hh | ⟨hh, h⟩ | ⟨hh, h, hκ⟩ | ⟨hh, h, hκ, hb⟩ | hi
    · rw [precondCGStep_of_halted hh]; exact ih
    · rw [precondCGStep_of_nonpos_ry hh h]; exact hry k hh h ih
    · rw [precondCGStep_of_nonpos_curv hh h hκ]; exact htrunc k hh h ih
    · rw [precondCGStep_of_boundary hh h hκ hb]; exact htrunc k hh h ih
    · exact hint k hi ih

/-- Residual consistency invariant: `(precondCGIter g H M S tol k).r = g + H p_k` for all `k`. -/
theorem precondCGIter_residual (k : ℕ) :
    (precondCGIter g H M S tol k).r = g + H (precondCGIter g H M S tol k).p :=
  precondCGIter_ind g H M S tol (fun st ↦ st.r = g + H st.p) (by simp)
    (fun _ _ _ ih ↦ ih) (fun _ _ _ _ ↦ rfl)
    (fun _ hi ih ↦ by rw [precondCGStep_of_interior hi]; simp only [map_add, map_smul, ih]; abel) k

/-- Preconditioned residual invariant: `(precondCGIter g H M S tol k).y = M r_k` for all `k`. -/
theorem precondCGIter_precond_residual (k : ℕ) :
    (precondCGIter g H M S tol k).y = M (precondCGIter g H M S tol k).r :=
  precondCGIter_ind g H M S tol (fun st ↦ st.y = M st.r) (by simp)
    (fun _ _ _ ih ↦ ih) (fun _ _ _ _ ↦ rfl) (fun _ hi _ ↦ by rw [precondCGStep_of_interior hi]) k

/-- Any truncated iterate is necessarily halted. -/
theorem precondCGIter_halted_of_truncated {k : ℕ}
    (htr : (precondCGIter g H M S tol k).truncated = true) :
    (precondCGIter g H M S tol k).halted = true :=
  precondCGIter_ind g H M S tol (fun st ↦ st.truncated = true → st.halted = true)
    (by simp) (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ hi _ ht ↦ by rw [precondCGStep_of_interior hi] at ht; simp at ht) k htr

/-- Contrapositive form: any non-halted iterate is not truncated. -/
theorem precondCGIter_truncated_eq_false_of_not_halted {k : ℕ}
    (hh : (precondCGIter g H M S tol k).halted = false) :
    (precondCGIter g H M S tol k).truncated = false :=
  Bool.eq_false_iff.mpr fun htr ↦
    Bool.false_ne_true (hh.symm.trans (precondCGIter_halted_of_truncated g H M S tol htr))

private lemma precondCGIter_ind_not_truncated (Q : PrecondCGState E → Prop)
    (h0 : Q (precondCGInit M g tol))
    (hry : ∀ k, let st := precondCGIter g H M S tol k
      st.halted = false → ⟪st.r, st.y⟫_ℝ ≤ 0 → Q st → Q { st with halted := true })
    (hint : ∀ k, let st := precondCGIter g H M S tol k
      IsPrecondInteriorStep H S st → Q st → Q (precondCGStep g H M S tol st)) :
    ∀ k, (precondCGIter g H M S tol k).truncated = false → Q (precondCGIter g H M S tol k) :=
  precondCGIter_ind g H M S tol (fun st ↦ st.truncated = false → Q st) (fun _ ↦ h0)
    (fun k hh h ih htr ↦ hry k hh h (ih htr)) (fun _ _ _ _ htr ↦ by simp at htr)
    (fun k hi ih _ ↦
      hint k hi (ih (precondCGIter_truncated_eq_false_of_not_halted g H M S tol hi.1)))

/-- While the algorithm has not halted, `tol < ‖r_k‖` (no coercivity/symmetry of `M` needed). -/
theorem precondCGIter_lt_norm_residual_of_not_halted {k : ℕ}
    (hh : (precondCGIter g H M S tol k).halted = false) :
    tol < ‖(precondCGIter g H M S tol k).r‖ :=
  precondCGIter_ind g H M S tol (fun st ↦ st.halted = false → tol < ‖st.r‖)
    (fun h ↦ by simpa using h) (fun _ _ _ _ h ↦ by simp at h) (fun _ _ _ _ h ↦ by simp at h)
    (fun _ hi _ h ↦ by
      rw [precondCGStep_of_interior hi] at h ⊢; dsimp only at h ⊢
      exact lt_of_not_ge fun hle ↦ by simp [hle] at h) k hh

private lemma precond_ortho {r y d v : E} (hdesc : ⟪r, d⟫_ℝ = -⟪r, y⟫_ℝ) (hκ : ⟪d, v⟫_ℝ ≠ 0) :
    ⟪r + (⟪r, y⟫_ℝ / ⟪d, v⟫_ℝ) • v, d⟫_ℝ = 0 := by
  rw [inner_add_left, real_inner_smul_left, hdesc, real_inner_comm d v]; field_simp [hκ]; ring

/-- `M`-weighted descent-direction invariant: whenever not truncated, `⟪r_k, d_k⟫ = -⟪r_k, y_k⟫`.
Does not require symmetry or coercivity of `H` or `M`. -/
theorem precondCGIter_inner_r_d {k : ℕ} (htr : (precondCGIter g H M S tol k).truncated = false) :
    ⟪(precondCGIter g H M S tol k).r, (precondCGIter g H M S tol k).d⟫_ℝ =
      -⟪(precondCGIter g H M S tol k).r, (precondCGIter g H M S tol k).y⟫_ℝ :=
  precondCGIter_ind_not_truncated g H M S tol (fun st ↦ ⟪st.r, st.d⟫_ℝ = -⟪st.r, st.y⟫_ℝ)
    (by simp) (fun _ _ _ ih ↦ ih)
    (fun _ hi ih ↦ by
      rw [precondCGStep_of_interior hi]; dsimp only
      rw [inner_add_right, inner_neg_right, real_inner_smul_right,
        precond_ortho ih hi.2.2.1.ne', mul_zero, add_zero]) k htr

/-- One-step residual-direction orthogonality: after an interior PCG step, `⟪r_{k+1}, d_k⟫ = 0`. -/
theorem precondCGIter_inner_r_next_d {k : ℕ}
    (hint : IsPrecondInteriorStep H S (precondCGIter g H M S tol k)) :
    ⟪(precondCGIter g H M S tol (k + 1)).r, (precondCGIter g H M S tol k).d⟫_ℝ = 0 := by
  rw [precondCGIter_succ, precondCGStep_of_interior hint]; dsimp only
  exact precond_ortho (precondCGIter_inner_r_d g H M S tol
    (precondCGIter_truncated_eq_false_of_not_halted g H M S tol hint.1)) hint.2.2.1.ne'
end

/-- When `0 ≤ tol`, any non-halted iterate has a nonzero residual. -/
theorem precondCGIter_r_ne_zero_of_not_halted {g : E} {H M : E →L[ℝ] E} {S : Set E} {tol : ℝ}
    (htol : 0 ≤ tol) {k : ℕ} (hh : (precondCGIter g H M S tol k).halted = false) :
    (precondCGIter g H M S tol k).r ≠ 0 :=
  norm_pos_iff.mp (htol.trans_lt (precondCGIter_lt_norm_residual_of_not_halted g H M S tol hh))
section
variable {g : E} {H M : E →L[ℝ] E} {c : ℝ} (hc : 0 < c) (hM : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ)
  {S : Set E} {tol : ℝ} (htol : 0 ≤ tol)
include hc hM htol
/-- Exact halting characterization for non-truncated iterates under coercive `M` and `0 ≤ tol`:
when `truncated = false`, `halted = true ↔ ‖r_k‖ ≤ tol`. -/
theorem precondCGIter_halted_iff_of_not_truncated {k : ℕ}
    (htr : (precondCGIter g H M S tol k).truncated = false) :
    (precondCGIter g H M S tol k).halted = true ↔ ‖(precondCGIter g H M S tol k).r‖ ≤ tol :=
  precondCGIter_ind_not_truncated g H M S tol (fun st ↦ st.halted = true ↔ ‖st.r‖ ≤ tol)
    (by simp)
    (fun j _ hry _ ↦ by
      have hcoer := hM (precondCGIter g H M S tol j).r
      rw [← precondCGIter_precond_residual g H M S tol j] at hcoer
      have hnorm0 : ‖(precondCGIter g H M S tol j).r‖ = 0 := sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right (hcoer.trans hry) hc) (sq_nonneg _))
      simp [hnorm0, htol])
    (fun _ hi _ ↦ by rw [precondCGStep_of_interior hi]; simp) k htr

/-- Tolerance guarantee upon interior halting: under coercive `M` and `0 ≤ tol`,
if `halted = true` and `truncated = false`, then `‖g + H p_k‖ ≤ tol`. -/
theorem precondCGIter_norm_residual_le_of_halted_not_truncated {k : ℕ}
    (hh : (precondCGIter g H M S tol k).halted = true)
    (htr : (precondCGIter g H M S tol k).truncated = false) :
    ‖g + H (precondCGIter g H M S tol k).p‖ ≤ tol := by
  rw [← precondCGIter_residual g H M S tol k]
  exact (precondCGIter_halted_iff_of_not_truncated hc hM htol htr).mp hh

/-- Under coercive `M` and `0 ≤ tol`, every non-halted iterate satisfies `0 < ⟪r_k, y_k⟫`. -/
theorem precondCGIter_inner_r_y_pos_of_not_halted {k : ℕ}
    (hh : (precondCGIter g H M S tol k).halted = false) :
    0 < ⟪(precondCGIter g H M S tol k).r, (precondCGIter g H M S tol k).y⟫_ℝ := by
  have hne := precondCGIter_r_ne_zero_of_not_halted htol hh
  rw [precondCGIter_precond_residual]
  exact (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hne))).trans_le (hM _)

/-- Under coercive `M` and `0 ≤ tol`, every non-halted iterate has a nonzero search direction. -/
theorem precondCGIter_d_ne_zero_of_not_halted {k : ℕ}
    (hh : (precondCGIter g H M S tol k).halted = false) :
    (precondCGIter g H M S tol k).d ≠ 0 := by
  intro hd
  have hdesc := precondCGIter_inner_r_d g H M S tol
    (precondCGIter_truncated_eq_false_of_not_halted g H M S tol hh)
  rw [hd, inner_zero_right] at hdesc
  linarith [precondCGIter_inner_r_y_pos_of_not_halted hc hM htol hh]
end
/-- Trust-region feasibility invariant: when `S` is closed, convex, bounded, and contains `0`,
every iterate `(precondCGIter g H M S tol k).p` lies in `S`. -/
theorem precondCGIter_mem {S : Set E} (hclosed : IsClosed S) (hconv : Convex ℝ S)
    (hbdd : Bornology.IsBounded S) (h0 : (0 : E) ∈ S)
    (g : E) (H M : E →L[ℝ] E) (tol : ℝ) (k : ℕ) : (precondCGIter g H M S tol k).p ∈ S :=
  precondCGIter_ind g H M S tol (fun st ↦ st.p ∈ S) (by simpa using h0) (fun _ _ _ ih ↦ ih)
    (fun _ _ _ ih ↦ add_smul_rayExitStep_mem_of_isBounded hclosed hbdd ih _)
    (fun _ hi ih ↦ by
      rw [precondCGStep_of_interior hi]
      exact mem_of_le_rayExitStep_of_isBounded hclosed hconv hbdd ih _
        (div_nonneg hi.2.1.le hi.2.2.1.le) hi.2.2.2.le) k

private lemma precond_interior_conjugacy_identities {H M : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hM : (M : E →ₗ[ℝ] E).IsSymmetric)
    {r d : E} (hry_pos : 0 < ⟪r, M r⟫_ℝ) (hκ_pos : 0 < ⟪d, H d⟫_ℝ)
    (hcurv : ⟪M r, H d⟫_ℝ = -⟪d, H d⟫_ℝ) :
    let α := ⟪r, M r⟫_ℝ / ⟪d, H d⟫_ℝ; let r' := r + α • H d; let y' := M r'
    let β := ⟪r', y'⟫_ℝ / ⟪r, M r⟫_ℝ; let d' := -y' + β • d
    ⟪r', M r⟫_ℝ = 0 ∧ ⟪y', r⟫_ℝ = 0 ∧ ⟪y', H d⟫_ℝ = β * ⟪d, H d⟫_ℝ ∧
      ⟪d, H d'⟫_ℝ = 0 ∧ ⟪y', H d'⟫_ℝ = -⟪d', H d'⟫_ℝ := by
  intro α r' y' β d'
  have hry_ne : ⟪r, M r⟫_ℝ ≠ 0 := hry_pos.ne'; have hκ_ne : ⟪d, H d⟫_ℝ ≠ 0 := hκ_pos.ne'
  have hr'_y : ⟪r', M r⟫_ℝ = 0 := by
    dsimp only [r', α]
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (M r) (H d), hcurv]
    field_simp [hκ_ne]; ring
  have hy'_r : ⟪y', r⟫_ℝ = 0 := (hM r' r).trans hr'_y
  have hy'_Hd : ⟪y', H d⟫_ℝ = β * ⟪d, H d⟫_ℝ := by
    have hHd : H d = α⁻¹ • (r' - r) := by
      dsimp only [r']; rw [add_sub_cancel_left, inv_smul_smul₀ (div_ne_zero hry_ne hκ_ne)]
    rw [congrArg (⟪y', ·⟫_ℝ) hHd, real_inner_smul_right, inner_sub_right, hy'_r, sub_zero,
      real_inner_comm r' y']; dsimp only [α, β]; field_simp [hry_ne, hκ_ne]
  have hd_Hd' : ⟪d, H d'⟫_ℝ = 0 := by
    have hs : ⟪H d, d'⟫_ℝ = ⟪d, H d'⟫_ℝ := hH d d'
    rw [← hs, real_inner_comm d' (H d)]; dsimp only [d']
    rw [inner_add_left, inner_neg_left, real_inner_smul_left, hy'_Hd]; ring
  have hy'_Hd' : ⟪y', H d'⟫_ℝ = -⟪d', H d'⟫_ℝ := by
    rw [show y' = -d' + β • d by dsimp only [d']; abel, inner_add_left, inner_neg_left,
      real_inner_smul_left, hd_Hd', mul_zero, add_zero]
  exact ⟨hr'_y, hy'_r, hy'_Hd, hd_Hd', hy'_Hd'⟩

section
variable {H M : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (hM : (M : E →ₗ[ℝ] E).IsSymmetric)
  (g : E) (S : Set E) (tol : ℝ)
include hH hM
/-- Curvature-preconditioned-residual invariant: for symmetric `H` and symmetric `M`, whenever not
truncated, `⟪y_k, H d_k⟫ = -⟪d_k, H d_k⟫`. -/
theorem precondCGIter_inner_y_H_d {k : ℕ}
    (htr : (precondCGIter g H M S tol k).truncated = false) :
    ⟪(precondCGIter g H M S tol k).y, H (precondCGIter g H M S tol k).d⟫_ℝ =
      -⟪(precondCGIter g H M S tol k).d, H (precondCGIter g H M S tol k).d⟫_ℝ :=
  precondCGIter_ind_not_truncated g H M S tol
    (fun st ↦ ⟪st.y, H st.d⟫_ℝ = -⟪st.d, H st.d⟫_ℝ) (by simp) (fun _ _ _ ih ↦ ih)
    (fun j hi ih ↦ by
      have hy := precondCGIter_precond_residual g H M S tol j
      rw [precondCGStep_of_interior hi]; dsimp only
      simpa only [hy] using (precond_interior_conjugacy_identities hH hM
        (by rw [← hy]; exact hi.2.1) hi.2.2.1 (by rw [← hy]; exact ih)).2.2.2.2) k htr

private lemma precondCGIter_step_conjugacy {k : ℕ}
    (hint : IsPrecondInteriorStep H S (precondCGIter g H M S tol k)) :
    let st := precondCGIter g H M S tol k; let st' := precondCGIter g H M S tol (k + 1)
    ⟪st'.r, st.y⟫_ℝ = 0 ∧ ⟪st'.y, st.r⟫_ℝ = 0 ∧
      ⟪st'.y, H st.d⟫_ℝ = (⟪st'.r, st'.y⟫_ℝ / ⟪st.r, st.y⟫_ℝ) * ⟪st.d, H st.d⟫_ℝ ∧
      ⟪st.d, H st'.d⟫_ℝ = 0 := by
  have hy := precondCGIter_precond_residual g H M S tol k
  have hcurv := precondCGIter_inner_y_H_d hH hM g S tol
    (precondCGIter_truncated_eq_false_of_not_halted g H M S tol hint.1)
  have h := precond_interior_conjugacy_identities hH hM
    (by rw [← hy]; exact hint.2.1) hint.2.2.1 (by rw [← hy]; exact hcurv)
  dsimp only; rw [precondCGIter_succ, precondCGStep_of_interior hint]; dsimp only
  exact ⟨by simpa only [hy] using h.1, by simpa only [hy] using h.2.1,
    by simpa only [hy] using h.2.2.1, by simpa only [hy] using h.2.2.2.1⟩

/-- Adjacent `M`-orthogonality of residuals: after an interior PCG step, `⟪r_{k+1}, y_k⟫ = 0`. -/
theorem precondCGIter_inner_r_next_y {k : ℕ}
    (hint : IsPrecondInteriorStep H S (precondCGIter g H M S tol k)) :
    ⟪(precondCGIter g H M S tol (k + 1)).r, (precondCGIter g H M S tol k).y⟫_ℝ = 0 :=
  (precondCGIter_step_conjugacy hH hM g S tol hint).1

/-- Adjacent preconditioned residual orthogonality: after an interior step, `⟪y_{k+1}, r_k⟫ = 0`. -/
theorem precondCGIter_inner_y_next_r {k : ℕ}
    (hint : IsPrecondInteriorStep H S (precondCGIter g H M S tol k)) :
    ⟪(precondCGIter g H M S tol (k + 1)).y, (precondCGIter g H M S tol k).r⟫_ℝ = 0 :=
  (precondCGIter_step_conjugacy hH hM g S tol hint).2.1

/-- Adjacent `H`-conjugacy of search directions: after an interior step, `⟪d_k, H d_{k+1}⟫ = 0`. -/
theorem precondCGIter_inner_d_H_d_next {k : ℕ}
    (hint : IsPrecondInteriorStep H S (precondCGIter g H M S tol k)) :
    ⟪(precondCGIter g H M S tol k).d, H (precondCGIter g H M S tol (k + 1)).d⟫_ℝ = 0 :=
  (precondCGIter_step_conjugacy hH hM g S tol hint).2.2.2

/-- **Preconditioned D'Azevedo single-synchronization curvature recurrence**: for symmetric `H`
and symmetric `M`, after any interior PCG step at `k`,
`⟪d_{k+1}, H d_{k+1}⟫ = ⟪y_{k+1}, H y_{k+1}⟫ - β ^ 2 * ⟪d_k, H d_k⟫` where
`β = ⟪r_{k+1}, y_{k+1}⟫ / ⟪r_k, y_k⟫`. -/
theorem precondCGIter_curv_recurrence {k : ℕ}
    (hint : IsPrecondInteriorStep H S (precondCGIter g H M S tol k)) :
    ⟪(precondCGIter g H M S tol (k + 1)).d, H (precondCGIter g H M S tol (k + 1)).d⟫_ℝ =
      ⟪(precondCGIter g H M S tol (k + 1)).y, H (precondCGIter g H M S tol (k + 1)).y⟫_ℝ -
        (⟪(precondCGIter g H M S tol (k + 1)).r, (precondCGIter g H M S tol (k + 1)).y⟫_ℝ /
            ⟪(precondCGIter g H M S tol k).r, (precondCGIter g H M S tol k).y⟫_ℝ) ^ 2 *
          ⟪(precondCGIter g H M S tol k).d, H (precondCGIter g H M S tol k).d⟫_ℝ := by
  set st := precondCGIter g H M S tol k; set st' := precondCGIter g H M S tol (k + 1)
  have hcross : ⟪st'.y, H st.d⟫_ℝ = (⟪st'.r, st'.y⟫_ℝ / ⟪st.r, st.y⟫_ℝ) * ⟪st.d, H st.d⟫_ℝ :=
    (precondCGIter_step_conjugacy hH hM g S tol hint).2.2.1
  have hd' : st'.d = -st'.y + (⟪st'.r, st'.y⟫_ℝ / ⟪st.r, st.y⟫_ℝ) • st.d := by
    dsimp only [st']; rw [precondCGIter_succ, precondCGStep_of_interior hint]
  have hsymm : ⟪st.d, H st'.y⟫_ℝ = ⟪st'.y, H st.d⟫_ℝ :=
    (hH st.d st'.y).symm.trans (real_inner_comm st'.y (H st.d))
  rw [hd', map_add, map_neg, map_smul]
  simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
    real_inner_smul_left, real_inner_smul_right, hsymm, hcross]; ring
end
end PrecondCGInvariants

/-! ### Quadratic Decrease and Monotonicity Theorems -/

section QuadDecrease
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section
variable {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {g : E} {M : E →L[ℝ] E} {S : Set E}
  {tol : ℝ} {st : PrecondCGState E}
include hH
/-- Exact one-step quadratic objective decrease along an interior preconditioned CG step. -/
theorem quadObj_precondCGStep_eq_of_interior (hres : st.r = g + H st.p)
    (hdesc : ⟪st.r, st.d⟫_ℝ = -⟪st.r, st.y⟫_ℝ) (hint : IsPrecondInteriorStep H S st) :
    quadObj g H (precondCGStep g H M S tol st).p =
      quadObj g H st.p - (1 / 2 : ℝ) * ⟪st.r, st.y⟫_ℝ ^ 2 / ⟪st.d, H st.d⟫_ℝ := by
  have hκ_ne : ⟪st.d, H st.d⟫_ℝ ≠ 0 := hint.2.2.1.ne'
  rw [precondCGStep_of_interior hint]; dsimp only
  rw [quadObj_add_smul hH, ← hres, hdesc]; field_simp [hκ_ne]; ring

/-- Quantitative decrease along a positive-curvature boundary-truncation step. -/
theorem quadObj_precondCGStep_le_of_boundary (hres : st.r = g + H st.p)
    (hdesc : ⟪st.r, st.d⟫_ℝ = -⟪st.r, st.y⟫_ℝ) (hh : st.halted = false)
    (hry : 0 < ⟪st.r, st.y⟫_ℝ) (hκ : 0 < ⟪st.d, H st.d⟫_ℝ)
    (hb : rayExitStep S st.p st.d ≤ ⟪st.r, st.y⟫_ℝ / ⟪st.d, H st.d⟫_ℝ) :
    quadObj g H (precondCGStep g H M S tol st).p ≤
      quadObj g H st.p - (1 / 2 : ℝ) * rayExitStep S st.p st.d * ⟪st.r, st.y⟫_ℝ := by
  have hτκ : rayExitStep S st.p st.d * ⟪st.d, H st.d⟫_ℝ ≤ ⟪st.r, st.y⟫_ℝ := (le_div_iff₀ hκ).mp hb
  rw [precondCGStep_of_boundary hh hry hκ hb]; dsimp only; rw [quadObj_add_smul hH, ← hres, hdesc]
  linarith [mul_le_mul_of_nonneg_left hτκ (rayExitStep_nonneg S st.p st.d)]

/-- Quantitative decrease along a nonpositive-curvature truncation step (`ry > 0`, `κ ≤ 0`). -/
theorem quadObj_precondCGStep_le_of_nonpos_curv (hres : st.r = g + H st.p)
    (hdesc : ⟪st.r, st.d⟫_ℝ = -⟪st.r, st.y⟫_ℝ) (hh : st.halted = false)
    (hry : 0 < ⟪st.r, st.y⟫_ℝ) (hκ : ⟪st.d, H st.d⟫_ℝ ≤ 0) :
    quadObj g H (precondCGStep g H M S tol st).p ≤
      quadObj g H st.p - rayExitStep S st.p st.d * ⟪st.r, st.y⟫_ℝ := by
  rw [precondCGStep_of_nonpos_curv hh hry hκ]; dsimp only; rw [quadObj_add_smul hH, ← hres, hdesc]
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (1 / 2 : ℝ) * rayExitStep S st.p st.d ^ 2) hκ]

/-- One-step quadratic decrease for `precondCGStep` (unconditional in `M`). -/
theorem quadObj_precondCGStep_le (hres : st.r = g + H st.p)
    (hdesc : st.halted = false → ⟪st.r, st.d⟫_ℝ = -⟪st.r, st.y⟫_ℝ) :
    quadObj g H (precondCGStep g H M S tol st).p ≤ quadObj g H st.p := by
  have hτ := rayExitStep_nonneg S st.p st.d
  rcases precondCGStep_cases H S st with
    hh | ⟨hh, hry⟩ | ⟨hh, hry, hκ⟩ | ⟨hh, hry, hκ, hb⟩ | hint
  · rw [precondCGStep_of_halted hh]
  · rw [precondCGStep_of_nonpos_ry hh hry]
  · linarith [quadObj_precondCGStep_le_of_nonpos_curv (M := M) (S := S) (tol := tol) hH hres
      (hdesc hh) hh hry hκ, mul_nonneg hτ hry.le]
  · linarith [quadObj_precondCGStep_le_of_boundary (M := M) (S := S) (tol := tol) hH hres
      (hdesc hh) hh hry hκ hb, mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * _) hry.le]
  · linarith [quadObj_precondCGStep_eq_of_interior (M := M) (S := S) (tol := tol) hH hres
      (hdesc hint.1) hint,
      div_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ⟪st.r, st.y⟫_ℝ ^ 2) hint.2.2.1.le]
end
section
variable {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric) (g : E) (M : E →L[ℝ] E) (S : Set E)
  (tol : ℝ)
include hH
/-- Successive iterates of `precondCGIter` never increase the quadratic model objective. -/
theorem quadObj_precondCGIter_succ_le (k : ℕ) :
    quadObj g H (precondCGIter g H M S tol (k + 1)).p ≤
      quadObj g H (precondCGIter g H M S tol k).p :=
  quadObj_precondCGStep_le hH (precondCGIter_residual g H M S tol k)
    (fun hh ↦ precondCGIter_inner_r_d g H M S tol
      (precondCGIter_truncated_eq_false_of_not_halted g H M S tol hh))

/-- The quadratic model values along `precondCGIter` are antitone in `k`. -/
theorem quadObj_precondCGIter_antitone :
    Antitone (fun k ↦ quadObj g H (precondCGIter g H M S tol k).p) :=
  antitone_nat_of_succ_le (quadObj_precondCGIter_succ_le hH g M S tol)

/-- Every preconditioned Steihaug–Toint iterate achieves `quadObj g H p_k ≤ 0`. -/
theorem quadObj_precondCGIter_nonpos (k : ℕ) :
    quadObj g H (precondCGIter g H M S tol k).p ≤ 0 :=
  (quadObj_precondCGIter_antitone hH g M S tol (Nat.zero_le k)).trans (by simp)
end
end QuadDecrease

/-! ### Bridge to Unpreconditioned Steihaug–Toint CG (`M = id`) -/

section IdentityBridge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp, grind =] theorem precondCGInit_id_toSteihaug (g : E) (tol : ℝ) :
    (precondCGInit (ContinuousLinearMap.id ℝ E) g tol).toSteihaug = steihaugInit g tol := rfl

/-- With identity preconditioner `M = id` and `0 ≤ tol`, `precondCGIter` recovers the exact
unpreconditioned `steihaugIter` state sequence at every iteration `k`. -/
theorem precondCGIter_id_toSteihaug (g : E) (H : E →L[ℝ] E) (S : Set E) {tol : ℝ}
    (htol : 0 ≤ tol) (k : ℕ) :
    (precondCGIter g H (ContinuousLinearMap.id ℝ E) S tol k).toSteihaug =
      steihaugIter g H S tol k := by
  set idM := ContinuousLinearMap.id ℝ E
  induction k with
  | zero => rfl
  | succ k ih =>
    set ps := precondCGIter g H idM S tol k; set ss := steihaugIter g H S tol k
    have hp : ps.p = ss.p := congrArg SteihaugState.p ih
    have hr : ps.r = ss.r := congrArg SteihaugState.r ih
    have hd : ps.d = ss.d := congrArg SteihaugState.d ih
    have hha : ps.halted = ss.halted := congrArg SteihaugState.halted ih
    have hry_eq : ⟪ps.r, ps.y⟫_ℝ = ‖ss.r‖ ^ 2 := by
      rw [show ps.y = ps.r from precondCGIter_precond_residual g H idM S tol k,
        real_inner_self_eq_norm_sq, hr]
    have hry_pos : ss.halted = false → 0 < ⟪ps.r, ps.y⟫_ℝ := fun hh ↦ by
      rw [hry_eq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (steihaugIter_r_ne_zero_of_not_halted htol hh))
    rw [precondCGIter_succ, steihaugIter_succ]
    rcases steihaugStep_cases H S ss with hh | ⟨hh, hκ⟩ | ⟨hh, hκ, hb⟩ | ⟨hh, hκ, hb⟩
    · rw [steihaugStep_of_halted hh, precondCGStep_of_halted (hha.trans hh)]; exact ih
    · rw [steihaugStep_of_nonpos_curv hh hκ,
        precondCGStep_of_nonpos_curv (hha.trans hh) (hry_pos hh) (by rwa [hd])]
      ext <;> simp [PrecondCGState.toSteihaug_def, hp, hd]
    · rw [steihaugStep_of_boundary hh hκ hb, precondCGStep_of_boundary (hha.trans hh)
        (hry_pos hh) (by rwa [hd]) (by rwa [hp, hd, hry_eq])]
      ext <;> simp [PrecondCGState.toSteihaug_def, hp, hd]
    · have hint' : IsPrecondInteriorStep H S ps :=
        ⟨hha.trans hh, hry_pos hh, by rwa [hd], by rwa [hp, hd, hry_eq]⟩
      rw [steihaugStep_of_interior ⟨hh, hκ, hb⟩, precondCGStep_of_interior hint']
      ext <;> dsimp only [PrecondCGState.toSteihaug_def, idM, ContinuousLinearMap.id_apply]
      · rw [hry_eq, hp, hd]
      · rw [hry_eq, hr, hd]
      · rw [hry_eq, hr, hd, real_inner_self_eq_norm_sq]
      · rw [hry_eq, hr, hd]
end IdentityBridge

/-! ### Nontrivial Positive, Negative, and Sharpness Witnesses -/

section Witnesses

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private def mkVec2 (a b : ℝ) : Vec2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then a else b)

private lemma mkVec2_norm_sq (a b : ℝ) : ‖mkVec2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  change a * a + b * b = a ^ 2 + b ^ 2; ring

private lemma mkVec2_norm_axis {a : ℝ} (ha : 0 ≤ a) : ‖mkVec2 a 0‖ = a := by
  have hsq : ‖mkVec2 a 0‖ ^ 2 = a ^ 2 := by rw [mkVec2_norm_sq]; ring
  nlinarith [norm_nonneg (mkVec2 a 0)]

private lemma norm_pos_of_sq_pos {v : Vec2} {r : ℝ} (hr : 0 < r) (hsq : ‖v‖ ^ 2 = r) :
    0 < ‖v‖ := by nlinarith [norm_nonneg v]

/-- **Exact 1-step inverse-Hessian PCG convergence witness on `EuclideanSpace ℝ (Fin 2)`**:
with symmetric coercive `H = diag(2, 3)`, inverse-Hessian preconditioner `M = diag(1/2, 1/3)`,
non-eigenvector gradient `g = (2, 3)`, `S = Metric.closedBall 0 2`, and `tol = 0`, `precondCGIter`
converges in 1 exact interior step (`α = 1 < √2 = τ`) to `p₁ = (-1, -1)` with `halted = true`,
`truncated = false`, `r₁ = 0`, `g + H p₁ = 0`, and `quadObj g H p₁ = -5/2 < 0`. -/
theorem precondCG_invHess_witness :
    let wH : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
    let wM : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 3
    let H := coordDiagCLM wH; let M := coordDiagCLM wM
    let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 wH
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    let st1 := precondCGIter g H M S 0 1
    (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
    (∀ v, 2 * ‖v‖ ^ 2 ≤ ⟪v, H v⟫_ℝ) ∧
    (M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric ∧
    (∀ v, (1 / 3 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) ∧
    st1.halted = true ∧ st1.truncated = false ∧ st1.p ∈ S ∧
    st1.r = 0 ∧ g + H st1.p = 0 ∧ quadObj g H st1.p = -(5 / 2 : ℝ) ∧ quadObj g H st1.p < 0 := by
  dsimp only
  set wH : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  set wM : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1 / 3
  set H := coordDiagCLM wH; set M := coordDiagCLM wM
  set g : Vec2 := WithLp.toLp 2 wH; set S : Set Vec2 := Metric.closedBall (0 : Vec2) 2
  have hg_pos : 0 < ‖g‖ := norm_pos_of_sq_pos (r := 13) (by norm_num)
    (by rw [show g = mkVec2 2 3 from rfl, mkVec2_norm_sq]; norm_num)
  have hd0_eq : -(M g) = mkVec2 (-1) (-1) := by
    ext i; fin_cases i <;> simp [M, wM, g, wH, mkVec2]
  have hHd0 : H (-(M g)) = -g := by
    rw [hd0_eq]; ext i; fin_cases i <;> simp [H, wH, g, mkVec2]
  have hd0_sq : ‖-(M g)‖ ^ 2 = 2 := by rw [hd0_eq, mkVec2_norm_sq]; norm_num
  have hd0_pos : 0 < ‖-(M g)‖ := norm_pos_of_sq_pos (by norm_num) hd0_sq
  have hd0_lt2 : ‖-(M g)‖ < 2 := by nlinarith [hd0_sq, norm_nonneg (-(M g))]
  have hry0 : ⟪g, M g⟫_ℝ = 5 := by
    rw [inner_coordDiagCLM, Fin.sum_univ_two]; dsimp only [wM, g, wH]; norm_num
  have hκ0 : ⟪-(M g), H (-(M g))⟫_ℝ = 5 := by
    rw [hHd0, inner_neg_left, inner_neg_right, neg_neg, real_inner_comm g (M g), hry0]
  have hint0 : IsPrecondInteriorStep H S (precondCGIter g H M S 0 0) := by
    refine ⟨by simp [not_le.mpr hg_pos], by simp [hry0],
      by rw [precondCGIter_zero, precondCGInit_d, hκ0]; norm_num, ?_⟩
    simp only [precondCGIter_zero, precondCGInit_r, precondCGInit_y, precondCGInit_p,
      precondCGInit_d, hry0, hκ0, div_self (by norm_num : (5 : ℝ) ≠ 0)]
    rw [rayExitStep_closedBall_zero (by norm_num) (norm_pos_iff.mp hd0_pos), one_lt_div hd0_pos]
    exact hd0_lt2
  have hst1 : precondCGIter g H M S 0 1 = ⟨-(M g), 0, 0, 0, true, false⟩ := by
    rw [precondCGIter_succ, precondCGStep_of_interior hint0]; dsimp only
    rw [precondCGIter_zero, precondCGInit_p, precondCGInit_r, precondCGInit_y, precondCGInit_d,
      hry0, hκ0, div_self (by norm_num : (5 : ℝ) ≠ 0), hHd0]; simp
  have hq1 : quadObj g H (-(M g)) = -(5 / 2 : ℝ) := by
    rw [quadObj_def, hHd0, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_comm g (M g), hry0]; norm_num
  rw [hst1]
  refine ⟨isSymmetric_coordDiagCLM wH,
    coercive_coordDiagCLM fun i ↦ by fin_cases i <;> norm_num [wH], isSymmetric_coordDiagCLM wM,
    coercive_coordDiagCLM fun i ↦ by fin_cases i <;> norm_num [wM], rfl, rfl,
    by simpa [S, Metric.mem_closedBall, dist_zero_right] using hd0_lt2.le, rfl,
    by rw [hHd0, add_neg_cancel], hq1, by rw [hq1]; norm_num⟩

/-- **Negative-curvature truncation witness on `EuclideanSpace ℝ (Fin 2)`**:
with `H = -id`, `M = (1/2) • id`, `g = (1, 0)`, `S = Metric.closedBall 0 1`, and `tol = 0`,
`precondCGIter` detects negative curvature (`κ = -1/4 ≤ 0`), steps to the boundary `p₁ = (-1, 0)`
(`τ = 2`, `‖p₁‖ = 1`), and achieves `quadObj g H p₁ = -3/2 < 0`. -/
theorem precondCG_negCurv_witness :
    let g : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let H := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let M := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    let st1 := precondCGIter g H M S 0 1
    st1.halted = true ∧ st1.truncated = true ∧ st1.p ∈ S ∧ ‖st1.p‖ = 1 ∧
      quadObj g H st1.p = -(3 / 2 : ℝ) ∧ quadObj g H st1.p < 0 := by
  dsimp only
  set g : Vec2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  set H : Vec2 →L[ℝ] Vec2 := -ContinuousLinearMap.id ℝ Vec2
  set M : Vec2 →L[ℝ] Vec2 := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ Vec2
  set S : Set Vec2 := Metric.closedBall (0 : Vec2) 1
  have hg_norm : ‖g‖ = 1 := mkVec2_norm_axis (by norm_num)
  have hry0 : ⟪g, M g⟫_ℝ = 1 / 2 := by simp [M, real_inner_smul_right, hg_norm]
  have hd0_norm : ‖-(M g)‖ = 1 / 2 := by simp [M, norm_smul, hg_norm]
  have hκ0 : ⟪-(M g), H (-(M g))⟫_ℝ = -(1 / 4 : ℝ) := by
    rw [show H (-(M g)) = -(-(M g)) by rfl, inner_neg_right, real_inner_self_eq_norm_sq, hd0_norm]
    norm_num
  have hτ0 : rayExitStep S 0 (-(M g)) = 2 := by
    rw [rayExitStep_closedBall_zero (by norm_num) (norm_pos_iff.mp (by rw [hd0_norm]; norm_num)),
      hd0_norm]; norm_num
  have hp1_eq : (2 : ℝ) • (-(M g)) = -g := by simp [M, smul_smul]
  have hst1 : precondCGIter g H M S 0 1 = ⟨-g, g + H (-g), M (g + H (-g)), -(M g), true, true⟩ := by
    rw [precondCGIter_succ, precondCGStep_of_nonpos_curv (by simp [hg_norm])
      (by simp only [precondCGIter_zero, precondCGInit_r, precondCGInit_y, hry0]; norm_num)
      (by simp only [precondCGIter_zero, precondCGInit_d, hκ0]; norm_num)]
    simp only [precondCGIter_zero, precondCGInit_p, precondCGInit_d, hτ0, zero_add, hp1_eq]
  have hq1 : quadObj g H (-g) = -(3 / 2 : ℝ) := by
    simp only [quadObj_def, H, neg_apply, ContinuousLinearMap.id_apply, neg_neg, inner_neg_right,
      inner_neg_left, real_inner_self_eq_norm_sq, hg_norm]; norm_num
  rw [hst1]
  refine ⟨rfl, rfl, by simp [S, Metric.mem_closedBall, dist_zero_right, hg_norm],
    by simp [hg_norm], hq1, by rw [hq1]; norm_num⟩

/-- **Non-coercive preconditioner negative & sharpness witness on `EuclideanSpace ℝ (Fin 2)`**:
`M = -id` fails coercivity `∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, M v⟫` for every `c > 0`. Moreover, with
`H = id`, `g = (1, 0)`, `S = Metric.closedBall 0 2`, and `tol = 0`, `precondCGIter` halts at
step `1` via the `ry ≤ 0` guard (`halted = true`, `truncated = false`, `p₁ = 0`) with
`‖g + H p₁‖ = 1 > 0`, proving coercivity of `M` cannot be dropped from
`precondCGIter_norm_residual_le_of_halted_not_truncated`. -/
theorem precondCG_nonCoercive_witness :
    let M := -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let H := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let g : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    let S := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    let st1 := precondCGIter g H M S 0 1
    (¬ ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪v, M v⟫_ℝ) ∧
    st1.halted = true ∧ st1.truncated = false ∧ st1.p = 0 ∧
    ‖g + H st1.p‖ = 1 ∧ ¬ ‖g + H st1.p‖ ≤ 0 := by
  dsimp only
  set M : Vec2 →L[ℝ] Vec2 := -ContinuousLinearMap.id ℝ Vec2
  set H : Vec2 →L[ℝ] Vec2 := ContinuousLinearMap.id ℝ Vec2
  set g : Vec2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  set S : Set Vec2 := Metric.closedBall (0 : Vec2) 2
  have hg_norm : ‖g‖ = 1 := mkVec2_norm_axis (by norm_num)
  have hry0 : ⟪g, M g⟫_ℝ = -1 := by simp [M, hg_norm]
  have hst1 : precondCGIter g H M S 0 1 = { precondCGInit M g 0 with halted := true } := by
    rw [precondCGIter_succ, precondCGStep_of_nonpos_ry (by simp [hg_norm])
      (by simp only [precondCGIter_zero, precondCGInit_r, precondCGInit_y, hry0]; norm_num)]; rfl
  rw [hst1]
  refine ⟨fun ⟨c, hc, hMc⟩ ↦ by have h := hMc g; rw [hry0, hg_norm] at h; linarith,
    rfl, rfl, rfl, by simp [H, hg_norm], by simp [H, hg_norm]⟩
end Witnesses
end Optimization
