module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

/-!
# Alternating Hilbert Projections and Conditional Expectation Residuals

This module develops von Neumann alternating projection convergence, the Friedrichs dual-cosine
geometric contraction bound, and conditional expectation alternating residuals on real Hilbert and
$L^2$ spaces:

- Residual projection operators (`Submodule.residualProjection`), closed joint subspaces
  (`Submodule.jointSubspace`), and alternating residual iterates (`Submodule.alternatingResidual`)
  associated with pairs of subspaces admitting orthogonal projections.
- Strong Hilbert-space convergence of alternating residual iterates to the orthogonal projection
  onto $T_1^\perp \cap T_2^\perp$ (`Submodule.tendsto_alternatingResidual`) and of complementary
  approximations to the orthogonal projection onto $\overline{T_1 + T_2}$
  (`Submodule.tendsto_sub_alternatingResidual`).
- The Friedrichs dual cosine (`Submodule.friedrichsDualCosine`) on the reduced orthogonal
  complements $T_j^\perp \cap (T_1^\perp \cap T_2^\perp)^\perp$, its symmetry and unit-interval
  bounds, the geometric contraction bound (`Submodule.norm_alternatingResidual_sub_le`), and
  explicit nontrivial two-dimensional Euclidean separation witnesses.
- Identification of $L^2$ measurable-subspace residual projections with conditional expectation
  residuals (`MeasureTheory.residualProjection_lpMeas_eq_sub_condExpL2`) and $L^2$ convergence of
  iterated conditional expectation residuals (`MeasureTheory.tendsto_alternatingResidual_lpMeas`,
  `MeasureTheory.tendsto_sub_alternatingResidual_lpMeas`,
  `MeasureTheory.tendsto_iterate_condExpL2_residual`).

## Main declarations

- `Submodule.residualProjection`, `Submodule.jointSubspace`, `Submodule.alternatingResidual`:
  orthogonal residual projection, closed joint subspace, and alternating residual operator powers.
- `Submodule.tendsto_alternatingResidual`, `Submodule.tendsto_sub_alternatingResidual`:
  von Neumann strong convergence of alternating residual iterates and joint-subspace projections.
- `Submodule.friedrichsDualCosine`, `Submodule.norm_alternatingResidual_sub_le`:
  Friedrichs dual cosine between reduced orthogonal complements and geometric contraction bound.
- `Submodule.euclideanAxisZero`, `Submodule.euclideanAxisOne`, `Submodule.euclideanDiagonal`:
  two-dimensional Euclidean subspaces witnessing vanishing and strictly interior contraction rates.
- `MeasureTheory.residualProjection_lpMeas_eq_sub_condExpL2`,
  `MeasureTheory.alternatingResidual_lpMeas_eq_iterate_condExpL2`,
  `MeasureTheory.tendsto_alternatingResidual_lpMeas`,
  `MeasureTheory.tendsto_sub_alternatingResidual_lpMeas`,
  `MeasureTheory.tendsto_iterate_condExpL2_residual`:
  conditional expectation residual operators and their $L^2$ alternating projection convergence.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped InnerProductSpace Topology

namespace Submodule

/-! ### Residual projections, joint subspaces, and alternating iterates -/

section BasicProjections

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The orthogonal residual projection operator $\mathrm{id}_H - P_T$ onto the orthogonal
complement of a submodule $T \subseteq H$ admitting an orthogonal projection. -/
noncomputable def residualProjection (T : Submodule ℝ H) [T.HasOrthogonalProjection] :
    H →L[ℝ] H :=
  ContinuousLinearMap.id ℝ H - T.starProjection

/-- Definitional equality for `Submodule.residualProjection`. -/
theorem residualProjection_def (T : Submodule ℝ H) [T.HasOrthogonalProjection] :
    T.residualProjection = ContinuousLinearMap.id ℝ H - T.starProjection := rfl

/-- Pointwise evaluation of `Submodule.residualProjection`. -/
@[simp, grind =]
theorem residualProjection_apply (T : Submodule ℝ H) [T.HasOrthogonalProjection] (x : H) :
    T.residualProjection x = x - T.starProjection x := rfl

/-- The residual projection $\mathrm{id}_H - P_T$ coincides with the orthogonal projection onto
$T^\perp$. -/
theorem residualProjection_eq_orthogonal_starProjection (T : Submodule ℝ H)
    [T.HasOrthogonalProjection] :
    T.residualProjection = Tᗮ.starProjection :=
  T.starProjection_orthogonal.symm

/-- The residual projection has operator norm at most $1$. -/
theorem norm_residualProjection_le (T : Submodule ℝ H) [T.HasOrthogonalProjection] :
    ‖T.residualProjection‖ ≤ 1 :=
  T.residualProjection_eq_orthogonal_starProjection ▸ Tᗮ.starProjection_norm_le

/-- The residual projection is norm non-increasing on every vector $x \in H$. -/
theorem norm_residualProjection_apply_le (T : Submodule ℝ H) [T.HasOrthogonalProjection] (x : H) :
    ‖T.residualProjection x‖ ≤ ‖x‖ :=
  T.residualProjection_eq_orthogonal_starProjection ▸ Tᗮ.norm_starProjection_apply_le x

/-- Idempotence of `Submodule.residualProjection` under composition. -/
@[simp]
theorem residualProjection_comp_self (T : Submodule ℝ H) [T.HasOrthogonalProjection] :
    T.residualProjection ∘L T.residualProjection = T.residualProjection :=
  T.residualProjection_eq_orthogonal_starProjection ▸ Tᗮ.isIdempotentElem_starProjection

/-- The residual projection is symmetric with respect to the real inner product. -/
theorem inner_residualProjection_left (T : Submodule ℝ H) [T.HasOrthogonalProjection] (x y : H) :
    ⟪T.residualProjection x, y⟫_ℝ = ⟪x, T.residualProjection y⟫_ℝ :=
  T.residualProjection_eq_orthogonal_starProjection ▸ Tᗮ.inner_starProjection_left_eq_right x y

/-- Vectors in $T^\perp$ are fixed by `T.residualProjection`. -/
theorem residualProjection_eq_self_of_mem_orthogonal (T : Submodule ℝ H)
    [T.HasOrthogonalProjection] {x : H} (hx : x ∈ Tᗮ) :
    T.residualProjection x = x :=
  T.residualProjection_eq_orthogonal_starProjection ▸ Tᗮ.starProjection_eq_self_iff.mpr hx

/-- Vectors in $T$ are annihilated by `T.residualProjection`. -/
theorem residualProjection_eq_zero_of_mem (T : Submodule ℝ H) [T.HasOrthogonalProjection]
    {x : H} (hx : x ∈ T) :
    T.residualProjection x = 0 := by
  rw [residualProjection_apply, T.starProjection_eq_self_iff.mpr hx, sub_self]

/-- The closed joint subspace $\overline{T_1 + T_2}$ generated by two submodules
$T_1, T_2 \subseteq H$. -/
def jointSubspace (T₁ T₂ : Submodule ℝ H) : Submodule ℝ H :=
  (T₁ ⊔ T₂).topologicalClosure

/-- Definitional equality for `Submodule.jointSubspace`. -/
theorem jointSubspace_def (T₁ T₂ : Submodule ℝ H) :
    T₁.jointSubspace T₂ = (T₁ ⊔ T₂).topologicalClosure := rfl

/-- The joint subspace $\overline{T_1 + T_2}$ is topologically closed in $H$. -/
theorem isClosed_jointSubspace (T₁ T₂ : Submodule ℝ H) :
    IsClosed (T₁.jointSubspace T₂ : Set H) :=
  (T₁ ⊔ T₂).isClosed_topologicalClosure

/-- Symmetry of the closed joint subspace $\overline{T_1 + T_2} = \overline{T_2 + T_1}$. -/
theorem jointSubspace_comm (T₁ T₂ : Submodule ℝ H) :
    T₁.jointSubspace T₂ = T₂.jointSubspace T₁ := by
  rw [jointSubspace_def, jointSubspace_def, sup_comm]

/-- The orthogonal complement of $\overline{T_1 + T_2}$ is $T_1^\perp \cap T_2^\perp$. -/
theorem orthogonal_jointSubspace (T₁ T₂ : Submodule ℝ H) :
    (T₁.jointSubspace T₂)ᗮ = T₁ᗮ ⊓ T₂ᗮ := by
  rw [jointSubspace_def, orthogonal_closure, inf_orthogonal]

/-- The $m$-step alternating residual operator $((I - P_{T_2})(I - P_{T_1}))^m$ on $H$. -/
noncomputable def alternatingResidual (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] (m : ℕ) : H →L[ℝ] H :=
  (T₂.residualProjection ∘L T₁.residualProjection) ^ m

/-- Definitional equality for `Submodule.alternatingResidual`. -/
theorem alternatingResidual_def (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] (m : ℕ) :
    T₁.alternatingResidual T₂ m = (T₂.residualProjection ∘L T₁.residualProjection) ^ m := rfl

/-- At step $0$, `Submodule.alternatingResidual` is the identity operator on $H$. -/
@[simp, grind =]
theorem alternatingResidual_zero (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] :
    T₁.alternatingResidual T₂ 0 = ContinuousLinearMap.id ℝ H := by
  rw [alternatingResidual_def, pow_zero, ContinuousLinearMap.one_def]

/-- One step of `alternatingResidual` applies `T₁.residualProjection` followed by
`T₂.residualProjection`. -/
theorem alternatingResidual_one (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] :
    T₁.alternatingResidual T₂ 1 = T₂.residualProjection ∘L T₁.residualProjection := by
  rw [alternatingResidual_def, pow_one]

/-- Step recursion for `alternatingResidual`. -/
theorem alternatingResidual_succ (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] (m : ℕ) :
    T₁.alternatingResidual T₂ (m + 1) =
      (T₂.residualProjection ∘L T₁.residualProjection) ∘L T₁.alternatingResidual T₂ m := by
  rw [alternatingResidual_def, pow_succ', ContinuousLinearMap.mul_def, alternatingResidual_def]

/-- Every vector in $T_1^\perp \cap T_2^\perp$ is fixed by all alternating residual iterates. -/
theorem alternatingResidual_eq_self_of_mem (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] {x : H} (hx : x ∈ T₁ᗮ ⊓ T₂ᗮ)
    (m : ℕ) :
    T₁.alternatingResidual T₂ m x = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [alternatingResidual_succ, comp_apply, ih, comp_apply,
      T₁.residualProjection_eq_self_of_mem_orthogonal hx.1,
      T₂.residualProjection_eq_self_of_mem_orthogonal hx.2]

private theorem starProjection_congr {U V : Submodule ℝ H} [U.HasOrthogonalProjection]
    [V.HasOrthogonalProjection] (h : U = V) (x : H) :
    U.starProjection x = V.starProjection x := by
  subst h; rfl

end BasicProjections

/-! ### Completeness instances and von Neumann alternating projection convergence -/

section VonNeumannConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a complete real inner product space, the closed joint subspace $\overline{T_1 + T_2}$ is
complete. -/
instance instCompleteSpaceJointSubspace (T₁ T₂ : Submodule ℝ H) :
    CompleteSpace (T₁.jointSubspace T₂) :=
  (isClosed_jointSubspace T₁ T₂).completeSpace_coe

/-- In a complete real inner product space, the intersection $T_1^\perp \cap T_2^\perp$ of two
orthogonal complements is closed and hence complete. -/
scoped instance instCompleteSpaceInfOrthogonal (T₁ T₂ : Submodule ℝ H) :
    CompleteSpace ↥(T₁ᗮ ⊓ T₂ᗮ) :=
  (T₁.isClosed_orthogonal.inter T₂.isClosed_orthogonal).completeSpace_coe

/-- In a real Hilbert space, the orthogonal complement of $T_1^\perp \cap T_2^\perp$ is the closed
joint subspace $\overline{T_1 + T_2}$. -/
theorem orthogonal_inf_orthogonal (T₁ T₂ : Submodule ℝ H) :
    (T₁ᗮ ⊓ T₂ᗮ)ᗮ = T₁.jointSubspace T₂ := by
  rw [← orthogonal_jointSubspace, orthogonal_orthogonal]

private noncomputable def sandwichOp (T₁ T₂ : Submodule ℝ H) : H →L[ℝ] H :=
  T₁ᗮ.starProjection ∘L T₂ᗮ.starProjection ∘L T₁ᗮ.starProjection

private theorem inner_sandwichOp_left (T₁ T₂ : Submodule ℝ H) (x y : H) :
    ⟪sandwichOp T₁ T₂ x, y⟫_ℝ = ⟪x, sandwichOp T₁ T₂ y⟫_ℝ := by
  dsimp [sandwichOp]
  rw [T₁ᗮ.inner_starProjection_left_eq_right, T₂ᗮ.inner_starProjection_left_eq_right,
    T₁ᗮ.inner_starProjection_left_eq_right]

private theorem inner_sandwichOp_pow_left (T₁ T₂ : Submodule ℝ H) (k : ℕ) (x y : H) :
    ⟪(sandwichOp T₁ T₂ ^ k) x, y⟫_ℝ = ⟪x, (sandwichOp T₁ T₂ ^ k) y⟫_ℝ := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply, inner_sandwichOp_left, ih,
      ← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ, pow_succ',
      ContinuousLinearMap.mul_def]

private theorem norm_sandwichOp_pow_le (T₁ T₂ : Submodule ℝ H) (k : ℕ) :
    ‖sandwichOp T₁ T₂ ^ k‖ ≤ 1 := by
  have h1 : ‖sandwichOp T₁ T₂‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]
    exact (T₁ᗮ.norm_starProjection_apply_le _).trans
      ((T₂ᗮ.norm_starProjection_apply_le _).trans (T₁ᗮ.norm_starProjection_apply_le x))
  induction k with
  | zero => rw [pow_zero, ContinuousLinearMap.one_def]; exact norm_id_le
  | succ k ih =>
    rw [pow_succ']
    exact (opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (sandwichOp T₁ T₂ ^ k)])

private theorem inner_sandwichOp_self (T₁ T₂ : Submodule ℝ H) (x : H) :
    ⟪sandwichOp T₁ T₂ x, x⟫_ℝ = ‖T₂ᗮ.starProjection (T₁ᗮ.starProjection x)‖ ^ 2 := by
  dsimp [sandwichOp]
  rw [T₁ᗮ.inner_starProjection_left_eq_right]
  have hsymm := T₂ᗮ.inner_starProjection_left_eq_right
    (T₂ᗮ.starProjection (T₁ᗮ.starProjection x)) (T₁ᗮ.starProjection x)
  rw [T₂ᗮ.starProjection_eq_self_iff.mpr (T₂ᗮ.starProjection_apply_mem _)] at hsymm
  rw [hsymm, real_inner_self_eq_norm_sq]

private theorem inner_sandwichOp_pow_self_nonneg (T₁ T₂ : Submodule ℝ H) (k : ℕ) (x : H) :
    0 ≤ ⟪(sandwichOp T₁ T₂ ^ k) x, x⟫_ℝ := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [show 2 * j = j + j by omega, pow_add, ContinuousLinearMap.mul_def, comp_apply,
      inner_sandwichOp_pow_left, real_inner_self_eq_norm_sq]
    positivity
  · rw [show 2 * j + 1 = j + (1 + j) by omega, pow_add, pow_add, pow_one,
      ContinuousLinearMap.mul_def, comp_apply, inner_sandwichOp_pow_left,
      ContinuousLinearMap.mul_def, comp_apply, inner_sandwichOp_self]
    positivity

private theorem inner_sandwichOp_pow_sub_nonneg (T₁ T₂ : Submodule ℝ H) (k : ℕ) (v : H) :
    0 ≤ ⟪(sandwichOp T₁ T₂ ^ k) ((ContinuousLinearMap.id ℝ H - sandwichOp T₁ T₂) v), v⟫_ℝ := by
  set A := sandwichOp T₁ T₂
  have hcomm : ∀ j : ℕ, (A ^ j) ((ContinuousLinearMap.id ℝ H - A) v) =
      (ContinuousLinearMap.id ℝ H - A) ((A ^ j) v) := fun j ↦ by
    have hcommA : (A ^ j) (A v) = A ((A ^ j) v) := by
      change (A ^ j * A) v = (A * A ^ j) v; rw [← pow_succ, pow_succ']
    simp only [sub_apply, id_apply, map_sub, hcommA]
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [show 2 * j = j + j by omega, pow_add, ContinuousLinearMap.mul_def, comp_apply,
      inner_sandwichOp_pow_left, hcomm j, sub_apply, id_apply, inner_sub_left,
      real_inner_self_eq_norm_sq, inner_sandwichOp_self, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((T₂ᗮ.norm_starProjection_apply_le _).trans (T₁ᗮ.norm_starProjection_apply_le _)) 2
  · rw [show 2 * j + 1 = j + (1 + j) by omega, pow_add, ContinuousLinearMap.mul_def, comp_apply,
      inner_sandwichOp_pow_left, pow_add, pow_one, ContinuousLinearMap.mul_def, comp_apply,
      hcomm j, sub_apply, id_apply, map_sub, inner_sub_left,
      inner_sandwichOp_left T₁ T₂ (A ((A ^ j) v)) ((A ^ j) v),
      real_inner_self_eq_norm_sq, inner_sandwichOp_self, sub_nonneg]
    exact pow_le_pow_left₀ (norm_nonneg _) (T₁ᗮ.norm_starProjection_apply_le _) 2

private theorem tendsto_sandwichOp_pow_sub_apply (T₁ T₂ : Submodule ℝ H) (v : H) :
    Tendsto (fun r ↦ (sandwichOp T₁ T₂ ^ r) ((ContinuousLinearMap.id ℝ H - sandwichOp T₁ T₂) v))
      atTop (𝓝 0) := by
  set A := sandwichOp T₁ T₂
  set D := ContinuousLinearMap.id ℝ H - A
  let a : ℕ → ℝ := fun k ↦ ⟪(A ^ k) (D v), v⟫_ℝ
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ inner_sandwichOp_pow_sub_nonneg T₁ T₂ k v
  have ha_step : ∀ k, a k = ⟪(A ^ k) v, v⟫_ℝ - ⟪(A ^ (k + 1)) v, v⟫_ℝ := fun k ↦ by
    have hpow : (A ^ k) (A v) = (A ^ (k + 1)) v := by
      change (A ^ k * A) v = (A ^ (k + 1)) v; rw [← pow_succ]
    simp only [a, D, sub_apply, id_apply, map_sub, inner_sub_left, hpow]
  have ha_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k ≤ ‖v‖ ^ 2 := fun N ↦ by
    have htel : ∑ k ∈ Finset.range N, a k = ⟪(A ^ 0) v, v⟫_ℝ - ⟪(A ^ N) v, v⟫_ℝ := by
      simp_rw [ha_step]; exact Finset.sum_range_sub' (fun k ↦ ⟪(A ^ k) v, v⟫_ℝ) N
    rw [htel, pow_zero, ContinuousLinearMap.one_def, id_apply, real_inner_self_eq_norm_sq]
    linarith [inner_sandwichOp_pow_self_nonneg T₁ T₂ N v]
  have ha_tendsto : Tendsto a atTop (𝓝 0) :=
    (summable_of_sum_range_le ha_nonneg ha_sum_le).tendsto_atTop_zero
  have hnorm_sq : ∀ r : ℕ, ‖(A ^ r) (D v)‖ ^ 2 ≤ a (2 * r) := fun r ↦ by
    have hid : ‖(A ^ r) (D v)‖ ^ 2 = a (2 * r) - a (2 * r + 1) := by
      calc ‖(A ^ r) (D v)‖ ^ 2
          = ⟪(A ^ r) (D v), (A ^ r) (D v)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪D v, (A ^ r) ((A ^ r) (D v))⟫_ℝ := inner_sandwichOp_pow_left T₁ T₂ r _ _
        _ = ⟪(A ^ (2 * r)) (D v), D v⟫_ℝ := by
          rw [real_inner_comm]; congr 1
          change (A ^ r * A ^ r) (D v) = (A ^ (2 * r)) (D v)
          rw [← pow_add, show r + r = 2 * r by omega]
        _ = ⟪(A ^ (2 * r)) (D v), v⟫_ℝ - ⟪(A ^ (2 * r)) (D v), A v⟫_ℝ :=
          inner_sub_right _ _ _
        _ = a (2 * r) - a (2 * r + 1) := by
          congr 1; rw [← inner_sandwichOp_left T₁ T₂ _ v]; congr 1
          change (A * A ^ (2 * r)) (D v) = (A ^ (2 * r + 1)) (D v); rw [← pow_succ']
    linarith [ha_nonneg (2 * r + 1)]
  have hsq_tendsto : Tendsto (fun r ↦ ‖(A ^ r) (D v)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hnorm_sq
      (ha_tendsto.comp (tendsto_id.const_mul_atTop' two_pos))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tendsto).congr
    fun r ↦ Real.sqrt_sq (norm_nonneg _)

private theorem sandwichOp_eq_self_iff (T₁ T₂ : Submodule ℝ H) (x : H) :
    sandwichOp T₁ T₂ x = x ↔ x ∈ T₁ᗮ ⊓ T₂ᗮ := by
  constructor
  · intro hx
    have hx₁ : x ∈ T₁ᗮ := hx ▸ T₁ᗮ.starProjection_apply_mem _
    have hQ₁x : T₁ᗮ.starProjection x = x := T₁ᗮ.starProjection_eq_self_iff.mpr hx₁
    have hnorm : ‖T₂ᗮ.starProjection x‖ = ‖x‖ := by
      refine le_antisymm (T₂ᗮ.norm_starProjection_apply_le x) ?_
      calc ‖x‖ = ‖sandwichOp T₁ T₂ x‖ := by rw [hx]
        _ = ‖T₁ᗮ.starProjection (T₂ᗮ.starProjection x)‖ := by simp [sandwichOp, hQ₁x]
        _ ≤ ‖T₂ᗮ.starProjection x‖ := T₁ᗮ.norm_starProjection_apply_le _
    exact ⟨hx₁, (T₂ᗮ.mem_iff_norm_starProjection x).mpr hnorm⟩
  · rintro ⟨hx₁, hx₂⟩
    simp [sandwichOp, T₁ᗮ.starProjection_eq_self_iff.mpr hx₁,
      T₂ᗮ.starProjection_eq_self_iff.mpr hx₂]

private theorem topologicalClosure_range_sub_sandwichOp (T₁ T₂ : Submodule ℝ H) :
    Submodule.topologicalClosure
        (LinearMap.range (ContinuousLinearMap.id ℝ H - sandwichOp T₁ T₂).toLinearMap) =
      (T₁ᗮ ⊓ T₂ᗮ)ᗮ := by
  set D : H →L[ℝ] H := ContinuousLinearMap.id ℝ H - sandwichOp T₁ T₂
  have hDsymm : ∀ u w : H, ⟪D u, w⟫_ℝ = ⟪u, D w⟫_ℝ := fun u w ↦ by
    simp only [D, sub_apply, id_apply, inner_sub_left, inner_sub_right, inner_sandwichOp_left]
  have horth : (LinearMap.range D.toLinearMap)ᗮ = T₁ᗮ ⊓ T₂ᗮ := by
    ext y
    rw [mem_orthogonal, ← sandwichOp_eq_self_iff]
    constructor
    · intro hy
      have h0 : ⟪D (D y), y⟫_ℝ = 0 := hy (D (D y)) ⟨D y, rfl⟩
      rw [hDsymm] at h0
      have hsub : y - sandwichOp T₁ T₂ y = 0 := inner_self_eq_zero.mp h0
      exact (sub_eq_zero.mp hsub).symm
    · intro hy u ⟨v, hv⟩
      have hDy : D y = 0 := sub_eq_zero.mpr hy.symm
      rw [← hv]
      change ⟪D v, y⟫_ℝ = 0
      rw [hDsymm, hDy, inner_zero_right]
  rw [← Submodule.orthogonal_orthogonal_eq_closure (K := LinearMap.range D.toLinearMap), horth]

private theorem tendsto_sandwichOp_pow_of_mem_orthogonal (T₁ T₂ : Submodule ℝ H)
    {g : H} (hg : g ∈ (T₁ᗮ ⊓ T₂ᗮ)ᗮ) :
    Tendsto (fun r ↦ (sandwichOp T₁ T₂ ^ r) g) atTop (𝓝 0) := by
  set A := sandwichOp T₁ T₂
  set D := ContinuousLinearMap.id ℝ H - A
  rw [NormedAddCommGroup.tendsto_atTop]
  intro ε hε
  have hg_cl : g ∈ closure (LinearMap.range D.toLinearMap : Set H) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_range_sub_sandwichOp]
    exact hg
  obtain ⟨y, ⟨v, rfl⟩, hgy⟩ := Metric.mem_closure_iff.mp hg_cl (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hgy
  obtain ⟨N, hN⟩ := (NormedAddCommGroup.tendsto_atTop.mp
    (tendsto_sandwichOp_pow_sub_apply T₁ T₂ v)) (ε / 2) (half_pos hε)
  refine ⟨N, fun r hr ↦ ?_⟩
  rw [sub_zero,
    show (A ^ r) g = (A ^ r) (g - D v) + (A ^ r) (D v) by rw [← map_add, sub_add_cancel]]
  have h1 : ‖(A ^ r) (g - D v)‖ ≤ ‖g - D v‖ :=
    (le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right (norm_sandwichOp_pow_le T₁ T₂ r)
      (norm_nonneg _)).trans_eq (one_mul _))
  have h2 : ‖(A ^ r) (D v)‖ < ε / 2 := by simpa only [sub_zero] using hN r hr
  exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt (h1.trans hgy.le) h2).trans_eq
    (add_halves ε))

private theorem norm_sq_comp_pow_succ_eq_inner_sandwichOp_pow (T₁ T₂ : Submodule ℝ H)
    (m : ℕ) (x : H) :
    ‖((T₂ᗮ.starProjection ∘L T₁ᗮ.starProjection) ^ (m + 1)) x‖ ^ 2 =
      ⟪(sandwichOp T₁ T₂ ^ (2 * m + 1)) x, x⟫_ℝ := by
  set Q₁ := T₁ᗮ.starProjection
  set Q₂ := T₂ᗮ.starProjection
  set B := Q₂ ∘L Q₁
  set A := sandwichOp T₁ T₂
  have hQ₁A : ∀ z : H, Q₁ (A z) = A z := fun z ↦
    T₁ᗮ.starProjection_eq_self_iff.mpr (T₁ᗮ.starProjection_apply_mem _)
  have hAB : A ∘L B = A ^ 2 := by
    ext z; change A (B z) = A (A z); dsimp [A, B, sandwichOp]
    rw [T₁ᗮ.starProjection_eq_self_iff.mpr (T₁ᗮ.starProjection_apply_mem _)]
  induction m generalizing x with
  | zero =>
    simp only [zero_add, mul_zero, pow_one]
    exact (inner_sandwichOp_self T₁ T₂ x).symm
  | succ m ih =>
    rw [pow_succ B (m + 1), ContinuousLinearMap.mul_def, comp_apply, ih (B x)]
    have hleft : (A ^ (2 * m + 1)) (B x) = (A ^ (2 * m + 2)) x := by
      calc (A ^ (2 * m + 1)) (B x)
          = (A ^ (2 * m)) (A (B x)) := by rw [pow_succ, ContinuousLinearMap.mul_def, comp_apply]
        _ = (A ^ (2 * m)) ((A ^ 2) x) := by change (A ^ (2 * m)) ((A ∘L B) x) = _; rw [hAB]
        _ = (A ^ (2 * m + 2)) x := by rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_add]
    have hQ₁w : Q₁ ((A ^ (2 * m + 2)) x) = (A ^ (2 * m + 2)) x := by
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ',
        ContinuousLinearMap.mul_def, comp_apply]
      exact hQ₁A _
    rw [hleft]
    calc ⟪(A ^ (2 * m + 2)) x, B x⟫_ℝ
        = ⟪Q₂ ((A ^ (2 * m + 2)) x), Q₁ x⟫_ℝ := (T₂ᗮ.inner_starProjection_left_eq_right _ _).symm
      _ = ⟪Q₁ (Q₂ ((A ^ (2 * m + 2)) x)), x⟫_ℝ := (T₁ᗮ.inner_starProjection_left_eq_right _ _).symm
      _ = ⟪A ((A ^ (2 * m + 2)) x), x⟫_ℝ := by
          change _ = ⟪Q₁ (Q₂ (Q₁ ((A ^ (2 * m + 2)) x))), x⟫_ℝ; rw [hQ₁w]
      _ = ⟪(A ^ (2 * (m + 1) + 1)) x, x⟫_ℝ := by
          rw [← comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ',
            show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega]

/-- **Von Neumann alternating projection theorem (residual form)**: for any two submodules
$T_1, T_2 \subseteq H$ of a real Hilbert space admitting orthogonal projections and every $f \in H$,
the alternating residual iterates $((I - P_{T_2})(I - P_{T_1}))^m f$ converge strongly in $H$ to
the orthogonal projection of $f$ onto $T_1^\perp \cap T_2^\perp$. -/
theorem tendsto_alternatingResidual (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] (f : H) :
    Tendsto (fun m ↦ T₁.alternatingResidual T₂ m f) atTop
      (𝓝 ((T₁ᗮ ⊓ T₂ᗮ).starProjection f)) := by
  set M : Submodule ℝ H := T₁ᗮ ⊓ T₂ᗮ
  set p := M.starProjection f
  set g := f - p
  have hp_mem : p ∈ M := M.starProjection_apply_mem f
  have hg_mem : g ∈ Mᗮ := M.sub_starProjection_mem_orthogonal f
  set B := T₂ᗮ.starProjection ∘L T₁ᗮ.starProjection
  have hB_eq : T₂.residualProjection ∘L T₁.residualProjection = B := by
    rw [residualProjection_eq_orthogonal_starProjection,
      residualProjection_eq_orthogonal_starProjection]
  have hA_odd : Tendsto (fun m ↦ (sandwichOp T₁ T₂ ^ (2 * m + 1)) g) atTop (𝓝 0) :=
    (tendsto_sandwichOp_pow_of_mem_orthogonal T₁ T₂ hg_mem).comp
      (tendsto_atTop_mono (fun m : ℕ ↦ by dsimp; omega) tendsto_id)
  have hinner : Tendsto (fun m ↦ ⟪(sandwichOp T₁ T₂ ^ (2 * m + 1)) g, g⟫_ℝ) atTop (𝓝 0) := by
    simpa using hA_odd.inner (tendsto_const_nhds (x := g))
  have hsq : Tendsto (fun m ↦ ‖(B ^ (m + 1)) g‖ ^ 2) atTop (𝓝 0) :=
    hinner.congr fun m ↦ (norm_sq_comp_pow_succ_eq_inner_sandwichOp_pow T₁ T₂ m g).symm
  have hsucc : Tendsto (fun m ↦ (B ^ (m + 1)) g) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr
      fun m ↦ Real.sqrt_sq (norm_nonneg _)
  have hg_zero : Tendsto (fun m ↦ T₁.alternatingResidual T₂ m g) atTop (𝓝 0) := by
    simpa only [alternatingResidual_def, hB_eq] using (tendsto_add_atTop_iff_nat 1).mp hsucc
  have hdecomp : ∀ m : ℕ, T₁.alternatingResidual T₂ m f = p + T₁.alternatingResidual T₂ m g :=
    fun m ↦ by
      rw [show f = p + g by simp [g], map_add, alternatingResidual_eq_self_of_mem T₁ T₂ hp_mem m]
  simpa only [hdecomp, add_zero] using tendsto_const_nhds.add hg_zero

/-- **Von Neumann alternating projection theorem (joint-subspace form)**: for any two submodules
$T_1, T_2 \subseteq H$ of a real Hilbert space admitting orthogonal projections and every $f \in H$,
the complementary approximations $f - ((I - P_{T_2})(I - P_{T_1}))^m f$ converge strongly in $H$ to
the orthogonal projection of $f$ onto $\overline{T_1 + T_2}$. -/
theorem tendsto_sub_alternatingResidual (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] (f : H) :
    Tendsto (fun m ↦ f - T₁.alternatingResidual T₂ m f) atTop
      (𝓝 ((T₁.jointSubspace T₂).starProjection f)) := by
  rw [starProjection_congr (orthogonal_inf_orthogonal T₁ T₂).symm f, starProjection_orthogonal_val]
  exact tendsto_const_nhds.sub (tendsto_alternatingResidual T₁ T₂ f)

end VonNeumannConvergence

/-! ### Friedrichs dual cosine and geometric contraction bound -/

section FriedrichsAngle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def friedrichsCosineSet (T₁ T₂ : Submodule ℝ H) : Set ℝ :=
  {r : ℝ | ∃ u₁ ∈ T₁ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ, ∃ u₂ ∈ T₂ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ,
    ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|}

private theorem zero_mem_friedrichsCosineSet (T₁ T₂ : Submodule ℝ H) :
    (0 : ℝ) ∈ friedrichsCosineSet T₁ T₂ :=
  ⟨0, zero_mem _, 0, zero_mem _, by simp, by simp, by simp⟩

private theorem nonempty_friedrichsCosineSet (T₁ T₂ : Submodule ℝ H) :
    (friedrichsCosineSet T₁ T₂).Nonempty :=
  ⟨0, zero_mem_friedrichsCosineSet T₁ T₂⟩

private theorem bddAbove_friedrichsCosineSet (T₁ T₂ : Submodule ℝ H) :
    BddAbove (friedrichsCosineSet T₁ T₂) := by
  refine ⟨1, ?_⟩
  rintro r ⟨u₁, -, u₂, -, hu₁, hu₂, rfl⟩
  exact (abs_real_inner_le_norm u₁ u₂).trans (by nlinarith [norm_nonneg u₁, norm_nonneg u₂])

/-- The **Friedrichs dual cosine** between the orthogonal complements of two submodules
$T_1, T_2 \subseteq H$, defined as the supremum of $|\langle u_1, u_2 \rangle|$ over vectors
$u_1 \in T_1^\perp \cap (T_1^\perp \cap T_2^\perp)^\perp$ and
$u_2 \in T_2^\perp \cap (T_1^\perp \cap T_2^\perp)^\perp$ satisfying $\|u_1\| \le 1$ and
$\|u_2\| \le 1$. -/
noncomputable def friedrichsDualCosine (T₁ T₂ : Submodule ℝ H) : ℝ :=
  sSup {r : ℝ | ∃ u₁ ∈ T₁ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ, ∃ u₂ ∈ T₂ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ,
    ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|}

/-- Definitional equality for `Submodule.friedrichsDualCosine`. -/
theorem friedrichsDualCosine_def (T₁ T₂ : Submodule ℝ H) :
    T₁.friedrichsDualCosine T₂ =
      sSup {r : ℝ | ∃ u₁ ∈ T₁ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ, ∃ u₂ ∈ T₂ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ,
        ‖u₁‖ ≤ 1 ∧ ‖u₂‖ ≤ 1 ∧ r = |⟪u₁, u₂⟫_ℝ|} := rfl

/-- The Friedrichs dual cosine is nonnegative. -/
theorem friedrichsDualCosine_nonneg (T₁ T₂ : Submodule ℝ H) :
    0 ≤ T₁.friedrichsDualCosine T₂ :=
  le_csSup (bddAbove_friedrichsCosineSet T₁ T₂) (zero_mem_friedrichsCosineSet T₁ T₂)

/-- The Friedrichs dual cosine is at most $1$. -/
theorem friedrichsDualCosine_le_one (T₁ T₂ : Submodule ℝ H) :
    T₁.friedrichsDualCosine T₂ ≤ 1 := by
  refine csSup_le (nonempty_friedrichsCosineSet T₁ T₂) ?_
  rintro r ⟨u₁, -, u₂, -, hu₁, hu₂, rfl⟩
  exact (abs_real_inner_le_norm u₁ u₂).trans (by nlinarith [norm_nonneg u₁, norm_nonneg u₂])

/-- The Friedrichs dual cosine is symmetric in its two submodule arguments. -/
theorem friedrichsDualCosine_comm (T₁ T₂ : Submodule ℝ H) :
    T₁.friedrichsDualCosine T₂ = T₂.friedrichsDualCosine T₁ := by
  change sSup (friedrichsCosineSet T₁ T₂) = sSup (friedrichsCosineSet T₂ T₁)
  congr 1; ext r; constructor
  · rintro ⟨u₁, hu₁, u₂, hu₂, hn₁, hn₂, rfl⟩
    exact ⟨u₂, by simpa [inf_comm (a := T₁ᗮ)] using hu₂,
      u₁, by simpa [inf_comm (a := T₁ᗮ)] using hu₁, hn₂, hn₁, by rw [real_inner_comm]⟩
  · rintro ⟨u₂, hu₂, u₁, hu₁, hn₂, hn₁, rfl⟩
    exact ⟨u₁, by simpa [inf_comm (a := T₁ᗮ)] using hu₁,
      u₂, by simpa [inf_comm (a := T₁ᗮ)] using hu₂, hn₁, hn₂, by rw [real_inner_comm]⟩

/-- Bilinear inner-product bound controlled by `Submodule.friedrichsDualCosine` on the reduced
orthogonal complements $T_1^\perp \cap (T_1^\perp \cap T_2^\perp)^\perp$ and
$T_2^\perp \cap (T_1^\perp \cap T_2^\perp)^\perp$. -/
theorem abs_inner_le_friedrichsDualCosine_mul (T₁ T₂ : Submodule ℝ H) {u₁ u₂ : H}
    (hu₁ : u₁ ∈ T₁ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ) (hu₂ : u₂ ∈ T₂ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ) :
    |⟪u₁, u₂⟫_ℝ| ≤ T₁.friedrichsDualCosine T₂ * ‖u₁‖ * ‖u₂‖ := by
  by_cases h1 : u₁ = 0
  · simp [h1]
  by_cases h2 : u₂ = 0
  · simp [h2]
  have hn1 : 0 < ‖u₁‖ := norm_pos_iff.mpr h1
  have hn2 : 0 < ‖u₂‖ := norm_pos_iff.mpr h2
  let v₁ : H := ‖u₁‖⁻¹ • u₁
  let v₂ : H := ‖u₂‖⁻¹ • u₂
  have hv₁_norm : ‖v₁‖ ≤ 1 := by simp [v₁, norm_smul, inv_mul_cancel₀ hn1.ne']
  have hv₂_norm : ‖v₂‖ ≤ 1 := by simp [v₂, norm_smul, inv_mul_cancel₀ hn2.ne']
  have hle : |⟪v₁, v₂⟫_ℝ| ≤ T₁.friedrichsDualCosine T₂ :=
    le_csSup (bddAbove_friedrichsCosineSet T₁ T₂)
      ⟨v₁, Submodule.smul_mem _ _ hu₁, v₂, Submodule.smul_mem _ _ hu₂, hv₁_norm, hv₂_norm, rfl⟩
  have hscale : |⟪v₁, v₂⟫_ℝ| * (‖u₁‖ * ‖u₂‖) = |⟪u₁, u₂⟫_ℝ| := by
    simp only [v₁, v₂, real_inner_smul_left, real_inner_smul_right, abs_mul,
      abs_of_pos (inv_pos.mpr hn1), abs_of_pos (inv_pos.mpr hn2)]
    field_simp [hn1.ne', hn2.ne']
  calc |⟪u₁, u₂⟫_ℝ| = |⟪v₁, v₂⟫_ℝ| * (‖u₁‖ * ‖u₂‖) := hscale.symm
    _ ≤ T₁.friedrichsDualCosine T₂ * (‖u₁‖ * ‖u₂‖) :=
      mul_le_mul_of_nonneg_right hle (mul_nonneg hn1.le hn2.le)
    _ = T₁.friedrichsDualCosine T₂ * ‖u₁‖ * ‖u₂‖ := (mul_assoc _ _ _).symm

private theorem starProjection_orthogonal_mem_reduced_right (T₁ T₂ : Submodule ℝ H)
    [T₂.HasOrthogonalProjection] {w : H} (hw : w ∈ (T₁ᗮ ⊓ T₂ᗮ)ᗮ) :
    T₂ᗮ.starProjection w ∈ T₂ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ := by
  refine ⟨T₂ᗮ.starProjection_apply_mem w, ?_⟩
  rw [SetLike.mem_coe, mem_orthogonal]
  intro z hz
  rw [← T₂ᗮ.inner_starProjection_left_eq_right, T₂ᗮ.starProjection_eq_self_iff.mpr hz.2]
  exact (mem_orthogonal _ _).mp hw z hz

private theorem starProjection_orthogonal_mem_reduced_left (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] {w : H} (hw : w ∈ (T₁ᗮ ⊓ T₂ᗮ)ᗮ) :
    T₁ᗮ.starProjection w ∈ T₁ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ := by
  refine ⟨T₁ᗮ.starProjection_apply_mem w, ?_⟩
  rw [SetLike.mem_coe, mem_orthogonal]
  intro z hz
  rw [← T₁ᗮ.inner_starProjection_left_eq_right, T₁ᗮ.starProjection_eq_self_iff.mpr hz.1]
  exact (mem_orthogonal _ _).mp hw z hz

private theorem norm_starProjection_orthogonal_le_friedrichsDualCosine_right
    (T₁ T₂ : Submodule ℝ H) [T₂.HasOrthogonalProjection] {u₁ : H}
    (hu₁ : u₁ ∈ T₁ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ) :
    ‖T₂ᗮ.starProjection u₁‖ ≤ T₁.friedrichsDualCosine T₂ * ‖u₁‖ := by
  set y := T₂ᗮ.starProjection u₁
  by_cases hy : ‖y‖ = 0
  · rw [hy]; exact mul_nonneg (friedrichsDualCosine_nonneg T₁ T₂) (norm_nonneg u₁)
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy)
  have hy_mem : y ∈ T₂ᗮ ⊓ (T₁ᗮ ⊓ T₂ᗮ)ᗮ := by
    have hcomm := starProjection_orthogonal_mem_reduced_left T₂ T₁
      (by simpa [inf_comm (a := T₁ᗮ)] using hu₁.2 : u₁ ∈ (T₂ᗮ ⊓ T₁ᗮ)ᗮ)
    simpa [y, inf_comm (a := T₁ᗮ)] using hcomm
  have hinner : ⟪u₁, y⟫_ℝ = ‖y‖ * ‖y‖ := by
    have hsymm := T₂ᗮ.inner_starProjection_left_eq_right u₁ y
    rw [T₂ᗮ.starProjection_eq_self_iff.mpr (T₂ᗮ.starProjection_apply_mem u₁),
      real_inner_self_eq_norm_mul_norm] at hsymm
    exact hsymm.symm
  refine le_of_mul_le_mul_right ?_ hy_pos
  calc ‖y‖ * ‖y‖ ≤ |‖y‖ * ‖y‖| := le_abs_self _
    _ = |⟪u₁, y⟫_ℝ| := by rw [hinner]
    _ ≤ T₁.friedrichsDualCosine T₂ * ‖u₁‖ * ‖y‖ :=
      abs_inner_le_friedrichsDualCosine_mul T₁ T₂ hu₁ hy_mem

end FriedrichsAngle

section FriedrichsContraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Friedrichs geometric contraction bound**: in a real Hilbert space, for every $m \ge 1$ and
every $f \in H$, the $m$-step alternating residual error from $P_{T_1^\perp \cap T_2^\perp} f$ is
bounded by $c^{2m - 1} \|f - P_{T_1^\perp \cap T_2^\perp} f\|$, where $c$ is the Friedrichs dual
cosine between $T_1$ and $T_2$. -/
theorem norm_alternatingResidual_sub_le (T₁ T₂ : Submodule ℝ H)
    [T₁.HasOrthogonalProjection] [T₂.HasOrthogonalProjection] (f : H) {m : ℕ} (hm : 1 ≤ m) :
    ‖T₁.alternatingResidual T₂ m f - (T₁ᗮ ⊓ T₂ᗮ).starProjection f‖ ≤
      T₁.friedrichsDualCosine T₂ ^ (2 * m - 1) * ‖f - (T₁ᗮ ⊓ T₂ᗮ).starProjection f‖ := by
  set M : Submodule ℝ H := T₁ᗮ ⊓ T₂ᗮ
  set p := M.starProjection f
  set g := f - p
  set c := T₁.friedrichsDualCosine T₂
  have hc_nonneg : 0 ≤ c := friedrichsDualCosine_nonneg T₁ T₂
  have hp_mem : p ∈ M := M.starProjection_apply_mem f
  have hg_mem : g ∈ Mᗮ := M.sub_starProjection_mem_orthogonal f
  set B := T₂ᗮ.starProjection ∘L T₁ᗮ.starProjection
  have hsub : T₁.alternatingResidual T₂ m f - p = (B ^ m) g := by
    rw [show f = p + g from (add_sub_cancel p f).symm, map_add,
      alternatingResidual_eq_self_of_mem T₁ T₂ hp_mem m, add_sub_cancel_left,
      alternatingResidual_def, residualProjection_eq_orthogonal_starProjection,
      residualProjection_eq_orthogonal_starProjection]
  rw [hsub]
  have hstep : ∀ k : ℕ, (B ^ (k + 1)) g ∈ T₂ᗮ ⊓ Mᗮ ∧
      ‖(B ^ (k + 1)) g‖ ≤ c ^ (2 * k + 1) * ‖g‖ := fun k ↦ by
    induction k with
    | zero =>
      simp only [zero_add, pow_one, mul_zero, B, comp_apply]
      have hu₁ : T₁ᗮ.starProjection g ∈ T₁ᗮ ⊓ Mᗮ :=
        starProjection_orthogonal_mem_reduced_left T₁ T₂ hg_mem
      have hy_mem : T₂ᗮ.starProjection (T₁ᗮ.starProjection g) ∈ T₂ᗮ ⊓ Mᗮ :=
        starProjection_orthogonal_mem_reduced_right T₁ T₂ hu₁.2
      refine ⟨hy_mem, (norm_starProjection_orthogonal_le_friedrichsDualCosine_right T₁ T₂ hu₁).trans
        (mul_le_mul_of_nonneg_left (T₁ᗮ.norm_starProjection_apply_le g) hc_nonneg)⟩
    | succ k ih =>
      rcases ih with ⟨hk_mem, hk_norm⟩
      rw [pow_succ' B (k + 1), ContinuousLinearMap.mul_def, comp_apply]
      set u₂ := (B ^ (k + 1)) g
      have hu₁ : T₁ᗮ.starProjection u₂ ∈ T₁ᗮ ⊓ Mᗮ :=
        starProjection_orthogonal_mem_reduced_left T₁ T₂ hk_mem.2
      have hu₁_norm : ‖T₁ᗮ.starProjection u₂‖ ≤ c * ‖u₂‖ := by
        simpa [c, friedrichsDualCosine_comm T₂ T₁] using
          norm_starProjection_orthogonal_le_friedrichsDualCosine_right T₂ T₁
            (by simpa [M, inf_comm (a := T₁ᗮ)] using hk_mem)
      have hy_mem : B u₂ ∈ T₂ᗮ ⊓ Mᗮ :=
        starProjection_orthogonal_mem_reduced_right T₁ T₂ hu₁.2
      refine ⟨hy_mem, ?_⟩
      calc ‖B u₂‖ ≤ c * ‖T₁ᗮ.starProjection u₂‖ :=
            norm_starProjection_orthogonal_le_friedrichsDualCosine_right T₁ T₂ hu₁
        _ ≤ c * (c * ‖u₂‖) := mul_le_mul_of_nonneg_left hu₁_norm hc_nonneg
        _ ≤ c * (c * (c ^ (2 * k + 1) * ‖g‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk_norm hc_nonneg) hc_nonneg
        _ = c ^ (2 * (k + 1) + 1) * ‖g‖ := by
          rw [show 2 * (k + 1) + 1 = 1 + (1 + (2 * k + 1)) by omega, pow_add, pow_add, pow_one]
          ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using (hstep k).2

end FriedrichsContraction

/-! ### Nontrivial Euclidean separation witnesses in dimension $2$ -/

section EuclideanWitnesses

/-- The horizontal coordinate axis $\mathbb{R} e_0$ in $\mathbb{R}^2$. -/
noncomputable def euclideanAxisZero : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ EuclideanSpace.single 0 (1 : ℝ)

/-- Definitional equality for `Submodule.euclideanAxisZero`. -/
theorem euclideanAxisZero_def :
    euclideanAxisZero = ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := rfl

/-- The vertical coordinate axis $\mathbb{R} e_1$ in $\mathbb{R}^2$. -/
noncomputable def euclideanAxisOne : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ EuclideanSpace.single 1 (1 : ℝ)

/-- Definitional equality for `Submodule.euclideanAxisOne`. -/
theorem euclideanAxisOne_def :
    euclideanAxisOne = ℝ ∙ EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := rfl

/-- The diagonal line $\mathbb{R} (e_0 + e_1)$ in $\mathbb{R}^2$. -/
noncomputable def euclideanDiagonal : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))

/-- Definitional equality for `Submodule.euclideanDiagonal`. -/
theorem euclideanDiagonal_def :
    euclideanDiagonal =
      ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := rfl

private theorem inner_euclidean_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private theorem norm_sq_euclidean_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euclidean_fin_two]; ring

private theorem mem_orthogonal_euclideanAxisZero_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ euclideanAxisZeroᗮ ↔ v 0 = 0 := by
  rw [euclideanAxisZero_def, mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_single_left]; simp

private theorem mem_orthogonal_euclideanAxisOne_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ euclideanAxisOneᗮ ↔ v 1 = 0 := by
  rw [euclideanAxisOne_def, mem_orthogonal_singleton_iff_inner_right,
    EuclideanSpace.inner_single_left]; simp

private theorem mem_orthogonal_euclideanDiagonal_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ euclideanDiagonalᗮ ↔ v 0 + v 1 = 0 := by
  rw [euclideanDiagonal_def, mem_orthogonal_singleton_iff_inner_right, inner_add_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]; simp

/-- The two orthogonal coordinate axes in $\mathbb{R}^2$ have Friedrichs dual cosine equal to
$0$. -/
theorem friedrichsDualCosine_euclideanAxisZero_euclideanAxisOne :
    euclideanAxisZero.friedrichsDualCosine euclideanAxisOne = 0 := by
  refine le_antisymm (csSup_le (nonempty_friedrichsCosineSet _ _) ?_)
    (friedrichsDualCosine_nonneg _ _)
  rintro r ⟨u₁, hu₁, u₂, hu₂, -, -, rfl⟩
  rw [inner_euclidean_fin_two, (mem_orthogonal_euclideanAxisZero_iff u₁).mp hu₁.1,
    (mem_orthogonal_euclideanAxisOne_iff u₂).mp hu₂.1]; simp

/-- Because the coordinate axes in $\mathbb{R}^2$ have orthogonal complements that are themselves
orthogonal, a single alternating residual step annihilates every vector. -/
theorem alternatingResidual_one_euclideanAxisZero_euclideanAxisOne
    (f : EuclideanSpace ℝ (Fin 2)) :
    euclideanAxisZero.alternatingResidual euclideanAxisOne 1 f = 0 := by
  have hbot : euclideanAxisZeroᗮ ⊓ euclideanAxisOneᗮ = ⊥ := by
    ext v
    rw [mem_inf, mem_bot, mem_orthogonal_euclideanAxisZero_iff, mem_orthogonal_euclideanAxisOne_iff]
    exact ⟨fun ⟨hv0, hv1⟩ ↦ by ext i; fin_cases i <;> assumption, fun h ↦ by subst h; simp⟩
  have hle := norm_alternatingResidual_sub_le euclideanAxisZero euclideanAxisOne f le_rfl
  rw [friedrichsDualCosine_euclideanAxisZero_euclideanAxisOne, starProjection_congr hbot f,
    starProjection_bot] at hle
  simpa using hle

/-- The horizontal axis $\mathbb{R} e_0$ and the diagonal $\mathbb{R}(e_0 + e_1)$ in $\mathbb{R}^2$
have Friedrichs dual cosine equal to $1 / \sqrt{2}$. -/
theorem friedrichsDualCosine_euclideanAxisZero_euclideanDiagonal :
    euclideanAxisZero.friedrichsDualCosine euclideanDiagonal = (Real.sqrt 2)⁻¹ := by
  have hbot : euclideanAxisZeroᗮ ⊓ euclideanDiagonalᗮ = ⊥ := by
    ext v
    rw [mem_inf, mem_bot, mem_orthogonal_euclideanAxisZero_iff,
      mem_orthogonal_euclideanDiagonal_iff]
    refine ⟨fun ⟨hv0, hvsum⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
    have hv1 : v 1 = 0 := by linarith
    ext i; fin_cases i <;> assumption
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  apply le_antisymm
  · refine csSup_le (nonempty_friedrichsCosineSet _ _) ?_
    rintro r ⟨u₁, hu₁, u₂, hu₂, hn₁, hn₂, rfl⟩
    have hu₁0 : u₁ 0 = 0 := (mem_orthogonal_euclideanAxisZero_iff u₁).mp hu₁.1
    have hu₂sum : u₂ 0 + u₂ 1 = 0 := (mem_orthogonal_euclideanDiagonal_iff u₂).mp hu₂.1
    have hu₂1 : u₂ 1 = -u₂ 0 := by linarith
    have hsq₁ : u₁ 1 ^ 2 ≤ 1 := by
      have h := norm_sq_euclidean_fin_two u₁
      have hn : ‖u₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₁]
      linarith [sq_nonneg (u₁ 0)]
    have hsq₂ : 2 * u₂ 0 ^ 2 ≤ 1 := by
      have h := norm_sq_euclidean_fin_two u₂
      rw [hu₂1, neg_sq] at h
      have hn : ‖u₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₂]
      linarith
    have hprod_sq : (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1) ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [hu₁0, hu₂1, inv_pow, Real.sq_sqrt zero_le_two]
      linarith [mul_le_mul hsq₁ hsq₂ (by positivity) zero_le_one]
    rw [inner_euclidean_fin_two, ← sq_le_sq₀ (abs_nonneg _) (inv_nonneg.mpr hsqrt_pos.le), sq_abs]
    exact hprod_sq
  · let u₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let u₂ : EuclideanSpace ℝ (Fin 2) :=
      (Real.sqrt 2)⁻¹ • (EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ))
    have hu₁_mem : u₁ ∈ euclideanAxisZeroᗮ ⊓ (euclideanAxisZeroᗮ ⊓ euclideanDiagonalᗮ)ᗮ := by
      rw [hbot, bot_orthogonal_eq_top, inf_top_eq, mem_orthogonal_euclideanAxisZero_iff]; simp [u₁]
    have hu₂_mem : u₂ ∈ euclideanDiagonalᗮ ⊓ (euclideanAxisZeroᗮ ⊓ euclideanDiagonalᗮ)ᗮ := by
      rw [hbot, bot_orthogonal_eq_top, inf_top_eq, mem_orthogonal_euclideanDiagonal_iff]; simp [u₂]
    have hu₁_norm : ‖u₁‖ ≤ 1 := by
      have hsq : ‖u₁‖ ^ 2 = 1 := by rw [norm_sq_euclidean_fin_two]; simp [u₁]
      nlinarith [norm_nonneg u₁]
    have hu₂_norm : ‖u₂‖ ≤ 1 := by
      have hsq : ‖u₂‖ ^ 2 = 1 := by
        rw [norm_sq_euclidean_fin_two]
        have hu₂0 : u₂ 0 = (Real.sqrt 2)⁻¹ := by simp [u₂]
        have hu₂1 : u₂ 1 = -(Real.sqrt 2)⁻¹ := by simp [u₂]
        rw [hu₂0, hu₂1, neg_sq, ← two_mul, inv_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [norm_nonneg u₂]
    have hinner : |⟪u₁, u₂⟫_ℝ| = (Real.sqrt 2)⁻¹ := by
      rw [inner_euclidean_fin_two, show u₁ 0 = 0 by simp [u₁], show u₁ 1 = 1 by simp [u₁],
        show u₂ 1 = -(Real.sqrt 2)⁻¹ by simp [u₂]]
      simp [abs_of_pos (inv_pos.mpr hsqrt_pos)]
    exact le_csSup (bddAbove_friedrichsCosineSet _ _)
      ⟨u₁, hu₁_mem, u₂, hu₂_mem, hu₁_norm, hu₂_norm, hinner.symm⟩

/-- The Friedrichs dual cosine between $\mathbb{R} e_0$ and $\mathbb{R}(e_0 + e_1)$ in
$\mathbb{R}^2$ is strictly positive. -/
theorem friedrichsDualCosine_euclideanAxisZero_euclideanDiagonal_pos :
    0 < euclideanAxisZero.friedrichsDualCosine euclideanDiagonal := by
  rw [friedrichsDualCosine_euclideanAxisZero_euclideanDiagonal]
  exact inv_pos.mpr (Real.sqrt_pos.mpr two_pos)

/-- The Friedrichs dual cosine between $\mathbb{R} e_0$ and $\mathbb{R}(e_0 + e_1)$ in
$\mathbb{R}^2$ is strictly less than $1$. -/
theorem friedrichsDualCosine_euclideanAxisZero_euclideanDiagonal_lt_one :
    euclideanAxisZero.friedrichsDualCosine euclideanDiagonal < 1 := by
  rw [friedrichsDualCosine_euclideanAxisZero_euclideanDiagonal]
  exact inv_lt_one_of_one_lt₀ (by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two)

/-- Along the horizontal axis $\mathbb{R} e_0$ and diagonal $\mathbb{R}(e_0 + e_1)$ in
$\mathbb{R}^2$, the one-step alternating residual of $e_1$ is nonzero. -/
theorem alternatingResidual_one_euclideanAxisZero_euclideanDiagonal_ne_zero :
    euclideanAxisZero.alternatingResidual euclideanDiagonal 1
      (EuclideanSpace.single 1 (1 : ℝ)) ≠ 0 := by
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₁_orth : e₁ ∈ euclideanAxisZeroᗮ := by
    rw [mem_orthogonal_euclideanAxisZero_iff]; simp [e₁]
  rw [alternatingResidual_one, comp_apply,
    euclideanAxisZero.residualProjection_eq_self_of_mem_orthogonal he₁_orth,
    residualProjection_apply]
  intro hzero
  have hmem : e₁ ∈ euclideanDiagonal :=
    (sub_eq_zero.mp hzero) ▸ euclideanDiagonal.starProjection_apply_mem e₁
  rw [euclideanDiagonal_def, mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c = 0 := by simpa [e₁] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
  have hc1 : c = 1 := by simpa [e₁] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  linarith

end EuclideanWitnesses

end Submodule

/-! ### Conditional expectation alternating residuals in $L^2(\mu)$ -/

namespace MeasureTheory

open scoped ENNReal Submodule

section LpMeasProjections

variable {Ω : Type*}

private theorem isClosed_lpMeas_real (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (lpMeas ℝ ℝ m p μ : Set (Lp ℝ p μ)) := by
  refine IsSeqClosed.isClosed fun u g hu hug ↦ ?_
  rw [SetLike.mem_coe, mem_lpMeas_iff_aestronglyMeasurable]
  obtain ⟨ns, -, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hug).exists_seq_tendsto_ae
  choose v hv_meas hv_ae using
    fun k : ℕ ↦ mem_lpMeas_iff_aestronglyMeasurable.mp (hu (ns k))
  let v_lim : Ω → ℝ := fun ω ↦ (limsup (fun k : ℕ ↦ (v k ω : EReal)) atTop).toReal
  have hv_lim_meas : Measurable[m] (fun ω ↦ limsup (fun k : ℕ ↦ (v k ω : EReal)) atTop) :=
    Measurable.limsup fun k ↦ measurable_coe_real_ereal.comp (hv_meas k).measurable
  refine ⟨v_lim, (measurable_ereal_toReal.comp hv_lim_meas).stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.mpr hv_ae, hns_ae] with ω hω_eq hω_lim
  have htend : Tendsto (fun k ↦ (v k ω : EReal)) atTop (𝓝 (g ω : EReal)) :=
    (EReal.continuous_coe_iff.2 continuous_id).continuousAt.tendsto.comp
      (hω_lim.congr fun k ↦ hω_eq k)
  simp [v_lim, htend.limsup_eq]

/-- For any $\sigma$-algebra $m$ on $\Omega$ and exponent $1 \le p \le \infty$, the real
$m$-almost-everywhere measurable submodule `lpMeas ℝ ℝ m p μ` is closed in `Lp ℝ p μ` and hence
complete. -/
scoped instance instCompleteSpaceLpMeasReal (m : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (lpMeas ℝ ℝ m p μ) :=
  (isClosed_lpMeas_real (μ := μ) m p).completeSpace_coe

/-- For any sub-$\sigma$-algebra $m_1 \le m_0$, the residual projection onto the orthogonal
complement of `lpMeas ℝ ℝ m₁ 2 μ` in $L^2(\mu)$ sends $g$ to $g - \mathbb{E}[g \mid m_1]$. -/
theorem residualProjection_lpMeas_eq_sub_condExpL2 {m₁ m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm : m₁ ≤ m₀) (g : Lp ℝ 2 μ) :
    (lpMeas ℝ ℝ m₁ 2 μ).residualProjection g = g - (condExpL2 ℝ ℝ hm g : Lp ℝ 2 μ) := by
  have : Fact (m₁ ≤ m₀) := ⟨hm⟩
  have hcoe : ((condExpL2 ℝ ℝ hm g : lpMeas ℝ ℝ m₁ 2 μ) : Lp ℝ 2 μ) =
      (lpMeas ℝ ℝ m₁ 2 μ).starProjection g :=
    Submodule.coe_orthogonalProjectionOnto_apply _ g
  rw [Submodule.residualProjection_apply, hcoe]

/-- For sub-$\sigma$-algebras $m_1, m_2 \le m_0$, the $m$-step alternating residual operator on
`lpMeas` coincides with the $m$-fold iterate of the two-step conditional expectation residual map
sending $g$ to $(g - \mathbb{E}[g \mid m_1]) - \mathbb{E}[g - \mathbb{E}[g \mid m_1] \mid m_2]$
in $L^2(\mu)$. -/
theorem alternatingResidual_lpMeas_eq_iterate_condExpL2 {m₁ m₂ m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (m : ℕ) (f : Lp ℝ 2 μ) :
    (lpMeas ℝ ℝ m₁ 2 μ).alternatingResidual (lpMeas ℝ ℝ m₂ 2 μ) m f =
      (fun g : Lp ℝ 2 μ ↦
        let r := g - (condExpL2 ℝ ℝ hm₁ g : Lp ℝ 2 μ)
        r - (condExpL2 ℝ ℝ hm₂ r : Lp ℝ 2 μ))^[m] f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Submodule.alternatingResidual_succ, Function.iterate_succ_apply', comp_apply, ih,
      comp_apply, residualProjection_lpMeas_eq_sub_condExpL2 hm₁,
      residualProjection_lpMeas_eq_sub_condExpL2 hm₂]

/-- The alternating residual iterates associated with two measurable subspaces
`lpMeas ℝ ℝ m₁ 2 μ` and `lpMeas ℝ ℝ m₂ 2 μ` converge in $L^2(\mu)$ to the orthogonal projection
onto `(lpMeas ℝ ℝ m₁ 2 μ)ᗮ ⊓ (lpMeas ℝ ℝ m₂ 2 μ)ᗮ`. -/
theorem tendsto_alternatingResidual_lpMeas (m₁ m₂ : MeasurableSpace Ω) {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} (f : Lp ℝ 2 μ) :
    Tendsto (fun m ↦ (lpMeas ℝ ℝ m₁ 2 μ).alternatingResidual (lpMeas ℝ ℝ m₂ 2 μ) m f) atTop
      (𝓝 (((lpMeas ℝ ℝ m₁ 2 μ)ᗮ ⊓ (lpMeas ℝ ℝ m₂ 2 μ)ᗮ).starProjection f)) :=
  Submodule.tendsto_alternatingResidual (lpMeas ℝ ℝ m₁ 2 μ) (lpMeas ℝ ℝ m₂ 2 μ) f

/-- The complementary approximations $f - R_{m_1, m_2}^{(m)} f$ associated with two measurable
subspaces `lpMeas ℝ ℝ m₁ 2 μ` and `lpMeas ℝ ℝ m₂ 2 μ` converge in $L^2(\mu)$ to the orthogonal
projection onto the closed joint subspace generated by `lpMeas ℝ ℝ m₁ 2 μ` and
`lpMeas ℝ ℝ m₂ 2 μ`. -/
theorem tendsto_sub_alternatingResidual_lpMeas (m₁ m₂ : MeasurableSpace Ω)
    {m₀ : MeasurableSpace Ω} {μ : Measure Ω} (f : Lp ℝ 2 μ) :
    Tendsto (fun m ↦ f - (lpMeas ℝ ℝ m₁ 2 μ).alternatingResidual (lpMeas ℝ ℝ m₂ 2 μ) m f) atTop
      (𝓝 (((lpMeas ℝ ℝ m₁ 2 μ).jointSubspace (lpMeas ℝ ℝ m₂ 2 μ)).starProjection f)) :=
  Submodule.tendsto_sub_alternatingResidual (lpMeas ℝ ℝ m₁ 2 μ) (lpMeas ℝ ℝ m₂ 2 μ) f

/-- For sub-$\sigma$-algebras $m_1, m_2 \le m_0$, the $m$-fold conditional expectation residual
iterates converge in $L^2(\mu)$ to the orthogonal projection of $f$ onto
`(lpMeas ℝ ℝ m₁ 2 μ)ᗮ ⊓ (lpMeas ℝ ℝ m₂ 2 μ)ᗮ`. -/
theorem tendsto_iterate_condExpL2_residual {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    (hm₁ : m₁ ≤ m₀) (hm₂ : m₂ ≤ m₀) (f : Lp ℝ 2 μ) :
    Tendsto
      (fun m ↦ (fun g : Lp ℝ 2 μ ↦
        let r := g - (condExpL2 ℝ ℝ hm₁ g : Lp ℝ 2 μ)
        r - (condExpL2 ℝ ℝ hm₂ r : Lp ℝ 2 μ))^[m] f)
      atTop
      (𝓝 (((lpMeas ℝ ℝ m₁ 2 μ)ᗮ ⊓ (lpMeas ℝ ℝ m₂ 2 μ)ᗮ).starProjection f)) := by
  simpa only [← alternatingResidual_lpMeas_eq_iterate_condExpL2 hm₁ hm₂] using
    tendsto_alternatingResidual_lpMeas m₁ m₂ f

end LpMeasProjections

end MeasureTheory
