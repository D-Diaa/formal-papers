module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Leg
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Normal Vector-Functional Slices, Fubini Leg-Slice Calculus, and Non-Degeneracy Witnesses

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module develops left- and right-leg normal
vector-functional slices `leftSlice` and `rightSlice` on completed Hilbert tensor products,
proves their matrix-coefficient characterizations, norm bounds, adjoint compatibility, flip
duality, bimodule equivariance, faithfulness, and fourfold Fubini leg-slice identities, and
provides explicit sharpness and non-degeneracy witnesses on `lp (fun _ : ℕ ↦ 𝕜) 2` and
`EuclideanSpace 𝕜 (Fin 2)`.

## Main declarations

* `HilbertTensor.leftSlice`, `HilbertTensor.rightSlice`, `HilbertTensor.inner_leftSlice_apply`,
  `HilbertTensor.inner_rightSlice_apply`, `HilbertTensor.eq_leftSlice_iff`,
  `HilbertTensor.eq_rightSlice_iff`: normal vector-functional leg slices and their
  matrix-coefficient characterizations.
* `HilbertTensor.norm_leftSlice_le`, `HilbertTensor.norm_rightSlice_le`,
  `HilbertTensor.adjoint_leftSlice`, `HilbertTensor.adjoint_rightSlice`,
  `HilbertTensor.leftSlice_conj_commIsometry`, `HilbertTensor.leftSlice_mapL`,
  `HilbertTensor.rightSlice_mapL`, `HilbertTensor.eq_zero_iff_forall_leftSlice_eq_zero`,
  `HilbertTensor.eq_zero_iff_forall_rightSlice_eq_zero`,
  `HilbertTensor.leftSlice_mapL_comp_comp_mapL`, `HilbertTensor.rightSlice_mapL_comp_comp_mapL`:
  boundedness, adjoint compatibility, flip duality, factorized evaluations, faithfulness, and
  bimodule equivariance.
* `HilbertTensor.leftSlice_leg13_comp_leg23`, `HilbertTensor.leftSlice_leg23_comp_leg13`,
  `HilbertTensor.rightSlice_conj_assocIsometry_leg12_comp_leg13`,
  `HilbertTensor.rightSlice_conj_assocIsometry_leg13_comp_leg12`: Fubini leg-slice identities.
* `HilbertTensor.exists_not_nonempty_lidEquiv`,
  `HilbertTensor.commIsometry_ne_refl_euclideanSpace_fin_two`,
  `HilbertTensor.exists_leftSlice_witnesses_euclideanSpace_fin_two`,
  `HilbertTensor.leg12_commIsometry_comp_leg23_ne_euclideanSpace_fin_two`: completeness sharpness
  counterexample on `lp (fun _ : ℕ ↦ 𝕜) 2` and `[Nontrivial]` non-degeneracy witnesses on
  `EuclideanSpace 𝕜 (Fin 2)`.
-/

public section

namespace HilbertTensor

/-! ### Normal vector-functional slices and Fubini leg-slice calculus -/

section LeftSlice
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
/-- Left-leg normal vector-functional slice $(\omega_{\xi, \eta} \otimes \mathrm{id})(T) =
R_\xi^* \circ T \circ R_\eta \in \mathcal{B}(F)$. -/
noncomputable def leftSlice (ξ η : E)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) : F →L[𝕜] F :=
  (tmulRight 𝕜 ξ).adjoint ∘L T ∘L tmulRight 𝕜 η

/-- Definitional unfolding of `leftSlice ξ η T` as
`(tmulRight 𝕜 ξ).adjoint ∘L T ∘L tmulRight 𝕜 η`. -/
theorem leftSlice_def (ξ η : E) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice ξ η T = (tmulRight 𝕜 ξ).adjoint ∘L T ∘L tmulRight 𝕜 η := by rfl

/-- Matrix-coefficient characterization of `leftSlice ξ η T`. -/
@[simp, grind =] theorem inner_leftSlice_apply (ξ η : E)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) (u v : F) :
    inner 𝕜 u (leftSlice ξ η T v) = inner 𝕜 (tmul 𝕜 ξ u) (T (tmul 𝕜 η v)) := by
  rw [leftSlice_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, tmulRight_apply, tmulRight_apply]

/-- Uniqueness of `leftSlice ξ η T` from its matrix coefficients on `F`. -/
theorem eq_leftSlice_iff (ξ η : E)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) (S : F →L[𝕜] F) :
    S = leftSlice ξ η T ↔
      ∀ u v : F, inner 𝕜 u (S v) = inner 𝕜 (tmul 𝕜 ξ u) (T (tmul 𝕜 η v)) :=
  ⟨fun h u v ↦ h ▸ inner_leftSlice_apply ξ η T u v, fun h ↦ by
    ext v; exact ext_inner_left 𝕜 fun u ↦ by rw [h u v, inner_leftSlice_apply]⟩

/-- Slicing on the left with first vector `0` vanishes. -/
@[simp, grind =] theorem leftSlice_zero_left (η : E)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) : leftSlice 0 η T = 0 := by
  simp [leftSlice_def]

/-- Slicing on the left with second vector `0` vanishes. -/
@[simp, grind =] theorem leftSlice_zero_mid (ξ : E)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) : leftSlice ξ 0 T = 0 := by
  simp [leftSlice_def]

/-- The left-leg slice of the zero operator is zero. -/
@[simp, grind =] theorem leftSlice_zero (ξ η : E) :
    leftSlice ξ η (0 : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) = 0 := by simp [leftSlice_def]

/-- Additivity of `leftSlice` in its first vector argument. -/
theorem leftSlice_add_left (ξ₁ ξ₂ η : E) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice (ξ₁ + ξ₂) η T = leftSlice ξ₁ η T + leftSlice ξ₂ η T := by
  simp [leftSlice_def, tmulRight_add, ContinuousLinearMap.add_comp]

/-- Additivity of `leftSlice` in its second vector argument. -/
theorem leftSlice_add_mid (ξ η₁ η₂ : E) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice ξ (η₁ + η₂) T = leftSlice ξ η₁ T + leftSlice ξ η₂ T := by
  simp [leftSlice_def, tmulRight_add, ContinuousLinearMap.comp_add]

/-- Additivity of `leftSlice` in its operator argument. -/
theorem leftSlice_add (ξ η : E) (T₁ T₂ : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice ξ η (T₁ + T₂) = leftSlice ξ η T₁ + leftSlice ξ η T₂ := by
  simp [leftSlice_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- Conjugate-linearity of `leftSlice` in its first vector argument. -/
theorem leftSlice_smul_left (c : 𝕜) (ξ η : E) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice (c • ξ) η T = star c • leftSlice ξ η T := by
  symm; rw [eq_leftSlice_iff]; intro u v; simp [inner_smul_left, inner_smul_right]

/-- Scalar homogeneity of `leftSlice` in its second vector argument. -/
theorem leftSlice_smul_mid (c : 𝕜) (ξ η : E) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice ξ (c • η) T = c • leftSlice ξ η T := by simp [leftSlice_def, tmulRight_smul]

/-- Scalar homogeneity of `leftSlice` in its operator argument. -/
theorem leftSlice_smul (c : 𝕜) (ξ η : E) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice ξ η (c • T) = c • leftSlice ξ η T := by simp [leftSlice_def]

/-- Norm bound $\|(\omega_{\xi, \eta} \otimes \mathrm{id})(T)\| \le \|T\|\,\|\xi\|\,\|\eta\|$. -/
theorem norm_leftSlice_le (ξ η : E) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    ‖leftSlice ξ η T‖ ≤ ‖T‖ * ‖ξ‖ * ‖η‖ := by
  refine ((tmulRight 𝕜 ξ).adjoint.opNorm_comp_le (T ∘L tmulRight 𝕜 η)).trans ?_
  rw [LinearIsometryEquiv.norm_map, mul_comm ‖T‖ ‖ξ‖, mul_assoc]
  exact mul_le_mul (norm_tmulRight_le ξ) ((T.opNorm_comp_le _).trans <|
    mul_le_mul_of_nonneg_left (norm_tmulRight_le η) (norm_nonneg T)) (norm_nonneg _) (norm_nonneg _)

/-- Adjoint compatibility $\bigl((\omega_{\xi, \eta} \otimes \mathrm{id})(T)\bigr)^* =
(\omega_{\eta, \xi} \otimes \mathrm{id})(T^*)$. -/
@[simp, grind =] theorem adjoint_leftSlice (ξ η : E)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    (leftSlice ξ η T).adjoint = leftSlice η ξ T.adjoint := by
  rw [leftSlice_def, leftSlice_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Involution (`star`) compatibility of `leftSlice`. -/
@[simp, grind =] theorem star_leftSlice (ξ η : E)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    star (leftSlice ξ η T) = leftSlice η ξ (star T) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_leftSlice]

/-- Factorized evaluation $(\omega_{\xi, \eta} \otimes \mathrm{id})(S_1 \mathbin{\widehat{\otimes}}
S_2) = \langle \xi, S_1 \eta \rangle\,S_2$. -/
@[simp, grind =] theorem leftSlice_mapL (ξ η : E) (S₁ : E →L[𝕜] E) (S₂ : F →L[𝕜] F) :
    leftSlice ξ η (mapL S₁ S₂) = inner 𝕜 ξ (S₁ η) • S₂ := by
  symm; rw [eq_leftSlice_iff]; intro u v; simp [inner_smul_right]

/-- Faithfulness of left-leg vector slices: $T = 0$ iff all left-leg slices vanish. -/
theorem eq_zero_iff_forall_leftSlice_eq_zero
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    T = 0 ↔ ∀ ξ η : E, leftSlice ξ η T = 0 := by
  refine ⟨fun h ξ η ↦ by simp [h], fun h ↦ hom_ext fun η v ↦ ext_inner_tmul_left fun ξ u ↦ ?_⟩
  simpa using congrArg (fun S : F →L[𝕜] F ↦ inner 𝕜 u (S v)) (h ξ η)
end LeftSlice

section RightSlice
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
/-- Right-leg normal vector-functional slice $(\mathrm{id} \otimes \omega_{u, v})(T) =
L_u^* \circ T \circ L_v \in \mathcal{B}(E)$. -/
noncomputable def rightSlice (u v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) : E →L[𝕜] E :=
  (tmulLeft 𝕜 u).adjoint ∘L T ∘L tmulLeft 𝕜 v

/-- Definitional unfolding of `rightSlice u v T` as
`(tmulLeft 𝕜 u).adjoint ∘L T ∘L tmulLeft 𝕜 v`. -/
theorem rightSlice_def (u v : F) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice u v T = (tmulLeft 𝕜 u).adjoint ∘L T ∘L tmulLeft 𝕜 v := by rfl

/-- Matrix-coefficient characterization of `rightSlice u v T`. -/
@[simp, grind =] theorem inner_rightSlice_apply (u v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) (ξ η : E) :
    inner 𝕜 ξ (rightSlice u v T η) = inner 𝕜 (tmul 𝕜 ξ u) (T (tmul 𝕜 η v)) := by
  rw [rightSlice_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, tmulLeft_apply, tmulLeft_apply]

/-- Uniqueness of `rightSlice u v T` from its matrix coefficients on `E`. -/
theorem eq_rightSlice_iff (u v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) (S : E →L[𝕜] E) :
    S = rightSlice u v T ↔
      ∀ ξ η : E, inner 𝕜 ξ (S η) = inner 𝕜 (tmul 𝕜 ξ u) (T (tmul 𝕜 η v)) :=
  ⟨fun h ξ η ↦ h ▸ inner_rightSlice_apply u v T ξ η, fun h ↦ by
    ext η; exact ext_inner_left 𝕜 fun ξ ↦ by rw [h ξ η, inner_rightSlice_apply]⟩

/-- Slicing on the right with first vector `0` vanishes. -/
@[simp, grind =] theorem rightSlice_zero_left (v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) : rightSlice 0 v T = 0 := by
  simp [rightSlice_def]

/-- Slicing on the right with second vector `0` vanishes. -/
@[simp, grind =] theorem rightSlice_zero_mid (u : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) : rightSlice u 0 T = 0 := by
  simp [rightSlice_def]

/-- The right-leg slice of the zero operator is zero. -/
@[simp, grind =] theorem rightSlice_zero (u v : F) :
    rightSlice u v (0 : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) = 0 := by
  simp [rightSlice_def]

/-- Additivity of `rightSlice` in its first vector argument. -/
theorem rightSlice_add_left (u₁ u₂ v : F) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice (u₁ + u₂) v T = rightSlice u₁ v T + rightSlice u₂ v T := by
  simp [rightSlice_def, tmulLeft_add, ContinuousLinearMap.add_comp]

/-- Additivity of `rightSlice` in its second vector argument. -/
theorem rightSlice_add_mid (u v₁ v₂ : F) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice u (v₁ + v₂) T = rightSlice u v₁ T + rightSlice u v₂ T := by
  simp [rightSlice_def, tmulLeft_add, ContinuousLinearMap.comp_add]

/-- Additivity of `rightSlice` in its operator argument. -/
theorem rightSlice_add (u v : F) (T₁ T₂ : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice u v (T₁ + T₂) = rightSlice u v T₁ + rightSlice u v T₂ := by
  simp [rightSlice_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- Conjugate-linearity of `rightSlice` in its first vector argument. -/
theorem rightSlice_smul_left (c : 𝕜) (u v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice (c • u) v T = star c • rightSlice u v T := by
  symm; rw [eq_rightSlice_iff]; intro ξ η; simp [inner_smul_left, inner_smul_right]

/-- Scalar homogeneity of `rightSlice` in its second vector argument. -/
theorem rightSlice_smul_mid (c : 𝕜) (u v : F) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice u (c • v) T = c • rightSlice u v T := by simp [rightSlice_def, tmulLeft_smul]

/-- Scalar homogeneity of `rightSlice` in its operator argument. -/
theorem rightSlice_smul (c : 𝕜) (u v : F) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice u v (c • T) = c • rightSlice u v T := by simp [rightSlice_def]

/-- Norm bound $\|(\mathrm{id} \otimes \omega_{u, v})(T)\| \le \|T\|\,\|u\|\,\|v\|$. -/
theorem norm_rightSlice_le (u v : F) (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    ‖rightSlice u v T‖ ≤ ‖T‖ * ‖u‖ * ‖v‖ := by
  refine ((tmulLeft 𝕜 u).adjoint.opNorm_comp_le (T ∘L tmulLeft 𝕜 v)).trans ?_
  rw [LinearIsometryEquiv.norm_map, mul_comm ‖T‖ ‖u‖, mul_assoc]
  exact mul_le_mul (norm_tmulLeft_le u) ((T.opNorm_comp_le _).trans <|
    mul_le_mul_of_nonneg_left (norm_tmulLeft_le v) (norm_nonneg T)) (norm_nonneg _) (norm_nonneg _)

/-- Adjoint compatibility $\bigl((\mathrm{id} \otimes \omega_{u, v})(T)\bigr)^* =
(\mathrm{id} \otimes \omega_{v, u})(T^*)$. -/
@[simp, grind =] theorem adjoint_rightSlice (u v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    (rightSlice u v T).adjoint = rightSlice v u T.adjoint := by
  rw [rightSlice_def, rightSlice_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

/-- Involution (`star`) compatibility of `rightSlice`. -/
@[simp, grind =] theorem star_rightSlice (u v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    star (rightSlice u v T) = rightSlice v u (star T) := by
  simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_rightSlice]

/-- Flip duality $(\omega_{u, v} \otimes \mathrm{id})(\Sigma_{E, F} \circ T \circ \Sigma_{F, E}) =
(\mathrm{id} \otimes \omega_{u, v})(T)$. -/
theorem leftSlice_conj_commIsometry (u v : F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice u v
        ((commIsometry 𝕜 E F).toLinearIsometry.toContinuousLinearMap ∘L T ∘L
          (commIsometry 𝕜 F E).toLinearIsometry.toContinuousLinearMap) =
      rightSlice u v T := by
  symm; rw [eq_leftSlice_iff]; intro ξ η
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, commIsometry_tmul, inner_rightSlice_apply]
  have h : tmul 𝕜 u ξ = commIsometry 𝕜 E F (tmul 𝕜 ξ u) := (commIsometry_tmul ξ u).symm
  rw [h, LinearIsometryEquiv.inner_map_map]

/-- Factorized evaluation $(\mathrm{id} \otimes \omega_{u, v})(S_1 \mathbin{\widehat{\otimes}} S_2)
= \langle u, S_2 v \rangle\,S_1$. -/
@[simp, grind =] theorem rightSlice_mapL (u v : F) (S₁ : E →L[𝕜] E) (S₂ : F →L[𝕜] F) :
    rightSlice u v (mapL S₁ S₂) = inner 𝕜 u (S₂ v) • S₁ := by
  symm; rw [eq_rightSlice_iff]; intro ξ η; simp [inner_smul_right, mul_comm]

/-- Faithfulness of right-leg vector slices: $T = 0$ iff all right-leg slices vanish. -/
theorem eq_zero_iff_forall_rightSlice_eq_zero
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    T = 0 ↔ ∀ u v : F, rightSlice u v T = 0 := by
  refine ⟨fun h u v ↦ by simp [h], fun h ↦ hom_ext fun η v ↦ ext_inner_tmul_left fun ξ u ↦ ?_⟩
  simpa using congrArg (fun S : E →L[𝕜] E ↦ inner 𝕜 ξ (S η)) (h u v)
end RightSlice

section BimoduleSlices
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
/-- Bimodule equivariance $(\omega_{\xi, \eta} \otimes \mathrm{id})\bigl((A_1
\mathbin{\widehat{\otimes}} B_1)\,T\,(A_2 \mathbin{\widehat{\otimes}} B_2)\bigr) =
B_1\,(\omega_{A_1^* \xi, A_2 \eta} \otimes \mathrm{id})(T)\,B_2$. -/
theorem leftSlice_mapL_comp_comp_mapL (ξ η : E) (A₁ A₂ : E →L[𝕜] E) (B₁ B₂ : F →L[𝕜] F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    leftSlice ξ η (mapL A₁ B₁ ∘L T ∘L mapL A₂ B₂) =
      B₁ ∘L leftSlice (A₁.adjoint ξ) (A₂ η) T ∘L B₂ := by
  symm; rw [eq_leftSlice_iff]; intro u v
  simp only [ContinuousLinearMap.comp_apply, mapL_tmul]
  rw [← ContinuousLinearMap.adjoint_inner_left B₁, inner_leftSlice_apply]
  have hadj : tmul 𝕜 (A₁.adjoint ξ) (B₁.adjoint u) = (mapL A₁ B₁).adjoint (tmul 𝕜 ξ u) := by
    rw [adjoint_mapL, mapL_tmul]
  rw [hadj, ContinuousLinearMap.adjoint_inner_left]

/-- Bimodule equivariance $(\mathrm{id} \otimes \omega_{u, v})\bigl((A_1
\mathbin{\widehat{\otimes}} B_1)\,T\,(A_2 \mathbin{\widehat{\otimes}} B_2)\bigr) =
A_1\,(\mathrm{id} \otimes \omega_{B_1^* u, B_2 v})(T)\,A_2$. -/
theorem rightSlice_mapL_comp_comp_mapL (u v : F) (A₁ A₂ : E →L[𝕜] E) (B₁ B₂ : F →L[𝕜] F)
    (T : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F) :
    rightSlice u v (mapL A₁ B₁ ∘L T ∘L mapL A₂ B₂) =
      A₁ ∘L rightSlice (B₁.adjoint u) (B₂ v) T ∘L A₂ := by
  symm; rw [eq_rightSlice_iff]; intro ξ η
  simp only [ContinuousLinearMap.comp_apply, mapL_tmul]
  rw [← ContinuousLinearMap.adjoint_inner_left A₁, inner_rightSlice_apply]
  have hadj : tmul 𝕜 (A₁.adjoint ξ) (B₁.adjoint u) = (mapL A₁ B₁).adjoint (tmul 𝕜 ξ u) := by
    rw [adjoint_mapL, mapL_tmul]
  rw [hadj, ContinuousLinearMap.adjoint_inner_left]
end BimoduleSlices

section FubiniLegSlices
variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
/-- Left-leg slice of a $(1, 3)$-leg placement:
$(\omega_{\xi_1, \xi_2} \otimes \mathrm{id})(C_{13}) = \mathrm{id}_F \mathbin{\widehat{\otimes}}
(\omega_{\xi_1, \xi_2} \otimes \mathrm{id})(C)$. -/
theorem leftSlice_leg13 [CompleteSpace G] (ξ₁ ξ₂ : E)
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leftSlice ξ₁ ξ₂ (leg13 F C) = mapL (.id 𝕜 F) (leftSlice ξ₁ ξ₂ C) := by
  refine hom_ext fun y₂ z₂ ↦ ext_inner_tmul_left fun y₁ z₁ ↦ ?_
  rw [inner_leftSlice_apply, mapL_tmul, ContinuousLinearMap.id_apply, inner_tmul,
    inner_leftSlice_apply, leg13_eq_swap12_conj]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, swap12_tmul]
  rw [← LinearIsometryEquiv.inner_map_map (swap12 𝕜 E F G)]; simp

/-- Right-leg slice of an associator-conjugated $(1, 3)$-leg placement:
$(\mathrm{id} \otimes \omega_{w_1, w_2})(\alpha^{-1}\,C_{13}\,\alpha) =
(\mathrm{id} \otimes \omega_{w_1, w_2})(C) \mathbin{\widehat{\otimes}} \mathrm{id}_F$. -/
theorem rightSlice_conj_assocIsometry_leg13 [CompleteSpace E] (w₁ w₂ : G)
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    rightSlice w₁ w₂
        ((assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L leg13 F C ∘L
          (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap) =
      mapL (rightSlice w₁ w₂ C) (.id 𝕜 F) := by
  refine hom_ext fun x₂ y₂ ↦ ext_inner_tmul_left fun x₁ y₁ ↦ ?_
  rw [inner_rightSlice_apply, mapL_tmul, ContinuousLinearMap.id_apply, inner_tmul,
    inner_rightSlice_apply, leg13_eq_swap12_conj]
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, assocIsometry_tmul, swap12_tmul, mapL_tmul,
    ContinuousLinearMap.id_apply]
  rw [← LinearIsometryEquiv.inner_map_map (assocIsometry 𝕜 E F G), assocIsometry_tmul,
    LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.inner_map_map (swap12 𝕜 E F G),
    swap12_tmul, LinearIsometryEquiv.apply_symm_apply]
  simp [mul_comm]
section CompleteEG
variable [CompleteSpace E] [CompleteSpace G]
/-- First Fubini leg-slice identity for $C_{13}\,B_{23}$. -/
theorem leftSlice_leg13_comp_leg23 (ξ₁ ξ₂ : E)
    (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G)
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leftSlice ξ₁ ξ₂ (leg13 F C ∘L leg23 E B) = mapL (.id 𝕜 F) (leftSlice ξ₁ ξ₂ C) ∘L B := by
  have hid : leg13 F C ∘L leg23 E B =
      mapL (.id 𝕜 E) (.id 𝕜 _) ∘L leg13 F C ∘L mapL (.id 𝕜 E) B := by
    rw [mapL_id_id, ContinuousLinearMap.id_comp, leg23_def]
  rw [hid, leftSlice_mapL_comp_comp_mapL, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp,
    leftSlice_leg13]

/-- Second Fubini leg-slice identity for $B_{23}\,C_{13}$. -/
theorem leftSlice_leg23_comp_leg13 (ξ₁ ξ₂ : E)
    (B : HilbertTensor 𝕜 F G →L[𝕜] HilbertTensor 𝕜 F G)
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    leftSlice ξ₁ ξ₂ (leg23 E B ∘L leg13 F C) = B ∘L mapL (.id 𝕜 F) (leftSlice ξ₁ ξ₂ C) := by
  have hid : leg23 E B ∘L leg13 F C =
      mapL (.id 𝕜 E) B ∘L leg13 F C ∘L mapL (.id 𝕜 E) (.id 𝕜 _) := by
    rw [mapL_id_id, ContinuousLinearMap.comp_id, leg23_def]
  rw [hid, leftSlice_mapL_comp_comp_mapL, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id,
    leftSlice_leg13]

/-- Third Fubini leg-slice identity for $\alpha^{-1}\,(A_{12}\,C_{13})\,\alpha$. -/
theorem rightSlice_conj_assocIsometry_leg12_comp_leg13 (w₁ w₂ : G)
    (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F)
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    rightSlice w₁ w₂ ((assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (leg12 G A ∘L leg13 F C) ∘L
          (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap) =
      A ∘L mapL (rightSlice w₁ w₂ C) (.id 𝕜 F) := by
  have hconj : (assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (leg12 G A ∘L leg13 F C) ∘L (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap =
      mapL A (.id 𝕜 G) ∘L ((assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L
        leg13 F C ∘L (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap) ∘L
        mapL (.id 𝕜 (HilbertTensor 𝕜 E F)) (.id 𝕜 G) := by
    rw [mapL_id_id, ContinuousLinearMap.comp_id]
    exact hom_ext_threefold_left fun x y z ↦ by simp [leg12_def]
  rw [hconj, rightSlice_mapL_comp_comp_mapL, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id,
    rightSlice_conj_assocIsometry_leg13]

/-- Fourth Fubini leg-slice identity for $\alpha^{-1}\,(C_{13}\,A_{12})\,\alpha$. -/
theorem rightSlice_conj_assocIsometry_leg13_comp_leg12 (w₁ w₂ : G)
    (A : HilbertTensor 𝕜 E F →L[𝕜] HilbertTensor 𝕜 E F)
    (C : HilbertTensor 𝕜 E G →L[𝕜] HilbertTensor 𝕜 E G) :
    rightSlice w₁ w₂ ((assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (leg13 F C ∘L leg12 G A) ∘L
          (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap) =
      mapL (rightSlice w₁ w₂ C) (.id 𝕜 F) ∘L A := by
  have hconj : (assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (leg13 F C ∘L leg12 G A) ∘L (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap =
      mapL (.id 𝕜 (HilbertTensor 𝕜 E F)) (.id 𝕜 G) ∘L
        ((assocIsometry 𝕜 E F G).symm.toLinearIsometry.toContinuousLinearMap ∘L leg13 F C ∘L
          (assocIsometry 𝕜 E F G).toLinearIsometry.toContinuousLinearMap) ∘L mapL A (.id 𝕜 G) := by
    rw [mapL_id_id, ContinuousLinearMap.id_comp]
    exact hom_ext_threefold_left fun x y z ↦ by simp [leg12_def]
  rw [hconj, rightSlice_mapL_comp_comp_mapL, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_comp,
    rightSlice_conj_assocIsometry_leg13]
end CompleteEG
end FubiniLegSlices

/-! ### Sharpness and non-degeneracy witnesses on `lp` and `EuclideanSpace 𝕜 (Fin 2)` -/

section Witnesses
variable (𝕜 : Type*) [RCLike 𝕜]
/-- Counterexample showing `[CompleteSpace E]` cannot be omitted from `lidIsometry`: finitely
supported sequences in `lp (fun _ : ℕ ↦ 𝕜) 2` form a nontrivial inner product space admitting no
linear isometric equivalence with `HilbertTensor 𝕜 𝕜 E`. -/
theorem exists_not_nonempty_lidEquiv :
    ∃ (E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)),
      Nontrivial E ∧ ¬ Nonempty (HilbertTensor 𝕜 𝕜 E ≃ₗᵢ[𝕜] E) := by
  let S : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    Submodule.span 𝕜 (Set.range fun n : ℕ ↦ (lp.single 2 n (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2))
  refine ⟨S, ⟨⟨⟨lp.single 2 0 (1 : 𝕜), Submodule.subset_span ⟨0, rfl⟩⟩, 0, fun h ↦ ?_⟩⟩, ?_⟩
  · simpa using congrArg (fun v : lp (fun _ : ℕ ↦ 𝕜) 2 ↦ v 0) (Subtype.ext_iff.mp h)
  · rw [nonempty_lidEquiv_iff_completeSpace]; intro hcomp
    have hfin : ∀ v ∈ S, {n : ℕ | (v : ℕ → 𝕜) n ≠ 0}.Finite := fun v hv ↦
      Submodule.span_induction
        (fun w hw ↦ by
          rcases hw with ⟨n, rfl⟩
          refine (Set.finite_singleton n).subset fun m hm ↦ Set.mem_singleton_iff.mpr ?_
          by_contra hmn; exact hm (by simp [lp.single_apply, Pi.single_eq_of_ne hmn]))
        (by simp)
        (fun a b _ _ ha hb ↦ (ha.union hb).subset fun n hn ↦ by
          by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
          exact hn (by simp [hnot.1, hnot.2]))
        (fun c a _ ha ↦ ha.subset fun n hn h0 ↦ hn (by simp [h0])) hv
    have hmem_lp : Memℓp (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n : 𝕜)) 2 := by
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
      refine (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
        |>.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_mul, mul_comm, pow_mul]; norm_num
    let w : lp (fun _ : ℕ ↦ 𝕜) 2 := ⟨fun n ↦ ((1 / 2 : ℝ) ^ n : 𝕜), hmem_lp⟩
    have hw_clos : w ∈ closure (S : Set (lp (fun _ : ℕ ↦ 𝕜) 2)) := by
      refine mem_closure_of_tendsto
        (lp.hasSum_single (p := 2) (by norm_num : (2 : ENNReal) ≠ ⊤) w).tendsto_sum_nat
        (Filter.Eventually.of_forall fun s ↦ S.sum_mem fun n _ ↦ ?_)
      have h1 : (lp.single 2 n (w n) : lp (fun _ : ℕ ↦ 𝕜) 2) = (w n) • lp.single 2 n (1 : 𝕜) := by
        ext m; by_cases hmn : m = n <;> simp [lp.single_apply, hmn]
      exact h1 ▸ S.smul_mem (w n) (Submodule.subset_span ⟨n, rfl⟩)
    have hw_mem : w ∈ S :=
      show w ∈ (S : Set _) from
        (completeSpace_coe_iff_isComplete.mp hcomp).isClosed.closure_eq ▸ hw_clos
    have hset : {n : ℕ | (w : ℕ → 𝕜) n ≠ 0} = Set.univ := by ext n; simp [w]
    exact (hset ▸ Set.infinite_univ) (hfin w hw_mem)

/-- On `EuclideanSpace 𝕜 (Fin 2)`, the completed tensor flip is distinct from the identity
isometric equivalence. -/
theorem commIsometry_ne_refl_euclideanSpace_fin_two :
    commIsometry 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) ≠ .refl 𝕜 _ := by
  intro h
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  have heq : tmul 𝕜 e₁ e₀ = tmul 𝕜 e₀ e₁ := by
    simpa [e₀, e₁] using DFunLike.congr_fun h (tmul 𝕜 e₀ e₁)
  have hin := congrArg (fun v ↦ inner 𝕜 (tmul 𝕜 e₁ e₀) v) heq
  simp [e₀, e₁, EuclideanSpace.inner_single_left] at hin

/-- Non-degeneracy witness on `EuclideanSpace 𝕜 (Fin 2)` exhibiting both non-vanishing and
orthogonal-vanishing vector slices of bounded operators on the completed tensor square. -/
theorem exists_leftSlice_witnesses_euclideanSpace_fin_two :
    ∃ (T : HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) →L[𝕜]
        HilbertTensor 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)))
      (ξ η : EuclideanSpace 𝕜 (Fin 2)),
      T ≠ 0 ∧ leftSlice ξ ξ T ≠ 0 ∧ leftSlice ξ η T = 0 := by
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨.id 𝕜 _, e₀, e₁, ?_, ?_, ?_⟩
  · intro h0
    have hin :=
      congrArg (fun w ↦ inner 𝕜 (tmul 𝕜 e₀ e₀) w) (DFunLike.congr_fun h0 (tmul 𝕜 e₀ e₀))
    simp [e₀] at hin
  · intro h0
    have hv := congrArg (fun S ↦ inner 𝕜 e₀ (S e₀)) h0
    simp [e₀] at hv
  · symm; rw [eq_leftSlice_iff]; intro u v
    simp [e₀, e₁, EuclideanSpace.inner_single_left]

/-- Overlapping leg placements on `EuclideanSpace 𝕜 (Fin 2)` do not commute, contrasting with
`leg12_mapL_id_comm_leg23`, `leg23_id_mapL_comm_leg12`, and `leg23_mapL_id_comm_leg13`. -/
theorem leg12_commIsometry_comp_leg23_ne_euclideanSpace_fin_two :
    let F₂ := EuclideanSpace 𝕜 (Fin 2)
    let S := (commIsometry 𝕜 F₂ F₂).toLinearIsometry.toContinuousLinearMap
    leg12 F₂ S ∘L leg23 F₂ S ≠ leg23 F₂ S ∘L leg12 F₂ S := by
  intro F₂ S h
  let e₀ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace 𝕜 (Fin 2) := EuclideanSpace.single 1 1
  have hv := DFunLike.congr_fun h (tmul 𝕜 e₀ (tmul 𝕜 e₀ e₁))
  have hin := congrArg (fun w ↦ inner 𝕜 (tmul 𝕜 e₁ (tmul 𝕜 e₀ e₀)) w) hv
  simp [S, leg12_def, e₀, e₁, EuclideanSpace.inner_single_left] at hin
end Witnesses

end HilbertTensor
