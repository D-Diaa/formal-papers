module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Analysis.InnerProductSpace.QuaternionicHilbert.Basic

import PaperLib.Analysis.InnerProductSpace.DouglasFactorization

/-!
# Bounded Right Quaternionic Linear Operators, Adjoints, Projections, and Pseudoinverses

Foundational operator theory on right quaternionic Hilbert spaces `E`, `F`, `G` modeled as
complete real inner product spaces equipped with a compatible right `ℍ`-action
`[Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [CompleteSpace E]`. Bounded right
`ℍ`-linear operators are canonically represented by `E →L[ℍᵐᵒᵖ] F`, with operator norm
`quatOpNorm T = ‖T.restrictScalars ℝ‖`.

## Main definitions

* Lifting, adjoints, projections, positivity, and pseudoinverses (`PaperLib.InnerProductSpace`):
  `quatOpNorm`, `mkQuatCLM`, `quatAdjoint`, `quatStarProjection`, `quatOrthogonalProjection`,
  `IsQuatPositive`, `quatMoorePenrose`.

## Main results

* Lifting right-`ℍ`-commuting real bounded operators (`PaperLib.InnerProductSpace`):
  `mkQuatCLM_apply`, `mkQuatCLM_restrictScalars`, `op_smul_comm_of_quatCLM`,
  `isUnit_quatCLM_of_isUnit_restrictScalars`.
* Quaternionic adjoint (`PaperLib.InnerProductSpace`):
  `quatAdjoint_restrictScalars`, `quatAdjoint_apply`, `quatInner_quatAdjoint_left`,
  `quatInner_quatAdjoint_right`, `eq_quatAdjoint_iff`, `norm_quatAdjoint`,
  `quatAdjoint_quatAdjoint`, `quatAdjoint_zero`, `quatAdjoint_add`, `quatAdjoint_sub`,
  `quatAdjoint_neg`, `quatAdjoint_comp`, `quatAdjoint_id`, `isUnit_quatAdjoint_iff`,
  `quatAdjoint_inv_of_isUnit`.
* Quaternionic orthogonal projections and positive operators (`PaperLib.InnerProductSpace`):
  `quatStarProjection_apply`, `quatStarProjection_apply_mem`, `quatStarProjection_eq_self_iff`,
  `quatStarProjection_idempotent`, `quatAdjoint_quatStarProjection`,
  `norm_quatStarProjection_le`, `norm_one_sub_quatStarProjection_le`,
  `norm_sq_eq_norm_quatStarProjection_sq_add`, `coe_quatOrthogonalProjection_apply`,
  `quatAdjoint_quatOrthogonalProjection`, `isQuatPositive_iff`.
* Quaternionic Moore–Penrose pseudoinverse and Douglas factorization
  (`PaperLib.InnerProductSpace`): `quatMoorePenrose_apply`, `comp_quatMoorePenrose_comp_self`,
  `quatMoorePenrose_comp_self_comp`, `comp_quatMoorePenrose_eq_quatStarProjection_range`,
  `quatMoorePenrose_comp_eq_quatStarProjection_ker_orthogonal`, `isClosed_range_quatAdjoint`,
  `quatMoorePenrose_adjoint`, `quatMoorePenrose_comp_quatStarProjection_range`,
  `apply_quatMoorePenrose_of_mem_range`, `quat_douglas_range_le_tfae`.

## References

* F. Colombo, J. Gantner, and D. P. Kimsey, *Spectral Theory on the S-Spectrum for Quaternionic
  Operators*, Springer, 2018, doi:10.1007/978-3-030-03074-2.
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995,
  doi:10.1007/978-3-642-66282-9.
* K. Viswanath, *Normal operations on quaternionic Hilbert spaces*, Trans. Amer. Math. Soc.
  162 (1971), 337–350, doi:10.1090/s0002-9947-1971-0284843-x.
* D. Alpay, F. Colombo, T. Qian, and I. Sabadini, *The $H^\infty$ functional calculus based on
  the S-spectrum for quaternionic operators and for $n$-tuples of noncommuting operators*,
  J. Funct. Anal. 271(6) (2016), 1544–1584, doi:10.1016/j.jfa.2016.06.009.
* B. Muraleetharan and K. Thirulogasanthar, *Fredholm operators and essential S-spectrum in the
  quaternionic setting*, J. Math. Phys. 59(10) (2018), doi:10.1063/1.5040017.
-/

public section

open scoped InnerProductSpace PaperLib.InnerProductSpace.QuaternionicHilbert Quaternion
open MulOpposite (op)

namespace PaperLib.InnerProductSpace

/-! ### Lifting right-`ℍ`-commuting real bounded operators -/

section LiftRightQuat

/-- Operator norm of a bounded right `ℍ`-linear operator `T : E →L[ℍᵐᵒᵖ] F`, defined via its
underlying bounded `ℝ`-linear operator `T.restrictScalars ℝ`. -/
noncomputable abbrev quatOpNorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module ℍᵐᵒᵖ F] [IsScalarTower ℝ ℍᵐᵒᵖ F] (T : E →L[ℍᵐᵒᵖ] F) : ℝ :=
  ‖T.restrictScalars ℝ‖

/-- Lift a bounded `ℝ`-linear operator commuting with right `ℍ`-scalar multiplication to a
bounded right `ℍ`-linear operator `E →L[ℍᵐᵒᵖ] F`. -/
def mkQuatCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℍᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℍᵐᵒᵖ F]
    (T : E →L[ℝ] F) (hcomm : ∀ (x : E) (q : ℍ), T (op q • x) = op q • T x) :
    E →L[ℍᵐᵒᵖ] F where
  toFun := T
  map_add' := T.map_add
  map_smul' q x := by
    rw [← MulOpposite.op_unop q, RingHom.id_apply]
    exact hcomm x q.unop
  cont := T.continuous

@[simp]
theorem mkQuatCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℍᵐᵒᵖ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Module ℍᵐᵒᵖ F]
    (T : E →L[ℝ] F) (hcomm : ∀ (x : E) (q : ℍ), T (op q • x) = op q • T x) (x : E) :
    mkQuatCLM T hcomm x = T x := by rfl

@[simp]
theorem mkQuatCLM_restrictScalars {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module ℍᵐᵒᵖ F] [IsScalarTower ℝ ℍᵐᵒᵖ F]
    (T : E →L[ℝ] F) (hcomm : ∀ (x : E) (q : ℍ), T (op q • x) = op q • T x) :
    (mkQuatCLM T hcomm).restrictScalars ℝ = T := by rfl

theorem op_smul_comm_of_quatCLM {E F : Type*} [NormedAddCommGroup E] [Module ℍᵐᵒᵖ E]
    [NormedAddCommGroup F] [Module ℍᵐᵒᵖ F] (T : E →L[ℍᵐᵒᵖ] F) (x : E) (q : ℍ) :
    T (op q • x) = op q • T x :=
  T.map_smul (op q) x

/-- If `T : E →L[ℍᵐᵒᵖ] E` is invertible as a bounded `ℝ`-linear operator, its real inverse is
automatically right `ℍ`-linear, so `T` is invertible in `E →L[ℍᵐᵒᵖ] E`. -/
theorem isUnit_quatCLM_of_isUnit_restrictScalars {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module ℍᵐᵒᵖ E] [IsScalarTower ℝ ℍᵐᵒᵖ E]
    {T : E →L[ℍᵐᵒᵖ] E} (hT : IsUnit (T.restrictScalars ℝ)) : IsUnit T := by
  rcases hT with ⟨u, hu⟩
  let uinv : E →L[ℝ] E := ↑u⁻¹
  have hcomm : ∀ (x : E) (q : ℍ), uinv (op q • x) = op q • uinv x := by
    intro x q
    have hmul : (u : E →L[ℝ] E) (uinv (op q • x)) =
        (u : E →L[ℝ] E) (op q • uinv x) := by
      have h1 : ((u : E →L[ℝ] E) * uinv) (op q • x) = op q • x :=
        DFunLike.congr_fun u.mul_inv (op q • x)
      have h2 : (u : E →L[ℝ] E) (op q • uinv x) =
          op q • ((u : E →L[ℝ] E) (uinv x)) := by
        rw [hu]
        exact op_smul_comm_of_quatCLM T (uinv x) q
      have h3 : ((u : E →L[ℝ] E) * uinv) x = x := DFunLike.congr_fun u.mul_inv x
      change ((u : E →L[ℝ] E) * uinv) (op q • x) = (u : E →L[ℝ] E) (op q • uinv x)
      rw [h1, h2]
      congr 1
      exact h3.symm
    have hinv_apply := congrArg uinv hmul
    have hl : (uinv * (u : E →L[ℝ] E)) (uinv (op q • x)) = uinv (op q • x) :=
      DFunLike.congr_fun u.inv_mul _
    have hr : (uinv * (u : E →L[ℝ] E)) (op q • uinv x) = op q • uinv x :=
      DFunLike.congr_fun u.inv_mul _
    exact hl.symm.trans (hinv_apply.trans hr)
  let Tinv : E →L[ℍᵐᵒᵖ] E := mkQuatCLM uinv hcomm
  refine ⟨⟨T, Tinv, ?_, ?_⟩, rfl⟩
  · ext x
    have h := DFunLike.congr_fun u.mul_inv x
    rw [hu] at h
    exact h
  · ext x
    have h := DFunLike.congr_fun u.inv_mul x
    rw [hu] at h
    exact h

end LiftRightQuat

/-! ### Quaternionic adjoint on right quaternionic Hilbert spaces -/

section QuatAdjoint

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Module ℍᵐᵒᵖ F]
  [IsScalarTower ℝ ℍᵐᵒᵖ F] [NormSMulClass ℍᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [Module ℍᵐᵒᵖ G]
  [IsScalarTower ℝ ℍᵐᵒᵖ G] [NormSMulClass ℍᵐᵒᵖ G] [CompleteSpace G]

private lemma adjoint_restrictScalars_op_smul (T : E →L[ℍᵐᵒᵖ] F) (y : F) (q : ℍ) :
    (T.restrictScalars ℝ).adjoint (op q • y) = op q • (T.restrictScalars ℝ).adjoint y := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪T x, op q • y⟫_ℝ = ⟪x, op q • (T.restrictScalars ℝ).adjoint y⟫_ℝ
  conv_lhs => rw [inner_op_smul_right, ← op_smul_comm_of_quatCLM]
  change ⟪(T.restrictScalars ℝ) (op (star q) • x), y⟫_ℝ =
    ⟪x, op q • (T.restrictScalars ℝ).adjoint y⟫_ℝ
  rw [← ContinuousLinearMap.adjoint_inner_right, inner_op_smul_right]

/-- The quaternionic adjoint `T^* : F →L[ℍᵐᵒᵖ] E` of a bounded right `ℍ`-linear operator
`T : E →L[ℍᵐᵒᵖ] F`, characterized by `⟪T^* y, x⟫_ℍ = ⟪y, T x⟫_ℍ`. -/
noncomputable def quatAdjoint (T : E →L[ℍᵐᵒᵖ] F) : F →L[ℍᵐᵒᵖ] E :=
  mkQuatCLM (T.restrictScalars ℝ).adjoint (by exact adjoint_restrictScalars_op_smul T)

@[simp]
theorem quatAdjoint_restrictScalars (T : E →L[ℍᵐᵒᵖ] F) :
    (quatAdjoint T).restrictScalars ℝ = (T.restrictScalars ℝ).adjoint := by rfl

@[simp]
theorem quatAdjoint_apply (T : E →L[ℍᵐᵒᵖ] F) (y : F) :
    quatAdjoint T y = (T.restrictScalars ℝ).adjoint y := by rfl

/-- Defining inner-product identity `⟪T^* y, x⟫_ℍ = ⟪y, T x⟫_ℍ` for the quaternionic adjoint. -/
theorem quatInner_quatAdjoint_left (T : E →L[ℍᵐᵒᵖ] F) (y : F) (x : E) :
    quatInner (quatAdjoint T y) x = quatInner y (T x) := by
  have hr (u : E) : ⟪(T.restrictScalars ℝ).adjoint y, u⟫_ℝ = ⟪y, T u⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (T.restrictScalars ℝ) u y
  ext
  · simp only [quatInner_re, quatAdjoint_apply, hr]
  · simp only [quatInner_imI, quatAdjoint_apply]
    rw [hr (op qUnitI • x), op_smul_comm_of_quatCLM]
  · simp only [quatInner_imJ, quatAdjoint_apply]
    rw [hr (op qUnitJ • x), op_smul_comm_of_quatCLM]
  · simp only [quatInner_imK, quatAdjoint_apply]
    rw [hr (op qUnitK • x), op_smul_comm_of_quatCLM]

/-- Right-argument form `⟪x, T^* y⟫_ℍ = ⟪T x, y⟫_ℍ` of the quaternionic adjoint identity. -/
theorem quatInner_quatAdjoint_right (T : E →L[ℍᵐᵒᵖ] F) (x : E) (y : F) :
    quatInner x (quatAdjoint T y) = quatInner (T x) y := by
  rw [← star_quatInner (quatAdjoint T y) x, quatInner_quatAdjoint_left, star_quatInner]

/-- Uniqueness characterization of `quatAdjoint T`. -/
theorem eq_quatAdjoint_iff (T : E →L[ℍᵐᵒᵖ] F) (S : F →L[ℍᵐᵒᵖ] E) :
    S = quatAdjoint T ↔ ∀ (x : E) (y : F), quatInner (S y) x = quatInner y (T x) := by
  refine ⟨fun h x y ↦ by rw [h, quatInner_quatAdjoint_left], fun h ↦ ?_⟩
  ext y
  have hdiff : quatInner (S y - quatAdjoint T y) (S y - quatAdjoint T y) = 0 := by
    rw [quatInner_sub_left, h (S y - quatAdjoint T y) y,
      quatInner_quatAdjoint_left T y (S y - quatAdjoint T y), sub_self]
  exact sub_eq_zero.mp ((quatInner_self_eq_zero_iff _).mp hdiff)

@[simp]
theorem norm_quatAdjoint (T : E →L[ℍᵐᵒᵖ] F) :
    quatOpNorm (quatAdjoint T) = quatOpNorm T := by
  rw [quatOpNorm, quatAdjoint_restrictScalars, LinearIsometryEquiv.norm_map, quatOpNorm]

@[simp]
theorem quatAdjoint_quatAdjoint (T : E →L[ℍᵐᵒᵖ] F) : quatAdjoint (quatAdjoint T) = T := by
  ext x
  simp

@[simp]
theorem quatAdjoint_zero : quatAdjoint (0 : E →L[ℍᵐᵒᵖ] F) = 0 := by
  ext y
  simp

@[simp]
theorem quatAdjoint_add (T₁ T₂ : E →L[ℍᵐᵒᵖ] F) :
    quatAdjoint (T₁ + T₂) = quatAdjoint T₁ + quatAdjoint T₂ := by
  ext y
  simp

@[simp]
theorem quatAdjoint_sub (T₁ T₂ : E →L[ℍᵐᵒᵖ] F) :
    quatAdjoint (T₁ - T₂) = quatAdjoint T₁ - quatAdjoint T₂ := by
  ext y
  simp

@[simp]
theorem quatAdjoint_neg (T : E →L[ℍᵐᵒᵖ] F) :
    quatAdjoint (-T) = -quatAdjoint T := by
  ext y
  simp

@[simp]
theorem quatAdjoint_comp (S : F →L[ℍᵐᵒᵖ] G) (T : E →L[ℍᵐᵒᵖ] F) :
    quatAdjoint (S.comp T) = (quatAdjoint T).comp (quatAdjoint S) := by
  ext z
  exact DFunLike.congr_fun ((S.restrictScalars ℝ).adjoint_comp (T.restrictScalars ℝ)) z

@[simp]
theorem quatAdjoint_id :
    quatAdjoint (ContinuousLinearMap.id ℍᵐᵒᵖ E) = ContinuousLinearMap.id ℍᵐᵒᵖ E := by
  ext x
  exact DFunLike.congr_fun (ContinuousLinearMap.adjoint_id (𝕜 := ℝ) (E := E)) x

theorem isUnit_quatAdjoint_iff (T : E →L[ℍᵐᵒᵖ] E) :
    IsUnit (quatAdjoint T) ↔ IsUnit T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨u, hu⟩
    let uinv : E →L[ℍᵐᵒᵖ] E := ↑(u⁻¹)
    refine ⟨⟨quatAdjoint (u : E →L[ℍᵐᵒᵖ] E), quatAdjoint uinv, ?_, ?_⟩, ?_⟩
    · change (quatAdjoint (u : E →L[ℍᵐᵒᵖ] E)).comp (quatAdjoint uinv) =
        ContinuousLinearMap.id ℍᵐᵒᵖ E
      rw [← quatAdjoint_comp]
      have h1 : uinv.comp (u : E →L[ℍᵐᵒᵖ] E) = ContinuousLinearMap.id ℍᵐᵒᵖ E := u.inv_mul
      rw [h1, quatAdjoint_id]
    · change (quatAdjoint uinv).comp (quatAdjoint (u : E →L[ℍᵐᵒᵖ] E)) =
        ContinuousLinearMap.id ℍᵐᵒᵖ E
      rw [← quatAdjoint_comp]
      have h2 : (u : E →L[ℍᵐᵒᵖ] E).comp uinv = ContinuousLinearMap.id ℍᵐᵒᵖ E := u.mul_inv
      rw [h2, quatAdjoint_id]
    · simp [hu]
  · rcases h with ⟨u, rfl⟩
    let uinv : E →L[ℍᵐᵒᵖ] E := ↑(u⁻¹)
    refine ⟨⟨quatAdjoint (u : E →L[ℍᵐᵒᵖ] E), quatAdjoint uinv, ?_, ?_⟩, rfl⟩
    · change (quatAdjoint (u : E →L[ℍᵐᵒᵖ] E)).comp (quatAdjoint uinv) =
        ContinuousLinearMap.id ℍᵐᵒᵖ E
      rw [← quatAdjoint_comp]
      have h1 : uinv.comp (u : E →L[ℍᵐᵒᵖ] E) = ContinuousLinearMap.id ℍᵐᵒᵖ E := u.inv_mul
      rw [h1, quatAdjoint_id]
    · change (quatAdjoint uinv).comp (quatAdjoint (u : E →L[ℍᵐᵒᵖ] E)) =
        ContinuousLinearMap.id ℍᵐᵒᵖ E
      rw [← quatAdjoint_comp]
      have h2 : (u : E →L[ℍᵐᵒᵖ] E).comp uinv = ContinuousLinearMap.id ℍᵐᵒᵖ E := u.mul_inv
      rw [h2, quatAdjoint_id]

theorem quatAdjoint_inv_of_isUnit {T : E →L[ℍᵐᵒᵖ] E} (hT : IsUnit T) :
    quatAdjoint (↑(hT.unit⁻¹) : E →L[ℍᵐᵒᵖ] E) =
      (↑(((isUnit_quatAdjoint_iff T).mpr hT).unit⁻¹) : E →L[ℍᵐᵒᵖ] E) := by
  symm
  apply Units.inv_eq_of_mul_eq_one_right
  ext x
  have h1 : (↑(hT.unit⁻¹) : E →L[ℍᵐᵒᵖ] E) * (hT.unit : E →L[ℍᵐᵒᵖ] E) =
      ContinuousLinearMap.id ℍᵐᵒᵖ E := hT.unit.inv_mul
  have h2 := congrArg quatAdjoint h1
  rw [ContinuousLinearMap.mul_def, quatAdjoint_comp, hT.unit_spec, quatAdjoint_id] at h2
  rw [((isUnit_quatAdjoint_iff T).mpr hT).unit_spec]
  exact DFunLike.congr_fun h2 x

end QuatAdjoint

/-! ### Orthogonal projections and positive operators -/

section QuatProjectionAndPositive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E]

private lemma starProjection_op_smul (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] (x : E) (q : ℍ) :
    (M.restrictScalars ℝ).starProjection (op q • x) =
      op q • (M.restrictScalars ℝ).starProjection x := by
  set P := (M.restrictScalars ℝ).starProjection
  have hmem : op q • P x ∈ M.restrictScalars ℝ :=
    M.smul_mem (op q) ((M.restrictScalars ℝ).starProjection_apply_mem x)
  have horth : op q • x - op q • P x ∈ (M.restrictScalars ℝ)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro m hm
    rw [← smul_sub, inner_op_smul_right]
    have hm' : op (star q) • m ∈ M.restrictScalars ℝ := M.smul_mem (op (star q)) hm
    exact (M.restrictScalars ℝ).inner_right_of_mem_orthogonal hm'
      ((M.restrictScalars ℝ).sub_starProjection_mem_orthogonal x)
  exact Submodule.eq_starProjection_of_mem_orthogonal hmem horth

/-- Orthogonal projection `E →L[ℍᵐᵒᵖ] E` onto a closed right `ℍ`-submodule `M`. -/
noncomputable def quatStarProjection (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] : E →L[ℍᵐᵒᵖ] E :=
  mkQuatCLM (M.restrictScalars ℝ).starProjection (by exact starProjection_op_smul M)

@[simp]
theorem quatStarProjection_apply (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] (x : E) :
    quatStarProjection M x = (M.restrictScalars ℝ).starProjection x := by rfl

theorem quatStarProjection_apply_mem (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] (x : E) :
    quatStarProjection M x ∈ M :=
  (M.restrictScalars ℝ).starProjection_apply_mem x

theorem quatStarProjection_eq_self_iff (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] {x : E} :
    quatStarProjection M x = x ↔ x ∈ M :=
  (M.restrictScalars ℝ).starProjection_eq_self_iff

@[simp]
theorem quatStarProjection_idempotent (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] :
    (quatStarProjection M).comp (quatStarProjection M) = quatStarProjection M := by
  ext x
  exact (M.restrictScalars ℝ).starProjection_eq_self_iff.mpr
    ((M.restrictScalars ℝ).starProjection_apply_mem x)

@[simp]
theorem quatAdjoint_quatStarProjection [CompleteSpace E] (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] :
    quatAdjoint (quatStarProjection M) = quatStarProjection M := by
  ext x
  have hsa : IsSelfAdjoint ((M.restrictScalars ℝ).starProjection) :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      (Submodule.starProjection_isSymmetric (K := M.restrictScalars ℝ))
  exact DFunLike.congr_fun hsa.adjoint_eq x

theorem norm_quatStarProjection_le (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] :
    quatOpNorm (quatStarProjection M) ≤ 1 :=
  Submodule.starProjection_norm_le (M.restrictScalars ℝ)

theorem norm_one_sub_quatStarProjection_le (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] :
    quatOpNorm (ContinuousLinearMap.id ℍᵐᵒᵖ E - quatStarProjection M) ≤ 1 := by
  change ‖ContinuousLinearMap.id ℝ E - (M.restrictScalars ℝ).starProjection‖ ≤ 1
  rw [← Submodule.starProjection_orthogonal (M.restrictScalars ℝ)]
  exact Submodule.starProjection_norm_le _

theorem norm_sq_eq_norm_quatStarProjection_sq_add (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] (x : E) :
    ‖x‖ ^ 2 = ‖quatStarProjection M x‖ ^ 2 +
      ‖(ContinuousLinearMap.id ℍᵐᵒᵖ E - quatStarProjection M) x‖ ^ 2 := by
  have horth : ⟪quatStarProjection M x,
      (ContinuousLinearMap.id ℍᵐᵒᵖ E - quatStarProjection M) x⟫_ℝ = 0 := by
    exact (M.restrictScalars ℝ).inner_right_of_mem_orthogonal
      ((M.restrictScalars ℝ).starProjection_apply_mem x)
      ((M.restrictScalars ℝ).sub_starProjection_mem_orthogonal x)
  have hsum : quatStarProjection M x +
      (ContinuousLinearMap.id ℍᵐᵒᵖ E - quatStarProjection M) x = x := by
    simp
  have hpyth := norm_add_sq_real (quatStarProjection M x)
    ((ContinuousLinearMap.id ℍᵐᵒᵖ E - quatStarProjection M) x)
  rw [hsum, horth] at hpyth
  linarith

/-- Codomain-restricted orthogonal projection `E →L[ℍᵐᵒᵖ] M` onto a closed right `ℍ`-submodule. -/
noncomputable def quatOrthogonalProjection (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] : E →L[ℍᵐᵒᵖ] M where
  toFun x := ⟨quatStarProjection M x, quatStarProjection_apply_mem M x⟩
  map_add' x y := by ext; simp
  map_smul' q x := by ext; simp
  cont := ((quatStarProjection M).continuous).subtype_mk _

@[simp]
theorem coe_quatOrthogonalProjection_apply (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] (x : E) :
    (quatOrthogonalProjection M x : E) = quatStarProjection M x := by rfl

theorem quatAdjoint_quatOrthogonalProjection [CompleteSpace E] (M : Submodule ℍᵐᵒᵖ E)
    [Submodule.HasOrthogonalProjection (M.restrictScalars ℝ)] [CompleteSpace M] :
    quatAdjoint (quatOrthogonalProjection M) = M.subtypeL := by
  rw [eq_comm, eq_quatAdjoint_iff]
  intro x y
  change quatInner (y : E) x = quatInner (y : E) (quatStarProjection M x)
  rw [← quatInner_quatAdjoint_left, quatAdjoint_quatStarProjection,
    (quatStarProjection_eq_self_iff M).mpr y.2]

/-- A bounded right `ℍ`-linear operator `T : E →L[ℍᵐᵒᵖ] E` is positive if its underlying real
operator is positive (self-adjoint with `0 ≤ (⟪T x, x⟫_ℍ).re` for all `x`). -/
def IsQuatPositive (T : E →L[ℍᵐᵒᵖ] E) : Prop :=
  (T.restrictScalars ℝ).IsPositive

theorem isQuatPositive_iff [CompleteSpace E] (T : E →L[ℍᵐᵒᵖ] E) :
    IsQuatPositive T ↔ quatAdjoint T = T ∧ ∀ x : E, 0 ≤ (quatInner (T x) x).re := by
  unfold IsQuatPositive
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨fun ⟨hsa, hpos⟩ ↦ ⟨?_, fun x ↦ ?_⟩, fun ⟨hsa, hpos⟩ ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · ext x
    exact DFunLike.congr_fun hsa.adjoint_eq x
  · rw [quatInner_re]
    exact hpos x
  · rw [ContinuousLinearMap.isSelfAdjoint_iff']
    ext x
    exact DFunLike.congr_fun hsa x
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, ← quatInner_re]
    exact hpos x

end QuatProjectionAndPositive

/-! ### Quaternionic Moore–Penrose pseudoinverse and Douglas factorization -/

section QuatMoorePenroseAndDouglas

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module ℍᵐᵒᵖ E]
  [IsScalarTower ℝ ℍᵐᵒᵖ E] [NormSMulClass ℍᵐᵒᵖ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [Module ℍᵐᵒᵖ F]
  [IsScalarTower ℝ ℍᵐᵒᵖ F] [NormSMulClass ℍᵐᵒᵖ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [Module ℍᵐᵒᵖ G]
  [IsScalarTower ℝ ℍᵐᵒᵖ G] [NormSMulClass ℍᵐᵒᵖ G] [CompleteSpace G]

omit [NormSMulClass ℍᵐᵒᵖ E] [CompleteSpace E] [NormSMulClass ℍᵐᵒᵖ F] [CompleteSpace F] in
private lemma isClosed_range_restrictScalars {K : E →L[ℍᵐᵒᵖ] F}
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) :
    IsClosed ((K.restrictScalars ℝ).range : Set F) := hK

private lemma moorePenrose_op_smul (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) (y : F) (q : ℍ) :
    (K.restrictScalars ℝ).moorePenrose (isClosed_range_restrictScalars hK) (op q • y) =
      op q • (K.restrictScalars ℝ).moorePenrose (isClosed_range_restrictScalars hK) y := by
  let Kr := K.restrictScalars ℝ
  let hKr := isClosed_range_restrictScalars hK
  let R : Submodule ℍᵐᵒᵖ F := LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F)
  have hcomp : CompleteSpace (R.restrictScalars ℝ) := hK.completeSpace_coe
  let N : Submodule ℍᵐᵒᵖ E := quatOrthogonal (LinearMap.ker (K : E →ₗ[ℍᵐᵒᵖ] F) : Set E)
  have hmem1 : Kr.moorePenrose hKr (op q • y) ∈ N := by
    rw [← SetLike.mem_coe, quatOrthogonal_submodule_eq_orthogonal]
    exact Kr.moorePenrose_apply_mem_ker_orthogonal hKr (op q • y)
  have hmem2 : op q • Kr.moorePenrose hKr y ∈ N := by
    refine N.smul_mem (op q) ?_
    rw [← SetLike.mem_coe, quatOrthogonal_submodule_eq_orthogonal]
    exact Kr.moorePenrose_apply_mem_ker_orthogonal hKr y
  have hker : Kr.moorePenrose hKr (op q • y) - op q • Kr.moorePenrose hKr y ∈ Kr.ker := by
    rw [LinearMap.mem_ker]
    change K (Kr.moorePenrose hKr (op q • y) - op q • Kr.moorePenrose hKr y) = 0
    rw [map_sub, op_smul_comm_of_quatCLM]
    change Kr (Kr.moorePenrose hKr (op q • y)) - op q • Kr (Kr.moorePenrose hKr y) = 0
    have hcompR : CompleteSpace Kr.range := hKr.completeSpace_coe
    rw [Kr.apply_moorePenrose_eq_starProjection hKr, Kr.apply_moorePenrose_eq_starProjection hKr]
    change quatStarProjection R (op q • y) - op q • quatStarProjection R y = 0
    rw [op_smul_comm_of_quatCLM, sub_self]
  have hker_eq : (LinearMap.ker (K : E →ₗ[ℍᵐᵒᵖ] F)).restrictScalars ℝ = Kr.ker := rfl
  have hsub_mem : Kr.moorePenrose hKr (op q • y) - op q • Kr.moorePenrose hKr y ∈ Kr.kerᗮ := by
    rw [← hker_eq, ← SetLike.mem_coe, ← quatOrthogonal_submodule_eq_orthogonal]
    exact N.sub_mem hmem1 hmem2
  exact sub_eq_zero.mp ((Submodule.disjoint_def.mp Kr.ker.orthogonal_disjoint) _ hker hsub_mem)

/-- The bounded Moore–Penrose pseudoinverse `K† : F →L[ℍᵐᵒᵖ] E` of a closed-range bounded right
`ℍ`-linear operator `K : E →L[ℍᵐᵒᵖ] F`. -/
noncomputable def quatMoorePenrose (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) : F →L[ℍᵐᵒᵖ] E :=
  mkQuatCLM ((K.restrictScalars ℝ).moorePenrose hK) (by exact moorePenrose_op_smul K hK)

@[simp]
theorem quatMoorePenrose_apply (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) (y : F) :
    quatMoorePenrose K hK y = (K.restrictScalars ℝ).moorePenrose hK y := by rfl

theorem comp_quatMoorePenrose_comp_self (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) :
    K.comp ((quatMoorePenrose K hK).comp K) = K := by
  ext x
  have h1 := ((K.restrictScalars ℝ).isMoorePenroseInverse_moorePenrose
    (isClosed_range_restrictScalars hK)).comp_comp_self
  exact LinearMap.congr_fun h1 x

theorem quatMoorePenrose_comp_self_comp (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) :
    (quatMoorePenrose K hK).comp (K.comp (quatMoorePenrose K hK)) = quatMoorePenrose K hK := by
  ext y
  have h1 := ((K.restrictScalars ℝ).isMoorePenroseInverse_moorePenrose
    (isClosed_range_restrictScalars hK)).comp_comp_self'
  exact LinearMap.congr_fun h1 y

theorem comp_quatMoorePenrose_eq_quatStarProjection_range (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F))
    [Submodule.HasOrthogonalProjection ((LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F)).restrictScalars ℝ)] :
    K.comp (quatMoorePenrose K hK) =
      quatStarProjection (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F)) := by
  have : (K.restrictScalars ℝ).range.HasOrthogonalProjection := ‹_›
  ext y
  exact DFunLike.congr_fun
    ((K.restrictScalars ℝ).comp_moorePenrose_eq_starProjection_range
      (isClosed_range_restrictScalars hK)) y

theorem quatMoorePenrose_comp_eq_quatStarProjection_ker_orthogonal (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F))
    [Submodule.HasOrthogonalProjection
      ((quatOrthogonal (LinearMap.ker (K : E →ₗ[ℍᵐᵒᵖ] F) : Set E)).restrictScalars ℝ)] :
    (quatMoorePenrose K hK).comp K =
      quatStarProjection (quatOrthogonal (LinearMap.ker (K : E →ₗ[ℍᵐᵒᵖ] F) : Set E)) := by
  let N := quatOrthogonal (LinearMap.ker (K : E →ₗ[ℍᵐᵒᵖ] F) : Set E)
  have hker_eq : (LinearMap.ker (K : E →ₗ[ℍᵐᵒᵖ] F)).restrictScalars ℝ =
      (K.restrictScalars ℝ).ker := rfl
  have hsub : (N.restrictScalars ℝ : Set E) = ((K.restrictScalars ℝ).kerᗮ : Set E) := by
    rw [← hker_eq]
    exact quatOrthogonal_submodule_eq_orthogonal _
  ext x
  have h1 := DFunLike.congr_fun
    ((K.restrictScalars ℝ).moorePenrose_comp_eq_starProjection_ker_orthogonal
      (isClosed_range_restrictScalars hK)) x
  change ((K.restrictScalars ℝ).moorePenrose (isClosed_range_restrictScalars hK) ∘SL
    K.restrictScalars ℝ) x = (N.restrictScalars ℝ).starProjection x
  rw [h1]
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [← SetLike.mem_coe, hsub]
    exact (K.restrictScalars ℝ).kerᗮ.starProjection_apply_mem x
  · intro m hm
    rw [← SetLike.mem_coe, hsub] at hm
    exact (K.restrictScalars ℝ).kerᗮ.inner_right_of_mem_orthogonal hm
      ((K.restrictScalars ℝ).kerᗮ.sub_starProjection_mem_orthogonal x)

theorem isClosed_range_quatAdjoint (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) :
    IsClosed (LinearMap.range (quatAdjoint K : F →ₗ[ℍᵐᵒᵖ] E) : Set E) :=
  (K.restrictScalars ℝ).isClosed_range_adjoint_of_isClosed_range (isClosed_range_restrictScalars hK)

theorem quatMoorePenrose_adjoint (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) :
    quatMoorePenrose (quatAdjoint K) (isClosed_range_quatAdjoint K hK) =
      quatAdjoint (quatMoorePenrose K hK) := by
  ext x
  exact DFunLike.congr_fun
    ((K.restrictScalars ℝ).moorePenrose_adjoint (isClosed_range_restrictScalars hK)) x

theorem quatMoorePenrose_comp_quatStarProjection_range (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F))
    [Submodule.HasOrthogonalProjection ((LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F)).restrictScalars ℝ)] :
    (quatMoorePenrose K hK).comp
      (quatStarProjection (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F))) =
      quatMoorePenrose K hK := by
  rw [← comp_quatMoorePenrose_eq_quatStarProjection_range K hK,
    quatMoorePenrose_comp_self_comp]

theorem apply_quatMoorePenrose_of_mem_range (K : E →L[ℍᵐᵒᵖ] F)
    (hK : IsClosed (LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F) : Set F)) {y : F}
    (hy : y ∈ LinearMap.range (K : E →ₗ[ℍᵐᵒᵖ] F)) :
    K (quatMoorePenrose K hK y) = y :=
  (K.restrictScalars ℝ).apply_moorePenrose_of_mem_range (isClosed_range_restrictScalars hK) hy

/-- **Quaternionic Douglas Factorization Theorem**: for bounded right `ℍ`-linear operators
`A : E →L[ℍᵐᵒᵖ] G` and `B : F →L[ℍᵐᵒᵖ] G` and `c ≥ 0`, adjoint norm majorization
`∀ z, ‖A^* z‖ ≤ c * ‖B^* z‖` is equivalent to bounded right factorization `B ∘ D = A` with
`quatOpNorm D ≤ c` over `ℍᵐᵒᵖ`. -/
theorem quat_douglas_range_le_tfae (A : E →L[ℍᵐᵒᵖ] G) (B : F →L[ℍᵐᵒᵖ] G) {c : ℝ} (hc : 0 ≤ c) :
    [∀ z : G, ‖quatAdjoint A z‖ ≤ c * ‖quatAdjoint B z‖,
      ∃ D : E →L[ℍᵐᵒᵖ] F, B.comp D = A ∧ quatOpNorm D ≤ c].TFAE := by
  let Ar := A.restrictScalars ℝ
  let Br := B.restrictScalars ℝ
  have htfae := ContinuousLinearMap.douglas_range_le_tfae Ar Br hc
  tfae_have 1 → 2 := fun h ↦ by
    have h1 : ∀ z : G, ‖Ar.adjoint z‖ ≤ c * ‖Br.adjoint z‖ := h
    obtain ⟨D₀, hBD₀, hD₀norm⟩ := (htfae.out 1 3).mp h1
    have hrange : Ar.range ≤ Br.range := by
      rintro _ ⟨x, rfl⟩
      exact ⟨D₀ x, DFunLike.congr_fun hBD₀ x⟩
    let D₁ : E →L[ℝ] F := Ar.rightFactorThru Br
    have hBD₁ : Br.comp D₁ = Ar := Ar.comp_rightFactorThru hrange
    have hD₁norm : ‖D₁‖ ≤ c := (Ar.opNorm_rightFactorThru_le hBD₀).trans hD₀norm
    have hcomm : ∀ (x : E) (q : ℍ), D₁ (op q • x) = op q • D₁ x := by
      intro x q
      let N : Submodule ℍᵐᵒᵖ F := quatOrthogonal (LinearMap.ker (B : F →ₗ[ℍᵐᵒᵖ] G) : Set F)
      have hm1 : D₁ (op q • x) ∈ N := by
        rw [← SetLike.mem_coe, quatOrthogonal_submodule_eq_orthogonal]
        exact Ar.rightFactorThru_apply_mem_orthogonal_ker Br (op q • x)
      have hm2 : op q • D₁ x ∈ N := by
        refine N.smul_mem (op q) ?_
        rw [← SetLike.mem_coe, quatOrthogonal_submodule_eq_orthogonal]
        exact Ar.rightFactorThru_apply_mem_orthogonal_ker Br x
      have hker : D₁ (op q • x) - op q • D₁ x ∈ Br.ker := by
        rw [LinearMap.mem_ker]
        change B (D₁ (op q • x) - op q • D₁ x) = 0
        rw [map_sub, op_smul_comm_of_quatCLM]
        change Br (D₁ (op q • x)) - op q • Br (D₁ x) = 0
        have happly (u : E) : Br (D₁ u) = Ar u := DFunLike.congr_fun hBD₁ u
        rw [happly, happly]
        change A (op q • x) - op q • A x = 0
        rw [op_smul_comm_of_quatCLM, sub_self]
      have hker_eq : (LinearMap.ker (B : F →ₗ[ℍᵐᵒᵖ] G)).restrictScalars ℝ = Br.ker := rfl
      have horth : D₁ (op q • x) - op q • D₁ x ∈ Br.kerᗮ := by
        rw [← hker_eq, ← SetLike.mem_coe, ← quatOrthogonal_submodule_eq_orthogonal]
        exact N.sub_mem hm1 hm2
      exact sub_eq_zero.mp
        ((Submodule.disjoint_def.mp Br.ker.orthogonal_disjoint) _ hker horth)
    refine ⟨mkQuatCLM D₁ hcomm, ?_, ?_⟩
    · ext x
      exact DFunLike.congr_fun hBD₁ x
    · exact hD₁norm
  tfae_have 2 → 1 := fun ⟨D, hBD, hDnorm⟩ z ↦ by
    have hBD' : Br.comp (D.restrictScalars ℝ) = Ar := by
      ext x
      exact DFunLike.congr_fun hBD x
    have h31 : (∃ D' : E →L[ℝ] F, Br.comp D' = Ar ∧ ‖D'‖ ≤ c) →
        ∀ w : G, ‖Ar.adjoint w‖ ≤ c * ‖Br.adjoint w‖ := (htfae.out 3 1).mp
    exact h31 ⟨D.restrictScalars ℝ, hBD', hDnorm⟩ z
  tfae_finish

end QuatMoorePenroseAndDouglas

end PaperLib.InnerProductSpace
