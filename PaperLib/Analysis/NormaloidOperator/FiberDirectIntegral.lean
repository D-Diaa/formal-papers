module

public import PaperLib.Analysis.NormaloidOperator.StrongDirectIntegral

import PaperLib.Analysis.NormaloidOperator.SpectralReduction

/-!
# Variable-Fiber Direct Integrals of Bounded Operators

Models variable-fiber Hilbert-space direct integrals $\int_\Lambda^\oplus H_\omega \, d\mu$ via
strongly measurable orthogonal projection fields $P : \Lambda \to \mathcal{B}(H)$ with fibers
$H_\omega = \mathrm{ran}(P(\omega))$, proves norm, numerical-radius, adjoint, power, and
normality formulas for fiberwise decomposable operators, establishes fiberwise normaloidness and
normality of completely normaloid $n$-th roots of diagonalisable operators, and provides a
variable-dimension fiber witness on `Bool`.

## Main declarations

- Projection fields & fibers: `ContinuousLinearMap.fiberSpace`,
  `ContinuousLinearMap.fiberSpace_def`, `ContinuousLinearMap.isClosed_fiberSpace`,
  `ContinuousLinearMap.fiberOp`, `ContinuousLinearMap.coe_fiberOp_apply`,
  `ContinuousLinearMap.isReducing_range_of_isProj_commute`,
  `ContinuousLinearMap.norm_fiberOp_eq_norm_compress`,
  `ContinuousLinearMap.numericalRadius_fiberOp_eq_compress`,
  `ContinuousLinearMap.isNormaloid_fiberOp_iff_compress`,
  `ContinuousLinearMap.isStarNormal_fiberOp_iff_compress`, `ContinuousLinearMap.IsProjField`,
  `ContinuousLinearMap.isProjField_iff`, `ContinuousLinearMap.IsProjField.restrict`.
- Variable-fiber direct integral & decomposable operators:
  `ContinuousLinearMap.FiberDirectIntegral`, `ContinuousLinearMap.isClosed_fiberDirectIntegral`,
  `ContinuousLinearMap.instCompleteSpaceFiberDirectIntegral`,
  `ContinuousLinearMap.mem_fiberDirectIntegral_iff`,
  `ContinuousLinearMap.isReducing_fiberDirectIntegral_strongDecomposableOp`,
  `ContinuousLinearMap.fiberDecomposableOp`, `ContinuousLinearMap.fiberDecomposableOp_def`,
  `ContinuousLinearMap.coe_fiberDecomposableOp_apply`, `ContinuousLinearMap.fiberDiagonalisableOp`,
  `ContinuousLinearMap.fiberDiagonalisableOp_def`,
  `ContinuousLinearMap.coe_fiberDiagonalisableOp_apply`,
  `ContinuousLinearMap.norm_fiberDecomposableOp`,
  `ContinuousLinearMap.numericalRadius_fiberDecomposableOp`,
  `ContinuousLinearMap.adjoint_fiberDecomposableOp`, `ContinuousLinearMap.fiberDecomposableOp_pow`,
  `ContinuousLinearMap.isStarNormal_fiberDecomposableOp_iff`,
  `IsCompletelyNormaloid.ae_isNormaloid_compress_fiberDecomposableOp`,
  `IsCompletelyNormaloid.ae_isNormaloid_fiberDecomposableOp`,
  `IsCompletelyNormaloid.isStarNormal_fiberDecomposableOp_of_pow_eq_fiberDiagonalisableOp`.
- Variable-dimension witness: `ContinuousLinearMap.varProjField`,
  `ContinuousLinearMap.isProjField_varProjField`,
  `ContinuousLinearMap.finrank_fiberSpace_varProjField_false`,
  `ContinuousLinearMap.finrank_fiberSpace_varProjField_true`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal NNReal

namespace ContinuousLinearMap

/-! ### Private Idempotent Range Helper -/

private lemma isClosed_range_of_isIdempotent_aux {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {P : H →L[ℂ] H} (hP : P * P = P) :
    IsClosed (LinearMap.range (P : H →ₗ[ℂ] H) : Set H) := by
  have hEq : LinearMap.range (P : H →ₗ[ℂ] H) =
      LinearMap.ker (((1 : H →L[ℂ] H) - P : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
    ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker, coe_coe, sub_apply, one_def,
      id_apply, sub_eq_zero]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (congrArg (fun L : H →L[ℂ] H ↦ L x) hP).symm, fun hy ↦ ⟨y, hy.symm⟩⟩
  rw [hEq]; exact ((1 : H →L[ℂ] H) - P).isClosed_ker

/-! ### Fiber Subspaces and Pointwise Compression Identities -/

section FiberSpaceDefs

variable {Λ H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The fiber subspace `H_ω = range (P ω)` associated to a projection field `P` at `ω`. -/
def fiberSpace (P : Λ → H →L[ℂ] H) (ω : Λ) : Submodule ℂ H := LinearMap.range (P ω : H →ₗ[ℂ] H)

/-- Definitional unfolding of `fiberSpace` as the range of `P ω`. -/
lemma fiberSpace_def (P : Λ → H →L[ℂ] H) (ω : Λ) :
    fiberSpace P ω = LinearMap.range (P ω : H →ₗ[ℂ] H) := rfl

/-- The fiber subspace `fiberSpace P ω` is closed whenever `P ω` is idempotent. -/
theorem isClosed_fiberSpace {P : Λ → H →L[ℂ] H} {ω : Λ} (hPω : P ω * P ω = P ω) :
    IsClosed (fiberSpace P ω : Set H) := isClosed_range_of_isIdempotent_aux hPω

/-- The restriction of `T₀` to `LinearMap.range P₀` when `P₀ * T₀ = T₀ * P₀`. -/
noncomputable def fiberOp (P₀ T₀ : H →L[ℂ] H) (hcomm : P₀ * T₀ = T₀ * P₀) :
    LinearMap.range (P₀ : H →ₗ[ℂ] H) →L[ℂ] LinearMap.range (P₀ : H →ₗ[ℂ] H) :=
  T₀.restrict fun _ ⟨u, hu⟩ ↦ ⟨T₀ u, by rw [← hu]; exact congrArg (fun A : H →L[ℂ] H ↦ A u) hcomm⟩

/-- Evaluating `fiberOp` agrees with `T₀` on the ambient Hilbert space. -/
@[simp] lemma coe_fiberOp_apply (P₀ T₀ : H →L[ℂ] H) (hcomm : P₀ * T₀ = T₀ * P₀)
    (x : LinearMap.range (P₀ : H →ₗ[ℂ] H)) : (fiberOp P₀ T₀ hcomm x : H) = T₀ x := rfl

private lemma proj_apply_eq_self_of_mem_range {P₀ : H →L[ℂ] H} (hP₀ : P₀ * P₀ = P₀)
    (x : LinearMap.range (P₀ : H →ₗ[ℂ] H)) : P₀ (x : H) = (x : H) := by
  obtain ⟨u, hu⟩ := x.2; rw [← hu]; exact congrArg (fun A : H →L[ℂ] H ↦ A u) hP₀

private lemma compress_apply_eq_of_mem_range {P₀ T₀ : H →L[ℂ] H} (hP₀ : P₀ * P₀ = P₀)
    (hcomm : P₀ * T₀ = T₀ * P₀) (x : LinearMap.range (P₀ : H →ₗ[ℂ] H)) :
    (P₀ * T₀ * P₀) (x : H) = T₀ (x : H) := by
  change P₀ (T₀ (P₀ (x : H))) = T₀ (x : H)
  rw [proj_apply_eq_self_of_mem_range hP₀ x, ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp,
    proj_apply_eq_self_of_mem_range hP₀ x]

end FiberSpaceDefs

section PointwiseFiberOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma norm_proj_apply_le {P₀ : H →L[ℂ] H} (hP₀ : P₀ * P₀ = P₀ ∧ P₀.adjoint = P₀) (x : H) :
    ‖P₀ x‖ ≤ ‖x‖ := by
  have horth : ⟪P₀ x, x - P₀ x⟫_ℂ = 0 := by
    rw [← adjoint_inner_right, hP₀.2, map_sub]
    change ⟪x, P₀ x - (P₀ * P₀) x⟫_ℂ = 0; rw [hP₀.1, sub_self, inner_zero_right]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P₀ x) (x - P₀ x) horth
  rw [add_sub_cancel] at hpyth
  nlinarith [norm_nonneg (P₀ x), norm_nonneg x, norm_nonneg (x - P₀ x)]

/-- If `P₀` is an orthogonal projection commuting with `T₀`, `LinearMap.range P₀` reduces `T₀`. -/
theorem isReducing_range_of_isProj_commute {P₀ T₀ : H →L[ℂ] H}
    (hP₀ : P₀ * P₀ = P₀ ∧ P₀.adjoint = P₀) (hcomm : P₀ * T₀ = T₀ * P₀) :
    (LinearMap.range (P₀ : H →ₗ[ℂ] H)).IsReducing (T₀ : Module.End ℂ H) := by
  have : CompleteSpace (LinearMap.range (P₀ : H →ₗ[ℂ] H)) :=
    (isClosed_range_of_isIdempotent_aux hP₀.1).completeSpace_coe
  have hcomm_adj : P₀ * T₀.adjoint = T₀.adjoint * P₀ := by
    have h2 : star (P₀ * T₀) = star (T₀ * P₀) := congrArg star hcomm
    simp only [star_mul, star_eq_adjoint, hP₀.2] at h2; exact h2.symm
  rw [isReducing_iff_mem_invtSubmodule_adjoint]
  refine ⟨(Module.End.mem_invtSubmodule _).mpr fun _ ⟨u, hu⟩ ↦
      ⟨T₀ u, by rw [← hu]; exact congrArg (fun A : H →L[ℂ] H ↦ A u) hcomm⟩,
    (Module.End.mem_invtSubmodule _).mpr fun _ ⟨u, hu⟩ ↦
      ⟨T₀.adjoint u, by rw [← hu]; exact congrArg (fun A : H →L[ℂ] H ↦ A u) hcomm_adj⟩⟩

private lemma compress_apply_eq_fiberOp {P₀ T₀ : H →L[ℂ] H}
    (hP₀ : P₀ * P₀ = P₀ ∧ P₀.adjoint = P₀) (hcomm : P₀ * T₀ = T₀ * P₀) (x : H) :
    (P₀ * T₀ * P₀) x = (fiberOp P₀ T₀ hcomm ⟨P₀ x, ⟨x, rfl⟩⟩ : H) := by
  change ((P₀ * T₀) * P₀) x = (T₀ * P₀) x; rw [hcomm, mul_assoc, hP₀.1]

/-- The operator norm of `fiberOp P₀ T₀ hcomm` equals the norm of the ambient compression
`P₀ * T₀ * P₀`. -/
theorem norm_fiberOp_eq_norm_compress {P₀ T₀ : H →L[ℂ] H}
    (hP₀ : P₀ * P₀ = P₀ ∧ P₀.adjoint = P₀) (hcomm : P₀ * T₀ = T₀ * P₀) :
    ‖fiberOp P₀ T₀ hcomm‖ = ‖P₀ * T₀ * P₀‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
    (opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_)
  · rw [← Submodule.norm_coe, coe_fiberOp_apply, ← compress_apply_eq_of_mem_range hP₀.1 hcomm x]
    exact (P₀ * T₀ * P₀).le_opNorm (x : H)
  · rw [compress_apply_eq_fiberOp hP₀ hcomm x]
    exact ((fiberOp P₀ T₀ hcomm).le_opNorm ⟨P₀ x, ⟨x, rfl⟩⟩).trans
      (mul_le_mul_of_nonneg_left (norm_proj_apply_le hP₀ x) (norm_nonneg _))

/-- The numerical radius of `fiberOp P₀ T₀ hcomm` equals the numerical radius of the ambient
compression `P₀ * T₀ * P₀`. -/
theorem numericalRadius_fiberOp_eq_compress {P₀ T₀ : H →L[ℂ] H}
    (hP₀ : P₀ * P₀ = P₀ ∧ P₀.adjoint = P₀) (hcomm : P₀ * T₀ = T₀ * P₀) :
    (fiberOp P₀ T₀ hcomm).numericalRadius = (P₀ * T₀ * P₀).numericalRadius := by
  refine le_antisymm ?_ ?_
  · rw [numericalRadius_le_iff (P₀ * T₀ * P₀).numericalRadius_nonneg]; intro x hx
    rw [Submodule.coe_inner, coe_fiberOp_apply, ← compress_apply_eq_of_mem_range hP₀.1 hcomm x]
    simpa [Submodule.norm_coe, hx] using
      (P₀ * T₀ * P₀).norm_inner_apply_self_le_numericalRadius (x : H)
  · rw [numericalRadius_le_iff (fiberOp P₀ T₀ hcomm).numericalRadius_nonneg]; intro x hx
    set y : LinearMap.range (P₀ : H →ₗ[ℂ] H) := ⟨P₀ x, ⟨x, rfl⟩⟩
    have hEq : ⟪x, (P₀ * T₀ * P₀) x⟫_ℂ = ⟪y, fiberOp P₀ T₀ hcomm y⟫_ℂ := by
      change ⟪x, P₀ (T₀ (P₀ x))⟫_ℂ = ⟪P₀ x, T₀ (P₀ x)⟫_ℂ; rw [← adjoint_inner_left, hP₀.2]
    rw [hEq]
    have hy_le : ‖y‖ ^ 2 ≤ 1 := by
      have h1 : ‖y‖ ≤ 1 := (norm_proj_apply_le hP₀ x).trans_eq hx; nlinarith [norm_nonneg y]
    exact ((fiberOp P₀ T₀ hcomm).norm_inner_apply_self_le_numericalRadius y).trans
      (mul_le_of_le_one_right (fiberOp P₀ T₀ hcomm).numericalRadius_nonneg hy_le)

/-- `fiberOp P₀ T₀ hcomm` is normaloid if and only if the ambient compression `P₀ * T₀ * P₀` is
normaloid. -/
theorem isNormaloid_fiberOp_iff_compress {P₀ T₀ : H →L[ℂ] H}
    (hP₀ : P₀ * P₀ = P₀ ∧ P₀.adjoint = P₀) (hcomm : P₀ * T₀ = T₀ * P₀) :
    (fiberOp P₀ T₀ hcomm).IsNormaloid ↔ (P₀ * T₀ * P₀).IsNormaloid := by
  have : CompleteSpace (LinearMap.range (P₀ : H →ₗ[ℂ] H)) :=
    (isClosed_range_of_isIdempotent_aux hP₀.1).completeSpace_coe
  rw [isNormaloid_iff_numericalRadius_eq_norm, isNormaloid_iff_numericalRadius_eq_norm,
    numericalRadius_fiberOp_eq_compress hP₀ hcomm, norm_fiberOp_eq_norm_compress hP₀ hcomm]

/-- `fiberOp P₀ T₀ hcomm` is normal if and only if the ambient compression `P₀ * T₀ * P₀` is
normal. -/
theorem isStarNormal_fiberOp_iff_compress {P₀ T₀ : H →L[ℂ] H}
    (hP₀ : P₀ * P₀ = P₀ ∧ P₀.adjoint = P₀) (hcomm : P₀ * T₀ = T₀ * P₀)
    [CompleteSpace (LinearMap.range (P₀ : H →ₗ[ℂ] H))] :
    IsStarNormal (fiberOp P₀ T₀ hcomm) ↔ IsStarNormal (P₀ * T₀ * P₀) := by
  have hcomm_c : P₀ * (P₀ * T₀ * P₀) = (P₀ * T₀ * P₀) * P₀ := by
    simp only [mul_assoc, hP₀.1]; rw [← mul_assoc P₀ P₀, hP₀.1]
  have hred := isReducing_range_of_isProj_commute hP₀ hcomm_c
  rw [isStarNormal_iff_restrict_of_isReducing hred]
  have hM : (P₀ * T₀ * P₀).restrict hred.mapsTo = fiberOp P₀ T₀ hcomm :=
    ContinuousLinearMap.ext fun x ↦ Subtype.ext (compress_apply_eq_of_mem_range hP₀.1 hcomm x)
  have hMo : (P₀ * T₀ * P₀).restrict hred.orthogonal_mapsTo = 0 :=
    ContinuousLinearMap.ext fun x ↦ Subtype.ext <| by
      have hPx : P₀ (x : H) = 0 := inner_self_eq_zero (𝕜 := ℂ).mp <| by
        nth_rw 1 [← hP₀.2]
        rw [adjoint_inner_left, show P₀ (P₀ (x : H)) = (P₀ * P₀) (x : H) from rfl, hP₀.1,
          ← inner_conj_symm, x.2 (P₀ (x : H)) ⟨x.1, rfl⟩, map_zero]
      change P₀ (T₀ (P₀ (x : H))) = 0; simp [hPx]
  rw [hM, hMo]; exact ⟨fun h ↦ ⟨h, inferInstance⟩, fun h ↦ h.1⟩

end PointwiseFiberOp

/-! ### Variable-Fiber Direct Integrals and Decomposable Operators -/

section VariableFiberOperators

variable {Λ H : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (μ) in
/-- A *measurable field of orthogonal projections*: strongly measurable, essentially bounded, and
almost everywhere idempotent and self-adjoint. -/
def IsProjField (P : Λ → H →L[ℂ] H) : Prop :=
  IsStronglyMeasurableOpField μ P ∧ ∀ᵐ ω ∂μ, P ω * P ω = P ω ∧ (P ω).adjoint = P ω

/-- Definitional characterization of `IsProjField`. -/
@[simp, grind =] theorem isProjField_iff (P : Λ → H →L[ℂ] H) :
    IsProjField μ P ↔
      IsStronglyMeasurableOpField μ P ∧ ∀ᵐ ω ∂μ, P ω * P ω = P ω ∧ (P ω).adjoint = P ω := Iff.rfl

/-- Restricting the base measure preserves `IsProjField`. -/
theorem IsProjField.restrict {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) (E : Set Λ) :
    IsProjField (μ.restrict E) P := ⟨hP.1.restrict E, ae_restrict_of_ae hP.2⟩

private lemma strongDecomposableOp_proj_idem {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) :
    strongDecomposableOp μ P hP.1 * strongDecomposableOp μ P hP.1 =
      strongDecomposableOp μ P hP.1 := by
  rw [strongDecomposableOp_mul]; exact strongDecomposableOp_congr_ae _ _ (hP.2.mono fun _ h ↦ h.1)

private lemma strongDecomposableOp_proj_adjoint {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) :
    (strongDecomposableOp μ P hP.1).adjoint = strongDecomposableOp μ P hP.1 := by
  symm; rw [eq_adjoint_iff]; intro f g; rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [strongDecomposableOp_apply_ae P hP.1 f,
    strongDecomposableOp_apply_ae P hP.1 g, hP.2] with ω h1 h2 hω
  rw [h1, h2, ← adjoint_inner_left, hω.2]

variable (μ) in
/-- The variable-fiber direct integral $\int_\Lambda^\oplus H_\omega \, d\mu$, modeled canonically
as the range of the orthogonal projection `strongDecomposableOp μ P hP.1`. -/
noncomputable abbrev FiberDirectIntegral {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) :
    Submodule ℂ (DirectIntegral μ H) :=
  LinearMap.range (strongDecomposableOp μ P hP.1 : DirectIntegral μ H →ₗ[ℂ] DirectIntegral μ H)

/-- The variable-fiber direct integral is a closed subspace of `DirectIntegral μ H`. -/
theorem isClosed_fiberDirectIntegral {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) :
    IsClosed (FiberDirectIntegral μ hP : Set (DirectIntegral μ H)) :=
  isClosed_range_of_isIdempotent_aux (strongDecomposableOp_proj_idem hP)

/-- Completeness of the variable-fiber direct integral Hilbert subspace. -/
instance instCompleteSpaceFiberDirectIntegral {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) :
    CompleteSpace (FiberDirectIntegral μ hP) := (isClosed_fiberDirectIntegral hP).completeSpace_coe

/-- A section `f` lies in `FiberDirectIntegral μ hP` iff `P ω (f ω) = f ω` a.e. -/
theorem mem_fiberDirectIntegral_iff {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    {f : DirectIntegral μ H} : f ∈ FiberDirectIntegral μ hP ↔ ∀ᵐ ω ∂μ, P ω (f ω) = f ω := by
  have hrange : f ∈ FiberDirectIntegral μ hP ↔ strongDecomposableOp μ P hP.1 f = f :=
    ⟨fun ⟨g, hg⟩ ↦ hg ▸ congrArg (fun A : DirectIntegral μ H →L[ℂ] DirectIntegral μ H ↦ A g)
      (strongDecomposableOp_proj_idem hP), fun h ↦ ⟨f, h⟩⟩
  rw [hrange]; refine ⟨fun h ↦ ?_, fun h ↦ Lp.ext ?_⟩
  · filter_upwards [strongDecomposableOp_apply_ae P hP.1 f] with ω hω; rw [← hω, h]
  · filter_upwards [strongDecomposableOp_apply_ae P hP.1 f, h] with ω hω hPω; rw [hω, hPω]

/-- Any strongly measurable decomposable operator whose field commutes with `P` a.e. is reduced by
`FiberDirectIntegral μ hP`. -/
theorem isReducing_fiberDirectIntegral_strongDecomposableOp {P : Λ → H →L[ℂ] H}
    (hP : IsProjField μ P) (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T)
    (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) :
    (FiberDirectIntegral μ hP).IsReducing
      (strongDecomposableOp μ T hT : Module.End ℂ (DirectIntegral μ H)) :=
  isReducing_range_of_isProj_commute
    ⟨strongDecomposableOp_proj_idem hP, strongDecomposableOp_proj_adjoint hP⟩
    (strongDecomposableOp_comm_of_ae hP.1 hT hcomm)

variable (μ) in
/-- A decomposable operator on `FiberDirectIntegral μ hP`. -/
noncomputable def fiberDecomposableOp {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T)
    (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) :
    FiberDirectIntegral μ hP →L[ℂ] FiberDirectIntegral μ hP :=
  fiberOp (strongDecomposableOp μ P hP.1) (strongDecomposableOp μ T hT)
    (strongDecomposableOp_comm_of_ae hP.1 hT hcomm)

/-- Definitional unfolding of `fiberDecomposableOp` as a fiber restriction of
`strongDecomposableOp`. -/
theorem fiberDecomposableOp_def {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T)
    (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) :
    fiberDecomposableOp μ hP T hT hcomm =
      fiberOp (strongDecomposableOp μ P hP.1) (strongDecomposableOp μ T hT)
        (strongDecomposableOp_comm_of_ae hP.1 hT hcomm) := rfl

/-- Evaluating `fiberDecomposableOp` agrees with `strongDecomposableOp` in the ambient direct
integral. -/
@[simp] theorem coe_fiberDecomposableOp_apply {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T)
    (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) (f : FiberDirectIntegral μ hP) :
    (fiberDecomposableOp μ hP T hT hcomm f : DirectIntegral μ H) =
      strongDecomposableOp μ T hT f := rfl

variable (μ) in
/-- A diagonalisable operator on `FiberDirectIntegral μ hP`. -/
noncomputable def fiberDiagonalisableOp {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ) :
    FiberDirectIntegral μ hP →L[ℂ] FiberDirectIntegral μ hP :=
  fiberDecomposableOp μ hP (fun ω ↦ φ ω • (1 : H →L[ℂ] H))
    (isStronglyMeasurableOpField_diagonal hφ) (.of_forall fun _ ↦ by simp)

/-- Definitional unfolding of `fiberDiagonalisableOp` as a scalar-field `fiberDecomposableOp`. -/
theorem fiberDiagonalisableOp_def {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ) :
    fiberDiagonalisableOp μ hP φ hφ =
      fiberDecomposableOp μ hP (fun ω ↦ φ ω • (1 : H →L[ℂ] H))
        (isStronglyMeasurableOpField_diagonal hφ) (.of_forall fun _ ↦ by simp) := rfl

/-- Evaluating `fiberDiagonalisableOp` agrees with `diagonalisableOp` in the ambient direct
integral. -/
@[simp] theorem coe_fiberDiagonalisableOp_apply {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    (φ : Λ → ℂ) (hφ : MemLp φ ⊤ μ) (f : FiberDirectIntegral μ hP) :
    (fiberDiagonalisableOp μ hP φ hφ f : DirectIntegral μ H) =
      diagonalisableOp μ φ hφ f := by
  change strongDecomposableOp μ (fun ω ↦ φ ω • (1 : H →L[ℂ] H))
    (isStronglyMeasurableOpField_diagonal hφ) f.1 = _
  rw [strongDecomposableOp_diagonal_eq_diagonalisableOp]

private lemma strongDecomposableOp_compress_eq {P T : Λ → H →L[ℂ] H}
    (hP : IsProjField μ P) (hT : IsStronglyMeasurableOpField μ T) :
    strongDecomposableOp μ P hP.1 * strongDecomposableOp μ T hT * strongDecomposableOp μ P hP.1 =
      strongDecomposableOp μ (fun ω ↦ P ω * T ω * P ω) ((hP.1.mul hT).mul hP.1) := by
  rw [strongDecomposableOp_mul, strongDecomposableOp_mul]

/-- The operator norm of `fiberDecomposableOp` equals the essential supremum of the compressed
fiber operator norms `‖P ω * T ω * P ω‖`. -/
theorem norm_fiberDecomposableOp [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) :
    ‖fiberDecomposableOp μ hP T hT hcomm‖ =
      (eLpNorm (fun ω ↦ ‖P ω * T ω * P ω‖) ⊤ μ).toReal := by
  rw [fiberDecomposableOp_def, norm_fiberOp_eq_norm_compress
      ⟨strongDecomposableOp_proj_idem hP, strongDecomposableOp_proj_adjoint hP⟩,
    strongDecomposableOp_compress_eq hP hT, norm_strongDecomposableOp]

/-- **Variable-fiber Cho numerical radius theorem**. -/
theorem numericalRadius_fiberDecomposableOp [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) :
    (fiberDecomposableOp μ hP T hT hcomm).numericalRadius =
      (eLpNorm (fun ω ↦ (P ω * T ω * P ω).numericalRadius) ⊤ μ).toReal := by
  rw [fiberDecomposableOp_def, numericalRadius_fiberOp_eq_compress
      ⟨strongDecomposableOp_proj_idem hP, strongDecomposableOp_proj_adjoint hP⟩,
    strongDecomposableOp_compress_eq hP hT, numericalRadius_strongDecomposableOp]

/-- The adjoint of `fiberDecomposableOp` is the variable-fiber decomposable operator of the
pointwise adjoint field. -/
theorem adjoint_fiberDecomposableOp [TopologicalSpace.SeparableSpace H] {P : Λ → H →L[ℂ] H}
    (hP : IsProjField μ P) (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T)
    (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) :
    (fiberDecomposableOp μ hP T hT hcomm).adjoint =
      fiberDecomposableOp μ hP (fun ω ↦ (T ω).adjoint) hT.adjoint (by
        filter_upwards [hP.2, hcomm] with ω hPω hω
        have h2 : star (P ω * T ω) = star (T ω * P ω) := congrArg star hω
        simp only [star_mul, star_eq_adjoint, hPω.2] at h2; exact h2.symm) := by
  have hred := isReducing_fiberDirectIntegral_strongDecomposableOp hP T hT hcomm
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  have hadj := adjoint_restrict (A := strongDecomposableOp μ T hT) (U := FiberDirectIntegral μ hP)
    hred.mapsTo fun _ hf ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hred).2 hf
  change (((strongDecomposableOp μ T hT).restrict hred.mapsTo).adjoint f : DirectIntegral μ H) =
    strongDecomposableOp μ (fun ω ↦ (T ω).adjoint) hT.adjoint f.1
  rw [hadj, coe_restrict_apply, adjoint_strongDecomposableOp]

/-- Natural-number powers of `fiberDecomposableOp` correspond to pointwise powers of the field. -/
theorem fiberDecomposableOp_pow {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P)
    (T : Λ → H →L[ℂ] H) (hT : IsStronglyMeasurableOpField μ T)
    (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) (n : ℕ) :
    (fiberDecomposableOp μ hP T hT hcomm) ^ n =
      fiberDecomposableOp μ hP (fun ω ↦ (T ω) ^ n) (hT.pow n) (by
        filter_upwards [hcomm] with ω hω; exact ((Commute.symm hω).pow_left n).symm) := by
  refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
  have hred := isReducing_fiberDirectIntegral_strongDecomposableOp hP T hT hcomm
  have h1 := congrArg (fun L : FiberDirectIntegral μ hP →L[ℂ] FiberDirectIntegral μ hP ↦
    (L f : DirectIntegral μ H)) (ContinuousLinearMap.restrict_pow hred.mapsTo n)
  change ((((strongDecomposableOp μ T hT).restrict hred.mapsTo) ^ n) f : DirectIntegral μ H) =
    strongDecomposableOp μ (fun ω ↦ (T ω) ^ n) (hT.pow n) f.1
  rw [← h1, coe_restrict_apply, strongDecomposableOp_pow]

/-- A variable-fiber decomposable operator is normal if and only if almost every compressed fiber
operator `P ω * T ω * P ω` is normal. -/
theorem isStarNormal_fiberDecomposableOp_iff [TopologicalSpace.SeparableSpace H] [SigmaFinite μ]
    {P : Λ → H →L[ℂ] H} (hP : IsProjField μ P) (T : Λ → H →L[ℂ] H)
    (hT : IsStronglyMeasurableOpField μ T) (hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω) :
    IsStarNormal (fiberDecomposableOp μ hP T hT hcomm) ↔
      ∀ᵐ ω ∂μ, IsStarNormal (P ω * T ω * P ω) := by
  rw [fiberDecomposableOp_def, isStarNormal_fiberOp_iff_compress
      ⟨strongDecomposableOp_proj_idem hP, strongDecomposableOp_proj_adjoint hP⟩,
    strongDecomposableOp_compress_eq hP hT, isStarNormal_strongDecomposableOp_iff]

/-- If a variable-fiber decomposable operator is completely normaloid, then almost every compressed
fiber operator `P ω * T ω * P ω` is normaloid. -/
theorem IsCompletelyNormaloid.ae_isNormaloid_compress_fiberDecomposableOp
    [TopologicalSpace.SeparableSpace H] [SigmaFinite μ] {P : Λ → H →L[ℂ] H}
    (hP : IsProjField μ P) {T : Λ → H →L[ℂ] H} {hT : IsStronglyMeasurableOpField μ T}
    {hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω}
    (hCN : (fiberDecomposableOp μ hP T hT hcomm).IsCompletelyNormaloid) :
    ∀ᵐ ω ∂μ, (P ω * T ω * P ω).IsNormaloid := by
  set Q := strongDecomposableOp μ P hP.1; set A := strongDecomposableOp μ T hT
  have : CompleteSpace (LinearMap.range (Q : DirectIntegral μ H →ₗ[ℂ] DirectIntegral μ H)) :=
    instCompleteSpaceFiberDirectIntegral hP
  have hQ : Q * Q = Q ∧ Q.adjoint = Q :=
    ⟨strongDecomposableOp_proj_idem hP, strongDecomposableOp_proj_adjoint hP⟩
  have hQA : Q * A = A * Q := strongDecomposableOp_comm_of_ae hP.1 hT hcomm
  set F := fiberDecomposableOp μ hP T hT hcomm
  refine (ae_numericalRadius_eq_norm_of_restrict_essSup_eq ((hP.1.mul hT).mul hP.1)
    fun E hE ↦ ?_).mono fun _ hω ↦ (isNormaloid_iff_numericalRadius_eq_norm _).mpr hω
  set R := decomposableIndicatorProj μ (H := H) hE
  have hR : R * R = R ∧ R.adjoint = R :=
    ⟨isIdempotentElem_decomposableIndicatorProj hE,
      (isSelfAdjoint_decomposableIndicatorProj hE).star_eq⟩
  have hQR : Q * R = R * Q :=
    (commute_decomposableIndicatorProj_strongDecomposableOp hE P hP.1).eq.symm
  have hAR : A * R = R * A :=
    (commute_decomposableIndicatorProj_strongDecomposableOp hE T hT).eq.symm
  set Rf : FiberDirectIntegral μ hP →L[ℂ] FiberDirectIntegral μ hP := fiberOp Q R hQR
  have hRf_adj : Rf.adjoint = Rf := by
    have hredR := isReducing_range_of_isProj_commute hQ hQR
    refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_
    have hadj := adjoint_restrict (A := R) hredR.mapsTo
      fun _ hf ↦ (isReducing_iff_mem_invtSubmodule_adjoint.mp hredR).2 hf
    change ((R.restrict hredR.mapsTo).adjoint f : DirectIntegral μ H) = R f.1
    rw [hadj, coe_restrict_apply, hR.2]
  have hRf : Rf * Rf = Rf ∧ Rf.adjoint = Rf :=
    ⟨ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
      change R (R f.1) = R f.1; rw [← mul_apply_eq_comp, hR.1], hRf_adj⟩
  have hRfF : Rf * F = F * Rf := ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
    change R (A f.1) = A (R f.1); rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, hAR]
  have hredM := isReducing_range_of_isProj_commute hRf hRfF
  have hM_cl := isClosed_range_of_isIdempotent_aux hRf.1
  have : CompleteSpace (LinearMap.range (Rf : FiberDirectIntegral μ hP →ₗ[ℂ]
      FiberDirectIntegral μ hP)) := hM_cl.completeSpace_coe
  have hnorm_eq : (Rf * F * Rf).numericalRadius = ‖Rf * F * Rf‖ := by
    rw [← numericalRadius_fiberOp_eq_compress hRf hRfF, ← norm_fiberOp_eq_norm_compress hRf hRfF]
    exact (isNormaloid_iff_numericalRadius_eq_norm _).mp (hCN _ hM_cl hredM)
  have hQRARQ : Q * (R * A * R) = (R * A * R) * Q := by
    simp only [mul_assoc]
    rw [← mul_assoc Q R, hQR, mul_assoc, ← mul_assoc Q A, hQA, mul_assoc, hQR]
  have hRfFRf_eq : Rf * F * Rf = fiberOp Q (R * A * R) hQRARQ :=
    ContinuousLinearMap.ext fun _ ↦ Subtype.ext rfl
  have hcomp_eq : Q * (R * A * R) * Q = R * (Q * A * Q) * R := by
    simp only [mul_assoc]; rw [← mul_assoc Q R, hQR, mul_assoc]
  have hR_QAQ : R * (Q * A * Q) = (Q * A * Q) * R := by
    simp only [mul_assoc]
    rw [← mul_assoc R Q, ← hQR, mul_assoc, ← mul_assoc R A, ← hAR, mul_assoc, ← hQR]
  have hrange_R : LinearMap.range (R : DirectIntegral μ H →ₗ[ℂ] DirectIntegral μ H) =
      decomposableSubspace μ hE := by
    ext f; rw [mem_decomposableSubspace_iff]
    exact ⟨fun ⟨g, hg⟩ ↦ hg ▸ congrArg (fun L : DirectIntegral μ H →L[ℂ] DirectIntegral μ H ↦ L g)
      hR.1, fun hf ↦ ⟨f, hf⟩⟩
  let eR : LinearMap.range (R : DirectIntegral μ H →ₗ[ℂ] DirectIntegral μ H) ≃ₗᵢ[ℂ]
      decomposableSubspace μ (H := H) hE :=
    { toFun := fun f ↦ ⟨f.1, hrange_R ▸ f.2⟩, invFun := fun f ↦ ⟨f.1, hrange_R.symm ▸ f.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  have hconj : fiberOp R (Q * A * Q) hR_QAQ =
      (eR.symm : decomposableSubspace μ (H := H) hE →L[ℂ]
        LinearMap.range (R : DirectIntegral μ H →ₗ[ℂ] DirectIntegral μ H)) ∘L
        strongDecomposableOpRestrict μ hE (fun ω ↦ P ω * T ω * P ω) ((hP.1.mul hT).mul hP.1) ∘L
        (eR : LinearMap.range (R : DirectIntegral μ H →ₗ[ℂ] DirectIntegral μ H) →L[ℂ]
          decomposableSubspace μ (H := H) hE) :=
    ContinuousLinearMap.ext fun f ↦ Subtype.ext <| by
      change (Q * A * Q) f.1 = _; rw [strongDecomposableOp_compress_eq hP hT]; rfl
  rw [hRfFRf_eq, numericalRadius_fiberOp_eq_compress hQ hQRARQ,
    norm_fiberOp_eq_norm_compress hQ hQRARQ, hcomp_eq,
    ← numericalRadius_fiberOp_eq_compress hR hR_QAQ, ← norm_fiberOp_eq_norm_compress hR hR_QAQ,
    hconj, numericalRadius_linearIsometryEquiv_conj, norm_linearIsometryEquiv_conj,
    numericalRadius_strongDecomposableOpRestrict, norm_strongDecomposableOpRestrict] at hnorm_eq
  exact hnorm_eq

/-- If a variable-fiber decomposable operator is completely normaloid, then almost every fiber
restriction `fiberOp (P ω) (T ω) _` is normaloid. -/
theorem IsCompletelyNormaloid.ae_isNormaloid_fiberDecomposableOp
    [TopologicalSpace.SeparableSpace H] [SigmaFinite μ] {P : Λ → H →L[ℂ] H}
    (hP : IsProjField μ P) {T : Λ → H →L[ℂ] H} {hT : IsStronglyMeasurableOpField μ T}
    {hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω}
    (hCN : (fiberDecomposableOp μ hP T hT hcomm).IsCompletelyNormaloid) :
    ∀ᵐ ω ∂μ, (P ω * P ω = P ω ∧ (P ω).adjoint = P ω) →
      ∀ (hcommω : P ω * T ω = T ω * P ω), (fiberOp (P ω) (T ω) hcommω).IsNormaloid := by
  filter_upwards [hCN.ae_isNormaloid_compress_fiberDecomposableOp hP] with ω hω hPω hcommω
  exact (isNormaloid_fiberOp_iff_compress hPω hcommω).mpr hω

/-- If a completely normaloid variable-fiber decomposable operator has a diagonalisable `n`-th power
(`n ≥ 1`), then it is normal. -/
theorem IsCompletelyNormaloid.isStarNormal_fiberDecomposableOp_of_pow_eq_fiberDiagonalisableOp
    [TopologicalSpace.SeparableSpace H] [SigmaFinite μ] {P : Λ → H →L[ℂ] H}
    (hP : IsProjField μ P) {T : Λ → H →L[ℂ] H} {hT : IsStronglyMeasurableOpField μ T}
    {hcomm : ∀ᵐ ω ∂μ, P ω * T ω = T ω * P ω} {φ : Λ → ℂ} {hφ : MemLp φ ⊤ μ}
    (hCN : (fiberDecomposableOp μ hP T hT hcomm).IsCompletelyNormaloid) {n : ℕ} (hn : 1 ≤ n)
    (hpow : (fiberDecomposableOp μ hP T hT hcomm) ^ n = fiberDiagonalisableOp μ hP φ hφ) :
    IsStarNormal (fiberDecomposableOp μ hP T hT hcomm) := by
  rw [isStarNormal_fiberDecomposableOp_iff hP T hT hcomm]
  rw [fiberDecomposableOp_pow, fiberDiagonalisableOp_def] at hpow
  have hQ : strongDecomposableOp μ P hP.1 * strongDecomposableOp μ P hP.1 =
      strongDecomposableOp μ P hP.1 ∧
      (strongDecomposableOp μ P hP.1).adjoint = strongDecomposableOp μ P hP.1 :=
    ⟨strongDecomposableOp_proj_idem hP, strongDecomposableOp_proj_adjoint hP⟩
  have hcomp_eq : strongDecomposableOp μ (fun ω ↦ P ω * (T ω) ^ n * P ω)
      ((hP.1.mul (hT.pow n)).mul hP.1) =
      strongDecomposableOp μ (fun ω ↦ P ω * (φ ω • (1 : H →L[ℂ] H)) * P ω)
        ((hP.1.mul (isStronglyMeasurableOpField_diagonal hφ)).mul hP.1) := by
    rw [← strongDecomposableOp_compress_eq hP (hT.pow n),
      ← strongDecomposableOp_compress_eq hP (isStronglyMeasurableOpField_diagonal hφ)]
    refine ContinuousLinearMap.ext fun f ↦ ?_
    have hc1 := strongDecomposableOp_comm_of_ae hP.1 (hT.pow n)
      (hcomm.mono fun _ hω ↦ ((Commute.symm hω).pow_left n).symm)
    have hc2 := strongDecomposableOp_comm_of_ae hP.1 (isStronglyMeasurableOpField_diagonal hφ)
      (.of_forall fun _ ↦ by simp)
    rw [compress_apply_eq_fiberOp hQ hc1, compress_apply_eq_fiberOp hQ hc2]
    exact congrArg (fun L : FiberDirectIntegral μ hP →L[ℂ] FiberDirectIntegral μ hP ↦
      (L ⟨strongDecomposableOp μ P hP.1 f, ⟨f, rfl⟩⟩ : DirectIntegral μ H)) hpow
  rw [strongDecomposableOp_eq_iff] at hcomp_eq
  filter_upwards [hP.2, hcomm, hCN.ae_isNormaloid_fiberDecomposableOp hP, hcomp_eq] with
    ω hPω hcommω hNω hpowω
  have : CompleteSpace (LinearMap.range (P ω : H →ₗ[ℂ] H)) :=
    (isClosed_fiberSpace hPω.1).completeSpace_coe
  have hfib_pow : (fiberOp (P ω) (T ω) hcommω) ^ n =
      φ ω • (1 : LinearMap.range (P ω : H →ₗ[ℂ] H) →L[ℂ] LinearMap.range (P ω : H →ₗ[ℂ] H)) := by
    refine ContinuousLinearMap.ext fun x ↦ Subtype.ext ?_
    have hxP : P ω (x : H) = (x : H) := proj_apply_eq_self_of_mem_range hPω.1 x
    have hcomm_n : P ω * (T ω) ^ n = (T ω) ^ n * P ω := ((Commute.symm hcommω).pow_left n).symm
    have hredω := isReducing_range_of_isProj_commute hPω hcommω
    have h1 := congrArg (fun L : LinearMap.range (P ω : H →ₗ[ℂ] H) →L[ℂ]
        LinearMap.range (P ω : H →ₗ[ℂ] H) ↦ (L x : H))
      (ContinuousLinearMap.restrict_pow hredω.mapsTo n)
    change ((((T ω).restrict hredω.mapsTo) ^ n) x : H) = φ ω • (x : H)
    rw [← h1, coe_restrict_apply, ← compress_apply_eq_of_mem_range hPω.1 hcomm_n x, hpowω]
    change P ω (φ ω • P ω (x : H)) = φ ω • (x : H); rw [hxP, map_smul, hxP]
  exact (isStarNormal_fiberOp_iff_compress hPω hcommω).mp
    ((hNω hPω hcommω).isStarNormal_of_pow_eq_smul_one hn hfib_pow)

end VariableFiberOperators

/-! ### Variable-Dimension Fiber Witness -/

section VariableFiberWitness

/-- Variable-rank projection field on `Bool` with rank `1` at `false` and rank `2` at `true`. -/
noncomputable def varProjField : Bool → WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)
  | false => LinearMap.mkContinuous
      { toFun := fun x ↦ WithLp.toLp 2 (x.fst, (0 : ℂ))
        map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 (by ext <;> simp)
        map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 (by ext <;> simp) }
      1 fun x ↦ by
        rw [one_mul]; change ‖WithLp.toLp 2 (x.fst, (0 : ℂ))‖ ≤ ‖x‖
        have h1 : ‖WithLp.toLp 2 (x.fst, (0 : ℂ))‖ ^ 2 = ‖x.fst‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp
        have h2 : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
        nlinarith [norm_nonneg (WithLp.toLp 2 (x.fst, (0 : ℂ))), norm_nonneg x, sq_nonneg ‖x.snd‖]
  | true => 1

/-- Evaluation of `varProjField false` projects onto the first coordinate. -/
@[simp] theorem varProjField_false_apply (x : WithLp 2 (ℂ × ℂ)) :
    varProjField false x = WithLp.toLp 2 (x.fst, (0 : ℂ)) := rfl

/-- `varProjField true` is the identity operator on `WithLp 2 (ℂ × ℂ)`. -/
@[simp] theorem varProjField_true : varProjField true = 1 := rfl

/-- `varProjField` is a measurable field of orthogonal projections over `(Bool, Measure.count)`. -/
theorem isProjField_varProjField : IsProjField (Measure.count : Measure Bool) varProjField := by
  refine ⟨⟨fun x ↦ ?_, ⟨1, .of_forall fun b ↦ ?_⟩⟩, .of_forall fun b ↦ ?_⟩
  · set s : SimpleFunc Bool (WithLp 2 (ℂ × ℂ)) :=
      SimpleFunc.piecewise {false} (measurableSet_singleton false)
        (SimpleFunc.const Bool (varProjField false x))
        (SimpleFunc.const Bool (varProjField true x))
    rw [show (fun b : Bool ↦ varProjField b x) = s by ext b; cases b <;> simp [s]]
    exact s.stronglyMeasurable.aestronglyMeasurable
  · cases b
    · dsimp only [varProjField]; exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    · exact opNorm_le_bound _ zero_le_one fun _ ↦ by simp [varProjField]
  · cases b
    · refine ⟨ContinuousLinearMap.ext fun x ↦
          WithLp.ofLp_injective 2 (by ext <;> simp [varProjField]), ?_⟩
      symm; rw [eq_adjoint_iff]; intro x y
      rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]; simp [varProjField]
    · exact ⟨one_mul 1, by rw [varProjField, ← star_eq_adjoint, star_one]⟩

/-- The `false` fiber of `varProjField` has complex dimension `1`. -/
theorem finrank_fiberSpace_varProjField_false :
    Module.finrank ℂ (fiberSpace varProjField false) = 1 := by
  set e1 : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((1 : ℂ), (0 : ℂ))
  have he1 : e1 ≠ 0 := fun h ↦ by
    simpa [e1] using congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) h
  have hEq : fiberSpace varProjField false = Submodule.span ℂ {e1} := by
    ext x; rw [fiberSpace_def, LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨u, hu⟩ ↦
        ⟨u.fst, hu ▸ WithLp.ofLp_injective 2 (by ext <;> simp [varProjField, e1])⟩,
      fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 (c, (0 : ℂ)),
        hc ▸ WithLp.ofLp_injective 2 (by ext <;> simp [varProjField, e1])⟩⟩
  rw [hEq, finrank_span_singleton he1]

/-- The `true` fiber of `varProjField` has complex dimension `2`. -/
theorem finrank_fiberSpace_varProjField_true :
    Module.finrank ℂ (fiberSpace varProjField true) = 2 := by
  have htop : fiberSpace varProjField true = ⊤ := by ext x; simp [fiberSpace_def, varProjField]
  rw [htop, finrank_top, (WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).finrank_eq]; simp [Module.finrank_prod]

end VariableFiberWitness

end ContinuousLinearMap

end
