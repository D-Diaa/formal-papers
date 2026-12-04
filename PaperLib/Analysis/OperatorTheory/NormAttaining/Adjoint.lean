module

public import PaperLib.Analysis.OperatorTheory.NormAttaining.MinimumModulus
public import PaperLib.Analysis.NormaloidOperator.Hyponormal

/-!
# Adjoint Equivariance, Point-Spectrum Criteria, and Essential-Norm Bound

This module develops pointwise extremal norm characterizations, adjoint and `T ∘L T†`
norm-attainment equivalences, and the essential-norm attainment criterion for bounded linear
operators between Hilbert spaces over `ℝ` or `ℂ`:

* Pointwise extremal equations on general `[RCLike 𝕜]` Hilbert spaces `E, F`:
  `‖T x‖ = ‖T‖ * ‖x‖ ↔ (T† ∘L T) x = ((‖T‖ ^ 2 : ℝ) : 𝕜) • x` and the dual identity
  `‖(T†) y‖ = ‖T‖ * ‖y‖ ↔ (T ∘L T†) y = ((‖T‖ ^ 2 : ℝ) : 𝕜) • y`.
* Point-spectrum criteria: on nontrivial Hilbert spaces,
  `PaperLib.ContinuousLinearMap.IsNormAttaining T` holds iff `((‖T‖ ^ 2 : ℝ) : 𝕜)` belongs to
  `pointSpectrum 𝕜 (T† ∘L T)` or `pointSpectrum 𝕜 (T ∘L T†)`.
* Adjoint and Gram equivalences (`[RCLike 𝕜]`, without `[Nontrivial]`):
  `IsNormAttaining (T†) ↔ IsNormAttaining T` and `IsNormAttaining (T ∘L T†) ↔ IsNormAttaining T`,
  together with the four-way `List.TFAE` characterizations.
* Essential-norm attainment criterion: for any positive operator `P` on a nontrivial Hilbert space
  over `ℝ` or `ℂ`, `((‖P‖ : ℝ) : 𝕜) ∈ spectrum 𝕜 P`; consequently, for any `T : E →L[𝕜] F`,
  `T.essentialNorm < ‖T‖ → PaperLib.ContinuousLinearMap.IsNormAttaining T`.
* Concrete witnesses: non-vacuity and sharpness examples on `lp (fun _ : ℕ ↦ ℂ) 2` (including a
  diagonal non-norm-attaining operator with `essentialNorm = ‖·‖`) and the `PUnit` `Subsingleton`
  edge case showing `0 ∈ pointSpectrum` fails while `IsNormAttaining 0` holds.

## Main declarations

* `PaperLib.ContinuousLinearMap.norm_apply_eq_opNorm_mul_iff_adjoint_comp_self_apply`,
  `PaperLib.ContinuousLinearMap.norm_adjoint_apply_eq_opNorm_mul_iff_self_comp_adjoint_apply`,
  `PaperLib.ContinuousLinearMap.IsNormAttaining.exists_norm_eq_one_and_adjoint_comp_self_apply`,
  `PaperLib.ContinuousLinearMap.IsNormAttaining.exists_norm_eq_one_and_self_comp_adjoint_apply`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_iff_mem_pointSpectrum_adjoint_comp_self`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_iff_mem_pointSpectrum_self_comp_adjoint`.
* `PaperLib.ContinuousLinearMap.isNormAttaining_adjoint_iff`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_self_comp_adjoint_iff`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_tfae`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_tfae_adjoint_comp_self`.
* `PaperLib.ContinuousLinearMap.opNorm_coe_mem_spectrum_of_isPositive`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_of_essentialNorm_lt_opNorm`.
* `PaperLib.ContinuousLinearMap.isNormAttaining_zero_punit`,
  `PaperLib.ContinuousLinearMap.zero_notMem_pointSpectrum_zero_punit`,
  `PaperLib.ContinuousLinearMap.essentialNorm_one_sub_half_harmonicDiagOp`,
  `PaperLib.ContinuousLinearMap.norm_one_sub_half_harmonicDiagOp`,
  `PaperLib.ContinuousLinearMap.not_isNormAttaining_essentialNorm_eq_norm_l2_diag`,
  `PaperLib.ContinuousLinearMap.isNormAttaining_l2_diag_essentialNorm_lt`.
-/

public section

open Filter Metric Set Submodule Topology _root_.ContinuousLinearMap
open scoped InnerProduct InnerProductSpace ENNReal NNReal lp

namespace PaperLib.ContinuousLinearMap

/-! ### Section 1: Pointwise extremal equations and point-spectrum criteria -/

section PointwiseExtremal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Pointwise extremal norm equation: `‖T x‖ = ‖T‖ * ‖x‖` iff `x` is an eigenvector of
`T† ∘L T` with eigenvalue `‖T‖ ^ 2`. -/
theorem norm_apply_eq_opNorm_mul_iff_adjoint_comp_self_apply (T : E →L[𝕜] F) (x : E) :
    ‖T x‖ = ‖T‖ * ‖x‖ ↔ (T† ∘L T) x = ((‖T‖ ^ 2 : ℝ) : 𝕜) • x := by
  constructor
  · intro hTx
    have hnorm_adj_comp : ‖(T† ∘L T) x‖ ≤ ‖T‖ ^ 2 * ‖x‖ := by
      calc ‖(T† ∘L T) x‖ = ‖(T†) (T x)‖ := rfl
        _ ≤ ‖T†‖ * ‖T x‖ := (T†).le_opNorm (T x)
        _ = ‖T‖ * (‖T‖ * ‖x‖) := by rw [adjoint.norm_map, hTx]
        _ = ‖T‖ ^ 2 * ‖x‖ := by ring
    have hinner : RCLike.re ⟪(T† ∘L T) x, x⟫_𝕜 = ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, hTx, mul_pow]
    have hnsq : ‖(T† ∘L T) x - ((‖T‖ ^ 2 : ℝ) : 𝕜) • x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_right, RCLike.re_ofReal_mul, hinner, norm_smul,
        RCLike.norm_ofReal, abs_of_nonneg (sq_nonneg ‖T‖)]
      have hsq : ‖(T† ∘L T) x‖ ^ 2 ≤ (‖T‖ ^ 2 * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_adj_comp 2
      nlinarith
    have hsq0 : ‖(T† ∘L T) x - ((‖T‖ ^ 2 : ℝ) : 𝕜) • x‖ ^ 2 = 0 :=
      le_antisymm hnsq (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · intro hEig
    have hnsq : ‖T x‖ ^ 2 = (‖T‖ * ‖x‖) ^ 2 := by
      rw [apply_norm_sq_eq_inner_adjoint_left, hEig, inner_smul_left, RCLike.conj_ofReal,
        RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg T) (norm_nonneg x))).mp hnsq

/-- Dual pointwise extremal norm equation: `‖(T†) y‖ = ‖T‖ * ‖y‖` iff `y` is an eigenvector of
`T ∘L T†` with eigenvalue `‖T‖ ^ 2`. -/
theorem norm_adjoint_apply_eq_opNorm_mul_iff_self_comp_adjoint_apply (T : E →L[𝕜] F) (y : F) :
    ‖(T†) y‖ = ‖T‖ * ‖y‖ ↔ (T ∘L T†) y = ((‖T‖ ^ 2 : ℝ) : 𝕜) • y := by
  simpa only [adjoint_adjoint, adjoint.norm_map] using
    norm_apply_eq_opNorm_mul_iff_adjoint_comp_self_apply (T†) y

/-- If `T : E →L[𝕜] F` is norm-attaining on a nontrivial Hilbert space `E`, then `T† ∘L T` has
a unit eigenvector for eigenvalue `‖T‖ ^ 2`. -/
theorem IsNormAttaining.exists_norm_eq_one_and_adjoint_comp_self_apply [Nontrivial E]
    {T : E →L[𝕜] F} (hT : PaperLib.ContinuousLinearMap.IsNormAttaining T) :
    ∃ x : E, ‖x‖ = 1 ∧ (T† ∘L T) x = ((‖T‖ ^ 2 : ℝ) : 𝕜) • x := by
  obtain ⟨x, hx1, hTx⟩ := (isNormAttaining_iff_exists_norm_eq_one T).mp hT
  refine ⟨x, hx1, (norm_apply_eq_opNorm_mul_iff_adjoint_comp_self_apply T x).mp ?_⟩
  rw [hTx, hx1, mul_one]

/-- On a nontrivial Hilbert space `E`, `T : E →L[𝕜] F` is norm-attaining iff `‖T‖ ^ 2` lies in
`pointSpectrum 𝕜 (T† ∘L T)`. -/
theorem isNormAttaining_iff_mem_pointSpectrum_adjoint_comp_self [Nontrivial E]
    (T : E →L[𝕜] F) :
    PaperLib.ContinuousLinearMap.IsNormAttaining T ↔
      ((‖T‖ ^ 2 : ℝ) : 𝕜) ∈ pointSpectrum 𝕜 (T† ∘L T) := by
  have hnorm : ‖T† ∘L T‖ = ‖T‖ ^ 2 := by rw [norm_adjoint_comp_self, sq]
  rw [← isNormAttaining_adjoint_comp_self_iff T,
    IsPositive.isNormAttaining_iff_ker_sub_norm_ne_bot (isPositive_adjoint_comp_self T), hnorm,
    mem_pointSpectrum_iff]

end PointwiseExtremal

/-! ### Section 2: Adjoint and `T ∘L T†` norm-attainment equivalences -/

section AdjointEquivalence

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

private lemma isNormAttaining_of_adjoint_aux (T : E →L[𝕜] F)
    (hAdj : PaperLib.ContinuousLinearMap.IsNormAttaining (T†)) :
    PaperLib.ContinuousLinearMap.IsNormAttaining T := by
  by_cases hT0 : ‖T‖ = 0
  · rw [norm_eq_zero.mp hT0]; exact PaperLib.ContinuousLinearMap.isNormAttaining_zero
  · have hTpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
    have : Nontrivial F := by
      by_contra h
      have : Subsingleton F := not_nontrivial_iff_subsingleton.mp h
      exact hT0 (by rw [Subsingleton.elim T 0, norm_zero])
    obtain ⟨y, hy1, hTy⟩ := (isNormAttaining_iff_exists_norm_eq_one (T†)).mp hAdj
    have hy_norm : ‖(T†) y‖ = ‖T‖ := by rw [hTy, adjoint.norm_map]
    have hy_eig : (T ∘L T†) y = ((‖T‖ ^ 2 : ℝ) : 𝕜) • y :=
      (norm_adjoint_apply_eq_opNorm_mul_iff_self_comp_adjoint_apply T y).mp
        (by rw [hy_norm, hy1, mul_one])
    let x : E := ((‖T‖⁻¹ : ℝ) : 𝕜) • (T†) y
    have hx1 : ‖x‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hTpos.le), hy_norm,
        inv_mul_cancel₀ hTpos.ne']
    have hTx : T x = (‖T‖ : 𝕜) • y := by
      calc T x = T (((‖T‖⁻¹ : ℝ) : 𝕜) • (T†) y) := rfl
        _ = ((‖T‖⁻¹ : ℝ) : 𝕜) • (T ∘L T†) y := by rw [map_smul, ← comp_apply]
        _ = ((‖T‖⁻¹ : ℝ) : 𝕜) • ((‖T‖ ^ 2 : ℝ) : 𝕜) • y := by rw [hy_eig]
        _ = (‖T‖ : 𝕜) • y := by
            rw [smul_smul, ← RCLike.ofReal_mul,
              show ‖T‖⁻¹ * ‖T‖ ^ 2 = ‖T‖ by field_simp [hTpos.ne']]
    rw [PaperLib.ContinuousLinearMap.isNormAttaining_iff]
    refine ⟨x, hx1.le, ?_⟩
    rw [hTx, norm_smul, RCLike.norm_ofReal, abs_norm, hy1, mul_one]

/-- Adjoint equivariance of norm attainment: `(T†).IsNormAttaining ↔ T.IsNormAttaining` for all
bounded operators between Hilbert spaces over `ℝ` or `ℂ` (including trivial spaces). -/
theorem isNormAttaining_adjoint_iff (T : E →L[𝕜] F) :
    PaperLib.ContinuousLinearMap.IsNormAttaining (T†) ↔
      PaperLib.ContinuousLinearMap.IsNormAttaining T :=
  ⟨isNormAttaining_of_adjoint_aux T, fun h ↦
    isNormAttaining_of_adjoint_aux (T†) (by simpa only [adjoint_adjoint] using h)⟩

/-- Norm attainment of `T ∘L T†`: `(T ∘L T†).IsNormAttaining ↔ T.IsNormAttaining` for all
bounded operators between Hilbert spaces over `ℝ` or `ℂ` (including trivial spaces). -/
theorem isNormAttaining_self_comp_adjoint_iff (T : E →L[𝕜] F) :
    PaperLib.ContinuousLinearMap.IsNormAttaining (T ∘L T†) ↔
      PaperLib.ContinuousLinearMap.IsNormAttaining T := by
  have heq : T ∘L T† = (T†)† ∘L T† := by rw [adjoint_adjoint]
  rw [heq, isNormAttaining_adjoint_comp_self_iff (T†), isNormAttaining_adjoint_iff]

/-- If `T : E →L[𝕜] F` is norm-attaining on a Hilbert space with nontrivial codomain `F`, then
`T ∘L T†` has a unit eigenvector for eigenvalue `‖T‖ ^ 2`. -/
theorem IsNormAttaining.exists_norm_eq_one_and_self_comp_adjoint_apply [Nontrivial F]
    {T : E →L[𝕜] F} (hT : PaperLib.ContinuousLinearMap.IsNormAttaining T) :
    ∃ y : F, ‖y‖ = 1 ∧ (T ∘L T†) y = ((‖T‖ ^ 2 : ℝ) : 𝕜) • y := by
  have hAdj : PaperLib.ContinuousLinearMap.IsNormAttaining (T†) :=
    (isNormAttaining_adjoint_iff T).mpr hT
  simpa only [adjoint_adjoint, adjoint.norm_map] using
    IsNormAttaining.exists_norm_eq_one_and_adjoint_comp_self_apply hAdj

/-- On a Hilbert space with nontrivial codomain `F`, `T : E →L[𝕜] F` is norm-attaining iff
`‖T‖ ^ 2` lies in `pointSpectrum 𝕜 (T ∘L T†)`. -/
theorem isNormAttaining_iff_mem_pointSpectrum_self_comp_adjoint [Nontrivial F]
    (T : E →L[𝕜] F) :
    PaperLib.ContinuousLinearMap.IsNormAttaining T ↔
      ((‖T‖ ^ 2 : ℝ) : 𝕜) ∈ pointSpectrum 𝕜 (T ∘L T†) := by
  rw [← isNormAttaining_adjoint_iff T]
  simpa only [adjoint_adjoint, adjoint.norm_map] using
    isNormAttaining_iff_mem_pointSpectrum_adjoint_comp_self (T†)

/-- Four-way equivalence for norm attainment via the adjoint and `T ∘L T†` (requires nontrivial
codomain `F` for the point-spectrum equivalence). -/
theorem isNormAttaining_tfae [Nontrivial F] (T : E →L[𝕜] F) :
    [PaperLib.ContinuousLinearMap.IsNormAttaining T,
      PaperLib.ContinuousLinearMap.IsNormAttaining (T†),
      PaperLib.ContinuousLinearMap.IsNormAttaining (T ∘L T†),
      ((‖T‖ ^ 2 : ℝ) : 𝕜) ∈ pointSpectrum 𝕜 (T ∘L T†)].TFAE := by
  tfae_have 1 ↔ 2 := (isNormAttaining_adjoint_iff T).symm
  tfae_have 1 ↔ 3 := (isNormAttaining_self_comp_adjoint_iff T).symm
  tfae_have 1 ↔ 4 := isNormAttaining_iff_mem_pointSpectrum_self_comp_adjoint T
  tfae_finish

/-- Four-way equivalence for norm attainment via the adjoint and `T† ∘L T` (requires nontrivial
domain `E` for the point-spectrum equivalence). -/
theorem isNormAttaining_tfae_adjoint_comp_self [Nontrivial E] (T : E →L[𝕜] F) :
    [PaperLib.ContinuousLinearMap.IsNormAttaining T,
      PaperLib.ContinuousLinearMap.IsNormAttaining (T†),
      PaperLib.ContinuousLinearMap.IsNormAttaining (T† ∘L T),
      ((‖T‖ ^ 2 : ℝ) : 𝕜) ∈ pointSpectrum 𝕜 (T† ∘L T)].TFAE := by
  tfae_have 1 ↔ 2 := (isNormAttaining_adjoint_iff T).symm
  tfae_have 1 ↔ 3 := (isNormAttaining_adjoint_comp_self_iff T).symm
  tfae_have 1 ↔ 4 := isNormAttaining_iff_mem_pointSpectrum_adjoint_comp_self T
  tfae_finish

end AdjointEquivalence

/-! ### Section 3: Spectrum of positive operators and essential-norm bound -/

section EssentialNormBound

private lemma norm_apply_sq_le_opNorm_mul_re_inner {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {P : E →L[𝕜] E} (hP : P.IsPositive) (hPpos : 0 < ‖P‖) (x : E) :
    ‖P x‖ ^ 2 ≤ ‖P‖ * RCLike.re ⟪P x, x⟫_𝕜 := by
  let r : ℝ := ‖P‖⁻¹
  have hnonneg : 0 ≤ RCLike.re ⟪P (x - (r : 𝕜) • P x), x - (r : 𝕜) • P x⟫_𝕜 :=
    hP.re_inner_nonneg_left _
  have hsymm : RCLike.re ⟪P (P x), x⟫_𝕜 = ‖P x‖ ^ 2 := by
    have hs : ⟪P (P x), x⟫_𝕜 = ⟪P x, P x⟫_𝕜 := hP.isSymmetric (P x) x
    rw [hs, inner_self_eq_norm_sq]
  have hquad : RCLike.re ⟪P (P x), P x⟫_𝕜 ≤ ‖P‖ * ‖P x‖ ^ 2 := by
    calc RCLike.re ⟪P (P x), P x⟫_𝕜 ≤ ‖P (P x)‖ * ‖P x‖ := re_inner_le_norm _ _
      _ ≤ (‖P‖ * ‖P x‖) * ‖P x‖ := mul_le_mul_of_nonneg_right (P.le_opNorm (P x)) (norm_nonneg _)
      _ = ‖P‖ * ‖P x‖ ^ 2 := by ring
  have hexp : RCLike.re ⟪P (x - (r : 𝕜) • P x), x - (r : 𝕜) • P x⟫_𝕜 =
      RCLike.re ⟪P x, x⟫_𝕜 - 2 * r * ‖P x‖ ^ 2 + r ^ 2 * RCLike.re ⟪P (P x), P x⟫_𝕜 := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [map_sub, inner_smul_left, inner_smul_right, RCLike.conj_ofReal,
      RCLike.re_ofReal_mul, hsymm, inner_self_eq_norm_sq]
    ring
  have hle_inv : r * ‖P x‖ ^ 2 ≤ RCLike.re ⟪P x, x⟫_𝕜 := by
    rw [hexp] at hnonneg
    have hmul : r ^ 2 * RCLike.re ⟪P (P x), P x⟫_𝕜 ≤ r * ‖P x‖ ^ 2 := by
      calc r ^ 2 * RCLike.re ⟪P (P x), P x⟫_𝕜
          ≤ r ^ 2 * (‖P‖ * ‖P x‖ ^ 2) := mul_le_mul_of_nonneg_left hquad (sq_nonneg r)
        _ = r * ‖P x‖ ^ 2 := by dsimp [r]; field_simp [hPpos.ne']
    linarith
  calc ‖P x‖ ^ 2 = ‖P‖ * (r * ‖P x‖ ^ 2) := by dsimp [r]; field_simp [hPpos.ne']
    _ ≤ ‖P‖ * RCLike.re ⟪P x, x⟫_𝕜 := mul_le_mul_of_nonneg_left hle_inv hPpos.le

/-- For a positive operator `P` on a nontrivial inner product space `E` over `ℝ` or `ℂ`,
`(‖P‖ : 𝕜) ∈ spectrum 𝕜 P`. -/
theorem opNorm_coe_mem_spectrum_of_isPositive {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Nontrivial E]
    {P : E →L[𝕜] E} (hP : P.IsPositive) : ((‖P‖ : ℝ) : 𝕜) ∈ spectrum 𝕜 P := by
  by_cases hP0 : ‖P‖ = 0
  · rw [hP0, RCLike.ofReal_zero, norm_eq_zero.mp hP0, spectrum.mem_iff, map_zero, sub_zero]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    have h01 : (0 : E →L[𝕜] E) = 1 := by
      calc (0 : E →L[𝕜] E) = ↑u⁻¹ * (0 : E →L[𝕜] E) := (mul_zero _).symm
        _ = ↑u⁻¹ * ↑u := by rw [hu_eq]
        _ = 1 := u.inv_mul
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (by simpa using DFunLike.congr_fun h01.symm v)
  · have hPpos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg P) (Ne.symm hP0)
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    intro hu
    obtain ⟨u, hu_eq⟩ := hu
    let B : E →L[𝕜] E := ↑u⁻¹
    have hBx : ∀ x : E, B (((‖P‖ : ℝ) : 𝕜) • x - P x) = x := fun x ↦ by
      have hcomp : B * (((‖P‖ : ℝ) : 𝕜) • (1 : E →L[𝕜] E) - P) = 1 := by
        dsimp [B]; rw [← hu_eq, u.inv_mul]
      simpa [mul_apply] using DFunLike.congr_fun hcomp x
    let δ : ℝ := min (‖P‖ / 2) (1 / (4 * ‖P‖ * (‖B‖ ^ 2 + 1)))
    have hδ_pos : 0 < δ := lt_min (half_pos hPpos) (by positivity)
    have hδ_le_half : δ ≤ ‖P‖ / 2 := min_le_left _ _
    have hδ_le_bound : δ ≤ 1 / (4 * ‖P‖ * (‖B‖ ^ 2 + 1)) := min_le_right _ _
    obtain ⟨x, hx⟩ := P.exists_mul_lt_of_lt_opNorm (show 0 ≤ ‖P‖ - δ by linarith) (by linarith)
    have hx_ne : x ≠ 0 := by
      intro hx0
      rw [hx0, map_zero, norm_zero, mul_zero] at hx
      exact lt_irrefl _ hx
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    have hdiff_sq : ‖((‖P‖ : ℝ) : 𝕜) • x - P x‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖x‖ ^ 2 - ‖P x‖ ^ 2 := by
      have hre : ‖P x‖ ^ 2 ≤ ‖P‖ * RCLike.re ⟪x, P x⟫_𝕜 := by
        rw [inner_re_symm]
        exact norm_apply_sq_le_opNorm_mul_re_inner hP hPpos x
      rw [norm_sub_sq (𝕜 := 𝕜), inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul,
        norm_smul, RCLike.norm_ofReal, abs_norm]
      nlinarith
    have hPx_sq : (‖P‖ - δ) ^ 2 * ‖x‖ ^ 2 < ‖P x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ hx (mul_nonneg (by linarith) hx_pos.le) two_ne_zero
    have hgap : ‖P‖ ^ 2 * ‖x‖ ^ 2 - ‖P x‖ ^ 2 < (2 * ‖P‖ * δ) * ‖x‖ ^ 2 := by
      have hsq_x : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hx_pos
      nlinarith [sq_pos_of_pos hδ_pos]
    have hBx_le : ‖x‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖((‖P‖ : ℝ) : 𝕜) • x - P x‖ ^ 2 := by
      have h1 : ‖x‖ ≤ ‖B‖ * ‖((‖P‖ : ℝ) : 𝕜) • x - P x‖ := by
        simpa [hBx x] using B.le_opNorm (((‖P‖ : ℝ) : 𝕜) • x - P x)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg x) h1 2
    have hBδ : ‖B‖ ^ 2 * (2 * ‖P‖ * δ) < 1 := by
      have h1 : 2 * ‖P‖ * δ ≤ 1 / (2 * (‖B‖ ^ 2 + 1)) := by
        calc 2 * ‖P‖ * δ ≤ 2 * ‖P‖ * (1 / (4 * ‖P‖ * (‖B‖ ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left hδ_le_bound (by positivity)
          _ = 1 / (2 * (‖B‖ ^ 2 + 1)) := by field_simp [hPpos.ne']; ring
      calc ‖B‖ ^ 2 * (2 * ‖P‖ * δ) ≤ ‖B‖ ^ 2 * (1 / (2 * (‖B‖ ^ 2 + 1))) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ < 1 := by
            rw [mul_one_div, div_lt_one (by positivity)]
            linarith [sq_nonneg ‖B‖]
    have hlt : ‖x‖ ^ 2 < 1 * ‖x‖ ^ 2 := by
      calc ‖x‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖((‖P‖ : ℝ) : 𝕜) • x - P x‖ ^ 2 := hBx_le
        _ ≤ ‖B‖ ^ 2 * (‖P‖ ^ 2 * ‖x‖ ^ 2 - ‖P x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg _)
        _ ≤ ‖B‖ ^ 2 * ((2 * ‖P‖ * δ) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgap.le (sq_nonneg _)
        _ = (‖B‖ ^ 2 * (2 * ‖P‖ * δ)) * ‖x‖ ^ 2 := by ring
        _ < 1 * ‖x‖ ^ 2 := mul_lt_mul_of_pos_right hBδ (sq_pos_of_pos hx_pos)
    linarith

/-- **Essential-norm attainment criterion**: if `T : E →L[𝕜] F` between Hilbert spaces over `ℝ` or
`ℂ` satisfies `T.essentialNorm < ‖T‖`, then `T` is norm-attaining. -/
theorem isNormAttaining_of_essentialNorm_lt_opNorm {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    {T : E →L[𝕜] F} (hlt : T.essentialNorm < ‖T‖) :
    PaperLib.ContinuousLinearMap.IsNormAttaining T := by
  have hTpos : 0 < ‖T‖ := (essentialNorm_nonneg T).trans_lt hlt
  have : Nontrivial E := by
    by_contra h
    have : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim T 0, norm_zero] at hTpos
    exact lt_irrefl _ hTpos
  set P : E →L[𝕜] E := T† ∘L T
  have hP_pos : P.IsPositive := isPositive_adjoint_comp_self T
  have hP_norm : ‖P‖ = ‖T‖ ^ 2 := by rw [norm_adjoint_comp_self, sq]
  have hP_ess : P.essentialNorm ≤ T.essentialNorm * ‖T‖ := by
    calc P.essentialNorm ≤ ‖T†‖ * T.essentialNorm := essentialNorm_comp_le_left (T†) T
      _ = T.essentialNorm * ‖T‖ := by rw [adjoint.norm_map, mul_comm]
  have hP_lt : P.essentialNorm < ‖P‖ := by
    rw [hP_norm, sq]
    exact hP_ess.trans_lt (mul_lt_mul_of_pos_right hlt hTpos)
  have hmem : ((‖P‖ : ℝ) : 𝕜) ∈ spectrum 𝕜 P :=
    opNorm_coe_mem_spectrum_of_isPositive hP_pos
  have hnot_ess : ((‖P‖ : ℝ) : 𝕜) ∉ essentialSpectrum 𝕜 P := by
    intro hess
    have hle := norm_le_essentialNorm_of_mem_essentialSpectrum hess
    rw [RCLike.norm_ofReal, abs_norm] at hle
    exact (hle.trans_lt hP_lt).false
  have hnt_ker : Nontrivial (P - ((‖P‖ : ℝ) : 𝕜) • (1 : E →L[𝕜] E)).ker :=
    nontrivial_ker_of_mem_spectrum_diff_essentialSpectrum hP_pos.isSelfAdjoint ⟨hmem, hnot_ess⟩
  rw [isNormAttaining_iff_mem_pointSpectrum_adjoint_comp_self, mem_pointSpectrum_iff, ← hP_norm]
  exact Submodule.nontrivial_iff_ne_bot.mp hnt_ker

end EssentialNormBound

/-! ### Section 4: Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- On the trivial Hilbert space `PUnit`, the zero operator is norm-attaining. -/
theorem isNormAttaining_zero_punit :
    PaperLib.ContinuousLinearMap.IsNormAttaining (0 : PUnit →L[ℂ] PUnit) :=
  PaperLib.ContinuousLinearMap.isNormAttaining_zero

/-- On the trivial Hilbert space `PUnit`, `0` does not lie in `pointSpectrum ℂ 0` (showing the
`[Nontrivial]` hypothesis in `isNormAttaining_iff_mem_pointSpectrum_adjoint_comp_self` and
`isNormAttaining_tfae` is sharp). -/
theorem zero_notMem_pointSpectrum_zero_punit :
    (0 : ℂ) ∉ pointSpectrum ℂ (0 : PUnit →L[ℂ] PUnit) := by
  rw [mem_pointSpectrum_iff, zero_smul, sub_zero]
  intro hne
  obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact hx0 rfl

private lemma not_finiteDimensional_l2_nat_local :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

/-- The non-norm-attaining diagonal operator `S = 1 - (1/2) • harmonicDiagOp` on `ℓ²(ℕ, ℂ)` has
essential norm `1`. -/
theorem essentialNorm_one_sub_half_harmonicDiagOp :
    (1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp).essentialNorm = 1 := by
  have hK : IsCompactOperator (((1 / 2 : ℝ) : ℂ) • harmonicDiagOp) :=
    isCompactOperator_harmonicDiagOp.smul (((1 / 2 : ℝ) : ℂ))
  rw [one_def, essentialNorm_sub_of_isCompactOperator _ hK,
    essentialNorm_id not_finiteDimensional_l2_nat_local]

/-- The non-norm-attaining diagonal operator `S = 1 - (1/2) • harmonicDiagOp` on `ℓ²(ℕ, ℂ)` has
operator norm `1` (matching its essential norm). -/
theorem norm_one_sub_half_harmonicDiagOp :
    ‖(1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp :
      lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by
  set S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp
  have hess : S.essentialNorm = 1 := essentialNorm_one_sub_half_harmonicDiagOp
  have hge : 1 ≤ ‖S‖ := hess ▸ S.essentialNorm_le_opNorm
  refine le_antisymm ?_ hge
  have hseq : S = lp.diagonalCLM (p := 2) (1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagSeq) := by
    ext x n
    have h1 : S x n = x n - ((1 / 2 : ℝ) : ℂ) * harmonicDiagOp x n := rfl
    rw [h1, lp.diagonalCLM_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, harmonicDiagOp_apply, harmonicDiagSeq_apply]
    change x n - ((1 / 2 : ℝ) : ℂ) * (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * x n) =
      ((1 : ℓ^∞(ℕ, ℂ)) n - ((1 / 2 : ℝ) : ℂ) * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) * x n
    have h1n : (1 : ℓ^∞(ℕ, ℂ)) n = 1 := rfl
    rw [h1n]
    ring
  rw [hseq, lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, harmonicDiagSeq_apply]
  have h1n : (1 : ℓ^∞(ℕ, ℂ)) n = 1 := rfl
  rw [h1n]
  have hsub : (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) =
      ((1 - 1 / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    push_cast
    field_simp [hne]
  rw [hsub, Complex.norm_real, Real.norm_of_nonneg]
  · linarith [show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) by positivity]
  · linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1)) (by positivity)]

/-- Sharpness witness for `isNormAttaining_of_essentialNorm_lt_opNorm` on `ℓ²(ℕ, ℂ)`:
`S = 1 - (1/2) • harmonicDiagOp` satisfies `S.essentialNorm = ‖S‖` and is not norm-attaining. -/
theorem not_isNormAttaining_essentialNorm_eq_norm_l2_diag :
    let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
      1 - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp
    S.essentialNorm = ‖S‖ ∧ ¬ PaperLib.ContinuousLinearMap.IsNormAttaining S := by
  intro S
  have hess : S.essentialNorm = 1 := essentialNorm_one_sub_half_harmonicDiagOp
  have hnorm : ‖S‖ = 1 := norm_one_sub_half_harmonicDiagOp
  refine ⟨hess.trans hnorm.symm, ?_⟩
  have hnt : Nontrivial (lp (fun _ : ℕ ↦ ℂ) 2) := by
    by_contra h
    exact not_finiteDimensional_l2_nat_local
      (have := not_nontrivial_iff_subsingleton.mp h; inferInstance)
  rw [isNormAttaining_iff_exists_norm_eq_one, hnorm]
  rintro ⟨x, hx1, hSx⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx1; norm_num at hx1
  obtain ⟨k, hkx⟩ : ∃ k : ℕ, x k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx_ne (lp.ext (funext h))
  have hsum_Sx : HasSum (fun n : ℕ ↦ ‖S x n‖ ^ 2) (‖S x‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (S x)
  have hsum_x : HasSum (fun n : ℕ ↦ ‖x n‖ ^ 2) (‖x‖ ^ 2) := by
    simpa using lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
  have hSn : ∀ n : ℕ, ‖S x n‖ ^ 2 = (1 - 1 / (2 * ((n : ℝ) + 1))) ^ 2 * ‖x n‖ ^ 2 := fun n ↦ by
    have h1 : S x n = ((1 - 1 / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) * x n := by
      have hs : S x = x - ((1 / 2 : ℝ) : ℂ) • harmonicDiagOp x := rfl
      rw [hs, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        harmonicDiagOp_apply]
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast
      field_simp [hne]
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hle : ∀ n : ℕ, ‖S x n‖ ^ 2 ≤ ‖x n‖ ^ 2 := fun n ↦ by
    rw [hSn n]
    have h01 : 0 ≤ 1 - 1 / (2 * ((n : ℝ) + 1)) := by
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * ((n : ℝ) + 1)) (by positivity)]
    have hle1 : (1 - 1 / (2 * ((n : ℝ) + 1))) ^ 2 ≤ 1 := by
      nlinarith [show (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) by positivity]
    nlinarith [sq_nonneg ‖x n‖]
  have hlt_k : ‖S x k‖ ^ 2 < ‖x k‖ ^ 2 := by
    rw [hSn k]
    have hk_pos : 0 < ‖x k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hkx)
    have h01 : 0 ≤ 1 - 1 / (2 * ((k : ℝ) + 1)) := by
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1)) (by positivity)]
    have hlt1 : (1 - 1 / (2 * ((k : ℝ) + 1))) ^ 2 < 1 := by
      nlinarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity]
    nlinarith
  have hlt_tsum : ‖S x‖ ^ 2 < ‖x‖ ^ 2 := by
    have hts := hsum_Sx.summable.tsum_lt_tsum hle hlt_k hsum_x.summable
    rwa [hsum_Sx.tsum_eq, hsum_x.tsum_eq] at hts
  rw [hSx, hx1] at hlt_tsum
  norm_num at hlt_tsum

/-- Concrete non-vacuity witness on `ℓ²(ℕ, ℂ)` for `isNormAttaining_of_essentialNorm_lt_opNorm`:
`(1/2) • 1 + rankOne ℂ e₀ e₀` has `essentialNorm = 1/2`, operator norm `3/2`, and is
norm-attaining. -/
theorem isNormAttaining_l2_diag_essentialNorm_lt :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e₀ : H := lp.single 2 (0 : ℕ) (1 : ℂ)
    let T : H →L[ℂ] H :=
      ((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) + InnerProductSpace.rankOne ℂ e₀ e₀
    T.essentialNorm = 1 / 2 ∧ ‖T‖ = 3 / 2 ∧
      PaperLib.ContinuousLinearMap.IsNormAttaining T := by
  intro H e₀ T
  have he₀ : ‖e₀‖ = 1 := by
    rw [show e₀ = lp.single 2 (0 : ℕ) (1 : ℂ) from rfl, lp.norm_single (by norm_num), norm_one]
  have hK : IsCompactOperator (InnerProductSpace.rankOne ℂ e₀ e₀) := by
    have hle : LinearMap.range (InnerProductSpace.rankOne ℂ e₀ e₀).toLinearMap ≤
        Submodule.span ℂ ({e₀} : Set H) := by
      rintro _ ⟨x, rfl⟩
      change InnerProductSpace.rankOne ℂ e₀ e₀ x ∈ Submodule.span ℂ ({e₀} : Set H)
      rw [InnerProductSpace.rankOne_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have : FiniteDimensional ℂ
        (LinearMap.range (InnerProductSpace.rankOne ℂ e₀ e₀).toLinearMap) :=
      Submodule.finiteDimensional_of_le hle
    exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp inferInstance)
  have hess : T.essentialNorm = 1 / 2 := by
    rw [show T = ((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) + InnerProductSpace.rankOne ℂ e₀ e₀ from rfl,
      essentialNorm_add_of_isCompactOperator _ hK, essentialNorm_smul, one_def,
      essentialNorm_id not_finiteDimensional_l2_nat_local, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hnorm_le : ‖T‖ ≤ 3 / 2 := by
    refine T.opNorm_le_bound (by norm_num) fun x ↦ ?_
    have h1 : ‖(((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) x‖ = (1 / 2 : ℝ) * ‖x‖ := by
      simp [norm_smul]
    have h2 : ‖InnerProductSpace.rankOne ℂ e₀ e₀ x‖ ≤ 1 * ‖x‖ := by
      rw [InnerProductSpace.rankOne_apply, norm_smul, he₀, mul_one]
      simpa [he₀] using norm_inner_le_norm e₀ x
    calc ‖T x‖ = ‖(((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) x +
          InnerProductSpace.rankOne ℂ e₀ e₀ x‖ := rfl
      _ ≤ ‖(((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H)) x‖ +
            ‖InnerProductSpace.rankOne ℂ e₀ e₀ x‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ‖x‖ + 1 * ‖x‖ := add_le_add h1.le h2
      _ = (3 / 2 : ℝ) * ‖x‖ := by ring
  have hTe₀ : T e₀ = ((3 / 2 : ℝ) : ℂ) • e₀ := by
    have hrank : InnerProductSpace.rankOne ℂ e₀ e₀ e₀ = e₀ := by
      simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he₀]
    change (((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) + InnerProductSpace.rankOne ℂ e₀ e₀) e₀ =
      ((3 / 2 : ℝ) : ℂ) • e₀
    rw [add_apply, smul_apply, one_apply_eq_self, hrank,
      show ((1 / 2 : ℝ) : ℂ) • e₀ + e₀ = ((1 / 2 : ℝ) : ℂ) • e₀ + (1 : ℂ) • e₀ by rw [one_smul],
      ← add_smul]
    norm_num
  have hnorm_ge : 3 / 2 ≤ ‖T‖ := by
    have h1 := T.le_opNorm e₀
    rw [hTe₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he₀,
      mul_one, mul_one] at h1
    exact h1
  have hnorm : ‖T‖ = 3 / 2 := le_antisymm hnorm_le hnorm_ge
  exact ⟨hess, hnorm, isNormAttaining_of_essentialNorm_lt_opNorm (by linarith)⟩

end Witnesses

end PaperLib.ContinuousLinearMap
