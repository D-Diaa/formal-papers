module

public import PaperLib.Analysis.InnerProductSpace.DualFrameErasure.DualFrame
public import PaperLib.Analysis.InnerProductSpace.DualFrame.HarmonicExistence
public import PaperLib.Analysis.InnerProductSpace.DualFrame.SpectralCalculus

import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Canonical Dual Calculus, Uniqueness, Cross-Gram Trace Laws, and `ℓ^p` Rigidity

Supplementary Hilbert-space dual-frame theory built directly on `PaperLib.FiniteFrame.IsDual`
(`PaperLib.Analysis.InnerProductSpace.DualFrameErasure.DualFrame`), `HarmonicExistence`, and
`SpectralCalculus`:

* Cross-index symmetry of canonical-dual inner products (`IsFrame.inner_canonicalDual_symm`),
  function-extensional tight canonical dual (`IsTight.canonicalDual_eq_fun_inv_smul`),
  linear-independence and critical-dimension uniqueness
  (`IsDual.eq_canonicalDual_of_linearIndependent`, `IsDual.eq_canonicalDual_of_card_eq_finrank`),
  critical-dimension Parseval orthonormality (`IsParseval.orthonormal_of_card_eq_finrank`), and
  equivariance of `canonicalDual` under linear isometries and unitaries.
* Cross-Gram trace identities (`IsDual.sum_inner_mul_inner_eq`,
  `IsDual.sum_double_inner_eq_finrank`), real/imaginary component traces, and `1`-erasure `ℓ^p`
  lower bounds and `1`-uniformity rigidity (`p > 1`).
* Complex `3`-element equal-norm Parseval witness on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `FiniteFrame.IsFrame.inner_canonicalDual_symm`,
  `FiniteFrame.IsTight.canonicalDual_eq_fun_inv_smul`,
  `FiniteFrame.IsDual.eq_canonicalDual_of_linearIndependent`,
  `FiniteFrame.IsDual.eq_canonicalDual_of_card_eq_finrank`,
  `FiniteFrame.IsParseval.orthonormal_of_card_eq_finrank`,
  `FiniteFrame.canonicalDual_comp_linearIsometryEquiv`,
  `FiniteFrame.canonicalDual_comp_unitary`.
* `FiniteFrame.IsDual.sum_inner_mul_inner_eq`, `FiniteFrame.IsDual.sum_re_inner_eq_finrank`,
  `FiniteFrame.IsDual.sum_im_inner_eq_zero`, `FiniteFrame.IsDual.sum_double_inner_eq_finrank`,
  `FiniteFrame.IsDual.finrank_div_card_le_lp_inner`,
  `FiniteFrame.IsDual.lp_inner_eq_finrank_div_card_iff`,
  `FiniteFrame.IsDual.finrank_div_card_le_lp_norm_mul`,
  `FiniteFrame.IsDual.norm_mul_eq_finrank_div_card_of_lp_eq`,
  `FiniteFrame.IsDual.inner_eq_finrank_div_card_of_lp_norm_mul_eq`.
* `FiniteFrame.exists_equalNormParseval_complexFinTwo_finThree`.
-/

public section
noncomputable section

open Module (finrank)
open scoped InnerProduct InnerProductSpace

namespace FiniteFrame

open PaperLib.FiniteFrame

/-! ### Canonical Dual Symmetry, Uniqueness, and Isometry Equivariance -/

section CanonicalDualAndUniqueness

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Cross-inner-product symmetry for the canonical dual:
`⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 = ⟪canonicalDual 𝕜 Φ i, Φ j⟫_𝕜`. -/
theorem IsFrame.inner_canonicalDual_symm [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {Φ : ι → E} (_ : IsFrame 𝕜 Φ) (i j : ι) :
    ⟪Φ i, canonicalDual 𝕜 Φ j⟫_𝕜 = ⟪canonicalDual 𝕜 Φ i, Φ j⟫_𝕜 := by
  rw [canonicalDual_apply, canonicalDual_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_invSqrt, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_invSqrt]

/-- Function-level canonical dual formula for an `A`-tight frame:
`canonicalDual 𝕜 Φ = fun i ↦ (A⁻¹ : 𝕜) • Φ i`. -/
theorem IsTight.canonicalDual_eq_fun_inv_smul [CompleteSpace E] [Algebra ℝ (E →L[𝕜] E)]
    [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {A : ℝ} {Φ : ι → E} (hΦ : IsTight 𝕜 A Φ) :
    canonicalDual 𝕜 Φ = fun i ↦ ((A⁻¹ : ℝ) : 𝕜) • Φ i := by
  funext i
  exact PaperLib.FiniteFrame.IsTight.canonicalDual_apply hΦ i

/-- **Uniqueness of dual for linearly independent frames.** If `Φ` is linearly independent over `𝕜`
and `IsDual 𝕜 Φ Ψ`, then `Ψ = canonicalDual 𝕜 Φ`. -/
theorem IsDual.eq_canonicalDual_of_linearIndependent [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {Φ Ψ : ι → E}
    (hΦ : LinearIndependent 𝕜 Φ) (h : IsDual 𝕜 Φ Ψ) : Ψ = canonicalDual 𝕜 Φ := by
  have hdiff := (PaperLib.FiniteFrame.IsFrame.isDual_iff_sub_canonicalDual_left h.isFrame_left).mp h
  have hzero : ∀ i, Ψ i - canonicalDual 𝕜 Φ i = 0 := fun i ↦ by
    have hx : ∀ x : E, ⟪Ψ i - canonicalDual 𝕜 Φ i, x⟫_𝕜 = 0 := fun x ↦ by
      have hcomb :
          (Finsupp.equivFunOnFinite.symm
            fun j ↦ ⟪Ψ j - canonicalDual 𝕜 Φ j, x⟫_𝕜).linearCombination 𝕜 Φ = 0 := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hdiff x
      have h0 := (linearIndependent_iff.mp hΦ) _ hcomb
      simpa using Finsupp.ext_iff.mp h0 i
    exact inner_self_eq_zero.mp (hx (Ψ i - canonicalDual 𝕜 Φ i))
  funext i
  exact sub_eq_zero.mp (hzero i)

/-- **Uniqueness of dual in critical dimension `Fintype.card ι = Module.finrank 𝕜 E`.** -/
theorem IsDual.eq_canonicalDual_of_card_eq_finrank [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] {Φ Ψ : ι → E}
    (hcard : Fintype.card ι = finrank 𝕜 E) (h : IsDual 𝕜 Φ Ψ) :
    Ψ = canonicalDual 𝕜 Φ := by
  have : FiniteDimensional 𝕜 E := h.finiteDimensional
  have hli : LinearIndependent 𝕜 Φ :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h.span_range_left.ge hcard
  exact IsDual.eq_canonicalDual_of_linearIndependent hli h

/-- **Critical-dimension Parseval frames are orthonormal.** If `IsParseval 𝕜 Φ` and
`Fintype.card ι = finrank 𝕜 E`, then `Orthonormal 𝕜 Φ`. -/
theorem IsParseval.orthonormal_of_card_eq_finrank
    {Φ : ι → E} (hcard : Fintype.card ι = finrank 𝕜 E) (hΦ : IsParseval 𝕜 Φ) :
    Orthonormal 𝕜 Φ := by
  classical
  have hspan : Submodule.span 𝕜 (Set.range Φ) = ⊤ :=
    (PaperLib.FiniteFrame.IsParseval.isDual_self hΦ).span_range_left
  have hli : LinearIndependent 𝕜 Φ :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge hcard
  refine (orthonormal_iff_ite (𝕜 := 𝕜)).mpr fun i j ↦ ?_
  have hrec : ∑ k, ⟪Φ k, Φ j⟫_𝕜 • Φ k = Φ j :=
    (PaperLib.FiniteFrame.IsParseval.isDual_self hΦ).sum_inner_smul_right (Φ j)
  have hsingle : (∑ k, (if k = j then (1 : 𝕜) else 0) • Φ k) = Φ j := by simp
  have hcomb : ∑ k, (⟪Φ k, Φ j⟫_𝕜 - if k = j then (1 : 𝕜) else 0) • Φ k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hrec, hsingle, sub_self]
  have hcomb' :
      (Finsupp.equivFunOnFinite.symm
        fun k ↦ ⟪Φ k, Φ j⟫_𝕜 - if k = j then (1 : 𝕜) else 0).linearCombination 𝕜 Φ = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hcomb
  have h0 := (linearIndependent_iff.mp hli) _ hcomb'
  have hcoeff := Finsupp.ext_iff.mp h0 i
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.coe_zero, Pi.zero_apply,
    sub_eq_zero] at hcoeff
  exact hcoeff

end CanonicalDualAndUniqueness

section CanonicalDualInvariance

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Fintype ι]

/-- Equivariance of `canonicalDual` under a linear isometric equivalence `U : E ≃ₗᵢ[𝕜] F`. -/
theorem canonicalDual_comp_linearIsometryEquiv [CompleteSpace E] [CompleteSpace F]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]
    [Algebra ℝ (F →L[𝕜] F)] [IsScalarTower ℝ 𝕜 (F →L[𝕜] F)]
    (U : E ≃ₗᵢ[𝕜] F) {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    canonicalDual 𝕜 (fun i ↦ U (Φ i)) = fun i ↦ U (canonicalDual 𝕜 Φ i) := by
  have hUΦ : IsFrame 𝕜 (fun i ↦ U (Φ i)) :=
    ((isDual_comp_linearIsometryEquiv_iff U Φ (canonicalDual 𝕜 Φ)).mpr
      (PaperLib.FiniteFrame.IsFrame.isDual_canonicalDual hΦ)).isFrame_left
  have hspΦ : IsStrictlyPositive (frameOp 𝕜 Φ) := isFrame_iff_isStrictlyPositive_frameOp.mp hΦ
  have hspU : IsStrictlyPositive (frameOp 𝕜 (fun i ↦ U (Φ i))) :=
    isFrame_iff_isStrictlyPositive_frameOp.mp hUΦ
  let U_clm : E →L[𝕜] F := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Uinv_clm : F →L[𝕜] E := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hUU : U_clm ∘L Uinv_clm = 1 := by ext y; simp [U_clm, Uinv_clm]
  have hUinvU : Uinv_clm ∘L U_clm = 1 := by ext x; simp [U_clm, Uinv_clm]
  have hconj : frameOp 𝕜 (fun i ↦ U (Φ i)) = U_clm ∘L frameOp 𝕜 Φ ∘L Uinv_clm :=
    frameOp_comp_linearIsometryEquiv U Φ
  have hmul_left : frameOp 𝕜 (fun i ↦ U (Φ i)) ∘L
      (U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm) = 1 := by
    rw [hconj]
    calc (U_clm ∘L frameOp 𝕜 Φ ∘L Uinv_clm) ∘L (U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm)
        = U_clm ∘L frameOp 𝕜 Φ ∘L (Uinv_clm ∘L U_clm) ∘L
            Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = U_clm ∘L (frameOp 𝕜 Φ ∘L Ring.inverse (frameOp 𝕜 Φ)) ∘L Uinv_clm := by
            rw [hUinvU, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
            simp only [ContinuousLinearMap.comp_assoc]
      _ = U_clm ∘L 1 ∘L Uinv_clm := by
            have h1 : frameOp 𝕜 Φ * Ring.inverse (frameOp 𝕜 Φ) = 1 :=
              Ring.mul_inverse_cancel _ hspΦ.isUnit
            change U_clm ∘L (frameOp 𝕜 Φ * Ring.inverse (frameOp 𝕜 Φ)) ∘L Uinv_clm = _
            rw [h1]
      _ = 1 := by rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, hUU]
  have hinv_eq : Ring.inverse (frameOp 𝕜 (fun i ↦ U (Φ i))) =
      U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm := by
    have hmul : frameOp 𝕜 (fun i ↦ U (Φ i)) *
        (U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm) = 1 := hmul_left
    have hval : Ring.inverse (frameOp 𝕜 (fun i ↦ U (Φ i))) * frameOp 𝕜 (fun i ↦ U (Φ i)) = 1 :=
      Ring.inverse_mul_cancel _ hspU.isUnit
    calc Ring.inverse (frameOp 𝕜 (fun i ↦ U (Φ i)))
        = Ring.inverse (frameOp 𝕜 (fun i ↦ U (Φ i))) * 1 := (mul_one _).symm
      _ = Ring.inverse (frameOp 𝕜 (fun i ↦ U (Φ i))) *
            (frameOp 𝕜 (fun i ↦ U (Φ i)) *
              (U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm)) := by rw [hmul]
      _ = (Ring.inverse (frameOp 𝕜 (fun i ↦ U (Φ i))) * frameOp 𝕜 (fun i ↦ U (Φ i))) *
            (U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm) := (mul_assoc _ _ _).symm
      _ = U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm := by
            rw [hval, one_mul]
  funext i
  calc canonicalDual 𝕜 (fun j ↦ U (Φ j)) i
      = Ring.inverse (frameOp 𝕜 (fun j ↦ U (Φ j))) (U (Φ i)) := by
          rw [canonicalDual_apply,
            ← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hspU]
    _ = (U_clm ∘L Ring.inverse (frameOp 𝕜 Φ) ∘L Uinv_clm) (U (Φ i)) := by rw [hinv_eq]
    _ = U (Ring.inverse (frameOp 𝕜 Φ) (Φ i)) := by
          simp [U_clm, Uinv_clm]
    _ = U (canonicalDual 𝕜 Φ i) := by
          rw [← ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hspΦ]; rfl

/-- Equivariance of `canonicalDual` under a unitary operator `U` on a complete Hilbert space. -/
theorem canonicalDual_comp_unitary [CompleteSpace E]
    [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)] (U : unitary (E →L[𝕜] E))
    {Φ : ι → E} (hΦ : IsFrame 𝕜 Φ) :
    canonicalDual 𝕜 (fun i ↦ (U : E →L[𝕜] E) (Φ i)) =
      fun i ↦ (U : E →L[𝕜] E) (canonicalDual 𝕜 Φ i) :=
  canonicalDual_comp_linearIsometryEquiv (Unitary.linearIsometryEquiv U) hΦ

end CanonicalDualInvariance

/-! ### Cross-Gram Trace Identities and `1`-Uniformity Rigidity -/

section TraceAndRigidity

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **Per-index cross-Gram trace identity.** For any dual pair `(Φ, Ψ)` and any `i : ι`,
`∑ j, ⟪Φ i, Ψ j⟫_𝕜 * ⟪Φ j, Ψ i⟫_𝕜 = ⟪Φ i, Ψ i⟫_𝕜`. -/
theorem IsDual.sum_inner_mul_inner_eq {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) (i : ι) :
    ∑ j, ⟪Φ i, Ψ j⟫_𝕜 * ⟪Φ j, Ψ i⟫_𝕜 = ⟪Φ i, Ψ i⟫_𝕜 := by
  calc ∑ j, ⟪Φ i, Ψ j⟫_𝕜 * ⟪Φ j, Ψ i⟫_𝕜
      = ∑ j, ⟪Φ i, ⟪Φ j, Ψ i⟫_𝕜 • Ψ j⟫_𝕜 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inner_smul_right, mul_comm]
    _ = ⟪Φ i, ∑ j, ⟪Φ j, Ψ i⟫_𝕜 • Ψ j⟫_𝕜 := (inner_sum _ _ _).symm
    _ = ⟪Φ i, Ψ i⟫_𝕜 := by rw [h.sum_inner_smul_right (Ψ i)]

/-- Real part of the dual-pair trace identity: `∑ i, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 = finrank 𝕜 E`. -/
theorem IsDual.sum_re_inner_eq_finrank {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    ∑ i, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 = finrank 𝕜 E := by
  rw [← map_sum, h.re_sum_inner_eq_finrank]

/-- Imaginary part of the dual-pair trace identity: `∑ i, RCLike.im ⟪Φ i, Ψ i⟫_𝕜 = 0`. -/
theorem IsDual.sum_im_inner_eq_zero {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    ∑ i, RCLike.im ⟪Φ i, Ψ i⟫_𝕜 = 0 := by
  have := congrArg RCLike.im h.sum_inner_eq_finrank
  simpa using this

/-- Double cross-Gram trace identity:
`∑ i, ∑ j, ⟪Φ i, Ψ j⟫_𝕜 * ⟪Φ j, Ψ i⟫_𝕜 = (finrank 𝕜 E : 𝕜)`. -/
theorem IsDual.sum_double_inner_eq_finrank {Φ Ψ : ι → E} (h : IsDual 𝕜 Φ Ψ) :
    ∑ i, ∑ j, ⟪Φ i, Ψ j⟫_𝕜 * ⟪Φ j, Ψ i⟫_𝕜 = (finrank 𝕜 E : 𝕜) := by
  calc ∑ i, ∑ j, ⟪Φ i, Ψ j⟫_𝕜 * ⟪Φ j, Ψ i⟫_𝕜
      = ∑ i, ⟪Φ i, Ψ i⟫_𝕜 :=
          Finset.sum_congr rfl fun i _ ↦ IsDual.sum_inner_mul_inner_eq h i
    _ = (finrank 𝕜 E : 𝕜) := h.sum_inner_eq_finrank

/-- **Universal `1`-erasure spectral-radius lower bound.** For any dual pair `(Φ, Ψ)` on nonempty
`ι` and `1 < p`, `finrank 𝕜 E / card ι ≤ ((∑ i, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p) / card ι) ^ (1 / p)`. -/
theorem IsDual.finrank_div_card_le_lp_inner [Nonempty ι] {Φ Ψ : ι → E}
    (h : IsDual 𝕜 Φ Ψ) {p : ℝ} (hp : 1 < p) :
    (finrank 𝕜 E : ℝ) / Fintype.card ι ≤
      ((∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p) / Fintype.card ι) ^ (1 / p) := by
  have hmean := Real.arithMean_le_rpow_mean (s := Finset.univ) Finset.univ_nonempty
    (a := fun i : ι ↦ ‖⟪Φ i, Ψ i⟫_𝕜‖) (fun _ _ ↦ norm_nonneg _) hp
  have hre : (finrank 𝕜 E : ℝ) ≤ ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ := by
    calc (finrank 𝕜 E : ℝ) = ∑ i : ι, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 :=
          (IsDual.sum_re_inner_eq_finrank h).symm
      _ ≤ ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (RCLike.abs_re_le_norm _)
  have hdiv : (finrank 𝕜 E : ℝ) / Fintype.card ι ≤
      (∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖) / Fintype.card ι :=
    div_le_div_of_nonneg_right hre (Nat.cast_nonneg _)
  exact hdiv.trans (by simpa using hmean)

/-- **Strict `1`-uniformity rigidity for the inner-product `ℓ^p` mean.** Equality in
`IsDual.finrank_div_card_le_lp_inner` holds if and only if
`⟪Φ i, Ψ i⟫_𝕜 = ((finrank 𝕜 E : ℝ) / Fintype.card ι : 𝕜)` for every `i : ι`. -/
theorem IsDual.lp_inner_eq_finrank_div_card_iff [Nonempty ι] {Φ Ψ : ι → E}
    (h : IsDual 𝕜 Φ Ψ) {p : ℝ} (hp : 1 < p) :
    ((∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p) / Fintype.card ι) ^ (1 / p) =
        (finrank 𝕜 E : ℝ) / Fintype.card ι ↔
      ∀ i : ι, ⟪Φ i, Ψ i⟫_𝕜 = (((finrank 𝕜 E : ℝ) / Fintype.card ι : ℝ) : 𝕜) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun heq ↦ ?_, fun hconst ↦ ?_⟩
  · have hsum_re : ∑ i : ι, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 = (finrank 𝕜 E : ℝ) :=
      IsDual.sum_re_inner_eq_finrank h
    have hsum_norm_ge : (finrank 𝕜 E : ℝ) ≤ ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ := by
      calc (finrank 𝕜 E : ℝ) = ∑ i : ι, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 := hsum_re.symm
        _ ≤ ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ :=
            Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (RCLike.abs_re_le_norm _)
    have hmean := Real.arithMean_le_rpow_mean (s := Finset.univ) Finset.univ_nonempty
      (a := fun i : ι ↦ ‖⟪Φ i, Ψ i⟫_𝕜‖) (fun _ _ ↦ norm_nonneg _) hp
    rw [Finset.card_univ] at hmean
    have hdiv_ge : (finrank 𝕜 E : ℝ) / Fintype.card ι ≤
        (∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖) / Fintype.card ι :=
      div_le_div_of_nonneg_right hsum_norm_ge hcard.le
    have hmean_eq : ((∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p) / Fintype.card ι) ^ (1 / p) =
        (∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖) / Fintype.card ι :=
      le_antisymm (heq.le.trans hdiv_ge) hmean
    have hdiv_eq : (∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖) / Fintype.card ι =
        (finrank 𝕜 E : ℝ) / Fintype.card ι :=
      hmean_eq.symm.trans heq
    have hsum_norm_eq : ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ = (finrank 𝕜 E : ℝ) :=
      (div_left_inj₀ hcard.ne').mp hdiv_eq
    have hrig_norm : ∀ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ = (finrank 𝕜 E : ℝ) / Fintype.card ι := by
      have hall := (Real.arithMean_eq_rpow_mean_iff (s := Finset.univ) Finset.univ_nonempty
        (a := fun i : ι ↦ ‖⟪Φ i, Ψ i⟫_𝕜‖) (fun _ _ ↦ norm_nonneg _) hp).mp
        (by simpa using hmean_eq)
      intro i
      have hconst_sum : ∑ j : ι, ‖⟪Φ j, Ψ j⟫_𝕜‖ = Fintype.card ι * ‖⟪Φ i, Ψ i⟫_𝕜‖ := by
        calc ∑ j : ι, ‖⟪Φ j, Ψ j⟫_𝕜‖
            = ∑ _j : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ :=
              Finset.sum_congr rfl fun j _ ↦ hall j (Finset.mem_univ j) i (Finset.mem_univ i)
          _ = Fintype.card ι * ‖⟪Φ i, Ψ i⟫_𝕜‖ := by simp
      rw [hsum_norm_eq] at hconst_sum
      exact (eq_div_iff hcard.ne').mpr (mul_comm ‖⟪Φ i, Ψ i⟫_𝕜‖ _ ▸ hconst_sum.symm)
    have hrig_scalar := RCLike.eq_ofReal_norm_of_sum_re_eq_sum_norm
      (s := Finset.univ) (z := fun i : ι ↦ ⟪Φ i, Ψ i⟫_𝕜)
      (hsum_re.trans hsum_norm_eq.symm)
    intro i
    rw [hrig_scalar i (Finset.mem_univ i), hrig_norm i]
  · have hnorm : ∀ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ = (finrank 𝕜 E : ℝ) / Fintype.card ι := fun i ↦ by
      rw [hconst i, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    have hsum_rpow : ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p =
        Fintype.card ι * ((finrank 𝕜 E : ℝ) / Fintype.card ι) ^ p := by
      calc ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p
          = ∑ _i : ι, ((finrank 𝕜 E : ℝ) / Fintype.card ι) ^ p :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hnorm i]
        _ = Fintype.card ι * ((finrank 𝕜 E : ℝ) / Fintype.card ι) ^ p := by simp
    rw [hsum_rpow, mul_div_cancel_left₀ _ hcard.ne', ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (zero_lt_one.trans hp).ne', Real.rpow_one]

/-- **Universal `1`-erasure operator-norm lower bound.** For any dual pair `(Φ, Ψ)` on nonempty
`ι` and `1 < p`, `finrank 𝕜 E / card ι ≤ ((∑ i, (‖Φ i‖ * ‖Ψ i‖) ^ p) / card ι) ^ (1 / p)`. -/
theorem IsDual.finrank_div_card_le_lp_norm_mul [Nonempty ι] {Φ Ψ : ι → E}
    (h : IsDual 𝕜 Φ Ψ) {p : ℝ} (hp : 1 < p) :
    (finrank 𝕜 E : ℝ) / Fintype.card ι ≤
      ((∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p) / Fintype.card ι) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hinner := IsDual.finrank_div_card_le_lp_inner h hp
  have hcs : ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p ≤ ∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p :=
    Finset.sum_le_sum fun i _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (norm_inner_le_norm (Φ i) (Ψ i)) hp0.le
  exact hinner.trans (Real.rpow_le_rpow
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
      (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_right hcs (Nat.cast_nonneg _)) (by positivity))

/-- **Operator-norm equality forces equal norm products.** If
`((∑ i, (‖Φ i‖ * ‖Ψ i‖) ^ p) / card ι) ^ (1 / p) = finrank 𝕜 E / card ι`, then
`‖Φ i‖ * ‖Ψ i‖ = finrank 𝕜 E / card ι` for every `i : ι`. -/
theorem IsDual.norm_mul_eq_finrank_div_card_of_lp_eq [Nonempty ι] {Φ Ψ : ι → E}
    (h : IsDual 𝕜 Φ Ψ) {p : ℝ} (hp : 1 < p)
    (heq : ((∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p) / Fintype.card ι) ^ (1 / p) =
      (finrank 𝕜 E : ℝ) / Fintype.card ι) :
    ∀ i : ι, ‖Φ i‖ * ‖Ψ i‖ = (finrank 𝕜 E : ℝ) / Fintype.card ι := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_re : ∑ i : ι, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 = (finrank 𝕜 E : ℝ) :=
    IsDual.sum_re_inner_eq_finrank h
  have hsum_norm_ge : (finrank 𝕜 E : ℝ) ≤ ∑ i : ι, ‖Φ i‖ * ‖Ψ i‖ := by
    calc (finrank 𝕜 E : ℝ) = ∑ i : ι, RCLike.re ⟪Φ i, Ψ i⟫_𝕜 := hsum_re.symm
      _ ≤ ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (RCLike.abs_re_le_norm _)
      _ ≤ ∑ i : ι, ‖Φ i‖ * ‖Ψ i‖ :=
          Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _
  have hmean := Real.arithMean_le_rpow_mean (s := Finset.univ) Finset.univ_nonempty
    (a := fun i : ι ↦ ‖Φ i‖ * ‖Ψ i‖) (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) hp
  rw [Finset.card_univ] at hmean
  have hdiv_ge : (finrank 𝕜 E : ℝ) / Fintype.card ι ≤
      (∑ i : ι, ‖Φ i‖ * ‖Ψ i‖) / Fintype.card ι :=
    div_le_div_of_nonneg_right hsum_norm_ge hcard.le
  have hmean_eq : ((∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p) / Fintype.card ι) ^ (1 / p) =
      (∑ i : ι, ‖Φ i‖ * ‖Ψ i‖) / Fintype.card ι :=
    le_antisymm (heq.le.trans hdiv_ge) hmean
  have hdiv_eq : (∑ i : ι, ‖Φ i‖ * ‖Ψ i‖) / Fintype.card ι =
      (finrank 𝕜 E : ℝ) / Fintype.card ι :=
    hmean_eq.symm.trans heq
  have hsum_eq : ∑ i : ι, ‖Φ i‖ * ‖Ψ i‖ = (finrank 𝕜 E : ℝ) :=
    (div_left_inj₀ hcard.ne').mp hdiv_eq
  have hsum_rpow : ∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p =
      Fintype.card ι * ((finrank 𝕜 E : ℝ) / Fintype.card ι) ^ p := by
    have hpow := congrArg (· ^ p) heq
    have hbase : 0 ≤ (∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p) / Fintype.card ι :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) p) hcard.le
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hp0.ne', Real.rpow_one] at hpow
    exact (div_eq_iff hcard.ne').mp hpow |>.trans (mul_comm _ _)
  have hrig := Real.eq_div_card_of_sum_eq_of_sum_rpow_eq (s := Finset.univ) Finset.univ_nonempty
    (a := fun i : ι ↦ ‖Φ i‖ * ‖Ψ i‖) (fun _ _ ↦ by positivity) hp hsum_eq
    (by simpa using hsum_rpow)
  intro i
  simpa using hrig i (Finset.mem_univ i)

/-- **Operator-norm equality forces `1`-uniformity.** If
`((∑ i, (‖Φ i‖ * ‖Ψ i‖) ^ p) / card ι) ^ (1 / p) = finrank 𝕜 E / card ι`, then
`⟪Φ i, Ψ i⟫_𝕜 = ((finrank 𝕜 E : ℝ) / Fintype.card ι : 𝕜)` for every `i : ι`. -/
theorem IsDual.inner_eq_finrank_div_card_of_lp_norm_mul_eq [Nonempty ι] {Φ Ψ : ι → E}
    (h : IsDual 𝕜 Φ Ψ) {p : ℝ} (hp : 1 < p)
    (heq : ((∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p) / Fintype.card ι) ^ (1 / p) =
      (finrank 𝕜 E : ℝ) / Fintype.card ι) :
    ∀ i : ι, ⟪Φ i, Ψ i⟫_𝕜 = (((finrank 𝕜 E : ℝ) / Fintype.card ι : ℝ) : 𝕜) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hinner_eq : ((∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p) / Fintype.card ι) ^ (1 / p) =
      (finrank 𝕜 E : ℝ) / Fintype.card ι := by
    have hcs : ∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p ≤ ∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p :=
      Finset.sum_le_sum fun i _ ↦
        Real.rpow_le_rpow (norm_nonneg _) (norm_inner_le_norm (Φ i) (Ψ i)) hp0.le
    have hle : ((∑ i : ι, ‖⟪Φ i, Ψ i⟫_𝕜‖ ^ p) / Fintype.card ι) ^ (1 / p) ≤
        ((∑ i : ι, (‖Φ i‖ * ‖Ψ i‖) ^ p) / Fintype.card ι) ^ (1 / p) :=
      Real.rpow_le_rpow
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (Nat.cast_nonneg _))
        (div_le_div_of_nonneg_right hcs (Nat.cast_nonneg _)) (by positivity)
    exact le_antisymm (hle.trans_eq heq) (IsDual.finrank_div_card_le_lp_inner h hp)
  exact (IsDual.lp_inner_eq_finrank_div_card_iff h hp).mp hinner_eq

end TraceAndRigidity

/-! ### Complex Non-Vacuity Witness -/

section ComplexWitness

/-- Non-vacuity witness over `ℂ`: `EuclideanSpace ℂ (Fin 2)` admits a `3`-element equal-norm
Parseval frame with squared norms `2 / 3`. -/
theorem exists_equalNormParseval_complexFinTwo_finThree :
    ∃ Φ : Fin 3 → EuclideanSpace ℂ (Fin 2),
      IsEqualNormParseval ℂ Φ ∧ ∀ i : Fin 3, ‖Φ i‖ ^ 2 = 2 / 3 := by
  have hle : finrank ℂ (EuclideanSpace ℂ (Fin 2)) ≤ Fintype.card (Fin 3) := by simp
  obtain ⟨Φ, hΦ⟩ :=
    (exists_isEqualNormParseval_iff (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin 2)) (ι := Fin 3)).mpr hle
  refine ⟨Φ, hΦ, fun i ↦ ?_⟩
  have hsq := hΦ.norm_sq_eq_finrank_div_card i
  simpa using hsq

end ComplexWitness

end FiniteFrame
