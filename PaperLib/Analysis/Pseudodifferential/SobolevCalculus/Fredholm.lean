module

public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Pseudodifferential.CompactOperator
import TauCeti.Analysis.Pseudodifferential.Symbol.Frequency

/-!
# Fredholm Stability and Index Invariance for Pseudodifferential Operators on Sobolev Spaces

This module applies the Rellich compactness of localized negative-order pseudodifferential
quantizations (`TauCeti.Symbol.isCompactOperator_inclusion_comp_quantizeSobolev`) and Atkinson's
compact-perturbation theory (`TauCeti.Analysis.Fredholm.CompactPerturbation`) to establish
Fredholmness and index stability for lower-order localized perturbations, negative-order
perturbations of the identity, left parametrices (finite-dimensional kernel and closed range),
two-sided parametrix pairs, and a concrete `ℝ¹` non-vacuity witness.

## Main declarations

* `TauCeti.Symbol.isFredholm_add_inclusion_comp_quantizeSobolev`,
  `TauCeti.Symbol.index_add_inclusion_comp_quantizeSobolev`
* `TauCeti.Symbol.isFredholm_one_add_inclusion_comp_quantizeSobolev`,
  `TauCeti.Symbol.index_one_add_inclusion_comp_quantizeSobolev`,
  `TauCeti.Symbol.finiteDimensional_ker_and_isClosed_range_of_quantizeSobolev_left_parametrix`
* `TauCeti.Symbol.isFredholm_of_quantizeSobolev_parametrix_pair`
* `TauCeti.Symbol.exists_nontrivial_fredholm_perturbation_witness`
-/

public section

noncomputable section

open scoped BesselPotentialSpace ContDiff

namespace TauCeti

namespace Symbol

section FredholmPerturb

variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]

/-- **Fredholm stability under lower-order localized perturbations.** Perturbing any Fredholm
operator `T : H^s →L[ℂ] H^{s - μ}` (into a finite-dimensional target fibre `W`) by a compactly
spatially supported symbol `c` of strictly lower order `μ' < μ` preserves Fredholmness. -/
theorem isFredholm_add_inclusion_comp_quantizeSobolev {μ μ' s : ℝ} (hμ : μ' < μ)
    {T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - μ}(CoordinateSpace n, W)}
    (hT : T.IsFredholm) (c : Symbol n V W μ') (hc : c.HasCompactSpatialSupport) :
    (T + BesselPotentialSpace.inclusion (by linarith : s - μ ≤ s - μ') ∘L
      c.quantizeSobolev hc s).IsFredholm :=
  hT.add_of_isCompactOperator (isCompactOperator_inclusion_comp_quantizeSobolev hc (by linarith))

/-- **Fredholm index invariance under lower-order localized perturbations.** Adding a compactly
spatially supported symbol `c` of strictly lower order `μ' < μ` leaves the Fredholm index of
`T : H^s →L[ℂ] H^{s - μ}` unchanged. -/
theorem index_add_inclusion_comp_quantizeSobolev {μ μ' s : ℝ} (hμ : μ' < μ)
    {T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - μ}(CoordinateSpace n, W)}
    (hT : T.IsFredholm) (c : Symbol n V W μ') (hc : c.HasCompactSpatialSupport) :
    (T + BesselPotentialSpace.inclusion (by linarith : s - μ ≤ s - μ') ∘L
      c.quantizeSobolev hc s).index = T.index :=
  ContinuousLinearMap.index_add_of_isCompactOperator hT
    (isCompactOperator_inclusion_comp_quantizeSobolev hc (by linarith))

end FredholmPerturb

section FredholmLeft

variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- **Fredholmness of compactly supported negative-order perturbations of `1`.** When `V` is
finite-dimensional and `b` has negative order `m < 0` and compact spatial support, `1 + K_b` is a
Fredholm operator on `H^s(CoordinateSpace n, V)`. -/
theorem isFredholm_one_add_inclusion_comp_quantizeSobolev {m : ℝ} (hm : m < 0)
    (b : Symbol n V V m) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    ContinuousLinearMap.IsFredholm
      (1 + BesselPotentialSpace.inclusion (by linarith : s ≤ s - m) ∘L
        b.quantizeSobolev hb s) :=
  isFredholm_one_add (isCompactOperator_inclusion_comp_quantizeSobolev hb (by linarith))

/-- **Zero index of compactly supported negative-order perturbations of `1`.** When `V` is
finite-dimensional and `b` has negative order `m < 0` and compact spatial support, `1 + K_b` has
Fredholm index `0` on `H^s(CoordinateSpace n, V)`. -/
theorem index_one_add_inclusion_comp_quantizeSobolev {m : ℝ} (hm : m < 0)
    (b : Symbol n V V m) (hb : b.HasCompactSpatialSupport) (s : ℝ) :
    ContinuousLinearMap.index
      (1 + BesselPotentialSpace.inclusion (by linarith : s ≤ s - m) ∘L b.quantizeSobolev hb s) =
      0 :=
  ContinuousLinearMap.index_one_add_eq_zero
    (isCompactOperator_inclusion_comp_quantizeSobolev hb (by linarith))

/-- **Finite-dimensional kernel and closed range from a negative-order left Sobolev parametrix.**
If `Q_L ∘ T - 1` is the Sobolev quantization of a compactly spatially supported symbol `b_L` of
negative order `m_L < 0` (with `V` finite-dimensional), then `ker T` is finite-dimensional and
`range T` is closed. -/
theorem finiteDimensional_ker_and_isClosed_range_of_quantizeSobolev_left_parametrix
    {μ mL s : ℝ} (hmL : mL < 0)
    {T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - μ}(CoordinateSpace n, W)}
    {QL : H^{s - μ}(CoordinateSpace n, W) →L[ℂ] H^{s}(CoordinateSpace n, V)}
    {bL : Symbol n V V mL} (hbL : bL.HasCompactSpatialSupport)
    (hL : QL ∘L T - 1 =
      BesselPotentialSpace.inclusion (by linarith : s ≤ s - mL) ∘L bL.quantizeSobolev hbL s) :
    FiniteDimensional ℂ (LinearMap.ker (T : H^{s}(CoordinateSpace n, V) →ₗ[ℂ]
        H^{s - μ}(CoordinateSpace n, W))) ∧
      IsClosed (LinearMap.range (T : H^{s}(CoordinateSpace n, V) →ₗ[ℂ]
        H^{s - μ}(CoordinateSpace n, W)) : Set H^{s - μ}(CoordinateSpace n, W)) := by
  have hcomp : IsCompactOperator (QL.comp T - 1 :
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V)) := by
    rw [show QL.comp T - 1 = QL ∘L T - 1 from rfl, hL]
    exact isCompactOperator_inclusion_comp_quantizeSobolev hbL (by linarith)
  exact ⟨T.finiteDimensional_ker_of_isCompactOperator_comp_sub_one hcomp,
    T.isClosed_range_of_isCompactOperator_comp_sub_one hcomp⟩

end FredholmLeft

section FredholmPair

variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] [FiniteDimensional ℂ W]

/-- **Fredholmness from a two-sided negative-order Sobolev parametrix pair.** If both
`Q_L ∘ T - 1` and `T ∘ Q_R - 1` are quantizations of compactly spatially supported symbols of
negative orders `m_L < 0` and `m_R < 0` between finite-dimensional complex Hilbert fibres, then
`T` is Fredholm. -/
theorem isFredholm_of_quantizeSobolev_parametrix_pair
    {μ mL mR s : ℝ} (hmL : mL < 0) (hmR : mR < 0)
    {T : H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s - μ}(CoordinateSpace n, W)}
    {QL QR : H^{s - μ}(CoordinateSpace n, W) →L[ℂ] H^{s}(CoordinateSpace n, V)}
    {bL : Symbol n V V mL} (hbL : bL.HasCompactSpatialSupport)
    {bR : Symbol n W W mR} (hbR : bR.HasCompactSpatialSupport)
    (hL : QL ∘L T - 1 =
      BesselPotentialSpace.inclusion (by linarith : s ≤ s - mL) ∘L bL.quantizeSobolev hbL s)
    (hR : T ∘L QR - 1 =
      BesselPotentialSpace.inclusion (by linarith : s - μ ≤ s - μ - mR) ∘L
        bR.quantizeSobolev hbR (s - μ)) :
    T.IsFredholm := by
  have hcompL : IsCompactOperator (QL.comp T - 1 :
      H^{s}(CoordinateSpace n, V) →L[ℂ] H^{s}(CoordinateSpace n, V)) := by
    rw [show QL.comp T - 1 = QL ∘L T - 1 from rfl, hL]
    exact isCompactOperator_inclusion_comp_quantizeSobolev hbL (by linarith)
  have hcompR : IsCompactOperator (T.comp QR - 1 :
      H^{s - μ}(CoordinateSpace n, W) →L[ℂ] H^{s - μ}(CoordinateSpace n, W)) := by
    rw [show T.comp QR - 1 = T ∘L QR - 1 from rfl, hR]
    exact isCompactOperator_inclusion_comp_quantizeSobolev hbR (by linarith)
  exact .of_finite_ker_coker T
    (T.finiteDimensional_ker_of_isCompactOperator_comp_sub_one hcompL)
    (T.cofg_range_of_isCompactOperator_comp_sub_one hcompR)

end FredholmPair

/-- **Non-vacuity witness for negative-order Fredholm perturbations on `ℝ¹`.** There exists a
nonzero compactly spatially supported symbol `b ∈ S^{-1}_{1,0}(ℝ¹; ℂ, ℂ)` whose Sobolev
perturbation `1 + K_b` on `H^{0}(ℝ¹, ℂ)` is Fredholm of index `0`. -/
theorem exists_nontrivial_fredholm_perturbation_witness :
    ∃ (b : Symbol 1 ℂ ℂ (-1)) (hb : b.HasCompactSpatialSupport),
      b ≠ 0 ∧
      ContinuousLinearMap.IsFredholm
        (1 + BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - -1) ∘L
          b.quantizeSobolev hb 0) ∧
      ContinuousLinearMap.index
        (1 + BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - -1) ∘L
          b.quantizeSobolev hb 0) = 0 := by
  let χ : ContDiffBump (0 : CoordinateSpace 1) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : CoordinateSpace 1 → ℂ →L[ℂ] ℂ :=
    fun x ↦ (χ x : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hf : ContDiff ℝ ∞ f :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).smul contDiff_const
  let b : Symbol 1 ℂ ℂ (-1) :=
    inclusion (by simp) ((ofSpatial f hf).comp (besselPotential (-1)))
  have hb_supp : b.HasCompactSpatialSupport := by
    refine (((hasCompactSpatialSupport_ofSpatial_iff hf).2 ?_).comp_right _).inclusion _
    exact (χ.hasCompactSupport.comp_left Complex.ofReal_zero).smul_right
  have hb_ne : b ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun (congrFun (congrArg Symbol.coefficient h0) (0, 0)) (1 : ℂ)
    have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self one_pos.le)
    simp only [b, coefficient_inclusion, coefficient_comp, coefficient_ofSpatial,
      coefficient_besselPotential, coefficient_zero, Pi.zero_apply, f, hχ0, Complex.ofReal_one,
      one_smul, smul_zero, norm_zero, sq, mul_zero, add_zero, Real.one_rpow,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_apply] at h1
    exact one_ne_zero h1
  exact ⟨b, hb_supp, hb_ne,
    isFredholm_one_add_inclusion_comp_quantizeSobolev (by norm_num) b hb_supp 0,
    index_one_add_inclusion_comp_quantizeSobolev (by norm_num) b hb_supp 0⟩

end Symbol

end TauCeti
