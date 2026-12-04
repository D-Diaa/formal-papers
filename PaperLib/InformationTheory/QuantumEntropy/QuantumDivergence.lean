/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumFidelity
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Analysis.Matrix.SchattenDuhamel
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Quantum Rényi Divergences, Gentle Measurement, and Matrix Cauchy–Schwarz

For finite-dimensional matrix algebras `Matrix m m 𝕜` over `[RCLike 𝕜]` (`ℝ` or `ℂ`), this module
develops the operational divergences and matrix norm inequalities of one-shot quantum information
theory on top of `PaperLib.InformationTheory.QuantumEntropy.QuantumFidelity`:

1. **Rényi-2, max, smooth max, and hypothesis-testing divergences**:
   `Matrix.renyiTwoDivergence` (`_of_ker_le`, `_of_not_ker_le`, `_zero_left`),
   `Matrix.renyiMaxDivergence` (`_of_ker_le`, `_of_not_ker_le`, `_zero_left`,
   `Matrix.renyiMaxDivergence_eq_top_iff`, `Matrix.PosSemidef.renyiMaxDivergence_le_coe_iff`,
   `Matrix.IsSubnormalizedDensity.renyiTwoDivergence_le_renyiMaxDivergence`),
   `Matrix.smoothRenyiMaxDivergence` (`_def`, compactness attainment
   `Matrix.exists_isSubnormalizedDensity_renyiMaxDivergence_eq`), and
   `Matrix.hypothesisTestingBeta` (`_def`, `Matrix.PosSemidef.hypothesisTestingBeta_nonneg`,
   `Matrix.IsDensityMatrix.hypothesisTestingBeta_le_one`) /
   `Matrix.hypothesisTestingDivergence` (`_def`).
2. **Gentle measurement, Dupuis operator inequality, and matrix weighted Cauchy–Schwarz**:
   `Matrix.gentleMeasurement_le` and `Matrix.gentleMeasurement_lt`, Dupuis's bipartite operator
   inequality `Matrix.PosSemidef.le_card_smul_one_kronecker` (`ρ ≤ |m| (1 ⊗ Tr₁ ρ)`), and the
   matrix weighted Cauchy–Schwarz inequalities
   `Matrix.schattenNorm_one_le_sqrt_trace_mul_schattenNorm_two_sandwich` and
   `Matrix.schattenNorm_one_le_schattenNorm_two_sandwich`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Matrix

private lemma dotProduct_mulVec_eq_ofReal_re_of_isHermitian {𝕜 m : Type*}
    [RCLike 𝕜] [Fintype m] {A : Matrix m m 𝕜} (hA : A.IsHermitian) (x : m → 𝕜) :
    star x ⬝ᵥ (A *ᵥ x) = ((RCLike.re (star x ⬝ᵥ (A *ᵥ x)) : ℝ) : 𝕜) := by
  refine RCLike.ext (by simp) ?_
  rw [RCLike.ofReal_im, ← RCLike.conj_eq_iff_im]
  have hst : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    calc star (star x ⬝ᵥ (A *ᵥ x))
        = star (A *ᵥ x) ⬝ᵥ x := (star_dotProduct (A *ᵥ x) x).symm
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [star_mulVec]
      _ = star x ⬝ᵥ (A *ᵥ x) := by rw [hA.eq, dotProduct_mulVec]
  simpa using hst

private lemma posSemidef_sub_of_re_dotProduct_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A B : Matrix m m 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hle : ∀ x : m → 𝕜,
      RCLike.re (star x ⬝ᵥ (B *ᵥ x)) ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x))) :
    (A - B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.sub hB) fun x ↦ ?_
  rw [sub_mulVec, dotProduct_sub, dotProduct_mulVec_eq_ofReal_re_of_isHermitian hA x,
    dotProduct_mulVec_eq_ofReal_re_of_isHermitian hB x, ← RCLike.ofReal_sub]
  exact RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr (hle x))

private lemma eigenvalues_le_of_posSemidef_smul_one_sub {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {W : Matrix m m 𝕜} (hW : W.IsHermitian) {c : ℝ}
    (hc : (c • (1 : Matrix m m 𝕜) - W).PosSemidef) (i : m) : hW.eigenvalues i ≤ c := by
  let u := hW.eigenvectorBasis i
  have hdot := hc.dotProduct_mulVec_nonneg (⇑u)
  have huu : star ⇑u ⬝ᵥ ⇑u = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact hW.eigenvectorBasis.inner_eq_one i
  rw [sub_mulVec, smul_mulVec, one_mulVec, hW.mulVec_eigenvectorBasis i, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
    huu, mul_one, mul_one, ← RCLike.ofReal_sub, RCLike.ofReal_nonneg, sub_nonneg] at hdot
  exact hdot

private lemma re_trace_mul_nonneg {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {A B : Matrix m m 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ RCLike.re (A * B).trace := by
  classical
  have hsA : (CFC.sqrt A).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have htr : RCLike.re (A * B).trace = RCLike.re (CFC.sqrt A * B * CFC.sqrt A).trace := by
    conv_lhs => rw [← CFC.sqrt_mul_sqrt_self A hA.nonneg]
    rw [Matrix.mul_assoc (CFC.sqrt A), trace_mul_comm (CFC.sqrt A), Matrix.mul_assoc]
  have hpsd := hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  rw [hsA.eq] at hpsd
  rw [htr]
  exact hpsd.re_trace_nonneg

private lemma rpow_neg_half_mul_self_mul_rpow_neg_half {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {β : Matrix m m 𝕜} (hβ : β.PosSemidef) :
    β ^ (-(1 / 2 : ℝ)) * β * β ^ (-(1 / 2 : ℝ)) = β.hermitianRangeProj := by
  have hβ12 : β ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) = β := by
    rw [hβ.rpow_mul_rpow_of_pos (by norm_num) (by norm_num)]
    norm_num
    exact CFC.rpow_one (ha := hβ.nonneg)
  calc β ^ (-(1 / 2 : ℝ)) * β * β ^ (-(1 / 2 : ℝ))
      = β ^ (-(1 / 2 : ℝ)) * (β ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ)) * β ^ (-(1 / 2 : ℝ)) := by
        rw [hβ12]
    _ = (β ^ (-(1 / 2 : ℝ)) * β ^ (1 / 2 : ℝ)) * (β ^ (1 / 2 : ℝ) * β ^ (-(1 / 2 : ℝ))) := by
        simp only [Matrix.mul_assoc]
    _ = β.hermitianRangeProj := by
        rw [hβ.rpow_neg_mul_rpow_eq_hermitianRangeProj (by norm_num),
          hβ.rpow_mul_rpow_neg_eq_hermitianRangeProj (by norm_num), hermitianRangeProj_mul_self]

private lemma posSemidef_sandwich_eq_self_of_ker_le {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    [DecidableEq m] {α β : Matrix m m 𝕜} (hα : α.PosSemidef) (hβ : β.PosSemidef)
    (hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin) {r : ℝ} (hr : r ≠ 0) :
    β ^ r * (β ^ (-r) * α * β ^ (-r)) * β ^ r = α := by
  have hL : β.hermitianRangeProj * α = α :=
    (hα.ker_le_iff_hermitianRangeProj_mul_eq hβ).mp hker
  have hR : α * β.hermitianRangeProj = α :=
    (hβ.isHermitian.ker_le_iff_mul_hermitianRangeProj_eq α).mp hker
  calc β ^ r * (β ^ (-r) * α * β ^ (-r)) * β ^ r
      = (β ^ r * β ^ (-r)) * α * (β ^ (-r) * β ^ r) := by simp only [Matrix.mul_assoc]
    _ = β.hermitianRangeProj * α * β.hermitianRangeProj := by
        rw [hβ.rpow_mul_rpow_neg_eq_hermitianRangeProj hr,
          hβ.rpow_neg_mul_rpow_eq_hermitianRangeProj hr]
    _ = α := by rw [hL, hR]

private lemma posSemidef_sandwich_ne_zero {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]
    {α β : Matrix m m 𝕜} (hα : α.PosSemidef) (hβ : β.PosSemidef)
    (hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin) (hα_ne : α ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    β ^ (-r) * α * β ^ (-r) ≠ 0 := by
  intro hZ0
  have heq := posSemidef_sandwich_eq_self_of_ker_le hα hβ hker hr
  rw [hZ0, Matrix.mul_zero, Matrix.zero_mul] at heq
  exact hα_ne heq.symm

private lemma continuous_schattenNorm_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] :
    Continuous (fun A : Matrix m m 𝕜 ↦ schattenNorm 1 A) := by
  refine continuous_iff_continuousAt.mpr fun A ↦ Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  let C : ℝ := (Fintype.card m : ℝ) + 1
  have hC : 0 < C := by positivity
  have hcont : ∀ᶠ B in 𝓝 A,
      dist (toEuclideanCLM (𝕜 := 𝕜) B) (toEuclideanCLM (𝕜 := 𝕜) A) < δ / C :=
    Metric.tendsto_nhds.mp (continuous_toEuclideanCLM (ι := m) (𝕜 := 𝕜)).continuousAt
      (δ / C) (div_pos hδ hC)
  refine hcont.mono fun B hB ↦ ?_
  have hcard : schattenNorm 1 (B - A) ≤
      (Fintype.card m : ℝ) * ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖ := by
    open scoped Matrix.Norms.L2Operator in
    have hsc := schattenNorm_le_card_rpow_mul_l2_opNorm one_pos (B - A)
    open scoped Matrix.Norms.L2Operator in
    rwa [div_one, Real.rpow_one, ← l2_opNorm_toEuclideanCLM (𝕜 := 𝕜) (B - A)] at hsc
  have hdist : ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖ < δ / C := by
    simpa [dist_eq_norm, map_sub] using hB
  have htri1 : schattenNorm 1 B - schattenNorm 1 A ≤ schattenNorm 1 (B - A) := by
    have h := schattenNorm_add_le (le_refl (1 : ℝ)) (B - A) A
    rw [sub_add_cancel] at h
    linarith
  have htri2 : schattenNorm 1 A - schattenNorm 1 B ≤ schattenNorm 1 (B - A) := by
    have h := schattenNorm_add_le (le_refl (1 : ℝ)) (A - B) B
    rw [sub_add_cancel, show A - B = (-1 : 𝕜) • (B - A) by ext; simp,
      schattenNorm_smul one_pos, norm_neg, norm_one, one_mul] at h
    linarith
  have hlt : (Fintype.card m : ℝ) * ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖ < δ := by
    calc (Fintype.card m : ℝ) * ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖
        ≤ C * ‖toEuclideanCLM (𝕜 := 𝕜) (B - A)‖ := by gcongr; linarith
      _ < C * (δ / C) := mul_lt_mul_of_pos_left hdist hC
      _ = δ := mul_div_cancel₀ δ hC.ne'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### 1. Rényi-2, Max, Smooth Max, and Hypothesis-Testing Divergences -/

section Divergences

open scoped Matrix.Norms.L2Operator

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- The **Rényi-2 divergence** `D_2(α ‖ β) := 2 * log₂ ‖β^{-1/4} α β^{-1/4}‖₂` when
`ker β ≤ ker α` (`⊥` at `α = 0`, `⊤` when support inclusion fails). -/
def renyiTwoDivergence (α β : Matrix m m 𝕜) : EReal := by
  classical
  exact if LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin then
    if α = 0 then ⊥
    else ((2 * Real.logb 2 (schattenNorm 2
      (β ^ (-(1 / 4 : ℝ)) * α * β ^ (-(1 / 4 : ℝ)))) : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `Matrix.renyiTwoDivergence` under support inclusion (`α ≠ 0`). -/
theorem renyiTwoDivergence_of_ker_le {α β : Matrix m m 𝕜}
    (hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin) (hα : α ≠ 0) :
    renyiTwoDivergence α β =
      ((2 * Real.logb 2 (schattenNorm 2
        (β ^ (-(1 / 4 : ℝ)) * α * β ^ (-(1 / 4 : ℝ)))) : ℝ) : EReal) := by
  classical
  simp [renyiTwoDivergence, hker, hα]

/-- When `ker β ≰ ker α`, `renyiTwoDivergence α β = ⊤`. -/
theorem renyiTwoDivergence_of_not_ker_le {α β : Matrix m m 𝕜}
    (hker : ¬ LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin) :
    renyiTwoDivergence α β = ⊤ := by
  classical
  simp [renyiTwoDivergence, hker]

/-- `renyiTwoDivergence 0 β = ⊥`. -/
@[simp] theorem renyiTwoDivergence_zero_left (β : Matrix m m 𝕜) :
    renyiTwoDivergence (0 : Matrix m m 𝕜) β = ⊥ := by
  classical
  simp [renyiTwoDivergence]

/-- The **max-relative entropy (Rényi-∞ divergence)** `D_∞(α ‖ β) := log₂ ‖β^{-1/2} α β^{-1/2}‖`
when `ker β ≤ ker α` (`⊥` at `α = 0`, `⊤` when support inclusion fails). -/
def renyiMaxDivergence (α β : Matrix m m 𝕜) : EReal := by
  classical
  exact if LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin then
    if α = 0 then ⊥
    else ((Real.logb 2 ‖β ^ (-(1 / 2 : ℝ)) * α * β ^ (-(1 / 2 : ℝ))‖ : ℝ) : EReal)
  else ⊤

/-- Definitional unfolding of `Matrix.renyiMaxDivergence` under support inclusion (`α ≠ 0`). -/
theorem renyiMaxDivergence_of_ker_le {α β : Matrix m m 𝕜}
    (hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin) (hα : α ≠ 0) :
    renyiMaxDivergence α β =
      ((Real.logb 2 ‖β ^ (-(1 / 2 : ℝ)) * α * β ^ (-(1 / 2 : ℝ))‖ : ℝ) : EReal) := by
  classical
  simp [renyiMaxDivergence, hker, hα]

/-- When `ker β ≰ ker α`, `renyiMaxDivergence α β = ⊤`. -/
theorem renyiMaxDivergence_of_not_ker_le {α β : Matrix m m 𝕜}
    (hker : ¬ LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin) :
    renyiMaxDivergence α β = ⊤ := by
  classical
  simp [renyiMaxDivergence, hker]

/-- `renyiMaxDivergence 0 β = ⊥`. -/
@[simp] theorem renyiMaxDivergence_zero_left (β : Matrix m m 𝕜) :
    renyiMaxDivergence (0 : Matrix m m 𝕜) β = ⊥ := by
  classical
  simp [renyiMaxDivergence]

/-- Exact characterization `renyiMaxDivergence α β = ⊤`. -/
theorem renyiMaxDivergence_eq_top_iff {α β : Matrix m m 𝕜} :
    renyiMaxDivergence α β = ⊤ ↔ ¬ LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin := by
  classical
  rcases eq_or_ne α 0 with rfl | hne
  · simp
  · by_cases hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin
    · simp [renyiMaxDivergence_of_ker_le hker hne, hker, EReal.coe_ne_top]
    · simp [renyiMaxDivergence_of_not_ker_le hker, hker]

private lemma posSemidef_l2_opNorm_smul_one_sub {W : Matrix m m 𝕜} (hW : W.PosSemidef) :
    ((‖W‖ : ℝ) • (1 : Matrix m m 𝕜) - W).PosSemidef := by
  refine posSemidef_sub_of_re_dotProduct_le
    (isHermitian_one.smul (IsSelfAdjoint.all ‖W‖)) hW.isHermitian fun x ↦ ?_
  let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 x
  let b := hW.isHermitian.eigenvectorBasis
  have hnorm (i : m) : hW.isHermitian.eigenvalues i ≤ ‖W‖ := by
    have hle := norm_le_pi_norm hW.isHermitian.eigenvalues i
    rw [hW.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_of_nonneg (hW.eigenvalues_nonneg i)] using hle
  have hW_id : W = cfc (id : ℝ → ℝ) W := (cfc_id' ℝ W hW.isHermitian.isSelfAdjoint).symm
  have heq1 : RCLike.re (star x ⬝ᵥ (W *ᵥ x)) =
      ∑ i : m, hW.isHermitian.eigenvalues i * ‖⟪b i, y⟫_𝕜‖ ^ 2 := by
    have hi : RCLike.re ⟪(cfc (id : ℝ → ℝ) W).toEuclideanLin y, y⟫_𝕜 =
        RCLike.re (star x ⬝ᵥ (W *ᵥ x)) := by
      rw [← hW_id]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply, y]
      rw [dotProduct_comm, star_dotProduct, RCLike.star_def, RCLike.conj_re]
    rw [← hi]
    simpa only [id_eq] using re_inner_toEuclideanLin_cfc_eq_sum hW.isHermitian (id : ℝ → ℝ) y
  have heq2 : RCLike.re (star x ⬝ᵥ ((‖W‖ • (1 : Matrix m m 𝕜)) *ᵥ x)) =
      ‖W‖ * ∑ i : m, ‖⟪b i, y⟫_𝕜‖ ^ 2 := by
    rw [smul_mulVec, one_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul,
      RCLike.re_ofReal_mul, b.sum_sq_norm_inner_right y, EuclideanSpace.norm_sq_eq, dotProduct,
      map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [heq1, heq2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hnorm i) (sq_nonneg _)

/-- **Loewner characterization of `D_∞`**: for positive semidefinite `α, β` and `r : ℝ`,
`renyiMaxDivergence α β ≤ r ↔ α ≤ 2^r • β` (as `(((2 : ℝ) ^ r : ℝ) • β - α).PosSemidef`). -/
theorem PosSemidef.renyiMaxDivergence_le_coe_iff {α β : Matrix m m 𝕜}
    (hα : α.PosSemidef) (hβ : β.PosSemidef) (r : ℝ) :
    renyiMaxDivergence α β ≤ (r : EReal) ↔ (((2 : ℝ) ^ r : ℝ) • β - α).PosSemidef := by
  have h2r : 0 < (2 : ℝ) ^ r := by positivity
  rcases eq_or_ne α 0 with rfl | hne
  · simp [h2r.le, hβ.smul]
  · let W : Matrix m m 𝕜 := β ^ (-(1 / 2 : ℝ)) * α * β ^ (-(1 / 2 : ℝ))
    have hs_neg : (β ^ (-(1 / 2 : ℝ))).IsHermitian := (posSemidef_rpow β _).isHermitian
    have hW_psd : W.PosSemidef := by
      simpa only [W, hs_neg.eq] using hα.mul_mul_conjTranspose_same (β ^ (-(1 / 2 : ℝ)))
    have hβ12 : β ^ (1 / 2 : ℝ) * β ^ (1 / 2 : ℝ) = β := by
      rw [hβ.rpow_mul_rpow_of_pos (by norm_num) (by norm_num)]
      norm_num
      exact CFC.rpow_one (ha := hβ.nonneg)
    constructor
    · intro hle
      have hne_top : renyiMaxDivergence α β ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top r) hle
      have hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin :=
        not_not.mp (renyiMaxDivergence_eq_top_iff.not.mp hne_top)
      rw [renyiMaxDivergence_of_ker_le hker hne, EReal.coe_le_coe_iff] at hle
      have hW_ne : W ≠ 0 := posSemidef_sandwich_ne_zero hα hβ hker hne (by norm_num)
      have hnorm : ‖W‖ ≤ (2 : ℝ) ^ r := by
        have h1 : Real.log ‖W‖ ≤ r * Real.log 2 := by
          rw [Real.logb] at hle
          exact (div_le_iff₀ (Real.log_pos one_lt_two)).mp hle
        rwa [← Real.log_rpow zero_lt_two,
          Real.log_le_log_iff (norm_pos_iff.mpr hW_ne) h2r] at h1
      have hW_le : (((2 : ℝ) ^ r : ℝ) • (1 : Matrix m m 𝕜) - W).PosSemidef := by
        have hsum : ((2 : ℝ) ^ r : ℝ) • (1 : Matrix m m 𝕜) - W =
            ((2 : ℝ) ^ r - ‖W‖) • (1 : Matrix m m 𝕜) + (‖W‖ • (1 : Matrix m m 𝕜) - W) := by
          rw [sub_smul]; abel
        rw [hsum]
        exact (PosSemidef.one.smul (sub_nonneg.mpr hnorm)).add
          (posSemidef_l2_opNorm_smul_one_sub hW_psd)
      have hs12 : (β ^ (1 / 2 : ℝ)).IsHermitian := (posSemidef_rpow β _).isHermitian
      have hconj := hW_le.mul_mul_conjTranspose_same (β ^ (1 / 2 : ℝ))
      rw [hs12.eq] at hconj
      have heq_conj : β ^ (1 / 2 : ℝ) * (((2 : ℝ) ^ r : ℝ) • (1 : Matrix m m 𝕜) - W) *
          β ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ r : ℝ) • β - α := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          hβ12, posSemidef_sandwich_eq_self_of_ker_le hα hβ hker (by norm_num)]
      rwa [heq_conj] at hconj
    · intro hloew
      have hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin := by
        intro v hv
        have hv' : (((2 : ℝ) ^ r : ℝ) • β) *ᵥ v = 0 := by
          rw [smul_mulVec]; change (2 : ℝ) ^ r • (β *ᵥ v) = 0
          rw [show β *ᵥ v = 0 from hv, smul_zero]
        exact hα.mulVec_eq_zero_of_posSemidef_sub hloew hv'
      rw [renyiMaxDivergence_of_ker_le hker hne, EReal.coe_le_coe_iff]
      have hconj := hloew.mul_mul_conjTranspose_same (β ^ (-(1 / 2 : ℝ)))
      rw [hs_neg.eq] at hconj
      have hP_le : ((1 : Matrix m m 𝕜) - β.hermitianRangeProj).PosSemidef := by
        have h1P : ((1 : Matrix m m 𝕜) - β.hermitianRangeProj).IsHermitian :=
          isHermitian_one.sub (isHermitian_hermitianRangeProj β)
        have hsq : (1 - β.hermitianRangeProj)ᴴ * (1 - β.hermitianRangeProj) =
            1 - β.hermitianRangeProj := by
          rw [h1P.eq, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
            hermitianRangeProj_mul_self]
          abel
        rw [← hsq]
        exact posSemidef_conjTranspose_mul_self _
      have hW_le_1 : (((2 : ℝ) ^ r : ℝ) • (1 : Matrix m m 𝕜) - W).PosSemidef := by
        have hdiff : ((2 : ℝ) ^ r : ℝ) • (1 : Matrix m m 𝕜) - W =
            ((2 : ℝ) ^ r : ℝ) • (1 - β.hermitianRangeProj) +
              β ^ (-(1 / 2 : ℝ)) * (((2 : ℝ) ^ r : ℝ) • β - α) * β ^ (-(1 / 2 : ℝ)) := by
          rw [← rpow_neg_half_mul_self_mul_rpow_neg_half hβ, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_sub]
          dsimp only [W]; abel
        rw [hdiff]
        exact (hP_le.smul h2r.le).add hconj
      have hW_norm : ‖W‖ ≤ (2 : ℝ) ^ r := by
        rw [hW_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
        refine (pi_norm_le_iff_of_nonneg h2r.le).mpr fun i ↦ ?_
        rw [Real.norm_of_nonneg (hW_psd.eigenvalues_nonneg i)]
        exact eigenvalues_le_of_posSemidef_smul_one_sub hW_psd.isHermitian hW_le_1 i
      have hW_ne : W ≠ 0 := posSemidef_sandwich_ne_zero hα hβ hker hne (by norm_num)
      rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
      have hlog := Real.log_le_log (norm_pos_iff.mpr hW_ne) hW_norm
      rwa [Real.log_rpow zero_lt_two] at hlog

/-- For subnormalized `α` and positive semidefinite `β`, `D_2(α ‖ β) ≤ D_∞(α ‖ β)`. -/
theorem IsSubnormalizedDensity.renyiTwoDivergence_le_renyiMaxDivergence
    {α β : Matrix m m 𝕜} (hα : α.IsSubnormalizedDensity) (hβ : β.PosSemidef) :
    renyiTwoDivergence α β ≤ renyiMaxDivergence α β := by
  by_cases hker : LinearMap.ker β.mulVecLin ≤ LinearMap.ker α.mulVecLin
  swap
  · rw [renyiTwoDivergence_of_not_ker_le hker, renyiMaxDivergence_of_not_ker_le hker]
  rcases eq_or_ne α 0 with rfl | hne
  · simp
  · rw [renyiTwoDivergence_of_ker_le hker hne, renyiMaxDivergence_of_ker_le hker hne,
      EReal.coe_le_coe_iff]
    let Z : Matrix m m 𝕜 := β ^ (-(1 / 4 : ℝ)) * α * β ^ (-(1 / 4 : ℝ))
    let W : Matrix m m 𝕜 := β ^ (-(1 / 2 : ℝ)) * α * β ^ (-(1 / 2 : ℝ))
    have hZ_ne : Z ≠ 0 := posSemidef_sandwich_ne_zero hα.posSemidef hβ hker hne (by norm_num)
    have hW_ne : W ≠ 0 := posSemidef_sandwich_ne_zero hα.posSemidef hβ hker hne (by norm_num)
    have hZ_pos : 0 < schattenNorm 2 Z :=
      lt_of_le_of_ne (schattenNorm_nonneg 2 Z)
        (Ne.symm ((schattenNorm_eq_zero_iff two_pos).not.mpr hZ_ne))
    have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
    have hW_psd : W.PosSemidef := by
      have hs : (β ^ (-(1 / 2 : ℝ))).IsHermitian := (posSemidef_rpow β _).isHermitian
      simpa only [W, hs.eq] using hα.posSemidef.mul_mul_conjTranspose_same (β ^ (-(1 / 2 : ℝ)))
    have hZ_herm : Z.IsHermitian := by
      have hs : (β ^ (-(1 / 4 : ℝ))).IsHermitian := (posSemidef_rpow β _).isHermitian
      simpa only [Z, hs.eq] using
        (hα.posSemidef.mul_mul_conjTranspose_same (β ^ (-(1 / 4 : ℝ)))).isHermitian
    have hloew : (‖W‖ • β - α).PosSemidef := by
      have hD_le := (hα.posSemidef.renyiMaxDivergence_le_coe_iff hβ (Real.logb 2 ‖W‖)).mp
        (by rw [renyiMaxDivergence_of_ker_le hker hne])
      rwa [Real.rpow_logb zero_lt_two (by norm_num) hW_pos] at hD_le
    have hZ2 : schattenNorm 2 Z ^ 2 = RCLike.re (W * α).trace := by
      rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hZ_herm.eq]
      have hneg14 : β ^ (-(1 / 4 : ℝ)) * β ^ (-(1 / 4 : ℝ)) = β ^ (-(1 / 2 : ℝ)) := by
        rw [hβ.rpow_mul_rpow_of_neg (by norm_num) (by norm_num)]; norm_num
      have hZZ : (Z * Z).trace = (W * α).trace := by
        let A : Matrix m m 𝕜 := β ^ (-(1 / 4 : ℝ))
        calc (Z * Z).trace
            = ((A * α * A * A * α) * A).trace := by
              dsimp only [Z, A]; simp only [Matrix.mul_assoc]
          _ = (A * (A * α * A * A * α)).trace := trace_mul_comm _ A
          _ = ((A * A) * α * (A * A) * α).trace := by simp only [Matrix.mul_assoc]
          _ = (W * α).trace := by dsimp only [A, W]; rw [hneg14]
      rw [hZZ]
    have hWβ : (W * β).trace = α.trace := by
      have hP_α : α * β.hermitianRangeProj = α :=
        (hβ.isHermitian.ker_le_iff_mul_hermitianRangeProj_eq α).mp hker
      calc (W * β).trace
          = (β ^ (-(1 / 2 : ℝ)) * (α * β ^ (-(1 / 2 : ℝ)) * β)).trace := by
            dsimp only [W]; simp only [Matrix.mul_assoc]
        _ = (α * (β ^ (-(1 / 2 : ℝ)) * β * β ^ (-(1 / 2 : ℝ)))).trace := by
            rw [trace_mul_comm (β ^ (-(1 / 2 : ℝ)))]; simp only [Matrix.mul_assoc]
        _ = (α * β.hermitianRangeProj).trace := by
            rw [rpow_neg_half_mul_self_mul_rpow_neg_half hβ]
        _ = α.trace := by rw [hP_α]
    have hdiff_nonneg := re_trace_mul_nonneg hW_psd hloew
    have hexp : (W * (‖W‖ • β - α)).trace = (‖W‖ : 𝕜) * α.trace - (W * α).trace := by
      rw [Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, hWβ, RCLike.real_smul_eq_coe_mul]
    rw [hexp, map_sub, RCLike.re_ofReal_mul] at hdiff_nonneg
    have hZ2_le : schattenNorm 2 Z ^ 2 ≤ ‖W‖ := by
      calc schattenNorm 2 Z ^ 2
          = RCLike.re (W * α).trace := hZ2
        _ ≤ ‖W‖ * RCLike.re α.trace := by linarith
        _ ≤ ‖W‖ * 1 := mul_le_mul_of_nonneg_left hα.re_trace_le_one hW_pos.le
        _ = ‖W‖ := mul_one _
    rw [Real.logb, Real.logb, mul_div_assoc', div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
    calc 2 * Real.log (schattenNorm 2 Z)
        = Real.log (schattenNorm 2 Z ^ 2) := by rw [Real.log_pow]; norm_num
      _ ≤ Real.log ‖W‖ := Real.log_le_log (sq_pos_of_pos hZ_pos) hZ2_le

end Divergences

private lemma antitone_smul_sub_posSemidef {𝕜 m : Type*} [RCLike 𝕜] {β α' : Matrix m m 𝕜}
    (hβ : β.PosSemidef) {r₁ r₂ : ℝ} (hle_r : r₁ ≤ r₂)
    (hpsd : (((2 : ℝ) ^ r₁ : ℝ) • β - α').PosSemidef) :
    (((2 : ℝ) ^ r₂ : ℝ) • β - α').PosSemidef := by
  have hpow : (2 : ℝ) ^ r₁ ≤ (2 : ℝ) ^ r₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle_r
  have heq : ((2 : ℝ) ^ r₂ : ℝ) • β - α' =
      ((2 : ℝ) ^ r₂ - (2 : ℝ) ^ r₁) • β + (((2 : ℝ) ^ r₁ : ℝ) • β - α') := by
    rw [sub_smul]; abel
  rw [heq]
  exact (hβ.smul (sub_nonneg.mpr hpow)).add hpsd

section SmoothAndHypothesisTesting

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- **Smooth max-relative entropy** `D_∞^ε(α ‖ β)`: infimum of `D_∞(α' ‖ β)` over all
subnormalized density matrices `α'` satisfying `‖α' - α‖₁ ≤ ε * re Tr(α)`. -/
def smoothRenyiMaxDivergence (ε : ℝ) (α β : Matrix m m 𝕜) : EReal :=
  sInf { renyiMaxDivergence α' β | (α' : Matrix m m 𝕜)
    (_ : α'.IsSubnormalizedDensity ∧ schattenNorm 1 (α' - α) ≤ ε * RCLike.re α.trace) }

/-- Definitional unfolding of `Matrix.smoothRenyiMaxDivergence`. -/
theorem smoothRenyiMaxDivergence_def (ε : ℝ) (α β : Matrix m m 𝕜) :
    smoothRenyiMaxDivergence ε α β =
      sInf { renyiMaxDivergence α' β | (α' : Matrix m m 𝕜)
        (_ : α'.IsSubnormalizedDensity ∧ schattenNorm 1 (α' - α) ≤ ε * RCLike.re α.trace) } :=
  rfl

/-- **Compactness attainment for `smoothRenyiMaxDivergence`**: whenever `α` is subnormalized,
`β ≥ 0`, and `ε ≥ 0`, there exists a subnormalized density matrix `α'` in the `ε`-ball
around `α` attaining `D_∞(α' ‖ β) = D_∞^ε(α ‖ β)`. -/
theorem exists_isSubnormalizedDensity_renyiMaxDivergence_eq
    {ε : ℝ} (hε : 0 ≤ ε) {α β : Matrix m m 𝕜}
    (hα : α.IsSubnormalizedDensity) (hβ : β.PosSemidef) :
    ∃ α' : Matrix m m 𝕜,
      α'.IsSubnormalizedDensity ∧
      schattenNorm 1 (α' - α) ≤ ε * RCLike.re α.trace ∧
      renyiMaxDivergence α' β = smoothRenyiMaxDivergence ε α β := by
  let S : Set (Matrix m m 𝕜) :=
    {α' | α'.IsSubnormalizedDensity ∧ schattenNorm 1 (α' - α) ≤ ε * RCLike.re α.trace}
  have hαS : α ∈ S := ⟨hα, by
    rw [sub_self, schattenNorm_zero one_pos]; exact mul_nonneg hε hα.re_trace_nonneg⟩
  have hball_closed :
      IsClosed {α' : Matrix m m 𝕜 | schattenNorm 1 (α' - α) ≤ ε * RCLike.re α.trace} :=
    isClosed_le (continuous_schattenNorm_one.comp (continuous_id.sub continuous_const))
      continuous_const
  have hS_compact : IsCompact S := isCompact_setOf_isSubnormalizedDensity.inter_right hball_closed
  have hS_closed : IsClosed S := hS_compact.isClosed
  set val := smoothRenyiMaxDivergence ε α β
  have hsub_closed (r : ℝ) :
      IsClosed {α' : Matrix m m 𝕜 | (((2 : ℝ) ^ r : ℝ) • β - α').PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage (continuous_const.sub continuous_id)
  have cantor (f : ℕ → ℝ) (hf : Antitone f) (hlt : ∀ n, val < (f n : EReal)) :
      ∃ α' ∈ S, ∀ n, (((2 : ℝ) ^ f n : ℝ) • β - α').PosSemidef := by
    let C : ℕ → Set (Matrix m m 𝕜) :=
      fun n ↦ S ∩ {α' | (((2 : ℝ) ^ f n : ℝ) • β - α').PosSemidef}
    have hC_ne (n : ℕ) : (C n).Nonempty := by
      obtain ⟨_, ⟨α', hα', rfl⟩, hα'_lt⟩ := sInf_lt_iff.mp (hlt n)
      exact ⟨α', hα', (hα'.1.posSemidef.renyiMaxDivergence_le_coe_iff hβ _).mp hα'_lt.le⟩
    obtain ⟨α', hα'⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun n _ ⟨hS', hle⟩ ↦ ⟨hS', antitone_smul_sub_posSemidef hβ (hf (Nat.le_succ n)) hle⟩)
      hC_ne (hS_compact.inter_right (hsub_closed _)) (fun n ↦ hS_closed.inter (hsub_closed _))
    exact ⟨α', (Set.mem_iInter.mp hα' 0).1, fun n ↦ (Set.mem_iInter.mp hα' n).2⟩
  rcases eq_or_ne val ⊤ with htop | hne_top
  · exact ⟨α, hαS.1, hαS.2, le_antisymm (htop ▸ le_top) (sInf_le ⟨α, hαS, rfl⟩)⟩
  rcases eq_or_ne val ⊥ with hbot | hne_bot
  · obtain ⟨α', hα'S, hα'_mem⟩ := cantor (fun n : ℕ ↦ -(n : ℝ))
      (fun i j hij ↦ by dsimp only; gcongr)
      (fun n ↦ by rw [hbot]; exact EReal.bot_lt_coe _)
    have htr0 : RCLike.re α'.trace = 0 := by
      refine le_antisymm ?_ hα'S.1.re_trace_nonneg
      have htr_le (n : ℕ) : RCLike.re α'.trace ≤ (2 : ℝ) ^ (-(n : ℝ)) * RCLike.re β.trace := by
        have hnn := (hα'_mem n).re_trace_nonneg
        rw [trace_sub, trace_smul, RCLike.real_smul_eq_coe_mul, map_sub,
          RCLike.re_ofReal_mul] at hnn
        linarith
      have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℝ)) * RCLike.re β.trace) atTop (𝓝 0) := by
        simpa [Real.rpow_neg, Real.rpow_natCast, one_div, inv_pow] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
            (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (RCLike.re β.trace)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall htr_le)
    exact ⟨α', hα'S.1, hα'S.2, by
      rw [hα'S.1.posSemidef.re_trace_eq_zero_iff.mp htr0, renyiMaxDivergence_zero_left, hbot]⟩
  · lift val to ℝ using ⟨hne_top, hne_bot⟩ with r hr
    obtain ⟨α', hS_mem, hα'_mem⟩ := cantor (fun n : ℕ ↦ r + 1 / (n + 1 : ℝ))
      (fun i j hij ↦ by dsimp only; gcongr) fun n ↦ by
        rw [EReal.coe_lt_coe_iff]
        linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    have hle_all (n : ℕ) : renyiMaxDivergence α' β ≤ ((r + 1 / (n + 1 : ℝ) : ℝ) : EReal) :=
      (hS_mem.1.posSemidef.renyiMaxDivergence_le_coe_iff hβ _).mpr (hα'_mem n)
    have hle : renyiMaxDivergence α' β ≤ (r : EReal) := by
      cases hval : renyiMaxDivergence α' β with
      | bot => exact bot_le
      | top => exact absurd (top_le_iff.mp (hval ▸ hle_all 0)) (EReal.coe_ne_top _)
      | coe x =>
        rw [EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        have hn' := hle_all n
        rw [hval, EReal.coe_le_coe_iff] at hn'
        linarith
    exact ⟨α', hS_mem.1, hS_mem.2, le_antisymm hle (by rw [hr]; exact sInf_le ⟨α', hS_mem, rfl⟩)⟩

/-- The **hypothesis-testing error probability** `β^ε(ρ ‖ σ)`: infimum of `Re Tr(Q σ)` over all
POVM elements `0 ≤ Q ≤ 1` satisfying `Re Tr(Q ρ) ≥ 1 - ε`. -/
def hypothesisTestingBeta (ε : ℝ) (ρ σ : Matrix m m 𝕜) : ℝ :=
  sInf { RCLike.re (Q * σ).trace | (Q : Matrix m m 𝕜)
    (_ : Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ 1 - ε ≤ RCLike.re (Q * ρ).trace) }

/-- Definitional unfolding of `Matrix.hypothesisTestingBeta`. -/
theorem hypothesisTestingBeta_def (ε : ℝ) (ρ σ : Matrix m m 𝕜) :
    hypothesisTestingBeta ε ρ σ =
      sInf { RCLike.re (Q * σ).trace | (Q : Matrix m m 𝕜)
        (_ : Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ 1 - ε ≤ RCLike.re (Q * ρ).trace) } := rfl

/-- The **hypothesis-testing relative entropy** `D_H^ε(ρ ‖ σ) := -log₂ β^ε(ρ ‖ σ)` (`⊤` when
`β^ε = 0` and feasible, `⊥` when infeasible). -/
def hypothesisTestingDivergence (ε : ℝ) (ρ σ : Matrix m m 𝕜) : EReal := by
  classical
  exact if ∃ Q : Matrix m m 𝕜,
      Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ 1 - ε ≤ RCLike.re (Q * ρ).trace then
    if hypothesisTestingBeta ε ρ σ = 0 then ⊤
    else ((-Real.logb 2 (hypothesisTestingBeta ε ρ σ) : ℝ) : EReal)
  else ⊥

/-- Definitional unfolding of `Matrix.hypothesisTestingDivergence`. -/
theorem hypothesisTestingDivergence_def (ε : ℝ) (ρ σ : Matrix m m 𝕜) :
    hypothesisTestingDivergence ε ρ σ = by
      classical
      exact if ∃ Q : Matrix m m 𝕜,
          Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ 1 - ε ≤ RCLike.re (Q * ρ).trace then
        if hypothesisTestingBeta ε ρ σ = 0 then ⊤
        else ((-Real.logb 2 (hypothesisTestingBeta ε ρ σ) : ℝ) : EReal)
      else ⊥ := rfl

/-- For positive semidefinite `σ`, `0 ≤ hypothesisTestingBeta ε ρ σ`. -/
theorem PosSemidef.hypothesisTestingBeta_nonneg {ε : ℝ} {ρ σ : Matrix m m 𝕜}
    (hσ : σ.PosSemidef) : 0 ≤ hypothesisTestingBeta ε ρ σ := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨Q, ⟨hQ0, _, _⟩, rfl⟩
  exact re_trace_mul_nonneg hQ0 hσ

/-- For a density matrix `ρ`, `0 ≤ ε`, and subnormalized `σ`,
`hypothesisTestingBeta ε ρ σ ≤ 1`. -/
theorem IsDensityMatrix.hypothesisTestingBeta_le_one {ε : ℝ} (hε : 0 ≤ ε)
    {ρ σ : Matrix m m 𝕜} (hρ : ρ.IsDensityMatrix) (hσ : σ.IsSubnormalizedDensity) :
    hypothesisTestingBeta ε ρ σ ≤ 1 := by
  have hmem : RCLike.re ((1 : Matrix m m 𝕜) * σ).trace ∈
      { RCLike.re (Q * σ).trace | (Q : Matrix m m 𝕜)
        (_ : Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ 1 - ε ≤ RCLike.re (Q * ρ).trace) } := by
    refine ⟨1, ⟨PosSemidef.one, ?_, ?_⟩, rfl⟩
    · rw [sub_self]; exact PosSemidef.zero
    · rw [Matrix.one_mul, hρ.re_trace]; linarith
  have hbdd : BddBelow { RCLike.re (Q * σ).trace | (Q : Matrix m m 𝕜)
      (_ : Q.PosSemidef ∧ (1 - Q).PosSemidef ∧ 1 - ε ≤ RCLike.re (Q * ρ).trace) } :=
    ⟨0, fun _ ⟨Q, ⟨hQ0, _, _⟩, hx⟩ ↦ hx ▸ re_trace_mul_nonneg hQ0 hσ.posSemidef⟩
  calc hypothesisTestingBeta ε ρ σ
      ≤ RCLike.re ((1 : Matrix m m 𝕜) * σ).trace := csInf_le hbdd hmem
    _ = RCLike.re σ.trace := by rw [Matrix.one_mul]
    _ ≤ 1 := hσ.re_trace_le_one

end SmoothAndHypothesisTesting

/-! ### 2. Gentle Measurement, Dupuis Operator Inequality, and Matrix Cauchy–Schwarz -/

section GentleDupuisCauchySchwarz

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

private lemma gentleMeasurement_sq_bound {ρ P : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    {ε : ℝ} (hle : (1 - ε) * RCLike.re ρ.trace ≤ RCLike.re (P * ρ).trace) :
    let a := RCLike.re ((1 - CFC.sqrt P) ^ 2 * ρ).trace
    let b := RCLike.re ((1 + CFC.sqrt P) ^ 2 * ρ).trace
    schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) ^ 2 ≤ a * b ∧
      0 ≤ a ∧ a ≤ ε * RCLike.re ρ.trace ∧
      0 ≤ b ∧ b ≤ 4 * RCLike.re ρ.trace - a := by
  intro a b
  let S := CFC.sqrt P
  have hsP : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have h1S_herm : (1 - S).IsHermitian := isHermitian_one.sub hsP.isHermitian
  have h1pS_herm : (1 + S).IsHermitian := isHermitian_one.add hsP.isHermitian
  have h1S_sq : ((1 - S) ^ 2).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1 - S)
    rwa [h1S_herm.eq, ← sq] at h
  have h1pS_sq : ((1 + S) ^ 2).PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self (1 + S)
    rwa [h1pS_herm.eq, ← sq] at h
  have ha0 : 0 ≤ a := re_trace_mul_nonneg h1S_sq hρ
  have hb0 : 0 ≤ b := re_trace_mul_nonneg h1pS_sq hρ
  have hdiff_id : ρ - S * ρ * S =
      (1 / 2 : 𝕜) • ((1 - S) * ρ * (1 + S) + (1 + S) * ρ * (1 - S)) := by
    have hsum : (1 - S) * ρ * (1 + S) + (1 + S) * ρ * (1 - S) = (2 : 𝕜) • (ρ - S * ρ * S) := by
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, smul_sub]
      rw [two_smul, two_smul]
      abel
    rw [hsum, smul_smul, show (1 / 2 : 𝕜) * 2 = 1 by norm_num, one_smul]
  have h1 : schattenNorm 1 (ρ - S * ρ * S) ≤ schattenNorm 1 ((1 - S) * ρ * (1 + S)) := by
    rw [hdiff_id, schattenNorm_smul one_pos]
    have hhalf : ‖(1 / 2 : 𝕜)‖ = (1 / 2 : ℝ) := by
      have hcast : (1 / 2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by push_cast; rfl
      rw [hcast, RCLike.norm_ofReal, abs_of_pos (by norm_num)]
    have hconj : ((1 + S) * ρ * (1 - S)) = ((1 - S) * ρ * (1 + S))ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, h1S_herm.eq, h1pS_herm.eq, hρ.isHermitian.eq,
        Matrix.mul_assoc]
    have htri := schattenNorm_add_le (le_refl (1 : ℝ)) ((1 - S) * ρ * (1 + S))
      ((1 + S) * ρ * (1 - S))
    rw [hconj, schattenNorm_conjTranspose one_pos] at htri
    rw [hhalf, hconj]; linarith
  have h2 : schattenNorm 1 ((1 - S) * ρ * (1 + S)) ≤
      schattenNorm 2 ((1 - S) * CFC.sqrt ρ) * schattenNorm 2 (CFC.sqrt ρ * (1 + S)) := by
    have hfac : (1 - S) * ρ * (1 + S) = ((1 - S) * CFC.sqrt ρ) * (CFC.sqrt ρ * (1 + S)) := by
      nth_rw 1 [← CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
      simp only [Matrix.mul_assoc]
    rw [hfac]
    exact schattenNorm_mul_le two_pos two_pos one_pos (by norm_num) _ _
  have hsρ : (CFC.sqrt ρ).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hsq1 : schattenNorm 2 ((1 - S) * CFC.sqrt ρ) ^ 2 = a := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul, hsρ.eq, h1S_herm.eq,
      Matrix.mul_assoc (CFC.sqrt ρ), trace_mul_comm (CFC.sqrt ρ), Matrix.mul_assoc (1 - S),
      Matrix.mul_assoc (1 - S), CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, ← Matrix.mul_assoc, ← sq]
  have hsq2 : schattenNorm 2 (CFC.sqrt ρ * (1 + S)) ^ 2 = b := by
    rw [schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, conjTranspose_mul, hsρ.eq, h1pS_herm.eq,
      Matrix.mul_assoc (1 + S) (CFC.sqrt ρ), ← Matrix.mul_assoc (CFC.sqrt ρ) (CFC.sqrt ρ),
      CFC.sqrt_mul_sqrt_self ρ hρ.nonneg, ← Matrix.mul_assoc (1 + S) ρ,
      trace_mul_comm ((1 + S) * ρ), ← Matrix.mul_assoc, ← sq]
  have hnorm_sq : schattenNorm 1 (ρ - S * ρ * S) ^ 2 ≤ a * b := by
    calc schattenNorm 1 (ρ - S * ρ * S) ^ 2
        ≤ (schattenNorm 2 ((1 - S) * CFC.sqrt ρ) * schattenNorm 2 (CFC.sqrt ρ * (1 + S))) ^ 2 :=
          pow_le_pow_left₀ (schattenNorm_nonneg 1 _) (h1.trans h2) 2
      _ = a * b := by rw [mul_pow, hsq1, hsq2]
  have ha_le : a ≤ ε * RCLike.re ρ.trace := by
    have hspec : ∀ t ∈ spectrum ℝ P, 0 ≤ (1 - t) - (1 - Real.sqrt t) ^ 2 := by
      intro t ht
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hP0.nonneg ht
      have ht1 : t ≤ 1 := by
        rw [IsHermitian.spectrum_real_eq_range_eigenvalues hP0.isHermitian] at ht
        rcases ht with ⟨i, rfl⟩
        exact eigenvalues_le_of_posSemidef_smul_one_sub hP0.isHermitian
          (by simpa only [one_smul] using hP1) i
      have hsq_id : (1 - t) - (1 - Real.sqrt t) ^ 2 = 2 * Real.sqrt t * (1 - Real.sqrt t) := by
        nlinarith [Real.sq_sqrt ht0]
      rw [hsq_id]
      exact mul_nonneg (mul_nonneg two_pos.le (Real.sqrt_nonneg t))
        (sub_nonneg.mpr (Real.sqrt_le_one.mpr ht1))
    have hdiff_psd : ((1 - P) - (1 - S) ^ 2).PosSemidef := by
      have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ P) :=
        P.finite_real_spectrum.continuousOn f
      have hP_eq : 1 - P = cfc (fun t : ℝ ↦ 1 - t) P := by
        rw [cfc_sub _ _ _ (hcont _) (hcont _), cfc_const_one ℝ P hP0.isHermitian.isSelfAdjoint,
          cfc_id' ℝ P hP0.isHermitian.isSelfAdjoint]
      have h1S_eq : 1 - S = cfc (fun t : ℝ ↦ 1 - Real.sqrt t) P := by
        rw [cfc_sub _ _ _ (hcont _) (hcont _), cfc_const_one ℝ P hP0.isHermitian.isSelfAdjoint,
          show S = cfc Real.sqrt P from cfc_sqrt_eq_cfc_real_sqrt hP0]
      have h1S2_eq : (1 - S) ^ 2 = cfc (fun t : ℝ ↦ (1 - Real.sqrt t) ^ 2) P := by
        rw [sq, h1S_eq, ← cfc_mul _ _ _ (hcont _) (hcont _)]
        exact cfc_congr fun t _ ↦ (sq _).symm
      rw [hP_eq, h1S2_eq, ← cfc_sub _ _ _ (hcont _) (hcont _)]
      exact posSemidef_cfc_of_nonneg hspec
    have hnn := re_trace_mul_nonneg hdiff_psd hρ
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, trace_sub, trace_sub, map_sub, map_sub]
      at hnn
    linarith
  have hab_le : a + b ≤ 4 * RCLike.re ρ.trace := by
    have hsum_id : (1 - S) ^ 2 + (1 + S) ^ 2 = (2 : 𝕜) • (1 : Matrix m m 𝕜) + (2 : 𝕜) • P := by
      have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP0.nonneg
      simp only [sq, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, hSS]
      rw [two_smul, two_smul]; abel
    have hab_eq : a + b = 2 * RCLike.re ρ.trace + 2 * RCLike.re (P * ρ).trace := by
      dsimp only [a, b]
      rw [← map_add, ← trace_add, ← Matrix.add_mul, hsum_id, Matrix.add_mul, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, trace_add, trace_smul, trace_smul, smul_eq_mul,
        smul_eq_mul, map_add]
      have h2m (z : 𝕜) : RCLike.re ((2 : 𝕜) * z) = 2 * RCLike.re z := by
        rw [show (2 : 𝕜) = ((2 : ℝ) : 𝕜) from by norm_cast, RCLike.re_ofReal_mul]
      rw [h2m, h2m]
    have hP_le : RCLike.re (P * ρ).trace ≤ RCLike.re ρ.trace := by
      have hnn := re_trace_mul_nonneg hP1 hρ
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, map_sub] at hnn
      linarith
    linarith
  exact ⟨hnorm_sq, ha0, ha_le, hb0, by linarith⟩

/-- **Gentle measurement lemma** (non-strict): for positive semidefinite `ρ` and POVM element
`0 ≤ P ≤ 1` with `Re Tr(P ρ) ≥ (1 - ε) Re Tr ρ` (`0 ≤ ε`),
`‖ρ - √P ρ √P‖₁ ≤ 2 √ε Re Tr ρ`. -/
theorem gentleMeasurement_le {ρ P : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) (hle : (1 - ε) * RCLike.re ρ.trace ≤ RCLike.re (P * ρ).trace) :
    schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) ≤ 2 * Real.sqrt ε * RCLike.re ρ.trace := by
  obtain ⟨hsq, _, ha_le, hb0, hb_le⟩ := gentleMeasurement_sq_bound hρ hP0 hP1 hle
  have htr0 : 0 ≤ RCLike.re ρ.trace := hρ.re_trace_nonneg
  have h4 : RCLike.re ((1 + CFC.sqrt P) ^ 2 * ρ).trace ≤ 4 * RCLike.re ρ.trace := by linarith
  have hmul : schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) ^ 2 ≤
      (2 * Real.sqrt ε * RCLike.re ρ.trace) ^ 2 := by
    calc schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) ^ 2
        ≤ RCLike.re ((1 - CFC.sqrt P) ^ 2 * ρ).trace *
            RCLike.re ((1 + CFC.sqrt P) ^ 2 * ρ).trace := hsq
      _ ≤ (ε * RCLike.re ρ.trace) * (4 * RCLike.re ρ.trace) :=
          mul_le_mul ha_le h4 hb0 (mul_nonneg hε htr0)
      _ = (2 * Real.sqrt ε * RCLike.re ρ.trace) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hε]; ring
  exact le_of_sq_le_sq hmul (by positivity)

/-- **Gentle measurement lemma** (strict): for nonzero `ρ ≥ 0` and POVM element `0 ≤ P ≤ 1`
with `Re Tr(P ρ) ≥ (1 - ε) Re Tr ρ` and `ε > 0`, `‖ρ - √P ρ √P‖₁ < 2 √ε Re Tr ρ`. -/
theorem gentleMeasurement_lt {ρ P : Matrix m m 𝕜}
    (hρ : ρ.PosSemidef) (hρ_ne : ρ ≠ 0) (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (hle : (1 - ε) * RCLike.re ρ.trace ≤ RCLike.re (P * ρ).trace) :
    schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) < 2 * Real.sqrt ε * RCLike.re ρ.trace := by
  obtain ⟨hsq, ha0, ha_le, _, hb_le⟩ := gentleMeasurement_sq_bound hρ hP0 hP1 hle
  have htr_pos : 0 < RCLike.re ρ.trace := hρ.re_trace_pos_of_ne_zero hρ_ne
  have hlt_sq : schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) ^ 2 <
      (2 * Real.sqrt ε * RCLike.re ρ.trace) ^ 2 := by
    rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
    · have h0 : schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) ^ 2 = 0 :=
        le_antisymm (by simpa [← ha_eq] using hsq) (sq_nonneg _)
      rw [h0]
      positivity
    · have hb_lt : RCLike.re ((1 + CFC.sqrt P) ^ 2 * ρ).trace < 4 * RCLike.re ρ.trace := by
        linarith
      calc schattenNorm 1 (ρ - CFC.sqrt P * ρ * CFC.sqrt P) ^ 2
          ≤ RCLike.re ((1 - CFC.sqrt P) ^ 2 * ρ).trace *
              RCLike.re ((1 + CFC.sqrt P) ^ 2 * ρ).trace := hsq
        _ < RCLike.re ((1 - CFC.sqrt P) ^ 2 * ρ).trace * (4 * RCLike.re ρ.trace) :=
            mul_lt_mul_of_pos_left hb_lt ha_pos
        _ ≤ (ε * RCLike.re ρ.trace) * (4 * RCLike.re ρ.trace) :=
            mul_le_mul_of_nonneg_right ha_le (by positivity)
        _ = (2 * Real.sqrt ε * RCLike.re ρ.trace) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]; ring
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt_sq

/-- **Dupuis operator inequality** (left partial trace): for any positive semidefinite bipartite
matrix `ρ : Matrix (m × n) (m × n) 𝕜`, `ρ ≤ |m| (1 ⊗ₖ Tr_1 ρ)`. -/
theorem PosSemidef.le_card_smul_one_kronecker {n : Type*} [Finite n]
    {ρ : Matrix (m × n) (m × n) 𝕜} (hρ : ρ.PosSemidef) :
    ((Fintype.card m : ℝ) • ((1 : Matrix m m 𝕜) ⊗ₖ ρ.partialTraceLeft) - ρ).PosSemidef := by
  classical
  let instFintypeN : Fintype n := Fintype.ofFinite n
  have h1P_herm : ((1 : Matrix m m 𝕜) ⊗ₖ ρ.partialTraceLeft).IsHermitian :=
    (PosSemidef.one.kronecker hρ.partialTraceLeft).isHermitian
  refine posSemidef_sub_of_re_dotProduct_le
    (h1P_herm.smul (IsSelfAdjoint.all (Fintype.card m : ℝ))) hρ.isHermitian fun x ↦ ?_
  let S := CFC.sqrt ρ
  have hsρ : S.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hSS : Sᴴ * S = ρ := by rw [hsρ.eq]; exact CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  let w : m → m → (m × n) → 𝕜 := fun c a p ↦ ∑ b : n, S p (c, b) * x (a, b)
  have hnorm_sum (p : m × n) :
      ‖(S *ᵥ x) p‖ ^ 2 ≤ (Fintype.card m : ℝ) * ∑ a : m, ∑ c : m, ‖w c a p‖ ^ 2 := by
    have hSx : (S *ᵥ x) p = ∑ a : m, w a a p := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, w]
    rw [hSx]
    have hcs : ‖∑ a : m, w a a p‖ ^ 2 ≤ (Fintype.card m : ℝ) * ∑ a : m, ‖w a a p‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans <| by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : m ↦ ‖w a a p‖)
    exact hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦
      Finset.single_le_sum (fun c _ ↦ sq_nonneg ‖w c a p‖) (Finset.mem_univ a))
      (Nat.cast_nonneg _))
  have hlhs_eq : RCLike.re (star x ⬝ᵥ (ρ *ᵥ x)) = ∑ p : m × n, ‖(S *ᵥ x) p‖ ^ 2 := by
    have h1 : star x ⬝ᵥ (ρ *ᵥ x) = star (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
      rw [← hSS, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
    rw [h1, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hrhs_eq :
      RCLike.re (star x ⬝ᵥ (((Fintype.card m : ℝ) •
          ((1 : Matrix m m 𝕜) ⊗ₖ ρ.partialTraceLeft)) *ᵥ x)) =
        (Fintype.card m : ℝ) * ∑ p : m × n, ∑ a : m, ∑ c : m, ‖w c a p‖ ^ 2 := by
    have hterm (a c : m) :
        ∑ p : m × n, ‖w c a p‖ ^ 2 =
          RCLike.re (∑ b₁ : n, ∑ b₂ : n, star (x (a, b₁)) * ρ (c, b₁) (c, b₂) * x (a, b₂)) := by
      have heq : ∑ p : m × n, star (w c a p) * w c a p =
          ∑ b₁ : n, ∑ b₂ : n, star (x (a, b₁)) * ρ (c, b₁) (c, b₂) * x (a, b₂) := by
        simp only [w, star_sum, star_mul]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        have hρ_ent : ρ (c, b₁) (c, b₂) = ∑ p : m × n, star (S p (c, b₁)) * S p (c, b₂) := by
          rw [← hSS, Matrix.mul_apply]; rfl
        rw [hρ_ent, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [← heq, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hexp : star x ⬝ᵥ (((1 : Matrix m m 𝕜) ⊗ₖ ρ.partialTraceLeft) *ᵥ x) =
        ∑ a : m, ∑ c : m, ∑ b₁ : n, ∑ b₂ : n,
          star (x (a, b₁)) * ρ (c, b₁) (c, b₂) * x (a, b₂) := by
      rw [dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrow (b₁ : n) : (((1 : Matrix m m 𝕜) ⊗ₖ ρ.partialTraceLeft) *ᵥ x) (a, b₁) =
          ∑ b₂ : n, ρ.partialTraceLeft b₁ b₂ * x (a, b₂) := by
        simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
        rw [Fintype.sum_eq_single a (fun c hc ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hc.symm])]
        simp
      simp_rw [Pi.star_apply, hrow, partialTraceLeft_apply, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext b₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
      exact Finset.sum_congr rfl fun b₂ _ ↦ by ring
    rw [smul_mulVec, dotProduct_smul, RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul, hexp,
      map_sum]
    congr 1
    calc ∑ a : m, RCLike.re (∑ c : m, ∑ b₁ : n, ∑ b₂ : n,
          star (x (a, b₁)) * ρ (c, b₁) (c, b₂) * x (a, b₂))
        = ∑ a : m, ∑ c : m, ∑ p : m × n, ‖w c a p‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sum]
          exact Finset.sum_congr rfl fun c _ ↦ (hterm a c).symm
      _ = ∑ p : m × n, ∑ a : m, ∑ c : m, ‖w c a p‖ ^ 2 := by
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          exact Finset.sum_comm
  rw [hlhs_eq, hrhs_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ hnorm_sum p

/-- **Matrix weighted Cauchy–Schwarz inequality** (unnormalized `σ`): if `σ ≥ 0` and
`ker σ ≤ ker M`, `ker σ ≤ ker Mᴴ`, then
`‖M‖₁ ≤ √(re Tr σ) * ‖σ^{-1/4} M σ^{-1/4}‖₂`. -/
theorem schattenNorm_one_le_sqrt_trace_mul_schattenNorm_two_sandwich
    {M σ : Matrix m m 𝕜} (hσ : σ.PosSemidef)
    (hker1 : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker M.mulVecLin)
    (hker2 : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker Mᴴ.mulVecLin) :
    schattenNorm 1 M ≤
      Real.sqrt (RCLike.re σ.trace) *
        schattenNorm 2 (σ ^ (-(1 / 4 : ℝ)) * M * σ ^ (-(1 / 4 : ℝ))) := by
  have hL : σ.hermitianRangeProj * M = M := by
    have h1 := (hσ.isHermitian.ker_le_iff_mul_hermitianRangeProj_eq Mᴴ).mp hker2
    simpa [conjTranspose_mul, (isHermitian_hermitianRangeProj σ).eq] using
      congrArg conjTranspose h1
  have hR : M * σ.hermitianRangeProj = M :=
    (hσ.isHermitian.ker_le_iff_mul_hermitianRangeProj_eq M).mp hker1
  let Z := σ ^ (-(1 / 4 : ℝ)) * M * σ ^ (-(1 / 4 : ℝ))
  have hM : M = (σ ^ (1 / 4 : ℝ) * Z) * σ ^ (1 / 4 : ℝ) := by
    calc M = σ.hermitianRangeProj * M * σ.hermitianRangeProj := by rw [hL, hR]
      _ = (σ ^ (1 / 4 : ℝ) * σ ^ (-(1 / 4 : ℝ))) * M *
            (σ ^ (-(1 / 4 : ℝ)) * σ ^ (1 / 4 : ℝ)) := by
          rw [hσ.rpow_mul_rpow_neg_eq_hermitianRangeProj (by norm_num),
            hσ.rpow_neg_mul_rpow_eq_hermitianRangeProj (by norm_num)]
      _ = (σ ^ (1 / 4 : ℝ) * Z) * σ ^ (1 / 4 : ℝ) := by simp only [Z, Matrix.mul_assoc]
  have h1 := schattenNorm_mul_le (𝕜 := 𝕜) (p := 4 / 3) (q := 4) (r := 1)
    (by norm_num) (by norm_num) one_pos (by norm_num) (σ ^ (1 / 4 : ℝ) * Z) (σ ^ (1 / 4 : ℝ))
  have h2 := schattenNorm_mul_le (𝕜 := 𝕜) (p := 4) (q := 2) (r := 4 / 3)
    (by norm_num) two_pos (by norm_num) (by norm_num) (σ ^ (1 / 4 : ℝ)) Z
  have h4 : schattenNorm 4 (σ ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (RCLike.re σ.trace) := by
    have hq4 : ((σ ^ (1 / 4 : ℝ)) ^ (4 : ℝ)) = σ := by
      have hX := posSemidef_rpow σ (1 / 4 : ℝ)
      have hsq2 := hX.rpow_mul_rpow_of_pos one_pos one_pos
      have hsq4 := hX.rpow_mul_rpow_of_pos two_pos two_pos
      have h14 := hσ.rpow_mul_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 4)
      have h12 := hσ.rpow_mul_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2)
      rw [CFC.rpow_one (ha := hX.nonneg)] at hsq2
      norm_num at hsq2 hsq4 h14 h12
      rw [← hsq4, ← hsq2, h14, h12, CFC.rpow_one (ha := hσ.nonneg)]
    rw [schattenNorm_eq_re_trace_rpow 4 (σ ^ (1 / 4 : ℝ)),
      abs_of_posSemidef (posSemidef_rpow σ (1 / 4 : ℝ)), hq4, ← Real.rpow_natCast,
      ← Real.rpow_mul hσ.re_trace_nonneg, Real.sqrt_eq_rpow]
    norm_num
  have h4_eq : schattenNorm 4 (σ ^ (1 / 4 : ℝ)) * schattenNorm 4 (σ ^ (1 / 4 : ℝ)) =
      Real.sqrt (RCLike.re σ.trace) := by
    rw [← sq, h4]
  calc schattenNorm 1 M
      = schattenNorm 1 ((σ ^ (1 / 4 : ℝ) * Z) * σ ^ (1 / 4 : ℝ)) := by rw [← hM]
    _ ≤ schattenNorm (4 / 3) (σ ^ (1 / 4 : ℝ) * Z) * schattenNorm 4 (σ ^ (1 / 4 : ℝ)) := h1
    _ ≤ (schattenNorm 4 (σ ^ (1 / 4 : ℝ)) * schattenNorm 2 Z) *
          schattenNorm 4 (σ ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (schattenNorm_nonneg 4 _)
    _ = (schattenNorm 4 (σ ^ (1 / 4 : ℝ)) * schattenNorm 4 (σ ^ (1 / 4 : ℝ))) *
          schattenNorm 2 Z := by ring
    _ = Real.sqrt (RCLike.re σ.trace) * schattenNorm 2 Z := by rw [h4_eq]

/-- **Matrix weighted Cauchy–Schwarz inequality** (Hermitian `M`, normalized state `σ`):
if `M.IsHermitian`, `σ.IsDensityMatrix`, and `ker σ ≤ ker M`, then
`‖M‖₁ ≤ ‖σ^{-1/4} M σ^{-1/4}‖₂`. -/
theorem schattenNorm_one_le_schattenNorm_two_sandwich
    {M σ : Matrix m m 𝕜} (hM : M.IsHermitian) (hσ : σ.IsDensityMatrix)
    (hker : LinearMap.ker σ.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    schattenNorm 1 M ≤ schattenNorm 2 (σ ^ (-(1 / 4 : ℝ)) * M * σ ^ (-(1 / 4 : ℝ))) := by
  have h1 := schattenNorm_one_le_sqrt_trace_mul_schattenNorm_two_sandwich hσ.posSemidef hker
    (by rwa [hM.eq])
  rwa [hσ.re_trace, Real.sqrt_one, one_mul] at h1

end GentleDupuisCauchySchwarz

end Matrix
