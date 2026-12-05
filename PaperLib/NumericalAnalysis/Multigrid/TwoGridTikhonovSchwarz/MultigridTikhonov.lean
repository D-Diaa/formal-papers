module

public import PaperLib.Analysis.InnerProductSpace.OperatorTikhonov
public import PaperLib.NumericalAnalysis.LinearAlgebra.FictitiousSpace
public import PaperLib.NumericalAnalysis.Multigrid.TwoGridConvergence.SmoothingApproximationHackbusch

import PaperLib.Analysis.InnerProductSpace.TikhonovConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Grid AMG Contraction, Symmetric V-Cycles, Additive Schwarz, and Tikhonov--Morozov

Hilbert-space numerical analysis foundations proved under standard Lean axioms on canonical
`TwoGridOperator`, `MultigridHierarchy`, `Submodule`, `InnerProductSpace.fictitiousSpaceOp`, and
`ContinuousLinearMap.tikhonovOp` carriers:

1. **Two-Grid AMG Contraction & Symmetric V-Cycle Multigrid**: McCormick--Ruge--Stüben /
   Xu--Zikatanov exact energy contraction, damped-Richardson specialization, quadratic Pythagorean
   V-cycle recursion, McCormick uniform V-cycle contraction, and finite-level contraction.
2. **Lions Variational Identity, Fictitious-Space Bridge & Inexact Additive Schwarz**: built
   directly on canonical Mathlib closed `Submodule ℝ V` families and
   `InnerProductSpace.fictitiousSpaceOp` (exact/inexact Schwarz representation, Lions's minimum
   splitting identity, spectral equivalence, eigenvalue containment, and Rayleigh condition-number
   bounds under strengthened Cauchy--Schwarz and orthogonal colorings).
3. **Hilbert-Space Tikhonov Regularization & Morozov's Discrepancy Principle**: built over general
   `[RCLike 𝕜]` on `ContinuousLinearMap.tikhonovOp` and `tikhonovQuadObjective` (optimal a priori
   `O(√δ)` and higher-source `O(δ^(2/3))` rates, Morozov residual Lipschitz/monotonicity/asymptotic
   theory, discrepancy parameter existence, and `O(√δ)` a posteriori error rate).
4. **Concrete Non-Vacuity Witnesses**: explicit non-degenerate Euclidean witnesses inhabiting every
   hypothesis and conclusion of all main theorems.

## Main declarations

* Two-grid AMG & symmetric V-cycles: `twoGridErrorOperator`,
  `mccormickRuge_twoGrid_energyContraction`, `mccormickRuge_richardson_twoGrid_contraction`,
  `vCycle_energy_recursion`, `vCycle_energy_symm_nonneg`, `vCycle_uniform_energyContraction`,
  `vCycle_finiteLevel_contraction`.
* Lions splitting & additive Schwarz: `schwarzSumMap`, `schwarzBlockOp`,
  `inexactAdditiveSchwarzOp`, `inexactAdditiveSchwarzOp_eq_fictitiousSpaceOp`,
  `lions_variational_identity`, `lions_stableSplitting_iff_coercive`,
  `matrix_quadForm_le_of_rowSum_le`, `additiveSchwarz_conditionNumber_bound`,
  `additiveSchwarz_coloring_conditionNumber_bound`, `inexactAdditiveSchwarz_conditionNumber_bound`,
  `inexactAdditiveSchwarz_coloring_conditionNumber_bound`.
* Tikhonov & Morozov over `[RCLike 𝕜]`: `tikhonovOp_apriori_sqrtRate`,
  `tikhonovOp_higherSource_rate`, `morozovResidual`, `morozovResidual_lipschitz_bound`,
  `morozovResidual_mono`, `exists_morozov_parameter`, `morozov_error_sqrtRate`,
  `tikhonovRegularizer_unique_morozovRate`.
* Non-vacuity witnesses: `exists_mccormickRuge_twoGrid_witness`, `exists_vCycle_uniform_witness`,
  `exists_additiveSchwarz_witness`, `exists_inexactAdditiveSchwarz_witness`,
  `exists_inexactAdditiveSchwarz_coloring_witness`, `exists_tikhonov_morozov_witness`.
-/

universe u v
namespace Data.SumProdMultigrid
open NumericalAnalysis.MultigridSchwarz
open scoped InnerProductSpace
public section
private lemma inner_sa_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (x y : H) :
    ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hA.star_eq]

private lemma energyInner_post_pre {V : Type u} {Vc : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Vc] [InnerProductSpace ℝ Vc]
    [CompleteSpace Vc] (TG : TwoGridOperator V Vc) (hadj : TG.fineOp ∘L TG.postSmoother =
      TG.preSmoother.adjoint ∘L TG.fineOp) (x y : V) :
    TG.energyInner (TG.postSmoother x) y = TG.energyInner x (TG.preSmoother y) := by
  have hx := DFunLike.congr_fun hadj x; simp only [ContinuousLinearMap.comp_apply] at hx
  rw [TG.energyInner_def, TG.energyInner_def, hx, ContinuousLinearMap.adjoint_inner_left]

private lemma energyInner_post_pow_pre_pow {V : Type u} {Vc : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup Vc] [InnerProductSpace ℝ Vc]
    [CompleteSpace Vc] (TG : TwoGridOperator V Vc) (hadj : TG.fineOp ∘L TG.postSmoother =
      TG.preSmoother.adjoint ∘L TG.fineOp) (ν : ℕ) (x y : V) :
    TG.energyInner ((TG.postSmoother ^ ν) x) y = TG.energyInner x ((TG.preSmoother ^ ν) y) := by
  induction ν generalizing x y with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      energyInner_post_pre TG hadj, ih]

private lemma energyNorm_le_of_energy_symm_quad {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {A B : H →L[ℝ] H} {δ : ℝ} (hA_pos : ∀ x : H, 0 ≤ ⟪A x, x⟫_ℝ)
    (hB_symm : ∀ x y : H, ⟪A (B x), y⟫_ℝ = ⟪A x, B y⟫_ℝ) (hB_nonneg : ∀ x : H, 0 ≤ ⟪A (B x), x⟫_ℝ)
    (hδ : 0 ≤ δ) (hB_le : ∀ x : H, ⟪A (B x), x⟫_ℝ ≤ δ * ⟪A x, x⟫_ℝ) (x : H) :
    Real.sqrt ⟪A (B x), B x⟫_ℝ ≤ δ * Real.sqrt ⟪A x, x⟫_ℝ := by
  let a := ⟪A (B x), x⟫_ℝ; let b := ⟪A (B x), B x⟫_ℝ; let c := ⟪A (B (B x)), B x⟫_ℝ
  have hq : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * b + c := fun t ↦ by
    have h0 := hB_nonneg (t • x + B x)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hB_symm (B x) x] at h0
    linarith
  have hsq : b ≤ δ ^ 2 * ⟪A x, x⟫_ℝ := by
    by_cases hb : b = 0
    · rw [hb]; exact mul_nonneg (sq_nonneg δ) (hA_pos x)
    have ha : a ≠ 0 := fun ha0 ↦ by
      have h1 := hq (-(c + 1) / (2 * b)); rw [ha0, mul_zero, zero_add] at h1
      linarith [show 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) by field_simp [hb]]
    have hcs : b ^ 2 ≤ a * c := by
      linarith [mul_nonneg (hB_nonneg x) (hq (-b / a)),
        show a * ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) = a * c - b ^ 2 by
          field_simp [ha]; ring]
    exact le_of_mul_le_mul_right (by
      rw [← sq]
      exact hcs.trans ((mul_le_mul (hB_le x) (hB_le (B x)) (hB_nonneg (B x))
        (mul_nonneg hδ (hA_pos x))).trans_eq (by ring)))
      (lt_of_le_of_ne (hA_pos (B x)) (Ne.symm hb))
  exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ])

/-! ### Section 1: Two-Grid AMG Contraction & Symmetric V-Cycle Extension -/
section TwoGridAMG
variable {V : Type u} {Vc : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Vc] [InnerProductSpace ℝ Vc] [CompleteSpace Vc]
/-- The symmetrized two-grid AMG error propagation operator `E(ν) = S_post^ν ∘L K ∘L S_pre^ν`. -/
noncomputable def twoGridErrorOperator (TG : TwoGridOperator V Vc) (ν : ℕ) : V →L[ℝ] V :=
  TG.symmetrizedErrorOp ν

/-- Definitional unfolding of `twoGridErrorOperator`. -/
theorem twoGridErrorOperator_def (TG : TwoGridOperator V Vc) (ν : ℕ) :
    twoGridErrorOperator TG ν = TG.symmetrizedErrorOp ν := by rw [twoGridErrorOperator]

/-- Pointwise evaluation of `twoGridErrorOperator`. -/
@[simp] theorem twoGridErrorOperator_apply (TG : TwoGridOperator V Vc) (ν : ℕ) (u : V) :
    twoGridErrorOperator TG ν u = TG.symmetrizedErrorOp ν u := by rw [twoGridErrorOperator_def]

/-- Energy self-adjointness of `twoGridErrorOperator TG ν` under energy-adjoint smoothers. -/
theorem twoGridErrorOperator_energy_symm (TG : TwoGridOperator V Vc)
    (hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp)
    (ν : ℕ) (u v : V) :
    TG.energyInner (twoGridErrorOperator TG ν u) v =
      TG.energyInner u (twoGridErrorOperator TG ν v) := by
  rw [twoGridErrorOperator_def, TG.symmetrizedErrorOp_def, TG.errorOp_def]
  simp only [ContinuousLinearMap.comp_apply]
  rw [energyInner_post_pow_pre_pow TG hadj ν _ v, TG.coarseGridCorrection_energy_symm,
    TG.energyInner_symm, ← energyInner_post_pow_pre_pow TG hadj ν _ u, TG.energyInner_symm]

private lemma twoGridErrorOperator_energy_quad (TG : TwoGridOperator V Vc)
    (hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp) (ν : ℕ) (u : V) :
    TG.energyInner (twoGridErrorOperator TG ν u) u =
      TG.energyNormSq (TG.coarseGridCorrection ((TG.preSmoother ^ ν) u)) := by
  have hidem := DFunLike.congr_fun TG.coarseGridCorrection_idempotent ((TG.preSmoother ^ ν) u)
  rw [twoGridErrorOperator_def, TG.symmetrizedErrorOp_def, TG.errorOp_def]
  simp only [ContinuousLinearMap.comp_apply] at hidem ⊢
  rw [energyInner_post_pow_pre_pow TG hadj ν _ u]
  conv_lhs => rw [← hidem, TG.coarseGridCorrection_energy_symm]; exact (TG.energyNormSq_def _).symm

/-- Energy positive-semidefiniteness of `twoGridErrorOperator TG ν`. -/
theorem twoGridErrorOperator_energy_nonneg (TG : TwoGridOperator V Vc)
    (hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp) (ν : ℕ) (u : V) :
    0 ≤ TG.energyInner (twoGridErrorOperator TG ν u) u :=
  twoGridErrorOperator_energy_quad TG hadj ν u ▸ TG.energyNormSq_nonneg _

/-- **McCormick--Ruge--Stüben / Xu--Zikatanov Exact Two-Grid AMG Energy Contraction**. -/
theorem mccormickRuge_twoGrid_energyContraction (TG : TwoGridOperator V Vc) {M Minv : V →L[ℝ] V}
    {K : ℝ} (hK : 1 ≤ K) (hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp)
    (hM_right : M ∘L Minv = ContinuousLinearMap.id ℝ V) (hM_sa : IsSelfAdjoint M)
    (hM_pos : ∀ x : V, 0 ≤ ⟪M x, x⟫_ℝ) (hsmooth : ∀ v : V,
      TG.energyNormSq (TG.postSmoother v) ≤ TG.energyNormSq v - ⟪Minv (TG.fineOp v), TG.fineOp v⟫_ℝ)
    (hwap : HasWeakApproximationProperty TG M K) {ν : ℕ} (hν : 1 ≤ ν) :
    0 ≤ 1 - 1 / K ∧ 1 - 1 / K < 1 ∧
      ∀ u : V, TG.energyNorm (twoGridErrorOperator TG ν u) ≤ (1 - 1 / K) * TG.energyNorm u := by
  have hnn : 0 ≤ 1 - 1 / K := sub_nonneg.mpr ((div_le_one (by linarith : 0 < K)).mpr hK)
  refine ⟨hnn, by linarith [div_pos zero_lt_one (by linarith : 0 < K)], fun u ↦ ?_⟩
  rw [twoGridErrorOperator_apply]
  simpa only [max_eq_right hnn] using symmetrizedTwoGrid_energyNorm_le TG (c_S := 1) hadj
    hM_right hM_sa hM_pos zero_lt_one (fun v ↦ by simpa only [one_mul] using hsmooth v) hwap hν u

/-- Damped-Richardson specialization of `mccormickRuge_twoGrid_energyContraction`. -/
theorem mccormickRuge_richardson_twoGrid_contraction (TG : TwoGridOperator V Vc) {ω K : ℝ}
    (hpre : TG.preSmoother = richardsonSmoother TG.fineOp ω)
    (hpost : TG.postSmoother = richardsonSmoother TG.fineOp ω)
    (hω : 0 < ω) (hωA : ω * ‖TG.fineOp‖ < 2) (hK : ω * (2 - ω * ‖TG.fineOp‖) ≤ K)
    (hwap : HasWeakApproximationProperty TG (ContinuousLinearMap.id ℝ V) K) {ν : ℕ} (hν : 1 ≤ ν) :
    0 ≤ 1 - ω * (2 - ω * ‖TG.fineOp‖) / K ∧ 1 - ω * (2 - ω * ‖TG.fineOp‖) / K < 1 ∧
      ∀ u : V, TG.energyNorm (twoGridErrorOperator TG ν u) ≤
        (1 - ω * (2 - ω * ‖TG.fineOp‖) / K) * TG.energyNorm u := by
  let cS := ω * (2 - ω * ‖TG.fineOp‖); have hc : 0 < cS := mul_pos hω (by linarith)
  have hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp := by
    rw [hpre, hpost, ← ContinuousLinearMap.star_eq_adjoint, (richardsonSmoother_isSelfAdjoint
      TG.isSelfAdjoint_fineOp ω).star_eq, richardsonSmoother_def]; ext; simp
  have hsmooth : ∀ v : V, TG.energyNormSq (TG.postSmoother v) ≤ TG.energyNormSq v -
      ⟪(cS • ContinuousLinearMap.id ℝ V) (TG.fineOp v), TG.fineOp v⟫_ℝ := fun v ↦ by
    rw [hpost, TG.energyNormSq_def, TG.energyNormSq_def, TG.energyInner_def, TG.energyInner_def]
    simpa [real_inner_smul_left, cS] using
      richardsonSmoother_energy_dissipation TG.isSelfAdjoint_fineOp ω v
  have hwap' : HasWeakApproximationProperty TG (cS⁻¹ • ContinuousLinearMap.id ℝ V) (K / cS) := by
    rw [hasWeakApproximationProperty_iff]; refine ⟨div_pos (lt_of_lt_of_le hc hK) hc, fun v ↦ ?_⟩
    obtain ⟨w, hw⟩ := ((hasWeakApproximationProperty_iff TG _ K).1 hwap).2 v; refine ⟨w, ?_⟩
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left] at hw ⊢
    exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hc.le)).trans_eq (by ring)
  simpa only [show 1 / (K / cS) = cS / K by field_simp [hc.ne', (lt_of_lt_of_le hc hK).ne'],
    cS] using mccormickRuge_twoGrid_energyContraction TG ((one_le_div hc).mpr hK) hadj
    (by ext; simp [hc.ne']) (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by
      simp [real_inner_smul_right, real_inner_comm])
    (fun _ ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left]
      exact mul_nonneg (inv_nonneg.mpr hc.le) real_inner_self_nonneg) hsmooth hwap' hν
end TwoGridAMG

section VCycleMultigrid
variable {V : ℕ → Type u}
  [∀ ℓ, NormedAddCommGroup (V ℓ)] [∀ ℓ, InnerProductSpace ℝ (V ℓ)] [∀ ℓ, CompleteSpace (V ℓ)]
private lemma levelOp_nonneg (H : MultigridHierarchy V) (ℓ : ℕ) (x : V ℓ) :
    0 ≤ ⟪H.levelOp ℓ x, x⟫_ℝ := H.levelOp_def ℓ ▸ let ⟨_, hαc, hc⟩ :=
  (H.level ℓ).coercive_coarseOp; (mul_nonneg hαc.le (sq_nonneg _)).trans (hc x)

private lemma levelOp_prolongation_inner (H : MultigridHierarchy V) (ℓ : ℕ) (v : V ℓ)
    (w : V (ℓ + 1)) : ⟪H.levelOp (ℓ + 1) ((H.level ℓ).prolongation v), w⟫_ℝ = ⟪H.levelOp ℓ v,
      (H.level ℓ).coarseInv ((H.level ℓ).restriction ((H.level ℓ).fineOp w))⟫_ℝ := by
  let TG := H.level ℓ
  have hAc := DFunLike.congr_fun TG.coarseOp_comp_coarseInv (TG.restriction (TG.fineOp w))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hAc
  rw [H.levelOp_succ_eq_fineOp ℓ, H.levelOp_def ℓ, inner_sa_comm TG.isSelfAdjoint_coarseOp, hAc,
    TG.restriction_def, ContinuousLinearMap.adjoint_inner_right,
    inner_sa_comm TG.isSelfAdjoint_fineOp]

private lemma vCycle_energy_bilinear_recursion (H : MultigridHierarchy V) (ℓ : ℕ)
    (hadj : (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother = (H.level ℓ).preSmoother.adjoint ∘L
      (H.level ℓ).fineOp) (u v : V (ℓ + 1)) : ⟪H.levelOp (ℓ + 1) (H.cycleErrorOp 1 1 1 (ℓ + 1) u),
      v⟫_ℝ = (H.level ℓ).energyInner ((H.level ℓ).coarseGridCorrection ((H.level ℓ).preSmoother u))
        ((H.level ℓ).coarseGridCorrection ((H.level ℓ).preSmoother v)) + ⟪H.levelOp ℓ
        (H.cycleErrorOp 1 1 1 ℓ ((H.level ℓ).coarseInv ((H.level ℓ).restriction
          ((H.level ℓ).fineOp ((H.level ℓ).preSmoother u))))), (H.level ℓ).coarseInv
          ((H.level ℓ).restriction ((H.level ℓ).fineOp ((H.level ℓ).preSmoother v)))⟫_ℝ := by
  let TG := H.level ℓ; let u' := TG.preSmoother u; let v' := TG.preSmoother v
  let q := TG.coarseInv (TG.restriction (TG.fineOp u'))
  have hidem := DFunLike.congr_fun TG.coarseGridCorrection_idempotent u'
  simp only [ContinuousLinearMap.comp_apply] at hidem
  rw [H.cycleErrorOp_succ_eq_twoGrid_add 1 1 1 ℓ]
  simp only [(H.level ℓ).errorOp_def, pow_one, add_apply, ContinuousLinearMap.comp_apply,
    map_add, inner_add_left]; congr 1
  · rw [H.levelOp_succ_eq_fineOp ℓ, ← TG.energyInner_def, energyInner_post_pre TG hadj]
    conv_lhs => rw [← hidem]; exact TG.coarseGridCorrection_energy_symm _ _
  · rw [H.levelOp_succ_eq_fineOp ℓ, ← TG.energyInner_def, energyInner_post_pre TG hadj]
    simpa only [TG.energyInner_def, H.levelOp_succ_eq_fineOp ℓ] using
      levelOp_prolongation_inner H ℓ (H.cycleErrorOp 1 1 1 ℓ q) v'

/-- **Quadratic Pythagorean Recursion for the Symmetric V-Cycle**. -/
theorem vCycle_energy_recursion (H : MultigridHierarchy V) (ℓ : ℕ)
    (hadj : (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother =
      (H.level ℓ).preSmoother.adjoint ∘L (H.level ℓ).fineOp) (u : V (ℓ + 1)) :
    ⟪H.levelOp (ℓ + 1) (H.cycleErrorOp 1 1 1 (ℓ + 1) u), u⟫_ℝ =
      (H.level ℓ).energyNormSq ((H.level ℓ).coarseGridCorrection ((H.level ℓ).preSmoother u)) +
      ⟪H.levelOp ℓ (H.cycleErrorOp 1 1 1 ℓ ((H.level ℓ).coarseInv ((H.level ℓ).restriction
        ((H.level ℓ).fineOp ((H.level ℓ).preSmoother u))))),
        (H.level ℓ).coarseInv ((H.level ℓ).restriction
          ((H.level ℓ).fineOp ((H.level ℓ).preSmoother u)))⟫_ℝ := by
  rw [(H.level ℓ).energyNormSq_def]; exact vCycle_energy_bilinear_recursion H ℓ hadj u u

/-- **Energy Self-Adjointness and Positive Semidefiniteness of the Symmetric V-Cycle**. -/
theorem vCycle_energy_symm_nonneg (H : MultigridHierarchy V)
    (hadj : ∀ ℓ : ℕ, (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother =
      (H.level ℓ).preSmoother.adjoint ∘L (H.level ℓ).fineOp) :
    ∀ ℓ : ℕ, (∀ u v : V ℓ, ⟪H.levelOp ℓ (H.cycleErrorOp 1 1 1 ℓ u), v⟫_ℝ =
        ⟪H.levelOp ℓ u, H.cycleErrorOp 1 1 1 ℓ v⟫_ℝ) ∧
      (∀ u : V ℓ, 0 ≤ ⟪H.levelOp ℓ (H.cycleErrorOp 1 1 1 ℓ u), u⟫_ℝ) := fun ℓ ↦ by
  induction ℓ with
  | zero => exact ⟨fun _ _ ↦ by simp [H.cycleErrorOp_zero], fun _ ↦ by simp [H.cycleErrorOp_zero]⟩
  | succ k ih =>
    refine ⟨fun u v ↦ ?_, fun u ↦ (vCycle_energy_recursion H k (hadj k) u) ▸
      add_nonneg ((H.level k).energyNormSq_nonneg _) (ih.2 _)⟩
    rw [vCycle_energy_bilinear_recursion H k (hadj k) u v, show ⟪H.levelOp (k + 1) u,
        H.cycleErrorOp 1 1 1 (k + 1) v⟫_ℝ = ⟪H.levelOp (k + 1) (H.cycleErrorOp 1 1 1 (k + 1) v),
        u⟫_ℝ by rw [H.levelOp_succ_eq_fineOp k, inner_sa_comm (H.level k).isSelfAdjoint_fineOp,
          real_inner_comm], vCycle_energy_bilinear_recursion H k (hadj k) v u,
      (H.level k).energyInner_symm]
    congr 1; rw [ih.1, H.levelOp_def k, inner_sa_comm (H.level k).isSelfAdjoint_coarseOp,
      real_inner_comm]

private lemma vCycle_step_quad_le (H : MultigridHierarchy V) (k : ℕ)
    (hadj : (H.level k).fineOp ∘L (H.level k).postSmoother =
      (H.level k).preSmoother.adjoint ∘L (H.level k).fineOp)
    {δ : ℝ} (hδ : ∀ w : V k, ⟪H.levelOp k (H.cycleErrorOp 1 1 1 k w), w⟫_ℝ ≤
      δ * ⟪H.levelOp k w, w⟫_ℝ) (u : V (k + 1)) :
    ⟪H.levelOp (k + 1) (H.cycleErrorOp 1 1 1 (k + 1) u), u⟫_ℝ ≤
      (1 - δ) * (H.level k).energyNormSq ((H.level k).coarseGridCorrection
        ((H.level k).preSmoother u)) +
      δ * (H.level k).energyNormSq ((H.level k).preSmoother u) := by
  let TG := H.level k; let u' := TG.preSmoother u
  let q := TG.coarseInv (TG.restriction (TG.fineOp u'))
  have hq_norm : ⟪H.levelOp k q, q⟫_ℝ = TG.energyNormSq (TG.coarseProjection u') := by
    have h3 := congrArg (· ^ 2) (H.energyNorm_prolongation k q)
    rw [H.levelEnergyNorm_succ_eq k, show TG.prolongation q = TG.coarseProjection u' by
        rw [TG.coarseProjection_def]; rfl, TG.energyNorm_sq, MultigridHierarchy.levelEnergyNorm_def,
      Real.sq_sqrt (levelOp_nonneg H k q)] at h3; exact h3.symm
  have hpy : TG.energyNormSq (TG.coarseProjection u') =
      TG.energyNormSq u' - TG.energyNormSq (TG.coarseGridCorrection u') := by
    linarith [TG.coarseGridCorrection_energy_pythagorean u']
  rw [vCycle_energy_recursion H k hadj u]; linarith [(hδ q).trans_eq (by rw [hq_norm, hpy])]

private lemma vCycle_energyNorm_of_quad_bound (H : MultigridHierarchy V)
    (hadj : ∀ ℓ : ℕ, (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother =
      (H.level ℓ).preSmoother.adjoint ∘L (H.level ℓ).fineOp)
    {δ : ℝ} (hδ : 0 ≤ δ) (ℓ : ℕ)
    (hquad : ∀ u : V ℓ, ⟪H.levelOp ℓ (H.cycleErrorOp 1 1 1 ℓ u), u⟫_ℝ ≤
      δ * ⟪H.levelOp ℓ u, u⟫_ℝ) (u : V ℓ) :
    H.levelEnergyNorm ℓ (H.cycleErrorOp 1 1 1 ℓ u) ≤ δ * H.levelEnergyNorm ℓ u := by
  rw [H.levelEnergyNorm_def, H.levelEnergyNorm_def]
  exact energyNorm_le_of_energy_symm_quad (levelOp_nonneg H ℓ)
    (vCycle_energy_symm_nonneg H hadj ℓ).1 (vCycle_energy_symm_nonneg H hadj ℓ).2 hδ hquad u

/-- **McCormick Uniform Symmetric V-Cycle Contraction**. -/
theorem vCycle_uniform_energyContraction (H : MultigridHierarchy V) {C_V : ℝ} (hCV : 0 ≤ C_V)
    (hadj : ∀ ℓ : ℕ, (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother =
      (H.level ℓ).preSmoother.adjoint ∘L (H.level ℓ).fineOp)
    (hdiss : ∀ (ℓ : ℕ) (u : V (ℓ + 1)),
      (H.level ℓ).energyNormSq ((H.level ℓ).coarseGridCorrection ((H.level ℓ).preSmoother u)) ≤
        C_V * ((H.level ℓ).energyNormSq u - (H.level ℓ).energyNormSq ((H.level ℓ).preSmoother u))) :
    0 ≤ 1 - 1 / (1 + C_V) ∧ 1 - 1 / (1 + C_V) < 1 ∧ ∀ (ℓ : ℕ) (u : V ℓ),
      H.levelEnergyNorm ℓ (H.cycleErrorOp 1 1 1 ℓ u) ≤
        (1 - 1 / (1 + C_V)) * H.levelEnergyNorm ℓ u := by
  let δ := 1 - 1 / (1 + C_V); have h1CV : 0 < 1 + C_V := by linarith
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ((div_le_one h1CV).mpr (by linarith))
  have hquad : ∀ ℓ (u : V ℓ),
      ⟪H.levelOp ℓ (H.cycleErrorOp 1 1 1 ℓ u), u⟫_ℝ ≤ δ * ⟪H.levelOp ℓ u, u⟫_ℝ := fun ℓ ↦ by
    induction ℓ with
    | zero =>
      intro u
      simp only [MultigridHierarchy.cycleErrorOp_zero, zero_apply, map_zero, inner_zero_left]
      exact mul_nonneg hδ_nn (levelOp_nonneg H 0 u)
    | succ k ih =>
      intro u; let TG := H.level k; let u' := TG.preSmoother u
      have hcoeff : (1 - δ) * C_V = δ := by dsimp [δ]; field_simp [h1CV.ne']; ring
      have h1mδ : 0 ≤ 1 - δ := by rw [show 1 - δ = 1 / (1 + C_V) by dsimp [δ]; ring]; positivity
      refine ((vCycle_step_quad_le H k (hadj k) ih u).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (hdiss k u) h1mδ) _)).trans_eq ?_
      rw [H.levelOp_succ_eq_fineOp k, ← TG.energyInner_def, ← TG.energyNormSq_def]
      linear_combination (TG.energyNormSq u - TG.energyNormSq u') * hcoeff
  exact ⟨hδ_nn, by linarith [div_pos zero_lt_one h1CV],
    fun ℓ u ↦ vCycle_energyNorm_of_quad_bound H hadj hδ_nn ℓ (hquad ℓ) u⟩

/-- **Unconditional Finite-Level Symmetric V-Cycle Contraction**. -/
theorem vCycle_finiteLevel_contraction (H : MultigridHierarchy V) {ρ_TG : ℝ} (hρ_nonneg : 0 ≤ ρ_TG)
    (hρ_lt_one : ρ_TG < 1) (hadj : ∀ ℓ : ℕ, (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother =
      (H.level ℓ).preSmoother.adjoint ∘L (H.level ℓ).fineOp) (hpre : ∀ (ℓ : ℕ) (u : V (ℓ + 1)),
      (H.level ℓ).energyNorm ((H.level ℓ).preSmoother u) ≤ (H.level ℓ).energyNorm u)
    (hTG : ∀ (ℓ : ℕ) (u : V (ℓ + 1)),
      (H.level ℓ).energyNorm (twoGridErrorOperator (H.level ℓ) 1 u) ≤
        ρ_TG * (H.level ℓ).energyNorm u) :
    ∀ ℓ : ℕ, 0 ≤ 1 - (1 - ρ_TG) ^ ℓ ∧ 1 - (1 - ρ_TG) ^ ℓ < 1 ∧ ∀ u : V ℓ,
      H.levelEnergyNorm ℓ (H.cycleErrorOp 1 1 1 ℓ u) ≤
        (1 - (1 - ρ_TG) ^ ℓ) * H.levelEnergyNorm ℓ u := by
  have h1mρ : 0 < 1 - ρ_TG := sub_pos.mpr hρ_lt_one
  have hδ : ∀ ℓ : ℕ, 0 ≤ 1 - (1 - ρ_TG) ^ ℓ ∧ 1 - (1 - ρ_TG) ^ ℓ < 1 := fun ℓ ↦
    ⟨sub_nonneg.mpr (pow_le_one₀ h1mρ.le (by linarith)), sub_lt_self 1 (pow_pos h1mρ ℓ)⟩
  have hquad : ∀ ℓ (u : V ℓ), ⟪H.levelOp ℓ (H.cycleErrorOp 1 1 1 ℓ u), u⟫_ℝ ≤
      (1 - (1 - ρ_TG) ^ ℓ) * ⟪H.levelOp ℓ u, u⟫_ℝ := fun ℓ ↦ by
    induction ℓ with
    | zero =>
      intro u
      simp only [MultigridHierarchy.cycleErrorOp_zero, zero_apply, map_zero, inner_zero_left]
      exact mul_nonneg (hδ 0).1 (levelOp_nonneg H 0 u)
    | succ k ih =>
      intro u; let TG := H.level k; let u' := TG.preSmoother u
      have hpre_sq : TG.energyNormSq u' ≤ TG.energyNormSq u := by
        simpa only [TG.energyNorm_sq] using (sq_le_sq₀ (TG.energyNorm_nonneg _)
          (TG.energyNorm_nonneg _)).mpr (hpre k u)
      have hTG_sq : TG.energyNormSq (TG.coarseGridCorrection u') ≤ ρ_TG * TG.energyNormSq u := by
        have hq := twoGridErrorOperator_energy_quad TG (hadj k) 1 u; simp only [pow_one] at hq
        exact (hq ▸ ((le_abs_self _).trans (TG.energyInner_cauchy_schwarz _ _)).trans
          (mul_le_mul_of_nonneg_right (hTG k u) (TG.energyNorm_nonneg u))).trans_eq
          (by rw [← TG.energyNorm_sq]; ring)
      have h1mδk : 1 - (1 - (1 - ρ_TG) ^ k) = (1 - ρ_TG) ^ k := by ring
      refine ((vCycle_step_quad_le H k (hadj k) ih u).trans (add_le_add
        (mul_le_mul_of_nonneg_left hTG_sq (by rw [h1mδk]; positivity))
        (mul_le_mul_of_nonneg_left hpre_sq (hδ k).1))).trans_eq ?_
      rw [h1mδk, pow_succ, H.levelOp_succ_eq_fineOp k, ← TG.energyInner_def, ← TG.energyNormSq_def]
      ring
  exact fun ℓ ↦ ⟨(hδ ℓ).1, (hδ ℓ).2,
    fun u ↦ vCycle_energyNorm_of_quad_bound H hadj (hδ ℓ).1 ℓ (hquad ℓ) u⟩
end VCycleMultigrid

/-! ### Section 2: Lions Variational Identity, Fictitious-Space Bridge & Inexact Additive Schwarz -/
section SchwarzSumTransfer
variable {ι : Type v} {V : Type u} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Canonical fictitious-space transfer map `R : PiLp 2 (fun i ↦ W i) →L[ℝ] V` summing subspace
components. -/
noncomputable def schwarzSumMap (W : ι → Submodule ℝ V) :
    (PiLp 2 fun i : ι ↦ ↥(W i)) →L[ℝ] V :=
  ∑ i : ι, (W i).subtypeL.comp (PiLp.proj 2 (fun j : ι ↦ ↥(W j)) i)

/-- Definitional unfolding of `schwarzSumMap`. -/
theorem schwarzSumMap_def (W : ι → Submodule ℝ V) :
    schwarzSumMap W = ∑ i : ι, (W i).subtypeL.comp (PiLp.proj 2 (fun j : ι ↦ ↥(W j)) i) := by
  rw [schwarzSumMap]

/-- Pointwise evaluation `schwarzSumMap W w = ∑ i, (w.ofLp i : V)`. -/
@[simp] theorem schwarzSumMap_apply (W : ι → Submodule ℝ V) (w : PiLp 2 fun i : ι ↦ ↥(W i)) :
    schwarzSumMap W w = ∑ i : ι, (w.ofLp i : V) := by simp [schwarzSumMap_def]

private lemma schwarzSumMap_norm_sq_le_of_scs (W : ι → Submodule ℝ V)
    {E : Matrix ι ι ℝ} {Λ : ℝ} (hE_scs : ∀ i j, ∀ u ∈ W i, ∀ v ∈ W j,
      |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖)
    (hE_quad : ∀ x : ι → ℝ, ∑ i : ι, ∑ j : ι, E i j * x i * x j ≤ Λ * ∑ i : ι, x i ^ 2)
    (uD : PiLp 2 fun i : ι ↦ ↥(W i)) :
    innerSL ℝ (schwarzSumMap W uD) (schwarzSumMap W uD) ≤ Λ * innerSL ℝ uD uD := by
  change ⟪schwarzSumMap W uD, schwarzSumMap W uD⟫_ℝ ≤ Λ * ⟪uD, uD⟫_ℝ
  rw [schwarzSumMap_apply, sum_inner]
  conv_rhs => rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  calc ∑ i : ι, ⟪(uD.ofLp i : V), ∑ j : ι, (uD.ofLp j : V)⟫_ℝ
      = ∑ i : ι, ∑ j : ι, ⟪(uD.ofLp i : V), (uD.ofLp j : V)⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
    _ ≤ ∑ i : ι, ∑ j : ι, E i j * ‖(uD.ofLp i : V)‖ * ‖(uD.ofLp j : V)‖ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (le_abs_self _).trans (hE_scs i j _ (uD.ofLp i).2 _ (uD.ofLp j).2)
    _ ≤ Λ * ∑ i : ι, ‖(uD.ofLp i : V)‖ ^ 2 := hE_quad (fun i ↦ ‖(uD.ofLp i : V)‖)
    _ = Λ * ∑ i : ι, ‖uD.ofLp i‖ ^ 2 := rfl

private lemma schwarzSumMap_norm_sq_le_of_coloring (W : ι → Submodule ℝ V) {n_c : ℕ}
    (color : ι → Fin n_c)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0)
    (uD : PiLp 2 fun i : ι ↦ ↥(W i)) :
    innerSL ℝ (schwarzSumMap W uD) (schwarzSumMap W uD) ≤ (n_c : ℝ) * innerSL ℝ uD uD := by
  change ⟪schwarzSumMap W uD, schwarzSumMap W uD⟫_ℝ ≤ (n_c : ℝ) * ⟪uD, uD⟫_ℝ
  rw [schwarzSumMap_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    PiLp.norm_sq_eq_of_L2]
  let fiber : Fin n_c → Finset ι := fun c ↦ Finset.univ.filter fun i ↦ color i = c
  let s : Fin n_c → V := fun c ↦ ∑ i ∈ fiber c, (uD.ofLp i : V)
  have hpart : ∑ i : ι, (uD.ofLp i : V) = ∑ c : Fin n_c, s c :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
  have hcs : ‖∑ c : Fin n_c, s c‖ ^ 2 ≤ (n_c : ℝ) * ∑ c : Fin n_c, ‖s c‖ ^ 2 := by
    have h1 := norm_sum_le (Finset.univ : Finset (Fin n_c)) s
    have h2 : (∑ c : Fin n_c, ‖s c‖) ^ 2 ≤ (n_c : ℝ) * ∑ c : Fin n_c, ‖s c‖ ^ 2 := by
      have hdiff : 0 ≤ ∑ c : Fin n_c, ∑ d : Fin n_c, (‖s c‖ - ‖s d‖) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ c : Fin n_c, ∑ d : Fin n_c, (‖s c‖ - ‖s d‖) ^ 2 =
          2 * (n_c : ℝ) * ∑ c : Fin n_c, ‖s c‖ ^ 2 - 2 * (∑ c : Fin n_c, ‖s c‖) ^ 2 := by
        have hmul : ∑ c : Fin n_c, ∑ d : Fin n_c, 2 * ‖s c‖ * ‖s d‖ =
            2 * (∑ c : Fin n_c, ‖s c‖) ^ 2 := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, sq]
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hmul, ← Finset.mul_sum]
        ring
      linarith
    exact ((sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr h1).trans h2
  have horth_c : ∀ c : Fin n_c, ‖s c‖ ^ 2 = ∑ i ∈ fiber c, ‖(uD.ofLp i : V)‖ ^ 2 := fun c ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · exact real_inner_self_eq_norm_sq _
    · intro j hj hji
      exact horth i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
        hji.symm _ (uD.ofLp i).2 _ (uD.ofLp j).2
    · intro hni; exact absurd hi hni
  rw [hpart]; refine hcs.trans_eq ?_; congr 1; simp_rw [horth_c]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

/-- Row-sum quadratic bound for symmetric nonnegative matrices: `∀ i, ∑ j, E i j ≤ Λ` implies
`∑ i, ∑ j, E i j * x i * x j ≤ Λ * ∑ i, x i ^ 2`. -/
theorem matrix_quadForm_le_of_rowSum_le {E : Matrix ι ι ℝ} {Λ : ℝ}
    (hEsym : E.IsSymm) (hEnn : ∀ i j, 0 ≤ E i j) (hrow : ∀ i, ∑ j : ι, E i j ≤ Λ)
    (x : ι → ℝ) : ∑ i : ι, ∑ j : ι, E i j * x i * x j ≤ Λ * ∑ i : ι, x i ^ 2 := by
  have hsym_sum : ∑ i : ι, ∑ j : ι, E i j * x j ^ 2 = ∑ i : ι, ∑ j : ι, E i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [show E j i = E i j from congr_fun (congr_fun hEsym i) j]
  calc ∑ i : ι, ∑ j : ι, E i j * x i * x j
      ≤ ∑ i : ι, ∑ j : ι, E i j * (x i ^ 2 + x j ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          linarith [mul_nonneg (hEnn i j) (sq_nonneg (x i - x j))]
    _ = ((∑ i : ι, ∑ j : ι, E i j * x i ^ 2) + (∑ i : ι, ∑ j : ι, E i j * x j ^ 2)) / 2 := by
        simp only [← Finset.sum_div, mul_add, Finset.sum_add_distrib]
    _ = ∑ i : ι, (∑ j : ι, E i j) * x i ^ 2 := by
        rw [hsym_sum, add_self_div_two]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ i : ι, Λ * x i ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _)
    _ = Λ * ∑ i : ι, x i ^ 2 := (Finset.mul_sum _ _ _).symm
end SchwarzSumTransfer

section SchwarzBlockOps
variable {ι : Type v} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Block-diagonal local solver on `PiLp 2 (fun i ↦ W i)` induced by bounded operators `B i`. -/
noncomputable def schwarzBlockOp (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    (B : ι → (V →L[ℝ] V)) :
    (PiLp 2 fun i : ι ↦ ↥(W i)) →L[ℝ] (PiLp 2 fun i : ι ↦ ↥(W i)) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun i : ι ↦ ↥(W i))).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i ↦ (W i).orthogonalProjectionOnto.comp
      ((B i).comp ((W i).subtypeL.comp (PiLp.proj 2 (fun j : ι ↦ ↥(W j)) i))))

/-- Definitional unfolding of `schwarzBlockOp`. -/
theorem schwarzBlockOp_def (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    (B : ι → (V →L[ℝ] V)) :
    schwarzBlockOp W B = (PiLp.continuousLinearEquiv 2 ℝ
      (fun i : ι ↦ ↥(W i))).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ (W i).orthogonalProjectionOnto.comp
          ((B i).comp ((W i).subtypeL.comp (PiLp.proj 2 (fun j : ι ↦ ↥(W j)) i)))) := by
  rw [schwarzBlockOp]

/-- Componentwise evaluation of `schwarzBlockOp W B`. -/
@[simp] theorem schwarzBlockOp_apply (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    (B : ι → (V →L[ℝ] V)) (w : PiLp 2 fun i : ι ↦ ↥(W i)) (i : ι) :
    ((schwarzBlockOp W B w).ofLp i : V) = (W i).starProjection (B i (w.ofLp i : V)) := by
  simp only [schwarzBlockOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, PiLp.proj_apply,
    Submodule.coe_subtypeL, Submodule.coe_orthogonalProjectionOnto_apply]
  rfl
end SchwarzBlockOps

section SchwarzFiniteOps
variable {ι : Type v} {V : Type u} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
private lemma sphere_rayleigh_ratio_le_of_bounds [Nontrivial V] {T : V →L[ℝ] V} {c_min c_max : ℝ}
    (hc_min : 0 < c_min) (hlo : ∀ u : V, c_min * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ)
    (hhi : ∀ u : V, ⟪T u, u⟫_ℝ ≤ c_max * ‖u‖ ^ 2) :
    sSup ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) /
      sInf ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) ≤ c_max / c_min := by
  let S := (fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hne : S.Nonempty := ⟨⟪T (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ, ‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (norm_pos_iff.mpr hv), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)], rfl⟩
  have hloS : ∀ r ∈ S, c_min ≤ r := by
    rintro _ ⟨u, hu, rfl⟩; rw [Metric.mem_sphere, dist_zero_right] at hu; simpa [hu] using hlo u
  have hhiS : ∀ r ∈ S, r ≤ c_max := by
    rintro _ ⟨u, hu, rfl⟩; rw [Metric.mem_sphere, dist_zero_right] at hu; simpa [hu] using hhi u
  have hmin : c_min ≤ sInf S := le_csInf hne hloS
  have hmax : sSup S ≤ c_max := csSup_le hne hhiS
  have hS_nn : 0 ≤ sSup S := (hc_min.le.trans hmin).trans
    ((csInf_le ⟨c_min, hloS⟩ hne.some_mem).trans (le_csSup ⟨c_max, hhiS⟩ hne.some_mem))
  exact div_le_div₀ (hS_nn.trans hmax) hmax hc_min hmin

/-- Inexact additive Schwarz preconditioned operator `∑ i, P_i ∘L B_i ∘L P_i` on a finite family of
closed subspaces `W : ι → Submodule ℝ V` (specializing to exact additive Schwarz for `B i = id`). -/
noncomputable def inexactAdditiveSchwarzOp (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    (B : ι → (V →L[ℝ] V)) : V →L[ℝ] V :=
  ∑ i : ι, (W i).starProjection ∘L B i ∘L (W i).starProjection

/-- Definitional unfolding of `inexactAdditiveSchwarzOp`. -/
theorem inexactAdditiveSchwarzOp_def (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    (B : ι → (V →L[ℝ] V)) :
    inexactAdditiveSchwarzOp W B =
      ∑ i : ι, (W i).starProjection ∘L B i ∘L (W i).starProjection := by
  rw [inexactAdditiveSchwarzOp]

/-- Pointwise evaluation of `inexactAdditiveSchwarzOp`. -/
@[simp] theorem inexactAdditiveSchwarzOp_apply (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    (B : ι → (V →L[ℝ] V)) (u : V) :
    inexactAdditiveSchwarzOp W B u =
      ∑ i : ι, (W i).starProjection (B i ((W i).starProjection u)) := by
  simp [inexactAdditiveSchwarzOp_def]

/-- Quadratic-form identity for `inexactAdditiveSchwarzOp W B`. -/
theorem inexactAdditiveSchwarzOp_inner_self (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    (B : ι → (V →L[ℝ] V)) (u : V) :
    ⟪inexactAdditiveSchwarzOp W B u, u⟫_ℝ =
      ∑ i : ι, ⟪B i ((W i).starProjection u), (W i).starProjection u⟫_ℝ :=
  (inexactAdditiveSchwarzOp_apply W B u ▸ sum_inner _ _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ (W i).inner_starProjection_left_eq_right _ u)

private lemma exactSchwarz_inner_self (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)] (u : V) :
    ⟪inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V) u, u⟫_ℝ =
      ∑ i : ι, ‖(W i).starProjection u‖ ^ 2 := by
  rw [inexactAdditiveSchwarzOp_inner_self]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]

private lemma exactSchwarz_stableSplitting_to_fictitious (W : ι → Submodule ℝ V) {C₀ : ℝ}
    (hC₀ : 0 < C₀) (hS : ∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) (u : V) :
    ∃ uD : PiLp 2 fun i : ι ↦ ↥(W i), schwarzSumMap W uD = u ∧
      C₀⁻¹ ^ 2 * innerSL ℝ uD uD ≤ innerSL ℝ u u := by
  obtain ⟨w, hsum, hbd⟩ := hS u
  refine ⟨WithLp.toLp 2 w, by rw [schwarzSumMap_apply]; exact hsum.symm, ?_⟩
  change C₀⁻¹ ^ 2 * ⟪WithLp.toLp 2 w, WithLp.toLp 2 w⟫_ℝ ≤ ⟪u, u⟫_ℝ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
  have hnorm : ∑ i : ι, ‖(WithLp.toLp 2 w).ofLp i‖ ^ 2 = ∑ i : ι, ‖(w i : V)‖ ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hnorm, inv_pow]
  calc (C₀ ^ 2)⁻¹ * ∑ i : ι, ‖(w i : V)‖ ^ 2
      ≤ (C₀ ^ 2)⁻¹ * (C₀ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = ‖u‖ ^ 2 := by field_simp [hC₀.ne']
end SchwarzFiniteOps

section SchwarzSpectralTheory
variable {ι : Type v} {V : Type u} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]
/-- Self-adjointness of `inexactAdditiveSchwarzOp W B` when every `B i` is self-adjoint. -/
theorem inexactAdditiveSchwarzOp_isSelfAdjoint (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    {B : ι → (V →L[ℝ] V)} (hB : ∀ i : ι, IsSelfAdjoint (B i)) :
    IsSelfAdjoint (inexactAdditiveSchwarzOp W B) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ by
    simp only [ContinuousLinearMap.coe_coe, inexactAdditiveSchwarzOp_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [(W i).inner_starProjection_left_eq_right, inner_sa_comm (hB i),
        ← (W i).inner_starProjection_left_eq_right]

/-- **Fictitious-Space Representation of Inexact Additive Schwarz**: `inexactAdditiveSchwarzOp W B`
coincides with `InnerProductSpace.fictitiousSpaceOp id (schwarzBlockOp W B) (schwarzSumMap W)`. -/
theorem inexactAdditiveSchwarzOp_eq_fictitiousSpaceOp (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] (B : ι → (V →L[ℝ] V)) :
    inexactAdditiveSchwarzOp W B =
      InnerProductSpace.fictitiousSpaceOp (ContinuousLinearMap.id ℝ V)
        (schwarzBlockOp W B) (schwarzSumMap W) := by
  have hadj : ∀ u : V, (schwarzSumMap W).adjoint u =
      WithLp.toLp 2 (fun i ↦ (W i).orthogonalProjectionOnto u) := fun u ↦
    ext_inner_right ℝ fun y ↦ by
      rw [ContinuousLinearMap.adjoint_inner_left, schwarzSumMap_apply, inner_sum, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ ((W i).adjoint_subtypeL ▸
        ContinuousLinearMap.adjoint_inner_left (W i).subtypeL (y.ofLp i) u).symm
  ext u
  rw [inexactAdditiveSchwarzOp_apply, InnerProductSpace.fictitiousSpaceOp_apply,
    ContinuousLinearMap.id_apply, schwarzSumMap_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [schwarzBlockOp_apply, hadj u, WithLp.ofLp_toLp, (W i).coe_orthogonalProjectionOnto_apply]

private lemma exactSchwarz_eq_fictitiousSpaceOp (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] :
    inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V) =
      InnerProductSpace.fictitiousSpaceOp (ContinuousLinearMap.id ℝ V)
        (ContinuousLinearEquiv.refl ℝ (PiLp 2 fun i : ι ↦ ↥(W i))).symm.toContinuousLinearMap
        (schwarzSumMap W) := by
  rw [inexactAdditiveSchwarzOp_eq_fictitiousSpaceOp]; congr 1; ext w i
  simp only [schwarzBlockOp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
    (W i).starProjection_eq_self_iff.mpr (w.ofLp i).2]

/-- **Lions's Variational Identity and Invertibility of Exact Additive Schwarz**: under a stable
splitting with constant `C₀ > 0`, `T_AS = ∑ P_i` is a continuous linear equivalence `V ≃L[ℝ] V`,
satisfies `C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T_AS u, u⟫_ℝ`, and `w*_i = P_i (T_AS⁻¹ u)` attains the exact
minimum `min { ∑ ‖w_i‖ ^ 2 : u = ∑ w_i, w_i ∈ W_i } = ⟪T_AS⁻¹ u, u⟫_ℝ`. -/
theorem lions_variational_identity (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hS : ∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) :
    let T := inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V)
    ∃ e : V ≃L[ℝ] V, e.toContinuousLinearMap = T ∧
      (∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ) ∧
      ∀ u : V,
        u = ∑ i : ι, ((W i).orthogonalProjectionOnto (e.symm u) : V) ∧
        ∑ i : ι, ‖((W i).orthogonalProjectionOnto (e.symm u) : V)‖ ^ 2 = ⟪e.symm u, u⟫_ℝ ∧
        ∀ w : ∀ i, W i, u = ∑ i : ι, (w i : V) → ⟪e.symm u, u⟫_ℝ ≤ ∑ i : ι, ‖(w i : V)‖ ^ 2 := by
  intro T
  have ha : IsCoercive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) := ⟨1, zero_lt_one, fun u ↦ by
    change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq]; linarith⟩
  have hstab := exactSchwarz_stableSplitting_to_fictitious W hC₀ hS
  have hsymV : ∀ u v : V, innerSL ℝ u v = innerSL ℝ v u := fun u v ↦ real_inner_comm v u
  have hsymD : ∀ u v : PiLp 2 (fun i : ι ↦ ↥(W i)), innerSL ℝ u v = innerSL ℝ v u :=
    fun u v ↦ real_inner_comm v u
  have hpsd : ∀ x : PiLp 2 (fun i : ι ↦ ↥(W i)), 0 ≤ innerSL ℝ x x := fun x ↦ by
    change 0 ≤ ⟪x, x⟫_ℝ; exact real_inner_self_nonneg
  have hA : ∀ u v : V, ⟪ContinuousLinearMap.id ℝ V u, v⟫_ℝ = innerSL ℝ u v := fun _ _ ↦ rfl
  have hB : ∀ u v : PiLp 2 (fun i : ι ↦ ↥(W i)),
      ⟪ContinuousLinearEquiv.refl ℝ _ u, v⟫_ℝ = innerSL ℝ u v := fun _ _ ↦ rfl
  let e : V ≃L[ℝ] V := InnerProductSpace.fictitiousSpaceEquiv
    (B := ContinuousLinearEquiv.refl ℝ (PiLp 2 fun i : ι ↦ ↥(W i))) (R := schwarzSumMap W)
    ha hsymV hsymD hpsd hA hB (by positivity : 0 < C₀⁻¹ ^ 2) hstab
  have he_eq : e.toContinuousLinearMap = T :=
    (InnerProductSpace.toContinuousLinearMap_fictitiousSpaceEquiv ha hsymV hsymD hpsd
      hA hB (by positivity : 0 < C₀⁻¹ ^ 2) hstab).trans (exactSchwarz_eq_fictitiousSpaceOp W).symm
  have hlo : ∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ := fun u ↦ by
    have h := InnerProductSpace.fictitiousSpaceOp_lower_bound
      (B := ContinuousLinearEquiv.refl ℝ (PiLp 2 fun i : ι ↦ ↥(W i))) (R := schwarzSumMap W)
      hsymV hsymD hpsd hA hB (by positivity : 0 ≤ C₀⁻¹ ^ 2) hstab u
    change C₀⁻¹ ^ 2 * ⟪u, u⟫_ℝ ≤ ⟪InnerProductSpace.fictitiousSpaceOp _ _ _ u, u⟫_ℝ at h
    rw [← exactSchwarz_eq_fictitiousSpaceOp, real_inner_self_eq_norm_sq] at h; exact h
  refine ⟨e, he_eq, hlo, fun u ↦ ?_⟩
  let v := e.symm u
  have hTv : T v = u := by
    have := e.apply_symm_apply u; rw [← ContinuousLinearEquiv.coe_coe, he_eq] at this; exact this
  have hsum : u = ∑ i : ι, ((W i).orthogonalProjectionOnto v : V) := by
    rw [← hTv, inexactAdditiveSchwarzOp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousLinearMap.id_apply, (W i).coe_orthogonalProjectionOnto_apply]
      exact (W i).starProjection_eq_self_iff.mpr ((W i).starProjection_apply_mem v)
  have hopt_val : ∑ i : ι, ‖((W i).orthogonalProjectionOnto v : V)‖ ^ 2 = ⟪v, u⟫_ℝ := by
    have h := exactSchwarz_inner_self W v; rw [hTv, real_inner_comm] at h; rw [h]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(W i).coe_orthogonalProjectionOnto_apply]
  refine ⟨hsum, hopt_val, fun w hw ↦ ?_⟩
  have hcross : ∑ i : ι, ⟪(w i : V), ((W i).orthogonalProjectionOnto v : V)⟫_ℝ = ⟪v, u⟫_ℝ := by
    calc ∑ i : ι, ⟪(w i : V), ((W i).orthogonalProjectionOnto v : V)⟫_ℝ
        = ∑ i : ι, ⟪(w i : V), v⟫_ℝ := Finset.sum_congr rfl fun i _ ↦ by
          rw [(W i).coe_orthogonalProjectionOnto_apply,
            ← (W i).inner_starProjection_left_eq_right,
            (W i).starProjection_eq_self_iff.mpr (w i).2]
      _ = ⟪∑ i : ι, (w i : V), v⟫_ℝ := (sum_inner _ _ _).symm
      _ = ⟪v, u⟫_ℝ := by rw [← hw, real_inner_comm]
  have hnn : 0 ≤ ∑ i : ι, ‖(w i : V) - ((W i).orthogonalProjectionOnto v : V)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : ι, ‖(w i : V) - ((W i).orthogonalProjectionOnto v : V)‖ ^ 2 =
      ∑ i : ι, ‖(w i : V)‖ ^ 2 - ⟪v, u⟫_ℝ := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcross, hopt_val]; ring
  linarith

/-- **Lions's Equivalence**: for `C₀ > 0`, a finite family of closed subspaces `W` admits a stable
splitting with constant `C₀` iff the exact additive Schwarz operator is `C₀⁻¹ ^ 2`-coercive. -/
theorem lions_stableSplitting_iff_coercive (W : ι → Submodule ℝ V) [∀ i, CompleteSpace ↥(W i)]
    {C₀ : ℝ} (hC₀ : 0 < C₀) :
    (∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) ↔
    (∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤
      ⟪inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V) u, u⟫_ℝ) := by
  let T := inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V)
  refine ⟨fun hS ↦ (lions_variational_identity W hC₀ hS).choose_spec.2.1, fun hcoerc u ↦ ?_⟩
  have hB : IsCoercive ((innerSL ℝ).comp T) :=
    ⟨C₀⁻¹ ^ 2, by positivity, fun x ↦ by
      change C₀⁻¹ ^ 2 * ‖x‖ * ‖x‖ ≤ ⟪T x, x⟫_ℝ
      linarith [hcoerc x, show C₀⁻¹ ^ 2 * ‖x‖ * ‖x‖ = C₀⁻¹ ^ 2 * ‖x‖ ^ 2 by ring]⟩
  let e : V ≃L[ℝ] V := hB.continuousLinearEquivOfBilin
  have he : ∀ x : V, e x = T x := fun x ↦ ext_inner_right ℝ fun y ↦ by
    rw [hB.continuousLinearEquivOfBilin_apply]; rfl
  let v := e.symm u
  have hTv : T v = u := by rw [← he v, e.apply_symm_apply]
  refine ⟨fun i ↦ (W i).orthogonalProjectionOnto v, ?_, ?_⟩
  · rw [← hTv, inexactAdditiveSchwarzOp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ContinuousLinearMap.id_apply, (W i).coe_orthogonalProjectionOnto_apply]
      exact (W i).starProjection_eq_self_iff.mpr ((W i).starProjection_apply_mem v)
  · have hsum_eq : ∑ i : ι, ‖((W i).orthogonalProjectionOnto v : V)‖ ^ 2 = ⟪T v, v⟫_ℝ := by
      rw [exactSchwarz_inner_self]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [(W i).coe_orthogonalProjectionOnto_apply]
    rw [hsum_eq]
    have hv_sq : C₀⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := hcoerc v
    have hnn : 0 ≤ ⟪T v, v⟫_ℝ := (mul_nonneg (by positivity) (sq_nonneg ‖v‖)).trans hv_sq
    have hC_pos : 0 < C₀ ^ 2 := sq_pos_of_pos hC₀
    have h1 : ⟪T v, v⟫_ℝ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 :=
      ((sq_le_sq₀ hnn (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr
        (by rw [hTv]; exact real_inner_le_norm u v)).trans_eq (mul_pow _ _ 2)
    have h2 : ‖v‖ ^ 2 ≤ C₀ ^ 2 * ⟪T v, v⟫_ℝ := by
      have := mul_le_mul_of_nonneg_left hv_sq hC_pos.le
      rw [inv_pow, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at this; exact this
    by_cases h0 : ⟪T v, v⟫_ℝ = 0
    · rw [h0]; positivity
    · exact le_of_mul_le_mul_right (by nlinarith [sq_nonneg ‖u‖]) (lt_of_le_of_ne hnn (Ne.symm h0))

private lemma exactSchwarz_spectral_of_cont [Nontrivial V] (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] {C₀ Λ : ℝ} (hC₀ : 0 < C₀) (hΛ : 0 ≤ Λ)
    (hS : ∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2)
    (hcont : ∀ uD : PiLp 2 fun i : ι ↦ ↥(W i),
      innerSL ℝ (schwarzSumMap W uD) (schwarzSumMap W uD) ≤ Λ * innerSL ℝ uD uD) :
    let T := inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V)
    IsSelfAdjoint T ∧
      (∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ Λ * ‖u‖ ^ 2) ∧
      (∀ {μ : ℝ} {u : V}, u ≠ 0 → T u = μ • u → μ ∈ Set.Icc (C₀⁻¹ ^ 2) Λ) ∧
      sSup ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) /
        sInf ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) ≤ C₀ ^ 2 * Λ := by
  intro T
  have ha : IsCoercive (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ) :=
    ⟨1, zero_lt_one, fun u ↦ by
      change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq]; linarith⟩
  have hstab := exactSchwarz_stableSplitting_to_fictitious W hC₀ hS
  have hpsd : ∀ x : PiLp 2 (fun i : ι ↦ ↥(W i)), 0 ≤ innerSL ℝ x x := fun x ↦ by
    change 0 ≤ ⟪x, x⟫_ℝ; exact real_inner_self_nonneg
  have hbd : ∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ Λ * ‖u‖ ^ 2 := fun u ↦ by
    have hs := InnerProductSpace.fictitiousSpaceOp_spectral_sandwich
      (A := ContinuousLinearMap.id ℝ V)
      (B := ContinuousLinearEquiv.refl ℝ (PiLp 2 fun i : ι ↦ ↥(W i)))
      (a := innerSL ℝ) (b := innerSL ℝ) (R := schwarzSumMap W)
      (fun u v ↦ real_inner_comm v u) (fun u v ↦ real_inner_comm v u) hpsd
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by positivity : 0 ≤ C₀⁻¹ ^ 2) hΛ hcont hstab u
    change C₀⁻¹ ^ 2 * ⟪u, u⟫_ℝ ≤ ⟪InnerProductSpace.fictitiousSpaceOp _ _ _ u, u⟫_ℝ ∧
      ⟪InnerProductSpace.fictitiousSpaceOp _ _ _ u, u⟫_ℝ ≤ Λ * ⟪u, u⟫_ℝ at hs
    rw [← exactSchwarz_eq_fictitiousSpaceOp, real_inner_self_eq_norm_sq] at hs; exact hs
  refine ⟨inexactAdditiveSchwarzOp_isSelfAdjoint W fun _ ↦
      show (ContinuousLinearMap.id ℝ V).adjoint = _ from ContinuousLinearMap.adjoint_id,
    hbd, fun {μ u} hu heig ↦ ?_, ?_⟩
  · dsimp only [T] at heig; rw [exactSchwarz_eq_fictitiousSpaceOp] at heig
    exact InnerProductSpace.fictitiousSpaceOp_eigenvalue_mem_Icc ha
      (fun u v ↦ real_inner_comm v u) (fun u v ↦ real_inner_comm v u) hpsd
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by positivity) hΛ hcont hstab hu heig
  · exact (sphere_rayleigh_ratio_le_of_bounds (by positivity : 0 < C₀⁻¹ ^ 2)
      (fun u ↦ (hbd u).1) (fun u ↦ (hbd u).2)).trans_eq (by field_simp [hC₀.ne'])

/-- **Lions Two-Sided Spectral Equivalence & Condition Number Bound (Strengthened Cauchy--Schwarz)**
via `fictitiousSpaceOp_spectral_sandwich` and `fictitiousSpaceOp_eigenvalue_mem_Icc`. -/
theorem additiveSchwarz_conditionNumber_bound [Nontrivial V] (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] {C₀ Λ : ℝ} {E : Matrix ι ι ℝ} (hC₀ : 0 < C₀) (hΛ : 0 ≤ Λ)
    (hS : ∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2)
    (hE_scs : ∀ i j, ∀ u ∈ W i, ∀ v ∈ W j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖)
    (hE_quad : ∀ x : ι → ℝ, ∑ i : ι, ∑ j : ι, E i j * x i * x j ≤ Λ * ∑ i : ι, x i ^ 2) :
    let T := inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V)
    IsSelfAdjoint T ∧
      (∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ Λ * ‖u‖ ^ 2) ∧
      (∀ {μ : ℝ} {u : V}, u ≠ 0 → T u = μ • u → μ ∈ Set.Icc (C₀⁻¹ ^ 2) Λ) ∧
      sSup ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) /
        sInf ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) ≤ C₀ ^ 2 * Λ :=
  exactSchwarz_spectral_of_cont W hC₀ hΛ hS (schwarzSumMap_norm_sq_le_of_scs W hE_scs hE_quad)

/-- **Exact Additive Schwarz Spectral Equivalence & Condition Number Bound (Coloring)**. -/
theorem additiveSchwarz_coloring_conditionNumber_bound [Nontrivial V] (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] {C₀ : ℝ} {n_c : ℕ} (hC₀ : 0 < C₀)
    (hS : ∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2)
    (color : ι → Fin n_c)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0) :
    let T := inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V)
    IsSelfAdjoint T ∧
      (∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ (n_c : ℝ) * ‖u‖ ^ 2) ∧
      (∀ {μ : ℝ} {u : V}, u ≠ 0 → T u = μ • u → μ ∈ Set.Icc (C₀⁻¹ ^ 2) (n_c : ℝ)) ∧
      sSup ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) /
        sInf ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) ≤ C₀ ^ 2 * (n_c : ℝ) :=
  exactSchwarz_spectral_of_cont W hC₀ (Nat.cast_nonneg n_c) hS
    (schwarzSumMap_norm_sq_le_of_coloring W color horth)

private lemma inexactAdditiveSchwarz_bounds_of_exact [Nontrivial V] (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] {B : ι → (V →L[ℝ] V)} {C₀ ω₀ ω₁ Λ : ℝ}
    (hC₀ : 0 < C₀) (hω₀ : 0 < ω₀) (hω₀₁ : ω₀ ≤ ω₁) (hB_sa : ∀ i : ι, IsSelfAdjoint (B i))
    (hB_spec : ∀ i, ∀ w ∈ W i, ω₀ * ‖w‖ ^ 2 ≤ ⟪B i w, w⟫_ℝ ∧ ⟪B i w, w⟫_ℝ ≤ ω₁ * ‖w‖ ^ 2)
    (hexact : ∀ u : V, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤
      ⟪inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V) u, u⟫_ℝ ∧
      ⟪inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ V) u, u⟫_ℝ ≤ Λ * ‖u‖ ^ 2) :
    let T := inexactAdditiveSchwarzOp W B
    IsSelfAdjoint T ∧
      (∀ u : V, (ω₀ * C₀⁻¹ ^ 2) * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ (ω₁ * Λ) * ‖u‖ ^ 2) ∧
      (∀ {μ : ℝ} {u : V}, u ≠ 0 → T u = μ • u → μ ∈ Set.Icc (ω₀ * C₀⁻¹ ^ 2) (ω₁ * Λ)) ∧
      sSup ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) /
        sInf ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) ≤ (ω₁ / ω₀) * C₀ ^ 2 * Λ := by
  intro T
  have hbd : ∀ u : V, (ω₀ * C₀⁻¹ ^ 2) * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ (ω₁ * Λ) * ‖u‖ ^ 2 :=
    fun u ↦ by
      dsimp only [T]; rw [inexactAdditiveSchwarzOp_inner_self]
      have h1 : ω₀ * ∑ i, ‖(W i).starProjection u‖ ^ 2 ≤
          ∑ i, ⟪B i ((W i).starProjection u), (W i).starProjection u⟫_ℝ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ (hB_spec i _ ((W i).starProjection_apply_mem u)).1
      have h2 : ∑ i, ⟪B i ((W i).starProjection u), (W i).starProjection u⟫_ℝ ≤
          ω₁ * ∑ i, ‖(W i).starProjection u‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ (hB_spec i _ ((W i).starProjection_apply_mem u)).2
      rw [← exactSchwarz_inner_self W u] at h1 h2
      exact ⟨by nlinarith [(hexact u).1], by nlinarith [(hexact u).2]⟩
  refine ⟨inexactAdditiveSchwarzOp_isSelfAdjoint W hB_sa, hbd, fun {μ u} hu heig ↦ ?_, ?_⟩
  · have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    obtain ⟨hlo, hhi⟩ := hbd u
    rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at hlo hhi
    exact ⟨le_of_mul_le_mul_right hlo hu2, le_of_mul_le_mul_right hhi hu2⟩
  · exact (sphere_rayleigh_ratio_le_of_bounds (by positivity : 0 < ω₀ * C₀⁻¹ ^ 2)
      (fun u ↦ (hbd u).1) (fun u ↦ (hbd u).2)).trans_eq (by field_simp [hω₀.ne', hC₀.ne'])

/-- **Inexact Additive Schwarz Spectral Equivalence & Condition Number Bound (SCS)**. -/
theorem inexactAdditiveSchwarz_conditionNumber_bound [Nontrivial V] (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] {B : ι → (V →L[ℝ] V)} {C₀ ω₀ ω₁ Λ : ℝ} {E : Matrix ι ι ℝ}
    (hC₀ : 0 < C₀) (hΛ : 0 ≤ Λ)
    (hS : ∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2)
    (hE_scs : ∀ i j, ∀ u ∈ W i, ∀ v ∈ W j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖)
    (hE_quad : ∀ x : ι → ℝ, ∑ i : ι, ∑ j : ι, E i j * x i * x j ≤ Λ * ∑ i : ι, x i ^ 2)
    (hω₀ : 0 < ω₀) (hω₀₁ : ω₀ ≤ ω₁) (hB_sa : ∀ i : ι, IsSelfAdjoint (B i))
    (hB_spec : ∀ i, ∀ w ∈ W i, ω₀ * ‖w‖ ^ 2 ≤ ⟪B i w, w⟫_ℝ ∧ ⟪B i w, w⟫_ℝ ≤ ω₁ * ‖w‖ ^ 2) :
    let T := inexactAdditiveSchwarzOp W B
    IsSelfAdjoint T ∧
      (∀ u : V, (ω₀ * C₀⁻¹ ^ 2) * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ (ω₁ * Λ) * ‖u‖ ^ 2) ∧
      (∀ {μ : ℝ} {u : V}, u ≠ 0 → T u = μ • u → μ ∈ Set.Icc (ω₀ * C₀⁻¹ ^ 2) (ω₁ * Λ)) ∧
      sSup ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) /
        sInf ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) ≤ (ω₁ / ω₀) * C₀ ^ 2 * Λ :=
  inexactAdditiveSchwarz_bounds_of_exact W hC₀ hω₀ hω₀₁ hB_sa hB_spec
    (additiveSchwarz_conditionNumber_bound W hC₀ hΛ hS hE_scs hE_quad).2.1

/-- **Inexact Additive Schwarz Spectral Equivalence & Condition Number Bound (Coloring)**. -/
theorem inexactAdditiveSchwarz_coloring_conditionNumber_bound [Nontrivial V] (W : ι → Submodule ℝ V)
    [∀ i, CompleteSpace ↥(W i)] {B : ι → (V →L[ℝ] V)} {C₀ ω₀ ω₁ : ℝ} {n_c : ℕ} (hC₀ : 0 < C₀)
    (hS : ∀ u : V, ∃ w : ∀ i, W i,
      u = ∑ i : ι, (w i : V) ∧ ∑ i : ι, ‖(w i : V)‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2)
    (color : ι → Fin n_c)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0)
    (hω₀ : 0 < ω₀) (hω₀₁ : ω₀ ≤ ω₁) (hB_sa : ∀ i : ι, IsSelfAdjoint (B i))
    (hB_spec : ∀ i, ∀ w ∈ W i, ω₀ * ‖w‖ ^ 2 ≤ ⟪B i w, w⟫_ℝ ∧ ⟪B i w, w⟫_ℝ ≤ ω₁ * ‖w‖ ^ 2) :
    let T := inexactAdditiveSchwarzOp W B
    IsSelfAdjoint T ∧
      (∀ u : V, (ω₀ * C₀⁻¹ ^ 2) * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧
        ⟪T u, u⟫_ℝ ≤ (ω₁ * (n_c : ℝ)) * ‖u‖ ^ 2) ∧
      (∀ {μ : ℝ} {u : V}, u ≠ 0 → T u = μ • u → μ ∈ Set.Icc (ω₀ * C₀⁻¹ ^ 2) (ω₁ * (n_c : ℝ))) ∧
      sSup ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) /
        sInf ((fun u : V ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : V) 1) ≤
          (ω₁ / ω₀) * C₀ ^ 2 * (n_c : ℝ) :=
  inexactAdditiveSchwarz_bounds_of_exact W hC₀ hω₀ hω₀₁ hB_sa hB_spec
    (additiveSchwarz_coloring_conditionNumber_bound W hC₀ hS color horth).2.1
end SchwarzSpectralTheory

/-! ### Section 3: Hilbert-Space Tikhonov Regularization & Morozov's Discrepancy Principle -/
section TikhonovMorozov
variable {𝕜 : Type*} [RCLike 𝕜] {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
/-- **Optimal A Priori `O(√δ)` Convergence Rate** for `ContinuousLinearMap.tikhonovOp` under a
first-order source condition `x_exact = T.adjoint w` with parameter choice `α = δ`. -/
theorem tikhonovOp_apriori_sqrtRate (T : H₁ →L[𝕜] H₂) {yδ : H₂} {x_exact : H₁} {w : H₂} {δ : ℝ}
    (hδ : 0 < δ) (hnoise : ‖yδ - T x_exact‖ ≤ δ) (hsrc : x_exact = T.adjoint w) :
    ‖T.tikhonovOp hδ yδ - x_exact‖ ≤ ((1 + ‖w‖) / 2) * Real.sqrt δ := by
  have hstab : ‖T.tikhonovOp hδ yδ - T.tikhonovOp hδ (T x_exact)‖ ≤ δ / (2 * Real.sqrt δ) := by
    rw [← map_sub]
    exact (T.norm_tikhonovOp_apply_le hδ (yδ - T x_exact)).trans
      ((mul_le_mul_of_nonneg_left hnoise (by positivity)).trans_eq (by rw [div_eq_inv_mul]))
  have hbias : ‖T.tikhonovOp hδ (T x_exact) - x_exact‖ ≤ (Real.sqrt δ / 2) * ‖w‖ := by
    rw [norm_sub_rev]
    exact T.norm_sub_tikhonovOp_apply_le_of_mem_range_adjoint hδ hsrc
  have htri := (norm_sub_le_norm_sub_add_norm_sub (T.tikhonovOp hδ yδ)
    (T.tikhonovOp hδ (T x_exact)) x_exact).trans (add_le_add hstab hbias)
  have hsq : δ / (2 * Real.sqrt δ) = Real.sqrt δ / 2 := by
    have hs : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
    field_simp [hs.ne']; exact (Real.sq_sqrt hδ.le).symm
  linarith

/-- **Optimal Higher-Source `O(δ^(2/3))` Convergence Rate** for `ContinuousLinearMap.tikhonovOp`
under `x_exact = T.adjoint (T v)` with parameter choice `α = δ^(2/3)`. -/
theorem tikhonovOp_higherSource_rate (T : H₁ →L[𝕜] H₂) {yδ : H₂} {x_exact v : H₁} {δ : ℝ}
    (hδ : 0 < δ) (hnoise : ‖yδ - T x_exact‖ ≤ δ) (hsrc : x_exact = T.adjoint (T v)) :
    ‖T.tikhonovOp (Real.rpow_pos_of_pos hδ ((2 : ℝ) / 3)) yδ - x_exact‖ ≤
      (‖v‖ + 1 / 2) * δ ^ ((2 : ℝ) / 3) := by
  let α : ℝ := δ ^ ((2 : ℝ) / 3); have hα : 0 < α := Real.rpow_pos_of_pos hδ ((2 : ℝ) / 3)
  have hstab : ‖T.tikhonovOp hα yδ - T.tikhonovOp hα (T x_exact)‖ ≤ δ / (2 * Real.sqrt α) := by
    rw [← map_sub]
    exact (T.norm_tikhonovOp_apply_le hα (yδ - T x_exact)).trans
      ((mul_le_mul_of_nonneg_left hnoise (by positivity)).trans_eq (by rw [div_eq_inv_mul]))
  have hbias : ‖T.tikhonovOp hα (T x_exact) - x_exact‖ ≤ α * ‖v‖ := by
    rw [norm_sub_rev]
    exact T.norm_sub_tikhonovOp_apply_le_of_mem_range_gram hα hsrc
  have htri := (norm_sub_le_norm_sub_add_norm_sub (T.tikhonovOp hα yδ)
    (T.tikhonovOp hα (T x_exact)) x_exact).trans (add_le_add hstab hbias)
  have hsqrt : Real.sqrt α = δ ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hδ.le]; norm_num
  have hmul : δ ^ ((1 : ℝ) / 3) * δ ^ ((2 : ℝ) / 3) = δ := by rw [← Real.rpow_add hδ]; norm_num
  exact htri.trans_eq (by
    rw [hsqrt]; dsimp only [α]; field_simp [(Real.rpow_pos_of_pos hδ _).ne']; linarith)

/-- The Morozov discrepancy (residual norm) function `φ(α) = ‖T (T.tikhonovOp hα yδ) - yδ‖` over
general `[RCLike 𝕜]`. -/
noncomputable def morozovResidual (T : H₁ →L[𝕜] H₂) (yδ : H₂) {α : ℝ} (hα : 0 < α) : ℝ :=
  ‖T (T.tikhonovOp hα yδ) - yδ‖

/-- Definitional unfolding of `morozovResidual`. -/
theorem morozovResidual_def (T : H₁ →L[𝕜] H₂) (yδ : H₂) {α : ℝ} (hα : 0 < α) :
    morozovResidual T yδ hα = ‖T (T.tikhonovOp hα yδ) - yδ‖ := by rw [morozovResidual]

/-- Nonnegativity of `morozovResidual`. -/
theorem morozovResidual_nonneg (T : H₁ →L[𝕜] H₂) (yδ : H₂) {α : ℝ} (hα : 0 < α) :
    0 ≤ morozovResidual T yδ hα := norm_nonneg _

/-- Resolvent Lipschitz bound for the Morozov residual on `(0, ∞)` over `[RCLike 𝕜]`. -/
theorem morozovResidual_lipschitz_bound (T : H₁ →L[𝕜] H₂) (yδ : H₂) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) : |morozovResidual T yδ hα - morozovResidual T yδ hβ| ≤
      (‖T‖ * ‖yδ‖ / (2 * α * Real.sqrt β)) * |α - β| := by
  let xα := T.tikhonovOp hα yδ; let xβ := T.tikhonovOp hβ yδ
  have hres : T.tikhonovNormalOp α (xα - xβ) = ((β - α : ℝ) : 𝕜) • xβ := by
    rw [map_sub, T.tikhonovNormalOp_tikhonovOp hα yδ, ← T.tikhonovNormalOp_tikhonovOp hβ yδ,
      T.tikhonovNormalOp_apply β xβ, T.tikhonovNormalOp_apply α xβ, RCLike.ofReal_sub, sub_smul]
    abel
  have hdiff_bd : ‖xα - xβ‖ ≤ (|α - β| / α) * ‖xβ‖ := by
    by_cases h0 : ‖xα - xβ‖ = 0
    · rw [h0]; positivity
    have hle : α * ‖xα - xβ‖ ^ 2 ≤ (β - α) * RCLike.re ⟪xβ, xα - xβ⟫_𝕜 := by
      have h1 := T.mul_norm_sq_le_re_inner_tikhonovNormalOp_self α (xα - xβ)
      rw [hres, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul] at h1
      exact h1
    have hba : (β - α) * RCLike.re ⟪xβ, xα - xβ⟫_𝕜 ≤ |α - β| * (‖xβ‖ * ‖xα - xβ‖) := by
      have hre : |RCLike.re ⟪xβ, xα - xβ⟫_𝕜| ≤ ‖xβ‖ * ‖xα - xβ‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm xβ (xα - xβ))
      calc (β - α) * RCLike.re ⟪xβ, xα - xβ⟫_𝕜
          ≤ |(β - α) * RCLike.re ⟪xβ, xα - xβ⟫_𝕜| := le_abs_self _
        _ = |α - β| * |RCLike.re ⟪xβ, xα - xβ⟫_𝕜| := by rw [abs_mul, abs_sub_comm]
        _ ≤ |α - β| * (‖xβ‖ * ‖xα - xβ‖) := mul_le_mul_of_nonneg_left hre (abs_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hxβ : ‖xβ‖ ≤ ‖yδ‖ / (2 * Real.sqrt β) :=
    (T.norm_tikhonovOp_apply_le hβ yδ).trans_eq (by rw [← div_eq_inv_mul])
  rw [morozovResidual_def, morozovResidual_def]
  exact ((abs_norm_sub_norm_le _ _).trans
    (by rw [sub_sub_sub_cancel_right, ← map_sub]; exact T.le_opNorm _)).trans
    ((mul_le_mul_of_nonneg_left (hdiff_bd.trans (mul_le_mul_of_nonneg_left hxβ
      (div_nonneg (abs_nonneg _) hα.le))) (norm_nonneg T)).trans_eq (by ring))

/-- **Monotonicity of the Morozov Discrepancy Function**: `α ↦ ‖T (T.tikhonovOp hα yδ) - yδ‖` is
nondecreasing on `(0, ∞)`. -/
theorem morozovResidual_mono (T : H₁ →L[𝕜] H₂) (yδ : H₂) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hle : α ≤ β) : morozovResidual T yδ hα ≤ morozovResidual T yδ hβ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_refl _
  let xα := T.tikhonovOp hα yδ; let xβ := T.tikhonovOp hβ yδ
  have h1 := T.tikhonovQuadObjective_tikhonovOp_le hα yδ xβ
  have h2 := T.tikhonovQuadObjective_tikhonovOp_le hβ yδ xα
  simp only [ContinuousLinearMap.tikhonovQuadObjective_def] at h1 h2
  have hnorm : ‖xβ‖ ^ 2 ≤ ‖xα‖ ^ 2 := le_of_not_gt fun hneg ↦ by
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hlt) (sub_neg.mpr hneg)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [mul_le_mul_of_nonneg_left hnorm hα.le])

/-- Small-`α` upper bound on the Morozov discrepancy. -/
theorem morozovResidual_sq_le_small (T : H₁ →L[𝕜] H₂) {yδ : H₂} {x_exact : H₁} {α δ : ℝ}
    (hα : 0 < α) (hnoise : ‖yδ - T x_exact‖ ≤ δ) :
    morozovResidual T yδ hα ^ 2 ≤ δ ^ 2 + α * ‖x_exact‖ ^ 2 := by
  have hmin := T.tikhonovQuadObjective_tikhonovOp_le hα yδ x_exact
  simp only [ContinuousLinearMap.tikhonovQuadObjective_def] at hmin
  have hnsq : ‖T x_exact - yδ‖ ^ 2 ≤ δ ^ 2 := norm_sub_rev (T x_exact) yδ ▸
    (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnoise)).mpr hnoise
  rw [morozovResidual_def]; linarith [mul_nonneg hα.le (sq_nonneg ‖T.tikhonovOp hα yδ‖)]

/-- Large-`α` lower bound on the Morozov discrepancy. -/
theorem morozovResidual_ge_large (T : H₁ →L[𝕜] H₂) (yδ : H₂) {α : ℝ} (hα : 0 < α) :
    ‖yδ‖ - ‖T‖ * ‖yδ‖ / (2 * Real.sqrt α) ≤ morozovResidual T yδ hα := by
  have hx : ‖T.tikhonovOp hα yδ‖ ≤ ‖yδ‖ / (2 * Real.sqrt α) :=
    (T.norm_tikhonovOp_apply_le hα yδ).trans_eq (by rw [← div_eq_inv_mul])
  have hTx : ‖T (T.tikhonovOp hα yδ)‖ ≤ ‖T‖ * ‖yδ‖ / (2 * Real.sqrt α) :=
    (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg T)).trans_eq (by ring))
  have htri := norm_add_le (T (T.tikhonovOp hα yδ)) (yδ - T (T.tikhonovOp hα yδ))
  rw [add_sub_cancel, norm_sub_rev] at htri; rw [morozovResidual_def]; linarith

/-- **Existence of a Morozov Discrepancy Parameter** over general `[RCLike 𝕜]`. -/
theorem exists_morozov_parameter (T : H₁ →L[𝕜] H₂) {yδ : H₂} {x_exact : H₁} {δ τ : ℝ}
    (hδ : 0 < δ) (hτ : 1 < τ) (hnoise : ‖yδ - T x_exact‖ ≤ δ) (hdisc : τ * δ < ‖yδ‖) :
    ∃ (α : ℝ) (hα : 0 < α), morozovResidual T yδ hα = τ * δ := by
  have hτ2 : 0 < τ ^ 2 - 1 := by rw [show τ ^ 2 - 1 = (τ - 1) * (τ + 1) by ring]; positivity
  let α_lo := (τ ^ 2 - 1) * δ ^ 2 / (‖x_exact‖ ^ 2 + 1); have hα_lo : 0 < α_lo := by positivity
  let g := ‖yδ‖ - τ * δ; have hg : 0 < g := sub_pos.mpr hdisc
  let α_hi := max α_lo ((‖T‖ * ‖yδ‖ / (2 * g)) ^ 2 + 1)
  have hα_le : α_lo ≤ α_hi := le_max_left _ _; have hα_hi : 0 < α_hi := hα_lo.trans_le hα_le
  let f : ℝ → ℝ := fun a ↦ if ha : 0 < a then morozovResidual T yδ ha else 0
  have hf_cont : ContinuousOn f (Set.Icc α_lo α_hi) := by
    rw [Metric.continuousOn_iff]; intro a ha ε hε
    let L := ‖T‖ * ‖yδ‖ / (2 * α_lo * Real.sqrt α_lo)
    refine ⟨ε / (L + 1), by positivity, fun b hb hdist ↦ ?_⟩
    have ha_p := hα_lo.trans_le ha.1; have hb_p := hα_lo.trans_le hb.1
    rw [Real.dist_eq] at hdist ⊢; simp only [f, ha_p, hb_p, ↓reduceDIte]
    have hc := div_le_div_of_nonneg_left (show 0 ≤ ‖T‖ * ‖yδ‖ by positivity) (by positivity)
      (mul_le_mul (by linarith [hb.1]) (Real.sqrt_le_sqrt ha.1) (Real.sqrt_nonneg _)
        (mul_nonneg zero_le_two hb_p.le) : 2 * α_lo * Real.sqrt α_lo ≤ 2 * b * Real.sqrt a)
    nlinarith [morozovResidual_lipschitz_bound T yδ hb_p ha_p, abs_nonneg (b - a),
      (lt_div_iff₀' (by positivity : 0 < L + 1)).1 hdist]
  have hf_lo : f α_lo ≤ τ * δ := by
    have hfrac : α_lo * ‖x_exact‖ ^ 2 ≤ (τ ^ 2 - 1) * δ ^ 2 := by
      dsimp only [α_lo]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖x_exact‖]
    simpa only [f, hα_lo, ↓reduceDIte] using (sq_le_sq₀ (morozovResidual_nonneg T yδ hα_lo)
      (mul_nonneg (by linarith) hδ.le)).1 (by
        rw [show (τ * δ) ^ 2 = δ ^ 2 + (τ ^ 2 - 1) * δ ^ 2 by ring]
        linarith [morozovResidual_sq_le_small T hα_lo hnoise])
  have hf_hi : τ * δ ≤ f α_hi := by
    have hsqrt : ‖T‖ * ‖yδ‖ ≤ Real.sqrt α_hi * (2 * g) := (div_le_iff₀ (by positivity)).1 <|
      Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right zero_le_one).trans (le_max_right α_lo _))
    have hquot : ‖T‖ * ‖yδ‖ / (2 * Real.sqrt α_hi) ≤ g :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    simpa only [f, hα_hi, ↓reduceDIte] using show τ * δ ≤ morozovResidual T yδ hα_hi by
      dsimp only [g] at hquot; linarith [morozovResidual_ge_large T yδ hα_hi]
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc hα_le hf_cont ⟨hf_lo, hf_hi⟩
  exact ⟨α, lt_of_lt_of_le hα_lo hα_mem.1,
    by simpa only [f, lt_of_lt_of_le hα_lo hα_mem.1, ↓reduceDIte] using hα_eq⟩

/-- **Morozov Discrepancy `O(√δ)` A Posteriori Convergence Rate** over general `[RCLike 𝕜]`. -/
theorem morozov_error_sqrtRate (T : H₁ →L[𝕜] H₂) {yδ : H₂} {x_exact : H₁} {w : H₂}
    {α δ τ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hτ : 1 < τ)
    (hnoise : ‖yδ - T x_exact‖ ≤ δ) (hsrc : x_exact = T.adjoint w)
    (hmor : morozovResidual T yδ hα = τ * δ) :
    ‖T.tikhonovOp hα yδ - x_exact‖ ≤ Real.sqrt (2 * (1 + τ) * ‖w‖) * Real.sqrt δ := by
  let xα := T.tikhonovOp hα yδ
  have hmin := T.tikhonovQuadObjective_tikhonovOp_le hα yδ x_exact
  simp only [ContinuousLinearMap.tikhonovQuadObjective_def] at hmin
  have hres := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ((show ‖T x_exact - yδ‖ ≤ δ by
    rwa [norm_sub_rev]).trans (by rw [← morozovResidual_def T yδ hα, hmor]; nlinarith))
  have hnorm_le : ‖xα‖ ^ 2 ≤ ‖x_exact‖ ^ 2 := le_of_mul_le_mul_left (by linarith) hα
  have hdiff_T : ‖T (x_exact - xα)‖ ≤ (1 + τ) * δ := by
    rw [show T (x_exact - xα) = (T x_exact - yδ) + (yδ - T xα) by rw [map_sub]; abel]
    exact (norm_add_le _ _).trans (by
      rw [norm_sub_rev (T x_exact), norm_sub_rev yδ (T xα)]; dsimp only [xα]
      rw [← morozovResidual_def T yδ hα, hmor]; linarith)
  have hid : ‖xα - x_exact‖ ^ 2 ≤ 2 * RCLike.re ⟪x_exact - xα, x_exact⟫_𝕜 := by
    rw [norm_sub_sq (𝕜 := 𝕜) xα x_exact, inner_sub_left, map_sub, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re]
    linarith
  have hw : RCLike.re ⟪x_exact - xα, x_exact⟫_𝕜 ≤ ‖T (x_exact - xα)‖ * ‖w‖ := by
    rw [hsrc, ContinuousLinearMap.adjoint_inner_right]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity) δ]
  exact Real.sqrt_le_sqrt
    (by nlinarith [hid, hw, mul_le_mul_of_nonneg_right hdiff_T (norm_nonneg w)])

/-- **Combined Hilbert-Space Tikhonov Regularization & Morozov Discrepancy Theorem** over
general `[RCLike 𝕜]` (unique global minimizer for every `α > 0`, existence of a Morozov parameter
`α_* > 0`, and `O(√δ)` convergence rate for every Morozov parameter). -/
theorem tikhonovRegularizer_unique_morozovRate (T : H₁ →L[𝕜] H₂) {yδ : H₂} {x_exact : H₁}
    {w : H₂} {δ τ : ℝ} (hδ : 0 < δ) (hτ : 1 < τ) (hnoise : ‖yδ - T x_exact‖ ≤ δ)
    (hdisc : τ * δ < ‖yδ‖) (hsrc : x_exact = T.adjoint w) :
    (∀ (α : ℝ) (hα : 0 < α),
      IsMinOn (T.tikhonovQuadObjective α yδ) Set.univ (T.tikhonovOp hα yδ) ∧
      ∀ x : H₁, IsMinOn (T.tikhonovQuadObjective α yδ) Set.univ x → x = T.tikhonovOp hα yδ) ∧
    (∃ (α : ℝ) (hα : 0 < α), morozovResidual T yδ hα = τ * δ) ∧
    (∀ (α : ℝ) (hα : 0 < α), morozovResidual T yδ hα = τ * δ →
      ‖T.tikhonovOp hα yδ - x_exact‖ ≤ Real.sqrt (2 * (1 + τ) * ‖w‖) * Real.sqrt δ) :=
  ⟨fun _ h ↦ ⟨T.isMinOn_tikhonovQuadObjective h yδ, fun _ hm ↦ T.eq_tikhonovOp_of_isMinOn h yδ hm⟩,
    exists_morozov_parameter T hδ hτ hnoise hdisc,
    fun _ h hmor ↦ morozov_error_sqrtRate T h hδ hτ hnoise hsrc hmor⟩
end TikhonovMorozov

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/
section Witnesses
private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private noncomputable def diagOpFin2 (d₀ d₁ : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap
  { toFun := fun x ↦ WithLp.toLp 2 ![d₀ * x 0, d₁ * x 1]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma diagOpFin2_isSelfAdjoint (d₀ d₁ : ℝ) : IsSelfAdjoint (diagOpFin2 d₀ d₁) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    rw [ContinuousLinearMap.coe_coe, inner_fin2, inner_fin2]
    change (d₀ * x 0) * y 0 + (d₁ * x 1) * y 1 = x 0 * (d₀ * y 0) + x 1 * (d₁ * y 1); ring

private noncomputable def embedFin1ToFin2 : EuclideanSpace ℝ (Fin 1) →L[ℝ]
    EuclideanSpace ℝ (Fin 2) := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ WithLp.toLp 2 ![v 0, 0]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private noncomputable def embedCastSucc (ℓ : ℕ) : EuclideanSpace ℝ (Fin (ℓ + 2)) →L[ℝ]
    EuclideanSpace ℝ (Fin (ℓ + 3)) := LinearMap.toContinuousLinearMap
  { toFun := fun v ↦ WithLp.toLp 2 (Fin.snoc v 0)
    map_add' := fun _ _ ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i
    map_smul' := fun _ _ ↦ by ext i; refine Fin.lastCases (by simp) (fun _ ↦ by simp) i }

private lemma inner_embedCastSucc (ℓ : ℕ) (v w : EuclideanSpace ℝ (Fin (ℓ + 2))) :
    ⟪embedCastSucc ℓ v, embedCastSucc ℓ w⟫_ℝ = ⟪v, w⟫_ℝ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, embedCastSucc, dotProduct, Fin.sum_univ_castSucc]

private lemma span_ne_bot_of_ne_zero {e : EuclideanSpace ℝ (Fin 2)} (he : e ≠ 0) :
    Submodule.span ℝ {e} ≠ ⊥ := fun h0 ↦ he <| by
  have h : e ∈ (⊥ : Submodule ℝ _) := h0 ▸ Submodule.subset_span (Set.mem_singleton e)
  simpa using h

/-- Concrete non-vacuity witness for `mccormickRuge_twoGrid_energyContraction` inhabiting all
hypotheses (including smoothing dissipation and non-degeneracy). -/
theorem exists_mccormickRuge_twoGrid_witness :
    ∃ (TG : TwoGridOperator (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)))
      (M Minv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (K : ℝ),
      TG.prolongation ≠ 0 ∧ TG.postSmoother ≠ 0 ∧ 1 < K ∧
      TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp ∧
      M ∘L Minv = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧ IsSelfAdjoint M ∧
      (∀ x, 0 ≤ ⟪M x, x⟫_ℝ) ∧
      (∀ v, TG.energyNormSq (TG.postSmoother v) ≤
        TG.energyNormSq v - ⟪Minv (TG.fineOp v), TG.fineOp v⟫_ℝ) ∧
      HasWeakApproximationProperty TG M K ∧ 0 < 1 - 1 / K ∧ 1 - 1 / K < 1 ∧
      ∀ (ν : ℕ), 1 ≤ ν → ∀ u,
        TG.energyNorm (twoGridErrorOperator TG ν u) ≤ (1 - 1 / K) * TG.energyNorm u := by
  let A := diagOpFin2 1 4; have hA_sa := diagOpFin2_isSelfAdjoint 1 4
  let S := richardsonSmoother A (1 / 8 : ℝ)
  let TG : TwoGridOperator (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1)) :=
    ⟨A, embedFin1ToFin2, S, S, hA_sa, ⟨1, zero_lt_one, fun x ↦ by
      rw [one_mul, norm_sq_fin2, inner_fin2]; change x 0 ^ 2 + x 1 ^ 2 ≤
        (1 * x 0) * x 0 + (4 * x 1) * x 1; linarith [sq_nonneg (x 1)]⟩,
    ⟨1, zero_lt_one, fun v ↦ le_of_eq <| by rw [one_mul, ← sq_eq_sq₀ (norm_nonneg _)
      (norm_nonneg _), norm_sq_fin2, EuclideanSpace.norm_sq_eq]; simp [embedFin1ToFin2]⟩⟩
  have hP_ne : TG.prolongation ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun f : _ →L[ℝ] _ ↦ (f (WithLp.toLp 2 ![1])) 0) h0
    simp [TG, embedFin1ToFin2] at h
  have hS_ne : TG.postSmoother ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun f : _ →L[ℝ] _ ↦ (f (WithLp.toLp 2 ![1, 0])) 0) h0
    simp [TG, S, richardsonSmoother_def, A, diagOpFin2] at h; norm_num at h
  have hA_norm : ‖A‖ ≤ 4 := ContinuousLinearMap.opNorm_le_bound A (by norm_num) fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [norm_sq_fin2, mul_pow, norm_sq_fin2]; simp [A, diagOpFin2]; linarith [sq_nonneg (x 0)]
  have hadj : TG.fineOp ∘L TG.postSmoother = TG.preSmoother.adjoint ∘L TG.fineOp := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (richardsonSmoother_isSelfAdjoint hA_sa
      (1 / 8 : ℝ)).star_eq]; ext x i; simp [TG, S, richardsonSmoother_def]; rfl
  let M := (16 / 3 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let Minv := (3 / 16 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hM_right : M ∘L Minv = ContinuousLinearMap.id ℝ _ := by ext x i; simp [M, Minv]; ring
  have hM_sa : IsSelfAdjoint M := by change M.adjoint = M; simp [M, ContinuousLinearMap.adjoint_id]
  have hM_pos : ∀ x, 0 ≤ ⟪M x, x⟫_ℝ := fun x ↦ by simp [M, real_inner_smul_left]
  have hsmooth : ∀ v, TG.energyNormSq (TG.postSmoother v) ≤
      TG.energyNormSq v - ⟪Minv (TG.fineOp v), TG.fineOp v⟫_ℝ := fun v ↦ by
    rw [TG.energyNormSq_def, TG.energyNormSq_def, TG.energyInner_def, TG.energyInner_def]
    simp only [Minv, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; change ⟪A (S v), S v⟫_ℝ ≤ ⟪A v, v⟫_ℝ - _
    linarith [richardsonSmoother_energy_dissipation hA_sa (1 / 8 : ℝ) v, mul_le_mul_of_nonneg_right
      (by linarith : (3 / 16 : ℝ) ≤ 1 / 8 * (2 - 1 / 8 * ‖A‖)) (sq_nonneg ‖A v‖)]
  have hwap : HasWeakApproximationProperty TG M (4 / 3 : ℝ) := by
    rw [hasWeakApproximationProperty_iff]; refine ⟨by norm_num, fun v ↦ ⟨WithLp.toLp 2 ![v 0], ?_⟩⟩
    simp only [M, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_sq_fin2, TG.energyNormSq_def, TG.energyInner_def]
    have hv : (v - embedFin1ToFin2 (WithLp.toLp 2 ![v 0])) 0 = 0 ∧
        (v - embedFin1ToFin2 (WithLp.toLp 2 ![v 0])) 1 = v 1 := by simp [embedFin1ToFin2]
    change (16 / 3 : ℝ) * (_ ^ 2 + _ ^ 2) ≤ (4 / 3 : ℝ) * ⟪A v, v⟫_ℝ; rw [hv.1, hv.2, inner_fin2]
    change _ ≤ (4 / 3 : ℝ) * ((1 * v 0) * v 0 + (4 * v 1) * v 1); linarith [sq_nonneg (v 0)]
  exact ⟨TG, M, Minv, 4 / 3, hP_ne, hS_ne, by norm_num, hadj, hM_right, hM_sa, hM_pos, hsmooth,
    hwap, by norm_num, by norm_num, fun ν hν u ↦ (mccormickRuge_twoGrid_energyContraction TG
      (by norm_num) hadj hM_right hM_sa hM_pos hsmooth hwap hν).2.2 u⟩

/-- Concrete non-vacuity witness for `vCycle_uniform_energyContraction` inhabiting all hypotheses
(including energy-adjointness, V-cycle dissipation, and non-degeneracy). -/
theorem exists_vCycle_uniform_witness :
    ∃ (H : MultigridHierarchy (fun ℓ : ℕ ↦ EuclideanSpace ℝ (Fin (ℓ + 2)))) (C_V : ℝ),
      0 < C_V ∧
      (∀ ℓ, (H.level ℓ).prolongation ≠ 0 ∧ (H.level ℓ).preSmoother ≠ 0) ∧
      (∀ ℓ, (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother =
        (H.level ℓ).preSmoother.adjoint ∘L (H.level ℓ).fineOp) ∧
      (∀ ℓ u, (H.level ℓ).energyNormSq ((H.level ℓ).coarseGridCorrection
          ((H.level ℓ).preSmoother u)) ≤
        C_V * ((H.level ℓ).energyNormSq u - (H.level ℓ).energyNormSq ((H.level ℓ).preSmoother u))) ∧
      0 < 1 - 1 / (1 + C_V) ∧ 1 - 1 / (1 + C_V) < 1 ∧
      ∀ (ℓ : ℕ) (u : EuclideanSpace ℝ (Fin (ℓ + 2))),
        H.levelEnergyNorm ℓ (H.cycleErrorOp 1 1 1 ℓ u) ≤
          (1 - 1 / (1 + C_V)) * H.levelEnergyNorm ℓ u := by
  let lvl : ∀ ℓ : ℕ, TwoGridOperator (EuclideanSpace ℝ (Fin (ℓ + 3)))
      (EuclideanSpace ℝ (Fin (ℓ + 2))) := fun ℓ ↦
    ⟨.id ℝ _, embedCastSucc ℓ, (1 / 2 : ℝ) • .id ℝ _, (1 / 2 : ℝ) • .id ℝ _,
      show (ContinuousLinearMap.id ℝ _).adjoint = _ from ContinuousLinearMap.adjoint_id,
      ⟨1, zero_lt_one, fun _ ↦ by simp⟩, ⟨1, zero_lt_one, fun v ↦ le_of_eq <| by
        rw [one_mul, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
          ← real_inner_self_eq_norm_sq, inner_embedCastSucc]⟩⟩
  let H : MultigridHierarchy (fun ℓ : ℕ ↦ EuclideanSpace ℝ (Fin (ℓ + 2))) :=
    ⟨lvl, fun ℓ ↦ ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ by
      rw [TwoGridOperator.coarseOp_def, TwoGridOperator.restriction_def]
      simp only [lvl, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.adjoint_inner_left]; exact inner_embedCastSucc (ℓ + 1) v w⟩
  have hne : ∀ ℓ, (H.level ℓ).prolongation ≠ 0 ∧ (H.level ℓ).preSmoother ≠ 0 := fun ℓ ↦
    ⟨fun h0 ↦ by
      have h := congr_arg (fun f : _ →L[ℝ] _ ↦ (f (EuclideanSpace.single 0 1)) 0) h0
      simp [H, lvl, embedCastSucc] at h,
    fun h0 ↦ by
      have h := congr_arg (fun f : _ →L[ℝ] _ ↦ (f (EuclideanSpace.single 0 1)) 0) h0
      simp [H, lvl] at h⟩
  have hadj : ∀ ℓ : ℕ, (H.level ℓ).fineOp ∘L (H.level ℓ).postSmoother =
      (H.level ℓ).preSmoother.adjoint ∘L (H.level ℓ).fineOp := fun ℓ ↦ by
    ext x; simp [H, lvl, ContinuousLinearMap.adjoint_id]
  have hdiss : ∀ ℓ u, (H.level ℓ).energyNormSq ((H.level ℓ).coarseGridCorrection
        ((H.level ℓ).preSmoother u)) ≤
      (1 / 3 : ℝ) * ((H.level ℓ).energyNormSq u -
        (H.level ℓ).energyNormSq ((H.level ℓ).preSmoother u)) := fun ℓ u ↦ by
    have hS : (H.level ℓ).energyNormSq ((H.level ℓ).preSmoother u) =
        (1 / 4 : ℝ) * (H.level ℓ).energyNormSq u :=
      ((H.level ℓ).energyNormSq_smul (1 / 2 : ℝ) u).trans (by norm_num)
    linarith [(H.level ℓ).coarseGridCorrection_energy_pythagorean ((H.level ℓ).preSmoother u),
      (H.level ℓ).energyNormSq_nonneg ((H.level ℓ).coarseProjection ((H.level ℓ).preSmoother u))]
  exact ⟨H, 1 / 3, by norm_num, hne, hadj, hdiss, by norm_num, by norm_num,
    (vCycle_uniform_energyContraction H (by norm_num) hadj hdiss).2.2⟩

/-- Concrete non-vacuity witness for Lions's exact additive Schwarz bound on two non-orthogonal
proper subspaces of `ℝ²`. -/
theorem exists_additiveSchwarz_witness :
    ∃ (W : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (C₀ Λ : ℝ)
      (E : Matrix (Fin 2) (Fin 2) ℝ),
      0 < C₀ ∧ 0 < Λ ∧ W 0 ≠ ⊥ ∧ W 0 ≠ ⊤ ∧ W 1 ≠ ⊥ ∧ W 1 ≠ ⊤ ∧
      (∃ u ∈ W 0, ∃ v ∈ W 1, ⟪u, v⟫_ℝ ≠ 0) ∧
      (∀ u, ∃ w : ∀ i, W i, u = ∑ i, (w i : EuclideanSpace ℝ (Fin 2)) ∧
        ∑ i, ‖(w i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ i j, ∀ u ∈ W i, ∀ v ∈ W j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖) ∧
      (∀ x : Fin 2 → ℝ, ∑ i, ∑ j, E i j * x i * x j ≤ Λ * ∑ i, x i ^ 2) ∧
      let T := inexactAdditiveSchwarzOp W (fun _ ↦ ContinuousLinearMap.id ℝ _)
      IsSelfAdjoint T ∧
      (∀ u, C₀⁻¹ ^ 2 * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ Λ * ‖u‖ ^ 2) ∧
      sSup ((fun u ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) /
        sInf ((fun u ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
          C₀ ^ 2 * Λ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := e₀ + EuclideanSpace.single 1 1
  let V₀ := Submodule.span ℝ {e₀}; let V₁ := Submodule.span ℝ {e₁}
  let W : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := fun i ↦ if i = 0 then V₀ else V₁
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀, e₁] at h0
  have hW0_ne_top : W 0 ≠ ⊤ := fun htop ↦ by
    have h : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ V₀ := by
      have hm : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ W 0 := by
        rw [htop]; exact Submodule.mem_top
      exact hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ha; simp [e₀] at h1
  have hW1_ne_top : W 1 ≠ ⊤ := fun htop ↦ by
    have h : e₀ ∈ V₁ := by
      have hm : e₀ ∈ W 1 := by rw [htop]; exact Submodule.mem_top
      exact hm
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ha
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ha
    simp [e₀, e₁] at h0 h1; linarith
  have hnonorth : ∃ u ∈ W 0, ∃ v ∈ W 1, ⟪u, v⟫_ℝ ≠ 0 :=
    ⟨e₀, Submodule.subset_span (Set.mem_singleton e₀),
     e₁, Submodule.subset_span (Set.mem_singleton e₁), by rw [inner_fin2]; simp [e₀, e₁]⟩
  have hS : ∀ u, ∃ w : ∀ i, W i, u = ∑ i, (w i : EuclideanSpace ℝ (Fin 2)) ∧
      ∑ i, ‖(w i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
    refine ⟨fun i ↦ if hi : i = 0 then ⟨(u 0 - u 1) • e₀, by
        simpa [W, hi] using Submodule.mem_span_singleton.mpr ⟨u 0 - u 1, rfl⟩⟩
      else ⟨u 1 • e₁, by
        simpa [W, hi] using Submodule.mem_span_singleton.mpr ⟨u 1, rfl⟩⟩, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; ext i; fin_cases i <;> simp [e₀, e₁]
    · rw [Fin.sum_univ_two, norm_sq_fin2, norm_sq_fin2, norm_sq_fin2]
      simp [e₀, e₁]; nlinarith [sq_nonneg (u 0 + u 1), sq_nonneg (u 0)]
  let E : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1 / Real.sqrt 2], ![1 / Real.sqrt 2, 1]]
  have he₀ : ‖e₀‖ = 1 := by rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin2]; simp [e₀]
  have he₁ : ‖e₁‖ = Real.sqrt 2 := (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
    rw [norm_sq_fin2, Real.sq_sqrt (by norm_num)]; simp [e₀, e₁]; norm_num
  have hE_scs : ∀ i j, ∀ u ∈ W i, ∀ v ∈ W j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖ := by
    intro i j u hu v hv
    have h01 : ∀ x ∈ V₀, ∀ y ∈ V₁, |⟪x, y⟫_ℝ| ≤ (1 / Real.sqrt 2) * ‖x‖ * ‖y‖ := by
      rintro x hx y hy; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [real_inner_smul_left, real_inner_smul_right, show ⟪e₀, e₁⟫_ℝ = 1 by
        rw [inner_fin2]; simp [e₀, e₁], mul_one, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, he₀, he₁, mul_one, abs_mul, show 1 / Real.sqrt 2 * |a| *
          (|b| * Real.sqrt 2) = |a| * |b| by field_simp [(by positivity : Real.sqrt 2 ≠ 0)]]
    fin_cases i <;> fin_cases j <;> first
      | simpa [E] using abs_real_inner_le_norm u v
      | simpa [E] using h01 u hu v hv
      | simpa [E, real_inner_comm u v, mul_comm ‖v‖ ‖u‖, mul_assoc] using h01 v hv u hu
  let Λ : ℝ := 1 + 1 / Real.sqrt 2
  have hΛ : 0 < Λ := by positivity
  have hE_quad : ∀ x : Fin 2 → ℝ, ∑ i, ∑ j, E i j * x i * x j ≤ Λ * ∑ i, x i ^ 2 :=
    matrix_quadForm_le_of_rowSum_le (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> dsimp [E] <;> positivity)
      (fun i ↦ by fin_cases i <;> simp [E, Λ, Fin.sum_univ_two, add_comm])
  have hm := additiveSchwarz_conditionNumber_bound W (by norm_num) hΛ.le hS hE_scs hE_quad
  exact ⟨W, 2, Λ, E, by norm_num, hΛ, span_ne_bot_of_ne_zero he₀_ne, hW0_ne_top,
    span_ne_bot_of_ne_zero he₁_ne, hW1_ne_top, hnonorth, hS, hE_scs, hE_quad, hm.1, hm.2.1,
    hm.2.2.2⟩

private noncomputable def fin2LocalSolvers :
    Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ if i = 0 then (1 / 2 : ℝ) • .id ℝ _ else (2 : ℝ) • .id ℝ _

private lemma fin2LocalSolvers_props :
    fin2LocalSolvers 0 ≠ fin2LocalSolvers 1 ∧
    (∀ i, IsSelfAdjoint (fin2LocalSolvers i)) ∧
    (∀ i (w : EuclideanSpace ℝ (Fin 2)),
      (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ⟪fin2LocalSolvers i w, w⟫_ℝ ∧
        ⟪fin2LocalSolvers i w, w⟫_ℝ ≤ (2 : ℝ) * ‖w‖ ^ 2) :=
  ⟨fun h01 ↦ by
    have h := congr_arg (fun f : _ →L[ℝ] _ ↦ (f (EuclideanSpace.single 0 1)) 0) h01
    simp [fin2LocalSolvers] at h; norm_num at h,
   fun i ↦ ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ by
    dsimp only [fin2LocalSolvers]; split_ifs <;> simp [real_inner_smul_right, real_inner_comm],
   fun i w ↦ by
    dsimp only [fin2LocalSolvers]
    split_ifs <;> simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left,
      real_inner_self_eq_norm_sq] <;>
      exact ⟨by linarith [sq_nonneg ‖w‖], by linarith [sq_nonneg ‖w‖]⟩⟩

/-- Concrete non-vacuity witness for `inexactAdditiveSchwarz_conditionNumber_bound` with distinct
local solvers on two non-orthogonal subspaces of `ℝ²`. -/
theorem exists_inexactAdditiveSchwarz_witness :
    ∃ (W : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (C₀ ω₀ ω₁ Λ : ℝ) (E : Matrix (Fin 2) (Fin 2) ℝ),
      0 < C₀ ∧ 0 < ω₀ ∧ ω₀ < ω₁ ∧ 0 < Λ ∧ B 0 ≠ B 1 ∧
      (∃ u ∈ W 0, ∃ v ∈ W 1, ⟪u, v⟫_ℝ ≠ 0) ∧
      (∀ u, ∃ w : ∀ i, W i, u = ∑ i, (w i : EuclideanSpace ℝ (Fin 2)) ∧
        ∑ i, ‖(w i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ i j, ∀ u ∈ W i, ∀ v ∈ W j, |⟪u, v⟫_ℝ| ≤ E i j * ‖u‖ * ‖v‖) ∧
      (∀ x : Fin 2 → ℝ, ∑ i, ∑ j, E i j * x i * x j ≤ Λ * ∑ i, x i ^ 2) ∧
      (∀ i, IsSelfAdjoint (B i)) ∧
      (∀ i, ∀ w ∈ W i, ω₀ * ‖w‖ ^ 2 ≤ ⟪B i w, w⟫_ℝ ∧ ⟪B i w, w⟫_ℝ ≤ ω₁ * ‖w‖ ^ 2) ∧
      let T := inexactAdditiveSchwarzOp W B
      IsSelfAdjoint T ∧
      (∀ u, (ω₀ * C₀⁻¹ ^ 2) * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ (ω₁ * Λ) * ‖u‖ ^ 2) ∧
      sSup ((fun u ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) /
        sInf ((fun u ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
          (ω₁ / ω₀) * C₀ ^ 2 * Λ := by
  obtain ⟨W, C₀, Λ, E, hC₀, hΛ, _, _, _, _, hnonorth, hS, hE_scs, hE_quad, _, _, _⟩ :=
    exists_additiveSchwarz_witness
  obtain ⟨hB_ne, hB_sa, hB_spec0⟩ := fin2LocalSolvers_props
  have hB_spec : ∀ i, ∀ w ∈ W i, _ := fun i w _ ↦ hB_spec0 i w
  have hm := inexactAdditiveSchwarz_conditionNumber_bound W hC₀ hΛ.le hS hE_scs hE_quad
    (by norm_num) (by norm_num) hB_sa hB_spec
  exact ⟨W, fin2LocalSolvers, C₀, 1 / 2, 2, Λ, E, hC₀, by norm_num, by norm_num, hΛ, hB_ne,
    hnonorth, hS, hE_scs, hE_quad, hB_sa, hB_spec, hm.1, hm.2.1, hm.2.2.2⟩

/-- Concrete non-vacuity witness for `inexactAdditiveSchwarz_coloring_conditionNumber_bound` on
two orthogonal coordinate subspaces of `ℝ²` with distinct local solvers. -/
theorem exists_inexactAdditiveSchwarz_coloring_witness :
    ∃ (W : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (B : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)))
      (color : Fin 2 → Fin 1) (C₀ ω₀ ω₁ : ℝ),
      0 < C₀ ∧ 0 < ω₀ ∧ ω₀ < ω₁ ∧ W 0 ≠ ⊥ ∧ W 1 ≠ ⊥ ∧ B 0 ≠ B 1 ∧
      (∀ u, ∃ w : ∀ i, W i, u = ∑ i, (w i : EuclideanSpace ℝ (Fin 2)) ∧
        ∑ i, ‖(w i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ C₀ ^ 2 * ‖u‖ ^ 2) ∧
      (∀ i j, color i = color j → i ≠ j → ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0) ∧
      (∀ i, IsSelfAdjoint (B i)) ∧
      (∀ i, ∀ w ∈ W i, ω₀ * ‖w‖ ^ 2 ≤ ⟪B i w, w⟫_ℝ ∧ ⟪B i w, w⟫_ℝ ≤ ω₁ * ‖w‖ ^ 2) ∧
      let T := inexactAdditiveSchwarzOp W B
      IsSelfAdjoint T ∧
      (∀ u, (ω₀ * C₀⁻¹ ^ 2) * ‖u‖ ^ 2 ≤ ⟪T u, u⟫_ℝ ∧ ⟪T u, u⟫_ℝ ≤ (ω₁ * 1) * ‖u‖ ^ 2) ∧
      sSup ((fun u ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) /
        sInf ((fun u ↦ ⟪T u, u⟫_ℝ) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
          (ω₁ / ω₀) * C₀ ^ 2 * 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let W : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun i ↦ if i = 0 then Submodule.span ℝ {e₀} else Submodule.span ℝ {e₁}
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h; simp [e₀] at h0
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; simp [e₁] at h1
  have hS : ∀ u, ∃ w : ∀ i, W i, u = ∑ i, (w i : EuclideanSpace ℝ (Fin 2)) ∧
      ∑ i, ‖(w i : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (1 : ℝ) ^ 2 * ‖u‖ ^ 2 := fun u ↦ by
    refine ⟨fun i ↦ if hi : i = 0 then ⟨u 0 • e₀, by
        simpa [W, hi] using Submodule.mem_span_singleton.mpr ⟨u 0, rfl⟩⟩
      else ⟨u 1 • e₁, by
        simpa [W, hi] using Submodule.mem_span_singleton.mpr ⟨u 1, rfl⟩⟩, ?_, ?_⟩
    · rw [Fin.sum_univ_two]; ext k; fin_cases k <;> simp [e₀, e₁]
    · rw [Fin.sum_univ_two, norm_sq_fin2, norm_sq_fin2, norm_sq_fin2]; simp [e₀, e₁]
  have horth : ∀ i j : Fin 2, (fun _ : Fin 2 ↦ (0 : Fin 1)) i = (fun _ ↦ 0) j → i ≠ j →
      ∀ u ∈ W i, ∀ v ∈ W j, ⟪u, v⟫_ℝ = 0 := by
    intro i j _ hij u hu v hv; fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv; rw [inner_fin2]; simp [e₀, e₁]
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv; rw [inner_fin2]; simp [e₀, e₁]
    · exact absurd rfl hij
  obtain ⟨hB_ne, hB_sa, hB_spec0⟩ := fin2LocalSolvers_props
  have hB_spec : ∀ i, ∀ w ∈ W i, _ := fun i w _ ↦ hB_spec0 i w
  have hm := inexactAdditiveSchwarz_coloring_conditionNumber_bound W (n_c := 1) zero_lt_one hS
    (fun _ ↦ 0) horth (by norm_num) (by norm_num) hB_sa hB_spec
  refine ⟨W, fin2LocalSolvers, (fun _ ↦ 0), 1, 1 / 2, 2, zero_lt_one, by norm_num, by norm_num,
    span_ne_bot_of_ne_zero he₀_ne, span_ne_bot_of_ne_zero he₁_ne, hB_ne, hS, horth, hB_sa,
    hB_spec, hm.1, ?_, ?_⟩
  · simpa only [Nat.cast_one] using hm.2.1
  · simpa only [Nat.cast_one] using hm.2.2.2

/-- Concrete non-vacuity witness for `tikhonovRegularizer_unique_morozovRate` on `ℝ²` inhabiting
all hypotheses and all three conclusions (including the universal Morozov rate). -/
theorem exists_tikhonov_morozov_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (yδ x_exact w :
      EuclideanSpace ℝ (Fin 2)) (δ τ : ℝ),
      T ≠ 0 ∧ w ≠ 0 ∧ 0 < δ ∧ 1 < τ ∧ ‖yδ - T x_exact‖ ≤ δ ∧ τ * δ < ‖yδ‖ ∧
      x_exact = T.adjoint w ∧
      (∃ (α : ℝ) (hα : 0 < α), morozovResidual T yδ hα = τ * δ) ∧
      (∀ (α : ℝ) (hα : 0 < α), morozovResidual T yδ hα = τ * δ →
        ‖T.tikhonovOp hα yδ - x_exact‖ ≤ Real.sqrt (2 * (1 + τ) * ‖w‖) * Real.sqrt δ) := by
  let T := diagOpFin2 1 (1 / 2); let x_exact : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let yδ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1 / 4]
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun f : _ →L[ℝ] _ ↦ (f x_exact) 0) h0
    simp [T, diagOpFin2, x_exact] at h
  have hw_ne : x_exact ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0; simp [x_exact] at h
  have hsrc : x_exact = T.adjoint x_exact := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (diagOpFin2_isSelfAdjoint 1 (1 / 2)).star_eq]
    ext i; fin_cases i <;> simp [diagOpFin2, x_exact]
  have hnoise : ‖yδ - T x_exact‖ ≤ (1 / 4 : ℝ) := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [show T x_exact = x_exact by ext i; fin_cases i <;> simp [T, diagOpFin2, x_exact],
      norm_sq_fin2, show (yδ - x_exact) 0 = 0 by simp [yδ, x_exact],
      show (yδ - x_exact) 1 = 1 / 4 by simp [yδ, x_exact]]; norm_num
  have hdisc : (2 : ℝ) * (1 / 4 : ℝ) < ‖yδ‖ := (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp <| by
    rw [norm_sq_fin2, show yδ 0 = 2 by simp [yδ], show yδ 1 = 1 / 4 by simp [yδ]]; norm_num
  have hmain := tikhonovRegularizer_unique_morozovRate T (by norm_num) (by norm_num)
    hnoise hdisc hsrc
  exact ⟨T, yδ, x_exact, x_exact, 1 / 4, 2, hT_ne, hw_ne, by norm_num, by norm_num,
    hnoise, hdisc, hsrc, hmain.2.1, hmain.2.2⟩
end Witnesses
end
end Data.SumProdMultigrid
