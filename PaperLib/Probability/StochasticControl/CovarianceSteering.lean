module

public import PaperLib.Probability.StochasticControl.ProcCovariance
public import PaperLib.Probability.StochasticControl.StochasticLQ

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
import PaperLib.Probability.StochasticControl.LinearSDEFlow
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Finite-Horizon Optimal Covariance Steering for Linear Itô Systems

Finite-horizon optimal covariance steering for linear Itô SDEs driven by cross-orthogonal
continuous filtered Brownian motions, under standard Lean axioms:
1. `covarianceSteeringCost` and `Matrix.IsCovarianceRiccati` (integral covariance Riccati
   predicate).
2. `covarianceSteering_completion_of_squares`, closed-loop admissibility, optimality, and
   uniqueness, and moment/covariance propagation formulas (`vecMean_linearItoVariation`,
   `vecCov_linearItoVariation`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix

/-! ### 1. Covariance Steering Cost Functional and Integral Riccati Predicate -/

namespace ProbabilityTheory
section CostFunctional
variable {Ω n m : Type*} {mΩ : MeasurableSpace Ω}

/-- **Finite-horizon covariance steering control cost functional**:
$$J_{\mathrm{cs}}(U) = \mathbb{E}\Bigl[\int_{(0, T]} U_s^\top R(s) U_s\,ds\Bigr].$$ -/
def covarianceSteeringCost [Fintype m] (P : Measure Ω) (T : ℝ≥0) (R : ℝ → Matrix m m ℝ)
    (U : ℝ≥0 → Ω → (m → ℝ)) : ℝ :=
  ∫ ω, (∫ s in Set.Ioc 0 T, U s ω ⬝ᵥ (R (s : ℝ) *ᵥ U s ω) ∂nnvolume) ∂P

/-- Definitional unfolding of `ProbabilityTheory.covarianceSteeringCost`. -/
theorem covarianceSteeringCost_def [Fintype m] (P : Measure Ω) (T : ℝ≥0) (R : ℝ → Matrix m m ℝ)
    (U : ℝ≥0 → Ω → (m → ℝ)) : covarianceSteeringCost P T R U =
      ∫ ω, (∫ s in Set.Ioc 0 T, U s ω ⬝ᵥ (R (s : ℝ) *ᵥ U s ω) ∂nnvolume) ∂P := by rfl

/-- Identification of `covarianceSteeringCost` as `Q = 0, G = 0` in `stochasticLQCost`. -/
theorem covarianceSteeringCost_eq_stochasticLQCost [Fintype n] [Fintype m] (P : Measure Ω)
    (T : ℝ≥0) (R : ℝ → Matrix m m ℝ) (X : ℝ≥0 → Ω → (n → ℝ)) (U : ℝ≥0 → Ω → (m → ℝ)) :
    covarianceSteeringCost P T R U = stochasticLQCost P T 0 R 0 X U := by
  simp [covarianceSteeringCost_def, stochasticLQCost_def]

/-- Nonnegativity of `covarianceSteeringCost` for a.e. positive semidefinite `R` on `[0, T]`. -/
theorem covarianceSteeringCost_nonneg [Fintype m] {P : Measure Ω} {T : ℝ≥0}
    {R : ℝ → Matrix m m ℝ} (hR : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)), (R u).PosSemidef)
    (U : ℝ≥0 → Ω → (m → ℝ)) : 0 ≤ covarianceSteeringCost P T R U := by
  have hvol : volume ({u : ℝ | ¬(R u).PosSemidef} ∩ Set.Icc (0 : ℝ) (T : ℝ)) = 0 := by
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hR
  have hR_nn : ∀ᵐ s : ℝ≥0 ∂nnvolume.restrict (Set.Ioc 0 T), (R (s : ℝ)).PosSemidef := by
    rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := T)),
      TauCeti.nnvolume_apply]
    refine measure_mono_null ?_ hvol
    rintro _ ⟨s, ⟨hs, hsT⟩, rfl⟩; exact ⟨hs, s.coe_nonneg, NNReal.coe_le_coe.mpr hsT.2⟩
  refine integral_nonneg_of_ae (.of_forall fun ω ↦ integral_nonneg_of_ae ?_)
  filter_upwards [hR_nn] with s hs; exact hs.dotProduct_mulVec_nonneg (U s ω)

end CostFunctional
end ProbabilityTheory

namespace Matrix

section CovarianceRiccati
open scoped Matrix.Norms.L2Operator

/-- **Integral matrix Riccati predicate for covariance steering** (without positive semidefinite
constraints on $\Pi$). -/
def IsCovarianceRiccati {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (T : ℝ) (P_ric : ℝ → Matrix n n ℝ) : Prop :=
  ContinuousOn P_ric (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, (P_ric t).IsSymm) ∧
    ∀ t ∈ Set.Icc 0 T, P_ric t = P_ric 0 + ∫ s in (0 : ℝ)..t,
      (-((A s)ᵀ * P_ric s + P_ric s * A s - P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s))

/-- Definitional unfolding of `Matrix.IsCovarianceRiccati`. -/
theorem isCovarianceRiccati_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (A : ℝ → Matrix n n ℝ) (B : ℝ → Matrix n m ℝ) (R : ℝ → Matrix m m ℝ)
    (T : ℝ) (P_ric : ℝ → Matrix n n ℝ) : IsCovarianceRiccati A B R T P_ric =
      (ContinuousOn P_ric (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, (P_ric t).IsSymm) ∧
        ∀ t ∈ Set.Icc 0 T, P_ric t = P_ric 0 + ∫ s in (0 : ℝ)..t, (-((A s)ᵀ * P_ric s +
          P_ric s * A s - P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s))) := by rfl

/-- Characterization equivalence for `Matrix.IsCovarianceRiccati`. -/
@[simp, grind =]
theorem isCovarianceRiccati_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {T : ℝ} {P_ric : ℝ → Matrix n n ℝ} : IsCovarianceRiccati A B R T P_ric ↔
      ContinuousOn P_ric (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, (P_ric t).IsSymm) ∧
        ∀ t ∈ Set.Icc 0 T, P_ric t = P_ric 0 + ∫ s in (0 : ℝ)..t, (-((A s)ᵀ * P_ric s +
          P_ric s * A s - P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s)) := by exact Iff.rfl

/-- Interval congruence on `[0, T]` for `Matrix.IsCovarianceRiccati`. -/
theorem isCovarianceRiccati_congr_Icc {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A₁ A₂ : ℝ → Matrix n n ℝ} {B₁ B₂ : ℝ → Matrix n m ℝ}
    {R₁ R₂ : ℝ → Matrix m m ℝ} {T : ℝ} (hA : Set.EqOn A₁ A₂ (Set.Icc 0 T))
    (hB : Set.EqOn B₁ B₂ (Set.Icc 0 T)) (hR : Set.EqOn R₁ R₂ (Set.Icc 0 T))
    {P_ric : ℝ → Matrix n n ℝ} :
    IsCovarianceRiccati A₁ B₁ R₁ T P_ric ↔ IsCovarianceRiccati A₂ B₂ R₂ T P_ric := by
  have hint (t) (ht : t ∈ Set.Icc 0 T) :
      ∫ s in (0 : ℝ)..t, (-((A₁ s)ᵀ * P_ric s + P_ric s * A₁ s -
        P_ric s * B₁ s * (R₁ s)⁻¹ * (B₁ s)ᵀ * P_ric s)) =
      ∫ s in (0 : ℝ)..t, (-((A₂ s)ᵀ * P_ric s + P_ric s * A₂ s -
        P_ric s * B₂ s * (R₂ s)⁻¹ * (B₂ s)ᵀ * P_ric s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; have h : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      rw [hA h, hB h, hR h]
  simp only [isCovarianceRiccati_iff]
  exact ⟨fun ⟨c, s, h⟩ ↦ ⟨c, s, fun t ht ↦ (h t ht).trans (congrArg _ (hint t ht))⟩,
    fun ⟨c, s, h⟩ ↦ ⟨c, s, fun t ht ↦ (h t ht).trans (congrArg _ (hint t ht).symm)⟩⟩

end CovarianceRiccati
end Matrix

/-! ### 2. Indefinite-Gain Completion of Squares, Admissibility, and Optimal Steering -/

namespace ProbabilityTheory
section PrivateCSHelpers
open scoped Matrix.Norms.L2Operator

private lemma timeMeasure_eq_nnvolume_cs (T : ℝ≥0) :
    timeMeasure T = nnvolume.restrict (Set.Ioc 0 T) := by
  rw [timeMeasure_def]; ext s hs; rw [Measure.restrict_apply hs, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply, TauCeti.nnvolume_apply]

private lemma nnvolume_map_coe_Ioc_cs (a b : ℝ≥0) :
    (nnvolume.restrict (Set.Ioc a b)).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (a : ℝ) (b : ℝ)) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding; ext s hs
  rw [Measure.map_apply hemb.measurable hs, Measure.restrict_apply (hemb.measurable hs),
    Measure.restrict_apply hs, show ((↑) : ℝ≥0 → ℝ) ⁻¹' s ∩ Set.Ioc a b = ((↑) : ℝ≥0 → ℝ) ⁻¹'
      (s ∩ Set.Ioc (a : ℝ) (b : ℝ)) from by ext u; simp [NNReal.coe_lt_coe, NNReal.coe_le_coe],
    ← Measure.map_apply hemb.measurable (hs.inter measurableSet_Ioc), TauCeti.map_coe_nnvolume,
    Measure.restrict_apply (hs.inter measurableSet_Ioc)]
  congr 1; ext x; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, a.coe_nonneg.trans h.2.1.le⟩⟩

private lemma intervalIntegral_toNNReal_cs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ≥0} (hab : a ≤ b) (g : ℝ → E) :
    ∫ s in (a : ℝ)..(b : ℝ), g s = ∫ s in Set.Ioc a b, g (s : ℝ) ∂nnvolume := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hab),
    ← nnvolume_map_coe_Ioc_cs a b, NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]

private lemma ae_nnvolume_Ioc_cs {T : ℝ≥0} {p : ℝ → Prop}
    (hp : ∀ᵐ u ∂volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)), p u) :
    ∀ᵐ s : ℝ≥0 ∂nnvolume.restrict (Set.Ioc 0 T), p (s : ℝ) := by
  have hvol : volume ({u : ℝ | ¬p u} ∩ Set.Icc (0 : ℝ) (T : ℝ)) = 0 := by
    rwa [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hp
  rw [ae_iff, Measure.restrict_apply' (measurableSet_Ioc (a := (0 : ℝ≥0)) (b := T)),
    TauCeti.nnvolume_apply]
  exact measure_mono_null (by
    rintro _ ⟨s, ⟨hs, hsT⟩, rfl⟩
    exact ⟨hs, s.coe_nonneg, NNReal.coe_le_coe.mpr hsT.2⟩) hvol

private lemma aesm_of_ind_Icc_cs {E : Type*} [TopologicalSpace E] [Zero E] {a b : ℝ} {g : ℝ → E}
    (hg : StronglyMeasurable ((Set.Icc a b).indicator g)) :
    AEStronglyMeasurable g (volume.restrict (Set.Icc a b)) :=
  hg.aestronglyMeasurable.congr
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦ Set.indicator_of_mem hu g)

private lemma aesm_coe_nnvolume_Ioc_cs {E : Type*} [TopologicalSpace E] {T : ℝ≥0} {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 (T : ℝ)))) :
    AEStronglyMeasurable (fun s : ℝ≥0 ↦ f (s : ℝ)) (nnvolume.restrict (Set.Ioc 0 T)) :=
  (by rw [nnvolume_map_coe_Ioc_cs, NNReal.coe_zero]
      exact hf.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) :
    AEStronglyMeasurable f ((nnvolume.restrict (Set.Ioc 0 T)).map ((↑) : ℝ≥0 → ℝ))
  ).comp_measurable NNReal.continuous_coe.measurable

private lemma aesm_fst_prod_cs {Ω E : Type*} [MeasurableSpace Ω] [TopologicalSpace E]
    {P : Measure Ω} {T : ℝ≥0} {f : ℝ → E}
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 (T : ℝ)))) :
    AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ f (p.1 : ℝ)) ((timeMeasure T).prod P) :=
  (timeMeasure_eq_nnvolume_cs T ▸ aesm_coe_nnvolume_Ioc_cs hf).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_fst (ν := P))

private lemma ae_fst_prod_Icc_cs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ≥0}
    {p : ℝ → Prop} (hp : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), p u) :
    ∀ᵐ q : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p (q.1 : ℝ) :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
    (by rw [timeMeasure_eq_nnvolume_cs]; exact ae_nnvolume_Ioc_cs hp)

private lemma sm_ind_contOn_cs {E : Type*} [TopologicalSpace E]
    [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] [Zero E]
    {T : ℝ} (hT : 0 ≤ T) {F : ℝ → E} (hF : ContinuousOn F (Set.Icc 0 T)) :
    StronglyMeasurable ((Set.Icc 0 T).indicator F) := by
  rw [show (Set.Icc 0 T).indicator F = (Set.Icc 0 T).indicator (fun u ↦ F (max 0 (min T u))) from
    by ext u; by_cases hu : u ∈ Set.Icc 0 T
       · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu, min_eq_right hu.2, max_eq_right hu.1]
       · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]]
  exact (hF.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
    fun u ↦ ⟨le_max_left 0 _, max_le hT (min_le_left T u)⟩
    ).stronglyMeasurable.indicator measurableSet_Icc

private lemma cont_mat_mul_cs {p q r : Type*} [Fintype q] :
    Continuous (fun P : Matrix p q ℝ × Matrix q r ℝ ↦ P.1 * P.2) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_finsetSum Finset.univ fun _ _ ↦ by
    fun_prop

private lemma sm_ind_inv_cs {m : Type*} [Fintype m] [DecidableEq m] {a b : ℝ}
    {R : ℝ → Matrix m m ℝ} (hR : StronglyMeasurable ((Set.Icc a b).indicator R)) :
    StronglyMeasurable ((Set.Icc a b).indicator fun s ↦ (R s)⁻¹) := by
  rw [show ((Set.Icc a b).indicator fun s ↦ (R s)⁻¹) = (Set.Icc a b).indicator fun s ↦
      (((Set.Icc a b).indicator R s).det)⁻¹ • Matrix.adjugate ((Set.Icc a b).indicator R s) from
    by ext s i j; by_cases hs : s ∈ Set.Icc a b <;> simp [hs, Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((measurable_inv.comp ((continuous_id.matrix_det).measurable.comp
    hR.measurable)).stronglyMeasurable.smul
    ((continuous_id.matrix_adjugate).comp_stronglyMeasurable hR)).indicator measurableSet_Icc

private lemma sm_ind_mul_cs {p q r : Type*} [Fintype q] {a b : ℝ} {F : ℝ → Matrix p q ℝ}
    {G : ℝ → Matrix q r ℝ} (hF : StronglyMeasurable ((Set.Icc a b).indicator F))
    (hG : StronglyMeasurable ((Set.Icc a b).indicator G)) :
    StronglyMeasurable ((Set.Icc a b).indicator fun s ↦ F s * G s) := by
  rw [show ((Set.Icc a b).indicator fun s ↦ F s * G s) = (Set.Icc a b).indicator fun s ↦
      (Set.Icc a b).indicator F s * (Set.Icc a b).indicator G s from by
    ext s i k; by_cases hs : s ∈ Set.Icc a b <;> simp [hs]]
  exact (cont_mat_mul_cs.comp_stronglyMeasurable (hF.prodMk hG)).indicator measurableSet_Icc

private lemma aesm_mat_inv_cs {α m : Type*} [MeasurableSpace α] {μ : Measure α}
    [Fintype m] [DecidableEq m] {R : α → Matrix m m ℝ} (hR : AEStronglyMeasurable R μ) :
    AEStronglyMeasurable (fun x ↦ (R x)⁻¹) μ := by
  rw [show (fun x ↦ (R x)⁻¹) = fun x ↦ ((R x).det)⁻¹ • Matrix.adjugate (R x) from by
    ext x i j; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact (measurable_inv.comp_aemeasurable ((continuous_id.matrix_det).comp_aestronglyMeasurable
    hR).aemeasurable).aestronglyMeasurable.smul
    ((continuous_id.matrix_adjugate).comp_aestronglyMeasurable hR)

private lemma coercive_inv_props_cs {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ}
    {c : ℝ} (hM_symm : M.IsSymm) (hc : 0 < c) (hcoerc : (M - c • 1).PosSemidef) :
    M.PosDef ∧ IsUnit M ∧ ‖M⁻¹‖ ≤ c⁻¹ := by
  have hM_pd : M.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun x hx ↦ by
    have hsub := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcoerc).2 x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hsub
    have hxx : 0 < x ⬝ᵥ x := by
      simpa only [star_trivial] using Matrix.dotProduct_self_star_pos_iff.mpr hx
    rw [star_trivial]; nlinarith⟩
  refine ⟨hM_pd, hM_pd.isUnit, ?_⟩; rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun x ↦ ?_
  let y : EuclideanSpace ℝ m := Matrix.toEuclideanCLM (𝕜 := ℝ) (M⁻¹) x
  have hy_mul : M *ᵥ y.ofLp = x.ofLp := by dsimp only [y]; rw [Matrix.toEuclideanCLM_apply,
    Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit), Matrix.one_mulVec]
  have hcoerc_y := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hcoerc).2 y.ofLp
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hy_mul, show y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 from by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
    show y.ofLp ⬝ᵥ x.ofLp = ⟪x, y⟫_ℝ from by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]] at hcoerc_y
  have hcs := real_inner_le_norm x y
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · rw [← hy0]; positivity
  · have h1 : c * ‖y‖ ≤ ‖x‖ := by nlinarith [hy_pos]
    calc ‖y‖ = c⁻¹ * (c * ‖y‖) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * ‖x‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)

private lemma predL2_memLp_coord_cs {Ω r : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T : ℝ≥0} {Z : ℝ≥0 → Ω → (r → ℝ)}
    (hZ : IsPredictableL2ProcessOn ℱ P T Z) (k : r) :
    MemLp (fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 k) 2 ((timeMeasure T).prod P) := by
  have hmem := (isPredictableL2ProcessOn_iff.mp hZ k).memLp T
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at hmem
  exact hmem.ae_eq ((Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
    (by rw [timeMeasure_eq_nnvolume_cs]; exact ae_restrict_mem measurableSet_Ioc) |>.mono
    fun _ (hs : _ ∈ Set.Ioc 0 T) ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h)

private lemma integral_prod_timeMeasure_cs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {T : ℝ≥0} {f : ℝ≥0 × Ω → ℝ}
    (hf : Integrable f ((timeMeasure T).prod P)) :
    ∫ ω, (∫ s in Set.Ioc 0 T, f (s, ω) ∂nnvolume) ∂P = ∫ p, f p ∂((timeMeasure T).prod P) := by
  have h := (integral_prod_symm f hf).symm; rwa [← timeMeasure_eq_nnvolume_cs T]

private lemma memLp_mulVec_bdd_cs {Ω r₁ r₂ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype r₁] [Fintype r₂] [DecidableEq r₂] {P : Measure Ω} {T : ℝ≥0}
    {M : ℝ → Matrix r₁ r₂ ℝ} {KM : ℝ}
    (hM : AEStronglyMeasurable M (volume.restrict (Set.Icc 0 (T : ℝ))))
    (hKM : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖M u‖ ≤ KM) {Z : ℝ≥0 → Ω → (r₂ → ℝ)}
    (hZ : ∀ j : r₂, MemLp (fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 j) 2 ((timeMeasure T).prod P)) (i : r₁) :
    MemLp (fun p : ℝ≥0 × Ω ↦ (M (p.1 : ℝ) *ᵥ Z p.1 p.2) i) 2 ((timeMeasure T).prod P) := by
  rw [show (fun p : ℝ≥0 × Ω ↦ (M (p.1 : ℝ) *ᵥ Z p.1 p.2) i) =
      fun p ↦ ∑ j : r₂, M (p.1 : ℝ) i j * Z p.1 p.2 j from by
    ext p; simp [Matrix.mulVec, dotProduct]]
  refine memLp_finsetSum Finset.univ fun j _ ↦ ((hZ j).const_mul (max KM 0)).mono
    (((by fun_prop : Continuous fun A : Matrix r₁ r₂ ℝ ↦ A i j).comp_aestronglyMeasurable
      (aesm_fst_prod_cs (P := P) hM)).mul (hZ j).aestronglyMeasurable) ?_
  filter_upwards [ae_fst_prod_Icc_cs (P := P) hKM] with p hp
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right KM 0)]
  exact mul_le_mul_of_nonneg_right ((Matrix.norm_apply_le_l2_opNorm (M (p.1 : ℝ)) i j).trans
    (hp.trans (le_max_left KM 0))) (norm_nonneg _)

private lemma integrable_bilinForm_prod_cs {Ω r₁ r₂ : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype r₁] [Fintype r₂] [DecidableEq r₂] {P : Measure Ω} {T : ℝ≥0}
    {Z₁ : ℝ≥0 → Ω → (r₁ → ℝ)} {Z₂ : ℝ≥0 → Ω → (r₂ → ℝ)}
    (hZ₁ : ∀ i : r₁, MemLp (fun p : ℝ≥0 × Ω ↦ Z₁ p.1 p.2 i) 2 ((timeMeasure T).prod P))
    (hZ₂ : ∀ j : r₂, MemLp (fun p : ℝ≥0 × Ω ↦ Z₂ p.1 p.2 j) 2 ((timeMeasure T).prod P))
    {M : ℝ → Matrix r₁ r₂ ℝ} {KM : ℝ}
    (hM : AEStronglyMeasurable M (volume.restrict (Set.Icc 0 (T : ℝ))))
    (hKM : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖M s‖ ≤ KM) :
    Integrable (fun p : ℝ≥0 × Ω ↦ Z₁ p.1 p.2 ⬝ᵥ (M (p.1 : ℝ) *ᵥ Z₂ p.1 p.2))
      ((timeMeasure T).prod P) := by
  rw [show (fun p : ℝ≥0 × Ω ↦ Z₁ p.1 p.2 ⬝ᵥ (M (p.1 : ℝ) *ᵥ Z₂ p.1 p.2)) =
      fun p ↦ ∑ i : r₁, ∑ j : r₂, (Z₁ p.1 p.2 i * Z₂ p.1 p.2 j) * M (p.1 : ℝ) i j from by
    ext p; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ ?_
  refine (((hZ₁ i).integrable_mul (hZ₂ j)).bdd_mul (c := max KM 0)
    ((by fun_prop : Continuous fun A : Matrix r₁ r₂ ℝ ↦ A i j).comp_aestronglyMeasurable
      (aesm_fst_prod_cs (P := P) hM)) ?_).congr (.of_forall fun p ↦ mul_comm _ _)
  filter_upwards [ae_fst_prod_Icc_cs (P := P) hKM] with p hp
  exact (Matrix.norm_apply_le_l2_opNorm (M (p.1 : ℝ)) i j).trans (hp.trans (le_max_left KM 0))

private lemma nnvolume_Ioc_ibp_scalar_cs {p dp m mdot : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hdp : Integrable dp (nnvolume.restrict (Set.Ioc 0 T)))
    (hmdot : Integrable mdot (nnvolume.restrict (Set.Ioc 0 T)))
    (hp : ∀ t ≤ T, p t = p 0 + ∫ s in Set.Ioc 0 t, dp s ∂nnvolume)
    (hm : ∀ t ≤ T, m t = m 0 + ∫ s in Set.Ioc 0 t, mdot s ∂nnvolume) :
    p T * m T - p 0 * m 0 = ∫ s in Set.Ioc 0 T, (p s * mdot s + dp s * m s) ∂nnvolume := by
  let μ := nnvolume.restrict (Set.Ioc 0 T)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  have hprod := hdp.mul_prod hmdot
  let S₁ : Set (ℝ≥0 × ℝ≥0) := {q | q.1 ≤ q.2}; let S₂ : Set (ℝ≥0 × ℝ≥0) := {q | q.2 < q.1}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fst measurable_snd
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_snd measurable_fst
  have hsec1 (s) (hs : s ∈ Set.Ioc 0 T) : ∫ u, S₁.indicator (fun q : ℝ≥0 × ℝ≥0 ↦
      dp q.1 * mdot q.2) (u, s) ∂μ = (∫ u in Set.Ioc 0 s, dp u ∂nnvolume) * mdot s := by
    rw [show (fun u ↦ S₁.indicator (fun q : ℝ≥0 × ℝ≥0 ↦ dp q.1 * mdot q.2) (u, s)) =
        (Set.Iic s).indicator (fun u ↦ dp u * mdot s) from by
        ext u; by_cases hus : u ≤ s <;> simp [S₁, hus],
      integral_indicator measurableSet_Iic, integral_mul_const]
    congr 1; change ∫ u in Set.Iic s, dp u ∂μ = _
    rw [Measure.restrict_restrict measurableSet_Iic, show Set.Iic s ∩ Set.Ioc 0 T = Set.Ioc 0 s from
      by ext u; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs.2⟩⟩]
  have hsec2 (s) (hs : s ∈ Set.Ioc 0 T) : ∫ u, S₂.indicator (fun q : ℝ≥0 × ℝ≥0 ↦
      dp q.1 * mdot q.2) (s, u) ∂μ = (∫ u in Set.Ioc 0 s, mdot u ∂nnvolume) * dp s := by
    rw [show (fun u ↦ S₂.indicator (fun q : ℝ≥0 × ℝ≥0 ↦ dp q.1 * mdot q.2) (s, u)) =
        (Set.Iio s).indicator (fun u ↦ mdot u * dp s) from by
        ext u; by_cases hus : u < s <;> simp [S₂, hus, mul_comm],
      integral_indicator measurableSet_Iio, integral_mul_const]
    congr 1; change ∫ u in Set.Iio s, mdot u ∂μ = _
    rw [Measure.restrict_restrict measurableSet_Iio, show Set.Iio s ∩ Set.Ioc 0 T = Set.Ioo 0 s from
      by ext u; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩]
    exact setIntegral_congr_set (MeasureTheory.ae_eq_set.mpr ⟨by
      rw [Set.sdiff_eq_empty.mpr Set.Ioo_subset_Ioc_self, measure_empty],
      measure_mono_null (fun u ⟨⟨h0, hus⟩, hnot⟩ ↦
        le_antisymm hus (le_of_not_gt fun h ↦ hnot ⟨h0, h⟩) : Set.Ioc 0 s \ Set.Ioo 0 s ⊆ {s})
        (by rw [TauCeti.nnvolume_apply, Set.image_singleton, Real.volume_singleton])⟩)
  have hae : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 T := ae_restrict_mem measurableSet_Ioc
  have hint1 := (hprod.indicator hS₁).integral_prod_right.congr (hae.mono hsec1)
  have hint2 := (hprod.indicator hS₂).integral_prod_left.congr (hae.mono hsec2)
  have hmul : (∫ s in Set.Ioc 0 T, dp s ∂nnvolume) * (∫ u in Set.Ioc 0 T, mdot u ∂nnvolume) =
      ∫ s in Set.Ioc 0 T, ((∫ u in Set.Ioc 0 s, dp u ∂nnvolume) * mdot s +
        (∫ u in Set.Ioc 0 s, mdot u ∂nnvolume) * dp s) ∂nnvolume := by
    rw [← integral_prod_mul (μ := μ) (ν := μ) dp mdot, ← setIntegral_univ,
      ← show S₁ ∪ S₂ = Set.univ from by ext ⟨u, s⟩; simp [S₁, S₂, le_or_gt],
      setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2) hS₂
        hprod.integrableOn hprod.integrableOn, ← integral_indicator hS₁,
      integral_prod_symm _ (hprod.indicator hS₁), integral_congr_ae (hae.mono hsec1),
      ← integral_indicator hS₂, integral_prod _ (hprod.indicator hS₂),
      integral_congr_ae (hae.mono hsec2), ← integral_add hint1 hint2]
  have hadd := integral_add ((hmdot.const_mul (p 0)).add (hdp.mul_const (m 0))) (hint1.add hint2)
  rw [show p T * m T - p 0 * m 0 = p 0 * (∫ s in Set.Ioc 0 T, mdot s ∂nnvolume) +
      (∫ s in Set.Ioc 0 T, dp s ∂nnvolume) * m 0 +
      (∫ s in Set.Ioc 0 T, dp s ∂nnvolume) * (∫ u in Set.Ioc 0 T, mdot u ∂nnvolume) from by
      rw [hp T le_rfl, hm T le_rfl]; ring, ← integral_const_mul, ← integral_mul_const, hmul,
    ← integral_add (hmdot.const_mul (p 0)) (hdp.mul_const (m 0))]
  dsimp only [Pi.add_apply] at hadd; rw [← hadd]
  exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hp s hs.2, hm s hs.2]; ring

private lemma cs_bilin_eq_sum {r₁ r₂ : Type*} [Fintype r₁] [Fintype r₂]
    (M : Matrix r₁ r₂ ℝ) (a : r₁ → ℝ) (b : r₂ → ℝ) :
    a ⬝ᵥ (M *ᵥ b) = ∑ i : r₁, ∑ j : r₂, M i j * (a i * b j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cs_symm_dotProduct {r : Type*} [Fintype r] {M : Matrix r r ℝ}
    (hM : M.IsSymm) (a b : r → ℝ) : a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]

private lemma cs_completion_pointwise {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hP : P.IsSymm) (hR : R.IsSymm) (hR_unit : IsUnit R) (x : n → ℝ) (u : m → ℝ) :
    let K : Matrix m n ℝ := R⁻¹ * Bᵀ * P
    let D : Matrix n n ℝ := Aᵀ * P + P * A - P * B * R⁻¹ * Bᵀ * P
    u ⬝ᵥ (R *ᵥ u) + ∑ i : n, ∑ j : n, (P i j * (x i * (A *ᵥ x + B *ᵥ u) j +
      x j * (A *ᵥ x + B *ᵥ u) i) - D i j * (x i * x j)) =
      (u + K *ᵥ x) ⬝ᵥ (R *ᵥ (u + K *ᵥ x)) := by
  intro K D; let y := A *ᵥ x + B *ᵥ u; let w := Bᵀ *ᵥ (P *ᵥ x); let z := R⁻¹ *ᵥ w
  have hK_x : K *ᵥ x = z := by dsimp only [K, z, w]; simp only [← Matrix.mulVec_mulVec]
  have hRz : R *ᵥ z = w := by dsimp only [z]; rw [Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit), Matrix.one_mulVec]
  have hsum_split : ∑ i : n, ∑ j : n, (P i j * (x i * y j + x j * y i) - D i j * (x i * x j)) =
      2 * (x ⬝ᵥ (P *ᵥ y)) - x ⬝ᵥ (D *ᵥ x) := by
    simp only [mul_add, add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← cs_bilin_eq_sum]
    rw [show ∑ i : n, ∑ j : n, P i j * (x j * y i) = y ⬝ᵥ (P *ᵥ x) from by
      rw [cs_bilin_eq_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
      cs_symm_dotProduct hP y x]; ring
  have hPy : x ⬝ᵥ (P *ᵥ y) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) + w ⬝ᵥ u := by
    dsimp only [y]; rw [Matrix.mulVec_add, dotProduct_add, cs_symm_dotProduct hP x (B *ᵥ u)]
    congr 1; rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hDx : x ⬝ᵥ (D *ᵥ x) = 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) - w ⬝ᵥ z := by
    dsimp only [D]; rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      show x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (A *ᵥ x)) from by rw [← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        cs_symm_dotProduct hP], ← Matrix.mulVec_mulVec,
      show x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) = w ⬝ᵥ z from by
        simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        change x ⬝ᵥ (P *ᵥ (B *ᵥ z)) = w ⬝ᵥ z
        rw [cs_symm_dotProduct hP x (B *ᵥ z), dotProduct_comm, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, dotProduct_comm]]; ring
  have hRHS : (u + z) ⬝ᵥ (R *ᵥ (u + z)) = u ⬝ᵥ (R *ᵥ u) + 2 * (w ⬝ᵥ u) + w ⬝ᵥ z := by
    rw [Matrix.mulVec_add, hRz, add_dotProduct, dotProduct_add, dotProduct_add,
      cs_symm_dotProduct hR z u, hRz, dotProduct_comm u w, dotProduct_comm z w]; ring
  rw [hsum_split, hPy, hDx, hK_x, hRHS]; ring

private lemma riccati_gain_closedLoop_meas_bdd {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {T : ℝ≥0} {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {P_ric : ℝ → Matrix n n ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    {KA : ℝ} (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B))
    {KB : ℝ} (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hR_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator R))
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hP_cont : ContinuousOn P_ric (Set.Icc 0 (T : ℝ))) :
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    ∃ KP KK : ℝ, (∀ u ∈ Set.Icc (0 : ℝ) (T : ℝ), ‖P_ric u‖ ≤ KP) ∧
      StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator K_ric) ∧
      (∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖K_ric s‖ ≤ KK) ∧
      StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ A s - B s * K_ric s) ∧
      ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)),
        ‖A s - B s * K_ric s‖ ≤ max KA 0 + max KB 0 * KK := by
  intro K_ric; obtain ⟨KP, hKP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  have hBt : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ (B s)ᵀ) := by
    rw [show ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ (B s)ᵀ) =
        fun s ↦ ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B s)ᵀ from by
      ext s i j; by_cases hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hs]]
    exact (by fun_prop : Continuous (Matrix.transpose : Matrix n m ℝ → Matrix m n ℝ)
      ).comp_stronglyMeasurable hB_meas
  have hK_meas := sm_ind_mul_cs (sm_ind_mul_cs (sm_ind_inv_cs hR_meas) hBt)
    (sm_ind_contOn_cs T.coe_nonneg hP_cont)
  have hK_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖K_ric s‖ ≤ c⁻¹ * max KB 0 * max KP 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hKB, hR_symm, hR_coerc] with s hs hBs hR1 hR2
    have hBn : ‖(B s)ᵀ‖ = ‖B s‖ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (coercive_inv_props_cs hR1 hc hR2).2.2 (hBn ▸ hBs.trans (le_max_left _ _))
        (norm_nonneg _) (inv_nonneg.mpr hc.le))) ((hKP s hs).trans (le_max_left _ _))
      (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hc.le) (le_max_right _ _)))
  have hAcl_meas : StronglyMeasurable
      ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ A s - B s * K_ric s) := by
    rw [show ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ A s - B s * K_ric s) =
        ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A) -
          ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun s ↦ B s * K_ric s) from by
      ext s i j; by_cases hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hs]]
    exact hA_meas.sub (sm_ind_mul_cs hB_meas hK_meas)
  refine ⟨KP, c⁻¹ * max KB 0 * max KP 0, hKP, hK_meas, hK_bdd, hAcl_meas, ?_⟩
  filter_upwards [hKA, hKB, hK_bdd] with s hsA hsB hsK
  exact (norm_sub_le _ _).trans (add_le_add (hsA.trans (le_max_left _ _))
    ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hsB.trans (le_max_left _ _)) hsK (norm_nonneg _) (le_max_right _ _))))

private lemma brownianIntegrable_Ioc_fm_mul_sigma_cs {Ω n ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype n] [DecidableEq n] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {T t : ℝ≥0}
    (ht : t ≤ T) {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA) {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) :
    ∀ k j, BrownianIntegrable ℱ P (fun s _ ↦ if s ∈ Set.Ioc 0 t then
      (Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) * σ (s : ℝ)) k j else 0) := by
  have hΦ_c := Matrix.continuousOn_fundamentalMatrix_right (aesm_of_ind_Icc_cs hA_meas) hKA
    ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩
  obtain ⟨CΦ, hCΦ⟩ := isCompact_Icc.exists_bound_of_continuousOn hΦ_c
  have hΦ_sm := sm_ind_contOn_cs T.coe_nonneg hΦ_c
  refine fun k j ↦ brownianIntegrable_Ioc_of_le ht (K := fun u ↦
    Matrix.fundamentalMatrix A (t : ℝ) u * σ u) (fun i j ↦ ?_) k j
  have hterm (r : n) : BrownianIntegrable ℱ P (fun s ω ↦
      (if s ≤ T then Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) i r else 0) *
      (if s ≤ T then σ (s : ℝ) r j else 0)) := by
    have hsm : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator
        fun u ↦ Matrix.fundamentalMatrix A (t : ℝ) u i r) := by
      rw [show ((Set.Icc (0 : ℝ) (T : ℝ)).indicator fun u ↦
          Matrix.fundamentalMatrix A (t : ℝ) u i r) = fun u ↦
          (Set.Icc (0 : ℝ) (T : ℝ)).indicator (fun v ↦ Matrix.fundamentalMatrix A (t : ℝ) v) u i r
        from by ext u; by_cases hu : u ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hu]]
      exact ((continuous_apply r).comp (continuous_apply i)).comp_stronglyMeasurable hΦ_sm
    have hpred_f : IsStronglyPredictable ℱ
        (fun s (_ : Ω) ↦ if s ≤ T then Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) i r else 0) := by
      have hfn : (Function.uncurry fun s (_ : Ω) ↦
          if s ≤ T then Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) i r else 0) =
          fun p : ℝ≥0 × Ω ↦ ((Set.Icc (0 : ℝ) (T : ℝ)).indicator
            fun u ↦ Matrix.fundamentalMatrix A (t : ℝ) u i r) (p.1 : ℝ) := by
        ext ⟨s, _⟩; dsimp only [Function.uncurry]
        by_cases hs : s ≤ T <;>
          simp [hs, Set.indicator, Set.mem_Icc, s.coe_nonneg, NNReal.coe_le_coe]
      change StronglyMeasurable[ℱ.predictable] _
      rw [hfn]
      exact hsm.comp_measurable (NNReal.continuous_coe.measurable.comp
        (Filtration.measurable_fst_predictable ℱ))
    have hpred := hpred_f.mul (hσ_bi r j).isStronglyPredictable
    refine ⟨hpred, fun S ↦ (((hσ_bi r j).memLp S).const_mul (max CΦ 0)).mono
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable (.of_forall fun ⟨s, ω⟩ ↦ ?_)⟩
    dsimp only [Function.uncurry]; rw [norm_mul, norm_mul, Real.norm_of_nonneg (le_max_right CΦ 0)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hs : s ≤ T
    · simp only [hs, ↓reduceIte, Real.norm_eq_abs]
      exact ((Matrix.norm_apply_le_l2_opNorm (Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ)) i r).trans
        (hCΦ (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩)).trans (le_max_left _ _)
    · simp only [hs, ↓reduceIte, norm_zero]; exact le_max_right _ _
  have hsum : ∀ S : Finset n, BrownianIntegrable ℱ P (fun s ω ↦ ∑ r ∈ S,
      (if s ≤ T then Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) i r else 0) *
      (if s ≤ T then σ (s : ℝ) r j else 0)) := by
    classical
    refine Finset.induction ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩ fun r S h ih ↦ ?_
    simp_rw [Finset.sum_insert h]; exact (hterm r).add ih
  rw [show (fun s (_ : Ω) ↦ if s ≤ T then (Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *
        σ (s : ℝ)) i j else 0) = fun s ω ↦ ∑ r : n,
      (if s ≤ T then Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) i r else 0) *
      (if s ≤ T then σ (s : ℝ) r j else 0) from by
    ext s _; by_cases hs : s ≤ T <;> simp [hs, Matrix.mul_apply]]
  exact hsum Finset.univ

end PrivateCSHelpers

section CovarianceSteeringTheorems
open scoped Matrix.Norms.L2Operator
variable {Ω n m ι : Type*} {mΩ : MeasurableSpace Ω}

/-- **Indefinite-gain completion of squares for covariance steering** on $[0, T]$. -/
theorem covarianceSteering_completion_of_squares
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)} {U : ℝ≥0 → Ω → (m → ℝ)}
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {σ : ℝ → Matrix n ι ℝ} {P_ric : ℝ → Matrix n n ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A)) {KA : ℝ}
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : AEStronglyMeasurable B (volume.restrict (Set.Icc 0 (T : ℝ)))) {KB : ℝ}
    (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hR_meas : AEStronglyMeasurable R (volume.restrict (Set.Icc 0 (T : ℝ)))) {KR : ℝ}
    (hKR : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖R u‖ ≤ KR)
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hP_ric : Matrix.IsCovarianceRiccati A B R (T : ℝ) P_ric)
    (hU : IsPredictableL2ProcessOn ℱ P T U)
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ) :
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    covarianceSteeringCost P T R U =
      (∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P) - (∫ ω, X T ω ⬝ᵥ (P_ric (T : ℝ) *ᵥ X T ω) ∂P) +
        (∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume) +
        ∫ ω, (∫ s in Set.Ioc 0 T, (U s ω + K_ric (s : ℝ) *ᵥ X s ω) ⬝ᵥ
          (R (s : ℝ) *ᵥ (U s ω + K_ric (s : ℝ) *ᵥ X s ω)) ∂nnvolume) ∂P := by
  intro K_ric
  rcases isLinearItoProcessOn_iff.mp hX with ⟨hX₀, hX_pred, _, hX_lp, hBU_pred, hσ_bi, _⟩
  rcases Matrix.isCovarianceRiccati_iff.mp hP_ric with ⟨hP_cont, hP_symm, hP_int⟩
  let D s := (A s)ᵀ * P_ric s + P_ric s * A s - P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s
  let d : ℝ≥0 → Ω → (n → ℝ) := fun s ω ↦ A (s : ℝ) *ᵥ X s ω + B (s : ℝ) *ᵥ U s ω
  have hA_ae := aesm_of_ind_Icc_cs hA_meas
  obtain ⟨KP, hKP⟩ := isCompact_Icc.exists_bound_of_continuousOn hP_cont
  have hKP_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖P_ric s‖ ≤ KP :=
    (ae_restrict_mem measurableSet_Icc).mono hKP
  have hK_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)),
      ‖K_ric s‖ ≤ c⁻¹ * max KB 0 * max KP 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hKB, hR_symm, hR_coerc] with s hs hBs hR1 hR2
    have hBn : ‖(B s)ᵀ‖ = ‖B s‖ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (coercive_inv_props_cs hR1 hc hR2).2.2 (hBn ▸ hBs.trans (le_max_left _ _))
        (norm_nonneg _) (inv_nonneg.mpr hc.le))) ((hKP s hs).trans (le_max_left _ _))
      (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hc.le) (le_max_right _ _)))
  have hP_meas := hP_cont.aestronglyMeasurable (μ := volume) measurableSet_Icc
  have hK_aesm := cont_mat_mul_cs.comp_aestronglyMeasurable
    ((cont_mat_mul_cs.comp_aestronglyMeasurable ((aesm_mat_inv_cs hR_meas).prodMk
      ((by fun_prop : Continuous (Matrix.transpose : Matrix n m ℝ → Matrix m n ℝ)
        ).comp_aestronglyMeasurable hB_meas))).prodMk hP_meas)
  have hD_meas : AEStronglyMeasurable D (volume.restrict (Set.Icc 0 (T : ℝ))) :=
    (((cont_mat_mul_cs.comp_aestronglyMeasurable (((by fun_prop : Continuous
        (Matrix.transpose : Matrix n n ℝ → Matrix n n ℝ)).comp_aestronglyMeasurable hA_ae
      ).prodMk hP_meas)).add (cont_mat_mul_cs.comp_aestronglyMeasurable
        (hP_meas.prodMk hA_ae))).sub (cont_mat_mul_cs.comp_aestronglyMeasurable
      ((cont_mat_mul_cs.comp_aestronglyMeasurable (hP_meas.prodMk hB_meas)).prodMk hK_aesm))).congr
      (.of_forall fun s ↦ by simp only [Pi.sub_apply, Pi.add_apply, D, Matrix.mul_assoc])
  let KD := (max KA 0 * max KP 0 + max KP 0 * max KA 0) +
    max KP 0 * max KB 0 * (c⁻¹ * max KB 0 * max KP 0)
  have hD_bdd : ∀ᵐ s ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖D s‖ ≤ KD := by
    filter_upwards [hKA, hKB, hKP_ae, hK_bdd] with s hsA hsB hsP hsK
    have hA_le := hsA.trans (le_max_left _ 0); have hP_le := hsP.trans (le_max_left _ 0)
    have hAn : ‖(A s)ᵀ‖ = ‖A s‖ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    have h2 : ‖P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s‖ ≤
        max KP 0 * max KB 0 * (c⁻¹ * max KB 0 * max KP 0) := by
      rw [show P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s = P_ric s * B s * K_ric s by
        simp only [K_ric, Matrix.mul_assoc]]
      exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hP_le (hsB.trans (le_max_left _ 0)) (norm_nonneg _) (le_max_right _ _)))
        hsK (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _)))
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hAn ▸ hA_le) hP_le (norm_nonneg _)
        (le_max_right _ _)))
      ((Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hP_le hA_le (norm_nonneg _) (le_max_right _ _))))) h2)
  have hD_int_Icc : IntegrableOn D (Set.Icc 0 (T : ℝ)) := Integrable.mono'
    (integrableOn_const (C := max KD 0) isCompact_Icc.measure_lt_top.ne) hD_meas
    (hD_bdd.mono fun _ h ↦ h.trans (le_max_left _ _))
  have hP_entry_eq (i j : n) (t : ℝ≥0) (ht : t ≤ T) :
      P_ric (t : ℝ) i j = P_ric 0 i j + ∫ s in Set.Ioc 0 t, (-D (s : ℝ) i j) ∂nnvolume := by
    have hDt : IntervalIntegrable (fun s ↦ -D s) volume 0 (t : ℝ) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr (hD_int_Icc.mono_set
        (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr ht))))).neg
    have hPij := congrArg (fun M : Matrix n n ℝ ↦ M i j)
      (hP_int (t : ℝ) ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩)
    rw [Matrix.add_apply] at hPij; change _ = P_ric 0 i j + _
    rw [hPij, show (∫ s in (0 : ℝ)..(t : ℝ), -((A s)ᵀ * P_ric s + P_ric s * A s -
          P_ric s * B s * (R s)⁻¹ * (B s)ᵀ * P_ric s)) i j =
        (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
          (∫ s in (0 : ℝ)..(t : ℝ), (-D s)) from rfl,
      ← (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.intervalIntegral_comp_comm hDt,
      ← NNReal.coe_zero, intervalIntegral_toNNReal_cs zero_le]; rfl
  have hX_min (i : n) := hX.isMultiItoProcess_min hW_cont hA_meas hKA i
  let m_cov (i j : n) (t : ℝ≥0) : ℝ := ∫ ω, X (min t T) ω i * X (min t T) ω j ∂P
  let f_cov (i j : n) (s : ℝ≥0) : ℝ :=
    ∫ ω, (X s ω i * d s ω j + X s ω j * d s ω i + ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k) ∂P
  have hm0_eq (i j : n) : m_cov i j 0 = ∫ ω, X₀ ω i * X₀ ω j ∂P := by
    dsimp only [m_cov]; rw [min_eq_left zero_le]
    exact integral_congr_ae ((hX.zero_ae_eq hW_cont).mono fun ω hω ↦ by dsimp only; rw [hω])
  have hm_eq (i j : n) (t : ℝ≥0) (ht : t ≤ T) :
      m_cov i j t = m_cov i j 0 + ∫ s in Set.Ioc 0 t, f_cov i j s ∂nnvolume := by
    have hibp := (hX_min i).integral_mul_sub_eq_time_omega hW_cont hW_orth (hX_min j) t
    change m_cov i j t - (∫ ω, X₀ ω i * X₀ ω j ∂P) = _ at hibp
    rw [← hm0_eq i j, setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      simp only [min_eq_left (hs.2.trans ht),
        ite_eq_left_iff.mpr fun h ↦ absurd (hs.2.trans ht) h]; rfl] at hibp; linarith
  have hX_prod := fun i ↦ predL2_memLp_coord_cs hX_pred i
  have hd_prod (i : n) : MemLp (fun p : ℝ≥0 × Ω ↦ d p.1 p.2 i) 2 ((timeMeasure T).prod P) :=
    (memLp_mulVec_bdd_cs (P := P) hA_ae hKA hX_prod i).add (predL2_memLp_coord_cs hBU_pred i)
  have htr_term_int (i j : n) : IntegrableOn
      (fun s : ℝ≥0 ↦ P_ric (s : ℝ) i j * ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k)
      (Set.Ioc 0 T) nnvolume := by
    obtain ⟨ω₀, _⟩ := nonempty_of_measure_ne_zero (μ := P) (s := Set.univ) (by simp)
    have hσ_lp (a : n) (k : ι) :
        MemLp (fun s : ℝ≥0 ↦ σ (s : ℝ) a k) 2 (nnvolume.restrict (Set.Ioc 0 T)) := by
      have hH := (hσ_bi a k).memLp T; rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] at hH
      have hsq : Integrable (fun s : ℝ≥0 ↦ (if s ≤ T then σ (s : ℝ) a k else 0) ^ 2)
          (nnvolume.restrict (Set.Ioc 0 T)) := by
        rw [← timeMeasure_eq_nnvolume_cs]
        exact hH.integrable_sq.integral_prod_left.congr (.of_forall fun s ↦ by
          simp [Function.uncurry, integral_const, probReal_univ])
      exact ((memLp_two_iff_integrable_sq (((hσ_bi a k).isStronglyPredictable.mono
        ℱ.predictable_le_prod |>.comp_measurable
        (measurable_id.prodMk (measurable_const (a := ω₀)))).aestronglyMeasurable)).mpr hsq
        ).ae_eq ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h)
    refine (integrable_finsetSum Finset.univ fun k _ ↦
        (hσ_lp i k).integrable_mul (hσ_lp j k)).bdd_mul (c := max KP 0)
      (aesm_coe_nnvolume_Ioc_cs ((continuousOn_pi.mp (continuousOn_pi.mp hP_cont i)
        j).aestronglyMeasurable (μ := volume) measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ((Matrix.norm_apply_le_l2_opNorm (P_ric (s : ℝ)) i j).trans
      (hKP (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩)).trans (le_max_left _ 0)
  let c_cov (i j : n) (s : ℝ≥0) : ℝ :=
    P_ric (s : ℝ) i j * ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k
  let g_ibp (i j : n) (p : ℝ≥0 × Ω) : ℝ :=
    P_ric (p.1 : ℝ) i j * (X p.1 p.2 i * d p.1 p.2 j + X p.1 p.2 j * d p.1 p.2 i) -
      D (p.1 : ℝ) i j * (X p.1 p.2 i * X p.1 p.2 j)
  have hg_int (i j : n) : Integrable (g_ibp i j) ((timeMeasure T).prod P) :=
    ((((hX_prod i).integrable_mul (hd_prod j)).add ((hX_prod j).integrable_mul (hd_prod i))).bdd_mul
      ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M i j).comp_aestronglyMeasurable
        (aesm_fst_prod_cs (P := P) hP_meas))
      ((ae_fst_prod_Icc_cs (P := P) hKP_ae).mono fun p hp ↦
        (Matrix.norm_apply_le_l2_opNorm (P_ric (p.1 : ℝ)) i j).trans hp)).sub
      (((hX_prod i).integrable_mul (hX_prod j)).bdd_mul
        ((by fun_prop : Continuous fun M : Matrix n n ℝ ↦ M i j).comp_aestronglyMeasurable
          (aesm_fst_prod_cs (P := P) hD_meas))
        ((ae_fst_prod_Icc_cs (P := P) hD_bdd).mono fun p hp ↦
          (Matrix.norm_apply_le_l2_opNorm (D (p.1 : ℝ)) i j).trans hp))
  have hibp_ij (i j : n) : P_ric (T : ℝ) i j * m_cov i j T - P_ric 0 i j * m_cov i j 0 =
      (∫ s in Set.Ioc 0 T, c_cov i j s ∂nnvolume) +
        ∫ p, g_ibp i j p ∂((timeMeasure T).prod P) := by
    have hdp_int : Integrable (fun s : ℝ≥0 ↦ -D (s : ℝ) i j) (nnvolume.restrict (Set.Ioc 0 T)) :=
      ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integrable_comp
        (Integrable.mono' (integrableOn_const (C := max KD 0)
          (by rw [TauCeti.nnvolume_Ioc]; exact ENNReal.coe_lt_top.ne))
          (aesm_coe_nnvolume_Ioc_cs hD_meas)
          ((ae_nnvolume_Ioc_cs hD_bdd).mono fun _ h ↦ h.trans (le_max_left _ _)))).neg
    have hf_int : Integrable (f_cov i j) (nnvolume.restrict (Set.Ioc 0 T)) := by
      have hraw := ((hX_min i).integrable_ibp_integrand hW_cont (hX_min j) T).integral_prod_left
      rw [timeMeasure_eq_nnvolume_cs] at hraw
      exact hraw.congr ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ integral_congr_ae
        (.of_forall fun ω ↦ by
          simp only [min_eq_left hs.2, ite_eq_left_iff.mpr (absurd hs.2)]; rfl))
    have hibp := nnvolume_Ioc_ibp_scalar_cs hdp_int hf_int (hP_entry_eq i j) (hm_eq i j)
    have h1 := (((hX_prod i).integrable_mul (hd_prod j)).add
      ((hX_prod j).integrable_mul (hd_prod i))).prod_right_ae
    have h2 := ((hX_prod i).integrable_mul (hX_prod j)).prod_right_ae
    rw [timeMeasure_eq_nnvolume_cs] at h1 h2
    have hcongr : (fun s : ℝ≥0 ↦
          P_ric (s : ℝ) i j * f_cov i j s + (-D (s : ℝ) i j) * m_cov i j s) =ᵐ[
          nnvolume.restrict (Set.Ioc 0 T)] fun s ↦ c_cov i j s + ∫ ω, g_ibp i j (s, ω) ∂P := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h1.and h2] with s hs ⟨hω1, hω2⟩
      have hω1' : Integrable (fun ω ↦ X s ω i * d s ω j + X s ω j * d s ω i) P := hω1
      have hω2' : Integrable (fun ω ↦ X s ω i * X s ω j) P := hω2
      have hf_eq : f_cov i j s = (∫ ω, (X s ω i * d s ω j + X s ω j * d s ω i) ∂P) +
          ∑ k : ι, σ (s : ℝ) i k * σ (s : ℝ) j k := by
        dsimp only [f_cov]
        rw [integral_add hω1' (integrable_const _), integral_const, probReal_univ, one_smul]
      have hg_eq : ∫ ω, g_ibp i j (s, ω) ∂P =
          P_ric (s : ℝ) i j * (∫ ω, (X s ω i * d s ω j + X s ω j * d s ω i) ∂P) -
            D (s : ℝ) i j * (∫ ω, X s ω i * X s ω j ∂P) := by
        dsimp only [g_ibp]; rw [integral_sub (hω1'.const_mul _) (hω2'.const_mul _),
          integral_const_mul, integral_const_mul]
      dsimp only [c_cov, m_cov]; rw [min_eq_left hs.2, hf_eq, hg_eq]; ring
    rw [NNReal.coe_zero] at hibp
    rw [hibp, integral_congr_ae hcongr, integral_add (htr_term_int i j)
      (by simpa only [timeMeasure_eq_nnvolume_cs] using (hg_int i j).integral_prod_left),
      integral_prod _ (hg_int i j), timeMeasure_eq_nnvolume_cs]
  have hsum_quad {Y : Ω → (n → ℝ)} (hY : ∀ i, MemLp (fun ω ↦ Y ω i) 2 P) (M : Matrix n n ℝ) :
      ∑ i : n, ∑ j : n, M i j * ∫ ω, Y ω i * Y ω j ∂P = ∫ ω, Y ω ⬝ᵥ (M *ᵥ Y ω) ∂P := by
    rw [integral_dotProduct_mulVec_eq_trace_vecSecondMoment M hY, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, vecSecondMoment_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [mul_comm (Y _ j)]
  have hterm_eq : ∑ i : n, ∑ j : n, P_ric (T : ℝ) i j * m_cov i j T =
      ∫ ω, X T ω ⬝ᵥ (P_ric (T : ℝ) *ᵥ X T ω) ∂P := by
    simpa only [m_cov, min_self] using hsum_quad (hX_lp T le_rfl) (P_ric (T : ℝ))
  have hinit_eq : ∑ i : n, ∑ j : n, P_ric 0 i j * m_cov i j 0 =
      ∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P := by
    simp_rw [hm0_eq]; exact hsum_quad (fun i ↦ (hX₀ i).2) (P_ric 0)
  have htr_sum : ∑ i : n, ∑ j : n, (∫ s in Set.Ioc 0 T, c_cov i j s ∂nnvolume) =
      ∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume := by
    rw [Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum Finset.univ fun j _ ↦ htr_term_int i j).symm,
      ← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ htr_term_int i j]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg_sum_int := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j
  have hg_sum : ∑ i : n, ∑ j : n, (∫ p, g_ibp i j p ∂((timeMeasure T).prod P)) =
      ∫ p, (∑ i : n, ∑ j : n, g_ibp i j p) ∂((timeMeasure T).prod P) := by
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hg_int i j).symm]
    exact (integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hg_int i j).symm
  have hibp_tot : (∫ ω, X T ω ⬝ᵥ (P_ric (T : ℝ) *ᵥ X T ω) ∂P) -
        (∫ ω, X₀ ω ⬝ᵥ (P_ric 0 *ᵥ X₀ ω) ∂P) =
      (∫ s in Set.Ioc 0 T, ((σ (s : ℝ))ᵀ * P_ric (s : ℝ) * σ (s : ℝ)).trace ∂nnvolume) +
        ∫ p, (∑ i : n, ∑ j : n, g_ibp i j p) ∂((timeMeasure T).prod P) := by
    rw [← hterm_eq, ← hinit_eq, ← htr_sum, ← hg_sum, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hibp_ij, Finset.sum_add_distrib]
  have hU_prod := fun j ↦ predL2_memLp_coord_cs hU j
  have hquad_int := integrable_bilinForm_prod_cs hU_prod hU_prod hR_meas hKR
  have hcomp_int := integrable_bilinForm_prod_cs
    (Z₁ := fun s ω ↦ U s ω + K_ric (s : ℝ) *ᵥ X s ω)
    (Z₂ := fun s ω ↦ U s ω + K_ric (s : ℝ) *ᵥ X s ω)
    (fun j ↦ (hU_prod j).add (memLp_mulVec_bdd_cs (P := P) hK_aesm hK_bdd hX_prod j))
    (fun j ↦ (hU_prod j).add (memLp_mulVec_bdd_cs (P := P) hK_aesm hK_bdd hX_prod j)) hR_meas hKR
  have hpw : (fun p : ℝ≥0 × Ω ↦ U p.1 p.2 ⬝ᵥ (R (p.1 : ℝ) *ᵥ U p.1 p.2) +
      ∑ i : n, ∑ j : n, g_ibp i j p) =ᵐ[(timeMeasure T).prod P]
      fun p ↦ (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2) ⬝ᵥ
        (R (p.1 : ℝ) *ᵥ (U p.1 p.2 + K_ric (p.1 : ℝ) *ᵥ X p.1 p.2)) :=
    (ae_fst_prod_Icc_cs (P := P) (p := fun s ↦ IsUnit (R s) ∧ (R s).IsSymm ∧ (P_ric s).IsSymm)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc, hR_symm, hR_coerc] with s hs hR1 hR2
          exact ⟨(coercive_inv_props_cs hR1 hc hR2).2.1, hR1, hP_symm s hs⟩)).mono fun p hp ↦
      cs_completion_pointwise hp.2.2 hp.2.1 hp.1 (X p.1 p.2) (U p.1 p.2)
  rw [covarianceSteeringCost_def, integral_prod_timeMeasure_cs hquad_int,
    integral_prod_timeMeasure_cs hcomp_int, ← integral_congr_ae hpw,
    integral_add hquad_int hg_sum_int]
  linarith [hibp_tot]

/-- **Closed-loop admissibility of the covariance-steering Riccati feedback synthesis**. -/
theorem isLinearItoProcessOn_covarianceRiccati_closedLoop
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [SFinite P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0} {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {σ : ℝ → Matrix n ι ℝ} {P_ric : ℝ → Matrix n n ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A)) {KA : ℝ}
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B)) {KB : ℝ}
    (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hR_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator R))
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hP_cont : ContinuousOn P_ric (Set.Icc 0 (T : ℝ)))
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0)) :
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    let X_opt := linearItoVariation hW T X₀ (fun s ↦ A s - B s * K_ric s) 0 σ
    let U_opt : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X_opt s ω)
    IsPredictableL2ProcessOn ℱ P T U_opt ∧
      IsLinearItoProcessOn ℱ W P hW T X_opt X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U_opt s ω) σ := by
  intro K_ric X_opt U_opt
  obtain ⟨_, KK, _, hK_meas, hK_bdd, hAcl_meas, hAcl_bdd⟩ := riccati_gain_closedLoop_meas_bdd
    hA_meas hKA hB_meas hKB hR_meas hR_symm hc hR_coerc hP_cont
  have hX_cl := isLinearItoProcessOn_linearItoVariation (hW := hW) hW_cont hX₀ hAcl_meas hAcl_bdd
    (IsPredictableL2ProcessOn.zero ℱ P T) hσ_bi
  have hU_opt := ((isLinearItoProcessOn_iff.mp hX_cl).2.1.mulVec_of_bounded hK_meas hK_bdd).neg
  have hK_neg_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator (-K_ric)) := by
    rw [show ((Set.Icc (0 : ℝ) (T : ℝ)).indicator (-K_ric)) =
        -((Set.Icc (0 : ℝ) (T : ℝ)).indicator K_ric) from by
      ext s i j; by_cases hs : s ∈ Set.Icc (0 : ℝ) (T : ℝ) <;> simp [hs]]
    exact hK_meas.neg
  have hopen := (isLinearItoProcessOn_closedLoop_iff (hW := hW) (X₀ := X₀) (A := A) (g := 0)
    (σ := σ) hB_meas hKB hK_neg_meas
    (hK_bdd.mono fun s hs ↦ by simpa only [Pi.neg_apply, norm_neg] using hs)).mpr
      (by simpa only [Pi.neg_apply, Matrix.mul_neg, ← sub_eq_add_neg] using hX_cl)
  simp only [Pi.neg_apply, Matrix.neg_mulVec, Pi.zero_apply, add_zero] at hopen
  exact ⟨hU_opt, hopen⟩

private lemma cs_cost_sub_opt_eq [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Fintype ι] {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)}
    {X₀ : Ω → (n → ℝ)} {U : ℝ≥0 → Ω → (m → ℝ)} {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ}
    {R : ℝ → Matrix m m ℝ} {σ : ℝ → Matrix n ι ℝ} {P_ric : ℝ → Matrix n n ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A)) {KA : ℝ}
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B)) {KB : ℝ}
    (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hR_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator R)) {KR : ℝ}
    (hKR : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖R u‖ ≤ KR)
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hP_ric : Matrix.IsCovarianceRiccati A B R (T : ℝ) P_ric)
    (hU : IsPredictableL2ProcessOn ℱ P T U)
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ)
    (hm_eq : vecMean P (X T) = vecMean P
      (linearItoVariation hW T X₀ (fun s ↦ A s - B s * ((R s)⁻¹ * (B s)ᵀ * P_ric s)) 0 σ T))
    (hcov_eq : vecCov P (X T) = vecCov P
      (linearItoVariation hW T X₀ (fun s ↦ A s - B s * ((R s)⁻¹ * (B s)ᵀ * P_ric s)) 0 σ T)) :
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    let X_opt := linearItoVariation hW T X₀ (fun s ↦ A s - B s * K_ric s) 0 σ
    let U_opt : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X_opt s ω)
    covarianceSteeringCost P T R U - covarianceSteeringCost P T R U_opt =
      ∫ ω, (∫ s in Set.Ioc 0 T, (U s ω + K_ric (s : ℝ) *ᵥ X s ω) ⬝ᵥ
        (R (s : ℝ) *ᵥ (U s ω + K_ric (s : ℝ) *ᵥ X s ω)) ∂nnvolume) ∂P := by
  intro K_ric X_opt U_opt
  rcases isLinearItoProcessOn_iff.mp hX with ⟨hX₀, _, _, hX_lp, _, hσ_bi, _⟩
  obtain ⟨hU_opt, hX_opt⟩ := isLinearItoProcessOn_covarianceRiccati_closedLoop hW_cont hX₀
    hA_meas hKA hB_meas hKB hR_meas hR_symm hc hR_coerc hP_ric.1 hσ_bi
  have hcomp_opt := covarianceSteering_completion_of_squares hW_cont hW_orth hA_meas hKA
    (aesm_of_ind_Icc_cs hB_meas) hKB (aesm_of_ind_Icc_cs hR_meas) hKR hR_symm hc
    hR_coerc hP_ric hU_opt hX_opt
  have hcomp_U := covarianceSteering_completion_of_squares hW_cont hW_orth hA_meas hKA
    (aesm_of_ind_Icc_cs hB_meas) hKB (aesm_of_ind_Icc_cs hR_meas) hKR hR_symm hc
    hR_coerc hP_ric hU hX
  have hres0 : ∫ ω, (∫ s in Set.Ioc 0 T, (U_opt s ω + K_ric (s : ℝ) *ᵥ X_opt s ω) ⬝ᵥ
      (R (s : ℝ) *ᵥ (U_opt s ω + K_ric (s : ℝ) *ᵥ X_opt s ω)) ∂nnvolume) ∂P = 0 := by
    simp only [show ∀ s ω, U_opt s ω + K_ric (s : ℝ) *ᵥ X_opt s ω = 0 from
      fun _ _ ↦ neg_add_cancel _, Matrix.mulVec_zero, dotProduct_zero, integral_zero]
  have hterm_eq : ∫ ω, X T ω ⬝ᵥ (P_ric (T : ℝ) *ᵥ X T ω) ∂P =
      ∫ ω, X_opt T ω ⬝ᵥ (P_ric (T : ℝ) *ᵥ X_opt T ω) ∂P := by
    rw [integral_dotProduct_mulVec_eq_trace_add (P_ric (T : ℝ)) (hX_lp T le_rfl),
      integral_dotProduct_mulVec_eq_trace_add (P_ric (T : ℝ))
        ((isLinearItoProcessOn_iff.mp hX_opt).2.2.2.1 T le_rfl), hm_eq, hcov_eq]
  dsimp only [K_ric, X_opt, U_opt] at hcomp_opt hcomp_U hres0 hterm_eq ⊢; linarith

/-- **Global optimality of the covariance-steering Riccati feedback control**. -/
theorem covarianceSteering_feedback_optimal
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)} {U : ℝ≥0 → Ω → (m → ℝ)}
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {σ : ℝ → Matrix n ι ℝ} {P_ric : ℝ → Matrix n n ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A)) {KA : ℝ}
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B)) {KB : ℝ}
    (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hR_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator R)) {KR : ℝ}
    (hKR : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖R u‖ ≤ KR)
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hP_ric : Matrix.IsCovarianceRiccati A B R (T : ℝ) P_ric)
    (hU : IsPredictableL2ProcessOn ℱ P T U)
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ)
    (hm_eq : vecMean P (X T) = vecMean P
      (linearItoVariation hW T X₀ (fun s ↦ A s - B s * ((R s)⁻¹ * (B s)ᵀ * P_ric s)) 0 σ T))
    (hcov_eq : vecCov P (X T) = vecCov P
      (linearItoVariation hW T X₀ (fun s ↦ A s - B s * ((R s)⁻¹ * (B s)ᵀ * P_ric s)) 0 σ T)) :
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    let X_opt := linearItoVariation hW T X₀ (fun s ↦ A s - B s * K_ric s) 0 σ
    let U_opt : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X_opt s ω)
    covarianceSteeringCost P T R U_opt ≤ covarianceSteeringCost P T R U := by
  intro K_ric X_opt U_opt
  have hdiff := cs_cost_sub_opt_eq hW_cont hW_orth hA_meas hKA hB_meas hKB hR_meas hKR
    hR_symm hc hR_coerc hP_ric hU hX hm_eq hcov_eq
  have hR_psd : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).PosSemidef :=
    hR_coerc.mono fun u hu ↦ by
      rw [show R u = (R u - c • 1) + c • 1 by abel]; exact hu.add (Matrix.PosSemidef.one.smul hc.le)
  have hres_nn : 0 ≤ ∫ ω, (∫ s in Set.Ioc 0 T, (U s ω + K_ric (s : ℝ) *ᵥ X s ω) ⬝ᵥ
      (R (s : ℝ) *ᵥ (U s ω + K_ric (s : ℝ) *ᵥ X s ω)) ∂nnvolume) ∂P :=
    integral_nonneg_of_ae (.of_forall fun ω ↦ integral_nonneg_of_ae
      ((ae_nnvolume_Ioc_cs hR_psd).mono fun s hsR ↦
        hsR.dotProduct_mulVec_nonneg (U s ω + K_ric (s : ℝ) *ᵥ X s ω)))
  dsimp only [K_ric, X_opt, U_opt] at hdiff hres_nn ⊢; linarith

/-- **Uniqueness of the covariance-steering Riccati optimal control and state**. -/
theorem covarianceSteering_feedback_unique
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {T : ℝ≥0} {X : ℝ≥0 → Ω → (n → ℝ)} {X₀ : Ω → (n → ℝ)} {U : ℝ≥0 → Ω → (m → ℝ)}
    {A : ℝ → Matrix n n ℝ} {B : ℝ → Matrix n m ℝ} {R : ℝ → Matrix m m ℝ}
    {σ : ℝ → Matrix n ι ℝ} {P_ric : ℝ → Matrix n n ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A)) {KA : ℝ}
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    (hB_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator B)) {KB : ℝ}
    (hKB : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖B u‖ ≤ KB)
    (hR_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator R)) {KR : ℝ}
    (hKR : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖R u‖ ≤ KR)
    (hR_symm : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u).IsSymm) {c : ℝ} (hc : 0 < c)
    (hR_coerc : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), (R u - c • 1).PosSemidef)
    (hP_ric : Matrix.IsCovarianceRiccati A B R (T : ℝ) P_ric)
    (hU : IsPredictableL2ProcessOn ℱ P T U)
    (hX : IsLinearItoProcessOn ℱ W P hW T X X₀ A (fun s ω ↦ B (s : ℝ) *ᵥ U s ω) σ)
    (hm_eq : vecMean P (X T) = vecMean P
      (linearItoVariation hW T X₀ (fun s ↦ A s - B s * ((R s)⁻¹ * (B s)ᵀ * P_ric s)) 0 σ T))
    (hcov_eq : vecCov P (X T) = vecCov P
      (linearItoVariation hW T X₀ (fun s ↦ A s - B s * ((R s)⁻¹ * (B s)ᵀ * P_ric s)) 0 σ T))
    (hcost_eq : covarianceSteeringCost P T R U = covarianceSteeringCost P T R
      (fun s ω ↦ -(((R (s : ℝ))⁻¹ * (B (s : ℝ))ᵀ * P_ric (s : ℝ)) *ᵥ
        linearItoVariation hW T X₀
          (fun u ↦ A u - B u * ((R u)⁻¹ * (B u)ᵀ * P_ric u)) 0 σ s ω))) :
    let K_ric : ℝ → Matrix m n ℝ := fun s ↦ (R s)⁻¹ * (B s)ᵀ * P_ric s
    let X_opt := linearItoVariation hW T X₀ (fun s ↦ A s - B s * K_ric s) 0 σ
    let U_opt : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X_opt s ω)
    Function.uncurry U =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X s ω)) ∧
      (∀ᵐ ω ∂P, ∀ t ≤ T, X t ω = X_opt t ω) ∧
      Function.uncurry U =ᵐ[(timeMeasure T).prod P] Function.uncurry U_opt := by
  intro K_ric X_opt U_opt
  rcases isLinearItoProcessOn_iff.mp hX with ⟨hX₀, hX_pred, hX_cont, hX_lp, _, hσ_bi, hX_sde⟩
  have hdiff := cs_cost_sub_opt_eq hW_cont hW_orth hA_meas hKA hB_meas hKB hR_meas hKR
    hR_symm hc hR_coerc hP_ric hU hX hm_eq hcov_eq
  have hquad0 : ∫ ω, (∫ s in Set.Ioc 0 T, (U s ω + K_ric (s : ℝ) *ᵥ X s ω) ⬝ᵥ
      (R (s : ℝ) *ᵥ (U s ω + K_ric (s : ℝ) *ᵥ X s ω)) ∂nnvolume) ∂P = 0 := by
    dsimp only [K_ric, X_opt, U_opt] at hdiff hcost_eq ⊢; linarith
  obtain ⟨_, _, _, hK_meas, hK_bdd, hAcl_meas, hAcl_bdd⟩ := riccati_gain_closedLoop_meas_bdd
    hA_meas hKA hB_meas hKB hR_meas hR_symm hc hR_coerc hP_ric.1
  let Z : ℝ≥0 → Ω → (m → ℝ) := fun s ω ↦ U s ω + K_ric (s : ℝ) *ᵥ X s ω
  have hZ_lp (j : m) : MemLp (fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 j) 2 ((timeMeasure T).prod P) :=
    (predL2_memLp_coord_cs hU j).add (memLp_mulVec_bdd_cs (P := P)
      (aesm_of_ind_Icc_cs hK_meas) hK_bdd (fun i ↦ predL2_memLp_coord_cs hX_pred i) j)
  have hcomp_int := integrable_bilinForm_prod_cs hZ_lp hZ_lp (aesm_of_ind_Icc_cs hR_meas) hKR
  have hfub : ∫ p, Z p.1 p.2 ⬝ᵥ (R (p.1 : ℝ) *ᵥ Z p.1 p.2) ∂((timeMeasure T).prod P) = 0 := by
    rw [← integral_prod_timeMeasure_cs hcomp_int]; exact hquad0
  have hR_coerc_prod := ae_fst_prod_Icc_cs (P := P) hR_coerc
  have hcoerc_le (M : Matrix m m ℝ) (hM : (M - c • 1).PosSemidef) (v : m → ℝ) :
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h; linarith
  have hZ_ae_zero : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), Z p.1 p.2 = 0 := by
    have hnn : 0 ≤ᵐ[(timeMeasure T).prod P]
        fun p : ℝ≥0 × Ω ↦ Z p.1 p.2 ⬝ᵥ (R (p.1 : ℝ) *ᵥ Z p.1 p.2) :=
      hR_coerc_prod.mono fun p hp ↦ (mul_nonneg hc.le
        (Finset.sum_nonneg fun (i : m) _ ↦ mul_self_nonneg (Z p.1 p.2 i))).trans
        (hcoerc_le _ hp _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hcomp_int).mp hfub, hR_coerc_prod]
      with p hp0 hpR
    simp only [Pi.zero_apply] at hp0
    have hle := hcoerc_le _ hpR (Z p.1 p.2); rw [hp0] at hle
    exact dotProduct_self_eq_zero.mp (le_antisymm (by nlinarith [hc])
      (Finset.sum_nonneg fun (i : m) _ ↦ mul_self_nonneg (Z p.1 p.2 i)))
  have hU_eq_KX : Function.uncurry U =ᵐ[(timeMeasure T).prod P]
      Function.uncurry fun s ω ↦ -(K_ric (s : ℝ) *ᵥ X s ω) :=
    hZ_ae_zero.mono fun ⟨_, _⟩ hz ↦ add_eq_zero_iff_eq_neg.mp hz
  have : SFinite (timeMeasure T) := by rw [timeMeasure_eq_nnvolume_cs]; infer_instance
  have hZsq_zero_ω : ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)), Z s ω = 0 := by
    rw [← timeMeasure_eq_nnvolume_cs]
    exact Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hZ_ae_zero)
  have hX_as_cl : IsLinearItoProcessOn ℱ W P hW T X X₀ (fun s ↦ A s - B s * K_ric s) 0 σ := by
    refine isLinearItoProcessOn_iff.mpr
      ⟨hX₀, hX_pred, hX_cont, hX_lp, IsPredictableL2ProcessOn.zero ℱ P T, hσ_bi, fun t ht i ↦ ?_⟩
    filter_upwards [hX_sde t ht i, hZsq_zero_ω] with ω hω_sde hω_Z
    rw [hω_sde]; congr 1; congr 1
    refine integral_congr_ae ((hω_Z.filter_mono (ae_mono
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl))).mono fun s hs ↦ ?_)
    have hU_eq : U s ω = -(K_ric (s : ℝ) *ᵥ X s ω) := add_eq_zero_iff_eq_neg.mp hs
    change (A (s : ℝ) *ᵥ X s ω + B (s : ℝ) *ᵥ U s ω) i =
      ((A (s : ℝ) - B (s : ℝ) * K_ric (s : ℝ)) *ᵥ X s ω + (0 : ℝ≥0 → Ω → (n → ℝ)) s ω) i
    rw [hU_eq, Pi.zero_apply, Pi.zero_apply, add_zero, Matrix.sub_mulVec, Matrix.mulVec_neg,
      sub_eq_add_neg]; simp only [K_ric, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  have hX_eq_opt := hX_as_cl.ae_eqOn_Icc_of_isLinearItoProcessOn
    (isLinearItoProcessOn_linearItoVariation hW_cont hX₀ hAcl_meas hAcl_bdd
      (IsPredictableL2ProcessOn.zero ℱ P T) hσ_bi) hAcl_meas hAcl_bdd
  have hU_eq_opt : Function.uncurry U =ᵐ[(timeMeasure T).prod P] Function.uncurry U_opt := by
    have hfst_le : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), p.1 ≤ T :=
      (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae (by
        rw [timeMeasure_eq_nnvolume_cs]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun _ h ↦ h.2)
    have hsnd_eq : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T).prod P), ∀ t ≤ T, X t p.2 = X_opt t p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := P)).ae hX_eq_opt
    filter_upwards [hU_eq_KX, hfst_le, hsnd_eq] with ⟨s, ω⟩ h1 h2 h3
    dsimp only [Function.uncurry, U_opt] at h1 ⊢; rw [h1, h3 s h2]
  exact ⟨hU_eq_KX, hX_eq_opt, hU_eq_opt⟩

/-- **Mean propagation formula** for `linearItoVariation` on $[0, T]$. -/
theorem vecMean_linearItoVariation [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) {T : ℝ≥0} {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA)
    {g : ℝ≥0 → Ω → (n → ℝ)} (hg : IsPredictableL2ProcessOn ℱ P T g) {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {t : ℝ≥0} (ht : t ≤ T) :
    vecMean P (linearItoVariation hW T X₀ A g σ t) =
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ vecMean P X₀ +
        ∫ s in Set.Ioc 0 t,
          Matrix.fundamentalMatrix A (t : ℝ) (s : ℝ) *ᵥ vecMean P (g s) ∂nnvolume := by
  have hX := isLinearItoProcessOn_linearItoVariation (hW := hW) hW_cont hX₀ hA_meas hKA hg hσ_bi
  have hvoc := hX.integral_eq_variationOfConstants hW_cont hA_meas hKA ht
  have hvec_int {Y : Ω → (n → ℝ)} (hY : ∀ i, Integrable (fun ω ↦ Y ω i) P) :
      vecMean P Y = ∫ ω, Y ω ∂P := by ext i; rw [vecMean_apply, eval_integral hY]
  have hXt_int : ∀ i, Integrable (fun ω ↦ linearItoVariation hW T X₀ A g σ t ω i) P :=
    fun i ↦ ((isLinearItoProcessOn_iff.mp hX).2.2.2.1 t ht i).integrable one_le_two
  have hg_ae : ∀ᵐ s : ℝ≥0 ∂nnvolume, s ∈ Set.Ioc 0 t → ∀ i, Integrable (fun ω ↦ g s ω i) P :=
    (ae_restrict_iff' measurableSet_Ioc).mp (ae_all_iff.mpr fun i ↦ by
      have hprod := ((predL2_memLp_coord_cs hg i).integrable one_le_two).prod_right_ae
      rw [timeMeasure_eq_nnvolume_cs] at hprod
      exact hprod.filter_mono (ae_mono (Measure.restrict_mono
        (Set.Ioc_subset_Ioc_right ht) le_rfl)))
  rw [hvec_int hXt_int, hvoc, hvec_int fun i ↦ (hX₀ i).2.integrable one_le_two]
  congr 1; exact setIntegral_congr_ae measurableSet_Ioc (hg_ae.mono fun s hs hs_mem ↦ by
    rw [hvec_int (hs hs_mem)])

/-- **Covariance propagation formula** for `linearItoVariation` (`g = 0`) on $[0, T]$. -/
theorem vecCov_linearItoVariation [Fintype n] [DecidableEq n] [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ j, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW) {T : ℝ≥0} {X₀ : Ω → (n → ℝ)}
    (hX₀ : ∀ i : n, StronglyMeasurable[ℱ 0] (fun ω ↦ X₀ ω i) ∧ MemLp (fun ω ↦ X₀ ω i) 2 P)
    {A : ℝ → Matrix n n ℝ} {KA : ℝ}
    (hA_meas : StronglyMeasurable ((Set.Icc (0 : ℝ) (T : ℝ)).indicator A))
    (hKA : ∀ᵐ u ∂volume.restrict (Set.Icc 0 (T : ℝ)), ‖A u‖ ≤ KA) {σ : ℝ → Matrix n ι ℝ}
    (hσ_bi : ∀ i j, BrownianIntegrable ℱ P (fun s _ ↦ if s ≤ T then σ (s : ℝ) i j else 0))
    {t : ℝ≥0} (ht : t ≤ T) :
    vecCov P (linearItoVariation hW T X₀ A 0 σ t) =
      Matrix.fundamentalMatrix A (t : ℝ) 0 * vecCov P X₀ *
          (Matrix.fundamentalMatrix A (t : ℝ) 0)ᵀ +
        ∫ s in (0 : ℝ)..(t : ℝ),
          Matrix.fundamentalMatrix A (t : ℝ) s * σ s * (σ s)ᵀ *
            (Matrix.fundamentalMatrix A (t : ℝ) s)ᵀ := by
  have hX := isLinearItoProcessOn_linearItoVariation (hW := hW) hW_cont hX₀ hA_meas hKA
    (.zero ℱ P T) hσ_bi
  have hrep : linearItoVariation hW T X₀ A 0 σ t =ᵐ[P] fun ω ↦
      Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω +
        detWienerIntegralIoc hW 0 t (fun s ↦ Matrix.fundamentalMatrix A (t : ℝ) s * σ s) ω := by
    filter_upwards [hX.ae_eq_detWienerIntegralIoc hW_cont hA_meas hKA ht] with ω hω
    simpa only [Pi.zero_apply, Matrix.mulVec_zero, integral_zero, add_zero] using hω
  have hZ : ∀ r : n, StronglyMeasurable[ℱ 0]
      (fun ω ↦ (Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω) r) ∧
      MemLp (fun ω ↦ (Matrix.fundamentalMatrix A (t : ℝ) 0 *ᵥ X₀ ω) r) 2 P := fun r ↦
    ⟨Finset.stronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        stronglyMeasurable_const.mul (hX₀ k).1,
      memLp_mulVec (Matrix.fundamentalMatrix A (t : ℝ) 0) (fun k ↦ (hX₀ k).2) r⟩
  have hK := brownianIntegrable_Ioc_fm_mul_sigma_cs ht hA_meas hKA hσ_bi
  rw [vecCov_congr_ae hrep, vecCov_add_detWienerIntegralIoc hW hW_cont hK hZ,
    vecCov_mulVec (Matrix.fundamentalMatrix A (t : ℝ) 0) (fun i ↦ (hX₀ i).2),
    vecCov_detWienerIntegralIoc hW_cont hW_orth zero_le hK, NNReal.coe_zero]
  congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

end CovarianceSteeringTheorems
end ProbabilityTheory
end
