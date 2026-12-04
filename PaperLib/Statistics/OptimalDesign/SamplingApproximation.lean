module

public import PaperLib.Statistics.OptimalDesign.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Continuous Information Matrices and Empirical Sampling Convergence

General building blocks for continuous experimental design information matrices and empirical
sampling approximation in probability:

1. **Finite-sample optimal weight existence**:
   `ProbabilityTheory.exists_max_det_discreteDesign_fin` proves that for any nonempty finite set of
   regression vectors `v : Fin N → ι → ℝ` (`0 < N`), the determinant `(infoMatrix v w).det` attains
   its maximum over `DiscreteDesign (Fin N)` by compactness of the standard simplex.
2. **Continuous information matrices and operator-norm integrability**:
   `ProbabilityTheory.contInfoMatrix` defines the Fisher information matrix
   `∫ x, w x • elemInfoMatrix (f x) ∂μ` of a continuous design density `w` against a reference
   measure `μ` (under `Matrix.Norms.L2Operator`), with entrywise evaluation, symmetry, positive
   semidefiniteness, the rank-one operator-norm bound `norm_elemInfoMatrix_le_dotProduct`, and the
   bounded-density integrability criterion `integrable_smul_elemInfoMatrix_of_bounded`.
3. **Banach-space empirical averages and continuous mapping in probability**:
   `ProbabilityTheory.tendstoInMeasure_empirical_average_of_iid`,
   `ProbabilityTheory.tendstoInMeasure_continuous_comp_const`, and
   `ProbabilityTheory.tendstoInMeasure_prodMk` combine Etemadi's strong law of large numbers with
   continuous mapping in probability at constant limits.
4. **Concrete non-vacuity witness**:
   `ProbabilityTheory.exists_contInfoMatrix_empirical_witness` inhabits continuous information
   matrix evaluation and empirical-average convergence in probability on `Bool`.

## Main declarations

* `ProbabilityTheory.exists_max_det_discreteDesign_fin`.
* `ProbabilityTheory.contInfoMatrix`, `ProbabilityTheory.contInfoMatrix_def`,
  `ProbabilityTheory.contInfoMatrix_apply`, `ProbabilityTheory.contInfoMatrix_isHermitian`,
  `ProbabilityTheory.contInfoMatrix_posSemidef`,
  `ProbabilityTheory.norm_elemInfoMatrix_le_dotProduct`,
  `ProbabilityTheory.integrable_smul_elemInfoMatrix_of_bounded`.
* `ProbabilityTheory.tendstoInMeasure_empirical_average_of_iid`,
  `ProbabilityTheory.tendstoInMeasure_continuous_comp_const`,
  `ProbabilityTheory.tendstoInMeasure_prodMk`,
  `ProbabilityTheory.exists_contInfoMatrix_empirical_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Existence of Sample D-Optimal Discrete Weights on `Fin N` -/

section DiscreteExistence

/-- For any `N > 0` and finite tuple of regression vectors `v : Fin N → ι → ℝ`, there exists a
discrete design `w_star : DiscreteDesign (Fin N)` maximizing `(infoMatrix v w).det` over all
`w : DiscreteDesign (Fin N)`. -/
theorem exists_max_det_discreteDesign_fin {N : ℕ} (hN : 0 < N) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (v : Fin N → ι → ℝ) :
    ∃ w_star : DiscreteDesign (Fin N),
      ∀ w : DiscreteDesign (Fin N), (infoMatrix v w).det ≤ (infoMatrix v w_star).det := by
  let φ : Convexity.StdSimplex ℝ (Fin N) → ℝ :=
    fun c ↦ (∑ i : Fin N, c.weights i • elemInfoMatrix (v i)).det
  have hφ_cont : Continuous φ := by
    have hsum : Continuous fun c : Convexity.StdSimplex ℝ (Fin N) ↦
        ∑ i : Fin N, c.weights i • elemInfoMatrix (v i) := by
      have hterm : ∀ i : Fin N, Continuous fun c : Convexity.StdSimplex ℝ (Fin N) ↦
          c.weights i • elemInfoMatrix (v i) := fun i ↦
        (Convexity.StdSimplex.continuous_weights_apply ℝ i).smul continuous_const
      fun_prop
    exact continuous_id.matrix_det.comp hsum
  have hne : (Set.univ : Set (Convexity.StdSimplex ℝ (Fin N))).Nonempty :=
    ⟨Convexity.StdSimplex.single ⟨0, hN⟩, Set.mem_univ _⟩
  obtain ⟨c_star, _, hc_max⟩ := isCompact_univ.exists_isMaxOn hne hφ_cont.continuousOn
  let w_star : DiscreteDesign (Fin N) :=
    { weights := c_star.weights
      nonneg := c_star.weights_nonneg
      sum_weights := c_star.total }
  refine ⟨w_star, fun w ↦ ?_⟩
  let cw : Convexity.StdSimplex ℝ (Fin N) :=
    { weights := w.weights
      nonneg := w.nonneg
      total := w.sum_weights }
  have hw_eq : infoMatrix v w = ∑ i : Fin N, cw.weights i • elemInfoMatrix (v i) := by
    simpa [cw, DiscreteDesign.apply_eq] using
      infoMatrix_eq_sum_of_support_subset v w (Finset.subset_univ _)
  have hw_star_eq : infoMatrix v w_star = ∑ i : Fin N, c_star.weights i • elemInfoMatrix (v i) := by
    simpa [w_star, DiscreteDesign.apply_eq] using
      infoMatrix_eq_sum_of_support_subset v w_star (Finset.subset_univ _)
  rw [hw_eq, hw_star_eq]
  exact hc_max (Set.mem_univ cw)

end DiscreteExistence

/-! ### 2. Continuous Information Matrices and Operator-Norm Bounds -/

section ContinuousInfoMatrix

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι] [DecidableEq ι]

/-- The continuous Fisher information matrix `∫ x, w x • elemInfoMatrix (f x) ∂μ` of a weight
function `w : X → ℝ` with respect to a reference measure `μ` and regression map `f : X → ι → ℝ`. -/
def contInfoMatrix (μ : Measure X) (f : X → ι → ℝ) (w : X → ℝ) : Matrix ι ι ℝ :=
  ∫ x, w x • elemInfoMatrix (f x) ∂μ

theorem contInfoMatrix_def (μ : Measure X) (f : X → ι → ℝ) (w : X → ℝ) :
    contInfoMatrix μ f w = ∫ x, w x • elemInfoMatrix (f x) ∂μ := by rfl

private noncomputable def matrixEntryCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

private noncomputable def matrixConjTransposeCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ where
  toFun A := Aᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' c A := by ext i j; simp
  cont := continuous_matrix fun i j ↦ (continuous_apply i).comp (continuous_apply j)

private noncomputable def matrixQuadFormCLM (v : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ where
  toFun A := v ⬝ᵥ (A *ᵥ v)
  map_add' A B := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by simp [Matrix.smul_mulVec, dotProduct_smul]
  cont := by
    change Continuous fun A : Matrix ι ι ℝ ↦ ∑ i : ι, v i * ∑ j : ι, A i j * v j
    fun_prop

/-- Entrywise Bochner integral formula for `contInfoMatrix`. -/
theorem contInfoMatrix_apply {μ : Measure X} {f : X → ι → ℝ} {w : X → ℝ}
    (hint : Integrable (fun x ↦ w x • elemInfoMatrix (f x)) μ) (i j : ι) :
    contInfoMatrix μ f w i j = ∫ x, w x * (f x i * f x j) ∂μ := by
  rw [contInfoMatrix_def]
  change matrixEntryCLM i j (∫ x, w x • elemInfoMatrix (f x) ∂μ) = _
  rw [← (matrixEntryCLM i j).integral_comp_comm hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- A continuous information matrix is always real symmetric (`IsHermitian`). -/
theorem contInfoMatrix_isHermitian (μ : Measure X) (f : X → ι → ℝ) (w : X → ℝ) :
    (contInfoMatrix μ f w).IsHermitian := by
  rw [contInfoMatrix_def]
  by_cases hint : Integrable (fun x ↦ w x • elemInfoMatrix (f x)) μ
  · change matrixConjTransposeCLM (∫ x, w x • elemInfoMatrix (f x) ∂μ) = _
    rw [← matrixConjTransposeCLM.integral_comp_comm hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change (w x • elemInfoMatrix (f x))ᴴ = w x • elemInfoMatrix (f x)
    rw [Matrix.conjTranspose_smul, star_trivial, (elemInfoMatrix_isHermitian (f x)).eq]
  · rw [integral_undef hint]
    exact Matrix.isHermitian_zero

/-- A continuous information matrix with nonnegative integrable weights is positive semidefinite. -/
theorem contInfoMatrix_posSemidef {μ : Measure X} {f : X → ι → ℝ} {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (hint : Integrable (fun x ↦ w x • elemInfoMatrix (f x)) μ) :
    (contInfoMatrix μ f w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (contInfoMatrix_isHermitian μ f w)
    fun v ↦ ?_
  rw [star_trivial, contInfoMatrix_def]
  change 0 ≤ matrixQuadFormCLM v (∫ x, w x • elemInfoMatrix (f x) ∂μ)
  rw [← (matrixQuadFormCLM v).integral_comp_comm hint]
  refine integral_nonneg fun x ↦ ?_
  change 0 ≤ v ⬝ᵥ ((w x • elemInfoMatrix (f x)) *ᵥ v)
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_elemInfoMatrix_mulVec]
  exact mul_nonneg (hw x) (sq_nonneg _)

/-- Operator-norm bound `‖elemInfoMatrix v‖ ≤ v ⬝ᵥ v` for the rank-one elementary information
matrix `v vᵀ` under `Matrix.Norms.L2Operator`. -/
theorem norm_elemInfoMatrix_le_dotProduct (v : ι → ℝ) : ‖elemInfoMatrix v‖ ≤ v ⬝ᵥ v := by
  have hdot_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hdot_nn fun w ↦ ?_
  let vE : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hTw : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (elemInfoMatrix v) w =
      (v ⬝ᵥ w.ofLp) • vE := by
    ext i
    simp [vE, elemInfoMatrix_mulVec]
  have hdot_inner : v ⬝ᵥ w.ofLp = ⟪vE, w⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hnorm_vE : ‖vE‖ ^ 2 = v ⬝ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hTw, norm_smul, Real.norm_eq_abs, hdot_inner]
  calc
    |⟪vE, w⟫_ℝ| * ‖vE‖ ≤ (‖vE‖ * ‖w‖) * ‖vE‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm vE w) (norm_nonneg vE)
    _ = ‖vE‖ ^ 2 * ‖w‖ := by ring
    _ = (v ⬝ᵥ v) * ‖w‖ := by rw [hnorm_vE]

/-- Whenever `w : X → ℝ` is measurable, nonnegative, and bounded above, and `x ↦ f x ⬝ᵥ f x` is
`μ`-integrable, the matrix integrand `x ↦ w x • elemInfoMatrix (f x)` is `μ`-integrable. -/
theorem integrable_smul_elemInfoMatrix_of_bounded {μ : Measure X} {f : X → ι → ℝ}
    (hf_meas : Measurable f) {w : X → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_bdd : ∃ C, ∀ x, w x ≤ C) (hf_int : Integrable (fun x ↦ f x ⬝ᵥ f x) μ) :
    Integrable (fun x ↦ w x • elemInfoMatrix (f x)) μ := by
  obtain ⟨C, hC⟩ := hw_bdd
  let C₀ : ℝ := max C 0
  have hC₀_nn : 0 ≤ C₀ := le_max_right C 0
  have hmeas_mat : Measurable fun x ↦ w x • elemInfoMatrix (f x) := by
    refine hw_meas.smul (Matrix.measurable_iff.mpr fun i j ↦ ?_)
    exact ((measurable_pi_apply i).comp hf_meas).mul ((measurable_pi_apply j).comp hf_meas)
  refine (hf_int.const_mul C₀).mono' hmeas_mat.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw_nonneg x)]
  exact mul_le_mul ((hC x).trans (le_max_left C 0)) (norm_elemInfoMatrix_le_dotProduct (f x))
    (norm_nonneg _) hC₀_nn

end ContinuousInfoMatrix

/-! ### 3. Empirical Averages and Continuous Mapping in Probability -/

section ConvergenceInProbability

/-- Convergence in probability of empirical averages of pairwise independent, identically
distributed, integrable Banach-space-valued random variables. -/
theorem tendstoInMeasure_empirical_average_of_iid {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (Z : ℕ → Ω → E) (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) P)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) P P) (hint : Integrable (Z 0) P) :
    TendstoInMeasure P (fun (N : ℕ) ω ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Z i ω) atTop
      (fun _ ↦ ∫ ω, Z 0 ω ∂P) := by
  have hmeas : ∀ i, AEStronglyMeasurable (Z i) P := fun i ↦
    (hident i).aestronglyMeasurable_iff.mpr hint.aestronglyMeasurable
  have havg : ∀ N : ℕ,
      AEStronglyMeasurable (fun ω ↦ (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, Z i ω) P :=
    fun N ↦ AEStronglyMeasurable.const_smul
      (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hmeas i) _
  exact tendstoInMeasure_of_tendsto_ae havg (strong_law_ae Z hint hindep hident)

/-- Continuous mapping theorem in measure at a constant limit: if `Z n → c` in `P`-measure and
`φ` is continuous at `c`, then `φ (Z n) → φ c` in `P`-measure. -/
theorem tendstoInMeasure_continuous_comp_const {Ω κ E F : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {Z : κ → Ω → E} {l : Filter κ} {c : E} {φ : E → F}
    (hZ : TendstoInMeasure P Z l (fun _ ↦ c)) (hφ : ContinuousAt φ c) :
    TendstoInMeasure P (fun n ω ↦ φ (Z n ω)) l (fun _ ↦ φ c) := by
  rw [tendstoInMeasure_iff_dist] at hZ ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ δ hδ_pos)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hlt
  push Not at hlt
  exact not_lt_of_ge hω (hδ hlt)

/-- Product convergence in measure to a constant pair `(c, d)` from marginal convergence in
measure. -/
theorem tendstoInMeasure_prodMk {Ω κ E F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [PseudoMetricSpace E] [PseudoMetricSpace F] {X : κ → Ω → E} {Y : κ → Ω → F}
    {l : Filter κ} {c : E} {d : F}
    (hX : TendstoInMeasure P X l (fun _ ↦ c)) (hY : TendstoInMeasure P Y l (fun _ ↦ d)) :
    TendstoInMeasure P (fun n ω ↦ (X n ω, Y n ω)) l (fun _ ↦ (c, d)) := by
  rw [tendstoInMeasure_iff_dist] at hX hY ⊢
  intro ε hε
  have hsub (n : κ) : {ω | ε ≤ dist (X n ω, Y n ω) (c, d)} ⊆
      {ω | ε ≤ dist (X n ω) c} ∪ {ω | ε ≤ dist (Y n ω) d} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω ⊢
    exact hω
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
    fun n ↦ (measure_mono (hsub n)).trans (measure_union_le _ _)
  simpa only [add_zero] using (hX ε hε).add (hY ε hε)

end ConvergenceInProbability

/-! ### 4. Concrete Joint Witness on `Bool` (`p = 1`) -/

section Witness

/-- Concrete nontrivial witness on `Bool` (`Fin 1`) inhabiting `contInfoMatrix` evaluation and
empirical-average determinant convergence in probability via an infinite product Bernoulli law. -/
theorem exists_contInfoMatrix_empirical_witness :
    ∃ (μ : Measure Bool) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ξ : ℕ → Ω → Bool)
      (f : Bool → Fin 1 → ℝ) (w : Bool → ℝ),
      f true ≠ f false ∧
        (Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P) ∧
        (∀ i, IdentDistrib (ξ i) (ξ 0) P P) ∧
        (contInfoMatrix μ f w).det = 5 / 2 ∧
        TendstoInMeasure P
          (fun (N : ℕ) ω ↦ ((N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, elemInfoMatrix (f (ξ i ω))).det)
          atTop (fun _ ↦ (contInfoMatrix μ f w).det) := by
  let μ : Measure Bool := Measure.count
  let w : Bool → ℝ := fun _ ↦ 1 / 2
  let Q : Measure Bool := μ.withDensity (fun x ↦ ENNReal.ofReal (w x))
  have hQ_prob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, lintegral_count,
      tsum_fintype, Fintype.sum_bool]
    simp only [w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ Q)
  let ξ : ℕ → (ℕ → Bool) → Bool := fun i ω ↦ ω i
  let f : Bool → Fin 1 → ℝ := fun b _ ↦ if b then 2 else 1
  have hindep : Pairwise fun i j ↦ IndepFun (ξ i) (ξ j) P :=
    fun _ _ hij ↦ (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ Q)).indepFun hij
  have hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P :=
    fun i ↦ Q.identDistrib_eval_infinitePi i 0
  have hmap : P.map (ξ 0) = Q := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) 0).map_eq
  have hM_int : Integrable (fun x ↦ w x • elemInfoMatrix (f x)) μ := Integrable.of_finite
  have hdet : (contInfoMatrix μ f w).det = 5 / 2 := by
    have h00 : contInfoMatrix μ f w 0 0 = 5 / 2 := by
      rw [contInfoMatrix_apply hM_int 0 0, integral_count]
      norm_num [w, f, Fintype.sum_bool]
    rw [Matrix.det_unique, Subsingleton.elim default (0 : Fin 1), h00]
  let Z : ℕ → (ℕ → Bool) → Matrix (Fin 1) (Fin 1) ℝ := fun i ω ↦ elemInfoMatrix (f (ξ i ω))
  have hΦ_meas : Measurable (fun b : Bool ↦ elemInfoMatrix (f b)) := Measurable.of_discrete
  have hZ_int : Integrable (Z 0) P := by
    have hmap_int : Integrable (fun b : Bool ↦ elemInfoMatrix (f b)) (P.map (ξ 0)) :=
      Integrable.of_finite
    exact (integrable_map_measure hΦ_meas.aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp hmap_int
  have hZ_mean : ∫ ω, Z 0 ω ∂P = contInfoMatrix μ f w := by
    have hξ0_meas : Measurable (ξ 0) := measurable_pi_apply 0
    calc ∫ ω, Z 0 ω ∂P
        = ∫ b, elemInfoMatrix (f b) ∂(P.map (ξ 0)) :=
          (integral_map hξ0_meas.aemeasurable hΦ_meas.aestronglyMeasurable).symm
      _ = ∫ b, elemInfoMatrix (f b) ∂Q := by rw [hmap]
      _ = contInfoMatrix μ f w := by
          rw [integral_withDensity_eq_integral_toReal_smul Measurable.of_discrete
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), contInfoMatrix_def]
          refine integral_congr_ae (Filter.Eventually.of_forall fun b ↦ ?_)
          simp [w]
  have havg := tendstoInMeasure_empirical_average_of_iid Z
    (fun i j hij ↦ (hindep hij).comp hΦ_meas hΦ_meas)
    (fun i ↦ (hident i).comp hΦ_meas) hZ_int
  rw [hZ_mean] at havg
  have htend := tendstoInMeasure_continuous_comp_const havg
    (continuous_id.matrix_det.continuousAt)
  exact ⟨μ, ℕ → Bool, inferInstance, P, inferInstance, ξ, f, w,
    fun h ↦ by simpa [f] using congrFun h 0, hindep, hident, hdet, htend⟩

end Witness

end ProbabilityTheory
