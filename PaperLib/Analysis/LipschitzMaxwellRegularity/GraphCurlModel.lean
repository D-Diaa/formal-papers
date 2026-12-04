module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Smooth Graph Reflection Algebra, Pullback Curl Identity, and Measure Preservation

This module supplies the algebraic, differential, and measure-theoretic scaffolding for local
Lipschitz graph Piola reflections in $\mathbf{H}(\mathrm{curl})$ and global chart change of
variables:
* Continuous linear coordinate projections `tangentialCLM`, `verticalCLM`, `splitJoinCLM`, the
  involutive graph reflection `graphRefl`, and Lebesgue measure preservation
  (`measurePreserving_graphRefl`, `quasiMeasurePreserving_tangentialCoord`).
* Reflection Jacobian matrices `reflMat` with adjoint identity `realMatrixActVec3C_inner_right`
  and operator bounds `norm_reflMat_act_le`, `norm_reflMat_transpose_act_le`.
* Smooth pullback curl identity `classicalCurlVec3C_smoothReflPullback`, smooth scalar product
  rule `classicalCurlVec3C_real_smul`, and boundary normal vanishing
  `crossVec3C_graphNormalVec_eq_zero_on_graph`.
* Derivative bounds for `Real.smoothTransition` and test-function / finite-measure helpers.
-/

@[expose] public section

namespace MeasureTheory

section GraphCurlModel

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

/-- Two-dimensional tangential Euclidean space $\mathbb{R}^2$. -/
abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Open epigraph $\{y \in \mathcal{C}_3(r_0, M) : \psi(y') < y_2\}$ inside a boundary cylinder. -/
abbrev graphEpigraph (r₀ M : ℝ) (ψ : Euclid2 → ℝ) : Set Euclid3 :=
  {y : Euclid3 | y ∈ boundaryCylinder 3 r₀ M ∧ ψ (tangentialCoord y) < verticalCoord y}

/-! ### Coordinate Splitting Continuous Linear Maps and Measure Preservation -/

/-- Tangential projection $\mathbb{R}^3 \to \mathbb{R}^2$ as a continuous linear map. -/
noncomputable def tangentialCLM : Euclid3 →L[ℝ] Euclid2 :=
  LinearMap.toContinuousLinearMap
    { toFun := tangentialCoord
      map_add' := tangentialCoord_add
      map_smul' := fun c x ↦ by
        ext i
        simp only [tangentialCoord_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply] }

/-- Vertical projection $\mathbb{R}^3 \to \mathbb{R}$ as a continuous linear map. -/
noncomputable def verticalCLM : Euclid3 →L[ℝ] ℝ :=
  EuclideanSpace.proj (2 : Fin 3)

/-- Orthogonal recombination $\mathbb{R}^2 \times \mathbb{R} \to \mathbb{R}^3$ as a continuous
linear map. -/
noncomputable def splitJoinCLM : Euclid2 × ℝ →L[ℝ] Euclid3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ @euclideanSplitJoin 3 p.1 p.2
      map_add' := fun p q ↦ by
        ext i
        simp only [euclideanSplitJoin_apply, PiLp.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> rfl
      map_smul' := fun c p ↦ by
        ext i
        simp only [euclideanSplitJoin_apply, PiLp.smul_apply, Prod.smul_fst, Prod.smul_snd,
          RingHom.id_apply]
        split_ifs <;> rfl }

lemma tangentialCLM_apply (x : Euclid3) : tangentialCLM x = tangentialCoord x := rfl

lemma verticalCLM_apply (x : Euclid3) : verticalCLM x = verticalCoord x := by
  simp [verticalCLM]

@[simp] lemma tangentialCLM_single_zero :
    tangentialCLM (EuclideanSpace.single 0 (1 : ℝ)) = EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [tangentialCLM, tangentialCoord_apply]

@[simp] lemma tangentialCLM_single_one :
    tangentialCLM (EuclideanSpace.single 1 (1 : ℝ)) = EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [tangentialCLM, tangentialCoord_apply]

@[simp] lemma tangentialCLM_single_two :
    tangentialCLM (EuclideanSpace.single 2 (1 : ℝ)) = 0 := by
  ext i; fin_cases i <;> simp [tangentialCLM, tangentialCoord_apply]

@[simp] lemma verticalCLM_single_zero : verticalCLM (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by
  simp [verticalCLM]

@[simp] lemma verticalCLM_single_one : verticalCLM (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
  simp [verticalCLM]

@[simp] lemma verticalCLM_single_two : verticalCLM (EuclideanSpace.single 2 (1 : ℝ)) = 1 := by
  simp [verticalCLM]

/-- Vertical reflection $R_\psi(y', y_2) = (y', 2\psi(y') - y_2)$ across the graph of $\psi$. -/
noncomputable def graphRefl (ψ : Euclid2 → ℝ) (y : Euclid3) : Euclid3 :=
  @euclideanSplitJoin 3 (tangentialCoord y) (2 * ψ (tangentialCoord y) - verticalCoord y)

@[simp] lemma tangentialCoord_graphRefl (ψ : Euclid2 → ℝ) (y : Euclid3) :
    tangentialCoord (graphRefl ψ y) = tangentialCoord y :=
  tangentialCoord_euclideanSplitJoin _ _

lemma verticalCoord_graphRefl (ψ : Euclid2 → ℝ) (y : Euclid3) :
    verticalCoord (graphRefl ψ y) = 2 * ψ (tangentialCoord y) - verticalCoord y :=
  verticalCoord_euclideanSplitJoin (by omega : 0 < 3) _ _

@[simp] lemma graphRefl_involutive (ψ : Euclid2 → ℝ) (y : Euclid3) :
    graphRefl ψ (graphRefl ψ y) = y := by
  have hv : verticalCoord (graphRefl ψ (graphRefl ψ y)) = verticalCoord y := by
    rw [verticalCoord_graphRefl, tangentialCoord_graphRefl, verticalCoord_graphRefl]; ring
  rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (graphRefl ψ (graphRefl ψ y)),
    tangentialCoord_graphRefl, tangentialCoord_graphRefl, hv,
    euclideanSplitJoin_tangentialCoord_verticalCoord]

lemma graphRefl_eq_splitJoin (ψ : Euclid2 → ℝ) (y : Euclid3) :
    graphRefl ψ y = splitJoinCLM (tangentialCLM y, 2 * ψ (tangentialCLM y) - verticalCLM y) := by
  simp only [graphRefl, splitJoinCLM, tangentialCLM, verticalCLM_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

lemma continuous_graphRefl {ψ : Euclid2 → ℝ} (hψ : Continuous ψ) :
    Continuous (graphRefl ψ) := by
  rw [funext (graphRefl_eq_splitJoin ψ)]
  exact splitJoinCLM.continuous.comp
    (tangentialCLM.continuous.prodMk
      ((continuous_const.mul (hψ.comp tangentialCLM.continuous)).sub verticalCLM.continuous))

lemma measurePreserving_toSplit :
    MeasurePreserving (fun y : Euclid3 ↦ (tangentialCoord y, verticalCoord y))
      volume (volume.prod volume) := by
  have h1 : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin 3 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2)
      (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) := by
    simpa [volume_pi] using
      measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 2
  have h3 : MeasurePreserving (Prod.map (WithLp.toLp 2 : (Fin 2 → ℝ) → Euclid2) id)
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ))
      ((volume : Measure Euclid2).prod (volume : Measure ℝ)) :=
    (PiLp.volume_preserving_toLp (Fin 2)).prod (MeasurePreserving.id volume)
  have hcomp := h3.comp (Measure.measurePreserving_swap.comp (h2.comp h1))
  convert hcomp using 1
  funext y
  refine Prod.ext ?_ ?_
  · ext i; fin_cases i <;>
      simp [tangentialCoord_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv,
        Fin.removeNth, Fin.succAbove]
  · simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]

lemma measurePreserving_fromSplit :
    MeasurePreserving (fun p : Euclid2 × ℝ ↦ @euclideanSplitJoin 3 p.1 p.2)
      (volume.prod volume) volume := by
  have h1 : MeasurePreserving (Prod.map (WithLp.ofLp : Euclid2 → Fin 2 → ℝ) id)
      ((volume : Measure Euclid2).prod (volume : Measure ℝ))
      ((volume : Measure (Fin 2 → ℝ)).prod (volume : Measure ℝ)) :=
    (PiLp.volume_preserving_ofLp (Fin 2)).prod (MeasurePreserving.id volume)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      (volume : Measure (Fin 3 → ℝ)) := by
    simpa [volume_pi] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 2).symm
  have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin 3 → ℝ) → Euclid3) volume volume :=
    PiLp.volume_preserving_toLp (Fin 3)
  have hcomp := h3.comp (h2.comp (Measure.measurePreserving_swap.comp h1))
  convert hcomp using 1
  funext p; rcases p with ⟨y', t⟩; ext i; fin_cases i
  · simp only [Fin.zero_eta, euclideanSplitJoin_apply, Fin.val_zero, Nat.reduceSub, Nat.ofNat_pos,
      ↓reduceDIte, Function.comp_apply, WithLp.ofLp_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Prod.map_apply, Prod.swap_prod_mk, id_eq]
    exact (Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3) t y'.ofLp 0).symm
  · simp only [Fin.mk_one, euclideanSplitJoin_apply, Fin.val_one, Nat.reduceSub, Nat.one_lt_ofNat,
      ↓reduceDIte, Function.comp_apply, WithLp.ofLp_toLp,
      MeasurableEquiv.piFinSuccAbove_symm_apply, Prod.map_apply, Prod.swap_prod_mk, id_eq]
    exact (Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 ↦ ℝ) (2 : Fin 3) t y'.ofLp 1).symm
  · simp [euclideanSplitJoin_apply, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

lemma quasiMeasurePreserving_tangentialCoord :
    QuasiMeasurePreserving (tangentialCoord (n := 3)) volume volume :=
  Measure.quasiMeasurePreserving_fst.comp measurePreserving_toSplit.quasiMeasurePreserving

lemma measurePreserving_graphRefl {ψ : Euclid2 → ℝ} (hψ : Continuous ψ) :
    MeasurePreserving (graphRefl ψ) volume volume := by
  have hskew : MeasurePreserving (fun p : Euclid2 × ℝ ↦ (p.1, 2 * ψ p.1 - p.2))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product
      ((measurable_const.mul (hψ.measurable.comp measurable_fst)).sub measurable_snd)
      (.of_forall fun y' ↦ ((volume : Measure ℝ).measurePreserving_sub_left (2 * ψ y')).map_eq)
  have hcomp := measurePreserving_fromSplit.comp (hskew.comp measurePreserving_toSplit)
  convert hcomp using 1
  funext y; rfl

/-! ### Reflection Matrix Algebra and Operator Bounds -/

/-- Jacobian matrix $J(p_0, p_1) = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 2p_0 & 2p_1 & -1
\end{pmatrix}$ of vertical reflection across a graph of slope $(p_0, p_1)$. -/
def reflMat (p₀ p₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, 1, 0; 2 * p₀, 2 * p₁, -1]

lemma realMatrixActVec3C_zero (A : Matrix (Fin 3) (Fin 3) ℝ) :
    realMatrixActVec3C A 0 = 0 := by
  ext i; simp [realMatrixActVec3C_apply]

lemma realMatrixActVec3C_inner_right (A : Matrix (Fin 3) (Fin 3) ℝ) (v w : Vec3C) :
    ⟪v, realMatrixActVec3C A w⟫_ℂ = ⟪realMatrixActVec3C Aᵀ v, w⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Pi.star_apply, realMatrixActVec3C_apply, Matrix.transpose_apply, Fin.sum_univ_three,
    map_add, map_mul, Complex.star_def, Complex.conj_ofReal]
  ring

lemma reflMat_act_apply (p₀ p₁ : ℝ) (v : Vec3C) :
    realMatrixActVec3C (reflMat p₀ p₁) v 0 = v 0 ∧
    realMatrixActVec3C (reflMat p₀ p₁) v 1 = v 1 ∧
    realMatrixActVec3C (reflMat p₀ p₁) v 2 =
      (2 * p₀ : ℂ) * v 0 + (2 * p₁ : ℂ) * v 1 - v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [realMatrixActVec3C_apply, Fin.sum_univ_three, reflMat]
  · simp [realMatrixActVec3C_apply, Fin.sum_univ_three, reflMat]
  · simp [realMatrixActVec3C_apply, Fin.sum_univ_three, reflMat]; ring

lemma reflMat_transpose_act_apply (p₀ p₁ : ℝ) (v : Vec3C) :
    realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 0 = v 0 + (2 * p₀ : ℂ) * v 2 ∧
    realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 1 = v 1 + (2 * p₁ : ℂ) * v 2 ∧
    realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 2 = -v 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [realMatrixActVec3C_apply, Fin.sum_univ_three, reflMat]
  · simp [realMatrixActVec3C_apply, Fin.sum_univ_three, reflMat]
  · simp [realMatrixActVec3C_apply, Fin.sum_univ_three, reflMat]

lemma norm_reflMat_act_le {M p₀ p₁ : ℝ} (hM : 0 ≤ M)
    (hp₀ : |p₀| ≤ M) (hp₁ : |p₁| ≤ M) (v : Vec3C) :
    ‖realMatrixActVec3C (reflMat p₀ p₁) v‖ ≤ (2 + 4 * M) * ‖v‖ := by
  have h012 := reflMat_act_apply p₀ p₁ v
  have hv0 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : ‖v 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have hv2 : ‖v 2‖ ≤ ‖v‖ := PiLp.norm_apply_le v 2
  have h2 : ‖realMatrixActVec3C (reflMat p₀ p₁) v 2‖ ≤ (4 * M + 1) * ‖v‖ := by
    rw [h012.2.2]
    have hm0 : ‖(2 * p₀ : ℂ) * v 0‖ ≤ 2 * M * ‖v‖ := by
      rw [norm_mul, show (2 * p₀ : ℂ) = ((2 * p₀ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (v 0)]
    have hm1 : ‖(2 * p₁ : ℂ) * v 1‖ ≤ 2 * M * ‖v‖ := by
      rw [norm_mul, show (2 * p₁ : ℂ) = ((2 * p₁ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (v 1)]
    linarith [norm_sub_le ((2 * p₀ : ℂ) * v 0 + (2 * p₁ : ℂ) * v 1) (v 2),
      norm_add_le ((2 * p₀ : ℂ) * v 0) ((2 * p₁ : ℂ) * v 1)]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg v)),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h012.1, h012.2.1]
  have hsq0 : ‖v 0‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg (v 0)]
  have hsq1 : ‖v 1‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg (v 1)]
  have hsq2 : ‖realMatrixActVec3C (reflMat p₀ p₁) v 2‖ ^ 2 ≤ ((4 * M + 1) * ‖v‖) ^ 2 := by
    nlinarith [norm_nonneg (realMatrixActVec3C (reflMat p₀ p₁) v 2)]
  nlinarith [sq_nonneg ‖v‖, mul_nonneg hM (sq_nonneg ‖v‖)]

lemma norm_reflMat_transpose_act_le {M p₀ p₁ : ℝ} (hM : 0 ≤ M)
    (hp₀ : |p₀| ≤ M) (hp₁ : |p₁| ≤ M) (v : Vec3C) :
    ‖realMatrixActVec3C (reflMat p₀ p₁)ᵀ v‖ ≤ (2 + 4 * M) * ‖v‖ := by
  have h012 := reflMat_transpose_act_apply p₀ p₁ v
  have hv0 : ‖v 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hv1 : ‖v 1‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
  have hv2 : ‖v 2‖ ≤ ‖v‖ := PiLp.norm_apply_le v 2
  have h0 : ‖realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 0‖ ≤ (1 + 2 * M) * ‖v‖ := by
    rw [h012.1]
    have hm0 : ‖(2 * p₀ : ℂ) * v 2‖ ≤ 2 * M * ‖v‖ := by
      rw [norm_mul, show (2 * p₀ : ℂ) = ((2 * p₀ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (v 2)]
    linarith [norm_add_le (v 0) ((2 * p₀ : ℂ) * v 2)]
  have h1 : ‖realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 1‖ ≤ (1 + 2 * M) * ‖v‖ := by
    rw [h012.2.1]
    have hm1 : ‖(2 * p₁ : ℂ) * v 2‖ ≤ 2 * M * ‖v‖ := by
      rw [norm_mul, show (2 * p₁ : ℂ) = ((2 * p₁ : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      nlinarith [norm_nonneg (v 2)]
    linarith [norm_add_le (v 1) ((2 * p₁ : ℂ) * v 2)]
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg v)),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, h012.2.2, norm_neg]
  have hsq0 : ‖realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 0‖ ^ 2 ≤ ((1 + 2 * M) * ‖v‖) ^ 2 := by
    nlinarith [norm_nonneg (realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 0)]
  have hsq1 : ‖realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 1‖ ^ 2 ≤ ((1 + 2 * M) * ‖v‖) ^ 2 := by
    nlinarith [norm_nonneg (realMatrixActVec3C (reflMat p₀ p₁)ᵀ v 1)]
  have hsq2 : ‖v 2‖ ^ 2 ≤ ‖v‖ ^ 2 := by nlinarith [norm_nonneg (v 2)]
  nlinarith [sq_nonneg ‖v‖, sq_nonneg (M * ‖v‖), mul_nonneg hM (sq_nonneg ‖v‖)]

/-! ### Smooth Graph Reflection Pullback Curl Identity and Normal Vanishing -/

/-- Classical partial derivative $\partial_j \varphi(y')$ on $\mathbb{R}^2$. -/
noncomputable def smoothPartial2D (j : Fin 2) (φ : Euclid2 → ℝ) (y' : Euclid2) : ℝ :=
  fderiv ℝ φ y' (EuclideanSpace.single j 1)

lemma smoothPartial2D_apply (j : Fin 2) (φ : Euclid2 → ℝ) (y' : Euclid2) :
    smoothPartial2D j φ y' = fderiv ℝ φ y' (EuclideanSpace.single j 1) := rfl

lemma contDiff_smoothPartial2D (j : Fin 2) {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (smoothPartial2D j φ) := by
  change ContDiff ℝ ∞ ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ φ)
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp
    (hφ.fderiv_right (m := (∞ : ℕ∞ω)) (by simp))

lemma smoothPartial2D_comm {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (y' : Euclid2) :
    fderiv ℝ (smoothPartial2D 1 φ) y' (EuclideanSpace.single 0 1) =
      fderiv ℝ (smoothPartial2D 0 φ) y' (EuclideanSpace.single 1 1) := by
  have hφ2 : ContDiffAt ℝ 2 φ y' := (hφ.of_le (by simp)).contDiffAt
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) y' :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq (j : Fin 2) :
      fderiv ℝ (smoothPartial2D j φ) y' =
        (fderiv ℝ (fderiv ℝ φ) y').flip (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single j 1)) y' = _
    rw [fderiv_clm_apply hd (differentiableAt_const _), fderiv_fun_const, Pi.zero_apply,
      ContinuousLinearMap.comp_zero, zero_add]
  rw [heq 1, heq 0, ContinuousLinearMap.flip_apply, ContinuousLinearMap.flip_apply]
  exact (hφ2.isSymmSndFDerivAt (by norm_num)).eq _ _

lemma contDiff_graphRefl {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (graphRefl φ) := by
  rw [funext (graphRefl_eq_splitJoin φ)]
  exact splitJoinCLM.contDiff.comp
    (tangentialCLM.contDiff.prodMk
      ((contDiff_const.mul (hφ.comp tangentialCLM.contDiff)).sub verticalCLM.contDiff))

lemma hasFDerivAt_graphRefl {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) :
    HasFDerivAt (graphRefl φ)
      (splitJoinCLM.comp (tangentialCLM.prod
        ((2 : ℝ) • ((fderiv ℝ φ (tangentialCoord x)).comp tangentialCLM) - verticalCLM))) x := by
  rw [funext (graphRefl_eq_splitJoin φ)]
  have h1 : HasFDerivAt (fun y : Euclid3 ↦ 2 * φ (tangentialCLM y) - verticalCLM y)
      ((2 : ℝ) • ((fderiv ℝ φ (tangentialCoord x)).comp tangentialCLM) - verticalCLM) x :=
    (((hφ.differentiable (by simp) (tangentialCoord x)).hasFDerivAt.comp x
      tangentialCLM.hasFDerivAt).const_mul 2).sub verticalCLM.hasFDerivAt
  exact splitJoinCLM.hasFDerivAt.comp x (tangentialCLM.hasFDerivAt.prodMk h1)

lemma partialDerivComplex_comp_graphRefl {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {f : Euclid3 → ℂ} (hf : ContDiff ℝ ∞ f) (x : Euclid3) :
    partialDerivComplex 0 (fun y ↦ f (graphRefl φ y)) x =
      partialDerivComplex 0 f (graphRefl φ x) +
        (2 * smoothPartial2D 0 φ (tangentialCoord x) : ℂ) *
          partialDerivComplex 2 f (graphRefl φ x) ∧
    partialDerivComplex 1 (fun y ↦ f (graphRefl φ y)) x =
      partialDerivComplex 1 f (graphRefl φ x) +
        (2 * smoothPartial2D 1 φ (tangentialCoord x) : ℂ) *
          partialDerivComplex 2 f (graphRefl φ x) ∧
    partialDerivComplex 2 (fun y ↦ f (graphRefl φ y)) x =
      -partialDerivComplex 2 f (graphRefl φ x) := by
  have hfd := ((hf.differentiable (by simp) (graphRefl φ x)).hasFDerivAt.comp x
    (hasFDerivAt_graphRefl hφ x)).fderiv
  have hval (k : Fin 3) : partialDerivComplex k (fun y ↦ f (graphRefl φ y)) x =
      fderiv ℝ f (graphRefl φ x)
        (splitJoinCLM (tangentialCLM (EuclideanSpace.single k 1),
          2 * fderiv ℝ φ (tangentialCoord x) (tangentialCLM (EuclideanSpace.single k 1)) -
            verticalCLM (EuclideanSpace.single k 1))) := by
    rw [partialDerivComplex_apply]
    change fderiv ℝ (f ∘ graphRefl φ) x (EuclideanSpace.single k 1) = _
    rw [hfd]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hs0 : splitJoinCLM (EuclideanSpace.single 0 (1 : ℝ),
      2 * smoothPartial2D 0 φ (tangentialCoord x)) =
      EuclideanSpace.single 0 (1 : ℝ) +
        (2 * smoothPartial2D 0 φ (tangentialCoord x)) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [splitJoinCLM, euclideanSplitJoin_apply]
  have hs1 : splitJoinCLM (EuclideanSpace.single 1 (1 : ℝ),
      2 * smoothPartial2D 1 φ (tangentialCoord x)) =
      EuclideanSpace.single 1 (1 : ℝ) +
        (2 * smoothPartial2D 1 φ (tangentialCoord x)) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [splitJoinCLM, euclideanSplitJoin_apply]
  have hs2 : splitJoinCLM (0, -1) = -EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp [splitJoinCLM, euclideanSplitJoin_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hval 0, tangentialCLM_single_zero, verticalCLM_single_zero, sub_zero]
    change fderiv ℝ f (graphRefl φ x)
      (splitJoinCLM (EuclideanSpace.single 0 1, 2 * smoothPartial2D 0 φ (tangentialCoord x))) = _
    rw [hs0, map_add, map_smul, Complex.real_smul]
    simp [partialDerivComplex_apply]
  · rw [hval 1, tangentialCLM_single_one, verticalCLM_single_one, sub_zero]
    change fderiv ℝ f (graphRefl φ x)
      (splitJoinCLM (EuclideanSpace.single 1 1, 2 * smoothPartial2D 1 φ (tangentialCoord x))) = _
    rw [hs1, map_add, map_smul, Complex.real_smul]
    simp [partialDerivComplex_apply]
  · rw [hval 2, tangentialCLM_single_two, verticalCLM_single_two, map_zero, mul_zero, zero_sub,
      hs2, map_neg, partialDerivComplex_apply]

lemma partialDerivComplex_real_mul {g : Euclid3 → ℝ} {f : Euclid3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) (k : Fin 3) (x : Euclid3) :
    partialDerivComplex k (fun y ↦ (g y : ℂ) * f y) x =
      (partialDerivReal k g x : ℂ) * f x + (g x : ℂ) * partialDerivComplex k f x := by
  have hg' : HasFDerivAt (fun y ↦ (g y : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (hg.differentiable (by simp) x).hasFDerivAt
  have hf' : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable (by simp) x).hasFDerivAt
  have hmul := (hg'.mul hf').fderiv
  rw [partialDerivComplex_apply]
  change fderiv ℝ ((fun y ↦ (g y : ℂ)) * f) x (EuclideanSpace.single k 1) = _
  rw [hmul]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, partialDerivReal_apply, partialDerivComplex_apply]
  ring

lemma partialDerivReal_comp_tangential {h : Euclid2 → ℝ} (hh : ContDiff ℝ ∞ h)
    (x : Euclid3) :
    partialDerivReal 0 (fun y ↦ h (tangentialCoord y)) x =
      fderiv ℝ h (tangentialCoord x) (EuclideanSpace.single 0 1) ∧
    partialDerivReal 1 (fun y ↦ h (tangentialCoord y)) x =
      fderiv ℝ h (tangentialCoord x) (EuclideanSpace.single 1 1) ∧
    partialDerivReal 2 (fun y ↦ h (tangentialCoord y)) x = 0 := by
  have hfd : fderiv ℝ (fun y ↦ h (tangentialCoord y)) x =
      (fderiv ℝ h (tangentialCoord x)).comp tangentialCLM :=
    ((hh.differentiable (by simp) (tangentialCoord x)).hasFDerivAt.comp x
      tangentialCLM.hasFDerivAt).fderiv
  refine ⟨?_, ?_, ?_⟩
  · rw [partialDerivReal_apply, hfd, ContinuousLinearMap.comp_apply, tangentialCLM_single_zero]
  · rw [partialDerivReal_apply, hfd, ContinuousLinearMap.comp_apply, tangentialCLM_single_one]
  · rw [partialDerivReal_apply, hfd, ContinuousLinearMap.comp_apply, tangentialCLM_single_two,
      map_zero]

/-- Smooth 1-form reflection pullback $J_\varphi(x')^T \Phi(R_\varphi(x))$. -/
noncomputable def smoothReflPullback (φ : Euclid2 → ℝ) (Φ : Euclid3 → Vec3C)
    (x : Euclid3) : Vec3C :=
  realMatrixActVec3C
    (reflMat (smoothPartial2D 0 φ (tangentialCoord x))
      (smoothPartial2D 1 φ (tangentialCoord x)))ᵀ (Φ (graphRefl φ x))

lemma smoothReflPullback_apply (φ : Euclid2 → ℝ) (Φ : Euclid3 → Vec3C) (x : Euclid3) :
    smoothReflPullback φ Φ x =
      realMatrixActVec3C
        (reflMat (smoothPartial2D 0 φ (tangentialCoord x))
          (smoothPartial2D 1 φ (tangentialCoord x)))ᵀ (Φ (graphRefl φ x)) := rfl

lemma contDiff_smoothPartial2D_tangential (j : Fin 2) {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun y : Euclid3 ↦ smoothPartial2D j φ (tangentialCoord y)) := by
  change ContDiff ℝ ∞ (smoothPartial2D j φ ∘ tangentialCLM)
  exact (contDiff_smoothPartial2D j hφ).comp tangentialCLM.contDiff

lemma contDiff_smoothReflPullback {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (smoothReflPullback φ Φ) := by
  have hΦR (j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ Φ (graphRefl φ x) j) :=
    (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hΦ).comp
      (contDiff_graphRefl hφ)
  have hp (j : Fin 2) :
      ContDiff ℝ ∞ (fun x : Euclid3 ↦ (2 * smoothPartial2D j φ (tangentialCoord x) : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_smoothPartial2D_tangential j hφ))
  refine contDiff_piLp' 2 fun j ↦ ?_
  fin_cases j
  · have heq : (fun x ↦ smoothReflPullback φ Φ x 0) = fun x ↦
        Φ (graphRefl φ x) 0 +
          (2 * smoothPartial2D 0 φ (tangentialCoord x) : ℂ) * Φ (graphRefl φ x) 2 :=
      funext fun x ↦ (reflMat_transpose_act_apply _ _ _).1
    simp only [Fin.zero_eta, heq]; exact (hΦR 0).add ((hp 0).mul (hΦR 2))
  · have heq : (fun x ↦ smoothReflPullback φ Φ x 1) = fun x ↦
        Φ (graphRefl φ x) 1 +
          (2 * smoothPartial2D 1 φ (tangentialCoord x) : ℂ) * Φ (graphRefl φ x) 2 :=
      funext fun x ↦ (reflMat_transpose_act_apply _ _ _).2.1
    simp only [Fin.mk_one, heq]; exact (hΦR 1).add ((hp 1).mul (hΦR 2))
  · have heq : (fun x ↦ smoothReflPullback φ Φ x 2) = fun x ↦ -Φ (graphRefl φ x) 2 :=
      funext fun x ↦ (reflMat_transpose_act_apply _ _ _).2.2
    simp only [Fin.reduceFinMk, heq]; exact (hΦR 2).neg

lemma classicalCurlVec3C_smoothReflPullback {φ : Euclid2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {Φ : Euclid3 → Vec3C} (hΦ : ContDiff ℝ ∞ Φ) (x : Euclid3) :
    classicalCurlVec3C (smoothReflPullback φ Φ) x =
      -realMatrixActVec3C
        (reflMat (smoothPartial2D 0 φ (tangentialCoord x))
          (smoothPartial2D 1 φ (tangentialCoord x)))
        (classicalCurlVec3C Φ (graphRefl φ x)) := by
  have hΦj (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ Φ y j) :=
    ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hΦ
  have hΦR (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ Φ (graphRefl φ y) j) :=
    (hΦj j).comp (contDiff_graphRefl hφ)
  have hp_cd (j : Fin 2) :
      ContDiff ℝ ∞ (fun y : Euclid3 ↦ 2 * smoothPartial2D j φ (tangentialCoord y)) :=
    contDiff_const.mul (contDiff_smoothPartial2D_tangential j hφ)
  have hcomp0 : (fun y ↦ smoothReflPullback φ Φ y 0) = fun y ↦
      Φ (graphRefl φ y) 0 +
        ((2 * smoothPartial2D 0 φ (tangentialCoord y) : ℝ) : ℂ) * Φ (graphRefl φ y) 2 :=
    funext fun y ↦ by
      rw [smoothReflPullback_apply, (reflMat_transpose_act_apply _ _ _).1]; push_cast; rfl
  have hcomp1 : (fun y ↦ smoothReflPullback φ Φ y 1) = fun y ↦
      Φ (graphRefl φ y) 1 +
        ((2 * smoothPartial2D 1 φ (tangentialCoord y) : ℝ) : ℂ) * Φ (graphRefl φ y) 2 :=
    funext fun y ↦ by
      rw [smoothReflPullback_apply, (reflMat_transpose_act_apply _ _ _).2.1]; push_cast; rfl
  have hcomp2 : (fun y ↦ smoothReflPullback φ Φ y 2) = fun y ↦ -Φ (graphRefl φ y) 2 :=
    funext fun y ↦ (reflMat_transpose_act_apply _ _ _).2.2
  have hadd (k : Fin 3) {f₁ f₂ : Euclid3 → ℂ} (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
      partialDerivComplex k (fun y ↦ f₁ y + f₂ y) x =
        partialDerivComplex k f₁ x + partialDerivComplex k f₂ x := by
    change fderiv ℝ (f₁ + f₂) x (EuclideanSpace.single k 1) = _
    rw [fderiv_add (h₁.differentiable (by simp) x) (h₂.differentiable (by simp) x),
      _root_.add_apply]; rfl
  have hneg (k : Fin 3) {f₁ : Euclid3 → ℂ} :
      partialDerivComplex k (fun y ↦ -f₁ y) x = -partialDerivComplex k f₁ x := by
    change fderiv ℝ (-f₁) x (EuclideanSpace.single k 1) = _
    rw [fderiv_neg, _root_.neg_apply]; rfl
  have hpd_mul (j : Fin 2) (k : Fin 3) :
      partialDerivComplex k
        (fun y ↦ ((2 * smoothPartial2D j φ (tangentialCoord y) : ℝ) : ℂ) * Φ (graphRefl φ y) 2) x =
        (partialDerivReal k (fun y ↦ 2 * smoothPartial2D j φ (tangentialCoord y)) x : ℂ) *
            Φ (graphRefl φ x) 2 +
          ((2 * smoothPartial2D j φ (tangentialCoord x) : ℝ) : ℂ) *
            partialDerivComplex k (fun y ↦ Φ (graphRefl φ y) 2) x :=
    partialDerivComplex_real_mul (hp_cd j) (hΦR 2) k x
  have hdp0 := partialDerivReal_comp_tangential
    ((contDiff_const (c := (2 : ℝ))).mul (contDiff_smoothPartial2D 0 hφ)) x
  have hdp1 := partialDerivReal_comp_tangential
    ((contDiff_const (c := (2 : ℝ))).mul (contDiff_smoothPartial2D 1 hφ)) x
  have hcomm : partialDerivReal 0 (fun y ↦ 2 * smoothPartial2D 1 φ (tangentialCoord y)) x =
      partialDerivReal 1 (fun y ↦ 2 * smoothPartial2D 0 φ (tangentialCoord y)) x := by
    rw [hdp1.1, hdp0.2.1]
    have hmul (j : Fin 2) : fderiv ℝ (fun z ↦ 2 * smoothPartial2D j φ z) (tangentialCoord x) =
        (2 : ℝ) • fderiv ℝ (smoothPartial2D j φ) (tangentialCoord x) := by
      have := ((contDiff_smoothPartial2D j hφ).differentiable (by simp)
        (tangentialCoord x)).hasFDerivAt.const_mul 2
      exact this.fderiv
    rw [hmul 1, hmul 0, _root_.smul_apply, _root_.smul_apply,
      smoothPartial2D_comm hφ (tangentialCoord x)]
  have hR0 := partialDerivComplex_comp_graphRefl hφ (hΦj 0) x
  have hR1 := partialDerivComplex_comp_graphRefl hφ (hΦj 1) x
  have hR2 := partialDerivComplex_comp_graphRefl hφ (hΦj 2) x
  have hmul_cd (j : Fin 2) : ContDiff ℝ ∞
      (fun y ↦ ((2 * smoothPartial2D j φ (tangentialCoord y) : ℝ) : ℂ) * Φ (graphRefl φ y) 2) :=
    (Complex.ofRealCLM.contDiff.comp (hp_cd j)).mul (hΦR 2)
  have hact := reflMat_act_apply
    (smoothPartial2D 0 φ (tangentialCoord x))
    (smoothPartial2D 1 φ (tangentialCoord x))
    (classicalCurlVec3C Φ (graphRefl φ x))
  ext j; fin_cases j
  · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, PiLp.neg_apply, hact.1,
      hcomp2, hcomp1]
    rw [hneg 1, hadd 2 (hΦR 1) (hmul_cd 1), hpd_mul 1 2, hdp1.2.2, hR2.2.1, hR1.2.2, hR2.2.2]
    push_cast; ring
  · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, PiLp.neg_apply, hact.2.1,
      hcomp0, hcomp2]
    rw [hadd 2 (hΦR 0) (hmul_cd 0), hpd_mul 0 2, hdp0.2.2, hneg 0, hR0.2.2, hR2.1, hR2.2.2]
    push_cast; ring
  · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, PiLp.neg_apply, hact.2.2,
      classicalCurlVec3C_apply_zero, classicalCurlVec3C_apply_one, hcomp0, hcomp1]
    rw [hadd 0 (hΦR 1) (hmul_cd 1), hadd 1 (hΦR 0) (hmul_cd 0),
      hpd_mul 1 0, hpd_mul 0 1, hcomm, hR1.1, hR0.2.1, hR2.1, hR2.2.1]
    push_cast; ring

lemma classicalCurlVec3C_sub_smooth {Φ₁ Φ₂ : Euclid3 → Vec3C}
    (h₁ : ContDiff ℝ ∞ Φ₁) (h₂ : ContDiff ℝ ∞ Φ₂) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ Φ₁ y - Φ₂ y) x =
      classicalCurlVec3C Φ₁ x - classicalCurlVec3C Φ₂ x := by
  have hsub (k j : Fin 3) :
      partialDerivComplex k (fun y ↦ Φ₁ y j - Φ₂ y j) x =
        partialDerivComplex k (fun y ↦ Φ₁ y j) x - partialDerivComplex k (fun y ↦ Φ₂ y j) x := by
    have hd1 : DifferentiableAt ℝ (fun y ↦ Φ₁ y j) x :=
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp h₁).differentiable
        (by simp) x
    have hd2 : DifferentiableAt ℝ (fun y ↦ Φ₂ y j) x :=
      (((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp h₂).differentiable
        (by simp) x
    change fderiv ℝ ((fun y ↦ Φ₁ y j) - (fun y ↦ Φ₂ y j)) x (EuclideanSpace.single k 1) = _
    rw [fderiv_sub hd1 hd2, _root_.sub_apply]; rfl
  ext j; fin_cases j
  · simp only [Fin.zero_eta, PiLp.sub_apply, classicalCurlVec3C_apply_zero, hsub]; ring
  · simp only [Fin.mk_one, PiLp.sub_apply, classicalCurlVec3C_apply_one, hsub]; ring
  · simp only [Fin.reduceFinMk, PiLp.sub_apply, classicalCurlVec3C_apply_two, hsub]; ring

lemma classicalCurlVec3C_real_smul {χ : Euclid3 → ℝ} {Ξ : Euclid3 → Vec3C}
    (hχ : ContDiff ℝ ∞ χ) (hΞ : ContDiff ℝ ∞ Ξ) (x : Euclid3) :
    classicalCurlVec3C (fun y ↦ (χ y : ℂ) • Ξ y) x =
      (χ x : ℂ) • classicalCurlVec3C Ξ x +
        crossVec3C (WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ)) (Ξ x) := by
  have hΞj (j : Fin 3) : ContDiff ℝ ∞ (fun y ↦ Ξ y j) :=
    ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hΞ
  ext j; fin_cases j
  · simp only [Fin.zero_eta, classicalCurlVec3C_apply_zero, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, crossVec3C_apply_zero,
      partialDerivComplex_real_mul hχ (hΞj 2) 1 x,
      partialDerivComplex_real_mul hχ (hΞj 1) 2 x]; ring
  · simp only [Fin.mk_one, classicalCurlVec3C_apply_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, crossVec3C_apply_one,
      partialDerivComplex_real_mul hχ (hΞj 0) 2 x,
      partialDerivComplex_real_mul hχ (hΞj 2) 0 x]; ring
  · simp only [Fin.reduceFinMk, classicalCurlVec3C_apply_two, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, crossVec3C_apply_two,
      partialDerivComplex_real_mul hχ (hΞj 1) 0 x,
      partialDerivComplex_real_mul hχ (hΞj 0) 1 x]; ring

/-- Upward graph normal vector $(-\partial_0 \varphi, -\partial_1 \varphi, 1) \in \mathbb{C}^3$. -/
noncomputable def graphNormalVec (φ : Euclid2 → ℝ) (y' : Euclid2) : Vec3C :=
  WithLp.toLp 2 ![-(smoothPartial2D 0 φ y' : ℂ), -(smoothPartial2D 1 φ y' : ℂ), 1]

lemma graphNormalVec_apply (φ : Euclid2 → ℝ) (y' : Euclid2) :
    graphNormalVec φ y' 0 = -(smoothPartial2D 0 φ y' : ℂ) ∧
    graphNormalVec φ y' 1 = -(smoothPartial2D 1 φ y' : ℂ) ∧
    graphNormalVec φ y' 2 = 1 :=
  ⟨rfl, rfl, rfl⟩

lemma crossVec3C_graphNormalVec_eq_zero_on_graph (φ : Euclid2 → ℝ) (Φ : Euclid3 → Vec3C)
    {x : Euclid3} (hx : verticalCoord x = φ (tangentialCoord x)) :
    crossVec3C (graphNormalVec φ (tangentialCoord x))
      (Φ x - smoothReflPullback φ Φ x) = 0 := by
  have hR : graphRefl φ x = x := by
    rw [← euclideanSplitJoin_tangentialCoord_verticalCoord (graphRefl φ x),
      tangentialCoord_graphRefl, verticalCoord_graphRefl, hx]
    have h2 : 2 * φ (tangentialCoord x) - φ (tangentialCoord x) = verticalCoord x := by linarith
    rw [h2, euclideanSplitJoin_tangentialCoord_verticalCoord]
  have hact := reflMat_transpose_act_apply
    (smoothPartial2D 0 φ (tangentialCoord x))
    (smoothPartial2D 1 φ (tangentialCoord x)) (Φ x)
  have hsub0 : (Φ x - smoothReflPullback φ Φ x) 0 =
      -(2 * smoothPartial2D 0 φ (tangentialCoord x) : ℂ) * Φ x 2 := by
    simp only [PiLp.sub_apply, smoothReflPullback, hR, hact.1]; ring
  have hsub1 : (Φ x - smoothReflPullback φ Φ x) 1 =
      -(2 * smoothPartial2D 1 φ (tangentialCoord x) : ℂ) * Φ x 2 := by
    simp only [PiLp.sub_apply, smoothReflPullback, hR, hact.2.1]; ring
  have hsub2 : (Φ x - smoothReflPullback φ Φ x) 2 = 2 * Φ x 2 := by
    simp only [PiLp.sub_apply, smoothReflPullback, hR, hact.2.2]; ring
  ext j; fin_cases j
  · simp [crossVec3C_apply_zero, graphNormalVec, hsub1, hsub2]; ring
  · simp [crossVec3C_apply_one, graphNormalVec, hsub0, hsub2]; ring
  · simp [crossVec3C_apply_two, graphNormalVec, hsub0, hsub1]; ring

/-! ### Smooth Transition Cutoff Derivative Bounds and Test Helpers -/

lemma deriv_smoothTransition_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    deriv Real.smoothTransition s = 0 := by
  have hlt (t : ℝ) (ht : t < 0) : deriv Real.smoothTransition t = 0 := by
    refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [gt_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  rcases lt_or_eq_of_le hs with h | rfl
  · exact hlt s h
  · have hcont : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have htend : Tendsto (fun n : ℕ ↦ (-1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (-1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := (hcont.tendsto 0).comp htend
    have hzero : (deriv Real.smoothTransition ∘ fun n : ℕ ↦ (-1 : ℝ) / (n + 1 : ℝ)) = 0 :=
      funext fun n ↦ hlt _ (div_neg_of_neg_of_pos (by norm_num) (by positivity))
    rw [hzero] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds

lemma deriv_smoothTransition_eq_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) :
    deriv Real.smoothTransition s = 0 := by
  have hgt (t : ℝ) (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
    refine ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [lt_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  rcases lt_or_eq_of_le hs with h | rfl
  · exact hgt s h
  · have hcont : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    have htend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hcomp := (hcont.tendsto 1).comp htend
    have hzero : (deriv Real.smoothTransition ∘ fun n : ℕ ↦ (1 : ℝ) + 1 / (n + 1 : ℝ)) = 0 :=
      funext fun n ↦ hgt _ (by linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < n + 1)])
    rw [hzero] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds

lemma exists_bound_deriv_smoothTransition :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max C 0, le_max_right _ _, fun s ↦ ?_⟩
  by_cases hs0 : s ≤ 0
  · rw [deriv_smoothTransition_eq_zero_of_nonpos hs0, norm_zero]; exact le_max_right _ _
  · by_cases hs1 : 1 ≤ s
    · rw [deriv_smoothTransition_eq_zero_of_one_le hs1, norm_zero]; exact le_max_right _ _
    · exact (hC s ⟨le_of_not_ge hs0, le_of_not_ge hs1⟩).trans (le_max_left _ _)

lemma isSmoothCompactVec3TestOn_of_contDiff_tsupport {Ω : Set Euclid3}
    {Ψ : Euclid3 → Vec3C} (hcd : ContDiff ℝ ∞ Ψ) (hcs : HasCompactSupport Ψ)
    (hsub : tsupport Ψ ⊆ Ω) : IsSmoothCompactVec3TestOn Ω Ψ := by
  intro j
  have hj : ContDiff ℝ ∞ (fun x ↦ Ψ x j) :=
    ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hcd
  have hre_supp : tsupport (fun x ↦ (Ψ x j).re) ⊆ tsupport Ψ :=
    closure_mono fun x hx h0 ↦ hx (by simp [h0])
  have him_supp : tsupport (fun x ↦ (Ψ x j).im) ⊆ tsupport Ψ :=
    closure_mono fun x hx h0 ↦ hx (by simp [h0])
  refine ⟨⟨HasCompactSupport.of_support_subset_isCompact hcs.isCompact
      ((subset_tsupport _).trans hre_supp),
      Complex.reCLM.contDiff.comp hj, hre_supp.trans hsub⟩,
    ⟨HasCompactSupport.of_support_subset_isCompact hcs.isCompact
      ((subset_tsupport _).trans him_supp),
      Complex.imCLM.contDiff.comp hj, him_supp.trans hsub⟩⟩

lemma isFiniteMeasure_graphEpigraph {r₀ M : ℝ} (hr₀ : 0 < r₀) (hM : 0 < M)
    (ψ : Euclid2 → ℝ) :
    IsFiniteMeasure (volume.restrict (graphEpigraph r₀ M ψ)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hsub : graphEpigraph r₀ M ψ ⊆ closedBall (0 : Euclid3) ((2 * M + 3) * r₀) := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    have hcyl := hy.1
    rw [mem_boundaryCylinder] at hcyl
    have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) (tangentialCoord y) (verticalCoord y)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have hv_sq : verticalCoord y ^ 2 ≤ ((2 * M + 2) * r₀) ^ 2 := by
      nlinarith [abs_le.mp hcyl.2.le]
    have ht_sq : ‖tangentialCoord y‖ ^ 2 ≤ r₀ ^ 2 := by
      nlinarith [norm_nonneg (tangentialCoord y), hcyl.1]
    rw [← sq_le_sq₀ (norm_nonneg y) (by positivity)]
    nlinarith
  exact (measure_mono hsub).trans_lt measure_closedBall_lt_top

end GraphCurlModel

end MeasureTheory
