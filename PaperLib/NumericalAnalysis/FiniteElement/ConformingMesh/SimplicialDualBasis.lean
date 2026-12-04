module

public import PaperLib.NumericalAnalysis.FiniteElement.ConformingMesh.BoundaryTrace
public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialBubble
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Local `P^1` Simplicial Mass Matrix and Oswald `L^2(T)` Riesz Dual Basis

Local `(d + 1) × (d + 1)` barycentric `P^1` mass matrix `simplexLocalMassMatrix`, affine
volume-ratio scaling, symmetric positive definiteness and uniform Rayleigh quotient bounds,
Oswald's biorthogonal `L^2(T)` Riesz dual basis `simplexDualBasis`, exact `P^1` vertex
evaluation, and uniform `L^∞(T)` scaling bounds under standard Lean axioms.

## Main declarations

* `FiniteElement.simplexLocalMassMatrix`, `FiniteElement.isSymm_simplexLocalMassMatrix`,
  `FiniteElement.simplexLocalMassMatrix_eq_smul_refSimplex`,
  `FiniteElement.posDef_simplexLocalMassMatrix`,
  `FiniteElement.exists_rayleigh_bounds_simplexLocalMassMatrix`.
* `FiniteElement.simplexDualBasis`,
  `FiniteElement.setIntegral_barycentricCoord_mul_simplexDualBasis`,
  `FiniteElement.setIntegral_polyFun_one_mul_simplexDualBasis`,
  `FiniteElement.exists_abs_simplexDualBasis_le`.

## Source correspondence (`SimplicialDualBasis.tex`)

* `\label{def:simplicial-dual-basis}`: `FiniteElement.simplexLocalMassMatrix`,
  `FiniteElement.simplexLocalMassMatrix_def`, `FiniteElement.simplexLocalMassMatrix_apply`,
  `FiniteElement.simplexDualBasis`, `FiniteElement.simplexDualBasis_def`,
  `FiniteElement.simplexDualBasis_apply`.
* `\label{thm:simplicial-dual-basis}`: `FiniteElement.isSymm_simplexLocalMassMatrix`,
  `FiniteElement.simplexLocalMassMatrix_eq_smul_refSimplex`,
  `FiniteElement.posDef_simplexLocalMassMatrix`,
  `FiniteElement.exists_rayleigh_bounds_simplexLocalMassMatrix`,
  `FiniteElement.setIntegral_barycentricCoord_mul_simplexDualBasis`,
  `FiniteElement.setIntegral_polyFun_one_mul_simplexDualBasis`,
  `FiniteElement.exists_abs_simplexDualBasis_le`.
-/

public section

noncomputable section

namespace FiniteElement

open Bornology Filter Function InnerProductSpace MeasureTheory Metric Module
open Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient Matrix NNReal RealInnerProductSpace
open scoped Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### Local `P^1` Mass Matrix and Oswald `L^2(T)` Riesz Dual Basis -/

section MassMatrixAndDualBasis

variable {d : ℕ}

private lemma volume_real_closedBall_euc (x : Euc[d]) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) =
      r ^ d * volume.real (Metric.closedBall (0 : Euc[d]) 1) := by
  rw [Measure.real, Measure.addHaar_closedBall' volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real]

private lemma volume_real_closedBall_unit_pos :
    0 < volume.real (Metric.closedBall (0 : Euc[d]) 1) :=
  ENNReal.toReal_pos ((Metric.measure_ball_pos volume (0 : Euc[d]) zero_lt_one).trans_le
    (measure_mono Metric.ball_subset_closedBall)).ne'
    (isCompact_closedBall (0 : Euc[d]) 1).measure_lt_top.ne

private lemma volume_real_closedInterior_pos [NeZero d] (T : MeshSimplex[d]) :
    0 < volume.real T.closedInterior := by
  have hr := simplexInradius_pos T
  refine lt_of_lt_of_le ?_ (measureReal_mono
    (closedBall_simplexIncenter_subset_closedInterior T)
    (isCompact_closedInterior T).measure_lt_top.ne)
  rw [volume_real_closedBall_euc (simplexIncenter T) hr.le]
  exact mul_pos (pow_pos hr d) volume_real_closedBall_unit_pos

private lemma setIntegral_closedInterior_eq_volume_div_mul [NeZero d] (T : MeshSimplex[d])
    (g : Euc[d] → ℝ) :
    ∫ x in T.closedInterior, g x =
      (volume.real T.closedInterior / volume.real (refSimplex d).closedInterior) *
        ∫ u in (refSimplex d).closedInterior, g (simplexChart T u) := by
  have h1 := setIntegral_closedInterior_eq_det_simplexChart_mul T (fun _ ↦ (1 : ℝ))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [setIntegral_closedInterior_eq_det_simplexChart_mul T,
    eq_div_of_mul_eq (volume_real_closedInterior_pos (refSimplex d)).ne' h1.symm]

/-- Local $\mathbb{P}^1$ barycentric mass matrix on `T.closedInterior`. -/
def simplexLocalMassMatrix (T : MeshSimplex[d]) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ ∫ x in T.closedInterior, barycentricCoord T i x * barycentricCoord T j x

theorem simplexLocalMassMatrix_def (T : MeshSimplex[d]) :
    simplexLocalMassMatrix T = Matrix.of fun i j ↦
      ∫ x in T.closedInterior, barycentricCoord T i x * barycentricCoord T j x := by rfl

@[simp, grind =] theorem simplexLocalMassMatrix_apply (T : MeshSimplex[d]) (i j : Fin (d + 1)) :
    simplexLocalMassMatrix T i j =
      ∫ x in T.closedInterior, barycentricCoord T i x * barycentricCoord T j x := by rfl

/-- `simplexLocalMassMatrix T` is symmetric. -/
theorem isSymm_simplexLocalMassMatrix (T : MeshSimplex[d]) :
    (simplexLocalMassMatrix T).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, simplexLocalMassMatrix_apply]
  exact setIntegral_congr_fun (isClosed_closedInterior T).measurableSet fun _ _ ↦ mul_comm _ _

/-- **Exact volume-ratio scaling of `simplexLocalMassMatrix`**. -/
theorem simplexLocalMassMatrix_eq_smul_refSimplex [NeZero d] (T : MeshSimplex[d]) :
    simplexLocalMassMatrix T =
      (volume.real T.closedInterior / volume.real (refSimplex d).closedInterior) •
        simplexLocalMassMatrix (refSimplex d) := by
  ext i j; simp only [simplexLocalMassMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [setIntegral_closedInterior_eq_volume_div_mul T]; simp_rw [barycentricCoord_simplexChart]


private lemma dotProduct_mulVec_simplexLocalMassMatrix (T : MeshSimplex[d])
    (v w : Fin (d + 1) → ℝ) :
    dotProduct v (simplexLocalMassMatrix T *ᵥ w) =
      ∫ x in T.closedInterior,
        (∑ i : Fin (d + 1), v i * barycentricCoord T i x) *
          (∑ j : Fin (d + 1), w j * barycentricCoord T j x) := by
  have hint : ∀ i j : Fin (d + 1), IntegrableOn
      (fun x ↦ (v i * w j) * (barycentricCoord T i x * barycentricCoord T j x))
      T.closedInterior volume := fun i j ↦
    ((continuous_const.mul ((AffineMap.continuous_of_finiteDimensional (barycentricCoord T i)
      ).mul (AffineMap.continuous_of_finiteDimensional (barycentricCoord T j)))).continuousOn
      ).integrableOn_compact (isCompact_closedInterior T)
  have hlin : (fun x ↦ (∑ i : Fin (d + 1), v i * barycentricCoord T i x) *
        (∑ j : Fin (d + 1), w j * barycentricCoord T j x)) =
      fun x ↦ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        (v i * w j) * (barycentricCoord T i x * barycentricCoord T j x) := by
    ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hlin, integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  simp only [dotProduct, Matrix.mulVec, simplexLocalMassMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring

/-- **Positive definiteness of `simplexLocalMassMatrix T`**. -/
theorem posDef_simplexLocalMassMatrix [NeZero d] (T : MeshSimplex[d]) :
    (simplexLocalMassMatrix T).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_simplexLocalMassMatrix T), fun v hv ↦ ?_⟩
  simp only [star_trivial]; rw [dotProduct_mulVec_simplexLocalMassMatrix]
  set p : Euc[d] → ℝ := fun x ↦ ∑ i : Fin (d + 1), v i * barycentricCoord T i x
  have hp_mem : p ∈ Module.polyFunSubmodule Euc[d] 1 := by
    let q : Module.polyFunSubmodule Euc[d] 1 := ∑ i : Fin (d + 1),
      v i • ⟨barycentricCoord T i, barycentricCoord_mem_polyFunSubmodule T i⟩
    exact (show q.1 = p by ext x; simp [q, p]) ▸ q.2
  have hp2_mem : (fun x ↦ (p x) ^ 2) ∈ Module.polyFunSubmodule Euc[d] 2 := by
    simpa [sq] using mul_mem_polyFunSubmodule hp_mem hp_mem
  refine lt_of_le_of_ne (integral_nonneg fun x ↦ mul_self_nonneg (p x)) fun h0 ↦ hv ?_
  obtain ⟨C_L1, _, hC_L1⟩ := exists_supNormOn_le_integral_abs_polyFunSubmodule (E := Euc[d])
    volume 2 (isClosed_closedInterior T).measurableSet (isCompact_closedInterior T)
    (nonempty_interior_closedInterior T)
  have hsup0 : supNormOn T.closedInterior (fun x ↦ (p x) ^ 2) ≤ 0 := by
    have hb := hC_L1 (fun x ↦ (p x) ^ 2) hp2_mem
    have heq : (fun x ↦ |(p x) ^ 2|) = fun x ↦ p x * p x :=
      funext fun x ↦ (abs_of_nonneg (sq_nonneg (p x))).trans (sq (p x))
    rwa [heq, ← h0, mul_zero] at hb
  have hbdd := ((isCompact_closedInterior T).image (continuous_abs.comp
    (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hp2_mem).1.continuous)
    ).bddAbove
  ext i₀
  have ha := abs_apply_le_supNormOn hbdd (T.point_mem_closedInterior i₀)
  rw [abs_of_nonneg (sq_nonneg _)] at ha
  have hp0 := sq_eq_zero_iff.mp (le_antisymm (ha.trans hsup0) (sq_nonneg _))
  simpa [p, barycentricCoord_apply_vertex] using hp0

/-- **Uniform Rayleigh quotient bounds for `simplexLocalMassMatrix T`** with `d`-constants. -/
theorem exists_rayleigh_bounds_simplexLocalMassMatrix (d : ℕ) [NeZero d] :
    ∃ c_mass > 0, ∃ C_mass ≥ c_mass, ∀ (T : MeshSimplex[d]) (v : Fin (d + 1) → ℝ),
      c_mass * volume.real T.closedInterior * dotProduct v v ≤
        dotProduct v (simplexLocalMassMatrix T *ᵥ v) ∧
      dotProduct v (simplexLocalMassMatrix T *ᵥ v) ≤
        C_mass * volume.real T.closedInterior * dotProduct v v := by
  have hSym := isSymm_simplexLocalMassMatrix (refSimplex d)
  have hPos := posDef_simplexLocalMassMatrix (refSimplex d)
  have hv_ref := volume_real_closedInterior_pos (refSimplex d)
  refine ⟨hSym.minEigenvalue / volume.real (refSimplex d).closedInterior,
    div_pos hPos.isSymm_minEigenvalue_pos hv_ref,
    hSym.maxEigenvalue / volume.real (refSimplex d).closedInterior,
    div_le_div_of_nonneg_right hSym.minEigenvalue_le_maxEigenvalue hv_ref.le, fun T v ↦ ?_⟩
  have hratio : 0 ≤ volume.real T.closedInterior / volume.real (refSimplex d).closedInterior :=
    div_nonneg measureReal_nonneg hv_ref.le
  rw [simplexLocalMassMatrix_eq_smul_refSimplex T, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  exact ⟨(by ring : _ = (volume.real T.closedInterior /
      volume.real (refSimplex d).closedInterior) *
        (hSym.minEigenvalue * dotProduct v v)).trans_le
      (mul_le_mul_of_nonneg_left (hSym.minEigenvalue_mul_dotProduct_le v) hratio),
    (mul_le_mul_of_nonneg_left (hSym.dotProduct_mulVec_le_maxEigenvalue_mul v) hratio).trans_eq
      (by ring)⟩

/-- **Oswald biorthogonal $L^2(T)$ Riesz dual basis** `ψ_{T,i} ∈ P_1(ℝ^d)`. -/
def simplexDualBasis (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    Module.polyFunSubmodule Euc[d] 1 :=
  ∑ j : Fin (d + 1), (simplexLocalMassMatrix T)⁻¹ i j •
    ⟨barycentricCoord T j, barycentricCoord_mem_polyFunSubmodule T j⟩

theorem simplexDualBasis_def (T : MeshSimplex[d]) (i : Fin (d + 1)) :
    simplexDualBasis T i = ∑ j : Fin (d + 1), (simplexLocalMassMatrix T)⁻¹ i j •
      ⟨barycentricCoord T j, barycentricCoord_mem_polyFunSubmodule T j⟩ := by rfl

@[simp, grind =] theorem simplexDualBasis_apply (T : MeshSimplex[d])
    (i : Fin (d + 1)) (x : Euc[d]) :
    (simplexDualBasis T i : Euc[d] → ℝ) x =
      ∑ j : Fin (d + 1), (simplexLocalMassMatrix T)⁻¹ i j * barycentricCoord T j x := by
  rw [simplexDualBasis_def]; simp

private lemma isUnit_det_simplexLocalMassMatrix [NeZero d] (T : MeshSimplex[d]) :
    IsUnit (simplexLocalMassMatrix T).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (posDef_simplexLocalMassMatrix T).isUnit

/-- **Exact $L^2(T)$ biorthogonality** of `simplexDualBasis` against `barycentricCoord`. -/
theorem setIntegral_barycentricCoord_mul_simplexDualBasis [NeZero d] (T : MeshSimplex[d])
    (i j : Fin (d + 1)) :
    ∫ x in T.closedInterior, barycentricCoord T j x * (simplexDualBasis T i : Euc[d] → ℝ) x =
      if i = j then 1 else 0 := by
  let M := simplexLocalMassMatrix T
  have hint : ∀ m : Fin (d + 1), IntegrableOn
      (fun x ↦ M⁻¹ i m * (barycentricCoord T j x * barycentricCoord T m x))
      T.closedInterior volume := fun m ↦
    ((continuous_const.mul ((AffineMap.continuous_of_finiteDimensional (barycentricCoord T j)
      ).mul (AffineMap.continuous_of_finiteDimensional (barycentricCoord T m)))).continuousOn
      ).integrableOn_compact (isCompact_closedInterior T)
  have hexp : (fun x ↦ barycentricCoord T j x * (simplexDualBasis T i : Euc[d] → ℝ) x) =
      fun x ↦ ∑ m : Fin (d + 1), M⁻¹ i m *
        (barycentricCoord T j x * barycentricCoord T m x) := by
    ext x; rw [simplexDualBasis_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun m _ ↦ hint m]
  have hsum : (∑ m : Fin (d + 1),
        ∫ x in T.closedInterior, M⁻¹ i m * (barycentricCoord T j x * barycentricCoord T m x)) =
      (M⁻¹ * M) i j := by
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul]
    have hsym := Matrix.IsSymm.apply (isSymm_simplexLocalMassMatrix T) m j
    simp only [M, simplexLocalMassMatrix_apply] at hsym ⊢; rw [hsym]
  rw [hsum, Matrix.nonsing_inv_mul M (isUnit_det_simplexLocalMassMatrix T), Matrix.one_apply]

private lemma eq_sum_barycentricCoord_of_mem_polyFunSubmodule_one (T : MeshSimplex[d])
    {p : Euc[d] → ℝ} (hp : p ∈ Module.polyFunSubmodule Euc[d] 1) :
    p = fun x ↦ ∑ j : Fin (d + 1), p (T.points j) * barycentricCoord T j x := by
  let q : Module.polyFunSubmodule Euc[d] 1 := ∑ j : Fin (d + 1),
    p (T.points j) • ⟨barycentricCoord T j, barycentricCoord_mem_polyFunSubmodule T j⟩
  suffices h0 : p - q.1 = 0 by
    have hq_eq : q.1 = fun x ↦ ∑ j : Fin (d + 1), p (T.points j) * barycentricCoord T j x := by
      ext x; simp [q]
    exact hq_eq ▸ sub_eq_zero.mp h0
  refine T.eq_zero_of_forall_apply_euclidean_principalNode_eq_zero
    ((Module.polyFunSubmodule Euc[d] 1).sub_mem hp q.2) fun α ↦ ?_
  have hnode : T.principalNode α = ∑ m : Fin (d + 1),
      Affine.Simplex.principalWeights d 1 α m • T.points m :=
    Affine.Simplex.principalNode_eq_sum_smul T α
  by_cases hsum : ∑ l : Fin d, α.1 l = 0
  · have hα0 : ∀ l : Fin d, α.1 l = 0 := fun l ↦
      Finset.sum_eq_zero_iff.mp hsum l (Finset.mem_univ l)
    have hsl : MvPolynomial.barycentricSlack α = 1 := by
      have hs := MvPolynomial.sum_add_barycentricSlack α; rw [hsum, zero_add] at hs; exact hs
    have hpt : T.principalNode α = T.points (Fin.last d) := by
      rw [hnode, Fin.sum_univ_castSucc]; simp [Affine.Simplex.principalWeights_castSucc_of_pos,
        Affine.Simplex.principalWeights_last_of_pos, hα0, hsl]
    simp [q, hpt, barycentricCoord_apply_vertex]
  · obtain ⟨l₀, _, hl₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
    have hle1 : ∑ l : Fin d, α.1 l ≤ 1 := by
      have hs := MvPolynomial.sum_add_barycentricSlack α; omega
    have hα_eq : ∀ l : Fin d, α.1 l = if l = l₀ then 1 else 0 := fun l ↦ by
      by_cases hll : l = l₀
      · subst hll
        have h1 := Finset.single_le_sum (f := fun m : Fin d ↦ α.1 m)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
        have h2 := Nat.one_le_iff_ne_zero.mpr hl₀; simp; omega
      · simp only [hll, ↓reduceIte]; by_contra hne
        have hp2 : α.1 l₀ + α.1 l ≤ ∑ m : Fin d, α.1 m := by
          have hs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : Fin d ↦ α.1 m)
            (s := {l₀, l}) (t := Finset.univ) (fun m _ ↦ Finset.mem_univ m)
            (fun _ _ _ ↦ Nat.zero_le _)
          rwa [Finset.sum_pair (Ne.symm hll)] at hs
        have h1 := Nat.one_le_iff_ne_zero.mpr hl₀
        have h2 := Nat.one_le_iff_ne_zero.mpr hne; omega
    have hsl : MvPolynomial.barycentricSlack α = 0 := by
      have hs := MvPolynomial.sum_add_barycentricSlack α
      have hsum1 : ∑ l : Fin d, α.1 l = 1 := by simp [hα_eq]
      omega
    have hpt : T.principalNode α = T.points (Fin.castSucc l₀) := by
      rw [hnode, Fin.sum_univ_castSucc]; simp [Affine.Simplex.principalWeights_castSucc_of_pos,
        Affine.Simplex.principalWeights_last_of_pos, hα_eq, hsl]
    simp [q, hpt, barycentricCoord_apply_vertex]

/-- **Exact $\mathbb{P}^1$ Riesz vertex evaluation** of `simplexDualBasis`. -/
theorem setIntegral_polyFun_one_mul_simplexDualBasis [NeZero d] (T : MeshSimplex[d])
    (i : Fin (d + 1)) {p : Euc[d] → ℝ} (hp : p ∈ Module.polyFunSubmodule Euc[d] 1) :
    ∫ x in T.closedInterior, p x * (simplexDualBasis T i : Euc[d] → ℝ) x = p (T.points i) := by
  have hbary := congrFun (eq_sum_barycentricCoord_of_mem_polyFunSubmodule_one T hp)
  have hint : ∀ j : Fin (d + 1), IntegrableOn
      (fun x ↦ p (T.points j) *
        (barycentricCoord T j x * (simplexDualBasis T i : Euc[d] → ℝ) x))
      T.closedInterior volume := fun j ↦
    ((continuous_const.mul ((AffineMap.continuous_of_finiteDimensional (barycentricCoord T j)
      ).mul (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexDualBasis T i).2).1.continuous)).continuousOn).integrableOn_compact
      (isCompact_closedInterior T)
  have hexp : (fun x ↦ p x * (simplexDualBasis T i : Euc[d] → ℝ) x) =
      fun x ↦ ∑ j : Fin (d + 1),
        p (T.points j) * (barycentricCoord T j x * (simplexDualBasis T i : Euc[d] → ℝ) x) := by
    ext x; rw [hbary x, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [hexp, integral_finsetSum Finset.univ fun j _ ↦ hint j]
  simp_rw [integral_const_mul, setIntegral_barycentricCoord_mul_simplexDualBasis]
  simp [Finset.sum_ite_eq]

/-- **Uniform $L^\infty(T)$ bound on `simplexDualBasis`**. -/
theorem exists_abs_simplexDualBasis_le (d : ℕ) [NeZero d] :
    ∃ C_dual > 0, ∀ (T : MeshSimplex[d]) (i : Fin (d + 1)), ∀ x ∈ T.closedInterior,
      |(simplexDualBasis T i : Euc[d] → ℝ) x| ≤ C_dual * (volume.real T.closedInterior)⁻¹ := by
  let M_ref := simplexLocalMassMatrix (refSimplex d)
  let V_ref := volume.real (refSimplex d).closedInterior
  have hV_ref := volume_real_closedInterior_pos (refSimplex d)
  let C_dual : ℝ := V_ref * (∑ m : Fin (d + 1), ∑ j : Fin (d + 1), |M_ref⁻¹ m j|) + 1
  have hC_pos : 0 < C_dual := by
    have : 0 ≤ V_ref * (∑ m : Fin (d + 1), ∑ j : Fin (d + 1), |M_ref⁻¹ m j|) := by positivity
    dsimp only [C_dual]; linarith
  refine ⟨C_dual, hC_pos, fun T i x hx ↦ ?_⟩
  have hV_T := volume_real_closedInterior_pos T
  let s := volume.real T.closedInterior / V_ref
  have hs_pos : 0 < s := div_pos hV_T hV_ref
  have hinv_scale : (simplexLocalMassMatrix T)⁻¹ = s⁻¹ • M_ref⁻¹ := by
    rw [simplexLocalMassMatrix_eq_smul_refSimplex T]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul,
      Matrix.mul_nonsing_inv M_ref (isUnit_det_simplexLocalMassMatrix (refSimplex d))]
  have hbary_01 : ∀ j : Fin (d + 1), |barycentricCoord T j x| ≤ 1 := fun j ↦ by
    have h0 := (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx j
    rw [abs_of_nonneg h0, ← sum_barycentricCoord T x]
    exact Finset.single_le_sum (fun m _ ↦
      (mem_closedInterior_iff_barycentricCoord_nonneg T x).mp hx m) (Finset.mem_univ j)
  rw [simplexDualBasis_apply, hinv_scale]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hs_pos.le),
    show s⁻¹ = V_ref * (volume.real T.closedInterior)⁻¹ by
      dsimp [s]; rw [inv_div, div_eq_mul_inv]]
  have hsum_i : |∑ j : Fin (d + 1), M_ref⁻¹ i j * barycentricCoord T j x| ≤
      ∑ m : Fin (d + 1), ∑ j : Fin (d + 1), |M_ref⁻¹ m j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbary_01 j) (abs_nonneg _)).trans_eq
          (mul_one _)).trans <|
      Finset.single_le_sum (f := fun m : Fin (d + 1) ↦ ∑ j : Fin (d + 1), |M_ref⁻¹ m j|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  calc V_ref * (volume.real T.closedInterior)⁻¹ *
        |∑ j : Fin (d + 1), M_ref⁻¹ i j * barycentricCoord T j x|
      ≤ V_ref * (volume.real T.closedInterior)⁻¹ *
          (∑ m : Fin (d + 1), ∑ j : Fin (d + 1), |M_ref⁻¹ m j|) :=
        mul_le_mul_of_nonneg_left hsum_i (by positivity)
    _ ≤ C_dual * (volume.real T.closedInterior)⁻¹ := by
        have : 0 ≤ (volume.real T.closedInterior)⁻¹ := inv_nonneg.mpr hV_T.le
        dsimp only [C_dual]; nlinarith

end MassMatrixAndDualBasis

end FiniteElement

end
