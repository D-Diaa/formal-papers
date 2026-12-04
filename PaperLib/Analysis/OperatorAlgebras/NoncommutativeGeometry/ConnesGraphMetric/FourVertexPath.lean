module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.ConnesGraphMetric.GraphDirac
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Exact Connes Spectral Distance on the Four-Vertex Path

This module establishes the closed-form two-regime formula for the Connes spectral distance between
the endpoints `0` and `3` of the four-vertex path graph `SimpleGraph.pathGraph 4` equipped with any
strict graph Dirac operator `D : Matrix (Fin 4) (Fin 4) ℝ`, showing in particular that on the
unit-weight four-vertex path the Connes spectral distance equals `2`, strictly below the geodesic
walk distance `3`.

## Main declarations

* `SimpleGraph.fourPathDistFormula`: two-branch closed-form expression for the endpoint spectral
  distance on a weighted four-vertex path with positive edge weights `w₁₂, w₂₃, w₃₄`.
* `SimpleGraph.IsDiracOperator.connesDist_pathGraph_four`: exact endpoint formula for any strict
  graph Dirac operator on `SimpleGraph.pathGraph 4`.
* `SimpleGraph.connesDist_pathGraph_four_diracOfWeight`,
  `SimpleGraph.connesDist_pathGraph_four_unit`: specializations to `G.diracOfWeight w` and unit
  edge weights (`connesDist 0 3 = 2`).

## Source correspondence

Corresponds to `ConnesGraphMetric/FourVertexPath.tex`
(`\label{sec:cgm-four-vertex-path}`):
* `\label{thm:cgm-four-path}`: `SimpleGraph.fourPathDistFormula`,
  `SimpleGraph.IsDiracOperator.connesDist_pathGraph_four`,
  `SimpleGraph.connesDist_pathGraph_four_diracOfWeight`,
  `SimpleGraph.connesDist_pathGraph_four_unit`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal

namespace SimpleGraph

section FourVertexPath

/-- Closed-form two-branch formula for the Connes spectral distance between the endpoints of a
four-vertex weighted path `0 - 1 - 2 - 3` with positive edge weights `w₁₂, w₂₃, w₃₄`. -/
@[expose] noncomputable def fourPathDistFormula (w₁₂ w₂₃ w₃₄ : ℝ) : ℝ :=
  if √(w₁₂ * w₃₄) < w₂₃ then √(w₁₂ ^ 2 + w₂₃ ^ 2) * √(w₃₄ ^ 2 + w₂₃ ^ 2) / w₂₃ else w₁₂ + w₃₄

/-- Definitional unfolding of `SimpleGraph.fourPathDistFormula`. -/
theorem fourPathDistFormula_def (w₁₂ w₂₃ w₃₄ : ℝ) :
    fourPathDistFormula w₁₂ w₂₃ w₃₄ =
      if √(w₁₂ * w₃₄) < w₂₃ then
        √(w₁₂ ^ 2 + w₂₃ ^ 2) * √(w₃₄ ^ 2 + w₂₃ ^ 2) / w₂₃
      else w₁₂ + w₃₄ := rfl

private def bidiagMat (m₁ m₂ m₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then m₁ else if i = 1 ∧ j = 0 then -m₂ else if i = 1 ∧ j = 1 then m₃ else 0

private lemma bidiagMat_mulVec (m₁ m₂ m₃ : ℝ) (v : Fin 2 → ℝ) :
    ((bidiagMat m₁ m₂ m₃) *ᵥ v) 0 = m₁ * v 0 ∧
      ((bidiagMat m₁ m₂ m₃) *ᵥ v) 1 = -m₂ * v 0 + m₃ * v 1 := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [bidiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]; norm_num

private lemma dotProduct_bidiagMat_le {m₁ m₂ m₃ : ℝ} (hB : ‖bidiagMat m₁ m₂ m₃‖ ≤ 1)
    (y x : Fin 2 → ℝ) :
    y 0 * (m₁ * x 0) + y 1 * (-m₂ * x 0 + m₃ * x 1) ≤
      √(y 0 ^ 2 + y 1 ^ 2) * √(x 0 ^ 2 + x 1 ^ 2) := by
  let yE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 y
  let xE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 x
  let Bx : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ((bidiagMat m₁ m₂ m₃) *ᵥ xE.ofLp)
  have hy_norm : ‖yE‖ = √(y 0 ^ 2 + y 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, yE]
  have hx_norm : ‖xE‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, xE]
  obtain ⟨hb0, hb1⟩ := bidiagMat_mulVec m₁ m₂ m₃ x
  have hinner : @inner ℝ _ _ yE Bx = y 0 * (m₁ * x 0) + y 1 * (-m₂ * x 0 + m₃ * x 1) := by
    have hBx0 : Bx.ofLp 0 = ((bidiagMat m₁ m₂ m₃) *ᵥ x) 0 := rfl
    have hBx1 : Bx.ofLp 1 = ((bidiagMat m₁ m₂ m₃) *ᵥ x) 1 := rfl
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, yE,
      hBx0, hBx1, hb0, hb1]
    ring
  calc y 0 * (m₁ * x 0) + y 1 * (-m₂ * x 0 + m₃ * x 1)
      = @inner ℝ _ _ yE Bx := hinner.symm
    _ ≤ ‖yE‖ * ‖Bx‖ := real_inner_le_norm yE Bx
    _ ≤ ‖yE‖ * (‖bidiagMat m₁ m₂ m₃‖ * ‖xE‖) :=
        mul_le_mul_of_nonneg_left ((bidiagMat m₁ m₂ m₃).l2_opNorm_mulVec xE) (norm_nonneg yE)
    _ ≤ ‖yE‖ * (1 * ‖xE‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (norm_nonneg xE)) (norm_nonneg yE)
    _ = √(y 0 ^ 2 + y 1 ^ 2) * √(x 0 ^ 2 + x 1 ^ 2) := by rw [one_mul, hy_norm, hx_norm]

private lemma isAdmissibleDiag_pathGraph_four_iff {D : Matrix (Fin 4) (Fin 4) ℝ}
    (hD : (pathGraph 4).IsDiracOperator D) (a : Fin 4 → ℝ) :
    D.IsAdmissibleDiag a ↔
      ‖bidiagMat ((a 0 - a 1) * D 0 1) ((a 1 - a 2) * D 1 2) ((a 2 - a 3) * D 2 3)‖ ≤ 1 := by
  let m₁ := (a 0 - a 1) * D 0 1
  let m₂ := (a 1 - a 2) * D 1 2
  let m₃ := (a 2 - a 3) * D 2 3
  let B := bidiagMat m₁ m₂ m₃
  let M := ⁅Matrix.diagonal a, D⁆
  have h02 : D 0 2 = 0 :=
    hD.isCompatibleDirac.eq_zero_of_not_adj (by decide) (by simp [pathGraph_adj])
  have h03 : D 0 3 = 0 :=
    hD.isCompatibleDirac.eq_zero_of_not_adj (by decide) (by simp [pathGraph_adj])
  have h13 : D 1 3 = 0 :=
    hD.isCompatibleDirac.eq_zero_of_not_adj (by decide) (by simp [pathGraph_adj])
  have h20 : D 2 0 = 0 := (hD.isSymm.apply 0 2).trans h02
  have h30 : D 3 0 = 0 := (hD.isSymm.apply 0 3).trans h03
  have h31 : D 3 1 = 0 := (hD.isSymm.apply 1 3).trans h13
  have h10 : D 1 0 = D 0 1 := hD.isSymm.apply 0 1
  have h21 : D 2 1 = D 1 2 := hD.isSymm.apply 1 2
  have h32 : D 3 2 = D 2 3 := hD.isSymm.apply 2 3
  have hM_mulVec (u : Fin 4 → ℝ) :
      (M *ᵥ u) 0 = m₁ * u 1 ∧ (M *ᵥ u) 1 = -m₁ * u 0 + m₂ * u 2 ∧
      (M *ᵥ u) 2 = -m₂ * u 1 + m₃ * u 3 ∧ (M *ᵥ u) 3 = -m₃ * u 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [M, m₁, m₂, m₃, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
        Matrix.commutator_diagonal_apply, sub_self, zero_mul, h02, h03, h13, h20, h30, h31,
        h10, h21, h32]
      ring
  rw [Matrix.isAdmissibleDiag_real_iff]
  constructor
  · intro hM; rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_; rw [one_mul]
    let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, x.ofLp 0, 0, x.ofLp 1]
    let Bx : EuclideanSpace ℝ (Fin 2) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) B x
    let Mu : EuclideanSpace ℝ (Fin 4) := (EuclideanSpace.equiv (Fin 4) ℝ).symm (M *ᵥ u.ofLp)
    have hu_norm : ‖u‖ = ‖x‖ :=
      (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg x)).mp
        (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, u])
    have hBx_norm : ‖Bx‖ = ‖Mu‖ := by
      refine (sq_eq_sq₀ (norm_nonneg Bx) (norm_nonneg Mu)).mp ?_
      obtain ⟨hc0, hc1, hc2, hc3⟩ := hM_mulVec u.ofLp
      obtain ⟨hb0, hb1⟩ := bidiagMat_mulVec m₁ m₂ m₃ x.ofLp
      have hBx0 : Bx.ofLp 0 = (bidiagMat m₁ m₂ m₃ *ᵥ x.ofLp) 0 := rfl
      have hBx1 : Bx.ofLp 1 = (bidiagMat m₁ m₂ m₃ *ᵥ x.ofLp) 1 := rfl
      have hm0 : Mu.ofLp 0 = (M *ᵥ u.ofLp) 0 := rfl
      have hm1 : Mu.ofLp 1 = (M *ᵥ u.ofLp) 1 := rfl
      have hm2 : Mu.ofLp 2 = (M *ᵥ u.ofLp) 2 := rfl
      have hm3 : Mu.ofLp 3 = (M *ᵥ u.ofLp) 3 := rfl
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four, Real.norm_eq_abs,
        sq_abs, hBx0, hBx1, hb0, hb1, hm0, hm1, hm2, hm3, hc0, hc1, hc2, hc3]
      simp [u]
    rw [hBx_norm]
    exact (M.l2_opNorm_mulVec u).trans
      ((mul_le_mul hM (le_of_eq hu_norm) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  · intro hB
    have hBt : ‖Bᵀ‖ ≤ 1 := by
      have hconj := Matrix.l2_opNorm_conjTranspose B
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hconj
      exact hconj.trans_le hB
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
    let xEven : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u.ofLp 1, u.ofLp 3]
    let xOdd : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u.ofLp 0, u.ofLp 2]
    let Mu : EuclideanSpace ℝ (Fin 4) :=
      (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) M u
    let bEven : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm (B *ᵥ xEven.ofLp)
    let bOdd : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm (Bᵀ *ᵥ xOdd.ofLp)
    refine (sq_le_sq₀ (norm_nonneg Mu) (norm_nonneg u)).mp ?_
    have hsplit : ‖Mu‖ ^ 2 = ‖bEven‖ ^ 2 + ‖bOdd‖ ^ 2 := by
      obtain ⟨hc0, hc1, hc2, hc3⟩ := hM_mulVec u.ofLp
      obtain ⟨he0, he1⟩ := bidiagMat_mulVec m₁ m₂ m₃ xEven.ofLp
      have hm0 : Mu.ofLp 0 = (M *ᵥ u.ofLp) 0 := rfl
      have hm1 : Mu.ofLp 1 = (M *ᵥ u.ofLp) 1 := rfl
      have hm2 : Mu.ofLp 2 = (M *ᵥ u.ofLp) 2 := rfl
      have hm3 : Mu.ofLp 3 = (M *ᵥ u.ofLp) 3 := rfl
      have hbe0 : bEven.ofLp 0 = m₁ * u.ofLp 1 := he0
      have hbe1 : bEven.ofLp 1 = -m₂ * u.ofLp 1 + m₃ * u.ofLp 3 := he1
      have hbo0 : bOdd.ofLp 0 = m₁ * u.ofLp 0 - m₂ * u.ofLp 2 := by
        change (Bᵀ *ᵥ xOdd.ofLp) 0 = _
        simp only [B, bidiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.transpose_apply, Matrix.of_apply, xOdd, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num; ring
      have hbo1 : bOdd.ofLp 1 = m₃ * u.ofLp 2 := by
        change (Bᵀ *ᵥ xOdd.ofLp) 1 = _
        simp only [B, bidiagMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.transpose_apply, Matrix.of_apply, xOdd, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, Real.norm_eq_abs,
        sq_abs, hm0, hm1, hm2, hm3, hc0, hc1, hc2, hc3, hbe0, hbe1, hbo0, hbo1]
      ring
    have he_le : ‖bEven‖ ^ 2 ≤ ‖xEven‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((B.l2_opNorm_mulVec xEven).trans
        ((mul_le_mul_of_nonneg_right hB (norm_nonneg _)).trans_eq (one_mul _)))
    have ho_le : ‖bOdd‖ ^ 2 ≤ ‖xOdd‖ ^ 2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      ((Bᵀ.l2_opNorm_mulVec xOdd).trans
        ((mul_le_mul_of_nonneg_right hBt (norm_nonneg _)).trans_eq (one_mul _)))
    have hu_split : ‖xEven‖ ^ 2 + ‖xOdd‖ ^ 2 = ‖u‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four, xEven, xOdd,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    linarith

private lemma pathGraph_four_sub_le {D : Matrix (Fin 4) (Fin 4) ℝ}
    (hD : (pathGraph 4).IsDiracOperator D) {a : Fin 4 → ℝ} (ha : D.IsAdmissibleDiag a) :
    a 0 - a 3 ≤ fourPathDistFormula (D 0 1)⁻¹ (D 1 2)⁻¹ (D 2 3)⁻¹ := by
  have hd1 : 0 < D 0 1 := hD.pos_of_adj (by simp [pathGraph_adj])
  have hd2 : 0 < D 1 2 := hD.pos_of_adj (by simp [pathGraph_adj])
  have hd3 : 0 < D 2 3 := hD.pos_of_adj (by simp [pathGraph_adj])
  set w₁ := (D 0 1)⁻¹; set w₂ := (D 1 2)⁻¹; set w₃ := (D 2 3)⁻¹
  have hw₁ : 0 < w₁ := inv_pos.mpr hd1
  have hw₂ : 0 < w₂ := inv_pos.mpr hd2
  have hw₃ : 0 < w₃ := inv_pos.mpr hd3
  let m₁ := (a 0 - a 1) * D 0 1
  let m₂ := (a 1 - a 2) * D 1 2
  let m₃ := (a 2 - a 3) * D 2 3
  have hB : ‖bidiagMat m₁ m₂ m₃‖ ≤ 1 := (isAdmissibleDiag_pathGraph_four_iff hD a).mp ha
  have htel : a 0 - a 3 = w₁ * m₁ + w₂ * m₂ + w₃ * m₃ := by
    have h1 : w₁ * m₁ = a 0 - a 1 := by
      dsimp [w₁, m₁]; rw [← mul_assoc, mul_comm (D 0 1)⁻¹, mul_assoc, inv_mul_cancel₀ hd1.ne',
        mul_one]
    have h2 : w₂ * m₂ = a 1 - a 2 := by
      dsimp [w₂, m₂]; rw [← mul_assoc, mul_comm (D 1 2)⁻¹, mul_assoc, inv_mul_cancel₀ hd2.ne',
        mul_one]
    have h3 : w₃ * m₃ = a 2 - a 3 := by
      dsimp [w₃, m₃]; rw [← mul_assoc, mul_comm (D 2 3)⁻¹, mul_assoc, inv_mul_cancel₀ hd3.ne',
        mul_one]
    linarith
  rw [htel, fourPathDistFormula]; split_ifs with hcond
  · have hcs := dotProduct_bidiagMat_le hB ![w₁, -w₂] ![w₂, -w₃]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq] at hcs
    have hmul : w₂ * (w₁ * m₁ + w₂ * m₂ + w₃ * m₃) ≤
        √(w₁ ^ 2 + w₂ ^ 2) * √(w₃ ^ 2 + w₂ ^ 2) := by
      calc w₂ * (w₁ * m₁ + w₂ * m₂ + w₃ * m₃)
          = w₁ * (m₁ * w₂) + -w₂ * (-m₂ * w₂ + m₃ * -w₃) := by ring
        _ ≤ √(w₁ ^ 2 + w₂ ^ 2) * √(w₂ ^ 2 + w₃ ^ 2) := hcs
        _ = √(w₁ ^ 2 + w₂ ^ 2) * √(w₃ ^ 2 + w₂ ^ 2) := by rw [add_comm (w₂ ^ 2) (w₃ ^ 2)]
    exact (le_div_iff₀ hw₂).mpr (by rwa [mul_comm])
  · have hle_sqrt : w₂ ≤ √(w₁ * w₃) := not_lt.mp hcond
    have hpos_cs := dotProduct_bidiagMat_le hB ![√w₁, -√w₃] ![√w₁, -√w₃]
    have hneg_cs := dotProduct_bidiagMat_le hB ![√w₁, √w₃] ![√w₁, √w₃]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq,
      Real.sq_sqrt hw₁.le, Real.sq_sqrt hw₃.le] at hpos_cs hneg_cs
    rw [Real.mul_self_sqrt (by positivity)] at hpos_cs hneg_cs
    have hprod_sqrt : √w₁ * √w₃ = √(w₁ * w₃) := (Real.sqrt_mul hw₁.le w₃).symm
    have hsq1 : √w₁ * √w₁ = w₁ := Real.mul_self_sqrt hw₁.le
    have hsq3 : √w₃ * √w₃ = w₃ := Real.mul_self_sqrt hw₃.le
    by_cases hm₂ : 0 ≤ m₂
    · have h1 : w₁ * m₁ + √(w₁ * w₃) * m₂ + w₃ * m₃ ≤ w₁ + w₃ := by
        calc w₁ * m₁ + √(w₁ * w₃) * m₂ + w₃ * m₃
            = √w₁ * (m₁ * √w₁) + -√w₃ * (-m₂ * √w₁ + m₃ * -√w₃) := by
              rw [← hprod_sqrt]; linear_combination m₁ * hsq1.symm + m₃ * hsq3.symm
          _ ≤ w₁ + w₃ := hpos_cs
      have h2 : w₂ * m₂ ≤ √(w₁ * w₃) * m₂ := mul_le_mul_of_nonneg_right hle_sqrt hm₂
      linarith
    · have hm₂' : 0 ≤ -m₂ := by linarith
      have h1 : w₁ * m₁ + √(w₁ * w₃) * (-m₂) + w₃ * m₃ ≤ w₁ + w₃ := by
        calc w₁ * m₁ + √(w₁ * w₃) * (-m₂) + w₃ * m₃
            = √w₁ * (m₁ * √w₁) + √w₃ * (-m₂ * √w₁ + m₃ * √w₃) := by
              rw [← hprod_sqrt]; linear_combination m₁ * hsq1.symm + m₃ * hsq3.symm
          _ ≤ w₁ + w₃ := hneg_cs
      have h2 : w₂ * (-m₂) ≤ √(w₁ * w₃) * (-m₂) := mul_le_mul_of_nonneg_right hle_sqrt hm₂'
      have h3 : w₂ * m₂ ≤ w₂ * (-m₂) := mul_le_mul_of_nonneg_left (by linarith) hw₂.le
      linarith

/-- **Exact four-vertex path formula**: for any strict graph Dirac operator `D` on
`SimpleGraph.pathGraph 4`, the Connes spectral distance between endpoints `0` and `3` is given by
`SimpleGraph.fourPathDistFormula (D 0 1)⁻¹ (D 1 2)⁻¹ (D 2 3)⁻¹`. -/
theorem IsDiracOperator.connesDist_pathGraph_four {D : Matrix (Fin 4) (Fin 4) ℝ}
    (hD : (pathGraph 4).IsDiracOperator D) :
    D.connesDist 0 3 = ENNReal.ofReal (fourPathDistFormula (D 0 1)⁻¹ (D 1 2)⁻¹ (D 2 3)⁻¹) := by
  have hd1 : 0 < D 0 1 := hD.pos_of_adj (by simp [pathGraph_adj])
  have hd2 : 0 < D 1 2 := hD.pos_of_adj (by simp [pathGraph_adj])
  have hd3 : 0 < D 2 3 := hD.pos_of_adj (by simp [pathGraph_adj])
  set w₁ := (D 0 1)⁻¹; set w₂ := (D 1 2)⁻¹; set w₃ := (D 2 3)⁻¹
  have hw₁ : 0 < w₁ := inv_pos.mpr hd1
  have hw₂ : 0 < w₂ := inv_pos.mpr hd2
  have hw₃ : 0 < w₃ := inv_pos.mpr hd3
  refine le_antisymm ?_ ?_
  · rw [Matrix.connesDist_le_iff_real]; intro a ha
    refine ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨?_, pathGraph_four_sub_le hD ha⟩)
    have hneg := pathGraph_four_sub_le hD ha.neg
    simp only [Pi.neg_apply] at hneg; linarith
  · rw [fourPathDistFormula]; split_ifs with hcond
    · let S₁ := √(w₁ ^ 2 + w₂ ^ 2)
      let S₃ := √(w₃ ^ 2 + w₂ ^ 2)
      have hS₁ : 0 < S₁ := Real.sqrt_pos.mpr (by positivity)
      have hS₃ : 0 < S₃ := Real.sqrt_pos.mpr (by positivity)
      have hS₁_sq : S₁ ^ 2 = w₁ ^ 2 + w₂ ^ 2 := Real.sq_sqrt (by positivity)
      have hS₃_sq : S₃ ^ 2 = w₃ ^ 2 + w₂ ^ 2 := Real.sq_sqrt (by positivity)
      let m₁ := w₁ * S₃ / (w₂ * S₁)
      let m₂ := (w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2) / (w₂ ^ 2 * S₁ * S₃)
      let m₃ := w₃ * S₁ / (w₂ * S₃)
      let a : Fin 4 → ℝ := ![w₁ * m₁ + w₂ * m₂ + w₃ * m₃, w₂ * m₂ + w₃ * m₃, w₃ * m₃, 0]
      have ha_adm : D.IsAdmissibleDiag a := by
        rw [isAdmissibleDiag_pathGraph_four_iff hD a]
        have he1 : (a 0 - a 1) * D 0 1 = m₁ := by
          have ha0 : a 0 = w₁ * m₁ + w₂ * m₂ + w₃ * m₃ := rfl
          have ha1 : a 1 = w₂ * m₂ + w₃ * m₃ := rfl
          rw [ha0, ha1]
          have : w₁ * m₁ * D 0 1 = m₁ := by
            dsimp [w₁]; rw [mul_comm _ m₁, mul_assoc, inv_mul_cancel₀ hd1.ne', mul_one]
          linarith
        have he2 : (a 1 - a 2) * D 1 2 = m₂ := by
          have ha1 : a 1 = w₂ * m₂ + w₃ * m₃ := rfl
          have ha2 : a 2 = w₃ * m₃ := rfl
          rw [ha1, ha2]
          have : w₂ * m₂ * D 1 2 = m₂ := by
            dsimp [w₂]; rw [mul_comm _ m₂, mul_assoc, inv_mul_cancel₀ hd2.ne', mul_one]
          linarith
        have he3 : (a 2 - a 3) * D 2 3 = m₃ := by
          have ha2 : a 2 = w₃ * m₃ := rfl
          have ha3 : a 3 = 0 := rfl
          rw [ha2, ha3, sub_zero]
          dsimp [w₃]; rw [mul_comm _ m₃, mul_assoc, inv_mul_cancel₀ hd3.ne', mul_one]
        rw [he1, he2, he3, Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_; rw [one_mul]
        let Bz : EuclideanSpace ℝ (Fin 2) :=
          (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (bidiagMat m₁ m₂ m₃) z
        refine (sq_le_sq₀ (norm_nonneg Bz) (norm_nonneg z)).mp ?_
        obtain ⟨hb0, hb1⟩ := bidiagMat_mulVec m₁ m₂ m₃ z.ofLp
        have hBz_sq : ‖Bz‖ ^ 2 = (m₁ * z.ofLp 0) ^ 2 + (-m₂ * z.ofLp 0 + m₃ * z.ofLp 1) ^ 2 := by
          have h0 : Bz.ofLp 0 = ((bidiagMat m₁ m₂ m₃) *ᵥ z.ofLp) 0 := rfl
          have h1 : Bz.ofLp 1 = ((bidiagMat m₁ m₂ m₃) *ᵥ z.ofLp) 1 := rfl
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, h0, h1,
            hb0, hb1]
        have hz_sq : ‖z‖ ^ 2 = (z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2 := by
          simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        rw [hBz_sq, hz_sq]
        have hlt_sq : w₁ * w₃ < w₂ ^ 2 := by
          have h1 := mul_lt_mul'' hcond hcond (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          rwa [Real.mul_self_sqrt (by positivity), ← sq] at h1
        have hlt4 : w₁ ^ 2 * w₃ ^ 2 < w₂ ^ 4 := by
          have hmul := mul_lt_mul'' hlt_sq hlt_sq (by positivity) (by positivity)
          linarith [show (w₁ * w₃) * (w₁ * w₃) = w₁ ^ 2 * w₃ ^ 2 by ring,
            show w₂ ^ 2 * w₂ ^ 2 = w₂ ^ 4 by ring]
        let K : ℝ := w₂ ^ 2 * S₁ * S₃
        have hK_pos : 0 < K := by positivity
        have hKm1 : K * m₁ = w₁ * w₂ * S₃ ^ 2 := by dsimp [K, m₁]; field_simp
        have hKm2 : K * m₂ = w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2 := by dsimp [K, m₂]; field_simp
        have hKm3 : K * m₃ = w₂ * w₃ * S₁ ^ 2 := by dsimp [K, m₃]; field_simp
        have hK2 : K ^ 2 = w₂ ^ 4 * (w₁ ^ 2 + w₂ ^ 2) * (w₃ ^ 2 + w₂ ^ 2) := by
          calc K ^ 2 = w₂ ^ 4 * S₁ ^ 2 * S₃ ^ 2 := by dsimp [K]; ring
            _ = w₂ ^ 4 * (w₁ ^ 2 + w₂ ^ 2) * (w₃ ^ 2 + w₂ ^ 2) := by rw [hS₁_sq, hS₃_sq]
        suffices hmul : K ^ 2 * ((m₁ * z.ofLp 0) ^ 2 + (-m₂ * z.ofLp 0 + m₃ * z.ofLp 1) ^ 2) ≤
            K ^ 2 * ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2) from
          le_of_mul_le_mul_left hmul (sq_pos_of_pos hK_pos)
        have hLHS : K ^ 2 * ((m₁ * z.ofLp 0) ^ 2 + (-m₂ * z.ofLp 0 + m₃ * z.ofLp 1) ^ 2) =
            (w₁ * w₂ * (w₃ ^ 2 + w₂ ^ 2) * z.ofLp 0) ^ 2 +
              (-(w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2) * z.ofLp 0 +
                w₂ * w₃ * (w₁ ^ 2 + w₂ ^ 2) * z.ofLp 1) ^ 2 := by
          calc K ^ 2 * ((m₁ * z.ofLp 0) ^ 2 + (-m₂ * z.ofLp 0 + m₃ * z.ofLp 1) ^ 2)
              = (K * m₁ * z.ofLp 0) ^ 2 + (-(K * m₂) * z.ofLp 0 + K * m₃ * z.ofLp 1) ^ 2 := by ring
            _ = _ := by rw [hKm1, hKm2, hKm3, hS₁_sq, hS₃_sq]
        rw [hLHS, hK2]
        have hdiff : w₂ ^ 4 * (w₁ ^ 2 + w₂ ^ 2) * (w₃ ^ 2 + w₂ ^ 2) *
            ((z.ofLp 0) ^ 2 + (z.ofLp 1) ^ 2) -
            ((w₁ * w₂ * (w₃ ^ 2 + w₂ ^ 2) * z.ofLp 0) ^ 2 +
              (-(w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2) * z.ofLp 0 +
                w₂ * w₃ * (w₁ ^ 2 + w₂ ^ 2) * z.ofLp 1) ^ 2) =
            (w₁ ^ 2 + w₂ ^ 2) * (w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2) *
              (w₃ * z.ofLp 0 + w₂ * z.ofLp 1) ^ 2 := by ring
        have hnn : 0 ≤ (w₁ ^ 2 + w₂ ^ 2) * (w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2) *
            (w₃ * z.ofLp 0 + w₂ * z.ofLp 1) ^ 2 :=
          mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
        linarith
      have hval : a 0 - a 3 = S₁ * S₃ / w₂ := by
        have ha0 : a 0 = w₁ * m₁ + w₂ * m₂ + w₃ * m₃ := rfl
        have ha3 : a 3 = 0 := rfl
        rw [ha0, ha3, sub_zero]
        have hobj : (w₂ * S₁ * S₃) * (w₁ * m₁ + w₂ * m₂ + w₃ * m₃) = S₁ ^ 2 * S₃ ^ 2 := by
          have t1 : (w₂ * S₁ * S₃) * (w₁ * m₁) = w₁ ^ 2 * S₃ ^ 2 := by dsimp [m₁]; field_simp
          have t2 : (w₂ * S₁ * S₃) * (w₂ * m₂) = w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2 := by
            dsimp [m₂]; field_simp
          have t3 : (w₂ * S₁ * S₃) * (w₃ * m₃) = w₃ ^ 2 * S₁ ^ 2 := by dsimp [m₃]; field_simp
          calc (w₂ * S₁ * S₃) * (w₁ * m₁ + w₂ * m₂ + w₃ * m₃)
              = w₁ ^ 2 * S₃ ^ 2 + (w₂ ^ 4 - w₁ ^ 2 * w₃ ^ 2) + w₃ ^ 2 * S₁ ^ 2 := by
                linarith [t1, t2, t3]
            _ = (w₁ ^ 2 + w₂ ^ 2) * (w₃ ^ 2 + w₂ ^ 2) := by rw [hS₁_sq, hS₃_sq]; ring
            _ = S₁ ^ 2 * S₃ ^ 2 := by rw [hS₁_sq, hS₃_sq]
        rw [eq_div_iff hw₂.ne']
        exact mul_left_cancel₀ (mul_ne_zero hS₁.ne' hS₃.ne') (by linear_combination hobj)
      have hle := Matrix.le_connesDist_of_isAdmissibleDiag_real ha_adm 0 3
      rwa [hval, abs_of_pos (by positivity)] at hle
    · let a : Fin 4 → ℝ := ![w₁ + w₃, w₃, w₃, 0]
      have ha_adm : D.IsAdmissibleDiag a := by
        rw [isAdmissibleDiag_pathGraph_four_iff hD a]
        have he1 : (a 0 - a 1) * D 0 1 = 1 := by
          have : a 0 - a 1 = w₁ := by simp [a]
          rw [this]; exact inv_mul_cancel₀ hd1.ne'
        have he2 : (a 1 - a 2) * D 1 2 = 0 := by
          have : a 1 - a 2 = 0 := by simp [a]
          rw [this, zero_mul]
        have he3 : (a 2 - a 3) * D 2 3 = 1 := by
          have ha2 : a 2 = w₃ := rfl
          have ha3 : a 3 = 0 := rfl
          rw [ha2, ha3, sub_zero]; exact inv_mul_cancel₀ hd3.ne'
        rw [he1, he2, he3]
        have hB1 : bidiagMat 1 0 1 = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [bidiagMat]
        rw [hB1]; exact Matrix.l2_opNorm_one_le
      have hle := Matrix.le_connesDist_of_isAdmissibleDiag_real ha_adm 0 3
      have hval : |a 0 - a 3| = w₁ + w₃ := by
        have ha0 : a 0 = w₁ + w₃ := rfl
        have ha3 : a 3 = 0 := rfl
        rw [ha0, ha3, sub_zero, abs_of_pos (by positivity)]
      rwa [hval] at hle

/-- Convenience form of `IsDiracOperator.connesDist_pathGraph_four` for `diracOfWeight w`. -/
theorem connesDist_pathGraph_four_diracOfWeight {w : Fin 4 → Fin 4 → ℝ}
    (hw : (pathGraph 4).IsPosEdgeWeight w) :
    ((pathGraph 4).diracOfWeight w).connesDist 0 3 =
      ENNReal.ofReal (fourPathDistFormula (w 0 1) (w 1 2) (w 2 3)) := by
  rw [(isDiracOperator_diracOfWeight hw).connesDist_pathGraph_four,
    diracOfWeight_apply_of_adj w (by simp [pathGraph_adj] : (pathGraph 4).Adj 0 1),
    diracOfWeight_apply_of_adj w (by simp [pathGraph_adj] : (pathGraph 4).Adj 1 2),
    diracOfWeight_apply_of_adj w (by simp [pathGraph_adj] : (pathGraph 4).Adj 2 3),
    inv_inv, inv_inv, inv_inv]

/-- Unit-weight specialization on `SimpleGraph.pathGraph 4`: `connesDist 0 3 = 2`. -/
theorem connesDist_pathGraph_four_unit :
    ((pathGraph 4).diracOfWeight (fun _ _ ↦ 1)).connesDist 0 3 = 2 := by
  rw [connesDist_pathGraph_four_diracOfWeight (isPosEdgeWeight_const _ one_pos)]
  simp [fourPathDistFormula, one_add_one_eq_two]

end FourVertexPath

end SimpleGraph
