/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteElement.RectangularRT0.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Cell-Local Velocity Stiffness Forms for Rectangular `RT₀`

Develops hat basis fields and cell-local $\mathrm{RT}_0$ velocity bilinear forms on arbitrary
non-uniform $d$-dimensional Cartesian grids `PaperLib.NumericalAnalysis.TPFA.CartesianGrid d`:

1. **Hat basis fields**: face-unit flux vectors `rt0FaceHat`, face-sum decomposition
   `rt0CellField_eq_sum_cellFaces`, and cell divergence identities `rt0CellDiv_hat_of_mem` and
   `rt0CellDiv_hat_of_notMem`.
2. **Cellwise stiffness predicate (`IsCellStiffness`)**: bilinearity, symmetry, face localization,
   and cellwise positive definiteness on `G.cellFacesFinset K`, without ungrounded proxy structs.
3. **Verified stiffness instances**:
   * Exact $L^2$-integral stiffness `rt0MatrixCellInner G M` for any measurable uniformly elliptic
     symmetric positive definite (SPD) matrix field $M(x)$, plus `isUniformlyElliptic_inv` and
     `isCellStiffness_rt0MatrixCellInner_inv` for inverse permeability $K(x)^{-1}$.
   * Diagonal trapezoidal quadrature `rt0DiagTrapCellInner G diagM` for positive diagonal weights.

## Main declarations

* `FiniteElement.RectangularRT0.rt0FaceHat`,
  `FiniteElement.RectangularRT0.rt0CellField_eq_sum_cellFaces`,
  `FiniteElement.RectangularRT0.rt0CellDiv_hat_of_mem`,
  `FiniteElement.RectangularRT0.rt0CellDiv_hat_of_notMem`
* `FiniteElement.RectangularRT0.IsCellStiffness`,
  `FiniteElement.RectangularRT0.rt0MatrixCellInner`,
  `FiniteElement.RectangularRT0.rt0DiagTrapCellInner`,
  `FiniteElement.RectangularRT0.isUniformlyElliptic_inv`,
  `FiniteElement.RectangularRT0.isCellStiffness_rt0MatrixCellInner`,
  `FiniteElement.RectangularRT0.isCellStiffness_rt0MatrixCellInner_inv`,
  `FiniteElement.RectangularRT0.isCellStiffness_rt0DiagTrapCellInner`
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib.NumericalAnalysis.TPFA Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace FiniteElement.RectangularRT0

section StiffnessForms

variable {d : ℕ} (G : CartesianGrid d)

/-- Unit normal-flux hat vector $\mathbf{e}_\sigma : \mathrm{FaceIdx} \to \mathbb{R}$ equal to
`1` on face `σ` and `0` on all other faces. -/
def rt0FaceHat (σ : G.FaceIdx) : G.FaceIdx → ℝ := Pi.single σ 1

theorem rt0FaceHat_def (σ : G.FaceIdx) : rt0FaceHat G σ = Pi.single σ 1 := rfl

@[simp, grind =]
theorem rt0FaceHat_apply_self (σ : G.FaceIdx) : rt0FaceHat G σ σ = 1 := by
  classical
  simp [rt0FaceHat_def]

@[simp, grind =]
theorem rt0FaceHat_apply_ne {σ τ : G.FaceIdx} (h : τ ≠ σ) : rt0FaceHat G σ τ = 0 := by
  classical
  simp [rt0FaceHat_def, h]

theorem rt0FaceHat_apply (σ τ : G.FaceIdx) :
    rt0FaceHat G σ τ = if τ = σ then 1 else 0 := by
  by_cases h : τ = σ
  · subst h; simp
  · simp [h]

theorem rt0CellField_eq_of_eqOn {φ₁ φ₂ : G.FaceIdx → ℝ} {K : G.CellIdx}
    (h : ∀ σ ∈ G.cellFacesFinset K, φ₁ σ = φ₂ σ) (x : EuclideanSpace ℝ (Fin d)) :
    rt0CellField G φ₁ K x = rt0CellField G φ₂ K x := by
  ext j
  simp only [rt0CellField_apply, rt0CellCoord_def,
    h _ (cellSideFace_mem_cellFacesFinset G K j true),
    h _ (cellSideFace_mem_cellFacesFinset G K j false)]

private lemma rt0CellField_sum_faces (s : Finset G.FaceIdx) (c : G.FaceIdx → ℝ)
    (K : G.CellIdx) (x : EuclideanSpace ℝ (Fin d)) :
    rt0CellField G (fun τ ↦ ∑ σ ∈ s, c σ * rt0FaceHat G σ τ) K x =
      ∑ σ ∈ s, c σ • rt0CellField G (rt0FaceHat G σ) K x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact rt0CellField_zero G K x
  | @insert σ s hσ ih =>
    simp_rw [Finset.sum_insert hσ]
    have hadd : (fun τ ↦ c σ * rt0FaceHat G σ τ + ∑ σ' ∈ s, c σ' * rt0FaceHat G σ' τ) =
        (c σ • rt0FaceHat G σ) + fun τ ↦ ∑ σ' ∈ s, c σ' * rt0FaceHat G σ' τ := by
      ext τ; simp [smul_eq_mul]
    rw [hadd, rt0CellField_add, rt0CellField_smul, ih]

theorem rt0CellField_eq_sum_cellFaces (ψ : G.FaceIdx → ℝ) (K : G.CellIdx)
    (x : EuclideanSpace ℝ (Fin d)) :
    rt0CellField G ψ K x =
      ∑ σ ∈ G.cellFacesFinset K, ψ σ • rt0CellField G (rt0FaceHat G σ) K x := by
  rw [← rt0CellField_sum_faces]
  refine rt0CellField_eq_of_eqOn G (fun τ hτ ↦ ?_) x
  rw [Finset.sum_eq_single τ
    (fun σ _ hστ ↦ by rw [rt0FaceHat_apply_ne G hστ.symm, mul_zero])
    (fun habs ↦ absurd hτ habs), rt0FaceHat_apply_self, mul_one]

theorem rt0CellDiv_hat_of_mem {K : G.CellIdx} {σ : G.FaceIdx} (hσ : σ ∈ G.cellFacesFinset K) :
    cellVolume G K * rt0CellDiv G (rt0FaceHat G σ) K = cellFaceSign G K σ * faceArea G σ := by
  rw [cellVolume_mul_rt0CellDiv_eq_sum_cellFaces, Finset.sum_eq_single σ
    (fun τ _ hτσ ↦ by rw [rt0FaceHat_apply_ne G hτσ, mul_zero])
    (fun habs ↦ absurd hσ habs), rt0FaceHat_apply_self, mul_one, mul_comm]

theorem rt0CellDiv_hat_of_notMem {K : G.CellIdx} {σ : G.FaceIdx}
    (hσ : σ ∉ G.cellFacesFinset K) : rt0CellDiv G (rt0FaceHat G σ) K = 0 := by
  have hmul : cellVolume G K * rt0CellDiv G (rt0FaceHat G σ) K = 0 := by
    rw [cellVolume_mul_rt0CellDiv_eq_sum_cellFaces]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hne : τ ≠ σ := fun heq ↦ hσ (heq ▸ hτ)
    rw [rt0FaceHat_apply_ne G hne, mul_zero]
  exact (mul_eq_zero.1 hmul).resolve_left (cellVolume_pos G K).ne'

/-- Symmetry, bilinearity, localization to cell faces, and cellwise positive definiteness for
cell-local $\mathrm{RT}_0$ velocity inner products `aCell`. -/
def IsCellStiffness (aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ) : Prop :=
  (∀ K φ ψ χ, aCell K (φ + ψ) χ = aCell K φ χ + aCell K ψ χ) ∧
  (∀ K c φ χ, aCell K (c • φ) χ = c * aCell K φ χ) ∧
  (∀ K φ ψ, aCell K φ ψ = aCell K ψ φ) ∧
  (∀ K φ ψ, aCell K φ ψ = ∑ σ ∈ G.cellFacesFinset K, ψ σ * aCell K φ (rt0FaceHat G σ)) ∧
  (∀ K φ, (∀ σ ∈ G.cellFacesFinset K, φ σ = 0) → aCell K φ φ = 0) ∧
  (∀ K φ, (∃ σ ∈ G.cellFacesFinset K, φ σ ≠ 0) → 0 < aCell K φ φ)

@[simp, grind =]
theorem isCellStiffness_iff {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ} :
    IsCellStiffness G aCell ↔
      (∀ K φ ψ χ, aCell K (φ + ψ) χ = aCell K φ χ + aCell K ψ χ) ∧
      (∀ K c φ χ, aCell K (c • φ) χ = c * aCell K φ χ) ∧
      (∀ K φ ψ, aCell K φ ψ = aCell K ψ φ) ∧
      (∀ K φ ψ, aCell K φ ψ = ∑ σ ∈ G.cellFacesFinset K, ψ σ * aCell K φ (rt0FaceHat G σ)) ∧
      (∀ K φ, (∀ σ ∈ G.cellFacesFinset K, φ σ = 0) → aCell K φ φ = 0) ∧
      (∀ K φ, (∃ σ ∈ G.cellFacesFinset K, φ σ ≠ 0) → 0 < aCell K φ φ) := Iff.rfl

section CellStiffnessAPI

variable {G} {aCell : G.CellIdx → (G.FaceIdx → ℝ) → (G.FaceIdx → ℝ) → ℝ}

theorem IsCellStiffness.add_right (ha : IsCellStiffness G aCell) (K : G.CellIdx)
    (φ ψ χ : G.FaceIdx → ℝ) : aCell K φ (ψ + χ) = aCell K φ ψ + aCell K φ χ := by
  rw [ha.2.2.1 K φ, ha.1, ha.2.2.1 K ψ, ha.2.2.1 K χ]

theorem IsCellStiffness.smul_right (ha : IsCellStiffness G aCell) (K : G.CellIdx) (c : ℝ)
    (φ ψ : G.FaceIdx → ℝ) : aCell K φ (c • ψ) = c * aCell K φ ψ := by
  rw [ha.2.2.1 K φ, ha.2.1, ha.2.2.1 K ψ]

theorem IsCellStiffness.zero_left (ha : IsCellStiffness G aCell) (K : G.CellIdx)
    (ψ : G.FaceIdx → ℝ) : aCell K 0 ψ = 0 := by
  simpa using ha.2.1 K 0 0 ψ

theorem IsCellStiffness.zero_right (ha : IsCellStiffness G aCell) (K : G.CellIdx)
    (φ : G.FaceIdx → ℝ) : aCell K φ 0 = 0 := by
  rw [ha.2.2.1, ha.zero_left]

theorem IsCellStiffness.self_nonneg (ha : IsCellStiffness G aCell) (K : G.CellIdx)
    (φ : G.FaceIdx → ℝ) : 0 ≤ aCell K φ φ := by
  by_cases h : ∀ σ ∈ G.cellFacesFinset K, φ σ = 0
  · exact (ha.2.2.2.2.1 K φ h).ge
  · push Not at h; exact (ha.2.2.2.2.2 K φ h).le

theorem IsCellStiffness.self_eq_zero_iff (ha : IsCellStiffness G aCell) (K : G.CellIdx)
    (φ : G.FaceIdx → ℝ) : aCell K φ φ = 0 ↔ ∀ σ ∈ G.cellFacesFinset K, φ σ = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hex ↦ ?_, ha.2.2.2.2.1 K φ⟩
  push Not at hex; exact (ha.2.2.2.2.2 K φ hex).ne' h0

theorem IsCellStiffness.eq_of_eqOn (ha : IsCellStiffness G aCell) (K : G.CellIdx)
    {φ₁ φ₂ : G.FaceIdx → ℝ} (h : ∀ σ ∈ G.cellFacesFinset K, φ₁ σ = φ₂ σ)
    (ψ : G.FaceIdx → ℝ) : aCell K φ₁ ψ = aCell K φ₂ ψ := by
  rw [ha.2.2.1 K φ₁, ha.2.2.2.1 K ψ φ₁, ha.2.2.1 K φ₂, ha.2.2.2.1 K ψ φ₂]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [h σ hσ]

theorem IsCellStiffness.hat_of_notMem (ha : IsCellStiffness G aCell) (K : G.CellIdx)
    (φ : G.FaceIdx → ℝ) {σ : G.FaceIdx} (hσ : σ ∉ G.cellFacesFinset K) :
    aCell K φ (rt0FaceHat G σ) = 0 := by
  have h0 : ∀ τ ∈ G.cellFacesFinset K, rt0FaceHat G σ τ = (0 : G.FaceIdx → ℝ) τ :=
    fun τ hτ ↦ rt0FaceHat_apply_ne G fun heq ↦ hσ (heq ▸ hτ)
  rw [ha.2.2.1 K φ, ha.eq_of_eqOn K h0, ha.zero_left]

end CellStiffnessAPI

/-- Exact $L^2$-integral cellwise bilinear form
$a_K(\phi, \psi) = \int_K \langle M(x)\,\mathbf{v}_\phi(x), \mathbf{v}_\psi(x) \rangle\,dx$
induced by a matrix-valued tensor field `M`. -/
def rt0MatrixCellInner (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (K : G.CellIdx) (φ ψ : G.FaceIdx → ℝ) : ℝ :=
  ∫ x in G.cellSet K, ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫

theorem rt0MatrixCellInner_def (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (K : G.CellIdx) (φ ψ : G.FaceIdx → ℝ) :
    rt0MatrixCellInner G M K φ ψ =
      ∫ x in G.cellSet K, ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫ := rfl

@[simp, grind =]
theorem rt0MatrixCellInner_one (K : G.CellIdx) (φ ψ : G.FaceIdx → ℝ) :
    rt0MatrixCellInner G (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) K φ ψ =
      ∫ x in G.cellSet K, ⟪rt0Field G φ x, rt0Field G ψ x⟫ := by
  simp [rt0MatrixCellInner_def]

private lemma inner_posSemidef_cauchy_schwarz {A : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : A.IsSymm) (hnn : ∀ v, 0 ≤ ⟪A.toEuclideanLin v, v⟫)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪A.toEuclideanLin x, y⟫ ^ 2 ≤ ⟪A.toEuclideanLin x, x⟫ * ⟪A.toEuclideanLin y, y⟫ := by
  have hS : A.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 (Matrix.isHermitian_iff_isSymm.2 hSymm)
  let a := ⟪A.toEuclideanLin x, x⟫
  let b := ⟪A.toEuclideanLin x, y⟫
  let c := ⟪A.toEuclideanLin y, y⟫
  have ha : 0 ≤ a := hnn x
  have hxy : ⟪A.toEuclideanLin y, x⟫ = b :=
    (real_inner_comm _ _).trans (hS x y).symm
  have hquad : ∀ s t : ℝ, ⟪A.toEuclideanLin (s • x - t • y), s • x - t • y⟫ =
      s ^ 2 * a - 2 * s * t * b + t ^ 2 * c := fun s t ↦ by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial, a, b, c, hxy]
    ring
  by_cases ha0 : a = 0
  · have hq1 := hnn ((c + 1) • x - (2 * b) • y)
    rw [hquad, ha0] at hq1
    have hb0 : b = 0 := by nlinarith [hq1]
    dsimp only [a, b, c] at ha0 hb0
    rw [ha0, hb0]; norm_num
  · have hq := hnn (b • x - a • y)
    rw [hquad] at hq
    have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hexp : b ^ 2 * a - 2 * b * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
    rw [hexp] at hq
    have hdiff : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hq hap
    dsimp only [a, b, c] at hdiff; linarith

private lemma toEuclideanLin_norm_le_of_inner_le {A : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : A.IsSymm) (hnn : ∀ v, 0 ≤ ⟪A.toEuclideanLin v, v⟫)
    {cMax : ℝ} (hcMax : 0 ≤ cMax) (hUp : ∀ v, ⟪A.toEuclideanLin v, v⟫ ≤ cMax * ‖v‖ ^ 2)
    (v : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin v‖ ≤ cMax * ‖v‖ := by
  let w := A.toEuclideanLin v
  have hnorm : ‖w‖ ^ 4 = (⟪A.toEuclideanLin v, w⟫) ^ 2 := by
    rw [real_inner_self_eq_norm_sq w]; ring
  have hcs := inner_posSemidef_cauchy_schwarz hSymm hnn v w
  have hbound : ‖w‖ ^ 4 ≤ (cMax * ‖v‖ ^ 2) * (cMax * ‖w‖ ^ 2) :=
    hnorm ▸ hcs.trans (mul_le_mul (hUp v) (hUp w) (hnn w) (mul_nonneg hcMax (sq_nonneg _)))
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; positivity
  · have hwp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have hsq : ‖w‖ ^ 2 ≤ (cMax * ‖v‖) ^ 2 := by nlinarith [sq_pos_of_pos hwp]
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hcMax (norm_nonneg _))).2

/-- Uniformly elliptic symmetric matrix bounds `cMin * ‖v‖^2 ≤ ⟪A v, v⟫ ≤ cMax * ‖v‖^2` with
`0 < cMin` and `0 < d` imply `A.PosDef`, symmetry of `A⁻¹`, and reversed ellipticity bounds for
`A⁻¹`. -/
theorem isUniformlyElliptic_inv (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ} (hSymm : A.IsSymm)
    {cMin cMax : ℝ} (hcMin : 0 < cMin) (hLo : ∀ v, cMin * ‖v‖ ^ 2 ≤ ⟪A.toEuclideanLin v, v⟫)
    (hUp : ∀ v, ⟪A.toEuclideanLin v, v⟫ ≤ cMax * ‖v‖ ^ 2) :
    A.PosDef ∧ A⁻¹.IsSymm ∧
      (∀ v : EuclideanSpace ℝ (Fin d), (1 / cMax) * ‖v‖ ^ 2 ≤ ⟪A⁻¹.toEuclideanLin v, v⟫) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), ⟪A⁻¹.toEuclideanLin v, v⟫ ≤ (1 / cMin) * ‖v‖ ^ 2) := by
  have hcMax : 0 < cMax := by
    let e := CartesianGrid.basisVec (d := d) ⟨0, hd⟩
    have he : ‖e‖ = 1 := CartesianGrid.norm_basisVec _
    have h1 := hLo e; have h2 := hUp e
    rw [he] at h1 h2; linarith
  have hPD : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2
      ⟨Matrix.isHermitian_iff_isSymm.2 hSymm, fun x hx ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun h ↦ hx (congrArg WithLp.ofLp h)
    have hpos : 0 < cMin * ‖v‖ ^ 2 := mul_pos hcMin (sq_pos_of_pos (norm_pos_iff.2 hv))
    have hdot : star x ⬝ᵥ A.mulVec x = ⟪A.toEuclideanLin v, v⟫ := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, v]
    exact hdot ▸ hpos.trans_le (hLo v)
  have hSymmInv : A⁻¹.IsSymm := hPD.inv.isHermitian.isSymm
  have hinvMul (v : EuclideanSpace ℝ (Fin d)) : A.toEuclideanLin (A⁻¹.toEuclideanLin v) = v := by
    have hA : A * A⁻¹ = 1 :=
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hPD.isUnit)
    have hcomp := congrArg (· v) (Matrix.toLpLin_mul_same (p := 2) A A⁻¹)
    simpa [Matrix.toEuclideanLin, hA] using hcomp.symm
  have hUpNorm : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖A.toEuclideanLin u‖ ^ 2 ≤ cMax * ⟪A.toEuclideanLin u, u⟫ := fun u ↦ by
    let w := A.toEuclideanLin u
    have hnn : ∀ z, 0 ≤ ⟪A.toEuclideanLin z, z⟫ := fun z ↦
      (mul_nonneg hcMin.le (sq_nonneg _)).trans (hLo z)
    have hcs := inner_posSemidef_cauchy_schwarz hSymm hnn u w
    have hw4 : (‖w‖ ^ 2) ^ 2 ≤ ⟪A.toEuclideanLin u, u⟫ * (cMax * ‖w‖ ^ 2) := by
      have h1 : ⟪A.toEuclideanLin u, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
      rw [h1] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_left (hUp w) (hnn u))
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg hcMax.le (hnn u)
    · have hwp : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))
      nlinarith
  have hLoInv : ∀ v : EuclideanSpace ℝ (Fin d),
      (1 / cMax) * ‖v‖ ^ 2 ≤ ⟪A⁻¹.toEuclideanLin v, v⟫ := fun v ↦ by
    let u := A⁻¹.toEuclideanLin v
    have hAu : A.toEuclideanLin u = v := hinvMul v
    have h1 := hUpNorm u
    rw [hAu] at h1
    have heq : ⟪A⁻¹.toEuclideanLin v, v⟫ = ⟪v, u⟫ := by
      change ⟪u, v⟫ = ⟪v, u⟫
      exact real_inner_comm v u
    rw [heq, one_div]; exact (inv_mul_le_iff₀ hcMax).2 h1
  have hUpInv : ∀ v : EuclideanSpace ℝ (Fin d),
      ⟪A⁻¹.toEuclideanLin v, v⟫ ≤ (1 / cMin) * ‖v‖ ^ 2 := fun v ↦ by
    let u := A⁻¹.toEuclideanLin v
    have hAu : A.toEuclideanLin u = v := hinvMul v
    have h1 : cMin * ‖u‖ ^ 2 ≤ ⟪A.toEuclideanLin u, u⟫ := hLo u
    have h2 : ⟪A.toEuclideanLin u, u⟫ = ⟪u, v⟫ := by rw [real_inner_comm, hAu]
    have h3 : ⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    have h4 : cMin * ‖u‖ ≤ ‖v‖ := by
      by_cases hu0 : ‖u‖ = 0
      · rw [hu0, mul_zero]; exact norm_nonneg _
      · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
        nlinarith
    have h5 : ⟪A⁻¹.toEuclideanLin v, v⟫ = ⟪u, v⟫ := rfl
    rw [h5]
    exact h3.trans ((mul_le_mul_of_nonneg_right ((le_div_iff₀' hcMin).2 h4)
      (norm_nonneg v)).trans_eq (by ring))
  exact ⟨hPD, hSymmInv, hLoInv, hUpInv⟩

theorem measurable_matrix_inv :
    Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  have hentry : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A⁻¹ i j) =
      fun A ↦ A.det⁻¹ * A.adjugate i j := by
    ext A; simp [Matrix.inv_def]
  rw [hentry]
  have hdet : Continuous (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) := continuous_id.matrix_det
  have hadj : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A.adjugate i j) :=
    Continuous.matrix_elem
      (Continuous.matrix_adjugate (A := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A) continuous_id) i j
  exact (hdet.measurable.inv).mul hadj.measurable

private lemma aestronglyMeasurable_matrix_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {M : α → Matrix (Fin d) (Fin d) ℝ} (hM : AEStronglyMeasurable M μ) :
    AEStronglyMeasurable (fun x ↦ (M x)⁻¹) μ := by
  have hsymm_cont : Continuous (Matrix.of.symm : Matrix (Fin d) (Fin d) ℝ → Fin d → Fin d → ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Continuous.matrix_elem (A := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A) continuous_id i j
  have hM_pi : AEMeasurable (fun x ↦ Matrix.of.symm (M x)) μ :=
    (hsymm_cont.comp_aestronglyMeasurable hM).aemeasurable
  have hinv_meas : Measurable (fun f : Fin d → Fin d → ℝ ↦ Matrix.of.symm (Matrix.of f)⁻¹) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦
      ((measurable_matrix_inv (d := d)).comp (Matrix.measurable_of _ _ _)).eval_matrix
  have hpi : AEMeasurable (fun x ↦ Matrix.of.symm (M x)⁻¹) μ :=
    hinv_meas.comp_aemeasurable hM_pi
  have hof : Continuous (Matrix.of : (Fin d → Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) :=
    continuous_matrixOf.2 continuous_id
  simpa only [Equiv.apply_symm_apply] using hof.comp_aestronglyMeasurable hpi.aestronglyMeasurable

private lemma aestronglyMeasurable_rt0MatrixCellInner
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {K : G.CellIdx} (hMeas : AEStronglyMeasurable M (volume.restrict (G.cellSet K)))
    (φ ψ : G.FaceIdx → ℝ) :
    AEStronglyMeasurable
      (fun x ↦ ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫)
      (volume.restrict (G.cellSet K)) := by
  have heq : (fun x ↦ ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫) =
      fun x ↦ ∑ i : Fin d, rt0Field G ψ x i * ∑ j : Fin d, M x i j * rt0Field G φ x j := by
    ext x
    simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  have hM_elem (i j : Fin d) :
      AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict (G.cellSet K)) :=
    (Continuous.matrix_elem (A := fun A : Matrix (Fin d) (Fin d) ℝ ↦ A) continuous_id i j
      ).comp_aestronglyMeasurable hMeas
  have hrt_coord (χ : G.FaceIdx → ℝ) (i : Fin d) :
      AEStronglyMeasurable (fun x ↦ rt0Field G χ x i) (volume.restrict (G.cellSet K)) := by
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ rt0CellField G χ K x i :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp (rt0CellField_contDiff G χ K).continuous
    refine hcont.aestronglyMeasurable.congr ?_
    refine (ae_restrict_mem (G.toAdmissibleMesh.measurableSet_cell K)).mono fun x hx ↦ ?_
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
      (rt0Field_eq_of_mem_cellSet G hx).symm
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  refine (hrt_coord ψ i).mul (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_)
  exact (hM_elem i j).mul (hrt_coord φ j)

private lemma integrableOn_rt0MatrixCellInner
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {K : G.CellIdx} (hMeas : AEStronglyMeasurable M (volume.restrict (G.cellSet K)))
    {cMax : ℝ} (hcMax : 0 ≤ cMax)
    (hSymm : ∀ x ∈ G.cellSet K, (M x).IsSymm)
    (hnn : ∀ x ∈ G.cellSet K, ∀ v, 0 ≤ ⟪(M x).toEuclideanLin v, v⟫)
    (hUp : ∀ x ∈ G.cellSet K, ∀ v, ⟪(M x).toEuclideanLin v, v⟫ ≤ cMax * ‖v‖ ^ 2)
    (φ ψ : G.FaceIdx → ℝ) :
    IntegrableOn (fun x ↦ ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫)
      (G.cellSet K) := by
  have hfn_meas := aestronglyMeasurable_rt0MatrixCellInner G hMeas φ ψ
  obtain ⟨B1, hB1⟩ := (G.toAdmissibleMesh.isCompact_closure_cell K).exists_bound_of_continuousOn
    (rt0CellField_contDiff G φ K).continuous.continuousOn
  obtain ⟨B2, hB2⟩ := (G.toAdmissibleMesh.isCompact_closure_cell K).exists_bound_of_continuousOn
    (rt0CellField_contDiff G ψ K).continuous.continuousOn
  have hvol : volume (G.cellSet K) < ⊤ := by
    rw [volume_cellSet]; exact ENNReal.ofReal_lt_top
  refine IntegrableOn.of_bound hvol hfn_meas (cMax * max B1 0 * max B2 0) ?_
  filter_upwards [ae_restrict_mem (G.toAdmissibleMesh.measurableSet_cell K)] with x hx
  have h1 : ‖rt0Field G φ x‖ ≤ max B1 0 := by
    rw [rt0Field_eq_of_mem_cellSet G hx]
    exact (hB1 x (subset_closure hx)).trans (le_max_left _ _)
  have h2 : ‖rt0Field G ψ x‖ ≤ max B2 0 := by
    rw [rt0Field_eq_of_mem_cellSet G hx]
    exact (hB2 x (subset_closure hx)).trans (le_max_left _ _)
  have hnorm : ‖(M x).toEuclideanLin (rt0Field G φ x)‖ ≤ cMax * ‖rt0Field G φ x‖ :=
    toEuclideanLin_norm_le_of_inner_le (hSymm x hx) (hnn x hx) hcMax (hUp x hx) _
  rw [Real.norm_eq_abs]
  calc |⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫|
      ≤ ‖(M x).toEuclideanLin (rt0Field G φ x)‖ * ‖rt0Field G ψ x‖ := abs_real_inner_le_norm _ _
    _ ≤ (cMax * ‖rt0Field G φ x‖) * ‖rt0Field G ψ x‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ ≤ (cMax * max B1 0) * max B2 0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hcMax) h2 (norm_nonneg _)
        (mul_nonneg hcMax (le_max_right _ _))

/-- Cellwise exact `L²`-integral bilinear form `rt0MatrixCellInner G M` satisfies
`IsCellStiffness G` for any measurable uniformly elliptic SPD tensor field `M`. -/
theorem isCellStiffness_rt0MatrixCellInner
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {cMin cMax : ℝ} (hcMin : 0 < cMin)
    (hMeas : ∀ K, AEStronglyMeasurable M (volume.restrict (G.cellSet K)))
    (hSymm : ∀ K, ∀ x ∈ G.cellSet K, (M x).IsSymm)
    (hLo : ∀ K, ∀ x ∈ G.cellSet K, ∀ v, cMin * ‖v‖ ^ 2 ≤ ⟪(M x).toEuclideanLin v, v⟫)
    (hUp : ∀ K, ∀ x ∈ G.cellSet K, ∀ v, ⟪(M x).toEuclideanLin v, v⟫ ≤ cMax * ‖v‖ ^ 2) :
    IsCellStiffness G (rt0MatrixCellInner G M) := by
  have hnn : ∀ K, ∀ x ∈ G.cellSet K, ∀ v, 0 ≤ ⟪(M x).toEuclideanLin v, v⟫ := fun K x hx v ↦
    (mul_nonneg hcMin.le (sq_nonneg _)).trans (hLo K x hx v)
  have hcMax : 0 < cMax := by
    let K₀ : G.CellIdx := fun k ↦ ⟨0, G.nCells_pos k⟩
    obtain ⟨x₀, hx₀⟩ := G.toAdmissibleMesh.cell_nonempty K₀
    let e := CartesianGrid.basisVec (d := d) ⟨0, G.dim_pos⟩
    have he : ‖e‖ = 1 := CartesianGrid.norm_basisVec _
    have h1 := hLo K₀ x₀ hx₀ e; have h2 := hUp K₀ x₀ hx₀ e
    rw [he] at h1 h2; linarith
  have hint : ∀ K φ ψ, IntegrableOn
      (fun x ↦ ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫) (G.cellSet K) :=
    fun K φ ψ ↦
      integrableOn_rt0MatrixCellInner G (hMeas K) hcMax.le (hSymm K) (hnn K) (hUp K) φ ψ
  refine ⟨fun K φ ψ χ ↦ ?_, fun K c φ χ ↦ ?_, fun K φ ψ ↦ ?_, fun K φ ψ ↦ ?_,
    fun K φ h0 ↦ ?_, fun K φ hex ↦ ?_⟩
  · simp_rw [rt0MatrixCellInner_def]
    have hcongr : ∫ x in G.cellSet K,
        ⟪(M x).toEuclideanLin (rt0Field G (φ + ψ) x), rt0Field G χ x⟫ =
        ∫ x in G.cellSet K,
          ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G χ x⟫ +
          ⟪(M x).toEuclideanLin (rt0Field G ψ x), rt0Field G χ x⟫ := by
      refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x _ ↦ ?_
      rw [rt0Field_add, map_add, inner_add_left]
    rw [hcongr, integral_add (hint K φ χ) (hint K ψ χ)]
  · simp_rw [rt0MatrixCellInner_def]
    have hcongr : ∫ x in G.cellSet K,
        ⟪(M x).toEuclideanLin (rt0Field G (c • φ) x), rt0Field G χ x⟫ =
        ∫ x in G.cellSet K,
          c * ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G χ x⟫ := by
      refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x _ ↦ ?_
      rw [rt0Field_smul, map_smul, real_inner_smul_left]
    rw [hcongr, integral_const_mul]
  · simp_rw [rt0MatrixCellInner_def]
    refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x hx ↦ ?_
    exact ((Matrix.isSymmetric_toEuclideanLin_iff.2
      (Matrix.isHermitian_iff_isSymm.2 (hSymm K x hx))) _ _).trans (real_inner_comm _ _)
  · simp_rw [rt0MatrixCellInner_def]
    have hsum : ∫ x in G.cellSet K, ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G ψ x⟫ =
        ∫ x in G.cellSet K, ∑ σ ∈ G.cellFacesFinset K,
          ψ σ * ⟪(M x).toEuclideanLin (rt0Field G φ x),
            rt0Field G (rt0FaceHat G σ) x⟫ := by
      refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x hx ↦ ?_
      rw [rt0Field_eq_of_mem_cellSet G (φ := ψ) hx, rt0CellField_eq_sum_cellFaces G ψ K x,
        inner_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [real_inner_smul_right, rt0Field_eq_of_mem_cellSet G (φ := rt0FaceHat G σ) hx]
    rw [hsum, integral_finsetSum _ fun σ _ ↦ (hint K φ _).const_mul (ψ σ)]
    exact Finset.sum_congr rfl fun σ _ ↦ integral_const_mul _ _
  · simp_rw [rt0MatrixCellInner_def]
    have h0' : ∫ x in G.cellSet K, ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G φ x⟫ =
        ∫ _ in G.cellSet K, (0 : ℝ) := by
      refine setIntegral_congr_fun (G.toAdmissibleMesh.measurableSet_cell K) fun x hx ↦ ?_
      rw [rt0Field_eq_of_mem_cellSet G hx,
        rt0CellField_eq_of_eqOn G (φ₂ := 0) (fun σ hσ ↦ h0 σ hσ) x, rt0CellField_zero, map_zero,
        inner_zero_left]
    rw [h0', integral_zero]
  · obtain ⟨σ₀, hσ₀, hφ0⟩ := hex
    have hge : cMin * ((cellVolume G K / 6) * ∑ σ ∈ G.cellFacesFinset K, (φ σ) ^ 2) ≤
        rt0MatrixCellInner G M K φ φ := by
      have hint2 : IntegrableOn (fun x ↦ cMin * ‖rt0Field G φ x‖ ^ 2) (G.cellSet K) :=
        ((integrableOn_rt0MatrixCellInner G aestronglyMeasurable_const zero_le_one
          (fun _ _ ↦ Matrix.isSymm_one) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) φ φ).congr_fun
          (fun x _ ↦ by simp)
          (G.toAdmissibleMesh.measurableSet_cell K)).const_mul cMin
      calc cMin * ((cellVolume G K / 6) * ∑ σ ∈ G.cellFacesFinset K, (φ σ) ^ 2)
          ≤ cMin * ∫ x in G.cellSet K, ‖rt0Field G φ x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_cellSet_rt0_norm_sq_ge G φ K) hcMin.le
        _ = ∫ x in G.cellSet K, cMin * ‖rt0Field G φ x‖ ^ 2 := (integral_const_mul _ _).symm
        _ ≤ ∫ x in G.cellSet K, ⟪(M x).toEuclideanLin (rt0Field G φ x), rt0Field G φ x⟫ :=
          setIntegral_mono_on hint2 (hint K φ φ) (G.toAdmissibleMesh.measurableSet_cell K)
            fun x hx ↦ hLo K x hx _
    have hpos_term : 0 < cMin * ((cellVolume G K / 6) * ∑ σ ∈ G.cellFacesFinset K, (φ σ) ^ 2) :=
      mul_pos hcMin (mul_pos (div_pos (cellVolume_pos G K) (by norm_num))
        (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨σ₀, hσ₀, sq_pos_iff.2 hφ0⟩))
    exact hpos_term.trans_le hge

/-- Exact `L²` stiffness form `rt0MatrixCellInner G (fun x ↦ (KMat x)⁻¹)` induced by any
measurable uniformly elliptic SPD permeability field `KMat` satisfies `IsCellStiffness G`. -/
theorem isCellStiffness_rt0MatrixCellInner_inv
    {KMat : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {cMin cMax : ℝ}
    (hcMin : 0 < cMin) (hMeas : ∀ K, AEStronglyMeasurable KMat (volume.restrict (G.cellSet K)))
    (hSymm : ∀ K, ∀ x ∈ G.cellSet K, (KMat x).IsSymm)
    (hLo : ∀ K, ∀ x ∈ G.cellSet K, ∀ v, cMin * ‖v‖ ^ 2 ≤ ⟪(KMat x).toEuclideanLin v, v⟫)
    (hUp : ∀ K, ∀ x ∈ G.cellSet K, ∀ v, ⟪(KMat x).toEuclideanLin v, v⟫ ≤ cMax * ‖v‖ ^ 2) :
    IsCellStiffness G (rt0MatrixCellInner G fun x ↦ (KMat x)⁻¹) := by
  have hcMax : 0 < cMax := by
    let K₀ : G.CellIdx := fun k ↦ ⟨0, G.nCells_pos k⟩
    obtain ⟨x₀, hx₀⟩ := G.toAdmissibleMesh.cell_nonempty K₀
    let e := CartesianGrid.basisVec (d := d) ⟨0, G.dim_pos⟩
    have he : ‖e‖ = 1 := CartesianGrid.norm_basisVec _
    have h1 := hLo K₀ x₀ hx₀ e; have h2 := hUp K₀ x₀ hx₀ e
    rw [he] at h1 h2; linarith
  refine isCellStiffness_rt0MatrixCellInner G (inv_pos.2 hcMax)
    (fun K ↦ aestronglyMeasurable_matrix_inv (hMeas K))
    (fun K x hx ↦
      (isUniformlyElliptic_inv G.dim_pos (hSymm K x hx) hcMin (hLo K x hx) (hUp K x hx)).2.1)
    (fun K x hx v ↦ by
      simpa only [one_div] using
        (isUniformlyElliptic_inv G.dim_pos (hSymm K x hx) hcMin
          (hLo K x hx) (hUp K x hx)).2.2.1 v)
    (fun K x hx v ↦ by
      simpa only [one_div] using
        (isUniformlyElliptic_inv G.dim_pos (hSymm K x hx) hcMin
          (hLo K x hx) (hUp K x hx)).2.2.2 v)

/-- Diagonal trapezoidal quadrature inner product for diagonal inverse permeability `diagM K j`:
$\sum_{j=0}^{d-1} \frac{|K|}{2}\,diagM_{K,j}\,(\phi_{j,-}\psi_{j,-} + \phi_{j,+}\psi_{j,+})$. -/
def rt0DiagTrapCellInner (diagM : G.CellIdx → Fin d → ℝ) (K : G.CellIdx)
    (φ ψ : G.FaceIdx → ℝ) : ℝ :=
  ∑ j : Fin d, (cellVolume G K / 2) * diagM K j *
    (φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j false) +
     φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j true))

theorem rt0DiagTrapCellInner_def (diagM : G.CellIdx → Fin d → ℝ) (K : G.CellIdx)
    (φ ψ : G.FaceIdx → ℝ) :
    rt0DiagTrapCellInner G diagM K φ ψ =
      ∑ j : Fin d, (cellVolume G K / 2) * diagM K j *
        (φ (G.cellSideFace K j false) * ψ (G.cellSideFace K j false) +
         φ (G.cellSideFace K j true) * ψ (G.cellSideFace K j true)) := rfl

private lemma cellSideFace_eq_of_slice_eq {K : G.CellIdx} {σ : G.FaceIdx} (s : Bool)
    (hsl : σ.slice = if s then (K σ.axis).succ else (K σ.axis).castSucc)
    (htr : ∀ m (hm : m ≠ σ.axis), σ.trans m hm = K m) :
    G.cellSideFace K σ.axis s = σ := by
  cases σ with | mk ax sl tr =>
  dsimp only at hsl htr
  rw [CartesianGrid.FaceIdx.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · simpa [cellSideFace_axis, cellSideFace_slice] using heq_of_eq hsl.symm
  · refine heq_of_eq (funext fun m ↦ funext fun hm ↦ ?_)
    exact (htr m hm).symm

theorem isCellStiffness_rt0DiagTrapCellInner {diagM : G.CellIdx → Fin d → ℝ}
    (hpos : ∀ K j, 0 < diagM K j) : IsCellStiffness G (rt0DiagTrapCellInner G diagM) := by
  refine ⟨fun K φ ψ χ ↦ ?_, fun K c φ χ ↦ ?_, fun K φ ψ ↦ ?_, fun K φ ψ ↦ ?_,
    fun K φ h0 ↦ ?_, fun K φ hex ↦ ?_⟩
  · simp only [rt0DiagTrapCellInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [rt0DiagTrapCellInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [rt0DiagTrapCellInner_def]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hcf : G.cellFacesFinset K =
        (Finset.univ : Finset (Fin d × Bool)).image fun p ↦ G.cellSideFace K p.1 p.2 := by
      ext σ; rw [mem_cellFacesFinset_iff, Finset.mem_image]
      constructor
      · rintro ⟨h1 | h2, htr⟩
        · exact ⟨(σ.axis, false), Finset.mem_univ _, cellSideFace_eq_of_slice_eq G false h1 htr⟩
        · exact ⟨(σ.axis, true), Finset.mem_univ _, cellSideFace_eq_of_slice_eq G true h2 htr⟩
      · rintro ⟨⟨j, s⟩, _, rfl⟩
        exact ⟨by cases s <;> simp, fun _ _ ↦ rfl⟩
    have hsum : (∑ σ ∈ G.cellFacesFinset K,
        ψ σ * rt0DiagTrapCellInner G diagM K φ (rt0FaceHat G σ)) =
        ∑ p : Fin d × Bool, ψ (G.cellSideFace K p.1 p.2) *
          rt0DiagTrapCellInner G diagM K φ (rt0FaceHat G (G.cellSideFace K p.1 p.2)) := by
      rw [hcf, Finset.sum_image fun p _ q _ h ↦ cellSideFace_injective G K h]
    rw [hsum, Fintype.sum_prod_type, rt0DiagTrapCellInner_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false)]
    have hdiag (s : Bool) :
        rt0DiagTrapCellInner G diagM K φ (rt0FaceHat G (G.cellSideFace K j s)) =
        (cellVolume G K / 2) * diagM K j * φ (G.cellSideFace K j s) := by
      rw [rt0DiagTrapCellInner_def, Finset.sum_eq_single j
        (fun i _ hij ↦ by
          have h1 : G.cellSideFace K i false ≠ G.cellSideFace K j s := fun heq ↦
            hij (congrArg CartesianGrid.FaceIdx.axis heq)
          have h2 : G.cellSideFace K i true ≠ G.cellSideFace K j s := fun heq ↦
            hij (congrArg CartesianGrid.FaceIdx.axis heq)
          rw [rt0FaceHat_apply_ne G h1, rt0FaceHat_apply_ne G h2]; ring)
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      cases s
      · have hne : G.cellSideFace K j true ≠ G.cellSideFace K j false := fun h ↦ by
          have hsnd := congrArg Prod.snd
            (cellSideFace_injective G K (a₁ := (j, true)) (a₂ := (j, false)) h)
          cases hsnd
        rw [rt0FaceHat_apply_self, rt0FaceHat_apply_ne G hne]; ring
      · have hne : G.cellSideFace K j false ≠ G.cellSideFace K j true := fun h ↦ by
          have hsnd := congrArg Prod.snd
            (cellSideFace_injective G K (a₁ := (j, false)) (a₂ := (j, true)) h)
          cases hsnd
        rw [rt0FaceHat_apply_self, rt0FaceHat_apply_ne G hne]; ring
    rw [hdiag true, hdiag false]; ring
  · rw [rt0DiagTrapCellInner_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [h0 _ (cellSideFace_mem_cellFacesFinset G K j false),
      h0 _ (cellSideFace_mem_cellFacesFinset G K j true)]
    ring
  · obtain ⟨σ₀, hσ₀, hφ0⟩ := hex
    rw [mem_cellFacesFinset_iff] at hσ₀
    rw [rt0DiagTrapCellInner_def]
    have hmem_term : ∃ s : Bool, φ (G.cellSideFace K σ₀.axis s) = φ σ₀ := by
      rcases hσ₀.1 with hlo | hhi
      · exact ⟨false, congrArg φ (cellSideFace_eq_of_slice_eq G false hlo hσ₀.2)⟩
      · exact ⟨true, congrArg φ (cellSideFace_eq_of_slice_eq G true hhi hσ₀.2)⟩
    obtain ⟨s, hs⟩ := hmem_term
    refine Finset.sum_pos' (fun j _ ↦ by
      have hv : 0 ≤ (cellVolume G K / 2) * diagM K j :=
        mul_nonneg (div_pos (cellVolume_pos G K) (by norm_num)).le (hpos K j).le
      nlinarith [sq_nonneg (φ (G.cellSideFace K j false)),
        sq_nonneg (φ (G.cellSideFace K j true))])
      ⟨σ₀.axis, Finset.mem_univ _, ?_⟩
    have hv : 0 < (cellVolume G K / 2) * diagM K σ₀.axis :=
      mul_pos (div_pos (cellVolume_pos G K) (by norm_num)) (hpos K σ₀.axis)
    cases s
    · have hp : 0 < φ (G.cellSideFace K σ₀.axis false) * φ (G.cellSideFace K σ₀.axis false) :=
        mul_self_pos.2 (hs.symm ▸ hφ0)
      nlinarith [sq_nonneg (φ (G.cellSideFace K σ₀.axis true))]
    · have hp : 0 < φ (G.cellSideFace K σ₀.axis true) * φ (G.cellSideFace K σ₀.axis true) :=
        mul_self_pos.2 (hs.symm ▸ hφ0)
      nlinarith [sq_nonneg (φ (G.cellSideFace K σ₀.axis false))]

end StiffnessForms

end FiniteElement.RectangularRT0
