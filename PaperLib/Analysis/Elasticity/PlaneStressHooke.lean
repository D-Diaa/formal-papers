module

public import PaperLib.Analysis.Elasticity.Orthotropic

import PaperLib.Analysis.Matrix.Cholesky
import Mathlib.Algebra.Order.Star.Real

/-!
# Curvilinear Plane-Stress Hooke Tensors, Static Condensation, and Congruence

Reusable continuum elasticity infrastructure for curvilinear 3D-to-2D plane-stress
constitutive laws:

1. **3D block shell metric** (`Elasticity.blockShellMetric3`): embeds a `2 × 2` surface metric or
   inverse metric tensor `g` as a `3 × 3` block-diagonal shell tensor with normal entry `1`,
   preserving symmetry, determinant, multiplication, inversion (when `g.det ≠ 0`), positive
   semidefiniteness, and positive definiteness.
2. **Curvilinear isotropic Lamé tensor and plane-stress static condensation**
   (`Elasticity.lameTensor`): dimension-generic curvilinear isotropic fourth-order elasticity
   tensor, minor/major Hooke symmetries when `gInv` is symmetric, matrix contraction identity,
   metric-congruence pushforward, exact 3D-to-2D plane-stress static condensation under
   `lam = 2 * μ * ν / (1 - 2 * ν)`, upper-left `2 × 2` block reduction to `planeStressTensor`,
   and stored-energy invariance.
3. **2D curvilinear plane-stress Hooke tensor** (`Elasticity.planeStressTensor`,
   `Elasticity.planeStressTensorRaw`): Hooke symmetry, equivalence with the unsymmetrized raw
   form on symmetric strains and quadruple outer contractions, Walpole identification at
   `gInv = 1`, general metric-congruence pushforward under `rotateFourthOrderTensor`, and
   coercivity / strict positive definiteness when `gInv.PosDef`, `0 < μ`, `-1 < ν`, and `ν < 1`.
4. **Non-vacuity and sharpness witnesses**: standard Euclidean `(1, 1, 1/3)` witness,
   non-orthogonal metric `!![2, 1; 1, 1]` congruence and coercivity witness, negative coercivity
   sharpness at `ν = -2` (and boundary `ν = -1`), and singular-metric inverse guard witness.

## Main declarations

- `Elasticity.blockShellMetric3`, `Elasticity.blockShellMetric3_def`,
  `Elasticity.blockShellMetric3_apply`, `Elasticity.blockShellMetric3_apply_castSucc`,
  `Elasticity.blockShellMetric3_apply_castSucc_two`,
  `Elasticity.blockShellMetric3_apply_two_castSucc`,
  `Elasticity.blockShellMetric3_apply_two_two`, `Elasticity.blockShellMetric3_one`,
  `Elasticity.blockShellMetric3_isSymm_iff`, `Elasticity.blockShellMetric3_isSymm`,
  `Elasticity.blockShellMetric3_det`, `Elasticity.blockShellMetric3_mul`,
  `Elasticity.blockShellMetric3_inv`, `Elasticity.blockShellMetric3_posDef_iff`.
- `Elasticity.lameTensor`, `Elasticity.lameTensor_def`, `Elasticity.lameTensor_apply`,
  `Elasticity.hasMinorSymm_lameTensor`, `Elasticity.hasMajorSymm_lameTensor`,
  `Elasticity.isHookeTensor_lameTensor`, `Elasticity.applyMatrix_lameTensor`,
  `Elasticity.lameTensor_congruence`.
- `Elasticity.planeStressTensor`, `Elasticity.planeStressTensor_def`,
  `Elasticity.planeStressTensor_apply`, `Elasticity.planeStressTensorRaw`,
  `Elasticity.planeStressTensorRaw_def`, `Elasticity.planeStressTensorRaw_apply`,
  `Elasticity.hasMinorSymm_planeStressTensor`, `Elasticity.hasMajorSymm_planeStressTensor`,
  `Elasticity.isHookeTensor_planeStressTensor`, `Elasticity.applyMatrix_planeStressTensor`,
  `Elasticity.applyMatrix_planeStressTensor_eq_raw`,
  `Elasticity.quadContract_outerProd_planeStressTensor_eq_raw`.
- `Elasticity.applyMatrix_lameTensor_blockShellMetric3_two_two_eq_zero_iff`,
  `Elasticity.planeStress_staticCondensation_iff`,
  `Elasticity.condense_lameTensor_eq_planeStressTensor`,
  `Elasticity.condense_lameTensor_hookeStoredEnergy`.
- `Elasticity.planeStressTensor_congruence`, `Elasticity.planeStressTensorRaw_congruence`,
  `Elasticity.applyMatrix_rotateFourthOrderTensor`,
  `Elasticity.frobenius_inner_mul_transpose_left`,
  `Elasticity.inner_applyMatrix_rotateFourthOrderTensor`,
  `Elasticity.inner_applyMatrix_planeStressTensor_nonneg`,
  `Elasticity.inner_applyMatrix_planeStressTensor_pos`,
  `Elasticity.nonOrthogMetric2`, `Elasticity.planeStressEuclideanWitness_pos`,
  `Elasticity.planeStressNonOrthogWitness_pos`,
  `Elasticity.planeStress_coercivity_sharp_neg_two`.
-/

@[expose] public section

namespace Elasticity

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

private lemma sum_fin_three_castSucc_two (f : Fin 3 → Fin 3 → ℝ) :
    ∑ k : Fin 3, ∑ l : Fin 3, f k l =
      (∑ α : Fin 2, ∑ β : Fin 2, f α.castSucc β.castSucc) +
        (∑ α : Fin 2, f α.castSucc 2) +
        (∑ β : Fin 2, f 2 β.castSucc) +
        f 2 2 := by
  have h0 : Fin.castSucc (0 : Fin 2) = 0 := rfl
  have h1 : Fin.castSucc (1 : Fin 2) = 1 := rfl
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, h0, h1]
  ring

private lemma sum_comm_2_2_ps {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, f a b c d =
      ∑ c : ι, ∑ d : ι, ∑ a : ι, ∑ b : ι, f a b c d := by
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma sum_swap_mid_ps {ι : Type*} [Fintype ι] (f : ι → ι → ι → ι → ℝ) :
    ∑ a : ι, ∑ c : ι, ∑ b : ι, ∑ d : ι, f a c b d =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, f a c b d :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma matrix_congruence_pair {ι : Type*} [Fintype ι] (C gInv : Matrix ι ι ℝ)
    (i₁ j₁ i₂ j₂ : ι) :
    (C * gInv * Cᵀ) i₁ j₁ * (C * gInv * Cᵀ) i₂ j₂ =
      ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
        C i₁ a * C i₂ b * C j₁ c * C j₂ d * (gInv a c * gInv b d) := by
  have h1 : (C * gInv * Cᵀ) i₁ j₁ = ∑ a : ι, ∑ c : ι, C i₁ a * C j₁ c * gInv a c := by
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have h2 : (C * gInv * Cᵀ) i₂ j₂ = ∑ b : ι, ∑ d : ι, C i₂ b * C j₂ d * gInv b d := by
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  rw [h1, h2]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [sum_swap_mid_ps]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring

/-! ### Three-Dimensional Block Shell Metric -/

section BlockShellMetric3

/-- Embeds a `2 × 2` surface matrix `g` as a `3 × 3` block-diagonal shell matrix with `g` in
the top-left `2 × 2` block, `1` at `(2, 2)`, and `0` in the out-of-plane off-diagonal slots. -/
def blockShellMetric3 (g : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if j = 2 then 1 else 0

theorem blockShellMetric3_def (g : Matrix (Fin 2) (Fin 2) ℝ) :
    blockShellMetric3 g = Matrix.of fun i j ↦
      if hi : i.val < 2 then
        if hj : j.val < 2 then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if j = 2 then 1 else 0 := by rfl

theorem blockShellMetric3_apply (g : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 3) :
    blockShellMetric3 g i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else if j = 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem blockShellMetric3_apply_castSucc (g : Matrix (Fin 2) (Fin 2) ℝ) (α β : Fin 2) :
    blockShellMetric3 g α.castSucc β.castSucc = g α β := by
  simp [blockShellMetric3_apply, α.isLt, β.isLt]

@[simp, grind =]
theorem blockShellMetric3_apply_castSucc_two (g : Matrix (Fin 2) (Fin 2) ℝ) (α : Fin 2) :
    blockShellMetric3 g α.castSucc 2 = 0 := by
  simp [blockShellMetric3_apply, α.isLt]

@[simp, grind =]
theorem blockShellMetric3_apply_two_castSucc (g : Matrix (Fin 2) (Fin 2) ℝ) (β : Fin 2) :
    blockShellMetric3 g 2 β.castSucc = 0 := by
  have hne : β.castSucc ≠ (2 : Fin 3) := (Fin.castSucc_lt_last β).ne
  simp [blockShellMetric3_apply, hne]

@[simp, grind =]
theorem blockShellMetric3_apply_two_two (g : Matrix (Fin 2) (Fin 2) ℝ) :
    blockShellMetric3 g 2 2 = 1 := by
  simp [blockShellMetric3_apply]

@[simp, grind =]
theorem blockShellMetric3_one : blockShellMetric3 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockShellMetric3_apply]

/-- Transposing `blockShellMetric3 g` transposes the `2 × 2` surface block. -/
theorem blockShellMetric3_transpose (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (blockShellMetric3 g)ᵀ = blockShellMetric3 gᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [blockShellMetric3_apply]

/-- `blockShellMetric3 g` is symmetric iff `g` is symmetric. -/
theorem blockShellMetric3_isSymm_iff {g : Matrix (Fin 2) (Fin 2) ℝ} :
    (blockShellMetric3 g).IsSymm ↔ g.IsSymm := by
  constructor
  · intro h; ext α β
    simpa [blockShellMetric3_apply_castSucc] using
      congrFun (congrFun h.eq α.castSucc) β.castSucc
  · intro hg
    rw [IsSymm, blockShellMetric3_transpose, hg.eq]

/-- Symmetry of `g` lifts to `blockShellMetric3 g`. -/
theorem blockShellMetric3_isSymm {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.IsSymm) :
    (blockShellMetric3 g).IsSymm :=
  blockShellMetric3_isSymm_iff.mpr hg

/-- Determinant preservation `(blockShellMetric3 g).det = g.det`. -/
theorem blockShellMetric3_det (g : Matrix (Fin 2) (Fin 2) ℝ) :
    (blockShellMetric3 g).det = g.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp only [blockShellMetric3_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
  norm_num

/-- Multiplicativity `blockShellMetric3 g * blockShellMetric3 h = blockShellMetric3 (g * h)`. -/
theorem blockShellMetric3_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) :
    blockShellMetric3 g * blockShellMetric3 h = blockShellMetric3 (g * h) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, blockShellMetric3_apply]

/-- Inversion commutes with `blockShellMetric3` on invertible `2 × 2` matrices (`g.det ≠ 0`). -/
theorem blockShellMetric3_inv {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det ≠ 0) :
    (blockShellMetric3 g)⁻¹ = blockShellMetric3 g⁻¹ := by
  have hunit : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have hmul : blockShellMetric3 g * blockShellMetric3 g⁻¹ = 1 := by
    rw [blockShellMetric3_mul, Matrix.mul_nonsing_inv g hunit, blockShellMetric3_one]
  exact Matrix.inv_eq_right_inv hmul

/-- `blockShellMetric3 g` is positive semidefinite iff `g` is positive semidefinite. -/
theorem blockShellMetric3_posSemidef_iff {g : Matrix (Fin 2) (Fin 2) ℝ} :
    (blockShellMetric3 g).PosSemidef ↔ g.PosSemidef := by
  have hquad : ∀ x : Fin 3 → ℝ,
      star x ⬝ᵥ (blockShellMetric3 g *ᵥ x) =
        star (fun α : Fin 2 ↦ x α.castSucc) ⬝ᵥ (g *ᵥ fun α : Fin 2 ↦ x α.castSucc) +
          x 2 ^ 2 := fun x ↦ by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
      blockShellMetric3_apply]
    norm_num; ring
  constructor
  · intro h
    have hsub : (blockShellMetric3 g).submatrix Fin.castSucc Fin.castSucc = g := by
      ext α β; exact blockShellMetric3_apply_castSucc g α β
    rw [← hsub]
    exact h.submatrix Fin.castSucc
  · intro hg
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr
        (blockShellMetric3_isSymm (Matrix.isHermitian_iff_isSymm.mp hg.isHermitian)))
      fun x ↦ ?_
    rw [hquad]
    exact add_nonneg (hg.dotProduct_mulVec_nonneg _) (sq_nonneg _)

/-- `blockShellMetric3 g` is positive definite iff `g` is positive definite. -/
theorem blockShellMetric3_posDef_iff {g : Matrix (Fin 2) (Fin 2) ℝ} :
    (blockShellMetric3 g).PosDef ↔ g.PosDef := by
  have hquad : ∀ x : Fin 3 → ℝ,
      star x ⬝ᵥ (blockShellMetric3 g *ᵥ x) =
        star (fun α : Fin 2 ↦ x α.castSucc) ⬝ᵥ (g *ᵥ fun α : Fin 2 ↦ x α.castSucc) +
          x 2 ^ 2 := fun x ↦ by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_three, Fin.sum_univ_two,
      blockShellMetric3_apply]
    norm_num; ring
  constructor
  · intro h
    have hsub : (blockShellMetric3 g).submatrix Fin.castSucc Fin.castSucc = g := by
      ext α β; exact blockShellMetric3_apply_castSucc g α β
    rw [← hsub]
    exact h.submatrix (Fin.castSucc_injective 2)
  · intro hg
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr
        (blockShellMetric3_isSymm (Matrix.isHermitian_iff_isSymm.mp hg.isHermitian)))
      fun x hx ↦ ?_
    rw [hquad]
    by_cases hx2 : (fun α : Fin 2 ↦ x α.castSucc) ≠ 0
    · exact add_pos_of_pos_of_nonneg (hg.dotProduct_mulVec_pos hx2) (sq_nonneg _)
    · push Not at hx2
      have h0 : x 0 = 0 := congrFun hx2 0
      have h1 : x 1 = 0 := congrFun hx2 1
      have h2 : x 2 ≠ 0 := fun h2 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hzero :
          star (fun α : Fin 2 ↦ x α.castSucc) ⬝ᵥ (g *ᵥ fun α : Fin 2 ↦ x α.castSucc) = 0 := by
        simp [hx2]
      rw [hzero, zero_add]
      exact sq_pos_of_ne_zero h2

end BlockShellMetric3

/-! ### Curvilinear Isotropic Lamé Tensor and 2D Plane-Stress Tensors -/

section CurvilinearTensors

/-- Dimension-generic curvilinear isotropic Lamé fourth-order tensor with inverse metric `gInv`,
shear modulus `μ`, and Lamé first parameter `lam`. -/
def lameTensor {ι : Type*} (gInv : Matrix ι ι ℝ) (μ lam : ℝ) : FourthOrderTensor ι :=
  fun i j k l ↦ μ * (gInv i k * gInv j l + gInv i l * gInv j k) + lam * gInv i j * gInv k l

theorem lameTensor_def {ι : Type*} (gInv : Matrix ι ι ℝ) (μ lam : ℝ) :
    lameTensor gInv μ lam =
      fun i j k l ↦ μ * (gInv i k * gInv j l + gInv i l * gInv j k) +
        lam * gInv i j * gInv k l := by rfl

@[simp, grind =]
theorem lameTensor_apply {ι : Type*} (gInv : Matrix ι ι ℝ) (μ lam : ℝ) (i j k l : ι) :
    lameTensor gInv μ lam i j k l =
      μ * (gInv i k * gInv j l + gInv i l * gInv j k) + lam * gInv i j * gInv k l := by rfl

/-- Minor symmetry of `lameTensor gInv μ lam` when `gInv` is symmetric. -/
theorem hasMinorSymm_lameTensor {ι : Type*} {gInv : Matrix ι ι ℝ} (hg : gInv.IsSymm)
    (μ lam : ℝ) : HasMinorSymm (lameTensor gInv μ lam) := by
  rw [hasMinorSymm_iff]
  intro i j k l; refine ⟨?_, ?_⟩ <;> simp only [lameTensor_apply]
  · rw [hg.apply j i]; ring
  · rw [hg.apply l k]; ring

/-- Major symmetry of `lameTensor gInv μ lam` when `gInv` is symmetric. -/
theorem hasMajorSymm_lameTensor {ι : Type*} {gInv : Matrix ι ι ℝ} (hg : gInv.IsSymm)
    (μ lam : ℝ) : HasMajorSymm (lameTensor gInv μ lam) := by
  rw [hasMajorSymm_iff]
  intro i j k l; simp only [lameTensor_apply]
  rw [hg.apply i k, hg.apply j l, hg.apply j k, hg.apply i l]; ring

/-- Hooke tensor property (`HasMinorSymm ∧ HasMajorSymm`) for `lameTensor gInv μ lam` when `gInv`
is symmetric. -/
theorem isHookeTensor_lameTensor {ι : Type*} {gInv : Matrix ι ι ℝ} (hg : gInv.IsSymm)
    (μ lam : ℝ) : IsHookeTensor (lameTensor gInv μ lam) :=
  isHookeTensor_iff.mpr ⟨hasMinorSymm_lameTensor hg μ lam, hasMajorSymm_lameTensor hg μ lam⟩

/-- Matrix contraction identity for `lameTensor` on symmetric matrices `gInv` and `d`:
`applyMatrix (lameTensor gInv μ lam) d` equals
`(2 * μ) • (gInv * d * gInv) + (lam * (gInv * d).trace) • gInv`. -/
theorem applyMatrix_lameTensor {ι : Type*} [Fintype ι] {gInv d : Matrix ι ι ℝ}
    (hg : gInv.IsSymm) (hd : d.IsSymm) (μ lam : ℝ) :
    applyMatrix (lameTensor gInv μ lam) d =
      (2 * μ) • (gInv * d * gInv) + (lam * (gInv * d).trace) • gInv := by
  ext i j
  simp only [applyMatrix_apply, lameTensor_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.trace, diag_apply]
  have hterm1 :
      ∑ k : ι, ∑ l : ι, gInv i k * gInv j l * d k l =
        ∑ l : ι, (∑ k : ι, gInv i k * d k l) * gInv l j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hg.apply l j]; ring
  have hterm2 :
      ∑ k : ι, ∑ l : ι, gInv i l * gInv j k * d k l =
        ∑ l : ι, (∑ k : ι, gInv i k * d k l) * gInv l j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hg.apply k j, hd.apply l k]; ring
  have htr :
      ∑ k : ι, ∑ l : ι, lam * gInv i j * gInv k l * d k l =
        (lam * ∑ k : ι, ∑ l : ι, gInv k l * d l k) * gInv i j := by
    calc ∑ k : ι, ∑ l : ι, lam * gInv i j * gInv k l * d k l
        = ∑ k : ι, (lam * gInv i j) * ∑ l : ι, gInv k l * d l k :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [hd.apply k l]; ring
      _ = (lam * gInv i j) * ∑ k : ι, ∑ l : ι, gInv k l * d l k := by rw [← Finset.mul_sum]
      _ = (lam * ∑ k : ι, ∑ l : ι, gInv k l * d l k) * gInv i j := by ring
  have hsplit :
      ∑ k : ι, ∑ l : ι, (μ * (gInv i k * gInv j l + gInv i l * gInv j k) +
          lam * gInv i j * gInv k l) * d k l =
        μ * (∑ k : ι, ∑ l : ι, gInv i k * gInv j l * d k l) +
        μ * (∑ k : ι, ∑ l : ι, gInv i l * gInv j k * d k l) +
        ∑ k : ι, ∑ l : ι, lam * gInv i j * gInv k l * d k l := by
    have hrewrite :
        ∀ k l : ι,
          (μ * (gInv i k * gInv j l + gInv i l * gInv j k) + lam * gInv i j * gInv k l) * d k l =
            (μ * (gInv i k * gInv j l * d k l) + μ * (gInv i l * gInv j k * d k l)) +
              lam * gInv i j * gInv k l * d k l := fun k l ↦ by ring
    simp_rw [hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hterm1, hterm2, htr]
  ring

/-- Metric-congruence pushforward for the dimension-generic curvilinear Lamé tensor. -/
theorem lameTensor_congruence {ι : Type*} [Fintype ι] (C gInv : Matrix ι ι ℝ) (μ lam : ℝ) :
    lameTensor (C * gInv * Cᵀ) μ lam = rotateFourthOrderTensor C (lameTensor gInv μ lam) := by
  funext i j k l
  rw [lameTensor_apply, rotateFourthOrderTensor_apply, mul_assoc lam]
  have h1 := matrix_congruence_pair C gInv i k j l
  have h2 := matrix_congruence_pair C gInv i l j k
  have h3 := matrix_congruence_pair C gInv i j k l
  have h2' :
      (C * gInv * Cᵀ) i l * (C * gInv * Cᵀ) j k =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          C i a * C j b * C k c * C l d * (gInv a d * gInv b c) := by
    rw [h2]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  have h3' :
      (C * gInv * Cᵀ) i j * (C * gInv * Cᵀ) k l =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι,
          C i a * C j b * C k c * C l d * (gInv a b * gInv c d) := by
    rw [h3, sum_swap_mid_ps]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  rw [h1, h2', h3']
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [lameTensor_apply]; ring

/-- Two-dimensional curvilinear plane-stress Hooke tensor in metric-contravariant form. -/
noncomputable def planeStressTensor (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ) :
    FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦
    2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
      (ν / (1 - ν)) * gInv α β * gInv γ δ)

theorem planeStressTensor_def (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ) :
    planeStressTensor gInv μ ν = fun α β γ δ ↦
      2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
        (ν / (1 - ν)) * gInv α β * gInv γ δ) := by rfl

@[simp, grind =]
theorem planeStressTensor_apply (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ)
    (α β γ δ : Fin 2) :
    planeStressTensor gInv μ ν α β γ δ =
      2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
        (ν / (1 - ν)) * gInv α β * gInv γ δ) := by rfl

/-- Unsymmetrized raw form of the 2D curvilinear plane-stress fourth-order tensor. -/
noncomputable def planeStressTensorRaw (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ) :
    FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ 2 * μ * (gInv α γ * gInv β δ + (ν / (1 - ν)) * gInv α β * gInv γ δ)

theorem planeStressTensorRaw_def (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ) :
    planeStressTensorRaw gInv μ ν = fun α β γ δ ↦
      2 * μ * (gInv α γ * gInv β δ + (ν / (1 - ν)) * gInv α β * gInv γ δ) := by rfl

@[simp, grind =]
theorem planeStressTensorRaw_apply (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ)
    (α β γ δ : Fin 2) :
    planeStressTensorRaw gInv μ ν α β γ δ =
      2 * μ * (gInv α γ * gInv β δ + (ν / (1 - ν)) * gInv α β * gInv γ δ) := by rfl

/-- Identification of `planeStressTensor` with the 2D Lamé tensor at `lam = 2 * μ * ν / (1 - ν)`. -/
theorem planeStressTensor_eq_lameTensor (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ) :
    planeStressTensor gInv μ ν = lameTensor gInv μ (2 * μ * ν / (1 - ν)) := by
  funext α β γ δ
  simp only [planeStressTensor_apply, lameTensor_apply]
  ring

/-- Minor symmetry of `planeStressTensor` when `gInv` is symmetric. -/
theorem hasMinorSymm_planeStressTensor {gInv : Matrix (Fin 2) (Fin 2) ℝ} (hg : gInv.IsSymm)
    (μ ν : ℝ) : HasMinorSymm (planeStressTensor gInv μ ν) := by
  rw [planeStressTensor_eq_lameTensor]
  exact hasMinorSymm_lameTensor hg μ (2 * μ * ν / (1 - ν))

/-- Major symmetry of `planeStressTensor` when `gInv` is symmetric. -/
theorem hasMajorSymm_planeStressTensor {gInv : Matrix (Fin 2) (Fin 2) ℝ} (hg : gInv.IsSymm)
    (μ ν : ℝ) : HasMajorSymm (planeStressTensor gInv μ ν) := by
  rw [planeStressTensor_eq_lameTensor]
  exact hasMajorSymm_lameTensor hg μ (2 * μ * ν / (1 - ν))

/-- Hooke symmetry class (`HasMinorSymm ∧ HasMajorSymm`) for `planeStressTensor` when `gInv`
is symmetric. -/
theorem isHookeTensor_planeStressTensor {gInv : Matrix (Fin 2) (Fin 2) ℝ} (hg : gInv.IsSymm)
    (μ ν : ℝ) : IsHookeTensor (planeStressTensor gInv μ ν) :=
  isHookeTensor_iff.mpr
    ⟨hasMinorSymm_planeStressTensor hg μ ν, hasMajorSymm_planeStressTensor hg μ ν⟩

/-- Matrix contraction identity for `planeStressTensor` when `gInv` and `d` are symmetric. -/
theorem applyMatrix_planeStressTensor {gInv d : Matrix (Fin 2) (Fin 2) ℝ} (hg : gInv.IsSymm)
    (hd : d.IsSymm) (μ ν : ℝ) :
    applyMatrix (planeStressTensor gInv μ ν) d =
      (2 * μ) • (gInv * d * gInv) + (2 * μ * (ν / (1 - ν)) * (gInv * d).trace) • gInv := by
  rw [planeStressTensor_eq_lameTensor, applyMatrix_lameTensor hg hd]
  congr 2; ring

/-- On any symmetric `2 × 2` matrix `d`, `planeStressTensor` and `planeStressTensorRaw` have
identical double contraction. -/
theorem applyMatrix_planeStressTensor_eq_raw (gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ)
    {d : Matrix (Fin 2) (Fin 2) ℝ} (hd : d.IsSymm) :
    applyMatrix (planeStressTensor gInv μ ν) d =
      applyMatrix (planeStressTensorRaw gInv μ ν) d := by
  ext α β
  simp only [applyMatrix_apply, planeStressTensor_apply, planeStressTensorRaw_apply]
  have hswap :
      ∑ γ : Fin 2, ∑ δ : Fin 2, gInv α δ * gInv β γ * d γ δ =
        ∑ γ : Fin 2, ∑ δ : Fin 2, gInv α γ * gInv β δ * d γ δ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [hd.apply γ δ]
  have hsplit :
      ∑ γ : Fin 2, ∑ δ : Fin 2,
          2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
            (ν / (1 - ν)) * gInv α β * gInv γ δ) * d γ δ =
        μ * (∑ γ : Fin 2, ∑ δ : Fin 2, gInv α γ * gInv β δ * d γ δ) +
        μ * (∑ γ : Fin 2, ∑ δ : Fin 2, gInv α δ * gInv β γ * d γ δ) +
        2 * μ * (ν / (1 - ν)) * gInv α β * ∑ γ : Fin 2, ∑ δ : Fin 2, gInv γ δ * d γ δ := by
    have hring :
        ∀ γ δ : Fin 2,
          2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
              (ν / (1 - ν)) * gInv α β * gInv γ δ) * d γ δ =
            μ * (gInv α γ * gInv β δ * d γ δ) + μ * (gInv α δ * gInv β γ * d γ δ) +
              2 * μ * (ν / (1 - ν)) * gInv α β * (gInv γ δ * d γ δ) := fun γ δ ↦ by ring
    simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hraw :
      ∑ γ : Fin 2, ∑ δ : Fin 2,
          2 * μ * (gInv α γ * gInv β δ + (ν / (1 - ν)) * gInv α β * gInv γ δ) * d γ δ =
        2 * μ * (∑ γ : Fin 2, ∑ δ : Fin 2, gInv α γ * gInv β δ * d γ δ) +
        2 * μ * (ν / (1 - ν)) * gInv α β * ∑ γ : Fin 2, ∑ δ : Fin 2, gInv γ δ * d γ δ := by
    have hring :
        ∀ γ δ : Fin 2,
          2 * μ * (gInv α γ * gInv β δ + (ν / (1 - ν)) * gInv α β * gInv γ δ) * d γ δ =
            2 * μ * (gInv α γ * gInv β δ * d γ δ) +
              2 * μ * (ν / (1 - ν)) * gInv α β * (gInv γ δ * d γ δ) := fun γ δ ↦ by ring
    simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hraw, hswap]; ring

/-- Quadruple contraction of `planeStressTensor` against `outerProd d₁ d₂` equals that of
`planeStressTensorRaw` whenever `d₂` is symmetric. -/
theorem quadContract_outerProd_planeStressTensor_eq_raw (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (μ ν : ℝ) (d₁ : Matrix (Fin 2) (Fin 2) ℝ) {d₂ : Matrix (Fin 2) (Fin 2) ℝ} (hd₂ : d₂.IsSymm) :
    quadContract (planeStressTensor gInv μ ν) (outerProd d₁ d₂) =
      quadContract (planeStressTensorRaw gInv μ ν) (outerProd d₁ d₂) := by
  rw [quadContract_outerProd_right, quadContract_outerProd_right,
    applyMatrix_planeStressTensor_eq_raw gInv μ ν hd₂]

/-- Quadruple contraction of `planeStressTensor` against `outerProd d₁ d₂` equals that of
`planeStressTensorRaw` whenever `d₁` is symmetric. -/
theorem quadContract_outerProd_planeStressTensor_eq_raw_left (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (μ ν : ℝ) {d₁ : Matrix (Fin 2) (Fin 2) ℝ} (hd₁ : d₁.IsSymm) (d₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    quadContract (planeStressTensor gInv μ ν) (outerProd d₁ d₂) =
      quadContract (planeStressTensorRaw gInv μ ν) (outerProd d₁ d₂) := by
  simp only [quadContract_def, outerProd_apply, planeStressTensor_apply, planeStressTensorRaw_apply]
  have hswap :
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
          gInv α δ * gInv β γ * (d₁ α β * d₂ γ δ) =
        ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
          gInv α γ * gInv β δ * (d₁ α β * d₂ γ δ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦
      Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [hd₁.apply α β]; ring
  have hsplit :
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
          2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
            (ν / (1 - ν)) * gInv α β * gInv γ δ) * (d₁ α β * d₂ γ δ) =
        μ * (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            gInv α γ * gInv β δ * (d₁ α β * d₂ γ δ)) +
        μ * (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            gInv α δ * gInv β γ * (d₁ α β * d₂ γ δ)) +
        2 * μ * (ν / (1 - ν)) *
          ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            gInv α β * gInv γ δ * (d₁ α β * d₂ γ δ) := by
    have hring :
        ∀ α β γ δ : Fin 2,
          2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
              (ν / (1 - ν)) * gInv α β * gInv γ δ) * (d₁ α β * d₂ γ δ) =
            μ * (gInv α γ * gInv β δ * (d₁ α β * d₂ γ δ)) +
              μ * (gInv α δ * gInv β γ * (d₁ α β * d₂ γ δ)) +
              2 * μ * (ν / (1 - ν)) * (gInv α β * gInv γ δ * (d₁ α β * d₂ γ δ)) := fun _ _ _ _ ↦ by
      ring
    simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hraw :
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
          2 * μ * (gInv α γ * gInv β δ + (ν / (1 - ν)) * gInv α β * gInv γ δ) *
            (d₁ α β * d₂ γ δ) =
        2 * μ * (∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            gInv α γ * gInv β δ * (d₁ α β * d₂ γ δ)) +
        2 * μ * (ν / (1 - ν)) *
          ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
            gInv α β * gInv γ δ * (d₁ α β * d₂ γ δ) := by
    have hring :
        ∀ α β γ δ : Fin 2,
          2 * μ * (gInv α γ * gInv β δ + (ν / (1 - ν)) * gInv α β * gInv γ δ) *
              (d₁ α β * d₂ γ δ) =
            2 * μ * (gInv α γ * gInv β δ * (d₁ α β * d₂ γ δ)) +
              2 * μ * (ν / (1 - ν)) * (gInv α β * gInv γ δ * (d₁ α β * d₂ γ δ)) :=
      fun _ _ _ _ ↦ by ring
    simp_rw [hring, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hraw, hswap]; ring

/-- Self-outer-product quadruple contraction equivalence between `planeStressTensor` and
`planeStressTensorRaw` on symmetric `2 × 2` matrices. -/
theorem quadContract_outerProd_self_planeStressTensor_eq_raw (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (μ ν : ℝ) {d : Matrix (Fin 2) (Fin 2) ℝ} (hd : d.IsSymm) :
    quadContract (planeStressTensor gInv μ ν) (outerProd d d) =
      quadContract (planeStressTensorRaw gInv μ ν) (outerProd d d) :=
  quadContract_outerProd_planeStressTensor_eq_raw gInv μ ν d hd

/-- At the Euclidean metric `1`, `planeStressTensor 1 μ ν` coincides with `isotropicElasticity`
at effective 2D bulk modulus `μ * (1 + ν) / (1 - ν)` when `1 - ν ≠ 0`. -/
theorem planeStressTensor_one_eq_isotropicElasticity (μ ν : ℝ) (hν : 1 - ν ≠ 0) :
    planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) μ ν =
      isotropicElasticity (μ * (1 + ν) / (1 - ν)) μ := by
  funext α β γ δ
  simp only [planeStressTensor_apply, isotropicElasticity_def, isotropicTensor_apply,
    deviatoricProjector_apply, symmIdentity_apply, sphericalProjector_apply,
    Fintype.card_fin, Nat.cast_ofNat]
  field_simp [hν]
  ring

end CurvilinearTensors

/-! ### 3D-to-2D Plane-Stress Static Condensation -/

section StaticCondensation

/-- Exact `(2, 2)` stress component of `lameTensor (blockShellMetric3 gInv) μ lam` acting on
a `3 × 3` matrix `d`. -/
theorem applyMatrix_lameTensor_blockShellMetric3_two_two (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (μ lam : ℝ) (d : Matrix (Fin 3) (Fin 3) ℝ) :
    applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d 2 2 =
      (2 * μ + lam) * d 2 2 +
        lam * ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * d α.castSucc β.castSucc := by
  rw [applyMatrix_apply, sum_fin_three_castSucc_two]
  simp only [lameTensor_apply, blockShellMetric3_apply_two_castSucc,
    blockShellMetric3_apply_castSucc_two, blockShellMetric3_apply_two_two,
    blockShellMetric3_apply_castSucc, mul_zero, zero_mul, add_zero, zero_add,
    Finset.sum_const_zero, mul_one]
  have hsum :
      ∑ α : Fin 2, ∑ β : Fin 2, lam * gInv α β * d α.castSucc β.castSucc =
        lam * ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * d α.castSucc β.castSucc := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by ring
  rw [hsum]; ring

/-- Out-of-plane shear stress components `(α.castSucc, 2)` of
`lameTensor (blockShellMetric3 gInv) μ lam` acting on `d`. -/
theorem applyMatrix_lameTensor_blockShellMetric3_castSucc_two (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (μ lam : ℝ) (d : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 2) :
    applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d α.castSucc 2 =
      μ * ∑ γ : Fin 2, gInv α γ * (d γ.castSucc 2 + d 2 γ.castSucc) := by
  rw [applyMatrix_apply, sum_fin_three_castSucc_two]
  simp only [lameTensor_apply, blockShellMetric3_apply_castSucc,
    blockShellMetric3_apply_castSucc_two, blockShellMetric3_apply_two_castSucc,
    blockShellMetric3_apply_two_two, mul_zero, zero_mul, add_zero, zero_add,
    Finset.sum_const_zero, mul_one]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ by ring

/-- Out-of-plane shear stress components `(2, β.castSucc)` of
`lameTensor (blockShellMetric3 gInv) μ lam` acting on `d`. -/
theorem applyMatrix_lameTensor_blockShellMetric3_two_castSucc (gInv : Matrix (Fin 2) (Fin 2) ℝ)
    (μ lam : ℝ) (d : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 2) :
    applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d 2 β.castSucc =
      μ * ∑ γ : Fin 2, gInv β γ * (d γ.castSucc 2 + d 2 γ.castSucc) := by
  rw [applyMatrix_apply, sum_fin_three_castSucc_two]
  simp only [lameTensor_apply, blockShellMetric3_apply_castSucc,
    blockShellMetric3_apply_castSucc_two, blockShellMetric3_apply_two_castSucc,
    blockShellMetric3_apply_two_two, mul_zero, zero_mul, add_zero, zero_add,
    Finset.sum_const_zero, mul_one]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ by ring

/-- 3D-to-2D plane-stress static condensation equivalence for the normal stress component `(2, 2)`
under `lam = 2 * μ * ν / (1 - 2 * ν)` with `μ ≠ 0`, `1 - 2 * ν ≠ 0`, and `1 - ν ≠ 0`. -/
theorem applyMatrix_lameTensor_blockShellMetric3_two_two_eq_zero_iff
    (gInv : Matrix (Fin 2) (Fin 2) ℝ) {μ ν lam : ℝ} (d : Matrix (Fin 3) (Fin 3) ℝ)
    (hlam : lam = 2 * μ * ν / (1 - 2 * ν)) (hμ : μ ≠ 0) (h2ν : 1 - 2 * ν ≠ 0)
    (hν : 1 - ν ≠ 0) :
    applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d 2 2 = 0 ↔
      d 2 2 = -(ν / (1 - ν)) * ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * d α.castSucc β.castSucc := by
  rw [applyMatrix_lameTensor_blockShellMetric3_two_two, hlam]
  set T : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * d α.castSucc β.castSucc
  have hfac :
      (2 * μ + 2 * μ * ν / (1 - 2 * ν)) * d 2 2 + (2 * μ * ν / (1 - 2 * ν)) * T =
        (2 * μ / (1 - 2 * ν)) * ((1 - ν) * d 2 2 + ν * T) := by
    field_simp [h2ν]; ring
  have hpre : 2 * μ / (1 - 2 * ν) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hμ) h2ν
  rw [hfac, mul_eq_zero, or_iff_right_of_imp (fun h ↦ absurd h hpre)]
  constructor
  · intro hlin
    field_simp [hν]
    linarith
  · intro hd22
    rw [hd22]
    field_simp [hν]
    ring

/-- Full out-of-plane stress-free equivalence for a symmetric `3 × 3` strain `d` with vanishing
transverse shear (`d 0 2 = 0` and `d 1 2 = 0`). -/
theorem planeStress_staticCondensation_iff (gInv : Matrix (Fin 2) (Fin 2) ℝ) {μ ν lam : ℝ}
    {d : Matrix (Fin 3) (Fin 3) ℝ} (hd : d.IsSymm) (hd02 : d 0 2 = 0) (hd12 : d 1 2 = 0)
    (hlam : lam = 2 * μ * ν / (1 - 2 * ν)) (hμ : μ ≠ 0) (h2ν : 1 - 2 * ν ≠ 0)
    (hν : 1 - ν ≠ 0) :
    (∀ i : Fin 3,
        applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d i 2 = 0 ∧
          applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d 2 i = 0) ↔
      d 2 2 = -(ν / (1 - ν)) * ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * d α.castSucc β.castSucc := by
  have hshear : ∀ γ : Fin 2, d γ.castSucc 2 + d 2 γ.castSucc = 0 := fun γ ↦ by
    have h1 : d γ.castSucc 2 = 0 := by fin_cases γ <;> assumption
    have h2 : d 2 γ.castSucc = 0 := by rw [hd.apply γ.castSucc 2]; exact h1
    rw [h1, h2, add_zero]
  have h0_eq : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h1_eq : (1 : Fin 3) = (1 : Fin 2).castSucc := rfl
  constructor
  · intro h
    exact (applyMatrix_lameTensor_blockShellMetric3_two_two_eq_zero_iff gInv d hlam hμ h2ν hν).mp
      (h 2).1
  · intro hd22 i
    induction i using Fin.lastCases with
    | last =>
      have h22 :=
        (applyMatrix_lameTensor_blockShellMetric3_two_two_eq_zero_iff
          gInv d hlam hμ h2ν hν).mpr hd22
      exact ⟨h22, h22⟩
    | cast α =>
      refine ⟨?_, ?_⟩
      · rw [applyMatrix_lameTensor_blockShellMetric3_castSucc_two]
        simp [hshear]
      · rw [applyMatrix_lameTensor_blockShellMetric3_two_castSucc]
        simp [hshear]

/-- Entrywise static condensation identity on the upper-left `2 × 2` block of
`applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d`. -/
theorem condense_lameTensor_apply_castSucc (gInv : Matrix (Fin 2) (Fin 2) ℝ) {μ ν lam : ℝ}
    {d : Matrix (Fin 3) (Fin 3) ℝ} (hlam : lam = 2 * μ * ν / (1 - 2 * ν))
    (h2ν : 1 - 2 * ν ≠ 0) (hν : 1 - ν ≠ 0)
    (hd22 :
      d 2 2 = -(ν / (1 - ν)) * ∑ γ : Fin 2, ∑ δ : Fin 2, gInv γ δ * d γ.castSucc δ.castSucc)
    (α β : Fin 2) :
    applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d α.castSucc β.castSucc =
      applyMatrix (planeStressTensor gInv μ ν) (fun γ δ ↦ d γ.castSucc δ.castSucc) α β := by
  conv_lhs => rw [applyMatrix_apply, sum_fin_three_castSucc_two]
  conv_rhs =>
    change applyMatrix (planeStressTensor gInv μ ν)
      (Matrix.of fun γ δ ↦ d γ.castSucc δ.castSucc) α β
    rw [applyMatrix_apply]
  simp only [lameTensor_apply, blockShellMetric3_apply_castSucc,
    blockShellMetric3_apply_castSucc_two, blockShellMetric3_apply_two_castSucc,
    blockShellMetric3_apply_two_two, mul_zero, zero_mul, add_zero, zero_add,
    Finset.sum_const_zero, mul_one, planeStressTensor_apply, Matrix.of_apply]
  have h22_term :
      lam * gInv α β * d 2 2 =
        -(2 * μ * ν ^ 2 / ((1 - 2 * ν) * (1 - ν))) * gInv α β *
          ∑ γ : Fin 2, ∑ δ : Fin 2, gInv γ δ * d γ.castSucc δ.castSucc := by
    rw [hd22, hlam]; field_simp [h2ν, hν]
  have hsplit_lhs :
      ∑ γ : Fin 2, ∑ δ : Fin 2,
          (μ * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) + lam * gInv α β * gInv γ δ) *
            d γ.castSucc δ.castSucc =
        μ * (∑ γ : Fin 2, ∑ δ : Fin 2, (gInv α γ * gInv β δ + gInv α δ * gInv β γ) *
            d γ.castSucc δ.castSucc) +
          lam * gInv α β * ∑ γ : Fin 2, ∑ δ : Fin 2, gInv γ δ * d γ.castSucc δ.castSucc := by
    have hr :
        ∀ γ δ : Fin 2,
          (μ * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) + lam * gInv α β * gInv γ δ) *
              d γ.castSucc δ.castSucc =
            μ * ((gInv α γ * gInv β δ + gInv α δ * gInv β γ) * d γ.castSucc δ.castSucc) +
              lam * gInv α β * (gInv γ δ * d γ.castSucc δ.castSucc) := fun _ _ ↦ by ring
    simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit_rhs :
      ∑ γ : Fin 2, ∑ δ : Fin 2,
          2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
            (ν / (1 - ν)) * gInv α β * gInv γ δ) * d γ.castSucc δ.castSucc =
        μ * (∑ γ : Fin 2, ∑ δ : Fin 2, (gInv α γ * gInv β δ + gInv α δ * gInv β γ) *
            d γ.castSucc δ.castSucc) +
          2 * μ * (ν / (1 - ν)) * gInv α β *
            ∑ γ : Fin 2, ∑ δ : Fin 2, gInv γ δ * d γ.castSucc δ.castSucc := by
    have hr :
        ∀ γ δ : Fin 2,
          2 * μ * ((1 / 2 : ℝ) * (gInv α γ * gInv β δ + gInv α δ * gInv β γ) +
                (ν / (1 - ν)) * gInv α β * gInv γ δ) * d γ.castSucc δ.castSucc =
            μ * ((gInv α γ * gInv β δ + gInv α δ * gInv β γ) * d γ.castSucc δ.castSucc) +
              2 * μ * (ν / (1 - ν)) * gInv α β * (gInv γ δ * d γ.castSucc δ.castSucc) :=
      fun _ _ ↦ by ring
    simp_rw [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit_lhs, hsplit_rhs, h22_term, hlam]
  field_simp [h2ν, hν]
  ring

/-- 3D-to-2D static condensation matrix-block reduction: under the condensed normal strain
`d 2 2 = -(ν / (1 - ν)) * ∑ α β, gInv α β * d α.castSucc β.castSucc`, the upper-left `2 × 2`
block of `applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d` equals
`applyMatrix (planeStressTensor gInv μ ν) (fun α β ↦ d α.castSucc β.castSucc)`. -/
theorem condense_lameTensor_eq_planeStressTensor (gInv : Matrix (Fin 2) (Fin 2) ℝ) {μ ν lam : ℝ}
    {d : Matrix (Fin 3) (Fin 3) ℝ} (hlam : lam = 2 * μ * ν / (1 - 2 * ν))
    (h2ν : 1 - 2 * ν ≠ 0) (hν : 1 - ν ≠ 0)
    (hd22 :
      d 2 2 = -(ν / (1 - ν)) * ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * d α.castSucc β.castSucc) :
    (applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d).submatrix
        Fin.castSucc Fin.castSucc =
      applyMatrix (planeStressTensor gInv μ ν) (fun α β ↦ d α.castSucc β.castSucc) := by
  ext α β
  exact condense_lameTensor_apply_castSucc gInv hlam h2ν hν hd22 α β

/-- Under the plane-stress kinematics and static condensation relation, the 3D Lamé stored energy
equals the 2D reduced plane-stress stored energy. -/
theorem condense_lameTensor_hookeStoredEnergy (gInv : Matrix (Fin 2) (Fin 2) ℝ) {μ ν lam : ℝ}
    {d : Matrix (Fin 3) (Fin 3) ℝ} (hd : d.IsSymm) (hd02 : d 0 2 = 0) (hd12 : d 1 2 = 0)
    (hlam : lam = 2 * μ * ν / (1 - 2 * ν)) (h2ν : 1 - 2 * ν ≠ 0) (hν : 1 - ν ≠ 0)
    (hd22 :
      d 2 2 = -(ν / (1 - ν)) * ∑ α : Fin 2, ∑ β : Fin 2, gInv α β * d α.castSucc β.castSucc) :
    hookeStoredEnergy (lameTensor (blockShellMetric3 gInv) μ lam) d =
      hookeStoredEnergy (planeStressTensor gInv μ ν) (fun α β ↦ d α.castSucc β.castSucc) := by
  conv_lhs =>
    rw [hookeStoredEnergy_def, frobenius_real_inner_eq_sum_mul, sum_fin_three_castSucc_two]
  conv_rhs =>
    change hookeStoredEnergy (planeStressTensor gInv μ ν)
      (Matrix.of fun α β ↦ d α.castSucc β.castSucc)
    rw [hookeStoredEnergy_def, frobenius_real_inner_eq_sum_mul]
  have hd_cast : ∀ α : Fin 2, d α.castSucc 2 = 0 := fun α ↦ by fin_cases α <;> assumption
  have hd_cast' : ∀ β : Fin 2, d 2 β.castSucc = 0 := fun β ↦ by
    rw [hd.apply β.castSucc 2]; exact hd_cast β
  have h22_zero : applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d 2 2 = 0 := by
    rw [applyMatrix_lameTensor_blockShellMetric3_two_two, hd22, hlam]
    field_simp [h2ν, hν]; ring
  have hblock :
      ∀ α β : Fin 2,
        applyMatrix (lameTensor (blockShellMetric3 gInv) μ lam) d α.castSucc β.castSucc *
            d α.castSucc β.castSucc =
          applyMatrix (planeStressTensor gInv μ ν) (fun γ δ ↦ d γ.castSucc δ.castSucc) α β *
            d α.castSucc β.castSucc := fun α β ↦ by
    rw [condense_lameTensor_apply_castSucc gInv hlam h2ν hν hd22 α β]
  simp only [hd_cast, hd_cast', h22_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Matrix.of_apply, hblock]
  rfl

end StaticCondensation

/-! ### Metric Congruence Pushforward and Plane-Stress Coercivity -/

section CongruenceAndCoercivity

/-- Metric-congruence pushforward for `planeStressTensor`: valid for arbitrary
`C gInv : Matrix (Fin 2) (Fin 2) ℝ` and parameters `μ ν : ℝ`. -/
theorem planeStressTensor_congruence (C gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ) :
    planeStressTensor (C * gInv * Cᵀ) μ ν =
      rotateFourthOrderTensor C (planeStressTensor gInv μ ν) := by
  rw [planeStressTensor_eq_lameTensor, planeStressTensor_eq_lameTensor, lameTensor_congruence]

/-- Metric-congruence pushforward for `planeStressTensorRaw`: valid for arbitrary
`C gInv : Matrix (Fin 2) (Fin 2) ℝ` and parameters `μ ν : ℝ`. -/
theorem planeStressTensorRaw_congruence (C gInv : Matrix (Fin 2) (Fin 2) ℝ) (μ ν : ℝ) :
    planeStressTensorRaw (C * gInv * Cᵀ) μ ν =
      rotateFourthOrderTensor C (planeStressTensorRaw gInv μ ν) := by
  funext α β γ δ
  rw [planeStressTensorRaw_apply, rotateFourthOrderTensor_apply, mul_assoc (ν / (1 - ν))]
  have h1 := matrix_congruence_pair C gInv α γ β δ
  have h3 := matrix_congruence_pair C gInv α β γ δ
  have h3' :
      (C * gInv * Cᵀ) α β * (C * gInv * Cᵀ) γ δ =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2,
          C α a * C β b * C γ c * C δ d * (gInv a b * gInv c d) := by
    rw [h3, sum_swap_mid_ps]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ by ring
  rw [h1, h3']
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [planeStressTensorRaw_apply]; ring

/-- Matrix contraction of a rotated fourth-order tensor:
`applyMatrix (rotateFourthOrderTensor C W) M = C * applyMatrix W (Cᵀ * M * C) * Cᵀ`. -/
theorem applyMatrix_rotateFourthOrderTensor {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ)
    (W : FourthOrderTensor ι) (M : Matrix ι ι ℝ) :
    applyMatrix (rotateFourthOrderTensor C W) M = C * applyMatrix W (Cᵀ * M * C) * Cᵀ := by
  ext i j
  have hconj :
      ∀ c r : ι, (Cᵀ * M * C) c r = ∑ k : ι, ∑ l : ι, C k c * C l r * M k l := fun c r ↦ by
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hlhs :
      applyMatrix (rotateFourthOrderTensor C W) M i j =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ r : ι, ∑ k : ι, ∑ l : ι,
          C i a * C j b * C k c * C l r * W a b c r * M k l := by
    rw [applyMatrix_apply]
    simp only [rotateFourthOrderTensor_apply, Finset.sum_mul]
    rw [sum_comm_2_2_ps]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    exact sum_comm_2_2_ps _
  have hrhs :
      (C * applyMatrix W (Cᵀ * M * C) * Cᵀ) i j =
        ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ r : ι, ∑ k : ι, ∑ l : ι,
          C i a * C j b * C k c * C l r * W a b c r * M k l := by
    simp only [Matrix.mul_apply, transpose_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [applyMatrix_apply, hconj, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  exact hlhs.trans hrhs.symm

/-- Congruence-transpose adjointness for the Frobenius inner product:
`⟪C * A * Cᵀ, B⟫_ℝ = ⟪A, Cᵀ * B * C⟫_ℝ`. -/
theorem frobenius_inner_mul_transpose_left {ι : Type*} [Fintype ι] (C A B : Matrix ι ι ℝ) :
    ⟪C * A * Cᵀ, B⟫_ℝ = ⟪A, Cᵀ * B * C⟫_ℝ := by
  rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
  have hlhs :
      ∑ i : ι, ∑ j : ι, (C * A * Cᵀ) i j * B i j =
        ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, C i a * C j b * A a b * B i j := by
    have hexp : ∀ i j : ι, (C * A * Cᵀ) i j * B i j =
        ∑ a : ι, ∑ b : ι, C i a * C j b * A a b * B i j := fun i j ↦ by
      simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hexp]
    exact sum_comm_2_2_ps _
  have hrhs :
      ∑ a : ι, ∑ b : ι, A a b * (Cᵀ * B * C) a b =
        ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, C i a * C j b * A a b * B i j := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact hlhs.trans hrhs.symm

/-- Pullback of the Frobenius energy pairing under fourth-order tensor rotation:
`⟪applyMatrix (rotateFourthOrderTensor C W) d₁, d₂⟫_ℝ` equals
`⟪applyMatrix W (Cᵀ * d₁ * C), Cᵀ * d₂ * C⟫_ℝ`. -/
theorem inner_applyMatrix_rotateFourthOrderTensor {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ)
    (W : FourthOrderTensor ι) (d₁ d₂ : Matrix ι ι ℝ) :
    ⟪applyMatrix (rotateFourthOrderTensor C W) d₁, d₂⟫_ℝ =
      ⟪applyMatrix W (Cᵀ * d₁ * C), Cᵀ * d₂ * C⟫_ℝ := by
  rw [applyMatrix_rotateFourthOrderTensor, frobenius_inner_mul_transpose_left]

/-- Exact Euclidean (`gInv = 1`) quadratic energy decomposition in trace and deviatoric parts
for a symmetric `2 × 2` strain `d`. -/
theorem inner_applyMatrix_planeStressTensor_one (μ ν : ℝ) (hν : 1 - ν ≠ 0)
    {d : Matrix (Fin 2) (Fin 2) ℝ} (hd : d.IsSymm) :
    ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) μ ν) d, d⟫_ℝ =
      2 * μ * (((1 + ν) / (2 * (1 - ν))) * d.trace ^ 2 + ‖deviatoric d‖ ^ 2) := by
  rw [applyMatrix_planeStressTensor isSymm_one hd, Matrix.one_mul, Matrix.mul_one,
    inner_add_left, frobenius_inner_smul_left, RCLike.conj_to_real,
    frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    frobenius_real_inner_eq_sum_mul]
  have h1d : ∑ i : Fin 2, ∑ j : Fin 2, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * d i j = d.trace := by
    simp [Matrix.trace, Fin.sum_univ_two]
  rw [h1d, frobenius_norm_sq_eq_trace_add_deviatoric]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  field_simp [hν]
  ring

/-- Strict positive definiteness of `planeStressTensor gInv μ ν` on symmetric nonzero `2 × 2`
strains when `gInv.PosDef`, `0 < μ`, `-1 < ν`, and `ν < 1`. -/
theorem inner_applyMatrix_planeStressTensor_pos {gInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gInv.PosDef) {μ ν : ℝ} (hμ : 0 < μ) (hν_lb : -1 < ν) (hν_ub : ν < 1)
    {d : Matrix (Fin 2) (Fin 2) ℝ} (hd : d.IsSymm) (hne : d ≠ 0) :
    0 < ⟪applyMatrix (planeStressTensor gInv μ ν) d, d⟫_ℝ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := hg.posSemidef.choleskyLower
  have hLL : Lᵀ * L = gInv := hg.posSemidef.transpose_choleskyLower_mul_self
  have hdet_sq : L.det * L.det = gInv.det := by
    calc L.det * L.det = Lᵀ.det * L.det := by rw [det_transpose]
      _ = (Lᵀ * L).det := by rw [← det_mul]
      _ = gInv.det := by rw [hLL]
  have hdetL : L.det ≠ 0 := fun h0 ↦ by
    have : gInv.det = 0 := by rw [← hdet_sq, h0, mul_zero]
    linarith [hg.det_pos]
  have hunitL : IsUnit L.det := isUnit_iff_ne_zero.mpr hdetL
  have hunitLt : IsUnit Lᵀ.det := by rw [det_transpose]; exact hunitL
  have hg_cong : gInv = Lᵀ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (Lᵀ)ᵀ := by
    rw [transpose_transpose, Matrix.mul_one, hLL]
  let E : Matrix (Fin 2) (Fin 2) ℝ := L * d * Lᵀ
  have hE_symm : E.IsSymm := by
    rw [IsSymm]
    simp only [E, transpose_mul, transpose_transpose, Matrix.mul_assoc, hd.eq]
  have hE_ne : E ≠ 0 := fun hE0 ↦ hne <| by
    have h1 : L * d * Lᵀ = 0 := hE0
    have h2 : L⁻¹ * (L * d * Lᵀ) * (Lᵀ)⁻¹ = 0 := by simp [h1]
    have h3 : L⁻¹ * (L * d * Lᵀ) * (Lᵀ)⁻¹ = d := by
      calc L⁻¹ * (L * d * Lᵀ) * (Lᵀ)⁻¹
          = (L⁻¹ * L) * d * (Lᵀ * (Lᵀ)⁻¹) := by simp only [Matrix.mul_assoc]
        _ = 1 * d * 1 := by
            rw [Matrix.nonsing_inv_mul _ hunitL, Matrix.mul_nonsing_inv _ hunitLt]
        _ = d := by rw [Matrix.one_mul, Matrix.mul_one]
    exact h3.symm.trans h2
  have h1ν : 1 - ν ≠ 0 := by linarith
  have heq :
      ⟪applyMatrix (planeStressTensor gInv μ ν) d, d⟫_ℝ =
        2 * μ * (((1 + ν) / (2 * (1 - ν))) * E.trace ^ 2 + ‖deviatoric E‖ ^ 2) := by
    conv_lhs => rw [hg_cong, planeStressTensor_congruence]
    rw [inner_applyMatrix_rotateFourthOrderTensor, transpose_transpose]
    exact inner_applyMatrix_planeStressTensor_one μ ν h1ν hE_symm
  rw [heq]
  have hcoeff : 0 < (1 + ν) / (2 * (1 - ν)) := div_pos (by linarith) (by linarith)
  have hEnorm_pos : 0 < ‖E‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hE_ne)
  rw [frobenius_norm_sq_eq_trace_add_deviatoric] at hEnorm_pos
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hEnorm_pos
  have hpos_sum : 0 < ((1 + ν) / (2 * (1 - ν))) * E.trace ^ 2 + ‖deviatoric E‖ ^ 2 := by
    by_cases htr : E.trace = 0
    · have hdev : 0 < ‖deviatoric E‖ ^ 2 := by
        rw [htr] at hEnorm_pos; linarith
      rw [htr]; nlinarith
    · have htr_pos : 0 < E.trace ^ 2 := sq_pos_of_ne_zero htr
      have h1 : 0 < ((1 + ν) / (2 * (1 - ν))) * E.trace ^ 2 := mul_pos hcoeff htr_pos
      have h2 : 0 ≤ ‖deviatoric E‖ ^ 2 := sq_nonneg _
      linarith
  exact mul_pos (mul_pos two_pos hμ) hpos_sum

/-- Coercivity (nonnegativity) of `planeStressTensor gInv μ ν` on symmetric `2 × 2` strains
when `gInv.PosDef`, `0 < μ`, `-1 < ν`, and `ν < 1`. -/
theorem inner_applyMatrix_planeStressTensor_nonneg {gInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gInv.PosDef) {μ ν : ℝ} (hμ : 0 < μ) (hν_lb : -1 < ν) (hν_ub : ν < 1)
    {d : Matrix (Fin 2) (Fin 2) ℝ} (hd : d.IsSymm) :
    0 ≤ ⟪applyMatrix (planeStressTensor gInv μ ν) d, d⟫_ℝ := by
  rcases eq_or_ne d 0 with rfl | hne
  · simp
  · exact (inner_applyMatrix_planeStressTensor_pos hg hμ hν_lb hν_ub hd hne).le

/-- Nonnegativity of `hookeStoredEnergy (planeStressTensor gInv μ ν) d` on symmetric strains
under `gInv.PosDef`, `0 < μ`, and `-1 < ν < 1`. -/
theorem hookeStoredEnergy_planeStressTensor_nonneg {gInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gInv.PosDef) {μ ν : ℝ} (hμ : 0 < μ) (hν_lb : -1 < ν) (hν_ub : ν < 1)
    {d : Matrix (Fin 2) (Fin 2) ℝ} (hd : d.IsSymm) :
    0 ≤ hookeStoredEnergy (planeStressTensor gInv μ ν) d := by
  rw [hookeStoredEnergy_def]
  exact mul_nonneg (by positivity)
    (inner_applyMatrix_planeStressTensor_nonneg hg hμ hν_lb hν_ub hd)

/-- Strict positivity of `hookeStoredEnergy (planeStressTensor gInv μ ν) d` on symmetric nonzero
strains under `gInv.PosDef`, `0 < μ`, and `-1 < ν < 1`. -/
theorem hookeStoredEnergy_planeStressTensor_pos {gInv : Matrix (Fin 2) (Fin 2) ℝ}
    (hg : gInv.PosDef) {μ ν : ℝ} (hμ : 0 < μ) (hν_lb : -1 < ν) (hν_ub : ν < 1)
    {d : Matrix (Fin 2) (Fin 2) ℝ} (hd : d.IsSymm) (hne : d ≠ 0) :
    0 < hookeStoredEnergy (planeStressTensor gInv μ ν) d := by
  rw [hookeStoredEnergy_def]
  exact mul_pos (by positivity)
    (inner_applyMatrix_planeStressTensor_pos hg hμ hν_lb hν_ub hd hne)

end CongruenceAndCoercivity

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Standard non-orthogonal `2 × 2` contravariant metric `!![2, 1; 1, 1]` on `Fin 2`. -/
def nonOrthogMetric2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 1]]

theorem nonOrthogMetric2_def :
    nonOrthogMetric2 = Matrix.of ![![(2 : ℝ), 1], ![1, 1]] := by rfl

@[simp, grind =]
theorem nonOrthogMetric2_apply (i j : Fin 2) :
    nonOrthogMetric2 i j = ![![(2 : ℝ), 1], ![1, 1]] i j := by rfl

/-- Upper-triangular congruence factor `!![1, 1; 0, 1]` satisfying
`nonOrthogFactor2 * 1 * nonOrthogFactor2ᵀ = nonOrthogMetric2`. -/
def nonOrthogFactor2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]

theorem nonOrthogFactor2_def :
    nonOrthogFactor2 = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] := by rfl

@[simp, grind =]
theorem nonOrthogFactor2_apply (i j : Fin 2) :
    nonOrthogFactor2 i j = ![![(1 : ℝ), 1], ![0, 1]] i j := by rfl

/-- Congruence factorization `nonOrthogMetric2 = nonOrthogFactor2 * 1 * nonOrthogFactor2ᵀ`. -/
theorem nonOrthogMetric2_eq_congruence :
    nonOrthogMetric2 = nonOrthogFactor2 * (1 : Matrix (Fin 2) (Fin 2) ℝ) * nonOrthogFactor2ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] ; norm_num

/-- Determinant `nonOrthogMetric2.det = 1`. -/
theorem nonOrthogMetric2_det : nonOrthogMetric2.det = 1 := by
  rw [Matrix.det_fin_two]; simp; norm_num

/-- Symmetry of the non-orthogonal metric `nonOrthogMetric2`. -/
theorem nonOrthogMetric2_isSymm : nonOrthogMetric2.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive definiteness of the non-orthogonal metric `nonOrthogMetric2`. -/
theorem nonOrthogMetric2_posDef : nonOrthogMetric2.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr nonOrthogMetric2_isSymm) fun x hx ↦ ?_
  have hq :
      star x ⬝ᵥ (nonOrthogMetric2 *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, nonOrthogMetric2_apply]
    norm_num; ring
  rw [hq]
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    rw [h0, zero_add, zero_pow two_ne_zero, add_zero]
    exact sq_pos_of_ne_zero h1
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h0)

/-- Non-vacuity witness at the Euclidean metric `1`, shear modulus `μ = 1`, and Poisson's ratio
`ν = 1 / 3` (`lam = 2`), verifying Hooke symmetry, 3D-to-2D condensation at `d = diag(1, 1, -1)`,
and strict positivity `⟪planeStressTensor 1 1 (1 / 3) : 1, 1⟫ = 8 > 0`. -/
theorem planeStressEuclideanWitness_pos :
    let d3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, (-1 : ℝ)]
    IsHookeTensor (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 3)) ∧
      (blockShellMetric3 (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
      applyMatrix (lameTensor (blockShellMetric3 (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 2) d3 2 2 = 0 ∧
      (applyMatrix (lameTensor (blockShellMetric3 (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 2) d3).submatrix
          Fin.castSucc Fin.castSucc =
        applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 3)) 1 ∧
      ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 3)) 1, 1⟫_ℝ = 8 ∧
      0 < ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 3)) 1, 1⟫_ℝ := by
  dsimp only
  let d3 : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, (-1 : ℝ)]
  have hsub : (fun α β : Fin 2 ↦ d3 α.castSucc β.castSucc) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext α β; fin_cases α <;> fin_cases β <;> simp [d3]
  have hd22 :
      d3 2 2 = -((1 / 3 : ℝ) / (1 - 1 / 3)) *
        ∑ α : Fin 2, ∑ β : Fin 2,
          (1 : Matrix (Fin 2) (Fin 2) ℝ) α β * d3 α.castSucc β.castSucc := by
    simp [d3, Fin.sum_univ_two]; norm_num
  have hlam : (2 : ℝ) = 2 * 1 * (1 / 3) / (1 - 2 * (1 / 3)) := by norm_num
  have h22 :
      applyMatrix (lameTensor (blockShellMetric3 (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 2) d3 2 2 =
        0 :=
    (applyMatrix_lameTensor_blockShellMetric3_two_two_eq_zero_iff 1 d3 hlam one_ne_zero
      (by norm_num) (by norm_num)).mpr hd22
  have hcond :
      (applyMatrix (lameTensor (blockShellMetric3 (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 2) d3).submatrix
          Fin.castSucc Fin.castSucc =
        applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 3)) 1 := by
    have hcond0 := condense_lameTensor_eq_planeStressTensor 1 hlam (by norm_num) (by norm_num) hd22
    rwa [hsub] at hcond0
  have hval :
      ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (1 / 3)) 1,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = 8 := by
    rw [inner_applyMatrix_planeStressTensor_one 1 (1 / 3) (by norm_num) isSymm_one,
      deviatoric_one, norm_zero, zero_pow two_ne_zero, add_zero, trace_one, Fintype.card_fin]
    norm_num
  refine ⟨isHookeTensor_planeStressTensor isSymm_one 1 (1 / 3),
    blockShellMetric3_posDef_iff.mpr Matrix.PosDef.one, h22, hcond, hval, by linarith⟩

/-- Non-vacuity witness at the non-orthogonal metric `nonOrthogMetric2 = !![2, 1; 1, 1]` with
`μ = 1`, `ν = 1 / 3`, verifying `PosDef`, congruence pushforward from `1`, Hooke symmetry, and
`⟪planeStressTensor nonOrthogMetric2 1 (1 / 3) : 1, 1⟫ = 23 > 0`. -/
theorem planeStressNonOrthogWitness_pos :
    IsHookeTensor (planeStressTensor nonOrthogMetric2 1 (1 / 3)) ∧
      (blockShellMetric3 nonOrthogMetric2).PosDef ∧
      (blockShellMetric3 nonOrthogMetric2).det = 1 ∧
      planeStressTensor nonOrthogMetric2 1 (1 / 3) =
        rotateFourthOrderTensor nonOrthogFactor2 (planeStressTensor 1 1 (1 / 3)) ∧
      ⟪applyMatrix (planeStressTensor nonOrthogMetric2 1 (1 / 3)) 1, 1⟫_ℝ = 23 ∧
      0 < ⟪applyMatrix (planeStressTensor nonOrthogMetric2 1 (1 / 3)) 1, 1⟫_ℝ := by
  have hcong :
      planeStressTensor nonOrthogMetric2 1 (1 / 3) =
        rotateFourthOrderTensor nonOrthogFactor2 (planeStressTensor 1 1 (1 / 3)) := by
    conv_lhs => rw [nonOrthogMetric2_eq_congruence]
    exact planeStressTensor_congruence nonOrthogFactor2 1 1 (1 / 3)
  have hval :
      ⟪applyMatrix (planeStressTensor nonOrthogMetric2 1 (1 / 3)) 1,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = 23 := by
    rw [applyMatrix_planeStressTensor nonOrthogMetric2_isSymm isSymm_one, Matrix.mul_one,
      inner_add_left, frobenius_inner_smul_left, RCLike.conj_to_real,
      frobenius_inner_smul_left, RCLike.conj_to_real, frobenius_real_inner_eq_sum_mul,
      frobenius_real_inner_eq_sum_mul]
    simp [Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]
    norm_num
  refine ⟨isHookeTensor_planeStressTensor nonOrthogMetric2_isSymm 1 (1 / 3),
    blockShellMetric3_posDef_iff.mpr nonOrthogMetric2_posDef,
    by rw [blockShellMetric3_det, nonOrthogMetric2_det], hcong, hval, by linarith⟩

/-- Sharpness witness for `-1 < ν`: at `gInv = 1`, `μ = 1`, and `ν = -2`, the symmetric nonzero
strain `d = 1` produces negative elastic pairing `-4 / 3 < 0`. -/
theorem planeStress_coercivity_sharp_neg_two :
    ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-2)) 1,
      (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = -4 / 3 ∧
      ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-2)) 1,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ < 0 ∧
      ¬ 0 ≤ ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-2)) 1,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ := by
  have hval :
      ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-2)) 1,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = -4 / 3 := by
    rw [inner_applyMatrix_planeStressTensor_one 1 (-2) (by norm_num) isSymm_one,
      deviatoric_one, norm_zero, zero_pow two_ne_zero, add_zero, trace_one, Fintype.card_fin]
    norm_num
  refine ⟨hval, by linarith, by linarith⟩

/-- Boundary sharpness witness at `ν = -1`: strict coercivity fails on `d = 1 ≠ 0` since
`⟪planeStressTensor 1 1 (-1) : 1, 1⟫ = 0`. -/
theorem planeStress_coercivity_sharp_neg_one :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 ∧
      ⟪applyMatrix (planeStressTensor (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (-1)) 1,
        (1 : Matrix (Fin 2) (Fin 2) ℝ)⟫_ℝ = 0 := by
  refine ⟨one_ne_zero, ?_⟩
  rw [inner_applyMatrix_planeStressTensor_one 1 (-1) (by norm_num) isSymm_one,
    deviatoric_one, norm_zero, zero_pow two_ne_zero, add_zero, trace_one, Fintype.card_fin]
  norm_num

/-- Sharpness of the `g.det ≠ 0` hypothesis in `blockShellMetric3_inv`: for `g = 0`,
`(blockShellMetric3 0)⁻¹ = 0` whereas `blockShellMetric3 (0⁻¹) 2 2 = 1`. -/
theorem blockShellMetric3_inv_zero_ne :
    (blockShellMetric3 (0 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ ≠
      blockShellMetric3 ((0 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹) := by
  intro h
  have hdet : (blockShellMetric3 (0 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [blockShellMetric3_det, Matrix.det_zero]
  have hinv0 : (blockShellMetric3 (0 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by simp [hdet])
  have h22 := congrFun (congrFun h 2) 2
  rw [hinv0, Matrix.zero_apply, blockShellMetric3_apply_two_two] at h22
  norm_num at h22

end Witnesses

end Elasticity
