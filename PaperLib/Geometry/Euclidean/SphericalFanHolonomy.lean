module

public import Mathlib.Logic.Equiv.Fin.Rotate
public import PaperLib.Geometry.Euclidean.SpinorRotation

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.CrossProduct
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# Spherical Polygon Fan Holonomy in `SU(2)`

Building on `PaperLib.Geometry.Euclidean.SpinorRotation`, this module develops oriented
face normals, signed dihedral angles, and the `SU(2)` holonomy of spherical polygon fans on
the unit sphere `S²`:

1. **Unit cross normals and oriented dihedral angles**: `EuclideanGeometry.unitVecCrossNorm`
   and `EuclideanGeometry.orientedDihedralAngle` taking values in `(-π, π]`, with `SO(3)`
   invariance, rotation recovery, and axis-reversal symmetry.
2. **Spherical polygon fan holonomy in `SU(2)`**: `EuclideanGeometry.fanNormal`,
   `EuclideanGeometry.fanAngle`, `EuclideanGeometry.fanDihedral`, `EuclideanGeometry.fanStep`,
   and `EuclideanGeometry.fanHolonomy`. We prove:
   - `EuclideanGeometry.su2ToSO3_fanHolonomy_eq_one` and
     `EuclideanGeometry.fanHolonomy_eq_one_or_neg_one`: closed-loop `SO(3)` holonomy and `±1`
     spinor parity quantization.
   - `EuclideanGeometry.fanHolonomy_mulVec_of_mem_SO3` and
     `EuclideanGeometry.fanHolonomy_comp_finRotate`: `SO(3)` and cyclic-shift invariance.
   - `EuclideanGeometry.fanHolonomy_continuousOn` and
     `EuclideanGeometry.fanHolonomy_eq_of_homotopy`: continuity and homotopy invariance on the
     open locus of non-collinear, non-folding unit fans.
   - `EuclideanGeometry.fanHolonomy_snoc_eq` and
     `EuclideanGeometry.fanHolonomy_planar_winding_one`: subdivision invariance under positive
     ray insertion and planar winding-1 holonomy.
3. **Universal `k = 3` theorem and `[Nontrivial]` witnesses**:
   - `EuclideanGeometry.octantFan` and `EuclideanGeometry.fanHolonomy_octantFan`: positive
     witness with `fanHolonomy octantFan = -1`.
   - `EuclideanGeometry.fanHolonomy_fin3_eq_neg_one`: every non-collinear, non-folding unit
     `3`-fan on `S²` has `fanHolonomy r = -1`.
   - `EuclideanGeometry.bowtieFan` and `EuclideanGeometry.fanHolonomy_bowtieFan`: negative
     witness for `k = 4` showing that non-simple unit non-collinear non-folding fans can have
     `fanHolonomy = 1`.

## Main declarations

- `EuclideanGeometry.unitVecCrossNorm`, `EuclideanGeometry.orientedDihedralAngle`: oriented
  triangle normals and signed dihedral angles in `(-π, π]`.
- `EuclideanGeometry.fanNormal`, `EuclideanGeometry.fanAngle`, `EuclideanGeometry.fanDihedral`,
  `EuclideanGeometry.fanStep`, `EuclideanGeometry.fanHolonomy`: spherical `k`-fan holonomy.
- `EuclideanGeometry.su2ToSO3_fanHolonomy_eq_one`,
  `EuclideanGeometry.fanHolonomy_eq_one_or_neg_one`,
  `EuclideanGeometry.fanHolonomy_mulVec_of_mem_SO3`,
  `EuclideanGeometry.fanHolonomy_comp_finRotate`,
  `EuclideanGeometry.fanHolonomy_continuousOn`,
  `EuclideanGeometry.fanHolonomy_eq_of_homotopy`,
  `EuclideanGeometry.fanHolonomy_snoc_eq`,
  `EuclideanGeometry.fanHolonomy_planar_winding_one`,
  `EuclideanGeometry.fanHolonomy_fin3_eq_neg_one`,
  `EuclideanGeometry.octantFan`, `EuclideanGeometry.fanHolonomy_octantFan`,
  `EuclideanGeometry.bowtieFan`, `EuclideanGeometry.fanHolonomy_bowtieFan`.
-/

public section

open Matrix Real
open scoped Quaternion

namespace EuclideanGeometry

/-! ### 1. Unit cross normals and oriented dihedral angles -/

/-- The normalized clockwise face normal `(v ⨯₃ u) / ‖v ⨯₃ u‖₂` of the triangle `(0, u, v)`. -/
noncomputable def unitVecCrossNorm (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (√((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)))⁻¹ • (v ⨯₃ u)

/-- Definitional unfolding of `EuclideanGeometry.unitVecCrossNorm`. -/
theorem unitVecCrossNorm_def (u v : Fin 3 → ℝ) :
    unitVecCrossNorm u v = (√((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)))⁻¹ • (v ⨯₃ u) := (rfl)

private theorem dot_self_pos_of_ne_zero {w : Fin 3 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have hnn : 0 ≤ w ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  refine lt_of_le_of_ne hnn fun h ↦ hw ?_
  have hsum : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using h.symm
  ext i; fin_cases i
  · change w 0 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · change w 1 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
  · change w 2 = 0; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]

private theorem cross_ne_zero_swap {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) : v ⨯₃ u ≠ 0 :=
  fun hv ↦ h (by rw [← cross_anticomm, hv, neg_zero])

/-- For non-collinear `u, v`, `unitVecCrossNorm u v` is a unit vector. -/
theorem dot_self_unitVecCrossNorm {u v : Fin 3 → ℝ} (h : u ⨯₃ v ≠ 0) :
    unitVecCrossNorm u v ⬝ᵥ unitVecCrossNorm u v = 1 := by
  have hpos := dot_self_pos_of_ne_zero (cross_ne_zero_swap h)
  rw [unitVecCrossNorm_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

@[simp, grind =] theorem dot_left_unitVecCrossNorm (u v : Fin 3 → ℝ) :
    u ⬝ᵥ unitVecCrossNorm u v = 0 := by
  rw [unitVecCrossNorm_def, dotProduct_smul, dot_cross_self, smul_zero]

@[simp, grind =] theorem dot_right_unitVecCrossNorm (u v : Fin 3 → ℝ) :
    v ⬝ᵥ unitVecCrossNorm u v = 0 := by
  rw [unitVecCrossNorm_def, dotProduct_smul, dot_self_cross, smul_zero]

/-- `unitVecCrossNorm` is equivariant under `SO(3)`. -/
theorem unitVecCrossNorm_mulVec_of_mem_SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) : unitVecCrossNorm (R.1 *ᵥ u) (R.1 *ᵥ v) = R.1 *ᵥ unitVecCrossNorm u v := by
  rw [unitVecCrossNorm_def, unitVecCrossNorm_def,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2,
    Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp R.2.1, Matrix.mulVec_smul]

/-- Rotating a unit vector `u` by `-arccos (u ⬝ᵥ v)` around `unitVecCrossNorm u v` gives `v`. -/
theorem unitVecCrossNorm_rotate_formula {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⨯₃ v ≠ 0) :
    let γ := arccos (u ⬝ᵥ v)
    v = cos (-γ) • u + sin (-γ) • (unitVecCrossNorm u v ⨯₃ u) := by
  intro γ
  have hcross_sq : (v ⨯₃ u) ⬝ᵥ (v ⨯₃ u) = 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [cross_dot_cross, hu, hv, dotProduct_comm v u]; ring
  have hpos : 0 < 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [← hcross_sq]; exact dot_self_pos_of_ne_zero (cross_ne_zero_swap huv)
  have hcos : cos γ = u ⬝ᵥ v :=
    cos_arccos (by nlinarith [sq_nonneg (u ⬝ᵥ v + 1)]) (by nlinarith [sq_nonneg (u ⬝ᵥ v - 1)])
  have hs_ne : √((v ⨯₃ u) ⬝ᵥ (v ⨯₃ u)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by rw [hcross_sq]; exact hpos)).ne'
  have hbac : (v ⨯₃ u) ⨯₃ u = (u ⬝ᵥ v) • u - v := by
    rw [cross_cross_eq_smul_sub_smul, hu, dotProduct_comm v u, one_smul]
  rw [cos_neg, sin_neg, hcos, sin_arccos, ← hcross_sq, unitVecCrossNorm_def, map_smul,
    LinearMap.smul_apply, hbac, neg_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]; abel

/-- The **oriented dihedral angle** in `(-π, π]` from `n₁` to `n₂` about `axis`. -/
noncomputable def orientedDihedralAngle (axis n₁ n₂ : Fin 3 → ℝ) : ℝ :=
  Complex.arg ⟨n₁ ⬝ᵥ n₂, (axis ⨯₃ n₁) ⬝ᵥ n₂⟩

/-- Definitional unfolding of `EuclideanGeometry.orientedDihedralAngle`. -/
theorem orientedDihedralAngle_def (axis n₁ n₂ : Fin 3 → ℝ) :
    orientedDihedralAngle axis n₁ n₂ = Complex.arg ⟨n₁ ⬝ᵥ n₂, (axis ⨯₃ n₁) ⬝ᵥ n₂⟩ := (rfl)

/-- Simultaneous reversal `(axis, n₁, n₂) ↦ (-axis, n₂, n₁)` preserves `orientedDihedralAngle`. -/
theorem orientedDihedralAngle_neg_axis_swap (axis n₁ n₂ : Fin 3 → ℝ) :
    orientedDihedralAngle (-axis) n₂ n₁ = orientedDihedralAngle axis n₁ n₂ := by
  rw [orientedDihedralAngle_def, orientedDihedralAngle_def]; congr 1; apply Complex.ext
  · exact dotProduct_comm n₂ n₁
  · simp only [map_neg, LinearMap.neg_apply, neg_dotProduct]
    rw [dotProduct_comm (axis ⨯₃ n₂) n₁, triple_product_permutation n₁ axis n₂,
      triple_product_permutation axis n₂ n₁, ← cross_anticomm axis n₁, dotProduct_comm,
      neg_dotProduct, neg_neg]

/-- `orientedDihedralAngle` is invariant under global `SO(3)` rotations. -/
theorem orientedDihedralAngle_mulVec_of_mem_SO3
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (axis n₁ n₂ : Fin 3 → ℝ) :
    orientedDihedralAngle (R.1 *ᵥ axis) (R.1 *ᵥ n₁) (R.1 *ᵥ n₂) =
      orientedDihedralAngle axis n₁ n₂ := by
  rw [orientedDihedralAngle_def, orientedDihedralAngle_def,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2,
    Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp R.2.1,
    Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp R.2.1]

/-- The oriented dihedral angle between a unit normal and itself is `0`. -/
theorem orientedDihedralAngle_self {axis n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    orientedDihedralAngle axis n n = 0 := by
  rw [orientedDihedralAngle_def, hn, dotProduct_comm (axis ⨯₃ n) n, dot_cross_self]
  change Complex.arg (1 : ℂ) = 0; exact Complex.arg_one

/-- `orientedDihedralAngle` takes values in `(-π, π]`. -/
theorem orientedDihedralAngle_mem_Ioc (axis n₁ n₂ : Fin 3 → ℝ) :
    orientedDihedralAngle axis n₁ n₂ ∈ Set.Ioc (-π) π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private theorem expand_orth_basis {axis n₁ n₂ : Fin 3 → ℝ}
    (ha : axis ⬝ᵥ axis = 1) (h1 : n₁ ⬝ᵥ n₁ = 1) (ha1 : axis ⬝ᵥ n₁ = 0)
    (ha2 : axis ⬝ᵥ n₂ = 0) :
    n₂ = (n₁ ⬝ᵥ n₂) • n₁ + ((axis ⨯₃ n₁) ⬝ᵥ n₂) • (axis ⨯₃ n₁) := by
  have hc0 : axis ⬝ᵥ (axis ⨯₃ n₁) = 0 := dot_self_cross _ _
  have hc1 : n₁ ⬝ᵥ (axis ⨯₃ n₁) = 0 := dot_cross_self _ _
  have hc2 : (axis ⨯₃ n₁) ⬝ᵥ (axis ⨯₃ n₁) = 1 := by
    rw [cross_dot_cross, ha, h1, dotProduct_comm n₁ axis, ha1]; ring
  set w := n₂ - ((n₁ ⬝ᵥ n₂) • n₁ + ((axis ⨯₃ n₁) ⬝ᵥ n₂) • (axis ⨯₃ n₁))
  have hw0 : axis ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, ha2, ha1, hc0]
  have hw1 : n₁ ⬝ᵥ w = 0 := by simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, h1, hc1]
  have hw2 : (axis ⨯₃ n₁) ⬝ᵥ w = 0 := by
    simp [w, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_comm (axis ⨯₃ n₁) n₁,
      hc1, hc2]
  have hdet : (Matrix.of ![axis, n₁, axis ⨯₃ n₁]).det = 1 := by
    have htp := triple_product_eq_det axis n₁ (axis ⨯₃ n₁)
    rw [triple_product_permutation, triple_product_permutation] at htp; exact htp.symm.trans hc2
  have hmul : Matrix.of ![axis, n₁, axis ⨯₃ n₁] *ᵥ w = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, hw0, hw1, hw2]
  exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (by rw [hdet]; norm_num) hmul)

/-- Cosine and sine of `orientedDihedralAngle axis n₁ n₂`. -/
theorem cos_sin_orientedDihedralAngle {axis n₁ n₂ : Fin 3 → ℝ}
    (ha : axis ⬝ᵥ axis = 1) (h1 : n₁ ⬝ᵥ n₁ = 1) (h2 : n₂ ⬝ᵥ n₂ = 1)
    (ha1 : axis ⬝ᵥ n₁ = 0) (ha2 : axis ⬝ᵥ n₂ = 0) :
    cos (orientedDihedralAngle axis n₁ n₂) = n₁ ⬝ᵥ n₂ ∧
      sin (orientedDihedralAngle axis n₁ n₂) = (axis ⨯₃ n₁) ⬝ᵥ n₂ := by
  have hexp := expand_orth_basis ha h1 ha1 ha2
  have hnormSq : (n₁ ⬝ᵥ n₂) ^ 2 + ((axis ⨯₃ n₁) ⬝ᵥ n₂) ^ 2 = 1 := by
    have hdot := congrArg (· ⬝ᵥ n₂) hexp
    rw [h2, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hdot
    linarith
  set z : ℂ := ⟨n₁ ⬝ᵥ n₂, (axis ⨯₃ n₁) ⬝ᵥ n₂⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply,
      show z.re * z.re + z.im * z.im = 1 by simpa [sq] using hnormSq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun hz0 ↦ by rw [hz0, norm_zero] at hznorm; norm_num at hznorm
  exact ⟨by rw [orientedDihedralAngle_def, Complex.cos_arg hz_ne, hznorm, div_one],
    by rw [orientedDihedralAngle_def, Complex.sin_arg, hznorm, div_one]⟩

/-- **Rotation recovery from oriented dihedral angle**: for unit `axis, n₁, n₂` with
`axis ⊥ n₁, n₂`, `n₂ = cos θ • n₁ + sin θ • (axis ⨯₃ n₁)`. -/
theorem eq_cos_smul_add_sin_smul_cross_of_orientedDihedralAngle {axis n₁ n₂ : Fin 3 → ℝ}
    (ha : axis ⬝ᵥ axis = 1) (h1 : n₁ ⬝ᵥ n₁ = 1) (h2 : n₂ ⬝ᵥ n₂ = 1)
    (ha1 : axis ⬝ᵥ n₁ = 0) (ha2 : axis ⬝ᵥ n₂ = 0) :
    n₂ = cos (orientedDihedralAngle axis n₁ n₂) • n₁ +
      sin (orientedDihedralAngle axis n₁ n₂) • (axis ⨯₃ n₁) := by
  obtain ⟨hc, hs⟩ := cos_sin_orientedDihedralAngle ha h1 h2 ha1 ha2
  rw [hc, hs]; exact expand_orth_basis ha h1 ha1 ha2

private theorem mem_slitPlane_of_ne_neg {axis n₁ n₂ : Fin 3 → ℝ}
    (ha : axis ⬝ᵥ axis = 1) (h1 : n₁ ⬝ᵥ n₁ = 1) (h2 : n₂ ⬝ᵥ n₂ = 1)
    (ha1 : axis ⬝ᵥ n₁ = 0) (ha2 : axis ⬝ᵥ n₂ = 0) (hne : n₁ ≠ -n₂) :
    (⟨n₁ ⬝ᵥ n₂, (axis ⨯₃ n₁) ⬝ᵥ n₂⟩ : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; by_contra h; push Not at h
  have hexp := expand_orth_basis ha h1 ha1 ha2
  have hre : n₁ ⬝ᵥ n₂ ≤ 0 := h.1; have him : (axis ⨯₃ n₁) ⬝ᵥ n₂ = 0 := h.2
  rw [him, zero_smul, add_zero] at hexp
  have hdot := congrArg (· ⬝ᵥ n₂) hexp; rw [h2, smul_dotProduct, smul_eq_mul] at hdot
  have hneg1 : n₁ ⬝ᵥ n₂ = -1 := by nlinarith
  rw [hneg1, neg_one_smul] at hexp; exact hne (by rw [hexp, neg_neg])

/-! ### 2. Spherical polygon fan holonomy in `SU(2)` -/

section FanHolonomy

variable {k : ℕ}

/-- The normalized face normal of the `m`-th triangle `(0, r m, r (finRotate k m))`. -/
noncomputable def fanNormal (r : Fin k → Fin 3 → ℝ) (m : Fin k) : Fin 3 → ℝ :=
  unitVecCrossNorm (r m) (r (finRotate k m))

/-- Definitional unfolding of `EuclideanGeometry.fanNormal`. -/
theorem fanNormal_def (r : Fin k → Fin 3 → ℝ) (m : Fin k) :
    fanNormal r m = unitVecCrossNorm (r m) (r (finRotate k m)) := (rfl)

/-- The face angle `arccos (r m ⬝ᵥ r (finRotate k m))` of the `m`-th triangle. -/
noncomputable def fanAngle (r : Fin k → Fin 3 → ℝ) (m : Fin k) : ℝ :=
  arccos (r m ⬝ᵥ r (finRotate k m))

/-- Definitional unfolding of `EuclideanGeometry.fanAngle`. -/
theorem fanAngle_def (r : Fin k → Fin 3 → ℝ) (m : Fin k) :
    fanAngle r m = arccos (r m ⬝ᵥ r (finRotate k m)) := (rfl)

/-- The oriented dihedral angle at ray `r m` between incoming and outgoing face normals. -/
noncomputable def fanDihedral (r : Fin k → Fin 3 → ℝ) (m : Fin k) : ℝ :=
  orientedDihedralAngle (r m) (fanNormal r ((finRotate k).symm m)) (fanNormal r m)

/-- Definitional unfolding of `EuclideanGeometry.fanDihedral`. -/
theorem fanDihedral_def (r : Fin k → Fin 3 → ℝ) (m : Fin k) :
    fanDihedral r m =
      orientedDihedralAngle (r m) (fanNormal r ((finRotate k).symm m)) (fanNormal r m) := (rfl)

/-- The `m`-th `SU(2)` transport step `upsilonX (fanDihedral r m) * upsilonZ (-fanAngle r m)`. -/
noncomputable def fanStep (r : Fin k → Fin 3 → ℝ) (m : Fin k) : TauCeti.SU2 :=
  upsilonX (fanDihedral r m) * upsilonZ (-fanAngle r m)

/-- Definitional unfolding of `EuclideanGeometry.fanStep`. -/
theorem fanStep_def (r : Fin k → Fin 3 → ℝ) (m : Fin k) :
    fanStep r m = upsilonX (fanDihedral r m) * upsilonZ (-fanAngle r m) := (rfl)

/-- The total **`SU(2)` fan holonomy** of a spherical `k`-fan `r : Fin k → Fin 3 → ℝ`. -/
noncomputable def fanHolonomy (r : Fin k → Fin 3 → ℝ) : TauCeti.SU2 :=
  (List.finRange k).foldl (fun acc m ↦ acc * fanStep r m) 1

/-- Definitional unfolding of `EuclideanGeometry.fanHolonomy`. -/
theorem fanHolonomy_def (r : Fin k → Fin 3 → ℝ) :
    fanHolonomy r = (List.finRange k).foldl (fun acc m ↦ acc * fanStep r m) 1 := (rfl)

private theorem coe_torusHom_neg_one' :
    (TauCeti.SU2.torusHom (-1) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
  rw [TauCeti.SU2.coe_torusHom]; ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem torusHom_neg_one_comm (U : TauCeti.SU2) :
    TauCeti.SU2.torusHom (-1) * U = U * TauCeti.SU2.torusHom (-1) := by
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_torusHom_neg_one', neg_mul, one_mul, mul_neg,
    mul_one]

private theorem torusHom_neg_one_mul_self' :
    TauCeti.SU2.torusHom (-1) * TauCeti.SU2.torusHom (-1) = 1 := by
  rw [← map_mul, neg_mul_neg, one_mul, map_one]

private theorem foldl_mul_hom {G H : Type*} [Monoid G] [Monoid H] (φ : G →* H)
    {α : Type*} (f : α → G) (l : List α) (init : G) :
    φ (l.foldl (fun acc x ↦ acc * f x) init) =
      l.foldl (fun acc x ↦ acc * φ (f x)) (φ init) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, ih, map_mul]

private theorem foldl_mul_left_shift {G : Type*} [Monoid G] {α : Type*} (f : α → G)
    (l : List α) (a b : G) :
    a * l.foldl (fun acc x ↦ acc * f x) b = l.foldl (fun acc x ↦ acc * f x) (a * b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, ih, mul_assoc]

private theorem foldl_mul_congr {G : Type*} [Monoid G] {α : Type*} (f g : α → G)
    (h : ∀ x, f x = g x) (l : List α) (init : G) :
    l.foldl (fun acc x ↦ acc * f x) init = l.foldl (fun acc x ↦ acc * g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x t ih => simp only [List.foldl_cons, h x, ih]

private theorem foldl_finRange_frame_transport {G : Type*} [Group G] {n : ℕ}
    (F f : Fin (n + 1) → G) (hstep : ∀ m, F m * f m = F (finRotate (n + 1) m)) :
    (List.finRange (n + 1)).foldl (fun acc m ↦ acc * f m) 1 = 1 := by
  have hprefix : ∀ j (hj : j ≤ n + 1),
      F 0 * ((List.finRange (n + 1)).take j).foldl (fun acc m ↦ acc * f m) 1 =
        F (if h : j < n + 1 then ⟨j, h⟩ else 0) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; have hj_lt : j < n + 1 := Nat.lt_of_succ_le hj
      have htake : (List.finRange (n + 1)).take (j + 1) =
          (List.finRange (n + 1)).take j ++ [⟨j, hj_lt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hj_lt)]; simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil, ← mul_assoc,
        ih (Nat.le_of_lt hj_lt), dite_eq_left hj_lt, hstep]
      by_cases hlt : j + 1 < n + 1
      · rw [dite_eq_left hlt]; congr 1; exact finRotate_of_lt (Nat.lt_of_succ_lt_succ hlt)
      · rw [dite_eq_right hlt]; have hjn : j = n := by omega
        subst hjn; congr 1; exact finRotate_last'
  have hfull := hprefix (n + 1) le_rfl
  rw [List.take_of_length_le (by simp), dite_eq_right (lt_irrefl _)] at hfull
  exact mul_left_cancel (hfull.trans (mul_one (F 0)).symm)

private theorem dot_in_fanNormal (r : Fin k → Fin 3 → ℝ) (m : Fin k) :
    fanNormal r ((finRotate k).symm m) ⬝ᵥ r m = 0 := by
  rw [dotProduct_comm, fanNormal_def, Equiv.apply_symm_apply]; exact dot_right_unitVecCrossNorm _ _

private theorem dot_out_fanNormal (r : Fin k → Fin 3 → ℝ) (m : Fin k) :
    fanNormal r m ⬝ᵥ r m = 0 := by
  rw [dotProduct_comm, fanNormal_def]; exact dot_left_unitVecCrossNorm _ _

/-- **Closed-loop `SO(3)` holonomy**: for every unit non-collinear `k`-fan `r`,
`su2ToSO3 (fanHolonomy r) = 1`. -/
theorem su2ToSO3_fanHolonomy_eq_one {r : Fin k → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hnc : ∀ m, r m ⨯₃ r (finRotate k m) ≠ 0) :
    su2ToSO3 (fanHolonomy r) = 1 := by
  cases k with
  | zero => simp [fanHolonomy_def]
  | succ n =>
    have hnorm : ∀ m : Fin (n + 1), fanNormal r m ⬝ᵥ fanNormal r m = 1 :=
      fun m ↦ dot_self_unitVecCrossNorm (hnc m)
    have hcross_norm : ∀ m : Fin (n + 1),
        (fanNormal r ((finRotate (n + 1)).symm m) ⨯₃ r m) ⬝ᵥ
          (fanNormal r ((finRotate (n + 1)).symm m) ⨯₃ r m) = 1 := fun m ↦ by
      rw [cross_dot_cross, hnorm _, hunit m, dot_in_fanNormal r m,
        dotProduct_comm (r m) (fanNormal r _), dot_in_fanNormal r m]; ring
    let F : Fin (n + 1) → Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun m ↦
      ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (r m)
          (fanNormal r ((finRotate (n + 1)).symm m) ⨯₃ r m),
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr
          ⟨hunit m, hcross_norm m, dot_cross_self _ _⟩⟩
    have hstep : ∀ m : Fin (n + 1),
        F m * su2ToSO3 (fanStep r m) = F (finRotate (n + 1) m) := fun m ↦ by
      apply Subtype.ext; simp only [F, Submonoid.coe_mul, fanStep_def, map_mul, ← Matrix.mul_assoc]
      have hdih : cos (fanDihedral r m) • fanNormal r ((finRotate (n + 1)).symm m) +
          sin (fanDihedral r m) • (r m ⨯₃ fanNormal r ((finRotate (n + 1)).symm m)) =
          fanNormal r m := by
        rw [fanDihedral_def]
        exact (eq_cos_smul_add_sin_smul_cross_of_orientedDihedralAngle (hunit m) (hnorm _)
          (hnorm m) (by rw [dotProduct_comm]; exact dot_in_fanNormal r m)
          (by rw [dotProduct_comm]; exact dot_out_fanNormal r m)).symm
      have hang : cos (-fanAngle r m) • r m + sin (-fanAngle r m) • (fanNormal r m ⨯₃ r m) =
          r (finRotate (n + 1) m) := by
        rw [fanAngle_def, fanNormal_def]
        exact (unitVecCrossNorm_rotate_formula (hunit m) (hunit _) (hnc m)).symm
      rw [ofFrame_mul_su2ToSO3_upsilonX (hnorm _) (hunit m) (dot_in_fanNormal r m)
          (fanDihedral r m), hdih,
        ofFrame_mul_su2ToSO3_upsilonZ (hnorm m) (hunit m) (dot_out_fanNormal r m) (-fanAngle r m),
        hang, Equiv.symm_apply_apply]
    rw [fanHolonomy_def, foldl_mul_hom, map_one]
    exact foldl_finRange_frame_transport F (fun m ↦ su2ToSO3 (fanStep r m)) hstep

/-- **Spinor parity quantization**: every unit non-collinear `k`-fan `r` satisfies
`fanHolonomy r = 1 ∨ fanHolonomy r = TauCeti.SU2.torusHom (-1)`. -/
theorem fanHolonomy_eq_one_or_neg_one {r : Fin k → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hnc : ∀ m, r m ⨯₃ r (finRotate k m) ≠ 0) :
    fanHolonomy r = 1 ∨ fanHolonomy r = TauCeti.SU2.torusHom (-1) :=
  (su2ToSO3_eq_one_iff _).mp (su2ToSO3_fanHolonomy_eq_one hunit hnc)

/-- **`SO(3)` rotation invariance of fan holonomy**. -/
theorem fanHolonomy_mulVec_of_mem_SO3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (r : Fin k → Fin 3 → ℝ) : fanHolonomy (fun m ↦ R.1 *ᵥ r m) = fanHolonomy r := by
  have hstep : ∀ m, fanStep (fun m ↦ R.1 *ᵥ r m) m = fanStep r m := fun m ↦ by
    simp only [fanStep_def, fanDihedral_def, fanAngle_def, fanNormal_def,
      unitVecCrossNorm_mulVec_of_mem_SO3, orientedDihedralAngle_mulVec_of_mem_SO3,
      Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp R.2.1]
  simp only [fanHolonomy_def, hstep]

/-- **Cyclic shift invariance of fan holonomy**. -/
theorem fanHolonomy_comp_finRotate {r : Fin k → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hnc : ∀ m, r m ⨯₃ r (finRotate k m) ≠ 0) :
    fanHolonomy (r ∘ finRotate k) = fanHolonomy r := by
  cases k with
  | zero => simp [fanHolonomy_def]
  | succ n =>
    have hstep : ∀ m : Fin (n + 1), fanStep (r ∘ finRotate (n + 1)) m =
        fanStep r (finRotate (n + 1) m) := fun m ↦ by
      simp only [fanStep_def, fanDihedral_def, fanAngle_def, fanNormal_def, Function.comp_apply,
        Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hmap : (List.finRange (n + 1)).map (finRotate (n + 1)) =
        (List.finRange n).map Fin.succ ++ [0] := by
      apply List.ext_getElem (by simp)
      intro i hi1 _; have hi : i < n + 1 := by simpa using hi1
      rw [List.getElem_map, List.getElem_finRange]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simpa using hlt), List.getElem_map,
          List.getElem_finRange]; exact finRotate_of_lt hlt
      · have hin : i = n := by omega
        subst hin; rw [List.getElem_append_right (by simp)]
        have hlast : finRotate (i + 1) ⟨i, hi⟩ = 0 := finRotate_last'; simpa using hlast
    set P := ((List.finRange n).map Fin.succ).foldl (fun acc m ↦ acc * fanStep r m) 1
    have h1 : fanHolonomy r = fanStep r 0 * P := by
      rw [fanHolonomy_def, List.finRange_succ, List.foldl_cons, one_mul,
        foldl_mul_left_shift, mul_one]
    have h2 : fanHolonomy (r ∘ finRotate (n + 1)) = P * fanStep r 0 := by
      have hfold : (List.finRange (n + 1)).foldl
            (fun acc m ↦ acc * fanStep (r ∘ finRotate (n + 1)) m) 1 =
          ((List.finRange (n + 1)).map (finRotate (n + 1))).foldl
            (fun acc m ↦ acc * fanStep r m) 1 := by
        rw [List.foldl_map]; exact foldl_mul_congr _ _ hstep _ _
      rw [fanHolonomy_def, hfold, hmap, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hcomm : fanHolonomy r * fanStep r 0 = fanStep r 0 * fanHolonomy r := by
      rcases fanHolonomy_eq_one_or_neg_one hunit hnc with h | h
      · rw [h, one_mul, mul_one]
      · rw [h, torusHom_neg_one_comm]
    apply mul_left_cancel (a := fanStep r 0); rw [h2, ← mul_assoc, ← h1, hcomm]

private theorem continuousAt_cross_vec {X : Type*} [TopologicalSpace X] {x : X}
    {f g : X → Fin 3 → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t ↦ f t ⨯₃ g t) x := by
  refine continuousAt_pi.mpr fun i ↦ ?_
  have hf' : ∀ j : Fin 3, ContinuousAt (fun t ↦ f t j) x :=
    fun j ↦ (continuous_apply j).continuousAt.comp hf
  have hg' : ∀ j : Fin 3, ContinuousAt (fun t ↦ g t j) x :=
    fun j ↦ (continuous_apply j).continuousAt.comp hg
  fin_cases i <;> exact ((hf' _).mul (hg' _)).sub ((hf' _).mul (hg' _))

private theorem continuousAt_dot_vec {X : Type*} [TopologicalSpace X] {x : X}
    {f g : X → Fin 3 → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t ↦ f t ⬝ᵥ g t) x := by
  simp only [dotProduct, Fin.sum_univ_three]
  have hf' : ∀ j : Fin 3, ContinuousAt (fun t ↦ f t j) x :=
    fun j ↦ (continuous_apply j).continuousAt.comp hf
  have hg' : ∀ j : Fin 3, ContinuousAt (fun t ↦ g t j) x :=
    fun j ↦ (continuous_apply j).continuousAt.comp hg
  exact (((hf' 0).mul (hg' 0)).add ((hf' 1).mul (hg' 1))).add ((hf' 2).mul (hg' 2))

/-- **Continuity of spherical fan holonomy** on non-collinear, non-folding unit `k`-fans. -/
theorem fanHolonomy_continuousOn :
    ContinuousOn (fanHolonomy (k := k))
      {r | ∀ m, r m ⬝ᵥ r m = 1 ∧ r m ⨯₃ r (finRotate k m) ≠ 0 ∧
        fanNormal r ((finRotate k).symm m) ≠ -fanNormal r m} := by
  intro r hr
  have hcont_normal : ∀ m : Fin k, ContinuousAt (fun s ↦ fanNormal s m) r := fun m ↦ by
    have hc := continuousAt_cross_vec (continuous_apply (finRotate k m)).continuousAt
      (continuous_apply m).continuousAt (x := r)
    have hpos := dot_self_pos_of_ne_zero (cross_ne_zero_swap (hr m).2.1)
    exact ((Real.continuous_sqrt.continuousAt.comp (continuousAt_dot_vec hc hc)).inv₀
      (Real.sqrt_pos.mpr hpos).ne').smul hc
  have hcont_step : ∀ m : Fin k, ContinuousAt (fun s ↦ fanStep s m) r := fun m ↦ by
    have hslit := mem_slitPlane_of_ne_neg (hr m).1
      (dot_self_unitVecCrossNorm (hr ((finRotate k).symm m)).2.1)
      (dot_self_unitVecCrossNorm (hr m).2.1)
      (by rw [dotProduct_comm]; exact dot_in_fanNormal r m)
      (by rw [dotProduct_comm]; exact dot_out_fanNormal r m) (hr m).2.2
    have hre := continuousAt_dot_vec (hcont_normal ((finRotate k).symm m)) (hcont_normal m)
    have him := continuousAt_dot_vec
      (continuousAt_cross_vec (continuous_apply m).continuousAt
        (hcont_normal ((finRotate k).symm m))) (hcont_normal m)
    let zfun : (Fin k → Fin 3 → ℝ) → ℂ := fun s ↦
      ⟨fanNormal s ((finRotate k).symm m) ⬝ᵥ fanNormal s m,
        (s m ⨯₃ fanNormal s ((finRotate k).symm m)) ⬝ᵥ fanNormal s m⟩
    have hz : ContinuousAt zfun r :=
      ((Complex.continuous_ofReal.continuousAt.comp hre).add
        ((Complex.continuous_ofReal.continuousAt.comp him).mul
          (continuousAt_const (y := Complex.I)))).congr
        (Filter.Eventually.of_forall fun s ↦ by apply Complex.ext <;> simp [zfun])
    have hdih : ContinuousAt (fun s ↦ fanDihedral s m) r :=
      ContinuousAt.comp (f := zfun) (g := Complex.arg) (Complex.continuousAt_arg hslit) hz
    have hang : ContinuousAt (fun s ↦ fanAngle s m) r :=
      Real.continuous_arccos.continuousAt.comp
        (continuousAt_dot_vec (continuous_apply m).continuousAt
          (continuous_apply (finRotate k m)).continuousAt)
    exact (continuous_upsilonX.continuousAt.comp hdih).mul
      (continuous_upsilonZ.continuousAt.comp hang.neg)
  have hfold : ∀ (l : List (Fin k)),
      ContinuousAt (fun s ↦ l.foldl (fun acc m ↦ acc * fanStep s m) 1) r := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => exact continuousAt_const
    | append_singleton l m ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]; exact ih.mul (hcont_step m)
  exact (hfold (List.finRange k)).continuousWithinAt

/-- **Homotopy invariance of fan holonomy**: a continuous path in the space of non-collinear,
non-folding unit `k`-fans preserves `fanHolonomy`. -/
theorem fanHolonomy_eq_of_homotopy {H : ℝ → Fin k → Fin 3 → ℝ}
    (hcont : ContinuousOn H (Set.Icc 0 1))
    (hvalid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m,
      H t m ⬝ᵥ H t m = 1 ∧ H t m ⨯₃ H t (finRotate k m) ≠ 0 ∧
        fanNormal (H t) ((finRotate k).symm m) ≠ -fanNormal (H t) m) :
    fanHolonomy (H 1) = fanHolonomy (H 0) := by
  let g : ℝ → ℝ := fun t ↦ ((fanHolonomy (H t) : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re
  have hproj : Continuous fun U : TauCeti.SU2 ↦ ((U : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    Complex.continuous_re.comp ((continuous_apply (0 : Fin 2)).comp
      ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val))
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    hproj.comp_continuousOn (fanHolonomy_continuousOn.comp hcont fun t ht ↦ hvalid t ht)
  have hg_val : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = 1 ∨ g t = -1 := fun t ht ↦ by
    rcases fanHolonomy_eq_one_or_neg_one (fun m ↦ (hvalid t ht m).1)
        (fun m ↦ (hvalid t ht m).2.1) with h | h <;> simp [g, h]
  have h0m : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hno0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht h0 ↦ by
    rcases hg_val t ht with h | h <;> linarith
  have hgeq : g 1 = g 0 := by
    rcases hg_val 0 h0m with h0 | h0 <;> rcases hg_val 1 h1m with h1 | h1
    · rw [h0, h1]
    · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hg_cont
        (show (0 : ℝ) ∈ Set.Icc (g 1) (g 0) by rw [h0, h1]; norm_num)
      exact absurd hgt (hno0 t ht)
    · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont
        (show (0 : ℝ) ∈ Set.Icc (g 0) (g 1) by rw [h0, h1]; norm_num)
      exact absurd hgt (hno0 t ht)
    · rw [h0, h1]
  rcases fanHolonomy_eq_one_or_neg_one (fun m ↦ (hvalid 0 h0m m).1)
      (fun m ↦ (hvalid 0 h0m m).2.1) with h0 | h0 <;>
    rcases fanHolonomy_eq_one_or_neg_one (fun m ↦ (hvalid 1 h1m m).1)
      (fun m ↦ (hvalid 1 h1m m).2.1) with h1 | h1
  · rw [h0, h1]
  · simp [g, h0, h1] at hgeq; norm_num at hgeq
  · simp [g, h0, h1] at hgeq; norm_num at hgeq
  · rw [h0, h1]

private theorem arccos_dot_bounds {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⨯₃ v ≠ 0) :
    0 < arccos (u ⬝ᵥ v) ∧ arccos (u ⬝ᵥ v) < π := by
  have hcs : (v ⨯₃ u) ⬝ᵥ (v ⨯₃ u) = 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [cross_dot_cross, hu, hv, dotProduct_comm v u]; ring
  have hpos : 0 < 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [← hcs]; exact dot_self_pos_of_ne_zero (cross_ne_zero_swap huv)
  exact ⟨arccos_pos.mpr (by nlinarith [sq_nonneg (u ⬝ᵥ v - 1)]),
    arccos_lt_pi.mpr (by nlinarith [sq_nonneg (u ⬝ᵥ v + 1)])⟩

private theorem arccos_add_of_pos_comb {u v w : Fin 3 → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hw : w = a • u + b • v)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (hw_unit : w ⬝ᵥ w = 1) (huv : u ⨯₃ v ≠ 0) :
    unitVecCrossNorm u w = unitVecCrossNorm u v ∧
      unitVecCrossNorm w v = unitVecCrossNorm u v ∧
      arccos (u ⬝ᵥ w) + arccos (w ⬝ᵥ v) = arccos (u ⬝ᵥ v) := by
  have hscale : ∀ c : ℝ, 0 < c →
      (√((c • (v ⨯₃ u)) ⬝ᵥ (c • (v ⨯₃ u))))⁻¹ • (c • (v ⨯₃ u)) = unitVecCrossNorm u v :=
    fun c hc ↦ by
      rw [unitVecCrossNorm_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_inv, smul_smul,
        mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  have hwu : w ⨯₃ u = b • (v ⨯₃ u) := by
    rw [hw, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, cross_self, smul_zero, zero_add]
  have hvw : v ⨯₃ w = a • (v ⨯₃ u) := by
    rw [hw, map_add, map_smul, map_smul, cross_self, smul_zero, add_zero]
  refine ⟨by rw [unitVecCrossNorm_def, hwu]; exact hscale b hb,
    by rw [unitVecCrossNorm_def, hvw]; exact hscale a ha, ?_⟩
  set d := u ⬝ᵥ v
  have hnorm : a ^ 2 + b ^ 2 + 2 * a * b * d = 1 := by
    have h1 := hw_unit
    simp only [hw, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hu, hv, dotProduct_comm v u] at h1; linarith
  have huw : u ⬝ᵥ w = a + b * d := by
    simp only [hw, dotProduct_add, dotProduct_smul, smul_eq_mul, hu]; ring
  have hwv : w ⬝ᵥ v = a * d + b := by
    simp only [hw, add_dotProduct, smul_dotProduct, smul_eq_mul, hv]; ring
  have h1d : 0 < 1 - d ^ 2 := by
    have hcs : (v ⨯₃ u) ⬝ᵥ (v ⨯₃ u) = 1 - d ^ 2 := by
      rw [cross_dot_cross, hu, hv, dotProduct_comm v u]; ring
    rw [← hcs]; exact dot_self_pos_of_ne_zero (cross_ne_zero_swap huv)
  have huw_sq : 1 - (u ⬝ᵥ w) ^ 2 = b ^ 2 * (1 - d ^ 2) := by rw [huw]; nlinarith [hnorm]
  have hwv_sq : 1 - (w ⬝ᵥ v) ^ 2 = a ^ 2 * (1 - d ^ 2) := by rw [hwv]; nlinarith [hnorm]
  have hsin1 : sin (arccos (u ⬝ᵥ w)) = b * √(1 - d ^ 2) := by
    rw [sin_arccos, huw_sq, Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb.le]
  have hsin2 : sin (arccos (w ⬝ᵥ v)) = a * √(1 - d ^ 2) := by
    rw [sin_arccos, hwv_sq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  have hcos1 : cos (arccos (u ⬝ᵥ w)) = a + b * d := by
    have h0 : 0 ≤ 1 - (u ⬝ᵥ w) ^ 2 := by rw [huw_sq]; positivity
    rw [cos_arccos (by nlinarith [sq_nonneg (u ⬝ᵥ w + 1)]) (by nlinarith [sq_nonneg (u ⬝ᵥ w - 1)]),
      huw]
  have hcos2 : cos (arccos (w ⬝ᵥ v)) = a * d + b := by
    have h0 : 0 ≤ 1 - (w ⬝ᵥ v) ^ 2 := by rw [hwv_sq]; positivity
    rw [cos_arccos (by nlinarith [sq_nonneg (w ⬝ᵥ v + 1)]) (by nlinarith [sq_nonneg (w ⬝ᵥ v - 1)]),
      hwv]
  have hcos_sum : cos (arccos (u ⬝ᵥ w) + arccos (w ⬝ᵥ v)) = d := by
    rw [cos_add, hcos1, hcos2, hsin1, hsin2]
    have hsq : √(1 - d ^ 2) * √(1 - d ^ 2) = 1 - d ^ 2 := Real.mul_self_sqrt h1d.le
    calc (a + b * d) * (a * d + b) - b * √(1 - d ^ 2) * (a * √(1 - d ^ 2))
        = (a ^ 2 + b ^ 2) * d + a * b * (1 + d ^ 2) - a * b * (√(1 - d ^ 2) * √(1 - d ^ 2)) := by
          ring
      _ = (a ^ 2 + b ^ 2 + 2 * a * b * d) * d := by rw [hsq]; ring
      _ = d := by rw [hnorm, one_mul]
  have hsin_sum : 0 < sin (arccos (u ⬝ᵥ w) + arccos (w ⬝ᵥ v)) := by
    rw [sin_add, hsin1, hsin2, hcos1, hcos2]
    have hval : b * √(1 - d ^ 2) * (a * d + b) + (a + b * d) * (a * √(1 - d ^ 2)) =
        √(1 - d ^ 2) * (a ^ 2 + b ^ 2 + 2 * a * b * d) := by ring
    rw [hval, hnorm, mul_one]; exact Real.sqrt_pos.mpr h1d
  have hsum_le : arccos (u ⬝ᵥ w) + arccos (w ⬝ᵥ v) ≤ π := by
    by_contra hgt; push Not at hgt
    have hle2 : arccos (u ⬝ᵥ w) + arccos (w ⬝ᵥ v) ≤ 2 * π := by
      linarith [arccos_le_pi (u ⬝ᵥ w), arccos_le_pi (w ⬝ᵥ v)]
    have h := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ 2 * π - (arccos (u ⬝ᵥ w) +
      arccos (w ⬝ᵥ v)) by linarith) (by linarith)
    rw [sin_two_pi_sub] at h; linarith
  rw [← hcos_sum, arccos_cos (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) hsum_le]

/-- **Subdivision invariance of fan holonomy**: inserting a unit ray
`w = a • r (Fin.last n) + b • r 0` (`0 < a`, `0 < b`) leaves `fanHolonomy` unchanged. -/
theorem fanHolonomy_snoc_eq {n : ℕ} {r : Fin (n + 1) → Fin 3 → ℝ} {w : Fin 3 → ℝ}
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hw : w = a • r (Fin.last n) + b • r 0)
    (hw_unit : w ⬝ᵥ w = 1) (hunit : ∀ m, r m ⬝ᵥ r m = 1)
    (hnc : ∀ m, r m ⨯₃ r (finRotate (n + 1) m) ≠ 0) :
    fanHolonomy (Fin.snoc r w) = fanHolonomy r := by
  cases n with
  | zero => exfalso; have h0 := hnc 0; simp at h0
  | succ m =>
    set r' : Fin (m + 3) → Fin 3 → ℝ := Fin.snoc r w
    set u := r (Fin.last (m + 1)); set v := r 0
    have huv_ne : u ⨯₃ v ≠ 0 := by simpa [u, v, finRotate_last] using hnc (Fin.last (m + 1))
    obtain ⟨hnorm_wu, hnorm_wv, hangle_add⟩ :=
      arccos_add_of_pos_comb ha hb hw (hunit _) (hunit 0) hw_unit huv_ne
    have hr'_cast : ∀ i : Fin (m + 2), r' i.castSucc = r i := fun i ↦ by simp [r']
    have hr'_last : r' (Fin.last (m + 2)) = w := by simp [r']
    have hr'_0 : r' 0 = v := hr'_cast 0
    have hnormal_last : fanNormal r' (Fin.last (m + 2)) = fanNormal r (Fin.last (m + 1)) := by
      simp only [fanNormal_def, finRotate_last, hr'_last, hr'_0]; exact hnorm_wv
    have hnormal_penult : fanNormal r' (Fin.last (m + 1)).castSucc =
        fanNormal r (Fin.last (m + 1)) := by
      have hrot : finRotate (m + 3) (Fin.last (m + 1)).castSucc = Fin.last (m + 2) :=
        finRotate_of_lt (by simp)
      simp only [fanNormal_def, hrot, hr'_cast, hr'_last, finRotate_last]; exact hnorm_wu
    have hrot_lt : ∀ i : Fin (m + 1),
        finRotate (m + 3) i.castSucc.castSucc = (finRotate (m + 2) i.castSucc).castSucc :=
      fun i ↦ by
        have h1 : finRotate (m + 3) i.castSucc.castSucc = ⟨i.1 + 1, by omega⟩ :=
          finRotate_of_lt (n := m + 2) (k := i.1) (by omega)
        have h2 : finRotate (m + 2) i.castSucc = ⟨i.1 + 1, by omega⟩ :=
          finRotate_of_lt (n := m + 1) (k := i.1) (by omega)
        rw [h1, h2]; rfl
    have hnormal_lt : ∀ i : Fin (m + 1),
        fanNormal r' i.castSucc.castSucc = fanNormal r i.castSucc := fun i ↦ by
      simp only [fanNormal_def, hrot_lt i, hr'_cast]
    have hstep_lt : ∀ i : Fin (m + 1),
        fanStep r' i.castSucc.castSucc = fanStep r i.castSucc := fun i ↦ by
      have hsymm_norm : fanNormal r' ((finRotate (m + 3)).symm i.castSucc.castSucc) =
          fanNormal r ((finRotate (m + 2)).symm i.castSucc) := by
        by_cases hi : i = 0
        · subst hi
          change fanNormal r' ((finRotate (m + 3)).symm 0) =
            fanNormal r ((finRotate (m + 2)).symm 0)
          rw [(Equiv.symm_apply_eq _).mpr finRotate_last.symm,
            (Equiv.symm_apply_eq _).mpr finRotate_last.symm, hnormal_last]
        · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h ↦ hi (Fin.ext h))
          let j : Fin (m + 1) := ⟨i.1 - 1, by omega⟩
          have hs1 : (finRotate (m + 3)).symm i.castSucc.castSucc = j.castSucc.castSucc :=
            (Equiv.symm_apply_eq _).mpr ((finRotate_of_lt (n := m + 2) (k := j.1)
              (by omega)).trans (Fin.ext (by simp [j]; omega))).symm
          have hs2 : (finRotate (m + 2)).symm i.castSucc = j.castSucc :=
            (Equiv.symm_apply_eq _).mpr ((finRotate_of_lt (n := m + 1) (k := j.1)
              (by omega)).trans (Fin.ext (by simp [j]; omega))).symm
          rw [hs1, hs2, hnormal_lt]
      simp only [fanStep_def, fanDihedral_def, fanAngle_def, hrot_lt i, hr'_cast, hnormal_lt,
        hsymm_norm]
    have hstep_tail : fanStep r' (Fin.last (m + 1)).castSucc * fanStep r' (Fin.last (m + 2)) =
        fanStep r (Fin.last (m + 1)) := by
      have hs1 : (finRotate (m + 3)).symm (Fin.last (m + 1)).castSucc =
          (Fin.last m).castSucc.castSucc :=
        (Equiv.symm_apply_eq _).mpr (finRotate_of_lt (n := m + 2) (k := m) (by omega)).symm
      have hs2 : (finRotate (m + 2)).symm (Fin.last (m + 1)) = (Fin.last m).castSucc :=
        (Equiv.symm_apply_eq _).mpr (finRotate_of_lt (n := m + 1) (k := m) (by omega)).symm
      have hsl : (finRotate (m + 3)).symm (Fin.last (m + 2)) = (Fin.last (m + 1)).castSucc :=
        (Equiv.symm_apply_eq _).mpr (finRotate_of_lt (n := m + 2) (k := m + 1) (by omega)).symm
      have hrot : finRotate (m + 3) (Fin.last (m + 1)).castSucc = Fin.last (m + 2) :=
        finRotate_of_lt (by omega)
      have hnorm_u : fanNormal r (Fin.last (m + 1)) ⬝ᵥ fanNormal r (Fin.last (m + 1)) = 1 :=
        dot_self_unitVecCrossNorm (by simpa [finRotate_last] using huv_ne)
      simp only [fanStep_def, fanDihedral_def, fanAngle_def, hs1, hs2, hsl, hrot, finRotate_last,
        hr'_cast, hr'_last, hr'_0, hnormal_lt, hnormal_penult, hnormal_last,
        orientedDihedralAngle_self hnorm_u, upsilonX_zero, one_mul, mul_assoc, ← upsilonZ_add,
        ← neg_add]
      change upsilonX _ * upsilonZ (-(arccos (u ⬝ᵥ w) + arccos (w ⬝ᵥ v))) =
        upsilonX _ * upsilonZ (-(arccos (u ⬝ᵥ v)))
      rw [hangle_add]
    have hfr1 : List.finRange (m + 2) =
        (List.finRange (m + 1)).map Fin.castSucc ++ [Fin.last (m + 1)] := List.finRange_succ_last
    have hfr2 : List.finRange (m + 3) =
        (List.finRange (m + 1)).map (fun i : Fin (m + 1) ↦ i.castSucc.castSucc) ++
          [(Fin.last (m + 1)).castSucc, Fin.last (m + 2)] := by
      rw [List.finRange_succ_last, List.finRange_succ_last, List.map_append, List.map_map,
        List.append_assoc]; rfl
    rw [fanHolonomy_def, fanHolonomy_def, hfr2, hfr1, List.foldl_append, List.foldl_append,
      List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_cons, List.foldl_nil,
      List.foldl_map, List.foldl_map, mul_assoc, hstep_tail,
      foldl_mul_congr _ _ hstep_lt _ _]

/-- **Planar fan holonomy formula**: if all face normals agree (`∀ m, fanNormal r m = n₀`), then
`fanHolonomy r = upsilonZ (-∑ m, fanAngle r m)`. -/
theorem fanHolonomy_planar_eq_upsilonZ {r : Fin k → Fin 3 → ℝ} {n₀ : Fin 3 → ℝ}
    (hnc : ∀ m, r m ⨯₃ r (finRotate k m) ≠ 0) (hflat : ∀ m, fanNormal r m = n₀) :
    fanHolonomy r = upsilonZ (-(∑ m : Fin k, fanAngle r m)) := by
  have hstep : ∀ m : Fin k, fanStep r m = upsilonZ (-fanAngle r m) := fun m ↦ by
    have hn0 : n₀ ⬝ᵥ n₀ = 1 := by rw [← hflat m]; exact dot_self_unitVecCrossNorm (hnc m)
    rw [fanStep_def, fanDihedral_def, hflat, hflat, orientedDihedralAngle_self hn0,
      upsilonX_zero, one_mul]
  have hfold : ∀ (l : List (Fin k)),
      l.foldl (fun acc m ↦ acc * upsilonZ (-fanAngle r m)) 1 =
        upsilonZ (-(l.map (fanAngle r)).sum) := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l m ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.map_append,
        List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        ih, ← upsilonZ_add, neg_add]
  have heq : (List.finRange k).foldl (fun acc m ↦ acc * fanStep r m) 1 =
      (List.finRange k).foldl (fun acc m ↦ acc * upsilonZ (-fanAngle r m)) 1 :=
    foldl_mul_congr _ _ hstep _ _
  rw [fanHolonomy_def, heq, hfold, ← Fin.sum_univ_def]

/-- **Planar winding-1 polygon holonomy**: any planar unit non-collinear `k`-fan with constant
face normal and total turning angle `2 * π` has `fanHolonomy r = -1`. -/
theorem fanHolonomy_planar_winding_one {r : Fin k → Fin 3 → ℝ} {n₀ : Fin 3 → ℝ}
    (hnc : ∀ m, r m ⨯₃ r (finRotate k m) ≠ 0) (hflat : ∀ m, fanNormal r m = n₀)
    (hsum : ∑ m : Fin k, fanAngle r m = 2 * π) :
    fanHolonomy r = TauCeti.SU2.torusHom (-1) := by
  rw [fanHolonomy_planar_eq_upsilonZ hnc hflat, hsum, upsilonZ_neg, upsilonZ_two_pi]
  exact inv_eq_of_mul_eq_one_left torusHom_neg_one_mul_self'

/-! ### 3. Octant witness, universal `k = 3` theorem, and `k = 4` bow-tie witness -/

/-- The standard positive octant `3`-fan `(e₀, e₁, e₂)` on `S²`. -/
def octantFan : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- Definitional unfolding of `EuclideanGeometry.octantFan`. -/
theorem octantFan_def : octantFan = ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] := (rfl)

private theorem upsilonZ_pi_entries :
    (upsilonZ π : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.I ∧
      (upsilonZ π : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -Complex.I ∧
      (upsilonZ (-π) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = -Complex.I ∧
      (upsilonZ (-π) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = Complex.I := by
  have h1 : Complex.exp (Complex.I * (π : ℂ) / 2) = Complex.I := by
    rw [show Complex.I * (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_pi_div_two, sin_pi_div_two]; simp
  have h2 : Complex.exp (-Complex.I * (π : ℂ) / 2) = -Complex.I := by
    rw [show -Complex.I * (π : ℂ) / 2 = ((-(π / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
      cos_pi_div_two, sin_pi_div_two]; simp
  refine ⟨by rw [upsilonZ_apply_zero_zero, h1], by rw [upsilonZ_apply_one_one, h2], ?_, ?_⟩
  · rw [upsilonZ_apply_zero_zero, Complex.ofReal_neg, mul_neg, ← neg_mul]; exact h2
  · rw [upsilonZ_apply_one_one, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]; exact h1

private theorem upsilonZ_pi_conj_upsilonX (θ : ℝ) :
    upsilonZ π * upsilonX θ * (upsilonZ π)⁻¹ = upsilonX (-θ) := by
  obtain ⟨h1, h2, h3, h4⟩ := upsilonZ_pi_entries
  rw [← upsilonZ_neg]; apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Submonoid.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, upsilonZ_apply_zero_one, upsilonZ_apply_one_zero, h1, h2, h3, h4,
      upsilonX_apply_zero_zero, upsilonX_apply_zero_one, upsilonX_apply_one_zero,
      upsilonX_apply_one_one, neg_div, cos_neg, sin_neg, Complex.ofReal_neg,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring_nf <;> simp

private theorem octantStep_cube_eq_neg_one :
    (upsilonX (π / 2) * upsilonZ (-(π / 2))) * (upsilonX (π / 2) * upsilonZ (-(π / 2))) *
      (upsilonX (π / 2) * upsilonZ (-(π / 2))) = TauCeti.SU2.torusHom (-1) := by
  apply Subtype.ext; rw [coe_torusHom_neg_one']
  have hexp_neg : Complex.exp (Complex.I * ((-(π / 2) : ℝ) : ℂ) / 2) =
      ((√2 / 2 : ℝ) : ℂ) - ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * ((-(π / 2) : ℝ) : ℂ) / 2 = ((-(π / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four]; push_cast; ring
  have hexp_pos : Complex.exp (-Complex.I * ((-(π / 2) : ℝ) : ℂ) / 2) =
      ((√2 / 2 : ℝ) : ℂ) + ((√2 / 2 : ℝ) : ℂ) * Complex.I := by
    rw [show -Complex.I * ((-(π / 2) : ℝ) : ℂ) / 2 = (((π / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      cos_pi_div_four, sin_pi_div_four]
  have hpi4 : (π / 2) / 2 = π / 4 := by ring
  have hr2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, upsilonX_apply_zero_zero, upsilonX_apply_zero_one, upsilonX_apply_one_zero,
      upsilonX_apply_one_one, upsilonZ_apply_zero_zero, upsilonZ_apply_zero_one,
      upsilonZ_apply_one_zero, upsilonZ_apply_one_one, hpi4, cos_pi_div_four, sin_pi_div_four,
      hexp_neg, hexp_pos, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, neg_zero] <;>
    apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im, zero_mul, mul_zero, add_zero, zero_add, sub_zero] <;>
    nlinarith [hr2]

private theorem fanHolonomy_octantSign {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    fanHolonomy ![![1, 0, 0], ![0, 1, 0], ![0, 0, σ]] = TauCeti.SU2.torusHom (-1) := by
  set r : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, σ]]
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hn0 : fanNormal r 0 = ![0, 0, -1] := by
    ext i; fin_cases i <;> simp [r, fanNormal_def, unitVecCrossNorm_def, cross_apply, dotProduct,
      Fin.sum_univ_three]
  have hn1 : fanNormal r 1 = ![-σ, 0, 0] := by
    ext i; fin_cases i <;> simp [r, fanNormal_def, unitVecCrossNorm_def, cross_apply, dotProduct,
      Fin.sum_univ_three, ← sq, hσ_sq]
  have hn2 : fanNormal r 2 = ![0, -σ, 0] := by
    ext i; fin_cases i <;> simp [r, fanNormal_def, unitVecCrossNorm_def, cross_apply, dotProduct,
      Fin.sum_univ_three, ← sq, hσ_sq]
  have ha : ∀ m : Fin 3, fanAngle r m = π / 2 := fun m ↦ by
    fin_cases m <;> simp [r, fanAngle_def, dotProduct, Fin.sum_univ_three, arccos_zero]
  have harg : Complex.arg ⟨0, σ⟩ = σ * (π / 2) := by
    rcases hσ with rfl | rfl
    · rw [one_mul, show (⟨0, 1⟩ : ℂ) = Complex.I by apply Complex.ext <;> simp, Complex.arg_I]
    · rw [neg_one_mul, show (⟨0, -1⟩ : ℂ) = -Complex.I by apply Complex.ext <;> simp,
        Complex.arg_neg_I]
  have hd : ∀ m : Fin 3, fanDihedral r m = σ * (π / 2) := fun m ↦ by
    fin_cases m
    · change orientedDihedralAngle (r 0) (fanNormal r 2) (fanNormal r 0) = _
      rw [hn2, hn0, orientedDihedralAngle_def, ← harg]; congr 1
      apply Complex.ext <;> simp [r, cross_apply, dotProduct, Fin.sum_univ_three]
    · change orientedDihedralAngle (r 1) (fanNormal r 0) (fanNormal r 1) = _
      rw [hn0, hn1, orientedDihedralAngle_def, ← harg]; congr 1
      apply Complex.ext <;> simp [r, cross_apply, dotProduct, Fin.sum_univ_three]
    · change orientedDihedralAngle (r 2) (fanNormal r 1) (fanNormal r 2) = _
      rw [hn1, hn2, orientedDihedralAngle_def, ← harg]; congr 1
      apply Complex.ext <;> simp [r, cross_apply, dotProduct, Fin.sum_univ_three, ← sq, hσ_sq]
  rw [fanHolonomy_def, show List.finRange 3 = [0, 1, 2] by rfl]
  simp only [List.foldl_cons, List.foldl_nil, one_mul, fanStep_def, hd, ha]
  rcases hσ with rfl | rfl
  · simpa using octantStep_cube_eq_neg_one
  · have hconj_step : upsilonX (-(π / 2)) * upsilonZ (-(π / 2)) =
        upsilonZ π * (upsilonX (π / 2) * upsilonZ (-(π / 2))) * (upsilonZ π)⁻¹ := by
      rw [← upsilonZ_pi_conj_upsilonX]
      have hcomm : (upsilonZ π)⁻¹ * upsilonZ (-(π / 2)) = upsilonZ (-(π / 2)) * (upsilonZ π)⁻¹ := by
        rw [← upsilonZ_neg, ← upsilonZ_add, ← upsilonZ_add, add_comm]
      rw [mul_assoc, hcomm, ← mul_assoc, ← mul_assoc]
    simp only [neg_one_mul, hconj_step]
    have hsimp : ∀ g a : TauCeti.SU2,
        (g * a * g⁻¹) * (g * a * g⁻¹) * (g * a * g⁻¹) = g * (a * a * a) * g⁻¹ := fun g a ↦ by group
    rw [hsimp, octantStep_cube_eq_neg_one, ← torusHom_neg_one_comm, mul_assoc, mul_inv_cancel,
      mul_one]

/-- **Positive witness**: the standard octant `3`-fan has `fanHolonomy octantFan = -1`. -/
theorem fanHolonomy_octantFan : fanHolonomy octantFan = TauCeti.SU2.torusHom (-1) :=
  fanHolonomy_octantSign (Or.inl rfl)

private theorem noncollinear_nonfolding_of_tripleProd_ne_zero {r : Fin 3 → Fin 3 → ℝ}
    (htp : r 0 ⬝ᵥ (r 1 ⨯₃ r 2) ≠ 0) :
    (∀ m, r m ⨯₃ r (finRotate 3 m) ≠ 0) ∧
      (∀ m, fanNormal r ((finRotate 3).symm m) ≠ -fanNormal r m) := by
  have hnc : ∀ m : Fin 3, r m ⨯₃ r (finRotate 3 m) ≠ 0 := fun m h ↦ htp <| by
    fin_cases m
    · change r 0 ⨯₃ r 1 = 0 at h
      rw [triple_product_permutation, triple_product_permutation, h, dotProduct_zero]
    · change r 1 ⨯₃ r 2 = 0 at h; rw [h, dotProduct_zero]
    · change r 2 ⨯₃ r 0 = 0 at h; rw [triple_product_permutation, h, dotProduct_zero]
  refine ⟨hnc, fun m hfold ↦ htp ?_⟩
  have hdot_zero : ∀ i : Fin 3, fanNormal r m ⬝ᵥ r i = 0 := by
    have h1 : fanNormal r m ⬝ᵥ r m = 0 := dot_out_fanNormal r m
    have h2 : fanNormal r m ⬝ᵥ r (finRotate 3 m) = 0 := by
      rw [dotProduct_comm, fanNormal_def]; exact dot_right_unitVecCrossNorm _ _
    have h3 : fanNormal r m ⬝ᵥ r ((finRotate 3).symm m) = 0 := by
      have h' := dot_out_fanNormal r ((finRotate 3).symm m)
      rw [hfold, neg_dotProduct, neg_eq_zero] at h'; exact h'
    intro i; fin_cases m <;> fin_cases i <;> first | exact h1 | exact h2 | exact h3
  have hnorm : fanNormal r m ⬝ᵥ fanNormal r m = 1 := dot_self_unitVecCrossNorm (hnc m)
  rw [triple_product_eq_det]; by_contra hne
  have hmul : Matrix.of ![r 0, r 1, r 2] *ᵥ fanNormal r m = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, Matrix.of_apply, dotProduct_comm, hdot_zero]
  have h0 : fanNormal r m = 0 := Matrix.eq_zero_of_mulVec_eq_zero hne hmul
  rw [h0, dotProduct_zero] at hnorm; norm_num at hnorm

/-- **Universal `k = 3` spherical holonomy (non-coplanar case)**: every non-coplanar unit
`3`-fan on `S²` has `fanHolonomy r = -1`. -/
theorem fanHolonomy_fin3_eq_neg_one_of_tripleProd_ne_zero {r : Fin 3 → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (htp : r 0 ⬝ᵥ (r 1 ⨯₃ r 2) ≠ 0) :
    fanHolonomy r = TauCeti.SU2.torusHom (-1) := by
  have h01 : r 0 ⨯₃ r 1 ≠ 0 := (noncollinear_nonfolding_of_tripleProd_ne_zero htp).1 0
  set d := r 0 ⬝ᵥ r 1
  have hcross_sq : (r 0 ⨯₃ r 1) ⬝ᵥ (r 0 ⨯₃ r 1) = 1 - d ^ 2 := by
    rw [cross_dot_cross, hunit 0, hunit 1, dotProduct_comm (r 1) (r 0)]; ring
  have hpos : 0 < 1 - d ^ 2 := by rw [← hcross_sq]; exact dot_self_pos_of_ne_zero h01
  set s := √(1 - d ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hds : d ^ 2 + s ^ 2 = 1 := by linarith [Real.sq_sqrt hpos.le]
  let u1 : Fin 3 → ℝ := s⁻¹ • (r 1 - d • r 0)
  have hu1_norm : u1 ⬝ᵥ u1 = 1 := by
    simp only [u1, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
      smul_eq_mul, hunit 0, hunit 1, dotProduct_comm (r 1) (r 0)]
    have hs_ne : s ≠ 0 := hs_pos.ne'; field_simp; nlinarith [hds]
  have h0u1 : r 0 ⬝ᵥ u1 = 0 := by
    simp only [u1, dotProduct_smul, dotProduct_sub, smul_eq_mul, hunit 0, d]; ring
  let F : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (r 0) u1,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨hunit 0, hu1_norm, h0u1⟩⟩
  let r' : Fin 3 → Fin 3 → ℝ := fun m ↦ (F⁻¹).1 *ᵥ r m
  have hr'unit : ∀ m, r' m ⬝ᵥ r' m = 1 := fun m ↦ by
    rw [Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp F⁻¹.2.1]; exact hunit m
  have hFT : F⁻¹.1 * F.1 = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp F.2.1
  have hr'0 : r' 0 = ![1, 0, 0] := by
    have hc0 : r 0 = F.1 *ᵥ ![1, 0, 0] := by
      rw [show (![1, 0, 0] : Fin 3 → ℝ) = Pi.single 0 1 by ext i; fin_cases i <;> simp,
        Matrix.mulVec_single_one]
      exact (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero _ _).symm
    change F⁻¹.1 *ᵥ r 0 = _; rw [hc0, Matrix.mulVec_mulVec, hFT, Matrix.one_mulVec]
  have hr'1 : r' 1 = ![d, s, 0] := by
    have hc : r 1 = F.1 *ᵥ ![d, s, 0] := by
      have hr1_exp : r 1 = d • r 0 + s • u1 := by
        simp only [u1, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; abel
      rw [hr1_exp]; ext i; simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]; ring
    change F⁻¹.1 *ᵥ r 1 = _; rw [hc, Matrix.mulVec_mulVec, hFT, Matrix.one_mulVec]
  have htp' : r' 0 ⬝ᵥ (r' 1 ⨯₃ r' 2) ≠ 0 := by
    change (F⁻¹.1 *ᵥ r 0) ⬝ᵥ ((F⁻¹.1 *ᵥ r 1) ⨯₃ (F⁻¹.1 *ᵥ r 2)) ≠ 0
    rw [Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup F⁻¹.2,
      Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp F⁻¹.2.1]; exact htp
  have hz_ne : r' 2 2 ≠ 0 := fun hz0 ↦ htp' <| by
    rw [hr'0, hr'1]; simp [cross_apply, dotProduct, Fin.sum_univ_three, hz0]
  set σ : ℝ := if 0 < r' 2 2 then 1 else -1
  have hσ_or : σ = 1 ∨ σ = -1 := by by_cases h : 0 < r' 2 2 <;> simp [σ, h]
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ_or with h | h <;> rw [h] <;> norm_num
  have hσ_mul : 0 < σ * r' 2 2 := by
    rcases lt_or_gt_of_ne hz_ne with h | h
    · rw [show σ = -1 from ite_eq_right (not_lt.mpr h.le)]; linarith
    · rw [show σ = 1 from ite_eq_left h]; linarith
  have hd_gt : -1 < d := by nlinarith [sq_nonneg (d + 1)]
  have hd_lt : d < 1 := by nlinarith [sq_nonneg (d - 1)]
  set α := arccos d; have hα_pos : 0 < α := arccos_pos.mpr hd_lt
  have hα_lt : α < π := arccos_lt_pi.mpr hd_gt
  let αt : ℝ → ℝ := fun t ↦ (1 - t) * α + t * (π / 2)
  let v1 : ℝ → Fin 3 → ℝ := fun t ↦ (1 - t) • r' 2 + t • ![0, 0, σ]
  have hv1_z : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < σ * v1 t 2 := fun t ht ↦ by
    have hval : σ * v1 t 2 = (1 - t) * (σ * r' 2 2) + t * σ ^ 2 := by
      simp only [v1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]; ring
    rw [hval, hσ_sq, mul_one]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · linarith
    · nlinarith [sub_nonneg.mpr ht.2]
  have hv1_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, v1 t ≠ 0 := fun t ht h0 ↦ by
    have hz := hv1_z t ht; rw [h0, Pi.zero_apply, mul_zero] at hz; exact lt_irrefl 0 hz
  let H : ℝ → Fin 3 → Fin 3 → ℝ := fun t ↦
    ![![1, 0, 0], ![cos (αt t), sin (αt t), 0], (√(v1 t ⬝ᵥ v1 t))⁻¹ • v1 t]
  have hH_cont : ContinuousOn H (Set.Icc 0 1) := by
    refine continuousOn_pi.mpr fun m ↦ ?_; fin_cases m
    · exact continuousOn_const
    · refine continuousOn_pi.mpr fun i ↦ ?_; fin_cases i
      · change ContinuousOn (fun t ↦ cos (αt t)) (Set.Icc 0 1); fun_prop
      · change ContinuousOn (fun t ↦ sin (αt t)) (Set.Icc 0 1); fun_prop
      · exact continuousOn_const
    · have hv_cont : Continuous v1 := continuous_pi fun i ↦
        ((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const)
      have hdot_cont : Continuous fun t ↦ v1 t ⬝ᵥ v1 t :=
        continuous_iff_continuousAt.mpr fun t ↦
          continuousAt_dot_vec hv_cont.continuousAt hv_cont.continuousAt
      exact ((Real.continuous_sqrt.comp hdot_cont).continuousOn.inv₀ fun t ht ↦
        (Real.sqrt_pos.mpr (dot_self_pos_of_ne_zero (hv1_ne t ht))).ne').smul hv_cont.continuousOn
  have hH_valid : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ m,
      H t m ⬝ᵥ H t m = 1 ∧ H t m ⨯₃ H t (finRotate 3 m) ≠ 0 ∧
        fanNormal (H t) ((finRotate 3).symm m) ≠ -fanNormal (H t) m := fun t ht ↦ by
    have hpos_v : 0 < v1 t ⬝ᵥ v1 t := dot_self_pos_of_ne_zero (hv1_ne t ht)
    have hαt_pos : 0 < αt t := by
      dsimp only [αt]; rcases eq_or_lt_of_le ht.1 with rfl | htp
      · linarith
      · nlinarith [sub_nonneg.mpr ht.2, Real.pi_pos]
    have hαt_lt : αt t < π := by
      dsimp only [αt]; rcases eq_or_lt_of_le ht.1 with rfl | htp
      · linarith
      · have : (1 - t) * α ≤ (1 - t) * π :=
          mul_le_mul_of_nonneg_left hα_lt.le (sub_nonneg.mpr ht.2)
        nlinarith [Real.pi_pos]
    have hunit1 : ∀ m : Fin 3, H t m ⬝ᵥ H t m = 1 := fun m ↦ by
      fin_cases m
      · simp [H, dotProduct, Fin.sum_univ_three]
      · simp [H, dotProduct, Fin.sum_univ_three, ← sq, cos_sq_add_sin_sq]
      · change ((√(v1 t ⬝ᵥ v1 t))⁻¹ • v1 t) ⬝ᵥ ((√(v1 t ⬝ᵥ v1 t))⁻¹ • v1 t) = 1
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
          inv_pow, Real.sq_sqrt hpos_v.le, inv_mul_cancel₀ hpos_v.ne']
    have htp1 : H t 0 ⬝ᵥ (H t 1 ⨯₃ H t 2) ≠ 0 := by
      have hval : H t 0 ⬝ᵥ (H t 1 ⨯₃ H t 2) = sin (αt t) * ((√(v1 t ⬝ᵥ v1 t))⁻¹ * v1 t 2) := by
        simp [H, cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [hval]
      have hvz : v1 t 2 ≠ 0 := fun h ↦ by
        have := hv1_z t ht; rw [h, mul_zero] at this; exact lt_irrefl 0 this
      exact mul_ne_zero (sin_pos_of_pos_of_lt_pi hαt_pos hαt_lt).ne'
        (mul_ne_zero (inv_ne_zero (Real.sqrt_pos.mpr hpos_v).ne') hvz)
    obtain ⟨h1, h2⟩ := noncollinear_nonfolding_of_tripleProd_ne_zero htp1
    exact fun m ↦ ⟨hunit1 m, h1 m, h2 m⟩
  have hH0 : H 0 = r' := by
    ext m i; fin_cases m
    · simp [H, hr'0]
    · change H 0 1 i = r' 1 i; rw [hr'1]; fin_cases i
      · simp [H, αt, α, cos_arccos hd_gt.le hd_lt.le]
      · simp [H, αt, α, sin_arccos, s]
      · rfl
    · have hv0 : v1 0 = r' 2 := by
        change (1 - (0 : ℝ)) • r' 2 + (0 : ℝ) • ![0, 0, σ] = r' 2; simp
      change ((√(v1 0 ⬝ᵥ v1 0))⁻¹ • v1 0) i = r' 2 i
      rw [hv0, hr'unit 2, Real.sqrt_one, inv_one, one_smul]
  have hH1 : H 1 = ![![1, 0, 0], ![0, 1, 0], ![0, 0, σ]] := by
    ext m i; fin_cases m
    · rfl
    · fin_cases i <;> simp [H, αt, cos_pi_div_two, sin_pi_div_two]
    · have hv1_1 : v1 1 = ![0, 0, σ] := by
        change (1 - (1 : ℝ)) • r' 2 + (1 : ℝ) • ![0, 0, σ] = ![0, 0, σ]; simp
      have hnorm_1 : (![0, 0, σ] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, σ] = 1 := by
        simp [dotProduct, Fin.sum_univ_three, ← sq, hσ_sq]
      change ((√(v1 1 ⬝ᵥ v1 1))⁻¹ • v1 1) i = (![0, 0, σ] : Fin 3 → ℝ) i
      rw [hv1_1, hnorm_1, Real.sqrt_one, inv_one, one_smul]
  have hrot : fanHolonomy r = fanHolonomy r' := (fanHolonomy_mulVec_of_mem_SO3 F⁻¹ r).symm
  rw [hrot, ← hH0, ← fanHolonomy_eq_of_homotopy hH_cont hH_valid, hH1]
  exact fanHolonomy_octantSign hσ_or

/-- **Universal `k = 3` spherical holonomy**: every non-collinear, non-folding unit `3`-fan
on `S²` has `fanHolonomy r = -1` (`TauCeti.SU2.torusHom (-1)`). -/
theorem fanHolonomy_fin3_eq_neg_one {r : Fin 3 → Fin 3 → ℝ}
    (hunit : ∀ m, r m ⬝ᵥ r m = 1) (hnc : ∀ m, r m ⨯₃ r (finRotate 3 m) ≠ 0)
    (hnf : ∀ m, fanNormal r ((finRotate 3).symm m) ≠ -fanNormal r m) :
    fanHolonomy r = TauCeti.SU2.torusHom (-1) := by
  by_cases htp : r 0 ⬝ᵥ (r 1 ⨯₃ r 2) ≠ 0
  · exact fanHolonomy_fin3_eq_neg_one_of_tripleProd_ne_zero hunit htp
  · push Not at htp
    have hpair : ∀ m : Fin 3, fanNormal r ((finRotate 3).symm m) = fanNormal r m := fun m ↦ by
      set n1 := fanNormal r ((finRotate 3).symm m); set n2 := fanNormal r m
      have hn1 : n1 ⬝ᵥ n1 = 1 := dot_self_unitVecCrossNorm (hnc _)
      have hn2 : n2 ⬝ᵥ n2 = 1 := dot_self_unitVecCrossNorm (hnc m)
      have hcross_raw : (r m ⨯₃ r ((finRotate 3).symm m)) ⨯₃
          (r (finRotate 3 m) ⨯₃ r m) = 0 := by
        rw [← cross_anticomm (r ((finRotate 3).symm m)) (r m), map_neg, LinearMap.neg_apply,
          TauCeti.cross_cross_cross_eq_smul]
        have htp_m : r ((finRotate 3).symm m) ⬝ᵥ (r (finRotate 3 m) ⨯₃ r m) = 0 := by
          fin_cases m
          · change r 2 ⬝ᵥ (r 1 ⨯₃ r 0) = 0
            rw [← cross_anticomm (r 0) (r 1), dotProduct_neg, triple_product_permutation, htp,
              neg_zero]
          · change r 0 ⬝ᵥ (r 2 ⨯₃ r 1) = 0
            rw [← cross_anticomm (r 1) (r 2), dotProduct_neg, htp, neg_zero]
          · change r 1 ⬝ᵥ (r 0 ⨯₃ r 2) = 0
            rw [← cross_anticomm (r 2) (r 0), dotProduct_neg, triple_product_permutation,
              triple_product_permutation, htp, neg_zero]
        rw [htp_m, zero_smul, neg_zero]
      have hcr0 : n1 ⨯₃ n2 = 0 := by
        simp only [n1, n2, fanNormal_def, unitVecCrossNorm_def, Equiv.apply_symm_apply,
          map_smul, LinearMap.smul_apply, hcross_raw, smul_zero]
      have hdot_sq : (n1 ⬝ᵥ n2) ^ 2 = 1 := by
        have h := cross_dot_cross n1 n2 n1 n2
        rw [hcr0, dotProduct_zero, hn1, hn2, dotProduct_comm n2 n1] at h; linarith
      rcases sq_eq_one_iff.mp hdot_sq with h1 | hneg1
      · by_contra hne
        have hsub : (n1 - n2) ⬝ᵥ (n1 - n2) = 0 := by
          simp only [sub_dotProduct, dotProduct_sub, hn1, hn2, dotProduct_comm n2 n1, h1]; ring
        exact (dot_self_pos_of_ne_zero (sub_ne_zero.mpr hne)).ne' hsub
      · exfalso; apply hnf m; by_contra hne
        have hadd : (n1 + n2) ⬝ᵥ (n1 + n2) = 0 := by
          simp only [add_dotProduct, dotProduct_add, hn1, hn2, dotProduct_comm n2 n1, hneg1]; ring
        exact (dot_self_pos_of_ne_zero fun h ↦ hne (eq_neg_of_add_eq_zero_left h)).ne' hadd
    have hnorm_eq : ∀ m : Fin 3, fanNormal r m = fanNormal r 0 := fun m ↦ by
      fin_cases m
      · rfl
      · exact (hpair 1).symm
      · exact (hpair 2).symm.trans (hpair 1).symm
    have hso3 := su2ToSO3_fanHolonomy_eq_one hunit hnc
    rw [fanHolonomy_planar_eq_upsilonZ hnc hnorm_eq] at hso3
    set S := ∑ m : Fin 3, fanAngle r m
    have hcos1 : cos S = 1 := by
      have h00 := congrFun (congrFun (congrArg Subtype.val hso3) 0) 0
      rw [coe_su2ToSO3_upsilonZ, cos_neg] at h00; simpa using h00
    have hbd : ∀ m : Fin 3, 0 < fanAngle r m ∧ fanAngle r m < π := fun m ↦
      arccos_dot_bounds (hunit m) (hunit _) (hnc m)
    have hS_pos : 0 < S := by
      simp only [S, Fin.sum_univ_three]; linarith [(hbd 0).1, (hbd 1).1, (hbd 2).1]
    have hS_lt : S < 3 * π := by
      simp only [S, Fin.sum_univ_three]; linarith [(hbd 0).2, (hbd 1).2, (hbd 2).2]
    obtain ⟨kℤ, hkℤ⟩ := (cos_eq_one_iff _).mp hcos1
    have hk1 : kℤ = 1 := by
      have h1 : (0 : ℤ) < kℤ := by
        exact_mod_cast (show (0 : ℝ) < (kℤ : ℝ) by nlinarith [Real.pi_pos])
      have h2 : kℤ < (2 : ℤ) := by
        exact_mod_cast (show (kℤ : ℝ) < 2 by nlinarith [Real.pi_pos])
      omega
    exact fanHolonomy_planar_winding_one hnc hnorm_eq (show S = 2 * π by rw [← hkℤ, hk1]; simp)

/-- A symmetric non-simple `4`-fan on `S²` tracing a figure-eight (bow-tie) through
`(±1, ±1, 1) / √3`: `(1,1,1), (1,-1,1), (-1,1,1), (-1,-1,1)`. -/
noncomputable def bowtieFan : Fin 4 → Fin 3 → ℝ :=
  ![(√3)⁻¹ • ![1, 1, 1], (√3)⁻¹ • ![1, -1, 1],
    (√3)⁻¹ • ![-1, 1, 1], (√3)⁻¹ • ![-1, -1, 1]]

/-- Definitional unfolding of `EuclideanGeometry.bowtieFan`. -/
theorem bowtieFan_def :
    bowtieFan =
      ![(√3)⁻¹ • ![1, 1, 1], (√3)⁻¹ • ![1, -1, 1],
        (√3)⁻¹ • ![-1, 1, 1], (√3)⁻¹ • ![-1, -1, 1]] := (rfl)

/-- All four rays of `bowtieFan` are unit vectors. -/
theorem bowtieFan_isUnit (m : Fin 4) : bowtieFan m ⬝ᵥ bowtieFan m = 1 := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases m <;> (simp [bowtieFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq3])

private theorem bowtie_cross_step {x₁ y₁ z₁ x₂ y₂ z₂ a b c : ℝ}
    (h0 : y₁ * z₂ - z₁ * y₂ = 2 * a) (h1 : z₁ * x₂ - x₁ * z₂ = 2 * b)
    (h2 : x₁ * y₂ - y₁ * x₂ = 2 * c) (hn : a ^ 2 + b ^ 2 + c ^ 2 = 2) :
    unitVecCrossNorm ((√3)⁻¹ • ![x₂, y₂, z₂]) ((√3)⁻¹ • ![x₁, y₁, z₁]) =
      (√2)⁻¹ • ![a, b, c] := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have h2p : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hc : (0 : ℝ) < 2 * √2 / 3 := by positivity
  have hcross : ((√3)⁻¹ • ![x₁, y₁, z₁]) ⨯₃ ((√3)⁻¹ • ![x₂, y₂, z₂]) =
      (2 * √2 / 3) • ((√2)⁻¹ • ![a, b, c]) := by
    ext i; fin_cases i
    · change (√3)⁻¹ * y₁ * ((√3)⁻¹ * z₂) - (√3)⁻¹ * z₁ * ((√3)⁻¹ * y₂) =
        2 * √2 / 3 * ((√2)⁻¹ * a); field_simp; rw [h0, hsq3]; ring
    · change (√3)⁻¹ * z₁ * ((√3)⁻¹ * x₂) - (√3)⁻¹ * x₁ * ((√3)⁻¹ * z₂) =
        2 * √2 / 3 * ((√2)⁻¹ * b); field_simp; rw [h1, hsq3]; ring
    · change (√3)⁻¹ * x₁ * ((√3)⁻¹ * y₂) - (√3)⁻¹ * y₁ * ((√3)⁻¹ * x₂) =
        2 * √2 / 3 * ((√2)⁻¹ * c); field_simp; rw [h2, hsq3]; ring
  have hnu : ((√2)⁻¹ • ![a, b, c]) ⬝ᵥ ((√2)⁻¹ • ![a, b, c]) = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; field_simp; nlinarith [hn, hsq2]
  rw [unitVecCrossNorm_def, hcross, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    hnu, mul_one, ← sq, Real.sqrt_sq hc.le, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

private theorem bowtieFan_normals :
    fanNormal bowtieFan 0 = (√2)⁻¹ • ![-1, 0, 1] ∧
    fanNormal bowtieFan 1 = (√2)⁻¹ • ![1, 1, 0] ∧
    fanNormal bowtieFan 2 = (√2)⁻¹ • ![-1, 0, -1] ∧
    fanNormal bowtieFan 3 = (√2)⁻¹ • ![1, -1, 0] :=
  ⟨bowtie_cross_step (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   bowtie_cross_step (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   bowtie_cross_step (by norm_num) (by norm_num) (by norm_num) (by norm_num),
   bowtie_cross_step (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Consecutive rays of `bowtieFan` are non-collinear. -/
theorem bowtieFan_noncollinear (m : Fin 4) :
    bowtieFan m ⨯₃ bowtieFan (finRotate 4 m) ≠ 0 := by
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases m <;> (intro h; have h0 := congrFun h 0)
  · change (√3)⁻¹ * 1 * ((√3)⁻¹ * 1) - (√3)⁻¹ * 1 * ((√3)⁻¹ * -1) = 0 at h0
    field_simp at h0; norm_num at h0
  · change (√3)⁻¹ * -1 * ((√3)⁻¹ * 1) - (√3)⁻¹ * 1 * ((√3)⁻¹ * 1) = 0 at h0
    field_simp at h0; norm_num at h0
  · change (√3)⁻¹ * 1 * ((√3)⁻¹ * 1) - (√3)⁻¹ * 1 * ((√3)⁻¹ * -1) = 0 at h0
    field_simp at h0; norm_num at h0
  · change (√3)⁻¹ * -1 * ((√3)⁻¹ * 1) - (√3)⁻¹ * 1 * ((√3)⁻¹ * 1) = 0 at h0
    field_simp at h0; norm_num at h0

/-- `bowtieFan` is non-folding at all four vertices. -/
theorem bowtieFan_nonfolding (m : Fin 4) :
    fanNormal bowtieFan ((finRotate 4).symm m) ≠ -fanNormal bowtieFan m := by
  obtain ⟨hn0, hn1, hn2, hn3⟩ := bowtieFan_normals
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  fin_cases m
  · change fanNormal bowtieFan 3 ≠ -fanNormal bowtieFan 0
    rw [hn3, hn0]; intro h; have h2c := congrFun h 2; simp [h2] at h2c
  · change fanNormal bowtieFan 0 ≠ -fanNormal bowtieFan 1
    rw [hn0, hn1]; intro h; have h2c := congrFun h 2; simp [h2] at h2c
  · change fanNormal bowtieFan 1 ≠ -fanNormal bowtieFan 2
    rw [hn1, hn2]; intro h; have h2c := congrFun h 2; simp at h2c; exact h2 h2c.symm
  · change fanNormal bowtieFan 2 ≠ -fanNormal bowtieFan 3
    rw [hn2, hn3]; intro h; have h2c := congrFun h 2; simp [h2] at h2c

private theorem upsilonZ_pi_conj_eq_inv_of_im_zero {u : TauCeti.SU2}
    (hu_im : ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = 0) :
    upsilonZ π * u * (upsilonZ π)⁻¹ = u⁻¹ := by
  have hq_mem := Quaternion.mem_range_toComplexMatrix_iff.mp
    ⟨((Quaternion.unitaryEquivSpecialUnitaryGroup.symm u : unitary ℍ[ℝ]) : ℍ[ℝ]),
      Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply u⟩
  have h00_star : star ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
      (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by apply Complex.ext <;> simp [hu_im]
  have h11_star : star ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) =
      (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by rw [hq_mem.1, star_star, h00_star]
  obtain ⟨h1, h2, h3, h4⟩ := upsilonZ_pi_entries
  rw [← upsilonZ_neg]; apply Subtype.ext
  rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Submonoid.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.star_apply, upsilonZ_apply_zero_one, upsilonZ_apply_one_zero,
      h1, h2, h3, h4, h00_star, h11_star, hq_mem.2, mul_zero, zero_mul, add_zero, zero_add] <;>
    ring_nf <;> simp

private theorem bowtie_dih_step {x y z a₁ b₁ c₁ a₂ b₂ c₂ s : ℝ}
    (hs : s = 1 ∨ s = -1) (hd : a₁ * a₂ + b₁ * b₂ + c₁ * c₂ = -1)
    (htp : (y * c₁ - z * b₁) * a₂ + (z * a₁ - x * c₁) * b₂ + (x * b₁ - y * a₁) * c₂ = 3 * s) :
    orientedDihedralAngle ((√3)⁻¹ • ![x, y, z]) ((√2)⁻¹ • ![a₁, b₁, c₁])
      ((√2)⁻¹ • ![a₂, b₂, c₂]) = s * (2 * π / 3) := by
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcos : cos (2 * π / 3) = -(1 / 2) := by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  have hsin : sin (2 * π / 3) = √3 / 2 := by
    rw [show (2 * π / 3 : ℝ) = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]
  have hz : (⟨((√2)⁻¹ • ![a₁, b₁, c₁]) ⬝ᵥ ((√2)⁻¹ • ![a₂, b₂, c₂]),
      (((√3)⁻¹ • ![x, y, z]) ⨯₃ ((√2)⁻¹ • ![a₁, b₁, c₁])) ⬝ᵥ ((√2)⁻¹ • ![a₂, b₂, c₂])⟩ : ℂ) =
      Complex.exp ((s * (2 * π / 3) : ℝ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hcs : cos (s * (2 * π / 3)) = -(1 / 2) ∧ sin (s * (2 * π / 3)) = s * (√3 / 2) := by
      rcases hs with rfl | rfl <;> simp [hcos, hsin]
    rw [hcs.1, hcs.2]; apply Complex.ext
    · simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero]
      field_simp; nlinarith [hd, hsq2]
    · simp only [cross_apply, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.add_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, zero_add, add_zero]
      field_simp; rw [hsq2, hsq3]; linear_combination 2 * htp
  rw [orientedDihedralAngle_def, hz, Complex.arg_exp_mul_I, toIocMod_eq_self]
  rcases hs with rfl | rfl <;> exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- **Negative witness**: the non-simple `4`-fan `bowtieFan` satisfies all unit,
non-collinearity, and non-folding hypotheses yet has `fanHolonomy bowtieFan = 1`. -/
theorem fanHolonomy_bowtieFan : fanHolonomy bowtieFan = 1 := by
  obtain ⟨hn0, hn1, hn2, hn3⟩ := bowtieFan_normals
  have hsq3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (√3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  set γ := arccos (1 / 3 : ℝ)
  have ha0 : fanAngle bowtieFan 0 = γ := by
    rw [fanAngle_def, show finRotate 4 (0 : Fin 4) = 1 by decide]; congr 1
    simp [bowtieFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq3]
  have ha1 : fanAngle bowtieFan 1 = π - γ := by
    rw [fanAngle_def, show finRotate 4 (1 : Fin 4) = 2 by decide, ← arccos_neg]; congr 1
    simp [bowtieFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq3]
  have ha2 : fanAngle bowtieFan 2 = γ := by
    rw [fanAngle_def, show finRotate 4 (2 : Fin 4) = 3 by decide]; congr 1
    simp [bowtieFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq3]
  have ha3 : fanAngle bowtieFan 3 = π - γ := by
    rw [fanAngle_def, show finRotate 4 (3 : Fin 4) = 0 by decide, ← arccos_neg]; congr 1
    simp [bowtieFan, dotProduct, Fin.sum_univ_three]; field_simp; linarith [hsq3]
  have hd0 : fanDihedral bowtieFan 0 = -(2 * π / 3) := by
    change orientedDihedralAngle ((√3)⁻¹ • ![1, 1, 1]) (fanNormal bowtieFan 3)
      (fanNormal bowtieFan 0) = _
    rw [hn3, hn0, bowtie_dih_step (Or.inr rfl) (by norm_num) (by norm_num)]; ring
  have hd1 : fanDihedral bowtieFan 1 = -(2 * π / 3) := by
    change orientedDihedralAngle ((√3)⁻¹ • ![1, -1, 1]) (fanNormal bowtieFan 0)
      (fanNormal bowtieFan 1) = _
    rw [hn0, hn1, bowtie_dih_step (Or.inr rfl) (by norm_num) (by norm_num)]; ring
  have hd2 : fanDihedral bowtieFan 2 = 2 * π / 3 := by
    change orientedDihedralAngle ((√3)⁻¹ • ![-1, 1, 1]) (fanNormal bowtieFan 1)
      (fanNormal bowtieFan 2) = _
    rw [hn1, hn2, bowtie_dih_step (Or.inl rfl) (by norm_num) (by norm_num)]; ring
  have hd3 : fanDihedral bowtieFan 3 = 2 * π / 3 := by
    change orientedDihedralAngle ((√3)⁻¹ • ![-1, -1, 1]) (fanNormal bowtieFan 2)
      (fanNormal bowtieFan 3) = _
    rw [hn2, hn3, bowtie_dih_step (Or.inl rfl) (by norm_num) (by norm_num)]; ring
  have hcosγ : cos γ = 1 / 3 := cos_arccos (by norm_num) (by norm_num)
  have hcos_half_sq : cos (γ / 2) ^ 2 = 2 / 3 := by
    have h := cos_two_mul (γ / 2); rw [mul_div_cancel₀ _ two_ne_zero, hcosγ] at h; linarith
  have hsin_half_sq : sin (γ / 2) ^ 2 = 1 / 3 := by linarith [cos_sq_add_sin_sq (γ / 2)]
  set u := upsilonX (-(2 * π / 3)) * upsilonZ (-γ) *
    (upsilonX (-(2 * π / 3)) * upsilonZ (-(π - γ)))
  have hv_eq : upsilonX (2 * π / 3) * upsilonZ (-γ) *
      (upsilonX (2 * π / 3) * upsilonZ (-(π - γ))) = upsilonZ π * u * (upsilonZ π)⁻¹ := by
    have hX : upsilonX (2 * π / 3) = upsilonZ π * upsilonX (-(2 * π / 3)) * (upsilonZ π)⁻¹ := by
      have h := upsilonZ_pi_conj_upsilonX (-(2 * π / 3)); rw [neg_neg] at h; exact h.symm
    have hZ : ∀ α : ℝ, upsilonZ α = upsilonZ π * upsilonZ α * (upsilonZ π)⁻¹ := fun α ↦ by
      rw [← upsilonZ_add, add_comm, upsilonZ_add, mul_assoc, mul_inv_cancel, mul_one]
    conv_lhs => rw [hX, hZ (-γ), hZ (-(π - γ))]
    simp only [u]; group
  have hu_im : ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0).im = 0 := by
    have hcos_p3 : cos (-(2 * π / 3) / 2) = 1 / 2 := by
      rw [show (-(2 * π / 3) / 2 : ℝ) = -(π / 3) by ring, cos_neg, cos_pi_div_three]
    have hsin_p3 : sin (-(2 * π / 3) / 2) = -(√3 / 2) := by
      rw [show (-(2 * π / 3) / 2 : ℝ) = -(π / 3) by ring, sin_neg, sin_pi_div_three]
    have hexp_a : Complex.exp (Complex.I * ((-γ : ℝ) : ℂ) / 2) =
        (cos (γ / 2) : ℂ) - (sin (γ / 2) : ℂ) * Complex.I := by
      rw [show Complex.I * ((-γ : ℝ) : ℂ) / 2 = ((-(γ / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        cos_neg, sin_neg]; push_cast; ring
    have hexp_b : Complex.exp (-Complex.I * ((-γ : ℝ) : ℂ) / 2) =
        (cos (γ / 2) : ℂ) + (sin (γ / 2) : ℂ) * Complex.I := by
      rw [show -Complex.I * ((-γ : ℝ) : ℂ) / 2 = (((γ / 2) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hexp_c : Complex.exp (Complex.I * ((-(π - γ) : ℝ) : ℂ) / 2) =
        (sin (γ / 2) : ℂ) - (cos (γ / 2) : ℂ) * Complex.I := by
      rw [show Complex.I * ((-(π - γ) : ℝ) : ℂ) / 2 =
          ((-(π / 2 - γ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg,
        cos_pi_div_two_sub, sin_pi_div_two_sub]; push_cast; ring
    simp only [u, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
      upsilonX_apply_zero_zero, upsilonX_apply_zero_one, upsilonX_apply_one_zero,
      upsilonZ_apply_zero_zero, upsilonZ_apply_zero_one, upsilonZ_apply_one_zero,
      upsilonZ_apply_one_one, hcos_p3, hsin_p3, hexp_a, hexp_b, hexp_c, mul_zero, zero_mul,
      add_zero, zero_add, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.neg_re]
    nlinarith [hcos_half_sq, hsin_half_sq, hsq3]
  rw [fanHolonomy_def, show List.finRange 4 = [0, 1, 2, 3] by rfl]
  simp only [List.foldl_cons, List.foldl_nil, one_mul, fanStep_def, hd0, hd1, hd2, hd3,
    ha0, ha1, ha2, ha3]
  have hprod : upsilonX (-(2 * π / 3)) * upsilonZ (-γ) *
      (upsilonX (-(2 * π / 3)) * upsilonZ (-(π - γ))) *
      (upsilonX (2 * π / 3) * upsilonZ (-γ)) *
      (upsilonX (2 * π / 3) * upsilonZ (-(π - γ))) =
      u * (upsilonX (2 * π / 3) * upsilonZ (-γ) *
        (upsilonX (2 * π / 3) * upsilonZ (-(π - γ)))) := by simp only [u, mul_assoc]
  rw [hprod, hv_eq, upsilonZ_pi_conj_eq_inv_of_im_zero hu_im, mul_inv_cancel]

end FanHolonomy

end EuclideanGeometry
