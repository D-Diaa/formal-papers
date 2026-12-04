module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MultilinearKakeya
public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidMajorant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Bourgain–Demeter Ball Inflation Lemma for the Paraboloid

This module proves the Bourgain–Demeter ball inflation inequality for transverse families of
paraboloid caps on `ℝ^{d + 1}` (`d ≥ 1`), combining `MultilinearKakeya` with the locally-constant
smoothed cap majorants from `ParaboloidMajorant`.

## Proof architecture

1. **Paraboloid normals & transversality** (`pbdNormal`, `norm_pbdNormal`,
   `abs_det_paraboloidNormal_ge`): relates the `(d + 1) × (d + 1)` determinant of unit paraboloid
   normals to the `d × d` simplex determinant of cap centers `c_0, …, c_d ∈ [-1, 1]^d`.
2. **Exact sheared-box tube partition** (`shearedBox`): pulling back axis-aligned
   `ρ⁻¹ × … × ρ⁻¹ × ρ⁻²` boxes via `parabolicShearCLE c` produces a pairwise-disjoint
   partition of `euclidCube c_Q (ρ⁻²)` into tubes of exact volume `ρ^{-(d + 2)}`, each
   contained in a `euclidTube` of radius `(d + 1) * ρ⁻¹`, inside `17 Q`, and having
   `parabolicRescaleCLE`-diameter `≤ d + 1`.
3. **Ball Inflation Lemma** (`ballInflation_smoothed`, `ballInflation_weightedL2`): for `r ≥ 1`,
   `ν > 0`, `ε > 0`, and `ν`-transverse families of `ρ`-caps, combines weighted Jensen in `τ`,
   `multilinearKakeya_euclid_radius` at exponent `1 / d`, and Properties 1–3 of
   `smoothedCapMajorant`.

## Main declarations

* `MeasureTheory.pbdNormal`, `MeasureTheory.norm_pbdNormal`,
  `MeasureTheory.abs_det_paraboloidNormal_ge`.
* `MeasureTheory.shearedBox`, `MeasureTheory.volume_shearedBox`,
  `MeasureTheory.shearedBox_subset_euclidTube`.
* `MeasureTheory.ballInflationSmoothedConst`, `MeasureTheory.ballInflation_smoothed`,
  `MeasureTheory.ballInflationL2Const`, `MeasureTheory.ballInflation_weightedL2`.
-/

open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix
open MeasureTheory Set Filter

namespace MeasureTheory

@[expose] public section

/-! ### Paraboloid unit normals and transversality determinant bound -/

section ParaboloidGeometry

/-- Unnormalized normal `(-2 c_0, …, -2 c_{d - 1}, 1)` to the paraboloid at `(c, |c|²)`. -/
noncomputable def paraboloidNormalRaw {d : ℕ} (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.lastCases (1 : ℝ) fun i ↦ -2 * c i)

/-- First `d` coordinates of the unnormalized paraboloid normal `paraboloidNormalRaw c`. -/
@[simp] lemma paraboloidNormalRaw_castSucc {d : ℕ} (c : Fin d → ℝ) (i : Fin d) :
    paraboloidNormalRaw c (Fin.castSucc i) = -2 * c i := by
  simp [paraboloidNormalRaw]

/-- Last coordinate of the unnormalized paraboloid normal `paraboloidNormalRaw c` equals `1`. -/
@[simp] lemma paraboloidNormalRaw_last {d : ℕ} (c : Fin d → ℝ) :
    paraboloidNormalRaw c (Fin.last d) = 1 := by
  simp [paraboloidNormalRaw]

/-- Squared Euclidean norm `1 + 4 ∑ i, (c i)²` of `paraboloidNormalRaw c`. -/
lemma norm_sq_paraboloidNormalRaw {d : ℕ} (c : Fin d → ℝ) :
    ‖paraboloidNormalRaw c‖ ^ 2 = 1 + 4 * ∑ i : Fin d, (c i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [paraboloidNormalRaw_castSucc, paraboloidNormalRaw_last, Real.norm_eq_abs, sq_abs,
    one_pow]
  have hterm : ∀ i : Fin d, (-2 * c i) ^ 2 = 4 * (c i) ^ 2 := fun i ↦ by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Unit normal vector to the paraboloid `{(ξ, |ξ|²)}` at frequency `c : Fin d → ℝ`. -/
noncomputable def pbdNormal {d : ℕ} (c : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  (Real.sqrt (1 + 4 * ∑ i : Fin d, (c i) ^ 2))⁻¹ • paraboloidNormalRaw c

/-- The paraboloid normal `pbdNormal c` has unit Euclidean norm. -/
@[simp] lemma norm_pbdNormal {d : ℕ} (c : Fin d → ℝ) :
    ‖pbdNormal c‖ = 1 := by
  have hpos : 0 < 1 + 4 * ∑ i : Fin d, (c i) ^ 2 := by
    have h0 : 0 ≤ ∑ i : Fin d, (c i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hsq_pos : 0 < Real.sqrt (1 + 4 * ∑ i : Fin d, (c i) ^ 2) := Real.sqrt_pos.2 hpos
  have hraw : ‖paraboloidNormalRaw c‖ = Real.sqrt (1 + 4 * ∑ i : Fin d, (c i) ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_paraboloidNormalRaw]
  rw [pbdNormal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hsq_pos), hraw,
    inv_mul_cancel₀ hsq_pos.ne']

/-- Orthogonal projection minimizes distance to a line along a unit vector `v`. -/
lemma norm_sub_inner_smul_le {n : ℕ} (z v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1)
    (t : ℝ) :
    ‖z - ⟪z, v⟫_ℝ • v‖ ≤ ‖z - t • v‖ := by
  have hvv : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have horth : ⟪z - ⟪z, v⟫_ℝ • v, (⟪z, v⟫_ℝ - t) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, hvv]
    simp
  have hsplit : z - t • v = (z - ⟪z, v⟫_ℝ • v) + (⟪z, v⟫_ℝ - t) • v := by
    rw [sub_smul]; abel
  have hpyth : ‖z - t • v‖ ^ 2 =
      ‖z - ⟪z, v⟫_ℝ • v‖ ^ 2 + ‖(⟪z, v⟫_ℝ - t) • v‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hle : ‖z - ⟪z, v⟫_ℝ • v‖ ^ 2 ≤ ‖z - t • v‖ ^ 2 := by
    linarith [sq_nonneg ‖(⟪z, v⟫_ℝ - t) • v‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hle

/-- **Transversality determinant bound**: the `(d + 1) × (d + 1)` determinant of unit paraboloid
normals at `c 0, …, c d ∈ [-1, 1]^d` is bounded below by an explicit dimensional multiple
of the `d × d` simplex determinant `|det (c (j + 1) - c 0)|`. -/
theorem abs_det_paraboloidNormal_ge {d : ℕ} {c : Fin (d + 1) → Fin d → ℝ}
    (hc : ∀ j i, |c j i| ≤ 1) :
    ((2 : ℝ) ^ d / (1 + 4 * (d : ℝ)) ^ (((d + 1 : ℕ) : ℝ) / 2)) *
        |Matrix.det (fun i j : Fin d ↦ c j.succ i - c 0 i)| ≤
      |Matrix.det (fun i j : Fin (d + 1) ↦ pbdNormal (c j) i)| := by
  let α : Fin (d + 1) → ℝ := fun j ↦ (Real.sqrt (1 + 4 * ∑ i : Fin d, (c j i) ^ 2))⁻¹
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦ paraboloidNormalRaw (c j) i
  have hM : (Matrix.of fun i j : Fin (d + 1) ↦ pbdNormal (c j) i) =
      U * Matrix.diagonal α := by
    ext i j
    simp [U, α, pbdNormal, Matrix.mul_diagonal, mul_comm]
  have hα_ge : ∀ j : Fin (d + 1), (Real.sqrt (1 + 4 * (d : ℝ)))⁻¹ ≤ α j := fun j ↦ by
    have hsum : ∑ i : Fin d, (c j i) ^ 2 ≤ (d : ℝ) := by
      calc ∑ i : Fin d, (c j i) ^ 2
          ≤ ∑ _i : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (c j i)]) (hc j i)
        _ = (d : ℝ) := by simp
    have hpos1 : 0 < 1 + 4 * ∑ i : Fin d, (c j i) ^ 2 := by
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d)))
        fun i _ ↦ sq_nonneg (c j i)]
    exact inv_anti₀ (Real.sqrt_pos.2 hpos1) (Real.sqrt_le_sqrt (by linarith))
  have hprod_α :
      (1 + 4 * (d : ℝ)) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) ≤ |∏ j : Fin (d + 1), α j| := by
    have h14_pos : 0 < 1 + 4 * (d : ℝ) := by positivity
    have hα_pos : ∀ j, 0 ≤ α j := fun j ↦ inv_nonneg.2 (Real.sqrt_nonneg _)
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hα_pos j)]
    calc (1 + 4 * (d : ℝ)) ^ (-(((d + 1 : ℕ) : ℝ) / 2))
        = ((Real.sqrt (1 + 4 * (d : ℝ)))⁻¹) ^ (d + 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_neg h14_pos.le, ← Real.rpow_natCast,
            ← Real.rpow_mul h14_pos.le]
          congr 1; ring
      _ = ∏ _j : Fin (d + 1), (Real.sqrt (1 + 4 * (d : ℝ)))⁻¹ := by simp
      _ ≤ ∏ j : Fin (d + 1), α j :=
          Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.2 (Real.sqrt_nonneg _))
            fun j _ ↦ hα_ge j
  -- Column elimination: subtract column `0` from columns `1, …, d`
  let E : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 then -1 else 0
  have hE_tri : E.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i ≠ 0 := by
      intro h0; subst h0; exact (Fin.zero_le j).not_gt hij
    simp [E, hne, hi0]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    simp [E]
  have hUE_last : ∀ j : Fin (d + 1), (U * E) (Fin.last d) j = if j = 0 then 1 else 0 := by
    intro j
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simp [U, E]
      · intro k _ hk; simp [E, hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_add (0 : Fin (d + 1)) j (Ne.symm hj)]
      · simp [U, E, hj, Ne.symm hj]
      · intro k _ ⟨hk0, hkj⟩; simp [E, hk0, hkj]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
  have hUE_sub : (U * E).submatrix (Fin.last d).succAbove (0 : Fin (d + 1)).succAbove =
      (-2 : ℝ) • Matrix.of (fun i j : Fin d ↦ c j.succ i - c 0 i) := by
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Matrix.mul_apply]
    have hjne : j.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j
    rw [Finset.sum_eq_add (0 : Fin (d + 1)) j.succ hjne.symm]
    · simp only [U, E, Matrix.of_apply, paraboloidNormalRaw_castSucc, ↓reduceIte, hjne.symm]
      ring
    · intro k _ ⟨hk0, hkj⟩; simp [E, hk0, hkj]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet_U :
      |U.det| = (2 : ℝ) ^ d * |Matrix.det (fun i j : Fin d ↦ c j.succ i - c 0 i)| := by
    have h1 : U.det = (U * E).det := by rw [Matrix.det_mul, hE_det, mul_one]
    rw [h1, Matrix.det_succ_row (U * E) (Fin.last d), Finset.sum_eq_single (0 : Fin (d + 1))]
    · rw [hUE_last 0, hUE_sub, Matrix.det_smul, Fintype.card_fin]
      simp only [↓reduceIte, Fin.val_zero, add_zero, mul_one, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rfl
    · intro j _ hj; rw [hUE_last j]; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdet_M : |Matrix.det (fun i j : Fin (d + 1) ↦ pbdNormal (c j) i)| =
      |U.det| * |∏ j : Fin (d + 1), α j| := by
    change |(Matrix.of fun i j : Fin (d + 1) ↦ pbdNormal (c j) i).det| = _
    rw [hM, Matrix.det_mul, Matrix.det_diagonal, abs_mul]
  have h14_pos : 0 < 1 + 4 * (d : ℝ) := by positivity
  rw [hdet_M, hdet_U, div_eq_mul_inv, ← Real.rpow_neg h14_pos.le]
  calc (2 : ℝ) ^ d * (1 + 4 * (d : ℝ)) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) *
        |Matrix.det (fun i j : Fin d ↦ c j.succ i - c 0 i)|
      = ((2 : ℝ) ^ d * |Matrix.det (fun i j : Fin d ↦ c j.succ i - c 0 i)|) *
          (1 + 4 * (d : ℝ)) ^ (-(((d + 1 : ℕ) : ℝ) / 2)) := by ring
    _ ≤ ((2 : ℝ) ^ d * |Matrix.det (fun i j : Fin d ↦ c j.succ i - c 0 i)|) *
          |∏ j : Fin (d + 1), α j| :=
        mul_le_mul_of_nonneg_left hprod_α (by positivity)

end ParaboloidGeometry

/-! ### Exact volume-preserving sheared-box tube partition -/

section ShearedBox

/-- Axis-aligned box in sheared coordinates `parabolicShearCLE c (x - c_Q)` of cross-section
`ρ⁻¹` and length `(ρ²)⁻¹`: a dual tube of exact volume `(ρ^(d + 2))⁻¹`. -/
def shearedBox {d : ℕ} (c : Fin d → ℝ) (c_Q : EuclideanSpace ℝ (Fin (d + 1)))
    (ρ : ℝ) (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | (∀ i : Fin d, (m i : ℝ) * ρ⁻¹ ≤ parabolicShearCLE c (x - c_Q) (Fin.castSucc i) ∧
          parabolicShearCLE c (x - c_Q) (Fin.castSucc i) < ((m i : ℝ) + 1) * ρ⁻¹) ∧
        0 ≤ parabolicShearCLE c (x - c_Q) (Fin.last d) ∧
        parabolicShearCLE c (x - c_Q) (Fin.last d) < (ρ ^ 2)⁻¹}

/-- Coordinate characterization of membership in the sheared tube `shearedBox c c_Q ρ m`. -/
@[grind =] lemma mem_shearedBox_iff {d : ℕ} {c : Fin d → ℝ}
    {c_Q x : EuclideanSpace ℝ (Fin (d + 1))} {ρ : ℝ} {m : Fin d → ℤ} :
    x ∈ shearedBox c c_Q ρ m ↔
      (∀ i : Fin d, (m i : ℝ) * ρ⁻¹ ≤ parabolicShearCLE c (x - c_Q) (Fin.castSucc i) ∧
        parabolicShearCLE c (x - c_Q) (Fin.castSucc i) < ((m i : ℝ) + 1) * ρ⁻¹) ∧
      0 ≤ parabolicShearCLE c (x - c_Q) (Fin.last d) ∧
      parabolicShearCLE c (x - c_Q) (Fin.last d) < (ρ ^ 2)⁻¹ := Iff.rfl

/-- Coordinate box in `ℝ^{d + 1}` corresponding to `shearedBox` before applying
`parabolicShearCLE c (· - c_Q)`. -/
def shearedCoordBox {d : ℕ} (ρ : ℝ) (m : Fin d → ℤ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {u | (∀ i : Fin d, (m i : ℝ) * ρ⁻¹ ≤ u (Fin.castSucc i) ∧
          u (Fin.castSucc i) < ((m i : ℝ) + 1) * ρ⁻¹) ∧
        0 ≤ u (Fin.last d) ∧ u (Fin.last d) < (ρ ^ 2)⁻¹}

/-- Measurability of the axis-aligned coordinate box `shearedCoordBox ρ m`. -/
lemma measurableSet_shearedCoordBox {d : ℕ} (ρ : ℝ) (m : Fin d → ℤ) :
    MeasurableSet (shearedCoordBox ρ m) := by
  have hEq : shearedCoordBox ρ m =
      (⋂ i : Fin d, {u : EuclideanSpace ℝ (Fin (d + 1)) |
        u (Fin.castSucc i) ∈ Set.Ico ((m i : ℝ) * ρ⁻¹) (((m i : ℝ) + 1) * ρ⁻¹)}) ∩
      {u : EuclideanSpace ℝ (Fin (d + 1)) | u (Fin.last d) ∈ Set.Ico 0 ((ρ ^ 2)⁻¹)} := by
    ext u; simp [shearedCoordBox]
  rw [hEq]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter ?_
  · exact measurableSet_Ico.preimage (EuclideanSpace.proj (Fin.castSucc i)).continuous.measurable
  · exact measurableSet_Ico.preimage (EuclideanSpace.proj (Fin.last d)).continuous.measurable

/-- Measurability of the sheared tube `shearedBox c c_Q ρ m`. -/
lemma measurableSet_shearedBox {d : ℕ} (c : Fin d → ℝ)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ) (m : Fin d → ℤ) :
    MeasurableSet (shearedBox c c_Q ρ m) :=
  (measurableSet_shearedCoordBox ρ m).preimage
    ((parabolicShearCLE c).continuous.comp (continuous_id.sub continuous_const)).measurable

/-- Distinct integer indices `m : Fin d → ℤ` yield disjoint sheared tubes for `ρ > 0`. -/
lemma pairwise_disjoint_shearedBox {d : ℕ} (c : Fin d → ℝ)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) {ρ : ℝ} (hρ : 0 < ρ) :
    Pairwise (Function.onFun Disjoint (shearedBox c c_Q ρ)) := by
  intro m₁ m₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hex : ∃ i : Fin d, m₁ i ≠ m₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h1 := hx₁.1 i
  have h2 := hx₂.1 i
  have hρinv : 0 < ρ⁻¹ := inv_pos.2 hρ
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · have hle : (m₁ i : ℝ) + 1 ≤ (m₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
    have hmul : ((m₁ i : ℝ) + 1) * ρ⁻¹ ≤ (m₂ i : ℝ) * ρ⁻¹ :=
      mul_le_mul_of_nonneg_right hle hρinv.le
    linarith
  · have hle : (m₂ i : ℝ) + 1 ≤ (m₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
    have hmul : ((m₂ i : ℝ) + 1) * ρ⁻¹ ≤ (m₁ i : ℝ) * ρ⁻¹ :=
      mul_le_mul_of_nonneg_right hle hρinv.le
    linarith

/-- Exact Lebesgue volume `(ρ ^ (d + 2))⁻¹` of every sheared tube `shearedBox c c_Q ρ m`. -/
lemma volume_shearedBox {d : ℕ} (c : Fin d → ℝ) (c_Q : EuclideanSpace ℝ (Fin (d + 1)))
    {ρ : ℝ} (hρ : 0 < ρ) (m : Fin d → ℤ) :
    volume (shearedBox c c_Q ρ m) = ENNReal.ofReal ((ρ ^ (d + 2))⁻¹) := by
  set S := parabolicShearCLE c
  have hpre : shearedBox c c_Q ρ m =
      (fun x ↦ x - c_Q) ⁻¹' (S ⁻¹' shearedCoordBox ρ m) := rfl
  have htrans : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ x - c_Q)
      volume volume := measurePreserving_sub_right volume c_Q
  have hmapS : Measure.map S volume = volume := by
    change Measure.map S.toHomeomorph.toMeasurableEquiv volume = volume
    rw [map_cle_volume S, parabolicShearCLE_det, abs_one, inv_one, ENNReal.ofReal_one, one_smul]
  have hpresS : MeasurePreserving S volume volume := ⟨S.continuous.measurable, hmapS⟩
  rw [hpre, htrans.measure_preimage
    ((measurableSet_shearedCoordBox ρ m).preimage S.continuous.measurable).nullMeasurableSet,
    hpresS.measure_preimage (measurableSet_shearedCoordBox ρ m).nullMeasurableSet]
  have hvp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))
  let e := (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  let box : Set (Fin (d + 1) → ℝ) := Set.univ.pi (Fin.lastCases (Set.Ico 0 ((ρ ^ 2)⁻¹))
    fun i ↦ Set.Ico ((m i : ℝ) * ρ⁻¹) (((m i : ℝ) + 1) * ρ⁻¹))
  have hbox_eq : shearedCoordBox ρ m = e ⁻¹' box := by
    ext u
    simp only [shearedCoordBox, mem_ofPred_eq, mem_preimage, box, e, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    constructor
    · intro ⟨h1, h2⟩ j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using h2
      · simpa using h1 i
    · intro h
      exact ⟨fun i ↦ by simpa using h (Fin.castSucc i), by simpa using h (Fin.last d)⟩
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun j ↦ by
    refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [measurableSet_Ico]
  rw [hbox_eq, hvp.measure_preimage hbox_meas.nullMeasurableSet, volume_pi,
    Measure.pi_pi, Fin.prod_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Real.volume_Ico, sub_zero]
  have hsub : ∀ i : Fin d,
      ((m i : ℝ) + 1) * ρ⁻¹ - (m i : ℝ) * ρ⁻¹ = ρ⁻¹ := fun i ↦ by ring
  simp_rw [hsub]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (inv_nonneg.2 hρ.le),
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hρ.le) d)]
  congr 1
  rw [inv_pow, ← mul_inv, ← pow_add]

/-- Index finset of sheared tubes covering `euclidCube c_Q (ρ²)⁻¹`. -/
noncomputable def shearedBoxFinset (d : ℕ) (ρ : ℝ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦
    Finset.Icc (-(2 * (Nat.ceil ρ⁻¹ : ℤ)) - 1) (3 * (Nat.ceil ρ⁻¹ : ℤ) + 1)

/-- The sheared tubes indexed by `shearedBoxFinset d ρ` cover `euclidCube c_Q ((ρ ^ 2)⁻¹)`
whenever `|c i| ≤ 1` and `0 < ρ`. -/
lemma euclidCube_subset_biUnion_shearedBox {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, |c i| ≤ 1)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) {ρ : ℝ} (hρ0 : 0 < ρ) :
    euclidCube c_Q ((ρ ^ 2)⁻¹) ⊆ ⋃ m ∈ shearedBoxFinset d ρ, shearedBox c c_Q ρ m := by
  intro x hx
  set R : ℝ := (ρ ^ 2)⁻¹
  have hRpos : 0 < R := inv_pos.2 (pow_pos hρ0 2)
  set u := parabolicShearCLE c (x - c_Q)
  let m : Fin d → ℤ := fun i ↦ ⌊u (Fin.castSucc i) * ρ⌋
  have hu_last_ge : 0 ≤ u (Fin.last d) := by
    have h := (hx (Fin.last d)).1
    simp only [u, parabolicShearCLE_last, PiLp.sub_apply]; linarith
  have hu_last_lt : u (Fin.last d) < R := by
    have h := (hx (Fin.last d)).2
    simp only [u, parabolicShearCLE_last, PiLp.sub_apply]; linarith
  have hu_cast : ∀ i : Fin d,
      -2 * R ≤ u (Fin.castSucc i) ∧ u (Fin.castSucc i) < 3 * R := fun i ↦ by
    have hxi := hx (Fin.castSucc i)
    have hci := abs_le.1 (hc i)
    have hu_eq : u (Fin.castSucc i) = (x (Fin.castSucc i) - c_Q (Fin.castSucc i)) +
        2 * c i * u (Fin.last d) := by
      simp only [u, parabolicShearCLE_castSucc, parabolicShearCLE_last, PiLp.sub_apply]
    rw [hu_eq]
    constructor <;> nlinarith
  have hm_mem : m ∈ shearedBoxFinset d ρ := by
    rw [shearedBoxFinset, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hK : ρ⁻¹ ≤ (Nat.ceil ρ⁻¹ : ℝ) := Nat.le_ceil _
    have hRρ : R * ρ = ρ⁻¹ := by simp only [R]; field_simp [hρ0.ne']
    have h1 : (-(2 * (Nat.ceil ρ⁻¹ : ℤ)) - 1 : ℝ) ≤ (m i : ℝ) := by
      have hfl : u (Fin.castSucc i) * ρ - 1 < (m i : ℝ) := Int.sub_one_lt_floor _
      have hlow : -2 * ρ⁻¹ ≤ u (Fin.castSucc i) * ρ := by
        calc -2 * ρ⁻¹ = (-2 * R) * ρ := by rw [← hRρ]; ring
          _ ≤ u (Fin.castSucc i) * ρ := mul_le_mul_of_nonneg_right (hu_cast i).1 hρ0.le
      have hceil : -(2 * (Nat.ceil ρ⁻¹ : ℝ)) ≤ -2 * ρ⁻¹ := by linarith
      push_cast; linarith
    have h2 : (m i : ℝ) ≤ (3 * (Nat.ceil ρ⁻¹ : ℤ) + 1 : ℝ) := by
      have hfl : (m i : ℝ) ≤ u (Fin.castSucc i) * ρ := Int.floor_le _
      have hhi : u (Fin.castSucc i) * ρ < 3 * ρ⁻¹ := by
        calc u (Fin.castSucc i) * ρ < (3 * R) * ρ := mul_lt_mul_of_pos_right (hu_cast i).2 hρ0
          _ = 3 * ρ⁻¹ := by rw [← hRρ]; ring
      push_cast; linarith
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine Set.mem_biUnion hm_mem ⟨fun i ↦ ?_, hu_last_ge, hu_last_lt⟩
  have hfl1 : (m i : ℝ) ≤ u (Fin.castSucc i) * ρ := Int.floor_le _
  have hfl2 : u (Fin.castSucc i) * ρ < (m i : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have hmul := mul_le_mul_of_nonneg_right hfl1 (inv_nonneg.2 hρ0.le)
    rwa [mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one] at hmul
  · have hmul := mul_lt_mul_of_pos_right hfl2 (inv_pos.2 hρ0)
    rwa [mul_assoc, mul_inv_cancel₀ hρ0.ne', mul_one] at hmul

/-- All-ones vector in `EuclideanSpace ℝ (Fin n)`. -/
def euclidOnes (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℝ))

/-- Every coordinate of `euclidOnes n` equals `1`. -/
@[simp] lemma euclidOnes_apply {n : ℕ} (j : Fin n) : euclidOnes n j = 1 := rfl

/-- Every sheared box in `shearedBoxFinset d ρ` sits inside the enlarged cube
`euclidCube (c_Q - (7 * R) • euclidOnes (d + 1)) (17 * R)` where `R = (ρ²)⁻¹`. -/
lemma shearedBox_subset_enlargedCube {d : ℕ} {c : Fin d → ℝ} (hc : ∀ i, |c i| ≤ 1)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {m : Fin d → ℤ} (hm : m ∈ shearedBoxFinset d ρ) :
    shearedBox c c_Q ρ m ⊆
      euclidCube (c_Q - (7 * (ρ ^ 2)⁻¹) • euclidOnes (d + 1)) (17 * (ρ ^ 2)⁻¹) := by
  intro x hx
  set R : ℝ := (ρ ^ 2)⁻¹
  have hRpos : 0 < R := inv_pos.2 (pow_pos hρ0 2)
  have hρinv_ge1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).2 hρ1
  have hρinv_sq : ρ⁻¹ * ρ⁻¹ = R := by simp only [R]; field_simp [hρ0.ne']
  have hρinv_le_R : ρ⁻¹ ≤ R := by rw [← hρinv_sq]; nlinarith
  have hK_le : (Nat.ceil ρ⁻¹ : ℝ) ≤ 2 * ρ⁻¹ := by
    have hlt : (Nat.ceil ρ⁻¹ : ℝ) < ρ⁻¹ + 1 := Nat.ceil_lt_add_one (inv_nonneg.2 hρ0.le)
    linarith
  rw [shearedBoxFinset, Fintype.mem_piFinset] at hm
  intro j
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hlast := hx.2
    simp only [parabolicShearCLE_last, PiLp.sub_apply] at hlast
    simp only [PiLp.sub_apply, PiLp.smul_apply, euclidOnes_apply, smul_eq_mul, mul_one]
    constructor <;> linarith
  · have hmi := Finset.mem_Icc.1 (hm i)
    have hmi_lo :
        (-(2 * (Nat.ceil ρ⁻¹ : ℤ)) - 1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmi.1
    have hmi_hi :
        (m i : ℝ) ≤ (3 * (Nat.ceil ρ⁻¹ : ℤ) + 1 : ℝ) := by exact_mod_cast hmi.2
    push_cast at hmi_lo hmi_hi
    have hlo_u : -5 * R ≤ parabolicShearCLE c (x - c_Q) (Fin.castSucc i) := by
      have h1 : -(4 * ρ⁻¹ + 1) ≤ (m i : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hρ0.le)
      have h3 : -(4 * ρ⁻¹ + 1) * ρ⁻¹ = -4 * R - ρ⁻¹ := by rw [← hρinv_sq]; ring
      linarith [(hx.1 i).1]
    have hhi_u : parabolicShearCLE c (x - c_Q) (Fin.castSucc i) < 8 * R := by
      have h1 : (m i : ℝ) + 1 ≤ 6 * ρ⁻¹ + 2 := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hρ0.le)
      have h3 : (6 * ρ⁻¹ + 2) * ρ⁻¹ = 6 * R + 2 * ρ⁻¹ := by rw [← hρinv_sq]; ring
      linarith [(hx.1 i).2]
    have hlast := hx.2
    simp only [parabolicShearCLE_last, PiLp.sub_apply] at hlast
    have hci := abs_le.1 (hc i)
    have hrel : x (Fin.castSucc i) - c_Q (Fin.castSucc i) =
        parabolicShearCLE c (x - c_Q) (Fin.castSucc i) -
          2 * c i * (x (Fin.last d) - c_Q (Fin.last d)) := by
      simp only [parabolicShearCLE_castSucc, PiLp.sub_apply]
      ring
    simp only [PiLp.sub_apply, PiLp.smul_apply, euclidOnes_apply, smul_eq_mul, mul_one]
    constructor <;> nlinarith

/-- Anchor point of the cylindrical Kakeya tube enclosing `shearedBox c c_Q ρ m`. -/
noncomputable def shearedBoxAnchor {d : ℕ} (c : Fin d → ℝ)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) (ρ : ℝ) (m : Fin d → ℤ) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  c_Q + (parabolicShearCLE c).symm
    (WithLp.toLp 2 (Fin.lastCases (0 : ℝ) fun i ↦ (m i : ℝ) * ρ⁻¹))

/-- Every sheared box sits inside the cylindrical `euclidTube` around `pbdNormal c` of
radius `(d + 1) * ρ⁻¹`. -/
lemma shearedBox_subset_euclidTube {d : ℕ} (c : Fin d → ℝ)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) {ρ : ℝ} (hρ : 0 < ρ) (m : Fin d → ℤ) :
    shearedBox c c_Q ρ m ⊆
      euclidTube (shearedBoxAnchor c c_Q ρ m) (pbdNormal c)
        (((d + 1 : ℕ) : ℝ) * ρ⁻¹) := by
  intro x hx
  rw [mem_euclidTube_iff]
  set z := x - shearedBoxAnchor c c_Q ρ m
  set s := Real.sqrt (1 + 4 * ∑ i : Fin d, (c i) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d))) fun i _ ↦ sq_nonneg (c i)])
  have ht_eq : (z (Fin.last d) * s) • pbdNormal c =
      z (Fin.last d) • paraboloidNormalRaw c := by
    rw [pbdNormal, smul_smul, mul_assoc, mul_inv_cancel₀ hs_pos.ne', mul_one]
  set w := z - z (Fin.last d) • paraboloidNormalRaw c
  have hSz : parabolicShearCLE c z =
      parabolicShearCLE c (x - c_Q) -
        WithLp.toLp 2 (Fin.lastCases (0 : ℝ) fun i ↦ (m i : ℝ) * ρ⁻¹) := by
    have hz_eq : z = (x - c_Q) - (parabolicShearCLE c).symm
        (WithLp.toLp 2 (Fin.lastCases (0 : ℝ) fun i ↦ (m i : ℝ) * ρ⁻¹)) := by
      simp only [z, shearedBoxAnchor]; abel
    rw [hz_eq, map_sub, ContinuousLinearEquiv.apply_symm_apply]
  have hw_last : w (Fin.last d) = 0 := by
    simp [w, PiLp.sub_apply, PiLp.smul_apply, paraboloidNormalRaw_last]
  have hw_cast : ∀ i : Fin d, |w (Fin.castSucc i)| ≤ ρ⁻¹ := fun i ↦ by
    have heq : w (Fin.castSucc i) = parabolicShearCLE c z (Fin.castSucc i) := by
      simp only [w, PiLp.sub_apply, PiLp.smul_apply, paraboloidNormalRaw_castSucc,
        parabolicShearCLE_castSucc, smul_eq_mul]
      ring
    rw [heq, hSz, PiLp.sub_apply]
    simp only [Fin.lastCases_castSucc]
    have hi := hx.1 i
    rw [abs_le]
    constructor <;> linarith
  have hw_norm : ‖w‖ ≤ ((d + 1 : ℕ) : ℝ) * ρ⁻¹ := by
    have hρinv_nn : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ.le
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_castSucc,
      hw_last, norm_zero, zero_pow two_ne_zero, add_zero]
    have hsum : ∑ i : Fin d, ‖w (Fin.castSucc i)‖ ^ 2 ≤ (d : ℝ) * (ρ⁻¹) ^ 2 := by
      calc ∑ i : Fin d, ‖w (Fin.castSucc i)‖ ^ 2
          ≤ ∑ _i : Fin d, (ρ⁻¹) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (w (Fin.castSucc i))]) (hw_cast i)
        _ = (d : ℝ) * (ρ⁻¹) ^ 2 := by simp
    have hd_le : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) d]
    calc ∑ i : Fin d, ‖w (Fin.castSucc i)‖ ^ 2 ≤ (d : ℝ) * (ρ⁻¹) ^ 2 := hsum
      _ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 * (ρ⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right hd_le (sq_nonneg _)
      _ = (((d + 1 : ℕ) : ℝ) * ρ⁻¹) ^ 2 := by ring
  calc ‖z - ⟪z, pbdNormal c⟫_ℝ • pbdNormal c‖
      ≤ ‖z - (z (Fin.last d) * s) • pbdNormal c‖ :=
        norm_sub_inner_smul_le z (pbdNormal c) (norm_pbdNormal c) _
    _ = ‖w‖ := by rw [ht_eq]
    _ ≤ ((d + 1 : ℕ) : ℝ) * ρ⁻¹ := hw_norm

/-- Any two points in the same `shearedBox c c_Q ρ m` have `parabolicRescaleCLE` distance at most
`d + 1`. -/
lemma norm_parabolicRescaleCLE_sub_le_of_mem_shearedBox {d : ℕ} (c : Fin d → ℝ)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) {ρ : ℝ} (hρ : 0 < ρ) (m : Fin d → ℤ)
    {x x' : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ shearedBox c c_Q ρ m) (hx' : x' ∈ shearedBox c c_Q ρ m) :
    ‖parabolicRescaleCLE c hρ.ne' (x - x')‖ ≤ ((d + 1 : ℕ) : ℝ) := by
  have hsub : x - x' = (x - c_Q) - (x' - c_Q) := by abel
  have hcoord : ∀ j : Fin (d + 1), |parabolicRescaleCLE c hρ.ne' (x - x') j| ≤ 1 := by
    intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [parabolicRescaleCLE_last, abs_mul, abs_of_pos (pow_pos hρ 2)]
      have h1 := hx.2
      have h2 := hx'.2
      simp only [parabolicShearCLE_last, PiLp.sub_apply] at h1 h2
      have hdiff : |x (Fin.last d) - x' (Fin.last d)| ≤ (ρ ^ 2)⁻¹ := by
        rw [abs_le]; constructor <;> linarith
      calc ρ ^ 2 * |x (Fin.last d) - x' (Fin.last d)|
          ≤ ρ ^ 2 * (ρ ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hdiff (pow_pos hρ 2).le
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hρ.ne')
    · have heq : parabolicRescaleCLE c hρ.ne' (x - x') (Fin.castSucc i) =
          ρ * (parabolicShearCLE c (x - c_Q) (Fin.castSucc i) -
            parabolicShearCLE c (x' - c_Q) (Fin.castSucc i)) := by
        rw [parabolicRescaleCLE_castSucc]
        simp only [parabolicShearCLE_castSucc, PiLp.sub_apply]
        ring
      rw [heq, abs_mul, abs_of_pos hρ]
      have h1 := hx.1 i
      have h2 := hx'.1 i
      have hdiff : |parabolicShearCLE c (x - c_Q) (Fin.castSucc i) -
          parabolicShearCLE c (x' - c_Q) (Fin.castSucc i)| ≤ ρ⁻¹ := by
        rw [abs_le]; constructor <;> linarith
      calc ρ * |parabolicShearCLE c (x - c_Q) (Fin.castSucc i) -
            parabolicShearCLE c (x' - c_Q) (Fin.castSucc i)|
          ≤ ρ * ρ⁻¹ := mul_le_mul_of_nonneg_left hdiff hρ.le
        _ = 1 := mul_inv_cancel₀ hρ.ne'
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Nat.cast_nonneg _)]
  calc ∑ j : Fin (d + 1), ‖parabolicRescaleCLE c hρ.ne' (x - x') j‖ ^ 2
      ≤ ∑ _j : Fin (d + 1), (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (parabolicRescaleCLE c hρ.ne' (x - x') j)])
          (hcoord j)
    _ = ((d + 1 : ℕ) : ℝ) := by simp
    _ ≤ ((d + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
        nlinarith

end ShearedBox

/-! ### Bourgain–Demeter Ball Inflation Lemma -/

section BallInflationMain

/-- Weighted discrete Jensen inequality in `ℝ≥0∞`: for `r ≥ 1` and finite weights `a i` with
`a i = 0 → g i = 0`, `(∑ g i)^r ≤ (∑ a i)^(r - 1) * ∑ (a i)^(1 - r) * (g i)^r`. -/
lemma finset_sum_rpow_le_weighted_jensen {ι : Type*} (s : Finset ι) (g a : ι → ℝ≥0∞)
    {r : ℝ} (hr : 1 ≤ r) (ha_ne_top : ∀ i ∈ s, a i ≠ ∞)
    (hzero : ∀ i ∈ s, a i = 0 → g i = 0) :
    (∑ i ∈ s, g i) ^ r ≤
      (∑ i ∈ s, a i) ^ (r - 1) *
        ∑ i ∈ s, (if a i = 0 then 0 else a i ^ (1 - r) * g i ^ r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp only [sub_self, ENNReal.rpow_zero, ENNReal.rpow_one, one_mul]
    exact le_of_eq (Finset.sum_congr rfl fun i hi ↦ by
      by_cases hai : a i = 0
      · simp [hai, hzero i hi hai]
      · simp [hai])
  have hr0 : 0 < r := zero_lt_one.trans hr_gt
  have hrm1 : 0 < r - 1 := sub_pos.2 hr_gt
  set q : ℝ := r / (r - 1)
  have hq0 : 0 < q := div_pos hr0 hrm1
  have hconj : Real.HolderConjugate r q :=
    Real.holderConjugate_iff.2 ⟨hr_gt, by simp only [q]; field_simp [hr0.ne', hrm1.ne']; ring⟩
  let v : ι → ℝ≥0∞ := fun i ↦ if a i = 0 then 0 else a i ^ (1 / r - 1) * g i
  let u : ι → ℝ≥0∞ := fun i ↦ if a i = 0 then 0 else a i ^ (1 - 1 / r)
  have hvu : ∑ i ∈ s, g i = ∑ i ∈ s, v i * u i :=
    Finset.sum_congr rfl fun i hi ↦ by
      by_cases hai : a i = 0
      · simp [v, u, hai, hzero i hi hai]
      · simp only [v, u, hai, ↓reduceIte]
        calc g i = 1 * g i := (one_mul _).symm
          _ = a i ^ ((1 / r - 1) + (1 - 1 / r)) * g i := by
              rw [show (1 / r - 1) + (1 - 1 / r) = 0 by ring, ENNReal.rpow_zero]
          _ = (a i ^ (1 / r - 1) * a i ^ (1 - 1 / r)) * g i := by
              rw [ENNReal.rpow_add _ _ hai (ha_ne_top i hi)]
          _ = a i ^ (1 / r - 1) * g i * a i ^ (1 - 1 / r) := by ring
  have hvr : ∀ i ∈ s, v i ^ r = if a i = 0 then 0 else a i ^ (1 - r) * g i ^ r := fun i _ ↦ by
    by_cases hai : a i = 0
    · simp [v, hai, ENNReal.zero_rpow_of_pos hr0]
    · simp only [v, hai, ↓reduceIte, ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul]
      congr 2
      field_simp [hr0.ne']
  have huq : ∀ i ∈ s, u i ^ q = a i := fun i _ ↦ by
    by_cases hai : a i = 0
    · simp [u, hai, ENNReal.zero_rpow_of_pos hq0]
    · simp only [u, hai, ↓reduceIte, ← ENNReal.rpow_mul]
      have hexp : (1 - 1 / r) * q = 1 := by
        simp only [q]; field_simp [hr0.ne', hrm1.ne']
      rw [hexp, ENNReal.rpow_one]
  have hhold := ENNReal.inner_le_Lp_mul_Lq s v u hconj
  calc (∑ i ∈ s, g i) ^ r
      = (∑ i ∈ s, v i * u i) ^ r := by rw [hvu]
    _ ≤ ((∑ i ∈ s, v i ^ r) ^ (1 / r) * (∑ i ∈ s, u i ^ q) ^ (1 / q)) ^ r :=
        ENNReal.rpow_le_rpow hhold hr0.le
    _ = (∑ i ∈ s, v i ^ r) ^ ((1 / r) * r) * (∑ i ∈ s, u i ^ q) ^ ((1 / q) * r) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    _ = (∑ i ∈ s, a i) ^ (r - 1) *
          ∑ i ∈ s, (if a i = 0 then 0 else a i ^ (1 - r) * g i ^ r) := by
        have h1 : (1 / r) * r = 1 := one_div_mul_cancel hr0.ne'
        have h2 : (1 / q) * r = r - 1 := by
          simp only [q]; field_simp [hr0.ne', hrm1.ne']
        rw [h1, h2, ENNReal.rpow_one, mul_comm]
        congr 1
        · exact congrArg (· ^ (r - 1)) (Finset.sum_congr rfl huq)
        · exact Finset.sum_congr rfl hvr

/-- Transversality constant for unit paraboloid normals derived from simplex transversality `ν`. -/
noncomputable def paraboloidNormalTransConst (d : ℕ) (ν : ℝ) : ℝ :=
  ((2 : ℝ) ^ d / (1 + 4 * (d : ℝ)) ^ (((d + 1 : ℕ) : ℝ) / 2)) * ν

/-- Positivity of `paraboloidNormalTransConst d ν` for `ν > 0`. -/
lemma paraboloidNormalTransConst_pos (d : ℕ) {ν : ℝ} (hν : 0 < ν) :
    0 < paraboloidNormalTransConst d ν := by
  simp only [paraboloidNormalTransConst]
  positivity

/-- Specialization of `multilinearKakeya_euclid_radius` in ambient dimension `d + 1` to
`ℕ`-indexed tube families, fixing the universe level for `pbdKakeyaConst`. -/
lemma multilinearKakeya_euclid_radius_nat {d : ℕ} (hd : 1 ≤ d) {ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (r S : ℝ), 0 < r → 1 ≤ S →
      ∀ (x₀ : EuclideanSpace ℝ (Fin (d + 1))) (s : Fin (d + 1) → Finset ℕ)
        (a v : Fin (d + 1) → ℕ → EuclideanSpace ℝ (Fin (d + 1)))
        (c : Fin (d + 1) → ℕ → ℝ≥0∞),
        (∀ j, ∀ i ∈ s j, ‖v j i‖ = 1) →
        (∀ f : Fin (d + 1) → ℕ, (∀ j, f j ∈ s j) →
          ν ≤ |(dirMatrix (fun j ↦ v j (f j))).det|) →
        ∫⁻ x in Metric.closedBall x₀ (r * S),
            ∏ j : Fin (d + 1),
              (∑ i ∈ s j, c j i * (euclidTube (a j i) (v j i) r).indicator 1 x) ^
                (1 / (d : ℝ)) ∂volume ≤
          ENNReal.ofReal (r ^ (d + 1) * C * S ^ ε) *
            ∏ j : Fin (d + 1), (∑ i ∈ s j, c j i) ^ (1 / (d : ℝ)) := by
  obtain ⟨C, hC, hmk⟩ := multilinearKakeya_euclid_radius (d := d + 1) (by omega) hν hε
  refine ⟨C, hC, fun r S hr hS x₀ s a v c hv hdet ↦ ?_⟩
  have hsub : ((d + 1 : ℕ) : ℝ) - 1 = (d : ℝ) := by push_cast; ring
  simpa only [hsub] using hmk r S hr hS x₀ s a v c hv hdet

/-- Positive constant chosen from `multilinearKakeya_euclid_radius` in ambient dimension `d + 1`,
with default `0` outside the valid parameter domain `1 ≤ d`, `0 < ν`, `0 < ε`. -/
noncomputable def pbdKakeyaConst (d : ℕ) (ν ε : ℝ) : ℝ :=
  if h : 1 ≤ d ∧ 0 < ν ∧ 0 < ε then
    Classical.choose (multilinearKakeya_euclid_radius_nat h.1 h.2.1 h.2.2)
  else 0

/-- Constant in `ballInflation_smoothed` (depends only on `d, E, r, ν, ε`). -/
noncomputable def ballInflationSmoothedConst (d : ℕ) (E r ν ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E * r * ((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
    max 1 (ENNReal.ofReal (pbdKakeyaConst d (paraboloidNormalTransConst d ν) ε)) *
    ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ (d + 1))

/-- Finiteness of the smoothed ball-inflation constant `ballInflationSmoothedConst`. -/
lemma ballInflationSmoothedConst_ne_top (d : ℕ) (E r ν ε : ℝ) :
    ballInflationSmoothedConst d E r ν ε ≠ ∞ :=
  ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (max_lt ENNReal.one_lt_top ENNReal.ofReal_lt_top).ne)
    ENNReal.ofReal_ne_top

/-- Nonvanishing of the smoothed ball-inflation constant `ballInflationSmoothedConst`. -/
lemma ballInflationSmoothedConst_ne_zero (d : ℕ) (E r ν ε : ℝ) :
    ballInflationSmoothedConst d E r ν ε ≠ 0 := by
  have h1 : (0 : ℝ) <
      (1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E * r * ((d + 1 : ℕ) : ℝ) / (d : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have h2 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ (d + 1) := by positivity
  simp only [ballInflationSmoothedConst]
  refine mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 h1).ne' ?_)
    (ENNReal.ofReal_pos.2 h2).ne'
  exact (zero_lt_one.trans_le (le_max_left 1 _)).ne'

/-- **Bourgain–Demeter Ball Inflation Lemma for smoothed cap majorants** (`G_τ`):
for `d ≥ 1`, `r ≥ 1`, `E ≥ 0`, `ν > 0`, `ε > 0`, `0 < ρ ≤ 1`, and `ν`-transverse families `s j`
of caps with `c τ ∈ [-1, 1]^d`, the `(r / d)`-moment on `Q = euclidCube c_Q (ρ⁻²)` is bounded
by the `L^r` moments on the enlarged cube `17 Q`. -/
theorem ballInflation_smoothed {d : ℕ} (hd : 1 ≤ d) {E r ν ε ρ : ℝ}
    (hE : 0 ≤ E) (hr : 1 ≤ r) (hν : 0 < ν) (hε : 0 < ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {α : Type*} (s : Fin (d + 1) → Finset α)
    (c : α → Fin d → ℝ) (hc : ∀ j, ∀ τ ∈ s j, ∀ i : Fin d, |c τ i| ≤ 1)
    (htrans : ∀ τ : Fin (d + 1) → α, (∀ j, τ j ∈ s j) →
      ν ≤ |Matrix.det (fun i j : Fin d ↦ c (τ j.succ) i - c (τ 0) i)|)
    (f : α → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (hf : ∀ j, ∀ τ ∈ s j, AEStronglyMeasurable (f τ) volume)
    (c_Q : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫⁻ x in euclidCube c_Q ((ρ ^ 2)⁻¹),
        (∏ j : Fin (d + 1), ∑ τ ∈ s j, smoothedCapMajorant E (c τ) hρ0 (f τ) x) ^
          (r / (d : ℝ)) ≤
      ballInflationSmoothedConst d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
        ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j,
          (∫⁻ y in euclidCube (c_Q - (7 * (ρ ^ 2)⁻¹) • euclidOnes (d + 1))
              (17 * (ρ ^ 2)⁻¹),
            smoothedCapMajorant E (c τ) hρ0 (f τ) y ^ r) ^ (1 / r)) ^ (r / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hRpos : 0 < (ρ ^ 2)⁻¹ := inv_pos.2 (pow_pos hρ0 2)
  set Q : Set (EuclideanSpace ℝ (Fin (d + 1))) := euclidCube c_Q ((ρ ^ 2)⁻¹)
  set Q17 : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    euclidCube (c_Q - (7 * (ρ ^ 2)⁻¹) • euclidOnes (d + 1)) (17 * (ρ ^ 2)⁻¹)
  let G : α → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
    fun τ x ↦ smoothedCapMajorant E (c τ) hρ0 (f τ) x
  let A : α → ℝ≥0∞ := fun τ ↦ (∫⁻ y in Q17, G τ y ^ r) ^ (1 / r)
  set C2 : ℝ≥0∞ := ENNReal.ofReal ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E))
  have hG_tube : ∀ j, ∀ τ ∈ s j, ∀ m ∈ shearedBoxFinset d ρ,
      ∀ x ∈ shearedBox (c τ) c_Q ρ m, ∀ y ∈ shearedBox (c τ) c_Q ρ m,
        G τ x ≤ C2 * G τ y := fun j τ _ m _ x hx y hy ↦
    smoothedCapMajorant_tube_const hE (c τ) hρ0 (f τ)
      (norm_parabolicRescaleCLE_sub_le_of_mem_shearedBox (c τ) c_Q hρ0 m hx hy)
  have hzero_on_Q : ∀ j, ∀ τ ∈ s j, A τ = 0 → ∀ x ∈ Q, G τ x = 0 := by
    intro j τ hτ hA0 x hxQ
    have hI0 : ∫⁻ y in Q17, G τ y ^ r = 0 := by
      by_contra hne
      have hpos : 0 < A τ := ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hne) (by positivity)
      exact hpos.ne' hA0
    have hx_cov := euclidCube_subset_biUnion_shearedBox (hc j τ hτ) c_Q hρ0 hxQ
    rcases Set.mem_iUnion₂.1 hx_cov with ⟨m, hm, hxm⟩
    have hbox_sub : shearedBox (c τ) c_Q ρ m ⊆ Q17 :=
      shearedBox_subset_enlargedCube (hc j τ hτ) c_Q hρ0 hρ1 hm
    have hbox_int : ∫⁻ y in shearedBox (c τ) c_Q ρ m, G τ y ^ r = 0 :=
      nonpos_iff_eq_zero.1 ((lintegral_mono_set hbox_sub).trans_eq hI0)
    have hpt : volume (shearedBox (c τ) c_Q ρ m) * G τ x ^ r ≤
        C2 ^ r * ∫⁻ y in shearedBox (c τ) c_Q ρ m, G τ y ^ r := by
      calc volume (shearedBox (c τ) c_Q ρ m) * G τ x ^ r
          = ∫⁻ _y in shearedBox (c τ) c_Q ρ m, G τ x ^ r := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ y in shearedBox (c τ) c_Q ρ m, C2 ^ r * G τ y ^ r := by
            refine setLIntegral_mono' (measurableSet_shearedBox (c τ) c_Q ρ m) fun y hy ↦ ?_
            rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
            exact ENNReal.rpow_le_rpow (hG_tube j τ hτ m hm x hxm y hy) hr0.le
        _ = C2 ^ r * ∫⁻ y in shearedBox (c τ) c_Q ρ m, G τ y ^ r :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
    rw [hbox_int, mul_zero, nonpos_iff_eq_zero, volume_shearedBox (c τ) c_Q hρ0 m,
      mul_eq_zero] at hpt
    have hvol_ne : ENNReal.ofReal ((ρ ^ (d + 2))⁻¹) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos hρ0 (d + 2)))).ne'
    have hGr0 : G τ x ^ r = 0 := hpt.resolve_left hvol_ne
    by_contra hGne
    exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hGne) hr0.le).ne' hGr0
  -- Edge case 1: some factor `∑ τ ∈ s j, A τ` vanishes
  by_cases hsome0 : ∃ j : Fin (d + 1), ∑ τ ∈ s j, A τ = 0
  · rcases hsome0 with ⟨j₀, hj₀⟩
    have hA0 : ∀ τ ∈ s j₀, A τ = 0 := fun τ hτ ↦
      nonpos_iff_eq_zero.1 ((Finset.single_le_sum (fun _ _ ↦ zero_le) hτ).trans_eq hj₀)
    have hzero_int : ∫⁻ x in Q,
        (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) = 0 := by
      refine (setLIntegral_eq_zero_iff' (measurableSet_euclidCube c_Q ((ρ ^ 2)⁻¹)) ?_).2 ?_
      · exact ((Finset.measurable_prod _ fun j _ ↦ Finset.measurable_sum _ fun τ hτ ↦
          measurable_smoothedCapMajorant E (c τ) hρ0 (hf j τ hτ)).pow_const _).aemeasurable
      · filter_upwards with x hxQ
        have hsum0 : ∑ τ ∈ s j₀, G τ x = 0 :=
          Finset.sum_eq_zero fun τ hτ ↦ hzero_on_Q j₀ τ hτ (hA0 τ hτ) x hxQ
        have hprod0 : ∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) hsum0
        rw [hprod0, ENNReal.zero_rpow_of_pos (div_pos hr0 hd_pos)]
    rw [hzero_int]
    exact zero_le
  push Not at hsome0
  -- Edge case 2: some `A τ = ∞` while every `∑ τ ∈ s j, A τ ≠ 0`
  by_cases hsomeTop : ∃ j : Fin (d + 1), ∃ τ ∈ s j, A τ = ∞
  · rcases hsomeTop with ⟨j₀, τ₀, hτ₀, hAtop⟩
    have hsum_top : ∑ τ ∈ s j₀, A τ = ∞ :=
      top_unique (hAtop ▸ Finset.single_le_sum (fun _ _ ↦ zero_le) hτ₀)
    have hprod_top : ∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ = ∞ := by
      have hsplit : ∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ =
          (∑ τ ∈ s j₀, A τ) * ∏ j ∈ Finset.univ.erase j₀, ∑ τ ∈ s j, A τ :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)).symm
      rw [hsplit, hsum_top, ENNReal.top_mul]
      exact Finset.prod_ne_zero_iff.2 fun j _ ↦ hsome0 j
    have hrhs_top : ballInflationSmoothedConst d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
        ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (r / (d : ℝ)) = ∞ := by
      rw [hprod_top, ENNReal.top_rpow_of_pos (div_pos hr0 hd_pos)]
      refine ENNReal.mul_top (mul_ne_zero (mul_ne_zero
        (ballInflationSmoothedConst_ne_zero d E r ν ε)
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (inv_pos.2 hρ0) ε)).ne')
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (pow_pos hρ0 2) _)).ne')
    rw [hrhs_top]
    exact le_top
  push Not at hsomeTop
  -- Main case: `A τ ≠ ∞` for all `j`, `τ ∈ s j`
  let Gt : α → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
    fun τ x ↦ if A τ = 0 then 0 else A τ ^ (1 - r) * G τ x ^ r
  have hGt_int : ∀ j, ∀ τ ∈ s j, ∫⁻ y in Q17, Gt τ y = A τ := by
    intro j τ hτ
    by_cases hA0 : A τ = 0
    · simp [Gt, hA0]
    · simp only [Gt, hA0, ↓reduceIte]
      have hAr : ∫⁻ y in Q17, G τ y ^ r = A τ ^ r := by
        simp only [A, ← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      have hfin' : A τ ^ (1 - r) ≠ ∞ := by
        by_cases h1r : 0 ≤ 1 - r
        · exact ENNReal.rpow_ne_top_of_nonneg h1r (hsomeTop j τ hτ)
        · exact ENNReal.rpow_ne_top_of_ne_zero hA0 (hsomeTop j τ hτ)
      rw [lintegral_const_mul' _ _ hfin', hAr, ← ENNReal.rpow_add _ _ hA0 (hsomeTop j τ hτ),
        show (1 - r) + r = 1 by ring, ENNReal.rpow_one]
  -- Build Kakeya tube collection indexed by `α × (Fin d → ℤ)`
  let s' : Fin (d + 1) → Finset (α × (Fin d → ℤ)) :=
    fun j ↦ s j ×ˢ shearedBoxFinset d ρ
  let a' : Fin (d + 1) → (α × (Fin d → ℤ)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun _ t ↦ shearedBoxAnchor (c t.1) c_Q ρ t.2
  let v' : Fin (d + 1) → (α × (Fin d → ℤ)) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun _ t ↦ pbdNormal (c t.1)
  let wE : (α × (Fin d → ℤ)) → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (ρ ^ (d + 2)) * ∫⁻ y in shearedBox (c t.1) c_Q ρ t.2, Gt t.1 y
  have hwE_ne_top : ∀ j, ∀ t ∈ s' j, wE t ≠ ∞ := fun j t ht ↦ by
    rcases Finset.mem_product.1 ht with ⟨hτ, hm⟩
    have hsub := shearedBox_subset_enlargedCube (hc j t.1 hτ) c_Q hρ0 hρ1 hm
    have hle : ∫⁻ y in shearedBox (c t.1) c_Q ρ t.2, Gt t.1 y ≤ A t.1 :=
      (lintegral_mono_set hsub).trans_eq (hGt_int j t.1 hτ)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (lt_of_le_of_lt hle (lt_top_iff_ne_top.2 (hsomeTop j t.1 hτ))).ne
  let w' : Fin (d + 1) → (α × (Fin d → ℤ)) → ℝ≥0 := fun _ t ↦ (wE t).toNNReal
  have hw'_coe : ∀ j, ∀ t ∈ s' j, (w' j t : ℝ≥0∞) = wE t := fun j t ht ↦
    ENNReal.coe_toNNReal (hwE_ne_top j t ht)
  -- Pointwise domination `∑ τ ∈ s j, Gt τ x ≤ C2 ^ r * tubeS j x` for `x ∈ Q`
  set r_tube : ℝ := ((d + 1 : ℕ) : ℝ) * ρ⁻¹
  let tubeS : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
    fun j x ↦ ∑ t ∈ s' j, (w' j t : ℝ≥0∞) * (euclidTube (a' j t) (v' j t) r_tube).indicator 1 x
  have hGt_le_tube : ∀ j, ∀ x ∈ Q, ∑ τ ∈ s j, Gt τ x ≤ C2 ^ r * tubeS j x := by
    intro j x hxQ
    simp only [tubeS, s', Finset.mul_sum, Finset.sum_product]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    have hx_cov := euclidCube_subset_biUnion_shearedBox (hc j τ hτ) c_Q hρ0 hxQ
    rcases Set.mem_iUnion₂.1 hx_cov with ⟨m₀, hm₀, hxm₀⟩
    have hbox_tube : x ∈ euclidTube (a' j (τ, m₀)) (v' j (τ, m₀)) r_tube :=
      shearedBox_subset_euclidTube (c τ) c_Q hρ0 m₀ hxm₀
    have hGt_tube_m : ∀ y ∈ shearedBox (c τ) c_Q ρ m₀, Gt τ x ≤ C2 ^ r * Gt τ y := by
      intro y hy
      by_cases hA0 : A τ = 0
      · simp [Gt, hA0]
      · simp only [Gt, hA0, ↓reduceIte]
        calc A τ ^ (1 - r) * G τ x ^ r
            ≤ A τ ^ (1 - r) * (C2 ^ r * G τ y ^ r) := by
              refine mul_le_mul_right ?_ _
              rw [← ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
              exact ENNReal.rpow_le_rpow (hG_tube j τ hτ m₀ hm₀ x hxm₀ y hy) hr0.le
          _ = C2 ^ r * (A τ ^ (1 - r) * G τ y ^ r) := by ring
    have hGt_le_w : Gt τ x ≤ C2 ^ r * (w' j (τ, m₀) : ℝ≥0∞) := by
      have hmul : volume (shearedBox (c τ) c_Q ρ m₀) * Gt τ x ≤
          C2 ^ r * ∫⁻ y in shearedBox (c τ) c_Q ρ m₀, Gt τ y := by
        calc volume (shearedBox (c τ) c_Q ρ m₀) * Gt τ x
            = ∫⁻ _y in shearedBox (c τ) c_Q ρ m₀, Gt τ x := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ y in shearedBox (c τ) c_Q ρ m₀, C2 ^ r * Gt τ y :=
              setLIntegral_mono' (measurableSet_shearedBox (c τ) c_Q ρ m₀) hGt_tube_m
          _ = C2 ^ r * ∫⁻ y in shearedBox (c τ) c_Q ρ m₀, Gt τ y :=
              lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
      rw [volume_shearedBox (c τ) c_Q hρ0 m₀] at hmul
      have hcan : ENNReal.ofReal (ρ ^ (d + 2)) * ENNReal.ofReal ((ρ ^ (d + 2))⁻¹) = 1 := by
        rw [← ENNReal.ofReal_mul (pow_pos hρ0 (d + 2)).le,
          mul_inv_cancel₀ (pow_ne_zero (d + 2) hρ0.ne'), ENNReal.ofReal_one]
      calc Gt τ x
          = ENNReal.ofReal (ρ ^ (d + 2)) *
              (ENNReal.ofReal ((ρ ^ (d + 2))⁻¹) * Gt τ x) := by
            rw [← mul_assoc, hcan, one_mul]
        _ ≤ ENNReal.ofReal (ρ ^ (d + 2)) *
              (C2 ^ r * ∫⁻ y in shearedBox (c τ) c_Q ρ m₀, Gt τ y) :=
            mul_le_mul_right hmul _
        _ = C2 ^ r * wE (τ, m₀) := by simp only [wE]; ring
        _ = C2 ^ r * (w' j (τ, m₀) : ℝ≥0∞) := by
            rw [hw'_coe j (τ, m₀) (Finset.mem_product.2 ⟨hτ, hm₀⟩)]
    calc Gt τ x ≤ C2 ^ r * (w' j (τ, m₀) : ℝ≥0∞) := hGt_le_w
      _ = C2 ^ r * ((w' j (τ, m₀) : ℝ≥0∞) *
            (euclidTube (a' j (τ, m₀)) (v' j (τ, m₀)) r_tube).indicator 1 x) := by
          rw [Set.indicator_of_mem hbox_tube, Pi.one_apply, mul_one]
      _ ≤ ∑ m ∈ shearedBoxFinset d ρ,
            C2 ^ r * ((w' j (τ, m) : ℝ≥0∞) *
              (euclidTube (a' j (τ, m)) (v' j (τ, m)) r_tube).indicator 1 x) :=
          Finset.single_le_sum
            (f := fun m ↦ C2 ^ r * ((w' j (τ, m) : ℝ≥0∞) *
              (euclidTube (a' j (τ, m)) (v' j (τ, m)) r_tube).indicator 1 x))
            (fun _ _ ↦ zero_le) hm₀
  -- Total weight bound `∑ t ∈ s' j, w' j t ≤ ρ^(d+2) * ∑ τ ∈ s j, A τ`
  have hw_sum : ∀ j : Fin (d + 1),
      ∑ t ∈ s' j, (w' j t : ℝ≥0∞) ≤
        ENNReal.ofReal (ρ ^ (d + 2)) * ∑ τ ∈ s j, A τ := by
    intro j
    rw [Finset.sum_congr rfl fun t ht ↦ hw'_coe j t ht]
    simp only [s', wE]
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    have hdisj : Set.PairwiseDisjoint (shearedBoxFinset d ρ : Set (Fin d → ℤ))
        (shearedBox (c τ) c_Q ρ) := fun m₁ _ m₂ _ hne ↦
      pairwise_disjoint_shearedBox (c τ) c_Q hρ0 hne
    dsimp only
    rw [← lintegral_biUnion_finset hdisj (fun m _ ↦ measurableSet_shearedBox (c τ) c_Q ρ m)]
    have hsub : (⋃ m ∈ shearedBoxFinset d ρ, shearedBox (c τ) c_Q ρ m) ⊆ Q17 :=
      Set.iUnion₂_subset fun m hm ↦
        shearedBox_subset_enlargedCube (hc j τ hτ) c_Q hρ0 hρ1 hm
    exact (lintegral_mono_set hsub).trans_eq (hGt_int j τ hτ)
  -- Apply `multilinearKakeya_euclid_radius` on `Metric.closedBall c_Q (r_tube * ρ⁻¹) ⊇ Q`
  have hr_tube_pos : 0 < r_tube := mul_pos (Nat.cast_pos.2 (Nat.succ_pos d)) (inv_pos.2 hρ0)
  have hS_ge1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ0).2 hρ1
  have hQ_sub : Q ⊆ Metric.closedBall c_Q (r_tube * ρ⁻¹) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hnorm := norm_sub_le_dim_mul_of_mem_euclidCube (inv_nonneg.2 (sq_nonneg ρ)) hx
    have hrad : ((d + 1 : ℕ) : ℝ) * (ρ ^ 2)⁻¹ = r_tube * ρ⁻¹ := by
      simp only [r_tube]; field_simp [hρ0.ne']
    exact hnorm.trans_eq hrad
  have hparam : 1 ≤ d ∧ 0 < paraboloidNormalTransConst d ν ∧ 0 < ε :=
    ⟨hd, paraboloidNormalTransConst_pos d hν, hε⟩
  have hspec := Classical.choose_spec
    (multilinearKakeya_euclid_radius_nat hparam.1 hparam.2.1 hparam.2.2)
  have hC_eq : Classical.choose
      (multilinearKakeya_euclid_radius_nat hparam.1 hparam.2.1 hparam.2.2) =
      pbdKakeyaConst d (paraboloidNormalTransConst d ν) ε := by
    rw [pbdKakeyaConst, dite_eq_left_of_eq_true (eq_true hparam)]
  have hC_pos : 0 < pbdKakeyaConst d (paraboloidNormalTransConst d ν) ε := hC_eq ▸ hspec.1
  let e : ∀ j : Fin (d + 1), {t // t ∈ s' j} ≃ Fin (s' j).card := fun j ↦ (s' j).equivFin
  let sN : Fin (d + 1) → Finset ℕ := fun j ↦ Finset.range (s' j).card
  let aN : Fin (d + 1) → ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun j k ↦
    if hk : k < (s' j).card then a' j ((e j).symm ⟨k, hk⟩).1 else 0
  let vN : Fin (d + 1) → ℕ → EuclideanSpace ℝ (Fin (d + 1)) := fun j k ↦
    if hk : k < (s' j).card then v' j ((e j).symm ⟨k, hk⟩).1 else 0
  let wN : Fin (d + 1) → ℕ → ℝ≥0∞ := fun j k ↦
    if hk : k < (s' j).card then (w' j ((e j).symm ⟨k, hk⟩).1 : ℝ≥0∞) else 0
  have hsum_range : ∀ (j : Fin (d + 1)) (F : (α × (Fin d → ℤ)) → ℝ≥0∞),
      ∑ k ∈ sN j, (if hk : k < (s' j).card then F ((e j).symm ⟨k, hk⟩).1 else 0) =
        ∑ t ∈ s' j, F t := by
    intro j F
    rw [← Finset.sum_coe_sort (s' j) F,
      ← Equiv.sum_comp (e j).symm (fun u : {t // t ∈ s' j} ↦ F u.1),
      Finset.sum_fin_eq_sum_range]
  have hsum_tube : ∀ j x,
      ∑ k ∈ sN j, wN j k * (euclidTube (aN j k) (vN j k) r_tube).indicator 1 x = tubeS j x := by
    intro j x
    dsimp only [tubeS]
    rw [← hsum_range j (fun t ↦ (w' j t : ℝ≥0∞) *
      (euclidTube (a' j t) (v' j t) r_tube).indicator 1 x)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k < (s' j).card := Finset.mem_range.1 hk
    simp only [aN, vN, wN, hk', ↓reduceDIte]
  have hsum_w : ∀ j, ∑ k ∈ sN j, wN j k = ∑ t ∈ s' j, (w' j t : ℝ≥0∞) := fun j ↦
    hsum_range j (fun t ↦ (w' j t : ℝ≥0∞))
  have hmk_raw := hspec.2 r_tube ρ⁻¹ hr_tube_pos hS_ge1 c_Q sN aN vN wN
    (fun j k hk ↦ by
      have hk' : k < (s' j).card := Finset.mem_range.1 hk
      simp only [vN, v', hk', ↓reduceDIte, norm_pbdNormal])
    (fun f hf ↦ by
      have hf' : ∀ j, f j < (s' j).card := fun j ↦ Finset.mem_range.1 (hf j)
      let t : Fin (d + 1) → α × (Fin d → ℤ) := fun j ↦ ((e j).symm ⟨f j, hf' j⟩).1
      have ht : ∀ j, t j ∈ s' j := fun j ↦ ((e j).symm ⟨f j, hf' j⟩).2
      have ht1 : ∀ j, (t j).1 ∈ s j := fun j ↦ (Finset.mem_product.1 (ht j)).1
      have hv_eq : (fun j ↦ vN j (f j)) = fun j ↦ pbdNormal (c (t j).1) := by
        ext j i
        simp only [vN, v', t, hf' j, ↓reduceDIte]
      rw [hv_eq]
      have h1 := abs_det_paraboloidNormal_ge (fun j i ↦ hc j (t j).1 (ht1 j) i)
      have h2 := htrans (fun j ↦ (t j).1) ht1
      have hc0 : (0 : ℝ) ≤
          (2 : ℝ) ^ d / (1 + 4 * (d : ℝ)) ^ (((d + 1 : ℕ) : ℝ) / 2) := by positivity
      exact (mul_le_mul_of_nonneg_left h2 hc0).trans h1)
  have hmk : ∫⁻ x in Metric.closedBall c_Q (r_tube * ρ⁻¹),
      (∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ)) ≤
      ENNReal.ofReal (pbdKakeyaConst d (paraboloidNormalTransConst d ν) ε) *
        ENNReal.ofReal ((ρ⁻¹) ^ ε) * ENNReal.ofReal (r_tube ^ (d + 1)) *
        (∏ j : Fin (d + 1), ∑ t ∈ s' j, (w' j t : ℝ≥0∞)) ^ (1 / (d : ℝ)) := by
    rw [hC_eq] at hmk_raw
    have hlhs : (fun x ↦ (∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ))) =
        (fun x ↦ ∏ j : Fin (d + 1),
          (∑ k ∈ sN j, wN j k *
            (euclidTube (aN j k) (vN j k) r_tube).indicator 1 x) ^ (1 / (d : ℝ))) := by
      ext x
      rw [ENNReal.prod_rpow_of_nonneg (one_div_nonneg.2 hd_pos.le)]
      exact congrArg (· ^ _) (Finset.prod_congr rfl fun j _ ↦ (hsum_tube j x).symm)
    rw [hlhs]
    refine hmk_raw.trans_eq ?_
    rw [ENNReal.prod_rpow_of_nonneg (one_div_nonneg.2 hd_pos.le),
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr_tube_pos.le _) hC_pos.le),
      ENNReal.ofReal_mul (pow_nonneg hr_tube_pos.le _)]
    have hprod_w : ∏ j : Fin (d + 1), ∑ k ∈ sN j, wN j k =
        ∏ j : Fin (d + 1), ∑ t ∈ s' j, (w' j t : ℝ≥0∞) :=
      Finset.prod_congr rfl fun j _ ↦ hsum_w j
    rw [hprod_w]
    ring
  -- Combine weighted Jensen in `τ` with `multilinearKakeya_euclid_radius`
  have hC2_pow : (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) =
      ENNReal.ofReal
        ((1 + ((d + 1 : ℕ) : ℝ)) ^ (2 * E * r * ((d + 1 : ℕ) : ℝ) / (d : ℝ))) := by
    have hbase : 0 < 1 + ((d + 1 : ℕ) : ℝ) := by positivity
    simp only [C2]
    rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hbase _),
      ← Real.rpow_mul hbase.le]
    congr 2; ring
  have hpt_bound : ∀ x ∈ Q,
      (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) ≤
        (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
          (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) *
          (∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ)) := by
    intro x hxQ
    have hjensen : ∀ j : Fin (d + 1),
        (∑ τ ∈ s j, G τ x) ^ r ≤
          (∑ τ ∈ s j, A τ) ^ (r - 1) * (C2 ^ r * tubeS j x) :=
      fun j ↦ (finset_sum_rpow_le_weighted_jensen (s j) (fun τ ↦ G τ x) A hr
        (hsomeTop j) (fun τ hτ hA0 ↦ hzero_on_Q j τ hτ hA0 x hxQ)).trans
        (mul_le_mul_right (hGt_le_tube j x hxQ) _)
    have hprod_le : (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ r ≤
        (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (r - 1) *
          (C2 ^ r) ^ (d + 1) * ∏ j : Fin (d + 1), tubeS j x := by
      rw [← ENNReal.prod_rpow_of_nonneg hr0.le]
      calc ∏ j : Fin (d + 1), (∑ τ ∈ s j, G τ x) ^ r
          ≤ ∏ j : Fin (d + 1),
              ((∑ τ ∈ s j, A τ) ^ (r - 1) * (C2 ^ r * tubeS j x)) :=
            Finset.prod_le_prod fun j _ ↦ hjensen j
        _ = (∏ j : Fin (d + 1), (∑ τ ∈ s j, A τ) ^ (r - 1)) *
              ((∏ _j : Fin (d + 1), C2 ^ r) * ∏ j : Fin (d + 1), tubeS j x) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        _ = (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (r - 1) *
              (C2 ^ r) ^ (d + 1) * ∏ j : Fin (d + 1), tubeS j x := by
            rw [ENNReal.prod_rpow_of_nonneg (sub_nonneg.2 hr), Finset.prod_const,
              Finset.card_univ, Fintype.card_fin, mul_assoc]
    have hd_inv : 0 ≤ 1 / (d : ℝ) := one_div_nonneg.2 hd_pos.le
    calc (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ))
        = ((∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ r) ^ (1 / (d : ℝ)) := by
          rw [← ENNReal.rpow_mul, mul_one_div]
      _ ≤ ((∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (r - 1) *
            (C2 ^ r) ^ (d + 1) * ∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ)) :=
          ENNReal.rpow_le_rpow hprod_le hd_inv
      _ = (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
            (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) *
            (∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ)) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hd_inv, ENNReal.mul_rpow_of_nonneg _ _ hd_inv,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
            mul_one_div, mul_one_div]
  have hA_prod_ne_top : (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ≠ ∞ :=
    ENNReal.prod_ne_top fun j _ ↦ ENNReal.sum_ne_top.2 fun τ hτ ↦ hsomeTop j τ hτ
  have hpref_ne_top : (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
      (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ≠ ∞ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg (sub_nonneg.2 hr) hd_pos.le) hA_prod_ne_top)
      (hC2_pow ▸ ENNReal.ofReal_ne_top)
  have hρ_pow : ENNReal.ofReal (r_tube ^ (d + 1)) *
      (∏ _j : Fin (d + 1), ENNReal.ofReal (ρ ^ (d + 2))) ^ (1 / (d : ℝ)) =
      ENNReal.ofReal (((d + 1 : ℕ) : ℝ) ^ (d + 1)) *
        ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, mul_one_div,
      ENNReal.ofReal_rpow_of_pos (pow_pos hρ0 (d + 2))]
    simp only [r_tube, mul_pow]
    rw [ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _), mul_assoc,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hρ0.le) _)]
    congr 2
    rw [← Real.rpow_natCast ρ (d + 2), ← Real.rpow_mul hρ0.le,
      inv_pow, ← Real.rpow_natCast ρ (d + 1), ← Real.rpow_neg hρ0.le,
      ← Real.rpow_add hρ0, ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hρ0.le]
    congr 1
    push_cast
    field_simp [hd_pos.ne']
    ring
  have hA_exp : (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
      (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (1 / (d : ℝ)) =
      (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (r / (d : ℝ)) := by
    have hadd := ENNReal.rpow_add_of_nonneg (x := ∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ)
      ((r - 1) / (d : ℝ)) (1 / (d : ℝ))
      (div_nonneg (sub_nonneg.2 hr) hd_pos.le) (one_div_nonneg.2 hd_pos.le)
    rw [show (r - 1) / (d : ℝ) + 1 / (d : ℝ) = r / (d : ℝ) by ring] at hadd
    exact hadd.symm
  have hw_prod : (∏ j : Fin (d + 1), ∑ t ∈ s' j, (w' j t : ℝ≥0∞)) ^ (1 / (d : ℝ)) ≤
      (∏ _j : Fin (d + 1), ENNReal.ofReal (ρ ^ (d + 2))) ^ (1 / (d : ℝ)) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (1 / (d : ℝ)) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hd_pos.le),
      ← Finset.prod_mul_distrib]
    exact ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hw_sum j)
      (one_div_nonneg.2 hd_pos.le)
  calc ∫⁻ x in Q, (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ))
      ≤ ∫⁻ x in Q,
          ((∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
            (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
          (∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ)) :=
        setLIntegral_mono' (measurableSet_euclidCube c_Q ((ρ ^ 2)⁻¹)) hpt_bound
    _ = ((∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
          (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
        ∫⁻ x in Q, (∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ)) :=
        lintegral_const_mul' _ _ hpref_ne_top
    _ ≤ ((∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
          (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
        ∫⁻ x in Metric.closedBall c_Q (r_tube * ρ⁻¹),
          (∏ j : Fin (d + 1), tubeS j x) ^ (1 / (d : ℝ)) :=
        mul_le_mul_right (lintegral_mono_set hQ_sub) _
    _ ≤ ((∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
          (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
        (ENNReal.ofReal (pbdKakeyaConst d (paraboloidNormalTransConst d ν) ε) *
          ENNReal.ofReal ((ρ⁻¹) ^ ε) * ENNReal.ofReal (r_tube ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ t ∈ s' j, (w' j t : ℝ≥0∞)) ^ (1 / (d : ℝ))) :=
        mul_le_mul_right hmk _
    _ ≤ ((∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
          (C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
        (max 1 (ENNReal.ofReal (pbdKakeyaConst d (paraboloidNormalTransConst d ν) ε)) *
          ENNReal.ofReal ((ρ⁻¹) ^ ε) * ENNReal.ofReal (r_tube ^ (d + 1)) *
          ((∏ _j : Fin (d + 1), ENNReal.ofReal (ρ ^ (d + 2))) ^ (1 / (d : ℝ)) *
            (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (1 / (d : ℝ)))) := by
        refine mul_le_mul_right ?_ _
        exact mul_le_mul' (mul_le_mul_left (mul_le_mul_left (le_max_right 1 _) _) _) hw_prod
    _ = ((C2 ^ r) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) *
          max 1 (ENNReal.ofReal (pbdKakeyaConst d (paraboloidNormalTransConst d ν) ε))) *
        ENNReal.ofReal ((ρ⁻¹) ^ ε) *
        (ENNReal.ofReal (r_tube ^ (d + 1)) *
          (∏ _j : Fin (d + 1), ENNReal.ofReal (ρ ^ (d + 2))) ^ (1 / (d : ℝ))) *
        ((∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ ((r - 1) / (d : ℝ)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (1 / (d : ℝ))) := by ring
    _ = ballInflationSmoothedConst d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
          ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
          (∏ j : Fin (d + 1), ∑ τ ∈ s j, A τ) ^ (r / (d : ℝ)) := by
        rw [hC2_pow, hρ_pow, hA_exp]
        simp only [ballInflationSmoothedConst]; ring

/-- Constant in `ballInflation_weightedL2` (depends only on `d, E, r, ν, ε`). -/
noncomputable def ballInflationL2Const (d : ℕ) (E r ν ε : ℝ) : ℝ≥0∞ :=
  capMajorantL2Const d E ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
    ballInflationSmoothedConst d E r ν ε *
    (smoothedCapMajorantRpowConst d E r 17 *
      ENNReal.ofReal ((1 + 7 * ((d + 1 : ℕ) : ℝ)) ^ E)) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))

/-- Finiteness of `ballInflationL2Const d E r ν ε` for `d ≥ 1`, `E > d + 1`, and `r ≥ 1`. -/
lemma ballInflationL2Const_ne_top {d : ℕ} (hd : 1 ≤ d) {E r ν ε : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) (hr : 1 ≤ r) :
    ballInflationL2Const d E r ν ε ≠ ∞ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have h2E : ((d + 1 : ℕ) : ℝ) < 2 * E := by
    have h0 : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
    linarith
  have h1 : capMajorantL2Const d E ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (capMajorantL2Const_ne_top h2E)
  have h2 : (smoothedCapMajorantRpowConst d E r 17 *
      ENNReal.ofReal ((1 + 7 * ((d + 1 : ℕ) : ℝ)) ^ E)) ^
      (((d + 1 : ℕ) : ℝ) / (d : ℝ)) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (ENNReal.mul_ne_top (smoothedCapMajorantRpowConst_ne_top hE hr)
        ENNReal.ofReal_ne_top)
  exact ENNReal.mul_ne_top
    (ENNReal.mul_ne_top h1 (ballInflationSmoothedConst_ne_top d E r ν ε)) h2

/-- **Bourgain–Demeter Ball Inflation Lemma for weighted `L²` averages**:
for `d ≥ 1`, `E > d + 1`, `r ≥ 1`, `ν > 0`, `ε > 0`, `0 < ρ ≤ 1`, `ν`-transverse `ρ`-caps
`f τ ∈ fourierSupportedIn (S τ)` with centers `c τ ∈ [-1, 1]^d`, and any pairwise-disjoint
collection `ℬ` of `ρ⁻¹`-subcubes inside `Q = euclidCube c_Q (ρ⁻²)`:
```
|Q|⁻¹ ∑_{b ∈ ℬ} |B| (∏_j ∑_{τ ∈ s j} |B|⁻¹ ∫ ‖f_τ‖² w_{E, c_B, ρ⁻¹})^(r/d)
  ≤ C(d, E, r, ν, ε) · ρ^{-ε} ·
    (∏_j ∑_{τ ∈ s j} (|Q|⁻¹ ∫ ‖f_τ‖^{2r} w_{E, c_Q, ρ⁻²})^(1/r))^(r/d).
``` -/
theorem ballInflation_weightedL2 {d : ℕ} (hd : 1 ≤ d) {E r ν ε ρ : ℝ}
    (hE : ((d + 1 : ℕ) : ℝ) < E) (hr : 1 ≤ r) (hν : 0 < ν) (hε : 0 < ε)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {α : Type*} (s : Fin (d + 1) → Finset α)
    (c : α → Fin d → ℝ) (hc : ∀ j, ∀ τ ∈ s j, ∀ i : Fin d, |c τ i| ≤ 1)
    (htrans : ∀ τ : Fin (d + 1) → α, (∀ j, τ j ∈ s j) →
      ν ≤ |Matrix.det (fun i j : Fin d ↦ c (τ j.succ) i - c (τ 0) i)|)
    (S : α → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hS_proj : ∀ j, ∀ τ ∈ s j, ∀ ξ ∈ S τ, ∀ i : Fin d,
      |ξ (Fin.castSucc i) - c τ i| ≤ ρ)
    (hS_ht : ∀ j, ∀ τ ∈ s j, ∀ ξ ∈ S τ,
      |ξ (Fin.last d) - ∑ i : Fin d, (ξ (Fin.castSucc i)) ^ 2| ≤ ρ ^ 2)
    (f : α → EuclideanSpace ℝ (Fin (d + 1)) → ℂ)
    (hf : ∀ j, ∀ τ ∈ s j, f τ ∈ fourierSupportedIn (S τ))
    (c_Q : EuclideanSpace ℝ (Fin (d + 1)))
    {β : Type*} (ℬ : Finset β) (c_B : β → EuclideanSpace ℝ (Fin (d + 1)))
    (hℬ_sub : ∀ b ∈ ℬ, euclidCube (c_B b) ρ⁻¹ ⊆ euclidCube c_Q ((ρ ^ 2)⁻¹))
    (hℬ_disj : Set.PairwiseDisjoint (ℬ : Set β) (fun b ↦ euclidCube (c_B b) ρ⁻¹)) :
    ENNReal.ofReal ((ρ ^ 2) ^ (d + 1)) *
      ∑ b ∈ ℬ, ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j,
          ENNReal.ofReal (ρ ^ (d + 1)) *
            ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y) ^
          (r / (d : ℝ)) ≤
      ballInflationL2Const d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j,
          (ENNReal.ofReal ((ρ ^ 2) ^ (d + 1)) *
            ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r)) ^
          (r / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hE0 : 0 ≤ E := (Nat.cast_pos.2 (Nat.succ_pos d)).le.trans hE.le
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hRpos : 0 < (ρ ^ 2)⁻¹ := inv_pos.2 (pow_pos hρ0 2)
  set Q : Set (EuclideanSpace ℝ (Fin (d + 1))) := euclidCube c_Q ((ρ ^ 2)⁻¹)
  set c17 : EuclideanSpace ℝ (Fin (d + 1)) := c_Q - (7 * (ρ ^ 2)⁻¹) • euclidOnes (d + 1)
  set Q17 : Set (EuclideanSpace ℝ (Fin (d + 1))) := euclidCube c17 (17 * (ρ ^ 2)⁻¹)
  let G : α → EuclideanSpace ℝ (Fin (d + 1)) → ℝ≥0∞ :=
    fun τ x ↦ smoothedCapMajorant E (c τ) hρ0 (f τ) x
  -- Step 1: Lower bound `∫_Q (∏ ∑ G_τ)^(r/d)` by the sum of `L²` averages over `b ∈ ℬ`
  set C1 : ℝ≥0∞ := capMajorantL2Const d E
  have hstep1 : ∑ b ∈ ℬ, ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j,
          ENNReal.ofReal (ρ ^ (d + 1)) *
            ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y) ^
          (r / (d : ℝ)) ≤
      C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
        ∫⁻ x in Q, (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) := by
    have hd1_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos d)
    have hC1_ne : C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity)
        (capMajorantL2Const_ne_top (by linarith))
    have hterm : ∀ b ∈ ℬ,
        ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ s j,
            ENNReal.ofReal (ρ ^ (d + 1)) *
              ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y) ^
            (r / (d : ℝ)) ≤
        C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
          ∫⁻ x in euclidCube (c_B b) ρ⁻¹,
            (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) := by
      intro b _
      have hvol : volume (euclidCube (c_B b) ρ⁻¹) = ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) :=
        volume_euclidCube (c_B b) (inv_nonneg.2 hρ0.le)
      rw [← hvol, mul_comm (volume _), ← setLIntegral_const,
        ← lintegral_const_mul' _ _ hC1_ne]
      refine setLIntegral_mono' (measurableSet_euclidCube (c_B b) ρ⁻¹) fun x hx ↦ ?_
      have hprod : ∏ j : Fin (d + 1), ∑ τ ∈ s j,
            ENNReal.ofReal (ρ ^ (d + 1)) *
              ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y ≤
          C1 ^ (d + 1) * ∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x := by
        calc ∏ j : Fin (d + 1), ∑ τ ∈ s j,
              ENNReal.ofReal (ρ ^ (d + 1)) *
                ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y
            ≤ ∏ j : Fin (d + 1), ∑ τ ∈ s j, C1 * G τ x :=
              Finset.prod_le_prod fun j _ ↦ Finset.sum_le_sum fun τ hτ ↦
                cap_l2_le_smoothedCapMajorant hE0 (c τ) hρ0 (hS_proj j τ hτ) (hS_ht j τ hτ)
                  (hf j τ hτ) hx
          _ = ∏ j : Fin (d + 1), (C1 * ∑ τ ∈ s j, G τ x) := by
              refine Finset.prod_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
          _ = C1 ^ (d + 1) * ∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc (∏ j : Fin (d + 1), ∑ τ ∈ s j,
              ENNReal.ofReal (ρ ^ (d + 1)) *
                ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y) ^
              (r / (d : ℝ))
          ≤ (C1 ^ (d + 1) * ∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) :=
            ENNReal.rpow_le_rpow hprod (div_nonneg hr0.le hd_pos.le)
        _ = C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
              (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hr0.le hd_pos.le),
              ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_div_assoc]
    calc ∑ b ∈ ℬ, ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) *
            (∏ j : Fin (d + 1), ∑ τ ∈ s j,
              ENNReal.ofReal (ρ ^ (d + 1)) *
                ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y) ^
              (r / (d : ℝ))
        ≤ ∑ b ∈ ℬ, C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
            ∫⁻ x in euclidCube (c_B b) ρ⁻¹,
              (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
            ∑ b ∈ ℬ, ∫⁻ x in euclidCube (c_B b) ρ⁻¹,
              (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ = C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
            ∫⁻ x in (⋃ b ∈ ℬ, euclidCube (c_B b) ρ⁻¹),
              (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) := by
          rw [lintegral_biUnion_finset hℬ_disj
            (fun b _ ↦ measurableSet_euclidCube (c_B b) ρ⁻¹)]
      _ ≤ C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
            ∫⁻ x in Q, (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ)) :=
          mul_le_mul_right (lintegral_mono_set (Set.iUnion₂_subset hℬ_sub)) _
  -- Step 2: Apply `ballInflation_smoothed`
  have hstep2 := ballInflation_smoothed hd hE0 hr hν hε hρ0 hρ1 s c hc htrans f
    (fun j τ hτ ↦ (hf j τ hτ).1.aestronglyMeasurable) c_Q
  -- Step 3: Upper bound `∫_{Q17} G_τ^r` via Property 3 + Peetre shift `c17 → c_Q`
  set K3 : ℝ≥0∞ := smoothedCapMajorantRpowConst d E r 17 *
    ENNReal.ofReal ((1 + 7 * ((d + 1 : ℕ) : ℝ)) ^ E)
  have hshift_dist : ‖c17 - c_Q‖ ≤ (7 * ((d + 1 : ℕ) : ℝ)) * (ρ ^ 2)⁻¹ := by
    have hsub : c17 - c_Q = -(7 * (ρ ^ 2)⁻¹) • euclidOnes (d + 1) := by
      simp only [c17]; rw [neg_smul]; abel
    have hones : ‖euclidOnes (d + 1)‖ ≤ ((d + 1 : ℕ) : ℝ) := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Nat.cast_nonneg _)]
      simp only [euclidOnes_apply, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
      nlinarith
    have h7pos : (0 : ℝ) < 7 * (ρ ^ 2)⁻¹ := by positivity
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos h7pos]
    calc 7 * (ρ ^ 2)⁻¹ * ‖euclidOnes (d + 1)‖
        ≤ 7 * (ρ ^ 2)⁻¹ * ((d + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hones h7pos.le
      _ = 7 * ((d + 1 : ℕ) : ℝ) * (ρ ^ 2)⁻¹ := by ring
  have hstep3_cap : ∀ j, ∀ τ ∈ s j,
      (∫⁻ y in Q17, G τ y ^ r) ^ (1 / r) ≤
        K3 ^ (1 / r) *
          (∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r) := by
    intro j τ hτ
    have hprop3 := setLIntegral_smoothedCapMajorant_rpow_le (hc j τ hτ) hρ0 hρ1 hE hr
      (by norm_num : (1 : ℝ) ≤ 17) (hf j τ hτ).1.aestronglyMeasurable c17
    have hpeetre : ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c17 ((ρ ^ 2)⁻¹) z ≤
        ENNReal.ofReal ((1 + 7 * ((d + 1 : ℕ) : ℝ)) ^ E) *
          ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun z ↦ ?_
      have hw := polyWeight_le_of_dist hE0 hRpos hshift_dist z
      calc ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c17 ((ρ ^ 2)⁻¹) z
          ≤ ‖f τ z‖ₑ ^ (2 * r) *
              (ENNReal.ofReal ((1 + 7 * ((d + 1 : ℕ) : ℝ)) ^ E) *
                pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) := mul_le_mul_right hw _
        _ = ENNReal.ofReal ((1 + 7 * ((d + 1 : ℕ) : ℝ)) ^ E) *
              (‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) := by ring
    have hint_le : ∫⁻ y in Q17, G τ y ^ r ≤
        K3 * ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z := by
      calc ∫⁻ y in Q17, G τ y ^ r
          ≤ smoothedCapMajorantRpowConst d E r 17 *
              ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c17 ((ρ ^ 2)⁻¹) z := hprop3
        _ ≤ smoothedCapMajorantRpowConst d E r 17 *
              (ENNReal.ofReal ((1 + 7 * ((d + 1 : ℕ) : ℝ)) ^ E) *
                ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) :=
            mul_le_mul_right hpeetre _
        _ = K3 * ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z := by
            simp only [K3]; ring
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr0.le)]
    exact ENNReal.rpow_le_rpow hint_le (one_div_nonneg.2 hr0.le)
  -- Pull `|Q|⁻¹ = ENNReal.ofReal ((ρ ^ 2) ^ (d + 1))` inside the RHS product
  set Qinv : ℝ≥0∞ := ENNReal.ofReal ((ρ ^ 2) ^ (d + 1))
  have hQinv_pow : Qinv * ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) =
      Qinv ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) := by
    have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
    simp only [Qinv]
    rw [← ENNReal.ofReal_mul (pow_pos hρ2 (d + 1)).le,
      ENNReal.ofReal_rpow_of_pos (pow_pos hρ2 (d + 1))]
    congr 1
    rw [← Real.rpow_natCast (ρ ^ 2) (d + 1), ← Real.rpow_add hρ2, ← Real.rpow_mul hρ2.le]
    congr 1
    push_cast
    field_simp [hd_pos.ne']
  have hstep3 : Qinv * ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j,
          (∫⁻ y in Q17, G τ y ^ r) ^ (1 / r)) ^ (r / (d : ℝ)) ≤
      K3 ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) *
        (∏ j : Fin (d + 1), ∑ τ ∈ s j,
          (Qinv * ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) *
            pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r)) ^
          (r / (d : ℝ)) := by
    rw [hQinv_pow]
    have hQinv_in : Qinv ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) =
        (∏ _j : Fin (d + 1), Qinv ^ (1 / r)) ^ (r / (d : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 1
      field_simp [hr0.ne', hd_pos.ne']
    have hK3_in : K3 ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) =
        (∏ _j : Fin (d + 1), K3 ^ (1 / r)) ^ (r / (d : ℝ)) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 1
      field_simp [hr0.ne', hd_pos.ne']
    rw [hQinv_in, hK3_in,
      ← ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hr0.le hd_pos.le),
      ← ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hr0.le hd_pos.le),
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ ?_)
      (div_nonneg hr0.le hd_pos.le)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    calc Qinv ^ (1 / r) * (∫⁻ y in Q17, G τ y ^ r) ^ (1 / r)
        ≤ Qinv ^ (1 / r) * (K3 ^ (1 / r) *
            (∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) * pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r)) :=
          mul_le_mul_right (hstep3_cap j τ hτ) _
      _ = K3 ^ (1 / r) * (Qinv ^ (1 / r) *
            (∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) *
              pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r)) := by ring
      _ = K3 ^ (1 / r) *
            (Qinv * ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) *
              pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r) := by
          congr 1
          exact (ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr0.le)).symm
  calc Qinv * ∑ b ∈ ℬ, ENNReal.ofReal ((ρ⁻¹) ^ (d + 1)) *
          (∏ j : Fin (d + 1), ∑ τ ∈ s j,
            ENNReal.ofReal (ρ ^ (d + 1)) *
              ∫⁻ y, ‖f τ y‖ₑ ^ (2 : ℝ) * pbdWeight E (c_B b) ρ⁻¹ y) ^
            (r / (d : ℝ))
      ≤ Qinv * (C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
          ∫⁻ x in Q, (∏ j : Fin (d + 1), ∑ τ ∈ s j, G τ x) ^ (r / (d : ℝ))) :=
        mul_le_mul_right hstep1 _
    _ ≤ Qinv * (C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
          (ballInflationSmoothedConst d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
            ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
            (∏ j : Fin (d + 1), ∑ τ ∈ s j, (∫⁻ y in Q17, G τ y ^ r) ^ (1 / r)) ^
              (r / (d : ℝ)))) :=
        mul_le_mul_right (mul_le_mul_right hstep2 _) _
    _ = C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
          ballInflationSmoothedConst d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
          (Qinv * ENNReal.ofReal ((ρ ^ 2) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ))) *
            (∏ j : Fin (d + 1), ∑ τ ∈ s j, (∫⁻ y in Q17, G τ y ^ r) ^ (1 / r)) ^
              (r / (d : ℝ))) := by ring
    _ ≤ C1 ^ (((d + 1 : ℕ) : ℝ) * r / (d : ℝ)) *
          ballInflationSmoothedConst d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
          (K3 ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) *
            (∏ j : Fin (d + 1), ∑ τ ∈ s j,
              (Qinv * ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) *
                pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r)) ^
              (r / (d : ℝ))) :=
        mul_le_mul_right hstep3 _
    _ = ballInflationL2Const d E r ν ε * ENNReal.ofReal ((ρ⁻¹) ^ ε) *
          (∏ j : Fin (d + 1), ∑ τ ∈ s j,
            (Qinv * ∫⁻ z, ‖f τ z‖ₑ ^ (2 * r) *
              pbdWeight E c_Q ((ρ ^ 2)⁻¹) z) ^ (1 / r)) ^
          (r / (d : ℝ)) := by
        simp only [ballInflationL2Const, C1, K3]; ring

end BallInflationMain

end

end MeasureTheory
