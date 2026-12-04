module

public import PaperLib.Geometry.SpherePacking.BlichfeldtCounting

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Real.Irrational

/-!
# Two-Dimensional Gauss Lattice Reduction and Planar Lattice Packing Density

Lagrange's two-dimensional Gauss lattice reduction in `ℝ²`, determinant and Gram formulas for the
fundamental-domain covolume of a two-dimensional `ZSpan` lattice, existence of a Gauss-reduced
`ℤ`-basis preserving both the lattice and its covolume, optimality of the first Gauss-reduced
basis vector as a shortest nonzero lattice vector, Hermite's constant `γ₂ = 2 / √3`,
sphere-packing and disjoint-ball covolume lower bounds in `ℝ²`, and the exact evaluation
`latticePackingDensity 2 = π / (2 * √3)`, together with sharpness, strictness, and
hypothesis-necessity witnesses.

## Main declarations

- **Two-dimensional `ZSpan` covolume and Gram determinant (`EuclideanGeometry`)**:
  `EuclideanGeometry.volume_zspan_fundamentalDomain_fin_two`,
  `EuclideanGeometry.volume_real_zspan_fundamentalDomain_fin_two`,
  `EuclideanGeometry.sq_volume_real_zspan_fundamentalDomain_fin_two`.
- **Two-dimensional Gauss lattice reduction**:
  `EuclideanGeometry.IsGaussReducedBasis2`,
  `EuclideanGeometry.isGaussReducedBasis2_def`,
  `EuclideanGeometry.isGaussReducedBasis2_iff`,
  `EuclideanGeometry.IsGaussReducedBasis2.norm_le`,
  `EuclideanGeometry.IsGaussReducedBasis2.abs_inner_le`,
  `EuclideanGeometry.three_div_four_mul_norm_pow_four_le_sq_covolume`,
  `EuclideanGeometry.norm_sq_le_two_div_sqrt_three_mul_covolume`,
  `EuclideanGeometry.IsGaussReducedBasis2.norm_le_of_mem_zspan`,
  `EuclideanGeometry.exists_gaussReducedBasis2`.
- **Hermite's constant in dimension `2`**:
  `EuclideanGeometry.exists_mem_zspan_ne_zero_norm_sq_le`,
  `EuclideanGeometry.exists_int_pair_ne_zero_norm_sq_le`,
  `EuclideanGeometry.exists_int_pair_ne_zero_norm_sq_le_of_linearIndependent`.
- **Planar sphere-packing covolume bounds and exact lattice packing density**:
  `EuclideanGeometry.two_mul_sqrt_three_mul_sq_le_covolume_of_le_norm`,
  `EuclideanGeometry.two_mul_sqrt_three_mul_sq_le_volume_zspan_fundamentalDomain`,
  `EuclideanGeometry.two_mul_sqrt_three_mul_sq_le_covolume_of_disjoint_ball`,
  `EuclideanGeometry.latticePackingDensity_two_le`,
  `EuclideanGeometry.latticePackingDensity_two`.
- **Sharpness, strictness, and hypothesis-necessity witnesses**:
  `EuclideanGeometry.isGaussReducedBasis2_planarHexBasis`,
  `EuclideanGeometry.norm_sq_planarHexBasis_zero_eq_two_div_sqrt_three_mul_covolume`,
  `EuclideanGeometry.isGaussReducedBasis2_basisFun`,
  `EuclideanGeometry.norm_sq_basisFun_zero_lt_two_div_sqrt_three_mul_covolume`,
  `EuclideanGeometry.exists_not_isGaussReducedBasis2`,
  `EuclideanGeometry.exists_det_eq_zero_not_exists_int_pair_norm_sq_le`.

## References

* J.-L. Lagrange, *Recherches d'arithmétique*, Nouv. Mém. Acad. Roy. Sci. Belles-Lettres Berlin
  (1773), 265–312.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Grundlehren
  der mathematischen Wissenschaften 290, Springer, 1999, Chapters 1–2.
-/

namespace EuclideanGeometry

open scoped InnerProductSpace Pointwise

/-! ### Two-dimensional `ZSpan` covolume and Gram determinant -/

section CovolumeGram

/-- The Lebesgue measure of the half-open fundamental domain of a basis `b` of `ℝ²` equals the
absolute determinant `|b 0 0 * b 1 1 - b 0 1 * b 1 0|`. -/
public theorem volume_zspan_fundamentalDomain_fin_two
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal |b 0 0 * b 1 1 - b 0 1 * b 1 0| := by
  let bPi : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := b.map (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ))
  have hpre : WithLp.toLp 2 ⁻¹' ZSpan.fundamentalDomain b = ZSpan.fundamentalDomain bPi := by
    ext c
    simp only [Set.mem_preimage, ZSpan.mem_fundamentalDomain, bPi, Module.Basis.map_repr,
      LinearEquiv.trans_apply, WithLp.linearEquiv_symm_apply]
    rfl
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain b) =
      MeasureTheory.volume (ZSpan.fundamentalDomain bPi) := by
    rw [← hpre]
    exact ((PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      (ZSpan.fundamentalDomain_measurableSet b).nullMeasurableSet).symm
  rw [hvol, ZSpan.volume_fundamentalDomain bPi, Matrix.det_fin_two]; rfl

/-- The real Lebesgue covolume of the fundamental domain of a basis `b` of `ℝ²` equals
`|b 0 0 * b 1 1 - b 0 1 * b 1 0|`. -/
public theorem volume_real_zspan_fundamentalDomain_fin_two
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    MeasureTheory.volume.real (ZSpan.fundamentalDomain b) =
      |b 0 0 * b 1 1 - b 0 1 * b 1 0| := by
  rw [MeasureTheory.measureReal_def, volume_zspan_fundamentalDomain_fin_two,
    ENNReal.toReal_ofReal (abs_nonneg _)]

private theorem sq_det_fin_two_eq_norm_sq_mul_sub_inner_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    (u 0 * v 1 - u 1 * v 0) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

/-- **Two-Dimensional Gram-Covolume Identity**: the squared covolume of any basis `b` of `ℝ²`
equals `‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫_ℝ ^ 2`. -/
public theorem sq_volume_real_zspan_fundamentalDomain_fin_two
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    (MeasureTheory.volume.real (ZSpan.fundamentalDomain b)) ^ 2 =
      ‖b 0‖ ^ 2 * ‖b 1‖ ^ 2 - ⟪b 0, b 1⟫_ℝ ^ 2 := by
  rw [volume_real_zspan_fundamentalDomain_fin_two, sq_abs,
    sq_det_fin_two_eq_norm_sq_mul_sub_inner_sq]

private theorem det_fin_two_ne_zero_of_basis
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    b 0 0 * b 1 1 - b 0 1 * b 1 0 ≠ 0 := by
  have hpos : 0 < MeasureTheory.volume.real (ZSpan.fundamentalDomain b) :=
    ENNReal.toReal_pos (volume_pos_zspan_fundamentalDomain b).ne'
      (volume_lt_top_zspan_fundamentalDomain b).ne
  rw [volume_real_zspan_fundamentalDomain_fin_two] at hpos
  exact abs_pos.mp hpos

private noncomputable def basisOfDetNeZero {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let Δ : ℝ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
  (Pi.basisFun ℝ (Fin 2)).map
    { toFun := fun c ↦ c 0 • u₁ + c 1 • u₂
      invFun := fun x ↦ ![(x 0 * u₂ 1 - x 1 * u₂ 0) / Δ, (u₁ 0 * x 1 - u₁ 1 * x 0) / Δ]
      map_add' := fun c d ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r c ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun c ↦ by
        ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> field_simp [Δ, hdet] <;> ring
      right_inv := fun x ↦ by
        ext i; revert i; rw [Fin.forall_fin_two]; constructor <;>
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one] <;> field_simp [Δ, hdet] <;> ring }

private theorem basisOfDetNeZero_zero {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0) : basisOfDetNeZero hdet 0 = u₁ := by
  ext i; fin_cases i <;> simp [basisOfDetNeZero]

private theorem basisOfDetNeZero_one {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0) : basisOfDetNeZero hdet 1 = u₂ := by
  ext i; fin_cases i <;> simp [basisOfDetNeZero]

end CovolumeGram

/-! ### Two-dimensional Gauss lattice reduction -/

section GaussReduction

/-- A basis `w` of `ℝ²` is Gauss-reduced (in the sense of Lagrange) if its first vector is no
longer than its second (`‖w 0‖ ≤ ‖w 1‖`) and `|⟪w 0, w 1⟫_ℝ| ≤ ‖w 0‖ ^ 2 / 2`. -/
@[expose] public def IsGaussReducedBasis2
    (w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ‖w 0‖ ≤ ‖w 1‖ ∧ |⟪w 0, w 1⟫_ℝ| ≤ ‖w 0‖ ^ 2 / 2

/-- Definitional unfolding of `IsGaussReducedBasis2`. -/
public theorem isGaussReducedBasis2_def
    (w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    IsGaussReducedBasis2 w = (‖w 0‖ ≤ ‖w 1‖ ∧ |⟪w 0, w 1⟫_ℝ| ≤ ‖w 0‖ ^ 2 / 2) := rfl

/-- Characterization of `IsGaussReducedBasis2` by length ordering and inner-product size
reduction. -/
@[simp, grind =]
public theorem isGaussReducedBasis2_iff
    {w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} :
    IsGaussReducedBasis2 w ↔ ‖w 0‖ ≤ ‖w 1‖ ∧ |⟪w 0, w 1⟫_ℝ| ≤ ‖w 0‖ ^ 2 / 2 := Iff.rfl

/-- In a Gauss-reduced basis `w` of `ℝ²`, `‖w 0‖ ≤ ‖w 1‖`. -/
public theorem IsGaussReducedBasis2.norm_le
    {w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hw : IsGaussReducedBasis2 w) : ‖w 0‖ ≤ ‖w 1‖ := hw.1

/-- In a Gauss-reduced basis `w` of `ℝ²`, `|⟪w 0, w 1⟫_ℝ| ≤ ‖w 0‖ ^ 2 / 2`. -/
public theorem IsGaussReducedBasis2.abs_inner_le
    {w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))}
    (hw : IsGaussReducedBasis2 w) : |⟪w 0, w 1⟫_ℝ| ≤ ‖w 0‖ ^ 2 / 2 := hw.2

/-- **Lagrange's Quartic Covolume Bound**: for every Gauss-reduced basis `w` of `ℝ²`,
`(3 / 4) * ‖w 0‖ ^ 4 ≤ (volume.real (ZSpan.fundamentalDomain w)) ^ 2`. -/
public theorem three_div_four_mul_norm_pow_four_le_sq_covolume
    {w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} (hw : IsGaussReducedBasis2 w) :
    (3 / 4 : ℝ) * ‖w 0‖ ^ 4 ≤
      (MeasureTheory.volume.real (ZSpan.fundamentalDomain w)) ^ 2 := by
  rw [sq_volume_real_zspan_fundamentalDomain_fin_two]
  have hnorm_sq : ‖w 0‖ ^ 2 ≤ ‖w 1‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw.norm_le 2
  have hprod : ‖w 0‖ ^ 4 ≤ ‖w 0‖ ^ 2 * ‖w 1‖ ^ 2 := by
    rw [show ‖w 0‖ ^ 4 = ‖w 0‖ ^ 2 * ‖w 0‖ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hnorm_sq (sq_nonneg _)
  have hinner_sq : ⟪w 0, w 1⟫_ℝ ^ 2 ≤ (‖w 0‖ ^ 2 / 2) ^ 2 := by
    rw [← sq_abs ⟪w 0, w 1⟫_ℝ]
    exact pow_le_pow_left₀ (abs_nonneg _) hw.abs_inner_le 2
  linarith

/-- **Lagrange's Shortest-Basis-Vector Bound**: for every Gauss-reduced basis `w` of `ℝ²`,
`‖w 0‖ ^ 2 ≤ (2 / √3) * volume.real (ZSpan.fundamentalDomain w)`. -/
public theorem norm_sq_le_two_div_sqrt_three_mul_covolume
    {w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} (hw : IsGaussReducedBasis2 w) :
    ‖w 0‖ ^ 2 ≤
      (2 / Real.sqrt 3) * MeasureTheory.volume.real (ZSpan.fundamentalDomain w) := by
  set V := MeasureTheory.volume.real (ZSpan.fundamentalDomain w)
  have hV : 0 ≤ V := MeasureTheory.measureReal_nonneg
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hquartic := three_div_four_mul_norm_pow_four_le_sq_covolume hw
  have hsq : (‖w 0‖ ^ 2) ^ 2 ≤ ((2 / Real.sqrt 3) * V) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; linarith
  have hnonneg : 0 ≤ (2 / Real.sqrt 3) * V :=
    mul_nonneg (div_nonneg (by norm_num) h3_pos.le) hV
  nlinarith [sq_nonneg ‖w 0‖]

/-- **Shortest-Vector Optimality of a Gauss-Reduced Basis**: in any Gauss-reduced basis `w` of
`ℝ²`, `w 0` attains the minimum norm among all nonzero vectors in
`Submodule.span ℤ (Set.range w)`. -/
public theorem IsGaussReducedBasis2.norm_le_of_mem_zspan
    {w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))} (hw : IsGaussReducedBasis2 w)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ Submodule.span ℤ (Set.range w)) (hne : v ≠ 0) :
    ‖w 0‖ ≤ ‖v‖ := by
  rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv with ⟨z, rfl⟩
  rw [Fin.sum_univ_two] at hne ⊢
  set m : ℤ := z 0; set k : ℤ := z 1; set p : ℤ := |m|; set q : ℤ := |k|
  have hmk : m ≠ 0 ∨ k ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hne (by rw [hnot.1, hnot.2, zero_smul, zero_smul, add_zero])
  have hpq_one : (1 : ℤ) ≤ p ^ 2 - p * q + q ^ 2 := by
    have hpos : (1 : ℤ) ≤ p ^ 2 + q ^ 2 := by
      rcases hmk with hm | hk
      · nlinarith [Int.one_le_abs hm, sq_nonneg q]
      · nlinarith [Int.one_le_abs hk, sq_nonneg p]
    have hid : 2 * (p ^ 2 - p * q + q ^ 2) = p ^ 2 + q ^ 2 + (p - q) ^ 2 := by ring
    have htwo : (1 : ℤ) ≤ 2 * (p ^ 2 - p * q + q ^ 2) := by linarith [sq_nonneg (p - q)]
    omega
  have hpq_real : (1 : ℝ) ≤ (p : ℝ) ^ 2 - (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2 := by
    exact_mod_cast hpq_one
  have hexp : ‖m • w 0 + k • w 1‖ ^ 2 =
      (m : ℝ) ^ 2 * ‖w 0‖ ^ 2 + 2 * ((m : ℝ) * (k : ℝ) * ⟪w 0, w 1⟫_ℝ) +
        (k : ℝ) ^ 2 * ‖w 1‖ ^ 2 := by
    rw [← Int.cast_smul_eq_zsmul ℝ m, ← Int.cast_smul_eq_zsmul ℝ k,
      norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, conj_trivial]; ring
  have hinner_ge : -((p : ℝ) * (q : ℝ) * (‖w 0‖ ^ 2 / 2)) ≤
      (m : ℝ) * (k : ℝ) * ⟪w 0, w 1⟫_ℝ := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul, abs_mul, show |(m : ℝ)| = (p : ℝ) by simp [p, Int.cast_abs],
      show |(k : ℝ)| = (q : ℝ) by simp [q, Int.cast_abs]]
    exact mul_le_mul_of_nonneg_left hw.abs_inner_le (by positivity)
  have hm_sq : (m : ℝ) ^ 2 = (p : ℝ) ^ 2 := by simp [p, Int.cast_abs, sq_abs]
  have hk_sq : (k : ℝ) ^ 2 = (q : ℝ) ^ 2 := by simp [q, Int.cast_abs, sq_abs]
  have hw1_ge : (q : ℝ) ^ 2 * ‖w 0‖ ^ 2 ≤ (q : ℝ) ^ 2 * ‖w 1‖ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw.norm_le 2) (sq_nonneg _)
  have hsq : ‖w 0‖ ^ 2 ≤ ‖m • w 0 + k • w 1‖ ^ 2 :=
    calc ‖w 0‖ ^ 2 = 1 * ‖w 0‖ ^ 2 := (one_mul _).symm
      _ ≤ ((p : ℝ) ^ 2 - (p : ℝ) * (q : ℝ) + (q : ℝ) ^ 2) * ‖w 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hpq_real (sq_nonneg _)
      _ ≤ ‖m • w 0 + k • w 1‖ ^ 2 := by rw [hexp, hm_sq, hk_sq]; linarith
  nlinarith [norm_nonneg (w 0), norm_nonneg (m • w 0 + k • w 1)]

/-! ### Existence of a Gauss-reduced basis via unimodular energy minimization -/

private noncomputable def unimodularCol
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (M : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  M 0 j • b 0 + M 1 j • b 1

private def unimodularInv (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => M.det * M 1 1 | 0, 1 => -(M.det * M 0 1)
    | 1, 0 => -(M.det * M 1 0) | 1, 1 => M.det * M 0 0

private def swapMat2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 1 | 1, 1 => 0

private def shearMat2 (s : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => s | 1, 0 => 0 | 1, 1 => 1

private theorem unimodularCol_det (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (M : Matrix (Fin 2) (Fin 2) ℤ) :
    unimodularCol b M 0 0 * unimodularCol b M 1 1 -
      unimodularCol b M 0 1 * unimodularCol b M 1 0 =
    (M.det : ℝ) * (b 0 0 * b 1 1 - b 0 1 * b 1 0) := by
  rw [Matrix.det_fin_two]
  simp only [unimodularCol, ← Int.cast_smul_eq_zsmul ℝ, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, Int.cast_sub, Int.cast_mul]; ring

private theorem unimodularCol_mul (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (M P : Matrix (Fin 2) (Fin 2) ℤ) (j : Fin 2) :
    unimodularCol b (M * P) j =
      P 0 j • unimodularCol b M 0 + P 1 j • unimodularCol b M 1 := by
  ext k
  simp only [unimodularCol, Matrix.mul_apply, Fin.sum_univ_two, ← Int.cast_smul_eq_zsmul ℝ,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]; ring

private noncomputable def unimodularBasis
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : |M.det| = 1) :
    Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfDetNeZero (u₁ := unimodularCol b M 0) (u₂ := unimodularCol b M 1) <| by
    rw [unimodularCol_det]
    have hdet_ne : (M.det : ℝ) ≠ 0 := by
      have habs : |(M.det : ℝ)| = 1 := by exact_mod_cast hM
      exact fun h0 ↦ by simp [h0] at habs
    exact mul_ne_zero hdet_ne (det_fin_two_ne_zero_of_basis b)

private theorem unimodularBasis_apply (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : |M.det| = 1) (j : Fin 2) :
    unimodularBasis b hM j = unimodularCol b M j := by
  revert j; rw [Fin.forall_fin_two]; exact ⟨basisOfDetNeZero_zero _, basisOfDetNeZero_one _⟩

private theorem span_unimodularBasis_eq (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : |M.det| = 1) :
    Submodule.span ℤ (Set.range (unimodularBasis b hM)) = Submodule.span ℤ (Set.range b) := by
  let w := unimodularBasis b hM
  have hw0 : w 0 = M 0 0 • b 0 + M 1 0 • b 1 := unimodularBasis_apply b hM 0
  have hw1 : w 1 = M 0 1 • b 0 + M 1 1 • b 1 := unimodularBasis_apply b hM 1
  have hdet_sq : M.det * M.det = 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp hM with h1 | h1 <;> rw [h1] <;> norm_num
  apply le_antisymm
  · rw [Submodule.span_le, Set.range_subset_iff, Fin.forall_fin_two]
    exact ⟨hw0 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)),
      hw1 ▸ add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))⟩
  · rw [Submodule.span_le, Set.range_subset_iff]
    let N := unimodularInv M
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = M.det := (Matrix.det_fin_two M).symm
    have hmul : M * N = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      revert i j; rw [Fin.forall_fin_two]
      refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
      · simp only [N, unimodularInv, Matrix.of_apply, Matrix.one_apply_eq]
        linear_combination M.det * hd + hdet_sq
      · simp only [N, unimodularInv, Matrix.of_apply, Matrix.one_apply_ne zero_ne_one]; ring
      · simp only [N, unimodularInv, Matrix.of_apply, Matrix.one_apply_ne one_ne_zero]; ring
      · simp only [N, unimodularInv, Matrix.of_apply, Matrix.one_apply_eq]
        linear_combination M.det * hd + hdet_sq
    have hone : ∀ j : Fin 2, unimodularCol b 1 j = b j := by
      rw [Fin.forall_fin_two]; constructor <;> simp [unimodularCol]
    intro j
    have hcol := unimodularCol_mul b M N j
    rw [hmul, hone j, ← unimodularBasis_apply b hM 0, ← unimodularBasis_apply b hM 1] at hcol
    exact hcol ▸ add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private theorem volume_real_unimodularBasis_eq
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : |M.det| = 1) :
    MeasureTheory.volume.real (ZSpan.fundamentalDomain (unimodularBasis b hM)) =
      MeasureTheory.volume.real (ZSpan.fundamentalDomain b) := by
  rw [volume_real_zspan_fundamentalDomain_fin_two, volume_real_zspan_fundamentalDomain_fin_two,
    unimodularBasis_apply b hM 0, unimodularBasis_apply b hM 1, unimodularCol_det, abs_mul]
  have habs : |(M.det : ℝ)| = 1 := by exact_mod_cast hM
  rw [habs, one_mul]

private theorem finite_unimodular_energy_le
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (B : ℝ) :
    {M : Matrix (Fin 2) (Fin 2) ℤ |
      ‖unimodularCol b M 0‖ ^ 2 + ‖unimodularCol b M 1‖ ^ 2 ≤ B}.Finite := by
  by_cases hB : B < 0
  · refine Set.Finite.subset Set.finite_empty fun M hM ↦ ?_
    rw [Set.mem_ofPred_eq] at hM
    linarith [sq_nonneg ‖unimodularCol b M 0‖, sq_nonneg ‖unimodularCol b M 1‖]
  push Not at hB
  set Δ : ℝ := b 0 0 * b 1 1 - b 0 1 * b 1 0
  have hΔ_pos : 0 < |Δ| := abs_pos.mpr (det_fin_two_ne_zero_of_basis b)
  set C : ℝ := |b 0 0| + |b 0 1| + |b 1 0| + |b 1 1|
  set R : ℝ := Real.sqrt B
  set K : ℤ := ⌈R * C / |Δ|⌉
  have hbox_fin : (Matrix.of '' (Set.pi Set.univ fun _ : Fin 2 ↦
      Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-K) K)).Finite :=
    (Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc (-K) K).image Matrix.of
  refine hbox_fin.subset fun M hM ↦ ?_
  rw [Set.mem_ofPred_eq] at hM
  refine ⟨fun i j ↦ M i j, fun i hi j hj ↦ ?_, rfl⟩
  clear hi hj
  have hsq_all : ∀ k : Fin 2, ‖unimodularCol b M k‖ ^ 2 ≤ R ^ 2 := by
    rw [Real.sq_sqrt hB, Fin.forall_fin_two]
    exact ⟨by linarith [hM, sq_nonneg ‖unimodularCol b M 1‖],
      by linarith [hM, sq_nonneg ‖unimodularCol b M 0‖]⟩
  have hcol_le : ‖unimodularCol b M j‖ ≤ R := by
    nlinarith [hsq_all j, Real.sqrt_nonneg B, norm_nonneg (unimodularCol b M j)]
  set u := unimodularCol b M j
  have hu0 : |u 0| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0 : |u 0| ≤ ‖u‖).trans hcol_le
  have hu1 : |u 1| ≤ R :=
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1 : |u 1| ≤ ‖u‖).trans hcol_le
  have habs_le : |(M i j : ℝ)| ≤ R * C / |Δ| := by
    rw [le_div_iff₀ hΔ_pos, ← abs_mul]
    revert i; rw [Fin.forall_fin_two]; constructor
    · have hcramer : (M 0 j : ℝ) * Δ = u 0 * b 1 1 - u 1 * b 1 0 := by
        simp only [u, unimodularCol, Δ, ← Int.cast_smul_eq_zsmul ℝ, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcramer]
      calc |u 0 * b 1 1 - u 1 * b 1 0| ≤ |u 0 * b 1 1| + |u 1 * b 1 0| := abs_sub _ _
        _ = |u 0| * |b 1 1| + |u 1| * |b 1 0| := by rw [abs_mul, abs_mul]
        _ ≤ R * |b 1 1| + R * |b 1 0| := add_le_add
            (mul_le_mul_of_nonneg_right hu0 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hu1 (abs_nonneg _))
        _ ≤ R * C := by
            have hC : |b 1 1| + |b 1 0| ≤ C := by
              dsimp only [C]; linarith [abs_nonneg (b 0 0), abs_nonneg (b 0 1)]
            nlinarith [Real.sqrt_nonneg B]
    · have hcramer : (M 1 j : ℝ) * Δ = b 0 0 * u 1 - b 0 1 * u 0 := by
        simp only [u, unimodularCol, Δ, ← Int.cast_smul_eq_zsmul ℝ, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      rw [hcramer]
      calc |b 0 0 * u 1 - b 0 1 * u 0| ≤ |b 0 0 * u 1| + |b 0 1 * u 0| := abs_sub _ _
        _ = |b 0 0| * |u 1| + |b 0 1| * |u 0| := by rw [abs_mul, abs_mul]
        _ ≤ |b 0 0| * R + |b 0 1| * R := add_le_add
            (mul_le_mul_of_nonneg_left hu1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hu0 (abs_nonneg _))
        _ ≤ R * C := by
            have hC : |b 0 0| + |b 0 1| ≤ C := by
              dsimp only [C]; linarith [abs_nonneg (b 1 0), abs_nonneg (b 1 1)]
            nlinarith [Real.sqrt_nonneg B]
  have hceil : |(M i j : ℝ)| ≤ (K : ℝ) := habs_le.trans (Int.le_ceil _)
  rw [← Int.cast_abs] at hceil
  exact abs_le.mp (by exact_mod_cast hceil)

/-- **Existence of a Two-Dimensional Gauss-Reduced Basis (Lagrange, 1773)**: every basis `b` of
`ℝ²` admits a Gauss-reduced basis `w` generating the exact same `ℤ`-lattice and having the same
fundamental-domain covolume. -/
public theorem exists_gaussReducedBasis2
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range b) ∧
      MeasureTheory.volume.real (ZSpan.fundamentalDomain w) =
        MeasureTheory.volume.real (ZSpan.fundamentalDomain b) ∧
      IsGaussReducedBasis2 w := by
  let E : Matrix (Fin 2) (Fin 2) ℤ → ℝ :=
    fun M ↦ ‖unimodularCol b M 0‖ ^ 2 + ‖unimodularCol b M 1‖ ^ 2
  let S : Set (Matrix (Fin 2) (Fin 2) ℤ) := {M | |M.det| = 1 ∧ E M ≤ E 1}
  have hS_fin : S.Finite := (finite_unimodular_energy_le b (E 1)).subset fun _ hM ↦ hM.2
  have h1_mem : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ S := ⟨by simp, le_rfl⟩
  obtain ⟨M₀, hM₀_mem, hM₀_min⟩ :=
    Finset.exists_min_image hS_fin.toFinset E ⟨1, hS_fin.mem_toFinset.mpr h1_mem⟩
  have hM₀_S : M₀ ∈ S := hS_fin.mem_toFinset.mp hM₀_mem
  have hM₀_global (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : |M.det| = 1) : E M₀ ≤ E M := by
    by_cases hle : E M ≤ E 1
    · exact hM₀_min M (hS_fin.mem_toFinset.mpr ⟨hdet, hle⟩)
    · exact (hM₀_min 1 (hS_fin.mem_toFinset.mpr h1_mem)).trans (le_of_not_ge hle)
  have hswap_det : |swapMat2.det| = 1 := by rw [Matrix.det_fin_two]; simp [swapMat2]
  have hswap_col0 (M : Matrix (Fin 2) (Fin 2) ℤ) :
      unimodularCol b (M * swapMat2) 0 = unimodularCol b M 1 := by
    rw [unimodularCol_mul]; simp [swapMat2]
  have hswap_col1 (M : Matrix (Fin 2) (Fin 2) ℤ) :
      unimodularCol b (M * swapMat2) 1 = unimodularCol b M 0 := by
    rw [unimodularCol_mul]; simp [swapMat2]
  let M₁ : Matrix (Fin 2) (Fin 2) ℤ :=
    if ‖unimodularCol b M₀ 0‖ ≤ ‖unimodularCol b M₀ 1‖ then M₀ else M₀ * swapMat2
  have hM₁_det : |M₁.det| = 1 := by
    dsimp only [M₁]; split_ifs
    · exact hM₀_S.1
    · rw [Matrix.det_mul, abs_mul, hM₀_S.1, hswap_det, one_mul]
  have hM₁_energy : E M₁ = E M₀ := by
    dsimp only [M₁, E]; split_ifs
    · rfl
    · rw [hswap_col0, hswap_col1, add_comm]
  have hM₁_norm : ‖unimodularCol b M₁ 0‖ ≤ ‖unimodularCol b M₁ 1‖ := by
    dsimp only [M₁]; split_ifs with h
    · exact h
    · rw [hswap_col0, hswap_col1]; exact le_of_not_ge h
  have hM₁_min (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : |M.det| = 1) : E M₁ ≤ E M :=
    hM₁_energy.trans_le (hM₀_global M hdet)
  have hshear_det (s : ℤ) : |(M₁ * shearMat2 s).det| = 1 := by
    rw [Matrix.det_mul, abs_mul, hM₁_det, one_mul, Matrix.det_fin_two]; simp [shearMat2]
  have hshear_col0 (s : ℤ) :
      unimodularCol b (M₁ * shearMat2 s) 0 = unimodularCol b M₁ 0 := by
    rw [unimodularCol_mul]; simp [shearMat2]
  have hshear_col1 (s : ℤ) :
      unimodularCol b (M₁ * shearMat2 s) 1 =
        s • unimodularCol b M₁ 0 + unimodularCol b M₁ 1 := by
    rw [unimodularCol_mul]; simp [shearMat2]
  set u₀ := unimodularCol b M₁ 0; set u₁ := unimodularCol b M₁ 1
  have hplus : ‖u₁‖ ^ 2 ≤ ‖u₀ + u₁‖ ^ 2 := by
    have hmin := hM₁_min (M₁ * shearMat2 1) (hshear_det 1)
    dsimp only [E] at hmin; rw [hshear_col0, hshear_col1, one_smul] at hmin; linarith
  have hminus : ‖u₁‖ ^ 2 ≤ ‖u₁ - u₀‖ ^ 2 := by
    have hmin := hM₁_min (M₁ * shearMat2 (-1)) (hshear_det (-1))
    dsimp only [E] at hmin
    rw [hshear_col0, hshear_col1, neg_one_smul, show -u₀ + u₁ = u₁ - u₀ by abel] at hmin
    linarith
  rw [norm_add_sq_real] at hplus
  rw [norm_sub_sq_real, real_inner_comm u₀ u₁] at hminus
  refine ⟨unimodularBasis b hM₁_det, span_unimodularBasis_eq b hM₁_det,
    volume_real_unimodularBasis_eq b hM₁_det, ?_⟩
  rw [isGaussReducedBasis2_iff, unimodularBasis_apply b hM₁_det 0,
    unimodularBasis_apply b hM₁_det 1]
  exact ⟨hM₁_norm, abs_le.mpr ⟨by linarith, by linarith⟩⟩

end GaussReduction

/-! ### Hermite's constant in dimension `2` -/

section HermiteTwo

/-- **Hermite's Constant in Dimension `2` (`ZSpan` Form)**: for every basis `b` of `ℝ²`, the
lattice `Submodule.span ℤ (Set.range b)` contains a nonzero vector `v` satisfying
`‖v‖ ^ 2 ≤ (2 / √3) * volume.real (ZSpan.fundamentalDomain b)`. -/
public theorem exists_mem_zspan_ne_zero_norm_sq_le
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) :
    ∃ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 ∧
      ‖v‖ ^ 2 ≤
        (2 / Real.sqrt 3) * MeasureTheory.volume.real (ZSpan.fundamentalDomain b) := by
  obtain ⟨w, hspan, hvol, hred⟩ := exists_gaussReducedBasis2 b
  exact ⟨w 0, hspan ▸ Submodule.subset_span ⟨0, rfl⟩, w.ne_zero 0,
    hvol ▸ norm_sq_le_two_div_sqrt_three_mul_covolume hred⟩

/-- **Hermite's Constant in Dimension `2` (Coordinate-Pair Form)**: for any two vectors
`u₁, u₂ ∈ ℝ²` with `u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0`, there exist integers `(m, k) ≠ (0, 0)` such
that `‖(m : ℝ) • u₁ + (k : ℝ) • u₂‖ ^ 2 ≤ (2 / √3) * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0|`. -/
public theorem exists_int_pair_ne_zero_norm_sq_le {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0) :
    ∃ m k : ℤ, (m, k) ≠ (0, 0) ∧
      ‖(m : ℝ) • u₁ + (k : ℝ) • u₂‖ ^ 2 ≤
        (2 / Real.sqrt 3) * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0| := by
  obtain ⟨v, hv_mem, hv_ne, hv_le⟩ := exists_mem_zspan_ne_zero_norm_sq_le (basisOfDetNeZero hdet)
  rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv_mem with ⟨z, rfl⟩
  rw [Fin.sum_univ_two, basisOfDetNeZero_zero, basisOfDetNeZero_one] at hv_ne hv_le
  rw [volume_real_zspan_fundamentalDomain_fin_two, basisOfDetNeZero_zero,
    basisOfDetNeZero_one] at hv_le
  refine ⟨z 0, z 1, fun hpair ↦ hv_ne ?_, by simpa only [Int.cast_smul_eq_zsmul] using hv_le⟩
  rw [(Prod.mk.inj hpair).1, (Prod.mk.inj hpair).2, zero_smul, zero_smul, add_zero]

/-- **Hermite's Constant in Dimension `2` (Linearly Independent Pair Form)**: for any two
`ℝ`-linearly independent vectors `u₁, u₂ ∈ ℝ²`, there exist integers `(m, k) ≠ (0, 0)` such that
`‖(m : ℝ) • u₁ + (k : ℝ) • u₂‖ ^ 2 ≤ (2 / √3) * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0|`. -/
public theorem exists_int_pair_ne_zero_norm_sq_le_of_linearIndependent
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} (hli : LinearIndependent ℝ ![u₁, u₂]) :
    ∃ m k : ℤ, (m, k) ≠ (0, 0) ∧
      ‖(m : ℝ) • u₁ + (k : ℝ) • u₂‖ ^ 2 ≤
        (2 / Real.sqrt 3) * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0| := by
  refine exists_int_pair_ne_zero_norm_sq_le fun hdet ↦ ?_
  have hu₁_ne : u₁ ≠ 0 := hli.ne_zero (0 : Fin 2)
  by_cases hu0 : u₁ 0 ≠ 0
  · have hrel : ∑ i : Fin 2, (![-u₂ 0, u₁ 0] i) • (![u₁, u₂] i) = 0 := by
      ext j; rw [Fin.sum_univ_two]; fin_cases j <;> simp <;> linarith
    exact hu0 (Fintype.linearIndependent_iff.mp hli ![-u₂ 0, u₁ 0] hrel 1)
  · push Not at hu0
    have hu1 : u₁ 1 ≠ 0 := fun hu1 ↦ hu₁_ne (by ext j; fin_cases j <;> assumption)
    have hrel : ∑ i : Fin 2, (![-u₂ 1, u₁ 1] i) • (![u₁, u₂] i) = 0 := by
      ext j; rw [Fin.sum_univ_two]; fin_cases j <;> simp <;> linarith
    exact hu1 (Fintype.linearIndependent_iff.mp hli ![-u₂ 1, u₁ 1] hrel 1)

end HermiteTwo

/-! ### Planar sphere-packing covolume bounds and exact lattice packing density -/

section PlanarPackingDensity

/-- **Separated-Lattice Covolume Bound in `ℝ²`**: if `r ≥ 0` and every nonzero vector in the
`ℤ`-span of `b` has Euclidean norm at least `2 * r`, then the fundamental-domain covolume
satisfies `2 * √3 * r ^ 2 ≤ volume.real (ZSpan.fundamentalDomain b)`. -/
public theorem two_mul_sqrt_three_mul_sq_le_covolume_of_le_norm
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) {r : ℝ} (hr : 0 ≤ r)
    (hsep : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 → 2 * r ≤ ‖v‖) :
    2 * Real.sqrt 3 * r ^ 2 ≤ MeasureTheory.volume.real (ZSpan.fundamentalDomain b) := by
  obtain ⟨v, hv_mem, hv_ne, hv_le⟩ := exists_mem_zspan_ne_zero_norm_sq_le b
  have hsq : 4 * r ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [show 4 * r ^ 2 = (2 * r) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (hsep v hv_mem hv_ne) 2
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left (hsq.trans hv_le) (half_pos h3_pos).le
  have hcancel : Real.sqrt 3 / 2 *
      ((2 / Real.sqrt 3) * MeasureTheory.volume.real (ZSpan.fundamentalDomain b)) =
      MeasureTheory.volume.real (ZSpan.fundamentalDomain b) := by
    field_simp [h3_pos.ne']
  linarith

/-- **Planar Lattice Sphere-Packing Covolume Bound**: if the `ℤ`-span of `b` in `ℝ²` is a
sphere packing of radius `r`, then `2 * √3 * r ^ 2 ≤ volume.real (ZSpan.fundamentalDomain b)`. -/
public theorem two_mul_sqrt_three_mul_sq_le_volume_zspan_fundamentalDomain
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) {r : ℝ}
    (hb : IsSpherePacking r (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin 2)))) :
    2 * Real.sqrt 3 * r ^ 2 ≤ MeasureTheory.volume.real (ZSpan.fundamentalDomain b) :=
  two_mul_sqrt_three_mul_sq_le_covolume_of_le_norm b hb.pos.le fun v hv hne ↦ by
    simpa [dist_zero_right] using hb.dist_le hv (Submodule.zero_mem _) hne

/-- **Disjoint Translated-Disk Covolume Bound in `ℝ²`**: if `r ≥ 0` and for every nonzero lattice
vector `v ∈ Submodule.span ℤ (Set.range b)` the open disks `ball x r` and `ball (x + v) r` are
disjoint, then `2 * √3 * r ^ 2 ≤ volume.real (ZSpan.fundamentalDomain b)`. -/
public theorem two_mul_sqrt_three_mul_sq_le_covolume_of_disjoint_ball
    (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (hdisj : ∀ v ∈ Submodule.span ℤ (Set.range b), v ≠ 0 →
      Disjoint (Metric.ball x r) (Metric.ball (x + v) r)) :
    2 * Real.sqrt 3 * r ^ 2 ≤ MeasureTheory.volume.real (ZSpan.fundamentalDomain b) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [MeasureTheory.measureReal_nonneg]
  · refine two_mul_sqrt_three_mul_sq_le_covolume_of_le_norm b hr_pos.le fun v hv hne ↦ ?_
    by_contra hlt; push Not at hlt
    let m : EuclideanSpace ℝ (Fin 2) := x + (1 / 2 : ℝ) • v
    have hm₁ : m ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show m - x = (1 / 2 : ℝ) • v by simp [m], norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have hm₂ : m ∈ Metric.ball (x + v) r := by
      have hdiff : m - (x + v) = -((1 / 2 : ℝ) • v) := by ext i; simp [m]; ring
      rw [Metric.mem_ball, dist_eq_norm, hdiff, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    exact Set.disjoint_left.mp (hdisj v hv hne) hm₁ hm₂

/-- **Upper Bound on Planar Lattice Packing Density**: every lattice sphere packing in `ℝ²` has
density at most `π / (2 * √3)`. -/
public theorem latticePackingDensity_two_le :
    latticePackingDensity 2 ≤ Real.pi / (2 * Real.sqrt 3) := by
  rw [latticePackingDensity_def]
  have h3_pos : 0 < 2 * Real.sqrt 3 := by positivity
  refine Real.sSup_le (fun ρ hρ ↦ ?_) (div_nonneg Real.pi_nonneg h3_pos.le)
  rcases hρ with ⟨v, hv, rfl⟩
  have hcov : 2 * Real.sqrt 3 ≤ MeasureTheory.volume.real (ZSpan.fundamentalDomain v) := by
    simpa using two_mul_sqrt_three_mul_sq_le_volume_zspan_fundamentalDomain v hv
  have hball : MeasureTheory.volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) =
      Real.pi := by
    rw [MeasureTheory.measureReal_def, EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal Real.pi_nonneg]
  rw [hball]
  exact div_le_div_of_nonneg_left Real.pi_nonneg h3_pos hcov

/-- **Lagrange's Planar Lattice Sphere-Packing Theorem**: the supremum of lattice sphere-packing
densities in `ℝ²` is exactly `π / (2 * √3)`. -/
public theorem latticePackingDensity_two :
    latticePackingDensity 2 = Real.pi / (2 * Real.sqrt 3) :=
  le_antisymm latticePackingDensity_two_le pi_div_two_mul_sqrt_three_le_latticePackingDensity_two

end PlanarPackingDensity

/-! ### Sharpness, strictness, and hypothesis-necessity witnesses -/

section Witnesses

/-- Positive witness: `planarHexBasis` is Gauss-reduced, attaining equality in both
`‖w 0‖ ≤ ‖w 1‖` and `|⟪w 0, w 1⟫_ℝ| ≤ ‖w 0‖ ^ 2 / 2`. -/
public theorem isGaussReducedBasis2_planarHexBasis : IsGaussReducedBasis2 planarHexBasis := by
  have h0_sq : ‖planarHexBasis 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarHexBasis_zero]; norm_num
  have h1_sq : ‖planarHexBasis 1‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarHexBasis_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have h0 : ‖planarHexBasis 0‖ = 2 := by nlinarith [norm_nonneg (planarHexBasis 0)]
  have h1 : ‖planarHexBasis 1‖ = 2 := by nlinarith [norm_nonneg (planarHexBasis 1)]
  have hinner : ⟪planarHexBasis 0, planarHexBasis 1⟫_ℝ = 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, planarHexBasis_zero, planarHexBasis_one]; simp
  rw [isGaussReducedBasis2_iff, h0, h1, hinner]; norm_num

/-- Sharpness witness for Hermite's constant `γ₂ = 2 / √3`: the planar hexagonal basis
`planarHexBasis` attains exact equality in `norm_sq_le_two_div_sqrt_three_mul_covolume`. -/
public theorem norm_sq_planarHexBasis_zero_eq_two_div_sqrt_three_mul_covolume :
    ‖planarHexBasis 0‖ ^ 2 =
      (2 / Real.sqrt 3) *
        MeasureTheory.volume.real (ZSpan.fundamentalDomain planarHexBasis) := by
  have h0_sq : ‖planarHexBasis 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, planarHexBasis_zero]; norm_num
  have hvol : MeasureTheory.volume.real (ZSpan.fundamentalDomain planarHexBasis) =
      2 * Real.sqrt 3 := by
    rw [← planarHexFundamentalDomain_def, MeasureTheory.measureReal_def,
      volume_planarHexFundamentalDomain, ENNReal.toReal_ofReal (by positivity)]
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [h0_sq, hvol]; field_simp [h3_ne]; ring

/-- Positive witness: the standard orthonormal basis of `ℝ²` is Gauss-reduced. -/
public theorem isGaussReducedBasis2_basisFun :
    IsGaussReducedBasis2 (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h0 : ‖e.toBasis 0‖ = 1 := e.orthonormal.1 0
  have h1 : ‖e.toBasis 1‖ = 1 := e.orthonormal.1 1
  have hinner : ⟪e.toBasis 0, e.toBasis 1⟫_ℝ = 0 :=
    e.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  rw [isGaussReducedBasis2_iff]
  change ‖e.toBasis 0‖ ≤ ‖e.toBasis 1‖ ∧ |⟪e.toBasis 0, e.toBasis 1⟫_ℝ| ≤ ‖e.toBasis 0‖ ^ 2 / 2
  rw [h0, h1, hinner]; norm_num

/-- Strictness witness: on the standard square lattice `ℤ²`, the shortest nonzero vector satisfies
the strict inequality `‖e 0‖ ^ 2 = 1 < 2 / √3 = (2 / √3) * covolume`. -/
public theorem norm_sq_basisFun_zero_lt_two_div_sqrt_three_mul_covolume :
    ‖(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis 0‖ ^ 2 <
      (2 / Real.sqrt 3) *
        MeasureTheory.volume.real
          (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h0 : ‖e.toBasis 0‖ = 1 := e.orthonormal.1 0
  have hvol : MeasureTheory.volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [volume_real_zspan_fundamentalDomain_fin_two]; simp [e]
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    have hsq : Real.sqrt 3 ^ 2 < (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have h3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  change ‖e.toBasis 0‖ ^ 2 <
    (2 / Real.sqrt 3) * MeasureTheory.volume.real (ZSpan.fundamentalDomain e.toBasis)
  rw [h0, hvol, one_pow, mul_one, one_lt_div h3_pos]
  exact hsqrt_lt

/-- Negative witness: there exists a basis `w` of `ℝ²` satisfying `‖w 0‖ ≤ ‖w 1‖` that is not
Gauss-reduced, witnessed by the sheared basis `((1, 0), (1, 1))` of `ℤ²`. -/
public theorem exists_not_isGaussReducedBasis2 :
    ∃ w : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      ‖w 0‖ ≤ ‖w 1‖ ∧ ¬ IsGaussReducedBasis2 w := by
  let w := basisOfDetNeZero (u₁ := WithLp.toLp 2 ![1, 0]) (u₂ := WithLp.toLp 2 ![1, 1])
    (by norm_num)
  have hw0 : w 0 = WithLp.toLp 2 ![1, 0] := basisOfDetNeZero_zero _
  have hw1 : w 1 = WithLp.toLp 2 ![1, 1] := basisOfDetNeZero_one _
  have hn0 : ‖w 0‖ ^ 2 = 1 := by rw [hw0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hn1 : ‖w 1‖ ^ 2 = 2 := by rw [hw1, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hip : ⟪w 0, w 1⟫_ℝ = 1 := by rw [hw0, hw1, PiLp.inner_apply, Fin.sum_univ_two]; simp
  refine ⟨w, by nlinarith [norm_nonneg (w 0), norm_nonneg (w 1)], ?_⟩
  rw [isGaussReducedBasis2_iff]
  rintro ⟨_, hinner⟩
  rw [hn0, hip, abs_one] at hinner
  linarith

/-- Hypothesis-necessity witness for `exists_int_pair_ne_zero_norm_sq_le`: there exist vectors
`u₁, u₂ ∈ ℝ²` with `u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0` for which no nonzero integer pair `(m, k)`
satisfies `‖(m : ℝ) • u₁ + (k : ℝ) • u₂‖ ^ 2 ≤ (2 / √3) * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0|`. -/
public theorem exists_det_eq_zero_not_exists_int_pair_norm_sq_le :
    ∃ u₁ u₂ : EuclideanSpace ℝ (Fin 2),
      u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 ∧
      ¬ ∃ m k : ℤ, (m, k) ≠ (0, 0) ∧
        ‖(m : ℝ) • u₁ + (k : ℝ) • u₂‖ ^ 2 ≤
          (2 / Real.sqrt 3) * |u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0| := by
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt 2, 0]
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by simp [u₁, u₂]
  refine ⟨u₁, u₂, hdet, ?_⟩
  rintro ⟨m, k, hmk, hle⟩
  rw [hdet, abs_zero, mul_zero] at hle
  have hzero_vec : (m : ℝ) • u₁ + (k : ℝ) • u₂ = 0 :=
    norm_eq_zero.mp (by nlinarith [norm_nonneg ((m : ℝ) • u₁ + (k : ℝ) • u₂)])
  have hcoord : (m : ℝ) + (k : ℝ) * Real.sqrt 2 = 0 := by
    simpa [u₁, u₂] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hzero_vec
  by_cases hk : k = 0
  · have hm : m = 0 := by
      rw [hk, Int.cast_zero, zero_mul, add_zero] at hcoord; exact_mod_cast hcoord
    exact hmk (Prod.ext hm hk)
  · have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hrat : Real.sqrt 2 = ((-m : ℚ) / (k : ℚ) : ℚ) := by
      push_cast; field_simp [hk_real]; linarith
    exact irrational_sqrt_two ⟨(-m : ℚ) / (k : ℚ), hrat.symm⟩

end Witnesses

end EuclideanGeometry
