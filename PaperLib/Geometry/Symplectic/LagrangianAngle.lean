module

public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import TauCeti.Geometry.Symplectic.Complex.Module.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Basic

import PaperLib.Geometry.MeasureTheory.RectifiableCurrent.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Lagrangian Angles, Harvey–Lawson Calibration, Floer Degree, and Simple Multivector Tilt

Pointwise linear-algebraic and geometric foundations for Calabi–Yau special Lagrangian geometry in
`EuclideanSpace ℂ (Fin n)`, Kähler-angle Floer degree formulas for transverse graded Lagrangian
planes, and simple `n`-vector tilt / orthogonal-projection Jacobian discrepancy estimates:

1. **Hermitian symplectic form, holomorphic volume form, and Harvey–Lawson calibration**:
   `TauCeti.SymplecticForm.ofComplexInner` / `stdComplexSymplecticForm` (`ω(u, v) = (⟪u, v⟫_ℂ).im`),
   `TauCeti.stdHolomorphicVolumeForm` (`Ω₀(v) = det (vⱼ i)`), `SU(n)` equivariance, Hadamard
   calibration bounds `‖Ω₀(v)‖ ≤ ∏ i, ‖v i‖`, equality characterizations
   (`‖Ω₀(v)‖ = 1 ↔ Orthonormal ℂ v ↔ IsLagrangian (span ℝ v)`), `TauCeti.lagrangianAngle`, and
   `TauCeti.IsSpecialLagrangianBasis`.
2. **Kähler angles, Floer degree formula, and rotated coordinate Lagrangians**:
   `TauCeti.floerDegree` (`((∑ i, α i) - θ₂ + θ₁) / π`), bounds for `0 < α i < π`, positivity for
   `θ₂ ≤ θ₁`, Poincaré duality `d(α; θ₁, θ₂) + d(π - α; θ₂, θ₁) = n`, phase integrality, and
   diagonal phase-rotated frames `TauCeti.stdRotatedLagrangianBasis`.
3. **Simple `n`-vector blade tilt and orthogonal-projection Jacobian discrepancy**:
   `exteriorPower.inner_ιMulti_eq_det`, `exteriorPower.norm_ιMulti_sub_sq`,
   `exteriorPower.map_starProjection_ιMulti`, `exteriorPower.norm_map_starProjection_ιMulti`, and
   exact / perturbed Jacobian discrepancy bounds for `‖T_u - T_e‖²` and `|1 - ‖(⋀ⁿ P)(T_u)‖|`.
4. **Planar Calabi–Yau witnesses on `EuclideanSpace ℂ (Fin 2)`**:
   calibrated `ℝ² ⊂ ℂ²` (`Ω₀ = 1`), quarter-turn Lagrangian plane (`Ω₀ = i`), and non-Lagrangian
   complex line `ℂ × {0} ⊂ ℂ²` (`Ω₀ = 0`).

## Main declarations

- `TauCeti.SymplecticForm.ofComplexInner`, `TauCeti.SymplecticForm.stdComplexSymplecticForm`
- `TauCeti.stdHolomorphicVolumeForm`, `TauCeti.stdHolomorphicVolumeForm_mulVec`,
  `TauCeti.norm_stdHolomorphicVolumeForm_le_one`, `TauCeti.re_stdHolomorphicVolumeForm_le_one`,
  `TauCeti.norm_stdHolomorphicVolumeForm_eq_one_iff_orthonormal_complex`,
  `TauCeti.orthonormal_complex_iff_isLagrangian`,
  `TauCeti.norm_stdHolomorphicVolumeForm_eq_one_iff_isLagrangian`
- `TauCeti.lagrangianAngle`, `TauCeti.exists_lagrangianAngle_of_orthonormal`,
  `TauCeti.IsSpecialLagrangianBasis`, `TauCeti.isSpecialLagrangianBasis_iff_exists_int_mul_pi`,
  `TauCeti.re_stdHolomorphicVolumeForm_eq_one_iff`
- `TauCeti.floerDegree`, `TauCeti.floerDegree_gt_sub_div_pi`, `TauCeti.floerDegree_pos_of_le`,
  `TauCeti.floerDegree_lt_of_lt_pi`, `TauCeti.floerDegree_add_swap`,
  `TauCeti.exists_int_eq_floerDegree_of_phase_eq`,
  `TauCeti.exists_int_eq_floerDegree_of_phase_eq_or_neg`
- `TauCeti.stdRotatedLagrangianBasis`, `TauCeti.orthonormal_stdRotatedLagrangianBasis`,
  `TauCeti.isLagrangian_span_stdRotatedLagrangianBasis`,
  `TauCeti.stdHolomorphicVolumeForm_stdRotatedLagrangianBasis`,
  `TauCeti.disjoint_span_stdRotatedLagrangianBasis_zero`,
  `TauCeti.isCompl_span_stdRotatedLagrangianBasis_zero`
- `exteriorPower.inner_ιMulti_eq_det`, `exteriorPower.norm_ιMulti_sub_sq`,
  `exteriorPower.map_starProjection_ιMulti`, `exteriorPower.norm_map_starProjection_ιMulti`,
  `exteriorPower.norm_ιMulti_sub_sq_eq_two_mul_one_sub_norm_proj`,
  `exteriorPower.abs_one_sub_norm_proj_eq_half_norm_ιMulti_sub_sq`,
  `exteriorPower.norm_ιMulti_sub_sq_le_of_approx_proj`,
  `exteriorPower.abs_one_sub_le_half_norm_ιMulti_sub_sq`
- `TauCeti.stdComplexLineBasisFinTwo`, `TauCeti.not_isLagrangian_span_stdComplexLineBasisFinTwo`
-/

@[expose] public section

open Module Submodule
open scoped InnerProductSpace ComplexConjugate

/-! ### 1. Hermitian Symplectic Form and Standard Complex Symplectic Form -/

namespace TauCeti.SymplecticForm

section ComplexInner

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The canonical real symplectic form `ω(u, v) = (⟪u, v⟫_ℂ).im` induced by the Hermitian inner
product on a complex inner product space `E`. -/
noncomputable def ofComplexInner : SymplecticForm E :=
  let B : LinearMap.BilinForm ℝ E :=
    LinearMap.mk₂ ℝ (fun u v ↦ (⟪u, v⟫_ℂ).im)
      (fun _ _ _ ↦ by simp [inner_add_left])
      (fun c u _ ↦ by rw [← algebraMap_smul ℂ c u, inner_smul_left]; simp)
      (fun _ _ _ ↦ by simp [inner_add_right])
      (fun c _ v ↦ by rw [← algebraMap_smul ℂ c v, inner_smul_right]; simp)
  have halt : B.IsAlt := fun u ↦ by simpa [B] using inner_self_im (𝕜 := ℂ) u
  { toBilinForm := B
    isAlt := halt
    nondegenerate := halt.isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ by
      have hI : (⟪u, Complex.I • u⟫_ℂ).im = 0 := hu (Complex.I • u)
      rw [inner_smul_right] at hI
      simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add] at hI
      exact inner_self_eq_zero.mp
        (Complex.ext (by simpa using hI) (by simpa using inner_self_im (𝕜 := ℂ) u)) }

@[simp, grind =]
theorem ofComplexInner_apply (u v : E) : ofComplexInner E u v = (⟪u, v⟫_ℂ).im := rfl

/-- `ofComplexInner E` is invariant under the standard complex structure `v ↦ i • v`. -/
theorem ofComplexInner_invariant :
    (ofComplexInner E).Invariant (AlmostComplexStructure.ofComplexModule E) := by
  rw [invariant_iff]
  intro u v
  simp [AlmostComplexStructure.ofComplexModule_apply, inner_smul_left, inner_smul_right]

/-- `ofComplexInner E` tames the standard complex structure `v ↦ i • v`. -/
theorem ofComplexInner_tames :
    (ofComplexInner E).Tames (AlmostComplexStructure.ofComplexModule E) := by
  intro v hv
  rw [ofComplexInner_apply, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right]
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]
  have hsq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [hsq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-- `ofComplexInner E` is compatible with the standard complex structure `v ↦ i • v`. -/
theorem ofComplexInner_compatible :
    (ofComplexInner E).Compatible (AlmostComplexStructure.ofComplexModule E) :=
  Compatible.of_tames (ofComplexInner_invariant E) (ofComplexInner_tames E)

/-- The real bilinear form associated to `ofComplexInner E` and multiplication by `i` is the real
part of the Hermitian inner product. -/
theorem ofComplexInner_associatedBilinForm_apply (u v : E) :
    (ofComplexInner E).associatedBilinForm (AlmostComplexStructure.ofComplexModule E) u v =
      (⟪u, v⟫_ℂ).re := by
  rw [associatedBilinForm_apply, ofComplexInner_apply,
    AlmostComplexStructure.ofComplexModule_apply, inner_smul_right]
  simp

end ComplexInner

/-- The standard linear symplectic form `ω₀(u, v) = (⟪u, v⟫_ℂ).im` on `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def stdComplexSymplecticForm (n : ℕ) :
    SymplecticForm (EuclideanSpace ℂ (Fin n)) :=
  ofComplexInner (EuclideanSpace ℂ (Fin n))

/-- Defining formula for `TauCeti.SymplecticForm.stdComplexSymplecticForm`. -/
theorem stdComplexSymplecticForm_def (n : ℕ) :
    stdComplexSymplecticForm n = ofComplexInner (EuclideanSpace ℂ (Fin n)) := rfl

@[simp, grind =]
theorem stdComplexSymplecticForm_apply (n : ℕ) (u v : EuclideanSpace ℂ (Fin n)) :
    stdComplexSymplecticForm n u v = (⟪u, v⟫_ℂ).im := rfl

/-- Compatibility of `stdComplexSymplecticForm n` with the standard complex structure on `ℂⁿ`. -/
theorem stdComplexSymplecticForm_compatible (n : ℕ) :
    (stdComplexSymplecticForm n).Compatible
      (AlmostComplexStructure.ofComplexModule (EuclideanSpace ℂ (Fin n))) :=
  ofComplexInner_compatible (EuclideanSpace ℂ (Fin n))

end TauCeti.SymplecticForm

/-! ### 2. Holomorphic Volume Form, Harvey–Lawson Calibration, and Special Lagrangian Bases -/

namespace TauCeti

open TauCeti.SymplecticForm

private lemma real_inner_eq_re_complex_inner {ι : Type*} [Fintype ι]
    (u w : EuclideanSpace ℂ ι) : ⟪u, w⟫_ℝ = (⟪u, w⟫_ℂ).re := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Complex.re_sum]
  rfl

/-- Real orthonormality in `EuclideanSpace ℂ ι` is equivalent to unit norms together with pairwise
vanishing of the real parts `(⟪v i, v j⟫_ℂ).re`. -/
theorem orthonormal_real_euclideanSpace_complex_iff {ι α : Type*} [Fintype ι]
    {v : α → EuclideanSpace ℂ ι} :
    Orthonormal ℝ v ↔ (∀ i, ‖v i‖ = 1) ∧ Pairwise fun i j ↦ (⟪v i, v j⟫_ℂ).re = 0 := by
  simp only [Orthonormal, real_inner_eq_re_complex_inner, Pairwise]

/-- Any `ℂ`-orthonormal family in `EuclideanSpace ℂ ι` is also `ℝ`-orthonormal. -/
theorem orthonormal_real_of_complex {ι α : Type*} [Fintype ι] {v : α → EuclideanSpace ℂ ι}
    (hv : Orthonormal ℂ v) : Orthonormal ℝ v :=
  orthonormal_real_euclideanSpace_complex_iff.mpr
    ⟨hv.1, fun _ _ hij ↦ by simp [hv.2 hij]⟩

/-- The standard holomorphic `(n, 0)`-volume form `Ω₀ = dz₁ ∧ ⋯ ∧ dzₙ` on
`EuclideanSpace ℂ (Fin n)`, evaluated on an `n`-tuple `v` as the determinant of the `n × n`
complex matrix whose `j`-th column is `v j`. -/
noncomputable def stdHolomorphicVolumeForm (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) : ℂ :=
  Matrix.det (Matrix.of fun i j ↦ v j i)

/-- Defining formula for `TauCeti.stdHolomorphicVolumeForm`. -/
theorem stdHolomorphicVolumeForm_def (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    stdHolomorphicVolumeForm n v = Matrix.det (Matrix.of fun i j ↦ v j i) := rfl

/-- `stdHolomorphicVolumeForm n v` agrees with the coordinate determinant of `v` in the standard
complex orthonormal basis of `EuclideanSpace ℂ (Fin n)`. -/
theorem stdHolomorphicVolumeForm_eq_basisFun_det (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    stdHolomorphicVolumeForm n v = (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.det v := by
  rw [stdHolomorphicVolumeForm_def, Module.Basis.det_apply]
  congr 1

@[simp, grind =]
theorem stdHolomorphicVolumeForm_basisFun (n : ℕ) :
    stdHolomorphicVolumeForm n (EuclideanSpace.basisFun (Fin n) ℂ) = 1 := by
  rw [stdHolomorphicVolumeForm_eq_basisFun_det]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).toBasis.det_self

@[simp, grind =]
theorem stdHolomorphicVolumeForm_single_one (n : ℕ) :
    stdHolomorphicVolumeForm n (fun i ↦ EuclideanSpace.single i (1 : ℂ)) = 1 := by
  have h : (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℂ)) =
      ⇑(EuclideanSpace.basisFun (Fin n) ℂ) := by
    ext i j; simp
  rw [h, stdHolomorphicVolumeForm_basisFun]

/-- Complex-linear / unitary equivariance of the standard holomorphic volume form: left-multiplying
every column vector `v j` by `U : Matrix (Fin n) (Fin n) ℂ` multiplies `Ω₀(v)` by `det U`. -/
theorem stdHolomorphicVolumeForm_mulVec (n : ℕ) (U : Matrix (Fin n) (Fin n) ℂ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    stdHolomorphicVolumeForm n (fun j ↦ WithLp.toLp 2 (U.mulVec (v j).ofLp)) =
      Matrix.det U * stdHolomorphicVolumeForm n v := by
  rw [stdHolomorphicVolumeForm_def, stdHolomorphicVolumeForm_def, ← Matrix.det_mul]
  congr 1

/-- Special unitary (`det U = 1`) invariance of `stdHolomorphicVolumeForm`. -/
theorem stdHolomorphicVolumeForm_mulVec_of_det_eq_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : Matrix.det U = 1) (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    stdHolomorphicVolumeForm n (fun j ↦ WithLp.toLp 2 (U.mulVec (v j).ofLp)) =
      stdHolomorphicVolumeForm n v := by
  rw [stdHolomorphicVolumeForm_mulVec, hU, one_mul]

/-- Hadamard's inequality for `stdHolomorphicVolumeForm`: `‖Ω₀(v)‖ ≤ ∏ i, ‖v i‖`. -/
theorem norm_stdHolomorphicVolumeForm_le_prod_norm (n : ℕ)
    (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    ‖stdHolomorphicVolumeForm n v‖ ≤ ∏ i, ‖v i‖ := by
  rw [stdHolomorphicVolumeForm_eq_basisFun_det]
  exact (EuclideanSpace.basisFun (Fin n) ℂ).norm_det_le_prod_norm v

/-- **Harvey–Lawson calibration bound** (modulus form): for any `n`-tuple `v` of vectors of norm at
most `1` (in particular any real-orthonormal `n`-tuple), `‖Ω₀(v)‖ ≤ 1`. -/
theorem norm_stdHolomorphicVolumeForm_le_one {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖stdHolomorphicVolumeForm n v‖ ≤ 1 :=
  calc ‖stdHolomorphicVolumeForm n v‖
      ≤ ∏ i, ‖v i‖ := norm_stdHolomorphicVolumeForm_le_prod_norm n v
    _ ≤ ∏ _i : Fin n, (1 : ℝ) := by gcongr with i; exact hv i
    _ = 1 := by simp

/-- **Harvey–Lawson calibration bound** (real-part form): for any `n`-tuple `v` of vectors of norm
at most `1` (in particular any real-orthonormal `n`-tuple), `(Ω₀(v)).re ≤ 1`. -/
theorem re_stdHolomorphicVolumeForm_le_one {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : ∀ i, ‖v i‖ ≤ 1) : (stdHolomorphicVolumeForm n v).re ≤ 1 :=
  (Complex.re_le_norm _).trans (norm_stdHolomorphicVolumeForm_le_one hv)

/-- Any `ℂ`-orthonormal `n`-tuple in `EuclideanSpace ℂ (Fin n)` has unit holomorphic volume norm
`‖Ω₀(v)‖ = 1`. -/
theorem norm_stdHolomorphicVolumeForm_of_orthonormal {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℂ v) :
    ‖stdHolomorphicVolumeForm n v‖ = 1 := by
  have hsq : (‖stdHolomorphicVolumeForm n v‖ : ℂ) ^ 2 = 1 := by
    have hgram := ((EuclideanSpace.basisFun (Fin n) ℂ).det_gram_eq_norm_det_sq v).symm
    rwa [← stdHolomorphicVolumeForm_eq_basisFun_det, Matrix.gram_eq_one_iff_orthonormal.mpr hv,
      Matrix.det_one] at hgram
  have hsq_real : ‖stdHolomorphicVolumeForm n v‖ ^ 2 = 1 := by exact_mod_cast hsq
  exact (sq_eq_one_iff.mp hsq_real).resolve_right
    (by linarith [norm_nonneg (stdHolomorphicVolumeForm n v)])

private lemma forall_eq_one_of_prod_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i ≤ 1) (hprod : ∏ i, f i = 1) (i : ι) : f i = 1 := by
  classical
  by_contra hne
  have hlt : f i < 1 := lt_of_le_of_ne (h1 i) hne
  have hsplit : f i * ∏ j ∈ Finset.univ.erase i, f j = 1 := by
    rw [Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i), hprod]
  have hrest0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, f j := Finset.prod_nonneg fun j _ ↦ h0 j
  have hrest1 : ∏ j ∈ Finset.univ.erase i, f j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ ↦ h0 j) (fun j _ ↦ h1 j)
  rcases hrest0.eq_or_lt with hzero | hpos
  · exact zero_ne_one (by rwa [← hzero, mul_zero] at hsplit)
  · exact (lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt hpos) (by linarith)).ne hsplit

/-- **Hadamard / Harvey–Lawson equality criterion (`ℂ`-orthonormality)**: for any `n`-tuple `v` of
unit vectors in `EuclideanSpace ℂ (Fin n)`, `‖Ω₀(v)‖ = 1` holds if and only if `v` is
`ℂ`-orthonormal. -/
theorem norm_stdHolomorphicVolumeForm_eq_one_iff_orthonormal_complex {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : ∀ i, ‖v i‖ = 1) :
    ‖stdHolomorphicVolumeForm n v‖ = 1 ↔ Orthonormal ℂ v := by
  refine ⟨fun hdet ↦ ?_, norm_stdHolomorphicVolumeForm_of_orthonormal⟩
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have hfin : finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis hfin v
  have hprod : ∏ i : Fin n, ‖⟪e i, v i⟫_ℂ‖ = 1 := by
    have hfactor : b.toBasis.det v = b.toBasis.det e * e.toBasis.det v := by
      simpa using DFunLike.congr_fun (b.toBasis.det.eq_smul_basis_det e.toBasis) v
    have hnorm : ‖b.toBasis.det v‖ = ∏ i : Fin n, ‖⟪e i, v i⟫_ℂ‖ := by
      rw [hfactor, norm_mul, b.det_to_matrix_orthonormalBasis e, one_mul,
        InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod]
    rwa [← stdHolomorphicVolumeForm_eq_basisFun_det, hdet, eq_comm] at hnorm
  have hdiag (i : Fin n) : ‖⟪e i, v i⟫_ℂ‖ = 1 :=
    forall_eq_one_of_prod_eq_one (fun j ↦ norm_nonneg _)
      (fun j ↦ by simpa [e.norm_eq_one j, hv j] using norm_inner_le_norm (𝕜 := ℂ) (e j) (v j))
      hprod i
  have hoff (i j : Fin n) (hij : j ≠ i) : ⟪e j, v i⟫_ℂ = 0 := by
    have hparseval := e.sum_sq_norm_inner_right (v i)
    rw [hv i, one_pow, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i,
      one_pow] at hparseval
    have hsum0 : ∑ k ∈ Finset.univ.erase i, ‖⟪e k, v i⟫_ℂ‖ ^ 2 = 0 := by linarith
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum0 j
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hcol (i : Fin n) : v i = ⟪e i, v i⟫_ℂ • e i := by
    have hrepr := (e.sum_repr' (v i)).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrepr
    have hrest : ∑ j ∈ Finset.univ.erase i, ⟪e j, v i⟫_ℂ • e j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hoff i j (Finset.mem_erase.mp hj).1, zero_smul]
    rwa [hrest, add_zero] at hrepr
  refine ⟨hv, fun {i k} hik ↦ ?_⟩
  change ⟪v i, v k⟫_ℂ = 0
  rw [hcol i, hcol k, inner_smul_left, inner_smul_right, e.orthonormal.2 hik, mul_zero, mul_zero]

/-- For any real-orthonormal `n`-tuple `v` in `EuclideanSpace ℂ (Fin n)`, `v` is `ℂ`-orthonormal if
and only if its real span is Lagrangian for `stdComplexSymplecticForm n`. -/
theorem orthonormal_complex_iff_isLagrangian {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : Orthonormal ℝ v) :
    Orthonormal ℂ v ↔
      (stdComplexSymplecticForm n).IsLagrangian (Submodule.span ℝ (Set.range v)) := by
  have hre : Pairwise fun i j ↦ (⟪v i, v j⟫_ℂ).re = 0 :=
    (orthonormal_real_euclideanSpace_complex_iff.mp hv).2
  constructor
  · intro hC
    have hiso : (stdComplexSymplecticForm n).IsIsotropic (Submodule.span ℝ (Set.range v)) := by
      rw [SymplecticForm.isIsotropic_span_iff]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · exact (stdComplexSymplecticForm n).self_eq_zero (v i)
      · simp [hC.2 hij]
    refine hiso.isLagrangian_of_finrank ?_
    rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin,
      finrank_real_of_complex, finrank_euclideanSpace_fin]
  · intro hLag
    refine ⟨hv.1, fun {i j} hij ↦ ?_⟩
    have him : (⟪v i, v j⟫_ℂ).im = 0 := by
      simpa using hLag.symplecticForm_apply_eq_zero
        (Submodule.subset_span (Set.mem_range_self i))
        (Submodule.subset_span (Set.mem_range_self j))
    exact Complex.ext (hre hij) him

/-- **Harvey–Lawson Lagrangian calibration characterization**: for any real-orthonormal `n`-tuple
`v` in `EuclideanSpace ℂ (Fin n)`, `‖Ω₀(v)‖ = 1` holds if and only if the real span of `v` is
Lagrangian for `stdComplexSymplecticForm n`. -/
theorem norm_stdHolomorphicVolumeForm_eq_one_iff_isLagrangian {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℝ v) :
    ‖stdHolomorphicVolumeForm n v‖ = 1 ↔
      (stdComplexSymplecticForm n).IsLagrangian (Submodule.span ℝ (Set.range v)) :=
  (norm_stdHolomorphicVolumeForm_eq_one_iff_orthonormal_complex hv.1).trans
    (orthonormal_complex_iff_isLagrangian hv)

/-- The principal Lagrangian angle `θ(v) = arg Ω₀(v) ∈ (-π, π]` of an `n`-frame `v` in
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def lagrangianAngle (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Fin n)) : ℝ :=
  (stdHolomorphicVolumeForm n v).arg

/-- Defining formula for `TauCeti.lagrangianAngle`. -/
theorem lagrangianAngle_def (n : ℕ) (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    lagrangianAngle n v = (stdHolomorphicVolumeForm n v).arg := rfl

/-- On any `ℂ`-orthonormal `n`-frame `v`, `exp(i · lagrangianAngle n v) = Ω₀(v)`. -/
theorem exp_lagrangianAngle_mul_I {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : Orthonormal ℂ v) :
    Complex.exp (lagrangianAngle n v * Complex.I) = stdHolomorphicVolumeForm n v := by
  have h := Complex.norm_mul_exp_arg_mul_I (stdHolomorphicVolumeForm n v)
  rwa [norm_stdHolomorphicVolumeForm_of_orthonormal hv, Complex.ofReal_one, one_mul,
    ← lagrangianAngle_def] at h

/-- Any `ℂ`-orthonormal `n`-tuple `v` in `EuclideanSpace ℂ (Fin n)` has unit holomorphic volume
norm and admits a real Lagrangian angle `θ` with `Ω₀(v) = exp(θ i)`. -/
theorem exists_lagrangianAngle_of_orthonormal {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : Orthonormal ℂ v) :
    ‖stdHolomorphicVolumeForm n v‖ = 1 ∧
      ∃ θ : ℝ, stdHolomorphicVolumeForm n v = Complex.exp (θ * Complex.I) :=
  ⟨norm_stdHolomorphicVolumeForm_of_orthonormal hv,
    lagrangianAngle n v, (exp_lagrangianAngle_mul_I hv).symm⟩

/-- An `n`-tuple `v` in `EuclideanSpace ℂ (Fin n)` is a *special Lagrangian basis* (of zero or `π`
phase) if it is `ℂ`-orthonormal and `(Ω₀(v)).im = 0`. -/
def IsSpecialLagrangianBasis {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n)) : Prop :=
  Orthonormal ℂ v ∧ (stdHolomorphicVolumeForm n v).im = 0

/-- Defining formula for `TauCeti.IsSpecialLagrangianBasis`. -/
theorem isSpecialLagrangianBasis_def {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin n)) :
    IsSpecialLagrangianBasis v = (Orthonormal ℂ v ∧ (stdHolomorphicVolumeForm n v).im = 0) := rfl

@[simp, grind =]
theorem isSpecialLagrangianBasis_iff {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)} :
    IsSpecialLagrangianBasis v ↔ Orthonormal ℂ v ∧ (stdHolomorphicVolumeForm n v).im = 0 :=
  Iff.rfl

/-- The real span of a special Lagrangian basis is Lagrangian for `stdComplexSymplecticForm n`. -/
theorem IsSpecialLagrangianBasis.isLagrangian {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : IsSpecialLagrangianBasis v) :
    (stdComplexSymplecticForm n).IsLagrangian (Submodule.span ℝ (Set.range v)) :=
  (orthonormal_complex_iff_isLagrangian (orthonormal_real_of_complex hv.1)).mp hv.1

/-- A frame is a special Lagrangian basis if and only if it is `ℂ`-orthonormal and `Ω₀(v) = ±1`. -/
theorem isSpecialLagrangianBasis_iff_eq_one_or_neg_one {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} :
    IsSpecialLagrangianBasis v ↔
      Orthonormal ℂ v ∧ (stdHolomorphicVolumeForm n v = 1 ∨ stdHolomorphicVolumeForm n v = -1) := by
  refine ⟨fun ⟨hv, him⟩ ↦ ⟨hv, ?_⟩, fun ⟨hv, hpm⟩ ↦ ⟨hv, ?_⟩⟩
  · set z := stdHolomorphicVolumeForm n v
    have hnorm : ‖z‖ = 1 := norm_stdHolomorphicVolumeForm_of_orthonormal hv
    have hsq : z.re ^ 2 = 1 := by
      have hz := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply, him, mul_zero, add_zero, hnorm, one_pow, ← sq] at hz
      exact hz
    rcases sq_eq_one_iff.mp hsq with hre | hre
    · exact Or.inl (Complex.ext (by simpa using hre) (by simpa using him))
    · exact Or.inr (Complex.ext (by simpa using hre) (by simpa using him))
  · rcases hpm with h | h <;> simp [h]

/-- A frame is a special Lagrangian basis if and only if it is `ℂ`-orthonormal and its holomorphic
volume equals `exp(k π i)` for some integer `k : ℤ`. -/
theorem isSpecialLagrangianBasis_iff_exists_int_mul_pi {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} :
    IsSpecialLagrangianBasis v ↔
      Orthonormal ℂ v ∧
        ∃ k : ℤ, stdHolomorphicVolumeForm n v = Complex.exp (k * Real.pi * Complex.I) := by
  rw [isSpecialLagrangianBasis_iff_eq_one_or_neg_one]
  refine and_congr_right fun hv ↦ ⟨fun hpm ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · rcases hpm with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h, Complex.exp_pi_mul_I]⟩
  · have him : (stdHolomorphicVolumeForm n v).im = 0 := by
      rw [hk]
      have hcast : (k : ℂ) * ↑Real.pi * Complex.I = ↑((k : ℝ) * Real.pi) * Complex.I := by
        push_cast; ring
      rw [hcast, Complex.exp_ofReal_mul_I_im, Real.sin_int_mul_pi]
    exact (isSpecialLagrangianBasis_iff_eq_one_or_neg_one.mp ⟨hv, him⟩).2

/-- **Calibrated special Lagrangian equality characterization**: for any `n`-tuple `v` of unit
vectors in `EuclideanSpace ℂ (Fin n)`, `(Ω₀(v)).re = 1` holds if and only if `v` is
`ℂ`-orthonormal and `Ω₀(v) = 1`. -/
theorem re_stdHolomorphicVolumeForm_eq_one_iff {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin n)}
    (hv : ∀ i, ‖v i‖ = 1) :
    (stdHolomorphicVolumeForm n v).re = 1 ↔
      Orthonormal ℂ v ∧ stdHolomorphicVolumeForm n v = 1 := by
  refine ⟨fun hre ↦ ?_, fun ⟨_, h1⟩ ↦ by simp [h1]⟩
  set z := stdHolomorphicVolumeForm n v
  have hle : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have hnorm : ‖z‖ ≤ 1 := norm_stdHolomorphicVolumeForm_le_one fun i ↦ (hv i).le
    have hsq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
    rwa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq] at hsq
  have him : z.im = 0 := by
    have him_sq : z.im ^ 2 ≤ 0 := by nlinarith [hre]
    exact sq_eq_zero_iff.mp (le_antisymm him_sq (sq_nonneg _))
  have hz1 : z = 1 := Complex.ext (by simpa using hre) (by simpa using him)
  refine ⟨(norm_stdHolomorphicVolumeForm_eq_one_iff_orthonormal_complex hv).mp ?_, hz1⟩
  simp [z, hz1]

/-! ### 3. Kähler Angles, Floer Degree, and Phase-Rotated Coordinate Lagrangians -/

/-- The **Floer degree** `((∑ i, α i) - θ₂ + θ₁) / π` of an intersection point between two graded
Lagrangian subspaces of phases `θ₁, θ₂` separated by Kähler angles `α : Fin n → ℝ`. -/
noncomputable def floerDegree {n : ℕ} (α : Fin n → ℝ) (θ₁ θ₂ : ℝ) : ℝ :=
  ((∑ i, α i) - θ₂ + θ₁) / Real.pi

/-- Defining formula for `TauCeti.floerDegree`. -/
theorem floerDegree_def {n : ℕ} (α : Fin n → ℝ) (θ₁ θ₂ : ℝ) :
    floerDegree α θ₁ θ₂ = ((∑ i, α i) - θ₂ + θ₁) / Real.pi := rfl

/-- Non-strict lower bound `(θ₁ - θ₂) / π ≤ floerDegree α θ₁ θ₂` when all `α i ≥ 0`. -/
theorem floerDegree_ge_sub_div_pi {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 ≤ α i) (θ₁ θ₂ : ℝ) :
    (θ₁ - θ₂) / Real.pi ≤ floerDegree α θ₁ θ₂ := by
  rw [floerDegree_def, div_le_div_iff_of_pos_right Real.pi_pos]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ hα i]

/-- Strict lower bound `(θ₁ - θ₂) / π < floerDegree α θ₁ θ₂` when `0 < n` and all `0 < α i`. -/
theorem floerDegree_gt_sub_div_pi {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    (θ₁ θ₂ : ℝ) : (θ₁ - θ₂) / Real.pi < floerDegree α θ₁ θ₂ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [floerDegree_def, div_lt_div_iff_of_pos_right Real.pi_pos]
  have hsum : 0 < ∑ i : Fin n, α i :=
    Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  linarith

/-- Strict positivity `0 < floerDegree α θ₁ θ₂` when `0 < n`, all `0 < α i`, and `θ₂ ≤ θ₁`. -/
theorem floerDegree_pos_of_le {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    {θ₁ θ₂ : ℝ} (hθ : θ₂ ≤ θ₁) : 0 < floerDegree α θ₁ θ₂ := by
  refine lt_of_le_of_lt ?_ (floerDegree_gt_sub_div_pi hn hα θ₁ θ₂)
  exact div_nonneg (sub_nonneg.mpr hθ) Real.pi_pos.le

/-- Nonvanishing `floerDegree α θ₁ θ₂ ≠ 0` when `0 < n`, all `0 < α i`, and `θ₂ ≤ θ₁`. -/
theorem floerDegree_ne_zero_of_le {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    {θ₁ θ₂ : ℝ} (hθ : θ₂ ≤ θ₁) : floerDegree α θ₁ θ₂ ≠ 0 :=
  (floerDegree_pos_of_le hn hα hθ).ne'

/-- Non-strict upper bound `floerDegree α θ₁ θ₂ ≤ n + (θ₁ - θ₂) / π` when all `α i ≤ π`. -/
theorem floerDegree_le_of_le_pi {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, α i ≤ Real.pi) (θ₁ θ₂ : ℝ) :
    floerDegree α θ₁ θ₂ ≤ n + (θ₁ - θ₂) / Real.pi := by
  have hsum : ∑ i : Fin n, α i ≤ n * Real.pi := by
    calc ∑ i : Fin n, α i ≤ ∑ _i : Fin n, Real.pi := Finset.sum_le_sum fun i _ ↦ hα i
      _ = n * Real.pi := by simp
  rw [floerDegree_def, ← mul_div_cancel_right₀ (n : ℝ) Real.pi_ne_zero, ← add_div,
    div_le_div_iff_of_pos_right Real.pi_pos]
  linarith

/-- Strict upper bound `floerDegree α θ₁ θ₂ < n + (θ₁ - θ₂) / π` when `0 < n` and all `α i < π`. -/
theorem floerDegree_lt_of_lt_pi {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hα : ∀ i, α i < Real.pi)
    (θ₁ θ₂ : ℝ) : floerDegree α θ₁ θ₂ < n + (θ₁ - θ₂) / Real.pi := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsum : ∑ i : Fin n, α i < n * Real.pi := by
    calc ∑ i : Fin n, α i < ∑ _i : Fin n, Real.pi :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hα i
      _ = n * Real.pi := by simp
  rw [floerDegree_def, ← mul_div_cancel_right₀ (n : ℝ) Real.pi_ne_zero, ← add_div,
    div_lt_div_iff_of_pos_right Real.pi_pos]
  linarith

/-- **Poincaré duality for `floerDegree`**: swapping `(θ₁, θ₂)` and replacing each Kähler angle
`α i` by its supplement `π - α i` sums to the complex dimension `n`. -/
theorem floerDegree_add_swap {n : ℕ} (α : Fin n → ℝ) (θ₁ θ₂ : ℝ) :
    floerDegree α θ₁ θ₂ + floerDegree (fun i ↦ Real.pi - α i) θ₂ θ₁ = n := by
  rw [floerDegree_def, floerDegree_def, ← add_div, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnum :
      ((∑ i, α i) - θ₂ + θ₁ + (↑n * Real.pi - ∑ i, α i - θ₁ + θ₂)) = ↑n * Real.pi := by ring
  rw [hnum, mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- If the graded phases satisfy `exp(θ₂ i) = exp(θ₁ i) ∏ i, exp(α i · i)`, then
`floerDegree α θ₁ θ₂` is an even integer `2 * m`. -/
theorem exists_even_eq_floerDegree_of_phase_eq {n : ℕ} {α : Fin n → ℝ} {θ₁ θ₂ : ℝ}
    (hphase :
      Complex.exp (θ₂ * Complex.I) =
        Complex.exp (θ₁ * Complex.I) * ∏ i, Complex.exp (α i * Complex.I)) :
    ∃ m : ℤ, floerDegree α θ₁ θ₂ = (2 * m : ℤ) := by
  rw [← Complex.exp_sum, ← Complex.exp_add] at hphase
  have hexp :
      Complex.exp (↑((∑ i, α i) + θ₁) * Complex.I) = Complex.exp (↑θ₂ * Complex.I) := by
    rw [hphase]
    congr 1
    push_cast
    rw [add_mul, Finset.sum_mul, add_comm]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨m, ?_⟩
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, Complex.add_im] at him
  have hreal : (∑ i, α i) + θ₁ = θ₂ + (m : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc] using him
  rw [floerDegree_def]
  push_cast
  have hsub : (∑ i, α i) - θ₂ + θ₁ = (2 * (m : ℝ)) * Real.pi := by linarith
  rw [hsub, mul_div_cancel_right₀ _ Real.pi_ne_zero]

/-- **Floer degree integrality** (oriented phase equality): if
`exp(θ₂ i) = exp(θ₁ i) ∏ i, exp(α i · i)`, then `floerDegree α θ₁ θ₂` is an integer. -/
theorem exists_int_eq_floerDegree_of_phase_eq {n : ℕ} {α : Fin n → ℝ} {θ₁ θ₂ : ℝ}
    (hphase :
      Complex.exp (θ₂ * Complex.I) =
        Complex.exp (θ₁ * Complex.I) * ∏ i, Complex.exp (α i * Complex.I)) :
    ∃ k : ℤ, floerDegree α θ₁ θ₂ = k := by
  obtain ⟨m, hm⟩ := exists_even_eq_floerDegree_of_phase_eq hphase
  exact ⟨2 * m, hm⟩

/-- **Floer degree integrality up to orientation sign**: if
`exp(θ₂ i) = ± exp(θ₁ i) ∏ i, exp(α i · i)`, then `floerDegree α θ₁ θ₂` is an integer. -/
theorem exists_int_eq_floerDegree_of_phase_eq_or_neg {n : ℕ} {α : Fin n → ℝ} {θ₁ θ₂ : ℝ}
    (hphase :
      Complex.exp (θ₂ * Complex.I) =
          Complex.exp (θ₁ * Complex.I) * ∏ i, Complex.exp (α i * Complex.I) ∨
        Complex.exp (θ₂ * Complex.I) =
          -(Complex.exp (θ₁ * Complex.I) * ∏ i, Complex.exp (α i * Complex.I))) :
    ∃ k : ℤ, floerDegree α θ₁ θ₂ = k := by
  rcases hphase with hpos | hneg
  · exact exists_int_eq_floerDegree_of_phase_eq hpos
  · have hshift :
        Complex.exp (↑(θ₂ - Real.pi) * Complex.I) =
          Complex.exp (θ₁ * Complex.I) * ∏ i, Complex.exp (α i * Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, hneg, Complex.exp_pi_mul_I, div_neg, div_one, neg_neg]
    obtain ⟨m, hm⟩ := exists_even_eq_floerDegree_of_phase_eq hshift
    refine ⟨2 * m - 1, ?_⟩
    rw [floerDegree_def] at hm ⊢
    have hnum : (∑ i, α i) - (θ₂ - Real.pi) + θ₁ = ((∑ i, α i) - θ₂ + θ₁) + Real.pi := by ring
    rw [hnum, add_div, div_self Real.pi_ne_zero] at hm
    push_cast at hm ⊢
    linarith

/-- The standard diagonal phase-rotated coordinate frame
`i ↦ exp(α i · i) • EuclideanSpace.single i 1` in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def stdRotatedLagrangianBasis {n : ℕ} (α : Fin n → ℝ) :
    Fin n → EuclideanSpace ℂ (Fin n) :=
  fun i ↦ Complex.exp (α i * Complex.I) • EuclideanSpace.single i 1

/-- Defining formula for `TauCeti.stdRotatedLagrangianBasis`. -/
theorem stdRotatedLagrangianBasis_def {n : ℕ} (α : Fin n → ℝ) :
    stdRotatedLagrangianBasis α =
      fun i ↦ Complex.exp (α i * Complex.I) • EuclideanSpace.single i 1 := rfl

@[simp, grind =]
theorem stdRotatedLagrangianBasis_apply {n : ℕ} (α : Fin n → ℝ) (i j : Fin n) :
    stdRotatedLagrangianBasis α i j =
      if j = i then Complex.exp (α i * Complex.I) else 0 := by
  simp [stdRotatedLagrangianBasis]

@[simp, grind =]
theorem stdRotatedLagrangianBasis_zero {n : ℕ} (i : Fin n) :
    stdRotatedLagrangianBasis (0 : Fin n → ℝ) i = EuclideanSpace.single i 1 := by
  simp [stdRotatedLagrangianBasis]

/-- `stdRotatedLagrangianBasis α` is `ℂ`-orthonormal for every `α : Fin n → ℝ`. -/
theorem orthonormal_stdRotatedLagrangianBasis {n : ℕ} (α : Fin n → ℝ) :
    Orthonormal ℂ (stdRotatedLagrangianBasis α) := by
  refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
  · dsimp only [stdRotatedLagrangianBasis]
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, PiLp.norm_single, norm_one]
  · change ⟪Complex.exp (α i * Complex.I) • EuclideanSpace.single i (1 : ℂ),
        Complex.exp (α j * Complex.I) • EuclideanSpace.single j (1 : ℂ)⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right]
    have hsingle : ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ = 0 := by
      simpa using (EuclideanSpace.basisFun (Fin n) ℂ).orthonormal.2 hij
    simp [hsingle]

/-- `stdRotatedLagrangianBasis α` is `ℝ`-orthonormal for every `α : Fin n → ℝ`. -/
theorem orthonormal_real_stdRotatedLagrangianBasis {n : ℕ} (α : Fin n → ℝ) :
    Orthonormal ℝ (stdRotatedLagrangianBasis α) :=
  orthonormal_real_of_complex (orthonormal_stdRotatedLagrangianBasis α)

/-- The real span of `stdRotatedLagrangianBasis α` is Lagrangian for
`stdComplexSymplecticForm n`. -/
theorem isLagrangian_span_stdRotatedLagrangianBasis {n : ℕ} (α : Fin n → ℝ) :
    (stdComplexSymplecticForm n).IsLagrangian
      (Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis α))) :=
  (orthonormal_complex_iff_isLagrangian (orthonormal_real_stdRotatedLagrangianBasis α)).mp
    (orthonormal_stdRotatedLagrangianBasis α)

@[simp, grind =]
theorem stdHolomorphicVolumeForm_stdRotatedLagrangianBasis {n : ℕ} (α : Fin n → ℝ) :
    stdHolomorphicVolumeForm n (stdRotatedLagrangianBasis α) =
      Complex.exp ((∑ i, α i) * Complex.I) := by
  rw [stdHolomorphicVolumeForm_def]
  have hdiag :
      (Matrix.of fun i j : Fin n ↦ stdRotatedLagrangianBasis α j i) =
        Matrix.diagonal (fun i : Fin n ↦ Complex.exp (α i * Complex.I)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.det_diagonal, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]

/-- When `0 < α i < π` for every `i`, the real coordinate plane `ℝⁿ` and the rotated Lagrangian
plane spanned by `stdRotatedLagrangianBasis α` are disjoint (`L₀ ∩ L_α = {0}`). -/
theorem disjoint_span_stdRotatedLagrangianBasis_zero {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i < Real.pi) :
    Disjoint (Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis (0 : Fin n → ℝ))))
      (Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis α))) := by
  have him0 : ∀ y ∈ Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis (0 : Fin n → ℝ))),
      ∀ i : Fin n, (y i).im = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      intro i
      simp only [stdRotatedLagrangianBasis_zero, EuclideanSpace.single, PiLp.single_apply]
      split_ifs <;> simp
    | zero => intro i; simp
    | add u w _ _ hu hw => intro i; simp [hu i, hw i]
    | smul r u _ hu => intro i; simp [Complex.real_smul, hu i]
  rw [Submodule.disjoint_def]
  intro x hx0 hxα
  have hx_im := him0 x hx0
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxα
  have hc0 : ∀ i : Fin n, c i = 0 := fun i ↦ by
    have hi := hx_im i
    have hcoord : (∑ j : Fin n, c j • stdRotatedLagrangianBasis α j) i =
        (c i : ℂ) * Complex.exp (α i * Complex.I) := by
      simp [Finset.sum_apply, Complex.real_smul]
    rw [hcoord] at hi
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, zero_mul, add_zero] at hi
    have hsin : Real.sin (α i) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (hα i).1 (hα i).2).ne'
    exact (mul_eq_zero.mp hi).resolve_right hsin
  simp [hc0]

/-- When `0 < α i < π` for every `i`, the real coordinate plane `ℝⁿ` and the rotated Lagrangian
plane spanned by `stdRotatedLagrangianBasis α` are complementary (`ℝⁿ ⊕ L_α = ℂⁿ`). -/
theorem isCompl_span_stdRotatedLagrangianBasis_zero {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ i, 0 < α i ∧ α i < Real.pi) :
    IsCompl (Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis (0 : Fin n → ℝ))))
      (Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis α))) := by
  have hdisj := disjoint_span_stdRotatedLagrangianBasis_zero hα
  refine ⟨hdisj, codisjoint_iff.mpr ?_⟩
  apply eq_top_of_finrank_eq
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis (0 : Fin n → ℝ))))
    (Submodule.span ℝ (Set.range (stdRotatedLagrangianBasis α)))
  rw [hdisj.eq_bot, finrank_bot, add_zero,
    finrank_span_eq_card (orthonormal_real_stdRotatedLagrangianBasis 0).linearIndependent,
    finrank_span_eq_card (orthonormal_real_stdRotatedLagrangianBasis α).linearIndependent,
    Fintype.card_fin] at hadd
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]
  omega

end TauCeti

/-! ### 4. Oriented Simple `n`-Vector Blade Tilt and Orthogonal-Projection Discrepancy -/

namespace exteriorPower

open scoped RealInnerProductSpace

section BladeTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

/-- The Hilbert inner product of two simple `n`-vectors `u₁ ∧ ⋯ ∧ uₙ` and `e₁ ∧ ⋯ ∧ eₙ` in
`⋀[ℝ]^n E` equals the Gram cross-determinant `det (⟪u i, e j⟫_ℝ)`. -/
theorem inner_ιMulti_eq_det (u e : Fin n → E) :
    ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫ = Matrix.det (Matrix.of fun i j ↦ ⟪u i, e j⟫) := by
  rw [inner_ιMulti_ιMulti, ← Matrix.det_transpose]
  rfl

/-- For two orthonormal `n`-tuples `u, e : Fin n → E`, the squared distance between their simple
`n`-blades `T_u = u₁ ∧ ⋯ ∧ uₙ` and `T_e = e₁ ∧ ⋯ ∧ eₙ` satisfies
`‖T_u - T_e‖ ^ 2 = 2 * (1 - ⟪T_u, T_e⟫_ℝ)`. -/
theorem norm_ιMulti_sub_sq {u e : Fin n → E} (hu : Orthonormal ℝ u) (he : Orthonormal ℝ e) :
    ‖ιMulti ℝ n u - ιMulti ℝ n e‖ ^ 2 = 2 * (1 - ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫) := by
  rw [norm_sub_sq_real, norm_ιMulti_of_orthonormal hu, norm_ιMulti_of_orthonormal he]
  ring

/-- Pushing a simple `n`-vector `T_u = u₁ ∧ ⋯ ∧ uₙ` forward under the orthogonal projection
`P = (span ℝ (range e)).starProjection` onto the span of an orthonormal `n`-tuple `e` yields
`⟪T_u, T_e⟫_ℝ • T_e`. -/
theorem map_starProjection_ιMulti (u : Fin n → E) {e : Fin n → E} (he : Orthonormal ℝ e) :
    map n (Submodule.span ℝ (Set.range e)).starProjection.toLinearMap (ιMulti ℝ n u) =
      ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫ • ιMulti ℝ n e := by
  set W := Submodule.span ℝ (Set.range e)
  let bW : OrthonormalBasis (Fin n) ℝ W :=
    (Module.Basis.span he.linearIndependent).toOrthonormalBasis
      ⟨fun i ↦ by simpa [Module.Basis.span_apply] using he.1 i,
        fun {i j} hij ↦ by simpa [Module.Basis.span_apply] using he.2 hij⟩
  have hbW_coe (i : Fin n) : (bW i : E) = e i := by
    have h1 : bW i = Module.Basis.span he.linearIndependent i := by
      rw [← bW.coe_toBasis]
      exact congrFun (congrArg DFunLike.coe (Module.Basis.toBasis_toOrthonormalBasis _ _)) i
    rw [h1, Module.Basis.span_apply]
  let uW : Fin n → W := fun i ↦ ⟨W.starProjection (u i), Submodule.starProjection_apply_mem W (u i)⟩
  have hdet : bW.toBasis.det uW = ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫ := by
    rw [Module.Basis.det_apply, inner_ιMulti_eq_det, ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Module.Basis.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    change ⟪(bW j : E), W.starProjection (u i)⟫ = ⟪u i, e j⟫
    have hsub : ⟪u i - W.starProjection (u i), e j⟫ = 0 :=
      W.starProjection_inner_eq_zero (u i) (e j) (Submodule.subset_span (Set.mem_range_self j))
    rw [inner_sub_left, sub_eq_zero] at hsub
    rw [hbW_coe, real_inner_comm, ← hsub]
  refine ext_inner_ιMulti fun w ↦ ?_
  let g : W [⋀^Fin n]→ₗ[ℝ] ℝ :=
    (LinearMap.flip (innerₗ (⋀[ℝ]^n E)) (ιMulti ℝ n w)).compAlternatingMap
      ((ιMulti ℝ n).compLinearMap W.subtype)
  have hg := DFunLike.congr_fun (g.eq_smul_basis_det bW.toBasis) uW
  have hg_lhs : g uW = ⟪map n W.starProjection.toLinearMap (ιMulti ℝ n u), ιMulti ℝ n w⟫ := by
    rw [map_apply_ιMulti]
    rfl
  have hg_rhs : g bW.toBasis = ⟪ιMulti ℝ n e, ιMulti ℝ n w⟫ := by
    have hb_eq : (fun i ↦ (bW i : E)) = e := funext hbW_coe
    change ⟪ιMulti ℝ n (fun i ↦ (bW.toBasis i : E)), ιMulti ℝ n w⟫ = _
    simpa only [OrthonormalBasis.coe_toBasis] using congrArg (⟪ιMulti ℝ n ·, ιMulti ℝ n w⟫) hb_eq
  rw [← hg_lhs, hg, _root_.smul_apply, smul_eq_mul, hg_rhs, hdet, real_inner_smul_left, mul_comm]

/-- The Hilbert norm of the orthogonally projected blade `(⋀ⁿ P)(T_u)` onto the span of an
orthonormal `n`-tuple `e` equals `|⟪T_u, T_e⟫_ℝ|`. -/
theorem norm_map_starProjection_ιMulti (u : Fin n → E) {e : Fin n → E} (he : Orthonormal ℝ e) :
    ‖map n (Submodule.span ℝ (Set.range e)).starProjection.toLinearMap (ιMulti ℝ n u)‖ =
      |⟪ιMulti ℝ n u, ιMulti ℝ n e⟫| := by
  rw [map_starProjection_ιMulti u he, norm_smul, Real.norm_eq_abs, norm_ιMulti_of_orthonormal he,
    mul_one]

/-- When `u, e : Fin n → E` are orthonormal and `0 ≤ ⟪T_u, T_e⟫_ℝ`, the squared blade tilt satisfies
`‖T_u - T_e‖ ^ 2 = 2 * (1 - ‖(⋀ⁿ P)(T_u)‖)`. -/
theorem norm_ιMulti_sub_sq_eq_two_mul_one_sub_norm_proj {u e : Fin n → E}
    (hu : Orthonormal ℝ u) (he : Orthonormal ℝ e) (hpos : 0 ≤ ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫) :
    ‖ιMulti ℝ n u - ιMulti ℝ n e‖ ^ 2 =
      2 * (1 - ‖map n (Submodule.span ℝ (Set.range e)).starProjection.toLinearMap
        (ιMulti ℝ n u)‖) := by
  rw [norm_ιMulti_sub_sq hu he, norm_map_starProjection_ιMulti u he, abs_of_nonneg hpos]

/-- When `u, e : Fin n → E` are orthonormal and `0 ≤ ⟪T_u, T_e⟫_ℝ`, the projection Jacobian
discrepancy satisfies `|1 - ‖(⋀ⁿ P)(T_u)‖| = (1 / 2) * ‖T_u - T_e‖ ^ 2`. -/
theorem abs_one_sub_norm_proj_eq_half_norm_ιMulti_sub_sq {u e : Fin n → E}
    (hu : Orthonormal ℝ u) (he : Orthonormal ℝ e) (hpos : 0 ≤ ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫) :
    |1 - ‖map n (Submodule.span ℝ (Set.range e)).starProjection.toLinearMap (ιMulti ℝ n u)‖| =
      (1 / 2 : ℝ) * ‖ιMulti ℝ n u - ιMulti ℝ n e‖ ^ 2 := by
  have hle : ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫ ≤ 1 := by
    calc ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫
        ≤ ‖ιMulti ℝ n u‖ * ‖ιMulti ℝ n e‖ := real_inner_le_norm _ _
      _ = 1 := by rw [norm_ιMulti_of_orthonormal hu, norm_ιMulti_of_orthonormal he, mul_one]
  rw [norm_ιMulti_sub_sq hu he, norm_map_starProjection_ιMulti u he, abs_of_nonneg hpos,
    abs_of_nonneg (by linarith)]
  ring

/-- **Perturbed projection blade-tilt upper bound**: if `u, e` are orthonormal with
`0 ≤ ⟪T_u, T_e⟫_ℝ` and `|J - ‖(⋀ⁿ P)(T_u)‖| ≤ δ`, then `‖T_u - T_e‖ ^ 2 ≤ 2 * (1 - J + δ)`. -/
theorem norm_ιMulti_sub_sq_le_of_approx_proj {u e : Fin n → E} {J δ : ℝ}
    (hu : Orthonormal ℝ u) (he : Orthonormal ℝ e) (hpos : 0 ≤ ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫)
    (hJ : |J - ‖map n (Submodule.span ℝ (Set.range e)).starProjection.toLinearMap
      (ιMulti ℝ n u)‖| ≤ δ) :
    ‖ιMulti ℝ n u - ιMulti ℝ n e‖ ^ 2 ≤ 2 * (1 - J + δ) := by
  rw [norm_ιMulti_sub_sq_eq_two_mul_one_sub_norm_proj hu he hpos]
  linarith [(abs_le.mp hJ).2]

/-- **Perturbed projection Jacobian discrepancy bound**: if `u, e` are orthonormal with
`0 ≤ ⟪T_u, T_e⟫_ℝ` and `|J - ‖(⋀ⁿ P)(T_u)‖| ≤ δ`, then
`|1 - J| ≤ (1 / 2) * ‖T_u - T_e‖ ^ 2 + δ`. -/
theorem abs_one_sub_le_half_norm_ιMulti_sub_sq {u e : Fin n → E} {J δ : ℝ}
    (hu : Orthonormal ℝ u) (he : Orthonormal ℝ e) (hpos : 0 ≤ ⟪ιMulti ℝ n u, ιMulti ℝ n e⟫)
    (hJ : |J - ‖map n (Submodule.span ℝ (Set.range e)).starProjection.toLinearMap
      (ιMulti ℝ n u)‖| ≤ δ) :
    |1 - J| ≤ (1 / 2 : ℝ) * ‖ιMulti ℝ n u - ιMulti ℝ n e‖ ^ 2 + δ := by
  set N := ‖map n (Submodule.span ℝ (Set.range e)).starProjection.toLinearMap (ιMulti ℝ n u)‖
  calc |1 - J| = |(1 - N) + (N - J)| := by ring_nf
    _ ≤ |1 - N| + |N - J| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * ‖ιMulti ℝ n u - ιMulti ℝ n e‖ ^ 2 + |J - N| := by
      rw [abs_one_sub_norm_proj_eq_half_norm_ιMulti_sub_sq hu he hpos, abs_sub_comm]
    _ ≤ (1 / 2 : ℝ) * ‖ιMulti ℝ n u - ιMulti ℝ n e‖ ^ 2 + δ := by linarith

end BladeTilt

end exteriorPower

/-! ### 5. Planar Calabi–Yau Witnesses on `EuclideanSpace ℂ (Fin 2)` -/

namespace TauCeti

open TauCeti.SymplecticForm

/-- Positive witness on `EuclideanSpace ℂ (Fin 2)`: the standard real coordinate basis of `ℝ² ⊂ ℂ²`
is a special Lagrangian basis. -/
theorem isSpecialLagrangianBasis_stdRealPlaneFinTwo :
    IsSpecialLagrangianBasis (stdRotatedLagrangianBasis (0 : Fin 2 → ℝ)) :=
  ⟨orthonormal_stdRotatedLagrangianBasis 0, by simp⟩

/-- The standard real coordinate plane `ℝ² ⊂ ℂ²` is calibrated with `Ω₀ = 1`. -/
theorem stdHolomorphicVolumeForm_stdRealPlaneFinTwo :
    stdHolomorphicVolumeForm 2 (stdRotatedLagrangianBasis (0 : Fin 2 → ℝ)) = 1 := by
  simp

/-- The standard real coordinate plane `ℝ² ⊂ ℂ²` has principal Lagrangian angle `0`. -/
theorem lagrangianAngle_stdRealPlaneFinTwo :
    lagrangianAngle 2 (stdRotatedLagrangianBasis (0 : Fin 2 → ℝ)) = 0 := by
  simp [lagrangianAngle_def]

/-- The quarter-turn diagonal rotated plane `stdRotatedLagrangianBasis (fun _ ↦ π / 4)` in `ℂ²` has
holomorphic volume `i`. -/
theorem stdHolomorphicVolumeForm_quarterTurnFinTwo :
    stdHolomorphicVolumeForm 2 (stdRotatedLagrangianBasis (fun _ : Fin 2 ↦ Real.pi / 4)) =
      Complex.I := by
  rw [stdHolomorphicVolumeForm_stdRotatedLagrangianBasis]
  have hsum : (∑ _i : Fin 2, Real.pi / 4) = Real.pi / 2 := by simp; ring
  rw [hsum]
  have hcast : (↑(Real.pi / 2) : ℂ) * Complex.I = (Real.pi / 2 : ℂ) * Complex.I := by
    push_cast; rfl
  rw [hcast, Complex.exp_pi_div_two_mul_I]

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: the quarter-turn diagonal Lagrangian basis has
`Ω₀ = i`, so it is Lagrangian (`isLagrangian_span_stdRotatedLagrangianBasis`) and complementary to
`ℝ²` (`isCompl_span_stdRotatedLagrangianBasis_zero`), but not special Lagrangian. -/
theorem not_isSpecialLagrangianBasis_quarterTurnFinTwo :
    ¬ IsSpecialLagrangianBasis (stdRotatedLagrangianBasis (fun _ : Fin 2 ↦ Real.pi / 4)) := by
  rw [isSpecialLagrangianBasis_iff, stdHolomorphicVolumeForm_quarterTurnFinTwo]
  simp

/-- At `(θ₁, θ₂) = (0, π / 2)`, the quarter-turn rotated plane in `ℂ²` has `floerDegree = 0`. -/
theorem floerDegree_quarterTurnFinTwo_zero :
    floerDegree (fun _ : Fin 2 ↦ Real.pi / 4) 0 (Real.pi / 2) = 0 := by
  rw [floerDegree_def]
  have hnum : (∑ _i : Fin 2, Real.pi / 4) - Real.pi / 2 + 0 = 0 := by simp; ring
  rw [hnum, zero_div]

/-- Whenever `θ₂ ≤ θ₁`, the quarter-turn rotated plane in `ℂ²` has positive `floerDegree`. -/
theorem floerDegree_quarterTurnFinTwo_pos_of_le {θ₁ θ₂ : ℝ} (hθ : θ₂ ≤ θ₁) :
    0 < floerDegree (fun _ : Fin 2 ↦ Real.pi / 4) θ₁ θ₂ :=
  floerDegree_pos_of_le (by decide) (fun _ ↦ by positivity) hθ

/-- Standard real-orthonormal basis `![e₀, i • e₀]` of the complex coordinate line
`ℂ × {0} ⊂ EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def stdComplexLineBasisFinTwo : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
  ![EuclideanSpace.single 0 1, Complex.I • EuclideanSpace.single 0 1]

/-- Defining formula for `TauCeti.stdComplexLineBasisFinTwo`. -/
theorem stdComplexLineBasisFinTwo_def :
    stdComplexLineBasisFinTwo =
      ![EuclideanSpace.single 0 1, Complex.I • EuclideanSpace.single 0 1] := rfl

@[simp, grind =]
theorem stdComplexLineBasisFinTwo_zero :
    stdComplexLineBasisFinTwo 0 = EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem stdComplexLineBasisFinTwo_one :
    stdComplexLineBasisFinTwo 1 = Complex.I • EuclideanSpace.single 0 1 := rfl

/-- The complex line basis `![e₀, i • e₀]` in `ℂ²` is `ℝ`-orthonormal. -/
theorem orthonormal_real_stdComplexLineBasisFinTwo :
    Orthonormal ℝ stdComplexLineBasisFinTwo := by
  rw [orthonormal_real_euclideanSpace_complex_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp [norm_smul, PiLp.norm_single]
  · fin_cases i <;> fin_cases j <;> simp [inner_smul_left, inner_smul_right] at hij ⊢

/-- On the complex coordinate line `ℂ × {0} ⊂ ℂ²`, the holomorphic `(2, 0)`-volume form vanishes
identically (`Ω₀(e₀, i • e₀) = 0`, strictly below the Harvey–Lawson bound `1`). -/
@[simp, grind =]
theorem stdHolomorphicVolumeForm_stdComplexLineBasisFinTwo :
    stdHolomorphicVolumeForm 2 stdComplexLineBasisFinTwo = 0 := by
  rw [stdHolomorphicVolumeForm_def, Matrix.det_fin_two]
  simp

/-- `stdComplexLineBasisFinTwo` is not `ℂ`-orthonormal (`e₀` and `i • e₀` are `ℂ`-collinear). -/
theorem not_orthonormal_complex_stdComplexLineBasisFinTwo :
    ¬ Orthonormal ℂ stdComplexLineBasisFinTwo := by
  rw [← norm_stdHolomorphicVolumeForm_eq_one_iff_orthonormal_complex
    orthonormal_real_stdComplexLineBasisFinTwo.1]
  simp

/-- Negative witness on `EuclideanSpace ℂ (Fin 2)`: the real-orthonormal span `ℂ × {0} ⊂ ℂ²` is not
Lagrangian for `stdComplexSymplecticForm 2`. -/
theorem not_isLagrangian_span_stdComplexLineBasisFinTwo :
    ¬ (stdComplexSymplecticForm 2).IsLagrangian
        (Submodule.span ℝ (Set.range stdComplexLineBasisFinTwo)) := by
  rw [← norm_stdHolomorphicVolumeForm_eq_one_iff_isLagrangian
    orthonormal_real_stdComplexLineBasisFinTwo]
  simp

end TauCeti
