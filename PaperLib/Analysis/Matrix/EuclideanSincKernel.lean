module

public import PaperLib.Analysis.Matrix.SincKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Three-Dimensional Euclidean Normalized Sinc Kernels and Covariance Matrices

This module develops the three-dimensional Euclidean normalized cardinal sine kernel
`Matrix.euclideanSincKernel` and the associated real and complex covariance matrices
`Matrix.euclideanSincMatrix` and `Matrix.euclideanSincMatrixC` for finite or arbitrary point
configurations `u : ι → EuclideanSpace ℝ (Fin 3)`.

In isotropic three-dimensional scattering environments, the spatial correlation between elements at
locations `u i, u j : EuclideanSpace ℝ (Fin 3)` with bandwidth parameter `c : ℝ` is given by
$\mathrm{sinc}(\pi c \|u_i - u_j\|_2)$. We establish symmetry, Hermiticity, unit diagonal, trace
identities, the annular Fourier integral limit representation
$$\lim_{h \to 0^+} \frac{1}{\mathrm{vol}(A_h)}
  \int_{A_h} \mathrm{e}^{i \pi \langle x, w \rangle}\,dx = \mathrm{sinc}(\pi \|w\|_2)$$
for $A_h = \overline{B}(0, 1 + h) \setminus \overline{B}(0, 1) \subset \mathbb{R}^3$, and
positive semidefiniteness of `Matrix.euclideanSincMatrix u c` and `Matrix.euclideanSincMatrixC u c`
for arbitrary sampling configurations `u` and scaling constants `c : ℝ`.

## Main declarations

* `Matrix.euclideanSincKernel`, `Matrix.euclideanSincKernel_def`, `Matrix.euclideanSincKernel_self`,
  `Matrix.euclideanSincKernel_symm`, `Matrix.abs_euclideanSincKernel_le_one`: the 3D Euclidean
  normalized sinc kernel $\mathrm{sinc}(\pi c \|x - y\|_2)$ and its basic properties.
* `Matrix.euclideanSincMatrix`, `Matrix.euclideanSincMatrix_def`,
  `Matrix.euclideanSincMatrix_apply`, `Matrix.euclideanSincMatrixC`,
  `Matrix.euclideanSincMatrixC_def`, `Matrix.euclideanSincMatrixC_apply`: real and complex 3D
  Euclidean sinc covariance matrices.
* `Matrix.isSymm_euclideanSincMatrix`, `Matrix.isHermitian_euclideanSincMatrix`,
  `Matrix.isHermitian_euclideanSincMatrixC`, `Matrix.euclideanSincMatrix_diag`,
  `Matrix.euclideanSincMatrixC_diag`, `Matrix.trace_euclideanSincMatrix`,
  `Matrix.trace_euclideanSincMatrixC`: symmetry, Hermiticity, unit diagonal, and trace identities.
* `Matrix.posSemidef_euclideanSincMatrixC`, `Matrix.posSemidef_euclideanSincMatrix`: positive
  semidefiniteness of the complex and real 3D Euclidean sinc matrices for arbitrary nodes `u` and
  parameter `c : ℝ`.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexOrder Matrix RealInnerProductSpace Topology

namespace Matrix

/-! ### 3D Euclidean sinc kernel and covariance matrices -/

/-- Three-dimensional Euclidean normalized sinc kernel
`euclideanSincKernel c x y = PaperLib.Real.normalizedSinc (c * dist x y)`. -/
@[expose] noncomputable def euclideanSincKernel (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  PaperLib.Real.normalizedSinc (c * dist x y)

/-- Definitional unfolding of `Matrix.euclideanSincKernel`. -/
theorem euclideanSincKernel_def (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    euclideanSincKernel c x y = PaperLib.Real.normalizedSinc (c * dist x y) :=
  rfl

/-- Evaluating `Matrix.euclideanSincKernel` on the diagonal `x = y` yields `1`. -/
@[simp, grind =]
theorem euclideanSincKernel_self (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    euclideanSincKernel c x x = 1 := by
  simp [euclideanSincKernel]

/-- Symmetry of `Matrix.euclideanSincKernel`:
`euclideanSincKernel c y x = euclideanSincKernel c x y`. -/
theorem euclideanSincKernel_symm (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    euclideanSincKernel c y x = euclideanSincKernel c x y := by
  rw [euclideanSincKernel_def, euclideanSincKernel_def, dist_comm]

/-- Global entrywise modulus bound `|euclideanSincKernel c x y| ≤ 1`. -/
theorem abs_euclideanSincKernel_le_one (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    |euclideanSincKernel c x y| ≤ 1 :=
  PaperLib.Real.abs_normalizedSinc_le_one _

/-- Real 3D Euclidean sinc covariance matrix associated with positions
`u : ι → EuclideanSpace ℝ (Fin 3)` and bandwidth parameter `c : ℝ`. -/
@[expose] noncomputable def euclideanSincMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ euclideanSincKernel c (u i) (u j)

/-- Definitional unfolding of `Matrix.euclideanSincMatrix`. -/
theorem euclideanSincMatrix_def {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    euclideanSincMatrix u c = Matrix.of fun i j ↦ euclideanSincKernel c (u i) (u j) :=
  rfl

/-- Entrywise evaluation of `Matrix.euclideanSincMatrix`. -/
@[simp, grind =]
theorem euclideanSincMatrix_apply {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (i j : ι) :
    euclideanSincMatrix u c i j = euclideanSincKernel c (u i) (u j) :=
  rfl

/-- Complex lift of `Matrix.euclideanSincMatrix u c` into `Matrix ι ι ℂ`. -/
@[expose] noncomputable def euclideanSincMatrixC {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) : Matrix ι ι ℂ :=
  (euclideanSincMatrix u c).map Complex.ofReal

/-- Definitional unfolding of `Matrix.euclideanSincMatrixC`. -/
theorem euclideanSincMatrixC_def {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    euclideanSincMatrixC u c = (euclideanSincMatrix u c).map Complex.ofReal :=
  rfl

/-- Entrywise evaluation of `Matrix.euclideanSincMatrixC`. -/
@[simp, grind =]
theorem euclideanSincMatrixC_apply {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (i j : ι) :
    euclideanSincMatrixC u c i j = (euclideanSincKernel c (u i) (u j) : ℂ) :=
  rfl

/-- `Matrix.euclideanSincMatrix u c` is symmetric for any nodes `u` and parameter `c`. -/
theorem isSymm_euclideanSincMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (euclideanSincMatrix u c).IsSymm := by
  ext i j
  simp [euclideanSincKernel_symm]

/-- `Matrix.euclideanSincMatrix u c` is Hermitian for any nodes `u` and parameter `c`. -/
theorem isHermitian_euclideanSincMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (euclideanSincMatrix u c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_euclideanSincMatrix u c)

/-- `Matrix.euclideanSincMatrixC u c` is Hermitian for any nodes `u` and parameter `c`. -/
theorem isHermitian_euclideanSincMatrixC {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (euclideanSincMatrixC u c).IsHermitian := by
  ext i j
  simp [euclideanSincKernel_symm]

/-- Every diagonal entry of `Matrix.euclideanSincMatrix u c` equals `1`. -/
theorem euclideanSincMatrix_diag {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (i : ι) :
    euclideanSincMatrix u c i i = 1 := by
  simp

/-- Every diagonal entry of `Matrix.euclideanSincMatrixC u c` equals `1`. -/
theorem euclideanSincMatrixC_diag {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ)
    (i : ι) :
    euclideanSincMatrixC u c i i = 1 := by
  simp

/-- The trace of `Matrix.euclideanSincMatrix u c` equals `Fintype.card ι`. -/
@[simp]
theorem trace_euclideanSincMatrix {ι : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) :
    Matrix.trace (euclideanSincMatrix u c) = Fintype.card ι := by
  simp [Matrix.trace]

/-- The trace of `Matrix.euclideanSincMatrixC u c` equals `Fintype.card ι`. -/
@[simp]
theorem trace_euclideanSincMatrixC {ι : Type*} [Fintype ι] (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) :
    Matrix.trace (euclideanSincMatrixC u c) = Fintype.card ι := by
  simp [Matrix.trace]

/-! ### Annular Fourier integral representation and positive semidefiniteness -/

private noncomputable def unitAnnulus (h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Metric.closedBall 0 (1 + h) \ Metric.closedBall 0 1

private lemma measurableSet_unitAnnulus (h : ℝ) : MeasurableSet (unitAnnulus h) :=
  measurableSet_closedBall.diff measurableSet_closedBall

private lemma volume_unitAnnulus_toReal {h : ℝ} (hh : 0 < h) :
    (volume (unitAnnulus h)).toReal = (Real.pi * 4 / 3) * ((1 + h) ^ 3 - 1) := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 + h) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hmeas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    measurableSet_closedBall
  have hne : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  rw [unitAnnulus, measure_sdiff hsub hmeas.nullMeasurableSet hne]
  rw [ENNReal.toReal_sub_of_le (measure_mono hsub) measure_closedBall_lt_top.ne]
  rw [EuclideanSpace.volume_closedBall_fin_three, EuclideanSpace.volume_closedBall_fin_three]
  have h1h : 0 ≤ 1 + h := by linarith
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal h1h,
    ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

private lemma volume_unitAnnulus_pos {h : ℝ} (hh : 0 < h) :
    0 < (volume (unitAnnulus h)).toReal := by
  rw [volume_unitAnnulus_toReal hh]
  have hcube : (1 + h) ^ 3 - 1 = h * (3 + 3 * h + h ^ 2) := by ring
  rw [hcube]
  have hquad : 0 < 3 + 3 * h + h ^ 2 := by positivity
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma measurableEquiv_euclideanFin3_split :
    ∃ e : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2),
      MeasurePreserving e volume volume ∧
      (∀ t : ℝ, ∀ z : EuclideanSpace ℝ (Fin 2),
        ‖e.symm (t, z)‖ ^ 2 = t ^ 2 + ‖z‖ ^ 2 ∧
        e.symm (t, z) 0 = t) := by
  let e₁ : EuclideanSpace ℝ (Fin 3) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e₂ : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let e₃ : ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  let e := (e₁.trans e₂).trans e₃
  refine ⟨e, ?_, fun t z ↦ ?_⟩
  · have hm₁ : MeasurePreserving e₁ volume volume := PiLp.volume_preserving_ofLp (ι := Fin 3)
    have hm₂ : MeasurePreserving e₂ volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
    have hm₃ : MeasurePreserving e₃ volume volume := by
      rw [MeasureTheory.Measure.volume_eq_prod ℝ (Fin 2 → ℝ),
        MeasureTheory.Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2))]
      exact MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
        (PiLp.volume_preserving_toLp (ι := Fin 2))
    exact (hm₃.comp hm₂).comp hm₁
  · have hsymm : e.symm (t, z) = WithLp.toLp 2 (Fin.cons t (WithLp.ofLp z)) := by
      change e₁.symm (e₂.symm (e₃.symm (t, z))) = WithLp.toLp 2 (Fin.cons t (WithLp.ofLp z))
      have he₃ : e₃.symm (t, z) = (t, WithLp.ofLp z) := rfl
      rw [he₃, MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
      rfl
    rw [hsymm]
    refine ⟨?_, rfl⟩
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    rw [Fin.sum_univ_succ]
    simp

private lemma slice_measure_toReal_Icc {h t : ℝ} (hh : 0 < h) (ht : |t| ≤ 1) :
    (volume {z : EuclideanSpace ℝ (Fin 2) |
      1 < t ^ 2 + ‖z‖ ^ 2 ∧ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2}).toReal =
      Real.pi * (2 * h + h ^ 2) := by
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have h1t : 0 ≤ 1 - t ^ 2 := by linarith
  have h2t : 0 ≤ (1 + h) ^ 2 - t ^ 2 := by nlinarith
  let r₁ := Real.sqrt (1 - t ^ 2)
  let r₂ := Real.sqrt ((1 + h) ^ 2 - t ^ 2)
  have hset : {z : EuclideanSpace ℝ (Fin 2) |
      1 < t ^ 2 + ‖z‖ ^ 2 ∧ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right]
    have hle1 : ‖z‖ ≤ r₁ ↔ ‖z‖ ^ 2 ≤ 1 - t ^ 2 :=
      ⟨fun hle ↦ le_trans (pow_le_pow_left₀ (norm_nonneg z) hle 2) (Real.sq_sqrt h1t).le,
        fun hle ↦ Real.le_sqrt_of_sq_le hle⟩
    have hle2 : ‖z‖ ≤ r₂ ↔ ‖z‖ ^ 2 ≤ (1 + h) ^ 2 - t ^ 2 :=
      ⟨fun hle ↦ le_trans (pow_le_pow_left₀ (norm_nonneg z) hle 2) (Real.sq_sqrt h2t).le,
        fun hle ↦ Real.le_sqrt_of_sq_le hle⟩
    rw [hle1, hle2]
    exact ⟨fun ⟨hA, hB⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hA, hB⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hr₁₂ : r₁ ≤ r₂ := Real.sqrt_le_sqrt (by nlinarith)
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ :=
    Metric.closedBall_subset_closedBall hr₁₂
  rw [hset, measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet
    measure_closedBall_lt_top.ne]
  rw [ENNReal.toReal_sub_of_le (measure_mono hsub) measure_closedBall_lt_top.ne]
  rw [EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two]
  have hr1_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
  have hr2_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr1_nn,
    ENNReal.toReal_ofReal hr2_nn, ENNReal.toReal_ofReal Real.pi_pos.le]
  dsimp only [r₁, r₂]
  rw [Real.sq_sqrt h2t, Real.sq_sqrt h1t]
  ring

private lemma slice_measure_toReal_cap {h t : ℝ} (hh : 0 < h) (ht1 : 1 < |t|) (ht2 : |t| ≤ 1 + h) :
    (volume {z : EuclideanSpace ℝ (Fin 2) |
      1 < t ^ 2 + ‖z‖ ^ 2 ∧ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2}).toReal ≤
      Real.pi * (2 * h + h ^ 2) := by
  have ht1_sq : 1 < t ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have ht2_sq : t ^ 2 ≤ (1 + h) ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have h2t : 0 ≤ (1 + h) ^ 2 - t ^ 2 := by linarith
  let r₂ := Real.sqrt ((1 + h) ^ 2 - t ^ 2)
  have hset : {z : EuclideanSpace ℝ (Fin 2) |
      1 < t ^ 2 + ‖z‖ ^ 2 ∧ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ := by
    ext z
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have h1 : 1 < t ^ 2 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    have h2 : ‖z‖ ≤ r₂ ↔ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2 :=
      ⟨fun hle ↦ by
        have hsq := le_trans (pow_le_pow_left₀ (norm_nonneg z) hle 2) (Real.sq_sqrt h2t).le
        linarith,
       fun hle ↦ Real.le_sqrt_of_sq_le (by linarith)⟩
    exact ⟨fun ⟨_, hb⟩ ↦ h2.mpr hb, fun hb ↦ ⟨h1, h2.mp hb⟩⟩
  rw [hset, EuclideanSpace.volume_closedBall_fin_two]
  have hr2_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr2_nn,
    ENNReal.toReal_ofReal Real.pi_pos.le]
  dsimp only [r₂]
  rw [Real.sq_sqrt h2t]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  nlinarith

private lemma slice_measure_toReal_zero_of_gt {h t : ℝ} (hh : 0 < h) (ht : 1 + h < |t|) :
    (volume {z : EuclideanSpace ℝ (Fin 2) |
      1 < t ^ 2 + ‖z‖ ^ 2 ∧ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2}).toReal = 0 := by
  have hsq : (1 + h) ^ 2 < t ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  have hempty : {z : EuclideanSpace ℝ (Fin 2) |
      1 < t ^ 2 + ‖z‖ ^ 2 ∧ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    linarith [sq_nonneg ‖z‖]
  rw [hempty, measure_empty, ENNReal.toReal_zero]

private lemma exists_orthonormalBasis_first_eq (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      b 0 = ‖w‖⁻¹ • w := by
  let v₀ : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
  have hv₀ : ‖v₀‖ = 1 := norm_smul_inv_norm hw
  let v : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun _ ↦ v₀
  have hon : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [v, hv₀]
    · exfalso
      apply hij
      ext
      have hi := i.2
      have hj := j.2
      simp only [Set.mem_singleton_iff] at hi hj
      omega
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = Fintype.card (Fin 3) := by
    simp
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b, ?_⟩
  simpa [v, v₀] using hb 0 (Set.mem_singleton 0)

private lemma tendsto_annular_fourier_average (w : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun h : ℝ ↦
        ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
          ∫ x in unitAnnulus h, Complex.exp (Complex.I * Real.pi * ⟪x, w⟫))
      (𝓝[>] (0 : ℝ)) (𝓝 (PaperLib.Real.normalizedSinc ‖w‖ : ℂ)) := by
  by_cases hw : w = 0
  · subst hw
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
          ∫ x in unitAnnulus h,
            Complex.exp (Complex.I * Real.pi * ⟪x, (0 : EuclideanSpace ℝ (Fin 3))⟫) =
          (PaperLib.Real.normalizedSinc ‖(0 : EuclideanSpace ℝ (Fin 3))‖ : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [Set.mem_Ioi] at hh
      have hpos : (volume (unitAnnulus h)).toReal ≠ 0 := ne_of_gt (volume_unitAnnulus_pos hh)
      simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        setIntegral_const, norm_zero, PaperLib.Real.normalizedSinc_zero,
        Complex.ofReal_one, Measure.real_def, Complex.real_smul, mul_one]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos, Complex.ofReal_one]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  · obtain ⟨b, hb0⟩ := exists_orthonormalBasis_first_eq w hw
    obtain ⟨e, hme, hes⟩ := measurableEquiv_euclideanFin3_split
    let rot : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) := b.repr.toMeasurableEquiv
    have hm_rot : MeasurePreserving rot volume volume := b.measurePreserving_repr
    let Ψ : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) := rot.trans e
    have hm_Ψ : MeasurePreserving Ψ volume volume := hme.comp hm_rot
    have hΨ_symm : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2),
        ‖Ψ.symm p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2 ∧
        ⟪Ψ.symm p, w⟫ = ‖w‖ * p.1 := by
      intro p
      have hsymm_eq : Ψ.symm p = b.repr.symm (e.symm p) := rfl
      rw [hsymm_eq, b.repr.symm.norm_map]
      obtain ⟨hnorm, h0⟩ := hes p.1 p.2
      refine ⟨hnorm, ?_⟩
      have hinner : ⟪b.repr.symm (e.symm p), w⟫ = ⟪e.symm p, b.repr w⟫ := by
        calc
          ⟪b.repr.symm (e.symm p), w⟫
              = ⟪b.repr (b.repr.symm (e.symm p)), b.repr w⟫ := (b.repr.inner_map_map _ _).symm
          _ = ⟪e.symm p, b.repr w⟫ := by simp
      rw [hinner, PiLp.inner_apply, Fin.sum_univ_three]
      have hrep : ∀ i : Fin 3, b.repr w i = if i = 0 then ‖w‖ else 0 := by
        intro i
        rw [b.repr_apply_apply]
        by_cases hi : i = 0
        · subst hi
          rw [hb0, real_inner_smul_left, real_inner_self_eq_norm_sq]
          have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
          field_simp [hwn]
          simp
        · have h0i : ⟪b i, b 0⟫ = 0 := b.orthonormal.2 hi
          have hw_eq : w = ‖w‖ • b 0 := by
            rw [hb0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
          rw [hw_eq, real_inner_smul_right, h0i, mul_zero]
          simp [hi]
      simp only [hrep, Fin.isValue, ↓reduceIte, Fin.reduceEq, RCLike.inner_apply, conj_trivial]
      rw [show (e.symm (p.1, p.2) 0) = p.1 from h0]
      ring
    let slice : ℝ → ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun h t ↦
      {z : EuclideanSpace ℝ (Fin 2) | 1 < t ^ 2 + ‖z‖ ^ 2 ∧ t ^ 2 + ‖z‖ ^ 2 ≤ (1 + h) ^ 2}
    have hslice_int : ∀ h > 0,
        Integrable (fun t : ℝ ↦ ((volume (slice h t)).toReal : ℂ) *
          Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ))) ∧
        (∫ x in unitAnnulus h, Complex.exp (Complex.I * Real.pi * ⟪x, w⟫)) =
          ∫ t : ℝ, ((volume (slice h t)).toReal : ℂ) *
            Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ)) := by
      intro h hh
      let S_prod : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
        {p : ℝ × EuclideanSpace ℝ (Fin 2) | p.2 ∈ slice h p.1}
      have hpre : Ψ ⁻¹' S_prod = unitAnnulus h := by
        ext x
        simp only [Set.mem_preimage, S_prod, slice, Set.mem_ofPred_eq, unitAnnulus, Set.mem_sdiff,
          Metric.mem_closedBall, dist_zero_right]
        have hx_norm := (hΨ_symm (Ψ x)).1
        rw [Ψ.symm_apply_apply] at hx_norm
        rw [← hx_norm]
        have h1 : 1 < ‖x‖ ↔ 1 < ‖x‖ ^ 2 := by
          constructor
          · intro hlt
            nlinarith [norm_nonneg x]
          · intro hsq
            by_contra hle
            push Not at hle
            nlinarith [norm_nonneg x]
        have h2 : ‖x‖ ≤ 1 + h ↔ ‖x‖ ^ 2 ≤ (1 + h) ^ 2 := by
          constructor
          · intro hle
            nlinarith [norm_nonneg x]
          · intro hsq
            by_contra hlt
            push Not at hlt
            nlinarith [norm_nonneg x]
        rw [← h1, ← h2]
        exact ⟨fun ⟨hA, hB⟩ ↦ ⟨hB, not_le.mpr hA⟩, fun ⟨hB, hA⟩ ↦ ⟨not_le.mp hA, hB⟩⟩
      have hinner_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦
          Complex.exp (Complex.I * Real.pi * ⟪x, w⟫)) =
          fun x ↦ Complex.exp (Complex.I * Real.pi * (‖w‖ * (Ψ x).1 : ℝ)) := by
        ext x
        have hxw := (hΨ_symm (Ψ x)).2
        rw [Ψ.symm_apply_apply] at hxw
        rw [hxw]
      have hS_meas : MeasurableSet S_prod := by
        have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1 ^ 2 + ‖p.2‖ ^ 2 :=
          (continuous_fst.pow 2).add ((continuous_norm.comp continuous_snd).pow 2)
        have hset_eq : S_prod =
            (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1 ^ 2 + ‖p.2‖ ^ 2) ⁻¹'
              Set.Ioc 1 ((1 + h) ^ 2) := rfl
        rw [hset_eq]
        exact measurableSet_Ioc.preimage hcont.measurable
      have hS_sub : S_prod ⊆
          Set.Icc (-(1 + h)) (1 + h) ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + h) := by
        intro ⟨t, z⟩ ⟨_, hle⟩
        simp only [Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right]
        have ht_sq : t ^ 2 ≤ (1 + h) ^ 2 := by linarith [sq_nonneg ‖z‖]
        have hz_sq : ‖z‖ ^ 2 ≤ (1 + h) ^ 2 := by linarith [sq_nonneg t]
        have ht_abs : |t| ≤ 1 + h := abs_le_of_sq_le_sq ht_sq (by linarith)
        have hz_norm : ‖z‖ ≤ 1 + h := le_of_sq_le_sq hz_sq (by linarith)
        exact ⟨abs_le.mp ht_abs, hz_norm⟩
      have hint_S : IntegrableOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            Complex.exp (Complex.I * Real.pi * (‖w‖ * p.1 : ℝ)))
          S_prod := by
        have hcomp : IsCompact (Set.Icc (-(1 + h)) (1 + h) ×ˢ
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 + h)) :=
          isCompact_Icc.prod (isCompact_closedBall _ _)
        refine (ContinuousOn.integrableOn_compact hcomp ?_).mono_set hS_sub
        exact (by fun_prop : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * Real.pi * (‖w‖ * p.1 : ℝ))).continuousOn
      have hint_ind : Integrable (S_prod.indicator
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            Complex.exp (Complex.I * Real.pi * (‖w‖ * p.1 : ℝ))))
          ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
        rw [← MeasureTheory.Measure.volume_eq_prod]
        exact (MeasureTheory.integrable_indicator_iff hS_meas).mpr hint_S
      have hslice_eval : ∀ t : ℝ,
          (∫ z : EuclideanSpace ℝ (Fin 2),
            S_prod.indicator
              (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
                Complex.exp (Complex.I * Real.pi * (‖w‖ * p.1 : ℝ))) (t, z)) =
            ((volume (slice h t)).toReal : ℂ) *
              Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ)) := by
        intro t
        have hind_slice : (fun z : EuclideanSpace ℝ (Fin 2) ↦
            S_prod.indicator
              (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
                Complex.exp (Complex.I * Real.pi * (‖w‖ * p.1 : ℝ))) (t, z)) =
            (slice h t).indicator (fun _ ↦ Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ))) := by
          ext z
          by_cases hz : z ∈ slice h t
          · simp [S_prod, hz]
          · simp [S_prod, hz]
        rw [hind_slice, MeasureTheory.integral_indicator]
        · simp [Measure.real_def]
        · have hcont_z : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ t ^ 2 + ‖z‖ ^ 2 :=
            continuous_const.add (continuous_norm.pow 2)
          have heq_z : slice h t = (fun z ↦ t ^ 2 + ‖z‖ ^ 2) ⁻¹' Set.Ioc 1 ((1 + h) ^ 2) := rfl
          rw [heq_z]
          exact measurableSet_Ioc.preimage hcont_z.measurable
      refine ⟨?_, ?_⟩
      · exact hint_ind.integral_prod_left.congr (ae_of_all _ hslice_eval)
      · rw [hinner_eq, ← hpre]
        rw [hm_Ψ.setIntegral_preimage_emb Ψ.measurableEmbedding
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
            Complex.exp (Complex.I * Real.pi * (‖w‖ * p.1 : ℝ))) S_prod]
        rw [← MeasureTheory.integral_indicator hS_meas]
        rw [MeasureTheory.Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin 2)),
          MeasureTheory.integral_prod _ hint_ind]
        exact integral_congr_ae (ae_of_all _ hslice_eval)
    let main : ℝ → ℂ := fun h ↦
      ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
        ((Real.pi * (2 * h + h ^ 2) : ℝ) : ℂ) *
        ∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ))
    let err : ℝ → ℂ := fun h ↦
      ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
        ((∫ x in unitAnnulus h, Complex.exp (Complex.I * Real.pi * ⟪x, w⟫)) -
          ((Real.pi * (2 * h + h ^ 2) : ℝ) : ℂ) *
            ∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ)))
    have hsplit : ∀ h : ℝ,
        ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
            ∫ x in unitAnnulus h, Complex.exp (Complex.I * Real.pi * ⟪x, w⟫) =
          main h + err h := by
      intro h
      simp only [main, err]
      ring
    have hint_main_term :
        (∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ))) =
          (2 : ℂ) * (PaperLib.Real.normalizedSinc ‖w‖ : ℂ) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have heq_exp : (fun t : ℝ ↦ Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ))) =
          fun t : ℝ ↦ Complex.exp (Complex.I * Real.pi * (‖w‖ : ℂ) * (t : ℂ)) := by
        ext t
        congr 1
        push_cast
        ring
      have hI := PaperLib.Real.normalizedSinc_eq_integral_exp ‖w‖
      rw [heq_exp, hI]
      ring
    have hmain : Tendsto main (𝓝[>] (0 : ℝ)) (𝓝 (PaperLib.Real.normalizedSinc ‖w‖ : ℂ)) := by
      have hscale : Tendsto (fun h : ℝ ↦
          ((volume (unitAnnulus h)).toReal)⁻¹ * (Real.pi * (2 * h + h ^ 2)))
          (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
        have hpoly : Tendsto (fun h : ℝ ↦ (3 * (2 + h)) / (4 * (3 + 3 * h + h ^ 2)))
            (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
          have hlim : (3 * (2 + (0 : ℝ))) / (4 * (3 + 3 * 0 + 0 ^ 2)) = (1 / 2 : ℝ) := by
            norm_num
          rw [← hlim]
          refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          exact ContinuousAt.tendsto (by fun_prop (disch := norm_num))
        refine hpoly.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Set.mem_Ioi] at hh
        rw [volume_unitAnnulus_toReal hh]
        have hne : h ≠ 0 := ne_of_gt hh
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have hq : 3 + 3 * h + h ^ 2 ≠ 0 := by positivity
        have hcube : (1 + h) ^ 3 - 1 = h * (3 + 3 * h + h ^ 2) := by ring
        rw [hcube]
        field_simp [hne, hpi, hq]
      have hscaleC : Tendsto (fun h : ℝ ↦
          ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) * ((Real.pi * (2 * h + h ^ 2) : ℝ) : ℂ))
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) : ℂ)) := by
        have hcomp := (Complex.continuous_ofReal.continuousAt.tendsto).comp hscale
        refine hcomp.congr fun h ↦ ?_
        simp [Complex.ofReal_mul]
      have hprod := hscaleC.mul_const
        (∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ)))
      rw [hint_main_term] at hprod
      have hlim : (((1 / 2 : ℝ) : ℂ) * ((2 : ℂ) * (PaperLib.Real.normalizedSinc ‖w‖ : ℂ))) =
          (PaperLib.Real.normalizedSinc ‖w‖ : ℂ) := by
        push_cast
        ring
      rw [hlim] at hprod
      refine hprod.congr fun h ↦ ?_
      dsimp only [main]
      rw [hint_main_term]
    have herr : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          ‖err h‖ ≤ (2 * h + h ^ 2) / 2 := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        simp only [Set.mem_Ioi] at hh
        let c := Real.pi * (2 * h + h ^ 2)
        have hc : 0 ≤ c := by positivity
        have hVpos : 0 < (volume (unitAnnulus h)).toReal := volume_unitAnnulus_pos hh
        have hVge : 4 * Real.pi * h ≤ (volume (unitAnnulus h)).toReal := by
          rw [volume_unitAnnulus_toReal hh]
          have hcube : (1 + h) ^ 3 - 1 = 3 * h + 3 * h ^ 2 + h ^ 3 := by ring
          rw [hcube]
          have hpi : 0 ≤ Real.pi := Real.pi_pos.le
          nlinarith [sq_nonneg h, pow_nonneg hh.le 3]
        let f₁ : ℝ → ℂ := fun t ↦ ((volume (slice h t)).toReal : ℂ) *
          Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ))
        let f₂ : ℝ → ℂ := (Set.Icc (-1 : ℝ) 1).indicator
          (fun t ↦ (c : ℂ) * Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ)))
        have hf₂_eq : ∫ t, f₂ t = (c : ℂ) *
            ∫ t in Set.Icc (-1 : ℝ) 1, Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ)) := by
          rw [MeasureTheory.integral_indicator measurableSet_Icc, integral_const_mul]
        obtain ⟨hint₁', hf₁_eq'⟩ := hslice_int h hh
        have hint₁ : Integrable f₁ := hint₁'
        have hf₁_eq : (∫ x in unitAnnulus h, Complex.exp (Complex.I * Real.pi * ⟪x, w⟫)) =
            ∫ t, f₁ t := hf₁_eq'
        have hint₂ : Integrable f₂ := by
          rw [MeasureTheory.integrable_indicator_iff measurableSet_Icc]
          refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
          exact (by fun_prop : Continuous fun t : ℝ ↦
            (c : ℂ) * Complex.exp (Complex.I * Real.pi * (‖w‖ * t : ℝ))).continuousOn
        let E : Set ℝ := Set.Ioc 1 (1 + h) ∪ Set.Ico (-(1 + h)) (-1)
        have hE_meas : MeasurableSet E := measurableSet_Ioc.union measurableSet_Ico
        have hE_vol : (volume E).toReal ≤ 2 * h := by
          have hle : volume E ≤ volume (Set.Ioc (1 : ℝ) (1 + h)) +
              volume (Set.Ico (-(1 + h)) (-1 : ℝ)) := measure_union_le _ _
          rw [Real.volume_Ioc, Real.volume_Ico] at hle
          have hadd : (1 + h) - 1 = h := by ring
          have hsub : (-1 : ℝ) - (-(1 + h)) = h := by ring
          rw [hadd, hsub, ← ENNReal.ofReal_add hh.le hh.le,
            show h + h = 2 * h by ring] at hle
          calc
            (volume E).toReal ≤ (ENNReal.ofReal (2 * h)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
            _ = 2 * h := ENNReal.toReal_ofReal (by linarith)
        have hint_E : Integrable (E.indicator fun _ ↦ c) := by
          rw [MeasureTheory.integrable_indicator_iff hE_meas]
          have hE_fin : volume E < ⊤ := by
            have hle : volume E ≤ volume (Set.Ioc (1 : ℝ) (1 + h)) +
                volume (Set.Ico (-(1 + h)) (-1 : ℝ)) := measure_union_le _ _
            exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨measure_Ioc_lt_top, measure_Ico_lt_top⟩)
          exact MeasureTheory.integrableOn_const hE_fin.ne
        have hpt : ∀ t : ℝ, ‖f₁ t - f₂ t‖ ≤ E.indicator (fun _ ↦ c) t := by
          intro t
          have hnorm_exp : ∀ r : ℝ, ‖Complex.exp (Complex.I * Real.pi * (‖w‖ * r : ℝ))‖ = 1 := by
            intro r
            rw [show Complex.I * Real.pi * (‖w‖ * r : ℝ) =
              ((Real.pi * (‖w‖ * r) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          rcases le_or_gt |t| 1 with h1 | h1
          · have htIcc : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp h1
            have hvol : (volume (slice h t)).toReal = c := slice_measure_toReal_Icc hh h1
            have heq0 : f₁ t - f₂ t = 0 := by
              simp [f₁, f₂, htIcc, hvol]
            rw [heq0, norm_zero]
            exact Set.indicator_nonneg (fun _ _ ↦ hc) t
          · have htNot : t ∉ Set.Icc (-1 : ℝ) 1 := by
              intro hmem
              exact not_lt_of_ge (abs_le.mpr hmem) h1
            rcases le_or_gt |t| (1 + h) with h2 | h2
            · have htE : t ∈ E := by
                rcases le_or_gt 0 t with ht0 | ht0
                · left
                  rw [abs_of_nonneg ht0] at h1 h2
                  exact ⟨h1, h2⟩
                · right
                  rw [abs_of_neg ht0] at h1 h2
                  exact ⟨by linarith, by linarith⟩
              have hcap : (volume (slice h t)).toReal ≤ c := slice_measure_toReal_cap hh h1 h2
              dsimp only [f₁, f₂]
              rw [Set.indicator_of_mem htE, Set.indicator_of_notMem htNot]
              simp only [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp,
                mul_one, abs_of_nonneg ENNReal.toReal_nonneg]
              exact hcap
            · have hzero : (volume (slice h t)).toReal = 0 := slice_measure_toReal_zero_of_gt hh h2
              have heq0 : f₁ t - f₂ t = 0 := by
                simp [f₁, f₂, htNot, hzero]
              rw [heq0, norm_zero]
              exact Set.indicator_nonneg (fun _ _ ↦ hc) t
        have hdiff_norm : ‖(∫ t, f₁ t) - ∫ t, f₂ t‖ ≤ (2 * h) * c := by
          calc
            ‖(∫ t, f₁ t) - ∫ t, f₂ t‖
                = ‖∫ t, (f₁ t - f₂ t)‖ := by rw [← integral_sub hint₁ hint₂]
            _ ≤ ∫ t, ‖f₁ t - f₂ t‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t, E.indicator (fun _ ↦ c) t :=
              integral_mono (hint₁.sub hint₂).norm hint_E hpt
            _ = (volume E).toReal * c := by
              rw [MeasureTheory.integral_indicator hE_meas, MeasureTheory.setIntegral_const,
                smul_eq_mul, Measure.real_def]
            _ ≤ (2 * h) * c := mul_le_mul_of_nonneg_right hE_vol hc
        simp only [err]
        rw [hf₁_eq, ← hf₂_eq, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hVpos.le)]
        calc
          (volume (unitAnnulus h)).toReal⁻¹ * ‖(∫ t, f₁ t) - ∫ t, f₂ t‖
              ≤ (4 * Real.pi * h)⁻¹ * ((2 * h) * c) :=
            mul_le_mul (inv_anti₀ (by positivity) hVge) hdiff_norm (norm_nonneg _)
              (inv_nonneg.mpr (by positivity))
          _ = (2 * h + h ^ 2) / 2 := by
            have hne : h ≠ 0 := ne_of_gt hh
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            dsimp only [c]
            field_simp [hne, hpi]
            ring
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound ?_
      have hcont : Continuous fun x : ℝ ↦ (2 * x + x ^ 2) / 2 := by fun_prop
      have h0 : (2 * (0 : ℝ) + 0 ^ 2) / 2 = 0 := by norm_num
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hsum := hmain.add herr
    rw [add_zero] at hsum
    exact hsum.congr fun h ↦ (hsplit h).symm

private lemma posSemidef_euclideanSincMatrixC_aux {ι : Type*} [Finite ι]
    (u : ι → EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    (euclideanSincMatrixC u c).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_euclideanSincMatrixC u c) ?_
  intro v
  let F : ℝ → Matrix ι ι ℂ := fun h ↦ Matrix.of fun i j ↦
    ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
      ∫ x in unitAnnulus h, Complex.exp (Complex.I * Real.pi * ⟪x, c • (u i - u j)⟫)
  have hlim_entry : ∀ i j : ι,
      Tendsto (fun h ↦ F h i j) (𝓝[>] (0 : ℝ)) (𝓝 (euclideanSincMatrixC u c i j)) := by
    intro i j
    have heq :
        (PaperLib.Real.normalizedSinc ‖c • (u i - u j)‖ : ℂ) = euclideanSincMatrixC u c i j := by
      rw [euclideanSincMatrixC_apply, euclideanSincKernel_def, norm_smul, Real.norm_eq_abs,
        dist_eq_norm]
      congr 1
      rcases le_total 0 c with hc | hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_nonpos hc, neg_mul, PaperLib.Real.normalizedSinc_neg]
    rw [← heq]
    exact tendsto_annular_fourier_average (c • (u i - u j))
  have hsum_tendsto : ∀ (s : Finset ι) (g : ι → ℝ → ℂ) (L : ι → ℂ),
      (∀ i ∈ s, Tendsto (g i) (𝓝[>] (0 : ℝ)) (𝓝 (L i))) →
      Tendsto (fun h ↦ ∑ i ∈ s, g i h) (𝓝[>] (0 : ℝ)) (𝓝 (∑ i ∈ s, L i)) := by
    intro s g L hg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hg a (Finset.mem_cons_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))
  have hlim_quad :
      Tendsto (fun h ↦ (star v ⬝ᵥ (F h *ᵥ v)).re) (𝓝[>] (0 : ℝ))
        (𝓝 (star v ⬝ᵥ (euclideanSincMatrixC u c *ᵥ v)).re) := by
    refine Complex.continuous_re.continuousAt.tendsto.comp ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine hsum_tendsto Finset.univ _ _ fun i _ ↦ hsum_tendsto Finset.univ _ _ fun j _ ↦ ?_
    simpa [mul_assoc] using ((hlim_entry i j).const_mul (star (v i))).mul_const (v j)
  have hnonneg_ev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ (star v ⬝ᵥ (F h *ᵥ v)).re := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Set.mem_Ioi] at hh
    let φ : ι → EuclideanSpace ℝ (Fin 3) → ℂ := fun i x ↦
      star (v i) * Complex.exp (Complex.I * Real.pi * ⟪x, c • u i⟫)
    have hint_φ : ∀ i j : ι,
        IntegrableOn (fun x ↦ φ i x * star (φ j x)) (unitAnnulus h) := by
      intro i j
      refine (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_).mono_set
        Set.sdiff_subset
      exact (by fun_prop : Continuous fun x ↦ φ i x * star (φ j x)).continuousOn
    have hterm : ∀ i j : ι,
        star (v i) * (F h i j * v j) =
          ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
            ∫ x in unitAnnulus h, φ i x * star (φ j x) := by
      intro i j
      have hexp : ∀ x : EuclideanSpace ℝ (Fin 3),
          star (v i) * Complex.exp (Complex.I * Real.pi * ⟪x, c • (u i - u j)⟫) * v j =
            φ i x * star (φ j x) := by
        intro x
        have hinner : ⟪x, c • (u i - u j)⟫ = ⟪x, c • u i⟫ - ⟪x, c • u j⟫ := by
          rw [smul_sub, inner_sub_right]
        have hconj_exp :
            star (Complex.exp (Complex.I * Real.pi * ⟪x, c • u j⟫)) =
              Complex.exp (-(Complex.I * Real.pi * ⟪x, c • u j⟫)) := by
          rw [Complex.star_def, ← Complex.exp_conj]
          simp [map_mul, Complex.conj_ofReal]
        simp only [φ, hinner, star_mul, star_star, hconj_exp]
        push_cast
        rw [mul_sub, Complex.exp_sub, div_eq_mul_inv, Complex.exp_neg]
        ring
      let Iij := ∫ x in unitAnnulus h, Complex.exp (Complex.I * Real.pi * ⟪x, c • (u i - u j)⟫)
      calc
        star (v i) * (F h i j * v j)
            = ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) * (star (v i) * Iij * v j) := by
          simp only [F, Matrix.of_apply, Iij]
          ring
        _ = ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
              ∫ x in unitAnnulus h,
                star (v i) * Complex.exp (Complex.I * Real.pi * ⟪x, c • (u i - u j)⟫) * v j := by
          congr 1
          dsimp only [Iij]
          rw [← integral_const_mul, ← integral_mul_const]
        _ = ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
              ∫ x in unitAnnulus h, φ i x * star (φ j x) := by
          congr 1
          refine setIntegral_congr_fun (measurableSet_unitAnnulus h) fun x _ ↦ hexp x
    have hsum_ij :
        star v ⬝ᵥ (F h *ᵥ v) =
          ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
            ∫ x in unitAnnulus h, (((‖∑ i : ι, φ i x‖ ^ 2 : ℝ) : ℂ)) := by
      calc
        star v ⬝ᵥ (F h *ᵥ v)
            = ∑ i : ι, ∑ j : ι, star (v i) * (F h i j * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
              ∑ i : ι, ∑ j : ι, ∫ x in unitAnnulus h, φ i x * star (φ j x) := by
          simp_rw [hterm, ← Finset.mul_sum]
        _ = ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
              ∑ i : ι, ∫ x in unitAnnulus h, ∑ j : ι, φ i x * star (φ j x) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_φ i j]
        _ = ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
              ∫ x in unitAnnulus h, ∑ i : ι, ∑ j : ι, φ i x * star (φ j x) := by
          congr 1
          rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ ?_]
          exact integrable_finsetSum _ fun j _ ↦ hint_φ i j
        _ = ((volume (unitAnnulus h)).toReal⁻¹ : ℂ) *
              ∫ x in unitAnnulus h, (((‖∑ i : ι, φ i x‖ ^ 2 : ℝ) : ℂ)) := by
          congr 1
          refine setIntegral_congr_fun (measurableSet_unitAnnulus h) fun x _ ↦ ?_
          push_cast
          rw [← Complex.mul_conj', ← Complex.star_def, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
    have hnorm_int :
        (∫ x in unitAnnulus h, (((‖∑ i : ι, φ i x‖ ^ 2 : ℝ) : ℂ))) =
          ((∫ x in unitAnnulus h, ‖∑ i : ι, φ i x‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hsum_ij, hnorm_int, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (setIntegral_nonneg (measurableSet_unitAnnulus h) fun _ _ ↦ sq_nonneg _)
  have hre : 0 ≤ (star v ⬝ᵥ (euclideanSincMatrixC u c *ᵥ v)).re :=
    ge_of_tendsto hlim_quad hnonneg_ev
  have him : 0 = (star v ⬝ᵥ (euclideanSincMatrixC u c *ᵥ v)).im := by
    symm
    apply Complex.conj_eq_iff_im.mp
    change star (star v ⬝ᵥ (euclideanSincMatrixC u c *ᵥ v)) =
      star v ⬝ᵥ (euclideanSincMatrixC u c *ᵥ v)
    calc
      star (star v ⬝ᵥ (euclideanSincMatrixC u c *ᵥ v))
          = star (euclideanSincMatrixC u c *ᵥ v) ⬝ᵥ v := by
        rw [Matrix.star_dotProduct, dotProduct_comm, star_star]
      _ = (star v ᵥ* (euclideanSincMatrixC u c).conjTranspose) ⬝ᵥ v := by
        rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ ((euclideanSincMatrixC u c).conjTranspose *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ (euclideanSincMatrixC u c *ᵥ v) := by
        rw [(isHermitian_euclideanSincMatrixC u c).eq]
  exact Complex.nonneg_iff.mpr ⟨hre, him⟩

/-- `Matrix.euclideanSincMatrixC u c` is positive semidefinite for any node family
`u : ι → EuclideanSpace ℝ (Fin 3)` and bandwidth parameter `c : ℝ`. -/
theorem posSemidef_euclideanSincMatrixC {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) :
    (euclideanSincMatrixC u c).PosSemidef := by
  refine ⟨isHermitian_euclideanSincMatrixC u c, fun x ↦ ?_⟩
  let u' : x.support → EuclideanSpace ℝ (Fin 3) := fun i ↦ u i.1
  let v : x.support → ℂ := fun i ↦ x i.1
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * euclideanSincMatrixC u c i j * xj) =
        star v ⬝ᵥ (euclideanSincMatrixC u' c *ᵥ v) := by
    simp only [Finsupp.sum, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_coe_sort x.support]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort x.support]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u', v, mul_assoc]
  rw [hsum]
  exact (posSemidef_euclideanSincMatrixC_aux u' c).dotProduct_mulVec_nonneg v

/-- `Matrix.euclideanSincMatrix u c` is positive semidefinite for any node family
`u : ι → EuclideanSpace ℝ (Fin 3)` and bandwidth parameter `c : ℝ`. -/
theorem posSemidef_euclideanSincMatrix {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 3))
    (c : ℝ) :
    (euclideanSincMatrix u c).PosSemidef := by
  refine ⟨isHermitian_euclideanSincMatrix u c, fun x ↦ ?_⟩
  let xC : ι →₀ ℂ := x.mapRange Complex.ofReal Complex.ofReal_zero
  have hC := (posSemidef_euclideanSincMatrixC u c).2 xC
  have heq :
      (xC.sum fun i xi ↦ xC.sum fun j xj ↦ star xi * euclideanSincMatrixC u c i j * xj) =
        ((x.sum fun i xi ↦
          x.sum fun j xj ↦ star xi * euclideanSincMatrix u c i j * xj : ℝ) : ℂ) := by
    have hsupp : xC.support = x.support :=
      Finsupp.support_mapRange_of_injective Complex.ofReal_zero x Complex.ofReal_injective
    simp only [Finsupp.sum, hsupp]
    simp [xC, Complex.ofReal_sum, Complex.ofReal_mul, Complex.conj_ofReal]
  rw [heq] at hC
  exact_mod_cast hC

end Matrix
