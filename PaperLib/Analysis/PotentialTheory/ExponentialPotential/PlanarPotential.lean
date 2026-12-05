module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# 2D Coulomb and Yukawa Potentials, Near-Field Estimates, and 3D Traces

Two-dimensional Coulomb and Yukawa kernels, potentials, and energies on `EuclideanSpace ℝ (Fin 2)`,
near-field local-mass and layer-cake estimates on `EuclideanSpace ℝ (Fin d)`, and continuity, decay
at infinity, and planar trace properties of 3D Yukawa potentials of edge-singular planar densities.

## Main declarations

* **2D Coulomb & Yukawa kernels, potentials, and energies**: `coulombKernelENNReal`,
  `coulombPotentialENNReal`, `coulombBilinearENNReal`, `coulombEnergyENNReal`,
  `yukawaKernelENNReal`, `yukawaPotentialENNReal`, `coulombPotential`, `yukawaPotential`,
  `yukawaKernelENNReal_le_coulombKernelENNReal`, `ofReal_coulombPotential_eq`,
  `exp_neg_two_mul_coulombKernelENNReal_le_yukawaKernelENNReal`, `coulombPotential_eq_toReal`,
  `yukawaPotentialENNReal_le_coulombPotentialENNReal`, `ofReal_yukawaPotential_eq`,
  `exp_neg_two_mul_coulombPotentialENNReal_le_yukawaPotentialENNReal`, `yukawaPotential_eq_toReal`,
  `integrable_coulombKernel_of_potential_lt_top`, `integrable_yukawaKernel_of_potential_lt_top`.
* **Local mass and layer-cake estimates**: `measure_closedBall_le_mul_coulombPotentialENNReal`,
  `measure_closedBall_le_mul_yukawaPotentialENNReal`, `lintegral_Ioo_of_hasDerivAt`,
  `setLIntegral_coulombKernel_ball_eq`, `setLIntegral_yukawaKernelENNReal_ball_le`,
  `setLIntegral_coulombKernel_ball_le_of_localMass`, `lintegral_inv_sqrt_sub_sq_ball`,
  `lintegral_inv_sqrt_sub_sq_ball_le`.
* **Planar embedding, polar coordinates, and 3D Yukawa trace**: `embedPlane`, `polarVec`,
  `lintegral_polar`, `rotateToPosX`, `yukawaPotential3D`, `localMass_edgeSingular_le`,
  `integrableOn_yukawa3D_of_edgeSingular`, `continuous_yukawaPotential3D_of_edgeSingular`,
  `tendsto_yukawaPotential3D_cocompact_of_edgeSingular`, `yukawaPotential3D_embedPlane`,
  `continuous_yukawaPotential_planar_of_edgeSingular`.
* **Non-vacuity witnesses**: `coulombEnergyENNReal_dirac_zero`, `coulombPotentialENNReal_dirac_ne`.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Springer, 1972
  (DOI: `10.1007/978-3-642-65183-0`).
* T. Ransford, *Potential Theory in the Complex Plane*, Cambridge University Press, 1995
  (DOI: `10.1017/cbo9780511623776`).
* E. B. Saff and V. Totik, *Logarithmic Potentials with External Fields*, Springer, 1997
  (DOI: `10.1007/978-3-662-03329-6`).
* E. T. Copson, *On the problem of the electrified disc*, Proc. Edinburgh Math. Soc. 8 (1947),
  14–19 (DOI: `10.1017/s0013091500027644`).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal RealInnerProductSpace

namespace PaperLib.ExponentialPotential

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 2D Coulomb and Yukawa kernels, potentials, and energies -/

/-- Extended-nonnegative 2D Coulomb kernel `‖x - y‖⁻¹`, equal to `⊤` on the diagonal `x = y`. -/
def coulombKernelENNReal (x y : E2) : ℝ≥0∞ := (ENNReal.ofReal ‖x - y‖)⁻¹

theorem coulombKernelENNReal_def (x y : E2) :
    coulombKernelENNReal x y = (ENNReal.ofReal ‖x - y‖)⁻¹ := by rw [coulombKernelENNReal]

@[simp, grind =] theorem coulombKernelENNReal_self (x : E2) : coulombKernelENNReal x x = ⊤ := by
  simp [coulombKernelENNReal_def]

@[simp, grind =] theorem coulombKernelENNReal_of_ne {x y : E2} (h : x ≠ y) :
    coulombKernelENNReal x y = ENNReal.ofReal ‖x - y‖⁻¹ := by
  rw [coulombKernelENNReal_def, ENNReal.ofReal_inv_of_pos (norm_sub_pos_iff.mpr h)]

/-- Symmetry of the 2D Coulomb kernel. -/
theorem coulombKernelENNReal_comm (x y : E2) :
    coulombKernelENNReal x y = coulombKernelENNReal y x := by
  rw [coulombKernelENNReal_def, coulombKernelENNReal_def, norm_sub_rev]

/-- Linear isometries of `EuclideanSpace ℝ (Fin 2)` preserve the 2D Coulomb kernel. -/
theorem coulombKernelENNReal_map_isometry (T : E2 ≃ₗᵢ[ℝ] E2) (x y : E2) :
    coulombKernelENNReal (T x) (T y) = coulombKernelENNReal x y := by
  rw [coulombKernelENNReal_def, coulombKernelENNReal_def, ← map_sub, T.norm_map]

/-- Joint measurability of the 2D Coulomb kernel. -/
@[fun_prop] theorem measurable_coulombKernelENNReal :
    Measurable (fun p : E2 × E2 ↦ coulombKernelENNReal p.1 p.2) := by
  simp only [coulombKernelENNReal_def]; fun_prop

/-- Right-variable measurability of the 2D Coulomb kernel. -/
@[fun_prop] theorem measurable_coulombKernelENNReal_right (x : E2) :
    Measurable (fun y : E2 ↦ coulombKernelENNReal x y) := by
  simp only [coulombKernelENNReal_def]; fun_prop

/-- The extended-nonnegative 2D Coulomb potential `∫⁻ y, ‖x - y‖⁻¹ ∂μ`. -/
def coulombPotentialENNReal (μ : Measure E2) (x : E2) : ℝ≥0∞ := ∫⁻ y, coulombKernelENNReal x y ∂μ

theorem coulombPotentialENNReal_def (μ : Measure E2) (x : E2) :
    coulombPotentialENNReal μ x = ∫⁻ y, coulombKernelENNReal x y ∂μ := by
  rw [coulombPotentialENNReal]

/-- The extended-nonnegative bilinear 2D Coulomb interaction `∫⁻ x, ∫⁻ y, ‖x - y‖⁻¹ ∂ν ∂μ`. -/
def coulombBilinearENNReal (μ ν : Measure E2) : ℝ≥0∞ := ∫⁻ x, ∫⁻ y, coulombKernelENNReal x y ∂ν ∂μ

theorem coulombBilinearENNReal_def (μ ν : Measure E2) :
    coulombBilinearENNReal μ ν = ∫⁻ x, ∫⁻ y, coulombKernelENNReal x y ∂ν ∂μ := by
  rw [coulombBilinearENNReal]

/-- Symmetry of the bilinear 2D Coulomb interaction for `SFinite` measures. -/
theorem coulombBilinearENNReal_comm (μ ν : Measure E2) [SFinite μ] [SFinite ν] :
    coulombBilinearENNReal μ ν = coulombBilinearENNReal ν μ := by
  rw [coulombBilinearENNReal_def, coulombBilinearENNReal_def,
    lintegral_lintegral_swap measurable_coulombKernelENNReal.aemeasurable]
  simp_rw [coulombKernelENNReal_comm]

/-- The extended-nonnegative 2D Coulomb energy `∫⁻ x, coulombPotentialENNReal μ x ∂μ`. -/
def coulombEnergyENNReal (μ : Measure E2) : ℝ≥0∞ := ∫⁻ x, coulombPotentialENNReal μ x ∂μ

theorem coulombEnergyENNReal_def (μ : Measure E2) :
    coulombEnergyENNReal μ = ∫⁻ x, coulombPotentialENNReal μ x ∂μ := by rw [coulombEnergyENNReal]

/-- Diagonal representation of `coulombEnergyENNReal` via `coulombBilinearENNReal`. -/
theorem coulombEnergyENNReal_eq_bilinear (μ : Measure E2) : coulombEnergyENNReal μ =
    coulombBilinearENNReal μ μ := by
  simp_rw [coulombEnergyENNReal_def, coulombPotentialENNReal_def, coulombBilinearENNReal_def]

/-- Extended-nonnegative 2D Yukawa kernel `exp(-‖x - y‖) / ‖x - y‖`, equal to `⊤` at `x = y`. -/
def yukawaKernelENNReal (x y : E2) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖x - y‖)) * (ENNReal.ofReal ‖x - y‖)⁻¹

theorem yukawaKernelENNReal_def (x y : E2) : yukawaKernelENNReal x y =
    ENNReal.ofReal (Real.exp (-‖x - y‖)) * (ENNReal.ofReal ‖x - y‖)⁻¹ := by rw [yukawaKernelENNReal]

@[simp, grind =] theorem yukawaKernelENNReal_self (x : E2) : yukawaKernelENNReal x x = ⊤ := by
  simp [yukawaKernelENNReal_def]

@[simp, grind =] theorem yukawaKernelENNReal_of_ne {x y : E2} (h : x ≠ y) :
    yukawaKernelENNReal x y = ENNReal.ofReal (Real.exp (-‖x - y‖) / ‖x - y‖) := by
  rw [yukawaKernelENNReal_def, div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_nonneg _),
    ENNReal.ofReal_inv_of_pos (norm_sub_pos_iff.mpr h)]

/-- Symmetry of the 2D Yukawa kernel. -/
theorem yukawaKernelENNReal_comm (x y : E2) :
    yukawaKernelENNReal x y = yukawaKernelENNReal y x := by
  rw [yukawaKernelENNReal_def, yukawaKernelENNReal_def, norm_sub_rev]

/-- Joint measurability of the 2D Yukawa kernel. -/
@[fun_prop] theorem measurable_yukawaKernelENNReal :
    Measurable (fun p : E2 × E2 ↦ yukawaKernelENNReal p.1 p.2) := by
  simp only [yukawaKernelENNReal_def]; fun_prop

/-- Pointwise upper bound of the 2D Yukawa kernel by the 2D Coulomb kernel. -/
theorem yukawaKernelENNReal_le_coulombKernelENNReal (x y : E2) :
    yukawaKernelENNReal x y ≤ coulombKernelENNReal x y := by
  rw [yukawaKernelENNReal_def, coulombKernelENNReal_def]
  exact (mul_le_mul_left (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg (x - y))))) _).trans_eq (one_mul _)

/-- Lower comparison of the 2D Yukawa kernel against the 2D Coulomb kernel on `closedBall 0 R`. -/
theorem exp_neg_two_mul_coulombKernelENNReal_le_yukawaKernelENNReal {R : ℝ} {x y : E2}
    (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R) :
    ENNReal.ofReal (Real.exp (-2 * R)) * coulombKernelENNReal x y ≤ yukawaKernelENNReal x y := by
  rw [yukawaKernelENNReal_def, coulombKernelENNReal_def]
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  gcongr; linarith [norm_sub_le x y]

/-- The extended-nonnegative 2D Yukawa potential `∫⁻ y, exp(-‖x - y‖) / ‖x - y‖ ∂μ`. -/
def yukawaPotentialENNReal (μ : Measure E2) (x : E2) : ℝ≥0∞ := ∫⁻ y, yukawaKernelENNReal x y ∂μ

theorem yukawaPotentialENNReal_def (μ : Measure E2) (x : E2) :
    yukawaPotentialENNReal μ x = ∫⁻ y, yukawaKernelENNReal x y ∂μ := by rw [yukawaPotentialENNReal]

/-- The 2D Yukawa potential is bounded above by the 2D Coulomb potential. -/
theorem yukawaPotentialENNReal_le_coulombPotentialENNReal (μ : Measure E2) (x : E2) :
    yukawaPotentialENNReal μ x ≤ coulombPotentialENNReal μ x :=
  lintegral_mono fun y ↦ yukawaKernelENNReal_le_coulombKernelENNReal x y

/-- Lower comparison of the 2D Yukawa potential on `Metric.closedBall 0 R`. -/
theorem exp_neg_two_mul_coulombPotentialENNReal_le_yukawaPotentialENNReal {R : ℝ} {μ : Measure E2}
    (hsupp : μ (Metric.closedBall 0 R)ᶜ = 0) {x : E2} (hx : x ∈ Metric.closedBall 0 R) :
    ENNReal.ofReal (Real.exp (-2 * R)) * coulombPotentialENNReal μ x ≤
      yukawaPotentialENNReal μ x := by
  rw [coulombPotentialENNReal_def, yukawaPotentialENNReal_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono_ae ((ae_iff.mpr hsupp).mono fun _ hy ↦
    exp_neg_two_mul_coulombKernelENNReal_le_yukawaKernelENNReal hx hy)

/-- The real-valued 2D Coulomb potential `∫ y, ‖x - y‖⁻¹ ∂μ`. -/
def coulombPotential (μ : Measure E2) (x : E2) : ℝ := ∫ y, ‖x - y‖⁻¹ ∂μ

theorem coulombPotential_def (μ : Measure E2) (x : E2) :
    coulombPotential μ x = ∫ y, ‖x - y‖⁻¹ ∂μ := by rw [coulombPotential]

/-- The real-valued 2D Yukawa potential `∫ y, exp(-‖x - y‖) / ‖x - y‖ ∂μ`. -/
def yukawaPotential (μ : Measure E2) (x : E2) : ℝ := ∫ y, Real.exp (-‖x - y‖) / ‖x - y‖ ∂μ

theorem yukawaPotential_def (μ : Measure E2) (x : E2) :
    yukawaPotential μ x = ∫ y, Real.exp (-‖x - y‖) / ‖x - y‖ ∂μ := by rw [yukawaPotential]

private lemma integrable_and_ofReal_of_ae_eq {μ : Measure E2} {f : E2 → ℝ} {g : E2 → ℝ≥0∞}
    (hf : Measurable f) (hf_nn : ∀ y, 0 ≤ f y) (hae : (fun y ↦ ENNReal.ofReal (f y)) =ᵐ[μ] g)
    (hfin : ∫⁻ y, g y ∂μ < ⊤) : Integrable f μ ∧ ENNReal.ofReal (∫ y, f y ∂μ) = ∫⁻ y, g y ∂μ := by
  have hint : Integrable f μ := ⟨hf.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_congr_ae (hae.mono fun y hy ↦ by
      dsimp only at hy; rw [Real.eNorm_eq_ofReal (hf_nn y), hy])]; exact hfin⟩
  exact ⟨hint, by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn), lintegral_congr_ae hae]⟩

private lemma integrable_and_ofReal_coulomb {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : coulombPotentialENNReal μ x < ⊤) : Integrable (fun y ↦ ‖x - y‖⁻¹) μ ∧
      ENNReal.ofReal (coulombPotential μ x) = coulombPotentialENNReal μ x :=
  integrable_and_ofReal_of_ae_eq
    ((continuous_norm.comp (continuous_const.sub continuous_id)).measurable.inv)
    (fun _ ↦ inv_nonneg.mpr (norm_nonneg _)) ((ae_iff.mpr (by simpa [Set.compl_def] using hμ)).mono
      fun _ hy ↦ (coulombKernelENNReal_of_ne (Ne.symm hy)).symm) hfin

/-- Integrability of the real Coulomb kernel when `μ {x} = 0` and the potential is finite. -/
theorem integrable_coulombKernel_of_potential_lt_top {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : coulombPotentialENNReal μ x < ⊤) : Integrable (fun y ↦ ‖x - y‖⁻¹) μ :=
  (integrable_and_ofReal_coulomb hμ hfin).1

/-- Exact `ENNReal` bridge for `coulombPotential` when `μ {x} = 0` and the potential is finite. -/
theorem ofReal_coulombPotential_eq {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : coulombPotentialENNReal μ x < ⊤) :
    ENNReal.ofReal (coulombPotential μ x) = coulombPotentialENNReal μ x :=
  (integrable_and_ofReal_coulomb hμ hfin).2

/-- Exact `toReal` bridge for `coulombPotential` when `μ {x} = 0` and the potential is finite. -/
theorem coulombPotential_eq_toReal {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : coulombPotentialENNReal μ x < ⊤) :
    coulombPotential μ x = (coulombPotentialENNReal μ x).toReal := by
  rw [← ofReal_coulombPotential_eq hμ hfin, ENNReal.toReal_ofReal (by
    rw [coulombPotential_def]; exact integral_nonneg fun _ ↦ by positivity)]

private lemma integrable_and_ofReal_yukawa {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : yukawaPotentialENNReal μ x < ⊤) :
    Integrable (fun y ↦ Real.exp (-‖x - y‖) / ‖x - y‖) μ ∧
      ENNReal.ofReal (yukawaPotential μ x) = yukawaPotentialENNReal μ x := by
  have hn : Measurable (fun y : E2 ↦ ‖x - y‖) := by fun_prop
  exact integrable_and_ofReal_of_ae_eq ((Real.continuous_exp.measurable.comp hn.neg).div hn)
    (fun _ ↦ div_nonneg (Real.exp_nonneg _) (norm_nonneg _)) ((ae_iff.mpr (by
      simpa [Set.compl_def] using hμ)).mono fun _ hy ↦
        (yukawaKernelENNReal_of_ne (Ne.symm hy)).symm) hfin

/-- Integrability of the real Yukawa kernel when `μ {x} = 0` and the potential is finite. -/
theorem integrable_yukawaKernel_of_potential_lt_top {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : yukawaPotentialENNReal μ x < ⊤) :
    Integrable (fun y ↦ Real.exp (-‖x - y‖) / ‖x - y‖) μ := (integrable_and_ofReal_yukawa hμ hfin).1

/-- Exact `ENNReal` bridge for `yukawaPotential` when `μ {x} = 0` and the potential is finite. -/
theorem ofReal_yukawaPotential_eq {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : yukawaPotentialENNReal μ x < ⊤) :
    ENNReal.ofReal (yukawaPotential μ x) = yukawaPotentialENNReal μ x :=
  (integrable_and_ofReal_yukawa hμ hfin).2

/-- Exact `toReal` bridge for `yukawaPotential` when `μ {x} = 0` and the potential is finite. -/
theorem yukawaPotential_eq_toReal {μ : Measure E2} {x : E2} (hμ : μ {x} = 0)
    (hfin : yukawaPotentialENNReal μ x < ⊤) :
    yukawaPotential μ x = (yukawaPotentialENNReal μ x).toReal := by
  rw [← ofReal_yukawaPotential_eq hμ hfin, ENNReal.toReal_ofReal (by
    rw [yukawaPotential_def]; exact integral_nonneg fun _ ↦ by positivity)]

/-! ### Local mass bounds and layer-cake identity -/

/-- General local mass bound in terms of the 2D Coulomb potential. -/
theorem measure_closedBall_le_mul_coulombPotentialENNReal (μ : Measure E2) (x : E2) {r : ℝ}
    (hr : 0 < r) : μ (Metric.closedBall x r) ≤ ENNReal.ofReal r * coulombPotentialENNReal μ x := by
  rw [coulombPotentialENNReal_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_one (Metric.closedBall x r)).symm.trans_le
    ((setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _))
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
  rw [coulombKernelENNReal_def,
    ← ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]; gcongr

/-- General local mass bound in terms of the 2D Yukawa potential. -/
theorem measure_closedBall_le_mul_yukawaPotentialENNReal (μ : Measure E2) (x : E2) {r : ℝ}
    (hr : 0 < r) :
    μ (Metric.closedBall x r) ≤ ENNReal.ofReal (r * Real.exp r) * yukawaPotentialENNReal μ x := by
  rw [yukawaPotentialENNReal_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_one (Metric.closedBall x r)).symm.trans_le
    ((setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_).trans
      (setLIntegral_le_lintegral _ _))
  rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
  rw [yukawaKernelENNReal_def, ENNReal.ofReal_mul hr.le]
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp r) * ENNReal.ofReal (Real.exp (-‖x - y‖)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r * (ENNReal.ofReal ‖x - y‖)⁻¹ := by
    rw [← ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]; gcongr
  exact ((one_mul 1).symm.trans_le (mul_le_mul' h2 h1)).trans_eq (by ring)

/-- Fundamental theorem of calculus for `lintegral` of a nonnegative derivative on `Ioo a b`. -/
theorem lintegral_Ioo_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ}
    (hf_nn : ∀ t ∈ Ioo a b, 0 ≤ f t) (hderiv : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t)
    (hF_cont : ContinuousOn F (Icc a b)) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal (f t) = ENNReal.ofReal (F b - F a) := by
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg (uIcc_of_le hab ▸ hF_cont)
    (by simpa [min_eq_left hab, max_eq_right hab] using hderiv)
    (by simpa [min_eq_left hab, max_eq_right hab] using hf_nn)
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hint)
      (ae_restrict_of_forall_mem measurableSet_Ioo hf_nn), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hF_cont hderiv hint]

private lemma lintegral_inv_sq_Ioo {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ s in Ioo a b, (ENNReal.ofReal (s ^ 2))⁻¹ = ENNReal.ofReal (a⁻¹ - b⁻¹) := by
  rw [setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
      (ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (lt_trans ha hs.1))).symm,
    lintegral_Ioo_of_hasDerivAt hab (F := fun t : ℝ ↦ -t⁻¹) (fun _ _ ↦ by positivity)
      (fun s hs ↦ by convert (hasDerivAt_inv (lt_trans ha hs.1).ne').neg using 1; ring)
      (ContinuousOn.neg (continuousOn_inv₀.mono fun s hs ↦ (lt_of_lt_of_le ha hs.1).ne'))]
  congr 1; ring

private lemma lintegral_inv_sq_Ioo_zero {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ s in Ioo (0 : ℝ) δ, (ENNReal.ofReal (s ^ 2))⁻¹ = ⊤ := by
  rw [eq_top_iff]; refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  let ε := min (δ / 2) (c.toReal + δ⁻¹ + 1)⁻¹; have hε0 : 0 < ε := by positivity
  have hbig : c.toReal + δ⁻¹ < ε⁻¹ := lt_of_lt_of_le (by linarith)
    ((inv_inv _).symm.trans_le (inv_anti₀ hε0 (min_le_right _ _)))
  calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne_top).symm
    _ ≤ ENNReal.ofReal (ε⁻¹ - δ⁻¹) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ s in Ioo ε δ, (ENNReal.ofReal (s ^ 2))⁻¹ :=
        (lintegral_inv_sq_Ioo hε0 (lt_of_le_of_lt (min_le_left _ _) (by linarith)).le).symm
    _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_left hε0.le)

/-- Near-field layer-cake identity on `EuclideanSpace ℝ (Fin d)`. -/
theorem setLIntegral_coulombKernel_ball_eq {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite ν] (X : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ Y in Metric.ball X δ, (ENNReal.ofReal ‖X - Y‖)⁻¹ ∂ν =
      (ENNReal.ofReal δ)⁻¹ * ν (Metric.ball X δ) +
        ∫⁻ s in Ioo (0 : ℝ) δ, (ENNReal.ofReal (s ^ 2))⁻¹ * ν (Metric.ball X s) := by
  rw [setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun Y hY ↦
    show (ENNReal.ofReal ‖X - Y‖)⁻¹ = (ENNReal.ofReal δ)⁻¹ + ∫⁻ s in Ioo (0 : ℝ) δ,
        (ENNReal.ofReal (s ^ 2))⁻¹ *
          (Metric.ball X s).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) Y by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hY; by_cases hYX : Y = X
      · subst hYX; simp only [sub_self, norm_zero, ENNReal.ofReal_zero, ENNReal.inv_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioo fun s (hs : s ∈ Ioo 0 δ) ↦
            show (ENNReal.ofReal (s ^ 2))⁻¹ *
              (Metric.ball Y s).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) Y =
              (ENNReal.ofReal (s ^ 2))⁻¹ by simp [Metric.mem_ball, hs.1],
          lintegral_inv_sq_Ioo_zero hδ, add_top]
      · have hr : 0 < ‖X - Y‖ := norm_sub_pos_iff.mpr (Ne.symm hYX)
        have hms : MeasurableSet {s : ℝ | ‖X - Y‖ < s} :=
          measurableSet_lt continuous_const.measurable measurable_id
        have hset : Ioo (0 : ℝ) δ ∩ {s : ℝ | ‖X - Y‖ < s} = Ioo ‖X - Y‖ δ := Set.ext fun s ↦
          ⟨fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨lt_trans hr h1, h2⟩, h1⟩⟩
        rw [show (∫⁻ s in Ioo (0 : ℝ) δ, (ENNReal.ofReal (s ^ 2))⁻¹ *
              (Metric.ball X s).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) Y) =
            ∫⁻ s in Ioo ‖X - Y‖ δ, (ENNReal.ofReal (s ^ 2))⁻¹ by
          rw [← hset, inter_comm, ← Measure.restrict_restrict hms, ← lintegral_indicator hms]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
          by_cases hs : ‖X - Y‖ < s <;> simp [hs, Metric.mem_ball, dist_eq_norm, norm_sub_rev],
          lintegral_inv_sq_Ioo hr hY.le, ← ENNReal.ofReal_inv_of_pos hδ,
          ← ENNReal.ofReal_inv_of_pos hr,
          ← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr (inv_anti₀ hr hY.le))]
        congr 1; ring]
  have hmeas_ind : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (ENNReal.ofReal (p.2 ^ 2))⁻¹ *
        (Metric.ball X p.2).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.1) := by
    rw [show (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (ENNReal.ofReal (p.2 ^ 2))⁻¹ *
          (Metric.ball X p.2).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) p.1) =
        {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖X - p.1‖ < p.2}.indicator
          (fun p ↦ (ENNReal.ofReal (p.2 ^ 2))⁻¹) from funext fun ⟨Y, s⟩ ↦ by
      by_cases h : ‖X - Y‖ < s <;> simp [h, Metric.mem_ball, dist_eq_norm, norm_sub_rev]]
    exact ((ENNReal.measurable_ofReal.comp
      ((continuous_pow 2).measurable.comp measurable_snd)).inv).indicator
      (measurableSet_lt (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable
        measurable_snd)
  rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ]
  congr 1; rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [lintegral_const_mul' _ _
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hs.1)).ne'),
      lintegral_indicator_one Metric.isOpen_ball.measurableSet,
      Measure.restrict_apply Metric.isOpen_ball.measurableSet,
      inter_eq_self_of_subset_left (Metric.ball_subset_ball hs.2.le)]

/-- Near-field layer-cake upper bound for the 2D Yukawa kernel on `Metric.ball x δ`. -/
theorem setLIntegral_yukawaKernelENNReal_ball_le (μ : Measure E2) [SFinite μ] (x : E2) {δ : ℝ}
    (hδ : 0 < δ) : ∫⁻ y in Metric.ball x δ, yukawaKernelENNReal x y ∂μ ≤
      (ENNReal.ofReal δ)⁻¹ * μ (Metric.ball x δ) +
        ∫⁻ s in Ioo (0 : ℝ) δ, (ENNReal.ofReal (s ^ 2))⁻¹ * μ (Metric.ball x s) :=
  (lintegral_mono fun y ↦ yukawaKernelENNReal_le_coulombKernelENNReal x y).trans_eq
    (setLIntegral_coulombKernel_ball_eq μ x hδ)

/-- Near-field Coulomb bound from a `s ^ (3/2)` local mass bound. -/
theorem setLIntegral_coulombKernel_ball_le_of_localMass {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ν] (X : EuclideanSpace ℝ (Fin d)) {δ C : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C)
    (hmass : ∀ s ∈ Ioc (0 : ℝ) δ, ν (Metric.ball X s) ≤ ENNReal.ofReal (C * s ^ ((3 : ℝ) / 2))) :
    ∫⁻ Y in Metric.ball X δ, (ENNReal.ofReal ‖X - Y‖)⁻¹ ∂ν ≤ ENNReal.ofReal (3 * C * Real.sqrt δ) :=
  by
  rw [setLIntegral_coulombKernel_ball_eq ν X hδ]
  have h1 : (ENNReal.ofReal δ)⁻¹ * ν (Metric.ball X δ) ≤ ENNReal.ofReal (C * Real.sqrt δ) := by
    refine (mul_le_mul_right (hmass δ ⟨hδ, le_rfl⟩) _).trans_eq ?_
    rw [← ENNReal.ofReal_inv_of_pos hδ, ← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_neg_one, ← Real.rpow_add hδ]; norm_num
  have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-(1 : ℝ) / 2)) volume 0 δ :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : ∫⁻ s in Ioo (0 : ℝ) δ, (ENNReal.ofReal (s ^ 2))⁻¹ * ν (Metric.ball X s) ≤
      ENNReal.ofReal (2 * C * Real.sqrt δ) := by
    refine (show ∫⁻ s in Ioo (0 : ℝ) δ, (ENNReal.ofReal (s ^ 2))⁻¹ * ν (Metric.ball X s) ≤
        ∫⁻ s in Ioo (0 : ℝ) δ, ENNReal.ofReal (C * s ^ (-(1 : ℝ) / 2)) from
      setLIntegral_mono' measurableSet_Ioo fun s hs ↦
        (mul_le_mul_right (hmass s ⟨hs.1, hs.2.le⟩) _).trans_eq (by
          rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hs.1),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_left_comm, show (s ^ 2)⁻¹ = s ^ (-(2 : ℝ)) by
            rw [Real.rpow_neg hs.1.le, Real.rpow_two], ← Real.rpow_add hs.1]; norm_num)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal
        (((intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp hint).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦
          mul_nonneg hC (Real.rpow_nonneg hs.1.le _)),
      integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
      integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
      Real.sqrt_eq_rpow]; congr 1; norm_num; ring
  exact (add_le_add h1 h2).trans_eq
    (by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring)

/-! ### Planar embedding, polar coordinates, and 3D Yukawa traces -/

/-- Canonical isometric embedding of the horizontal plane `ℝ²` into `ℝ³` as `z = 0`. -/
def embedPlane : E2 →ₗᵢ[ℝ] E3 where
  toFun y := WithLp.toLp 2 ![y 0, y 1, 0]
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_two]; simp

@[simp, grind =] theorem embedPlane_apply_zero (y : E2) : embedPlane y 0 = y 0 := by
  rw [embedPlane]; rfl

@[simp, grind =] theorem embedPlane_apply_one (y : E2) : embedPlane y 1 = y 1 := by
  rw [embedPlane]; rfl

@[simp, grind =] theorem embedPlane_apply_two (y : E2) : embedPlane y 2 = 0 := by
  rw [embedPlane]; rfl

@[simp, grind =] theorem norm_embedPlane_sub (x y : E2) :
    ‖embedPlane x - embedPlane y‖ = ‖x - y‖ := by rw [← map_sub, embedPlane.norm_map]

private def projPlane (X : E3) : E2 := WithLp.toLp 2 ![X 0, X 1]

private lemma norm_projPlane_sub_le (X : E3) (y : E2) : ‖projPlane X - y‖ ≤ ‖X - embedPlane y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  refine Real.sqrt_le_sqrt ?_
  simp only [PiLp.sub_apply, projPlane, embedPlane_apply_zero, embedPlane_apply_one,
    embedPlane_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
  linarith [sq_nonneg ‖X 2‖]

/-- Polar coordinate vector `(r cos θ, r sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def polarVec (r θ : ℝ) : E2 := WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]

theorem polarVec_def (r θ : ℝ) :
    polarVec r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by rw [polarVec]

@[simp, grind =] theorem polarVec_apply_zero (r θ : ℝ) : polarVec r θ 0 = r * Real.cos θ := by
  rw [polarVec_def]; rfl

@[simp, grind =] theorem polarVec_apply_one (r θ : ℝ) : polarVec r θ 1 = r * Real.sin θ := by
  rw [polarVec_def]; rfl

/-- Euclidean norm of `polarVec r θ` for nonnegative `r`. -/
@[simp] theorem norm_polarVec_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖polarVec r θ‖ = r := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, polarVec_apply_zero, polarVec_apply_one]
  rw [show (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
    r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one,
    Real.sqrt_sq hr]

private def equivProd2D : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

/-- Continuity of the polar coordinate map `(r, θ) ↦ polarVec r θ`. -/
@[fun_prop] theorem continuous_polarVec : Continuous (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
    (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)

/-- Polar-coordinate Lebesgue integration formula on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lintegral_polar {f : E2 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : E2, f x =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, f (polarVec r θ) := by
  have hvp : MeasurePreserving equivProd2D volume volume := (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hcomp : ∀ p : ℝ × ℝ, equivProd2D.symm (polarCoord.symm p) = polarVec p.1 p.2 := fun p ↦ by
    ext i; fin_cases i <;> simp [equivProd2D, polarVec_def]
  rw [← hvp.symm.lintegral_comp_emb equivProd2D.symm.measurableEmbedding,
    ← lintegral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ f (equivProd2D.symm p)), polarCoord_target]
  simp_rw [smul_eq_mul, hcomp]; rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · exact setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦
      lintegral_const_mul' (ENNReal.ofReal r) (fun θ ↦ f (polarVec r θ)) ENNReal.ofReal_ne_top
  · exact (ENNReal.measurable_ofReal.comp measurable_fst |>.mul
      (hf.comp continuous_polarVec.measurable)).aemeasurable

private def rotOfCosSin (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun y := WithLp.toLp 2 ![c * y 0 + s * y 1, -s * y 0 + c * y 1]
  invFun y := WithLp.toLp 2 ![c * y 0 - s * y 1, s * y 0 + c * y 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  left_inv y := by
    ext i; fin_cases i
    · change c * (c * y 0 + s * y 1) - s * (-s * y 0 + c * y 1) = y 0; linear_combination y 0 * hcs
    · change s * (c * y 0 + s * y 1) + c * (-s * y 0 + c * y 1) = y 1; linear_combination y 1 * hcs
  right_inv y := by
    ext i; fin_cases i
    · change c * (c * y 0 - s * y 1) + s * (s * y 0 + c * y 1) = y 0; linear_combination y 0 * hcs
    · change -s * (c * y 0 - s * y 1) + c * (s * y 0 + c * y 1) = y 1; linear_combination y 1 * hcs
  norm_map' y := by
    change ‖WithLp.toLp 2 ![c * y 0 + s * y 1, -s * y 0 + c * y 1]‖ = ‖y‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    congr 1; simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * hcs

private lemma coord_sq_add_eq_norm_sq (x : E2) : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs, sq_abs]

/-- Planar rotation mapping `x` to `(‖x‖, 0)` on the nonnegative first coordinate axis. -/
def rotateToPosX (x : E2) : E2 ≃ₗᵢ[ℝ] E2 :=
  if hx : x = 0 then LinearIsometryEquiv.refl ℝ E2 else rotOfCosSin (x 0 / ‖x‖) (x 1 / ‖x‖)
    (by field_simp [norm_ne_zero_iff.mpr hx]; exact coord_sq_add_eq_norm_sq x)

/-- `rotateToPosX x` maps `x` to `polarVec ‖x‖ 0`. -/
theorem rotateToPosX_apply_self (x : E2) : rotateToPosX x x = polarVec ‖x‖ 0 := by
  unfold rotateToPosX; split_ifs with hx
  · subst hx; ext i; fin_cases i <;> simp [polarVec_def]
  · ext i; fin_cases i
    · change (x 0 / ‖x‖) * x 0 + (x 1 / ‖x‖) * x 1 = ‖x‖ * Real.cos 0
      rw [Real.cos_zero, mul_one]; field_simp [norm_ne_zero_iff.mpr hx]
      exact coord_sq_add_eq_norm_sq x
    · change -(x 1 / ‖x‖) * x 0 + (x 0 / ‖x‖) * x 1 = ‖x‖ * Real.sin 0
      rw [Real.sin_zero, mul_zero]; ring

private lemma lintegral_inv_sqrt_sub_sq_Ioo_zero {a : ℝ} (ha : 0 < a) :
    ∫⁻ r in Ioo (0 : ℝ) a, ENNReal.ofReal (r / Real.sqrt (a ^ 2 - r ^ 2)) = ENNReal.ofReal a := by
  have h := lintegral_Ioo_of_hasDerivAt ha.le (F := fun t ↦ -Real.sqrt (a ^ 2 - t ^ 2))
    (f := fun r ↦ r / Real.sqrt (a ^ 2 - r ^ 2))
    (fun r hr ↦ div_nonneg hr.1.le (Real.sqrt_nonneg _)) (fun r hr ↦ by
      have hpos : 0 < a ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
      have h1 : HasDerivAt (fun t : ℝ ↦ a ^ 2 - t ^ 2) (0 - 2 * r ^ (2 - 1)) r :=
        (hasDerivAt_const r (a ^ 2)).sub (hasDerivAt_pow 2 r)
      exact (h1.sqrt hpos.ne').neg.congr_deriv (by field_simp [(Real.sqrt_pos.mpr hpos).ne']; ring))
    (by fun_prop)
  rw [h, sub_self, Real.sqrt_zero, neg_zero, zero_sub, neg_neg, zero_pow two_ne_zero, sub_zero,
    Real.sqrt_sq ha.le]

/-- Exact total integral of `(a² - ‖y‖²)⁻¹/²` over the open planar disk `Metric.ball 0 a`. -/
theorem lintegral_inv_sqrt_sub_sq_ball {a : ℝ} (ha : 0 < a) :
    ∫⁻ y in Metric.ball (0 : E2) a, ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹ =
      ENNReal.ofReal (2 * π * a) := by
  have hmeas : Measurable ((Metric.ball (0 : E2) a).indicator
      (fun y ↦ ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹)) :=
    (ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (continuous_norm.measurable.pow_const 2))).inv)).indicator
      Metric.isOpen_ball.measurableSet
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, lintegral_polar hmeas]
  have hinner : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
        (Metric.ball (0 : E2) a).indicator
          (fun y ↦ ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹) (polarVec r θ) =
      (Ioo (0 : ℝ) a).indicator
        (fun r ↦ ENNReal.ofReal (2 * π) * ENNReal.ofReal (r / Real.sqrt (a ^ 2 - r ^ 2))) r := by
    intro r hr; by_cases hra : r < a
    · have hmem : ∀ θ, polarVec r θ ∈ Metric.ball (0 : E2) a := fun θ ↦ by
        rwa [Metric.mem_ball, dist_zero_right, norm_polarVec_of_nonneg hr.le]
      simp only [Set.indicator_of_mem (hmem _), norm_polarVec_of_nonneg hr.le,
        Set.indicator_of_mem (show r ∈ Ioo 0 a from ⟨hr, hra⟩), lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_neg_eq_add]
      rw [show π + π = 2 * π by ring, div_eq_mul_inv, ENNReal.ofReal_mul hr.le]; ring
    · have hnot : ∀ θ, polarVec r θ ∉ Metric.ball (0 : E2) a := fun θ ↦ by
        rwa [Metric.mem_ball, dist_zero_right, norm_polarVec_of_nonneg hr.le]
      simp [Set.indicator_of_notMem (hnot _),
        Set.indicator_of_notMem (show r ∉ Ioo 0 a from fun h ↦ hra h.2)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_sqrt_sub_sq_Ioo_zero ha,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_inv_sqrt_Ioo_le {p q L : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hlen : q - p ≤ L) :
    ∫⁻ u in Ioo p q, ENNReal.ofReal (Real.sqrt u)⁻¹ ≤ ENNReal.ofReal (2 * Real.sqrt L) := by
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 : ℝ) / 2)) volume p q :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcongr : ∫⁻ u in Ioo p q, ENNReal.ofReal (Real.sqrt u)⁻¹ =
      ∫⁻ u in Ioo p q, ENNReal.ofReal (u ^ (-(1 : ℝ) / 2)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (lt_of_le_of_lt hp hu.1).le, neg_div]
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpq).mp hint)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦
        Real.rpow_nonneg (lt_of_le_of_lt hp hu.1).le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq,
    integral_rpow (Or.inl (by norm_num))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [show (q ^ (-(1 : ℝ) / 2 + 1) - p ^ (-(1 : ℝ) / 2 + 1)) / (-(1 : ℝ) / 2 + 1) =
    2 * (Real.sqrt q - Real.sqrt p) by rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; norm_num; ring]
  have hsq : Real.sqrt q ^ 2 ≤ (Real.sqrt p + Real.sqrt (q - p)) ^ 2 := by
    rw [Real.sq_sqrt (le_trans hp hpq)]; nlinarith [Real.sq_sqrt hp,
      Real.sq_sqrt (sub_nonneg.mpr hpq), Real.sqrt_nonneg p, Real.sqrt_nonneg (q - p)]
  linarith [show Real.sqrt q - Real.sqrt p ≤ Real.sqrt (q - p) by
    nlinarith [Real.sqrt_nonneg q, Real.sqrt_nonneg p, Real.sqrt_nonneg (q - p)],
    Real.sqrt_le_sqrt hlen]

private lemma arc_measure_polar_ball_le {r ρ s : ℝ} (hr : 0 < r) (hρ : 0 ≤ ρ) (hs : 0 < s) :
    ENNReal.ofReal r * volume (Ioo (-π) π ∩ {θ : ℝ | polarVec r θ ∈ Metric.ball (polarVec ρ 0) s}) ≤
      ENNReal.ofReal (4 * π * s) := by
  by_cases hr2s : r ≤ 2 * s
  · refine (mul_le_mul_right (measure_mono inter_subset_left) _).trans ?_
    rw [Real.volume_Ioo, sub_neg_eq_add, ← ENNReal.ofReal_mul hr.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
  · push Not at hr2s; let δ := π * s / (2 * r)
    have hsub : Ioo (-π) π ∩ {θ : ℝ | polarVec r θ ∈ Metric.ball (polarVec ρ 0) s} ⊆ Ioo (-δ) δ :=
      fun θ ⟨hθI, hθA⟩ ↦ by
        have hdist := sq_lt_sq' (by linarith [norm_nonneg (polarVec r θ - polarVec ρ 0)])
          (by simpa [Metric.mem_ball, dist_eq_norm] using hθA : ‖polarVec r θ - polarVec ρ 0‖ < s)
        have hsq : ‖polarVec r θ - polarVec ρ 0‖ ^ 2 =
            (r * Real.cos θ - ρ) ^ 2 + (r * Real.sin θ) ^ 2 := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, polarVec_apply_zero,
            polarVec_apply_one, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero]
        have hcos_pos : 0 < Real.cos θ := by
          by_contra hle; push Not at hle; rw [hsq] at hdist
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le hρ) hle,
            Real.cos_sq_add_sin_sq θ, sq_nonneg ρ, sq_nonneg r, sq_nonneg s]
        have habs_lt_pi : |θ| < π := abs_lt.mpr ⟨hθI.1, hθI.2⟩
        have habs_lt_half : |θ| < π / 2 := by
          by_contra hge; push Not at hge
          have := Real.cos_nonpos_of_pi_div_two_le_of_le hge
            (habs_lt_pi.le.trans (by linarith [Real.pi_pos]))
          rw [Real.cos_abs] at this; linarith
        have hsin_lt : r * Real.sin |θ| < s := by
          have h1 : (r * Real.sin |θ|) ^ 2 < s ^ 2 := by
            rcases le_or_gt 0 θ with h0 | h0
            · rw [abs_of_nonneg h0]; rw [hsq] at hdist; nlinarith
            · rw [abs_of_neg h0, Real.sin_neg, mul_neg, neg_sq]; rw [hsq] at hdist; nlinarith
          nlinarith [mul_nonneg hr.le
            (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) habs_lt_pi.le)]
        have hj := mul_le_mul_of_nonneg_left (Real.mul_le_sin (abs_nonneg θ) habs_lt_half.le) hr.le
        have h2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt hj hsin_lt) Real.pi_pos
        rw [show π * (r * (2 / π * |θ|)) = 2 * r * |θ| by field_simp [Real.pi_ne_zero]] at h2
        exact abs_lt.mp ((lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * r)).mpr h2)
    refine (mul_le_mul_right (measure_mono hsub) _).trans ?_
    rw [Real.volume_Ioo, sub_neg_eq_add, ← ENNReal.ofReal_mul hr.le]
    exact ENNReal.ofReal_le_ofReal (by
      rw [show r * (δ + δ) = π * s by dsimp only [δ]; field_simp [hr.ne']; ring]
      nlinarith [Real.pi_pos])

/-- Uniform local mass bound for `(a² - ‖y‖²)⁻¹/²` on `Metric.ball 0 a`. -/
theorem lintegral_inv_sqrt_sub_sq_ball_le {a : ℝ} (ha : 0 < a) (x : E2) {s : ℝ} (hs : 0 < s) :
    ∫⁻ y in Metric.ball (0 : E2) a ∩ Metric.ball x s,
      ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹ ≤
      ENNReal.ofReal (16 * π / Real.sqrt a * s ^ ((3 : ℝ) / 2)) := by
  let T := rotateToPosX x; let ρ := ‖x‖; let x₀ := polarVec ρ 0
  have hTx : T x = x₀ := rotateToPosX_apply_self x
  have hrot : ∫⁻ y in Metric.ball (0 : E2) a ∩ Metric.ball x s,
      ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹ =
      ∫⁻ y in Metric.ball (0 : E2) a ∩ Metric.ball x₀ s,
      ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹ := by
    rw [← lintegral_indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet,
      ← lintegral_indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet,
      ← T.symm.measurePreserving.lintegral_comp_emb T.symm.toHomeomorph.measurableEmbedding]
    congr 1 with y
    have hmem : T.symm y ∈ Metric.ball (0 : E2) a ∩ Metric.ball x s ↔
        y ∈ Metric.ball (0 : E2) a ∩ Metric.ball x₀ s := by
      simp only [mem_inter_iff, Metric.mem_ball, dist_eq_norm, sub_zero, T.symm.norm_map]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [← T.symm.norm_map (y - x₀), map_sub, ← hTx,
        T.symm_apply_apply]⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by rwa [← T.norm_map (T.symm y - x), map_sub,
        T.apply_symm_apply, hTx]⟩⟩
    by_cases h : y ∈ Metric.ball (0 : E2) a ∩ Metric.ball x₀ s
    · rw [Set.indicator_of_mem (hmem.mpr h), Set.indicator_of_mem h, T.symm.norm_map]
    · rw [Set.indicator_of_notMem (mt hmem.mp h), Set.indicator_of_notMem h]
  have hmeas : Measurable ((Metric.ball (0 : E2) a ∩ Metric.ball x₀ s).indicator
      (fun y ↦ ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹)) :=
    (by fun_prop : Measurable fun y : E2 ↦ ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹).indicator
      (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet
  rw [hrot, ← lintegral_indicator (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet,
    lintegral_polar hmeas]
  let J := Ioo (max 0 (ρ - s)) (min a (ρ + s))
  have hrad : ∀ r ∈ Ioi (0 : ℝ), ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
        (Metric.ball (0 : E2) a ∩ Metric.ball x₀ s).indicator
          (fun y ↦ ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹) (polarVec r θ) ≤
      J.indicator (fun r ↦ ENNReal.ofReal (4 * π * s / Real.sqrt a) *
        ENNReal.ofReal (Real.sqrt (a - r))⁻¹) r := fun r hr ↦ by
    by_cases hrJ : r ∈ J
    · rw [Set.indicator_of_mem hrJ]
      have hra : r < a := lt_of_lt_of_le hrJ.2 (min_le_left _ _)
      have hsq_le : (Real.sqrt (a ^ 2 - r ^ 2))⁻¹ ≤ (Real.sqrt a)⁻¹ * (Real.sqrt (a - r))⁻¹ := by
        rw [← mul_inv, ← Real.sqrt_mul ha.le]
        exact inv_anti₀ (Real.sqrt_pos.mpr (mul_pos ha (sub_pos.mpr hra)))
          (Real.sqrt_le_sqrt (by nlinarith [mem_Ioi.mp hr]))
      let A := {θ : ℝ | polarVec r θ ∈ Metric.ball x₀ s}
      have hA_meas : MeasurableSet A :=
        (continuous_polarVec.comp (continuous_const.prodMk continuous_id)).measurable
          Metric.isOpen_ball.measurableSet
      calc ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π, _
          ≤ ENNReal.ofReal r * ∫⁻ θ in Ioo (-π) π,
              A.indicator (fun _ ↦ ENNReal.ofReal ((Real.sqrt a)⁻¹ * (Real.sqrt (a - r))⁻¹)) θ := by
            refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun θ _ ↦ ?_) _
            by_cases hmem : polarVec r θ ∈ Metric.ball (0 : E2) a ∩ Metric.ball x₀ s
            · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (show θ ∈ A from hmem.2),
                norm_polarVec_of_nonneg hr.le]; exact ENNReal.ofReal_le_ofReal hsq_le
            · rw [Set.indicator_of_notMem hmem]; exact bot_le
        _ = (ENNReal.ofReal r * volume (Ioo (-π) π ∩ A)) *
              (ENNReal.ofReal (Real.sqrt a)⁻¹ * ENNReal.ofReal (Real.sqrt (a - r))⁻¹) := by
            rw [lintegral_indicator hA_meas, lintegral_const, Measure.restrict_restrict hA_meas,
              Measure.restrict_apply_univ, inter_comm, ENNReal.ofReal_mul (by positivity)]; ring
        _ ≤ ENNReal.ofReal (4 * π * s) *
              (ENNReal.ofReal (Real.sqrt a)⁻¹ * ENNReal.ofReal (Real.sqrt (a - r))⁻¹) := by
            gcongr; exact arc_measure_polar_ball_le hr (norm_nonneg x) hs
        _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]
    · rw [Set.indicator_of_notMem hrJ]
      have h0 : ∀ θ, polarVec r θ ∉ Metric.ball (0 : E2) a ∩ Metric.ball x₀ s := fun θ ⟨h1, h2⟩ ↦ by
        have htri := lt_of_le_of_lt (abs_norm_sub_norm_le (polarVec r θ) x₀)
          (by simpa [Metric.mem_ball, dist_eq_norm] using h2)
        rw [norm_polarVec_of_nonneg hr.le, norm_polarVec_of_nonneg (norm_nonneg x)] at htri
        obtain ⟨hb1, hb2⟩ := abs_lt.mp htri
        have ha1 : r < a := by simpa [Metric.mem_ball, norm_polarVec_of_nonneg hr.le] using h1
        exact hrJ ⟨max_lt hr (by dsimp only [ρ]; linarith),
          lt_min ha1 (by dsimp only [ρ]; linarith)⟩
      simp [Set.indicator_of_notMem (h0 _)]
  calc ∫⁻ r in Ioi (0 : ℝ), _
      ≤ ∫⁻ r in Ioi (0 : ℝ), J.indicator (fun r ↦ ENNReal.ofReal (4 * π * s / Real.sqrt a) *
          ENNReal.ofReal (Real.sqrt (a - r))⁻¹) r := setLIntegral_mono' measurableSet_Ioi hrad
    _ = ENNReal.ofReal (4 * π * s / Real.sqrt a) *
          ∫⁻ r in J, ENNReal.ofReal (Real.sqrt (a - r))⁻¹ := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi (le_max_left 0 _))),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (4 * π * s / Real.sqrt a) * ENNReal.ofReal (2 * Real.sqrt (2 * s)) := by
        gcongr; by_cases hle : min a (ρ + s) ≤ max 0 (ρ - s)
        · rw [show J = ∅ from Ioo_eq_empty (not_lt.mpr hle), Measure.restrict_empty,
            lintegral_zero_measure]; exact bot_le
        · push Not at hle
          rw [show ∫⁻ r in J, ENNReal.ofReal (Real.sqrt (a - r))⁻¹ =
              ∫⁻ w in Ioo (a - min a (ρ + s)) (a - max 0 (ρ - s)),
                ENNReal.ofReal (Real.sqrt w)⁻¹ by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
              ← lintegral_sub_left_eq_self _ a]
            congr 1 with w; by_cases hw : w ∈ Ioo (a - min a (ρ + s)) (a - max 0 (ρ - s))
            · rw [Set.indicator_of_mem (show a - w ∈ J from ⟨by linarith [hw.2],
                by linarith [hw.1]⟩), Set.indicator_of_mem hw, sub_sub_cancel]
            · rw [Set.indicator_of_notMem (show a - w ∉ J from fun h ↦ hw ⟨by linarith [h.2],
                by linarith [h.1]⟩), Set.indicator_of_notMem hw]]
          exact lintegral_inv_sqrt_Ioo_le (sub_nonneg.mpr (min_le_left _ _)) (by linarith)
            (by linarith [min_le_right a (ρ + s), le_max_right (0 : ℝ) (ρ - s)])
    _ ≤ ENNReal.ofReal (16 * π / Real.sqrt a * s ^ ((3 : ℝ) / 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
        have hsr : s * Real.sqrt s = s ^ ((3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hs,
            Real.rpow_one]
        have hsq2 : Real.sqrt 2 ≤ 2 := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸
          Real.sqrt_le_sqrt (by norm_num)
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          show 4 * π * s / Real.sqrt a * (2 * (Real.sqrt 2 * Real.sqrt s)) =
            8 * Real.sqrt 2 * π / Real.sqrt a * (s * Real.sqrt s) by ring, hsr]
        gcongr; linarith

/-- The 3D Yukawa potential of a planar density `f` on `Metric.ball 0 a ⊂ ℝ²` at `X ∈ ℝ³`. -/
def yukawaPotential3D (a : ℝ) (f : E2 → ℝ) (X : E3) : ℝ :=
  ∫ y in Metric.ball (0 : E2) a, Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ * f y

theorem yukawaPotential3D_def (a : ℝ) (f : E2 → ℝ) (X : E3) : yukawaPotential3D a f X =
    ∫ y in Metric.ball (0 : E2) a, Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ * f y := by
  rw [yukawaPotential3D]

/-- Uniform 3D local mass bound for an edge-singular planar density on `Metric.ball 0 a`. -/
theorem localMass_edgeSingular_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {f : E2 → ℝ}
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) (X : E3) {s : ℝ}
    (hs : 0 < s) : ((volume.restrict (Metric.ball (0 : E2) a)).withDensity
      (fun y ↦ ENNReal.ofReal |f y|)).map embedPlane (Metric.ball X s) ≤
      ENNReal.ofReal (16 * π * C / Real.sqrt a * s ^ ((3 : ℝ) / 2)) := by
  have hpre : MeasurableSet (embedPlane ⁻¹' Metric.ball X s) :=
    embedPlane.continuous.measurable Metric.isOpen_ball.measurableSet
  rw [Measure.map_apply embedPlane.continuous.measurable Metric.isOpen_ball.measurableSet,
    withDensity_apply _ hpre, Measure.restrict_restrict hpre]
  calc _ ≤ ∫⁻ y in Metric.ball (0 : E2) a ∩ Metric.ball (projPlane X) s, ENNReal.ofReal |f y| :=
        lintegral_mono_set (show embedPlane ⁻¹' Metric.ball X s ∩ Metric.ball (0 : E2) a ⊆ _ from
          fun y ⟨h1, h2⟩ ↦ ⟨h2, by
            rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
            rw [mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at h1
            exact lt_of_le_of_lt (norm_projPlane_sub_le X y) h1⟩)
    _ ≤ ENNReal.ofReal C * ∫⁻ y in Metric.ball (0 : E2) a ∩ Metric.ball (projPlane X) s,
          ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' (Metric.isOpen_ball.inter Metric.isOpen_ball).measurableSet
          fun y hy ↦ ?_
        rw [← ENNReal.ofReal_mul hC, ← div_eq_mul_inv]; exact ENNReal.ofReal_le_ofReal (hf y hy.1)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (16 * π / Real.sqrt a * s ^ ((3 : ℝ) / 2)) := by
        gcongr; exact lintegral_inv_sqrt_sub_sq_ball_le ha (projPlane X) hs
    _ = _ := by rw [← ENNReal.ofReal_mul hC]; congr 1; ring

private lemma lintegral_edgeSingular_total_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {f : E2 → ℝ}
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) :
    ∫⁻ y in Metric.ball (0 : E2) a, ENNReal.ofReal |f y| ≤ ENNReal.ofReal (2 * π * a * C) := by
  calc _ ≤ ENNReal.ofReal C * ∫⁻ y in Metric.ball (0 : E2) a,
        ENNReal.ofReal (Real.sqrt (a ^ 2 - ‖y‖ ^ 2))⁻¹ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun y hy ↦ ?_
        rw [← ENNReal.ofReal_mul hC, ← div_eq_mul_inv]; exact ENNReal.ofReal_le_ofReal (hf y hy)
    _ = ENNReal.ofReal (2 * π * a * C) := by
        rw [lintegral_inv_sqrt_sub_sq_ball ha, ← ENNReal.ofReal_mul hC]; congr 1; ring

private lemma integrableOn_edgeSingular_abs {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {f : E2 → ℝ}
    (hf_meas : Measurable f)
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) :
    IntegrableOn (fun y ↦ |f y|) (Metric.ball (0 : E2) a) volume :=
  ⟨(continuous_abs.measurable.comp hf_meas).aestronglyMeasurable, by
    rw [HasFiniteIntegral, setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ ↦
      Real.eNorm_eq_ofReal (abs_nonneg _)]
    exact lt_of_le_of_lt (lintegral_edgeSingular_total_le ha hC hf) ENNReal.ofReal_lt_top⟩

private lemma nearfield_edgeSingular_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {f : E2 → ℝ}
    (hf_meas : Measurable f)
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) (X : E3) {δ : ℝ}
    (hδ : 0 < δ) : ∫⁻ y in Metric.ball (0 : E2) a ∩ embedPlane ⁻¹' Metric.ball X δ,
      (ENNReal.ofReal ‖X - embedPlane y‖)⁻¹ * ENNReal.ofReal |f y| ≤
      ENNReal.ofReal (48 * π * C / Real.sqrt a * Real.sqrt δ) := by
  let ν₂ := (volume.restrict (Metric.ball (0 : E2) a)).withDensity (fun y ↦ ENNReal.ofReal |f y|)
  let ν₃ := ν₂.map embedPlane
  have : IsFiniteMeasure ν₂ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_of_le_of_lt (lintegral_edgeSingular_total_le ha hC hf) ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure ν₃ := Measure.isFiniteMeasure_map ν₂ embedPlane
  have hm1 : Measurable (fun Y : E3 ↦ (ENNReal.ofReal ‖X - Y‖)⁻¹) := (ENNReal.measurable_ofReal.comp
      (continuous_norm.comp (continuous_const.sub continuous_id)).measurable).inv
  have hpre : MeasurableSet (embedPlane ⁻¹' Metric.ball X δ) :=
    embedPlane.continuous.measurable Metric.isOpen_ball.measurableSet
  rw [← show ∫⁻ Y in Metric.ball X δ, (ENNReal.ofReal ‖X - Y‖)⁻¹ ∂ν₃ =
      ∫⁻ y in Metric.ball (0 : E2) a ∩ embedPlane ⁻¹' Metric.ball X δ,
        (ENNReal.ofReal ‖X - embedPlane y‖)⁻¹ * ENNReal.ofReal |f y| by
    rw [setLIntegral_map Metric.isOpen_ball.measurableSet hm1 embedPlane.continuous.measurable]
    have hwd := setLIntegral_withDensity_eq_setLIntegral_mul (volume.restrict (Metric.ball 0 a))
      (f := fun y ↦ ENNReal.ofReal |f y|) (g := fun y ↦ (ENNReal.ofReal ‖X - embedPlane y‖)⁻¹)
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hf_meas))
      (hm1.comp embedPlane.continuous.measurable) hpre
    change (∫⁻ x in embedPlane ⁻¹' Metric.ball X δ, (ENNReal.ofReal ‖X - embedPlane x‖)⁻¹ ∂
      ((volume.restrict (Metric.ball (0 : E2) a)).withDensity fun y ↦ ENNReal.ofReal |f y|)) = _
    rw [hwd, Measure.restrict_restrict hpre, inter_comm]
    exact setLIntegral_congr_fun (Metric.isOpen_ball.measurableSet.inter hpre)
      fun _ _ ↦ mul_comm _ _]
  exact (setLIntegral_coulombKernel_ball_le_of_localMass ν₃ X hδ (by positivity)
    fun s hs ↦ localMass_edgeSingular_le ha hC hf X hs.1).trans_eq (by congr 1; ring)

private lemma norm_exp_div_mul_le {r m d c : ℝ} (hd : 0 < d) (hr : 0 ≤ r) (hdm : d ≤ m) :
    ‖Real.exp (-r) / m * c‖ ≤ d⁻¹ * |c| := by
  have hm : 0 < m := lt_of_lt_of_le hd hdm
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hm,
    div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
    (inv_anti₀ hd hdm) (inv_nonneg.mpr hm.le) zero_le_one).trans_eq (one_mul _)) (abs_nonneg _)

/-- Integrability of the 3D Yukawa integrand for an edge-singular planar density on `ℝ³`. -/
theorem integrableOn_yukawa3D_of_edgeSingular {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) {f : E2 → ℝ}
    (hf_meas : Measurable f)
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) (X : E3) :
    IntegrableOn (fun y ↦ Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ * f y)
      (Metric.ball (0 : E2) a) volume := by
  have hn : Measurable (fun y : E2 ↦ ‖X - embedPlane y‖) := by fun_prop
  refine ⟨((Real.continuous_exp.measurable.comp hn.neg).div hn |>.mul hf_meas).aestronglyMeasurable,
    ?_⟩
  rw [HasFiniteIntegral]; set B := Metric.ball (0 : E2) a
  have hnear : ∫⁻ y in B ∩ embedPlane ⁻¹' Metric.ball X 1,
      ‖Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ * f y‖ₑ < ⊤ := by
    refine lt_of_le_of_lt ((lintegral_mono fun y ↦ ?_).trans
      (nearfield_edgeSingular_le ha hC hf_meas hf X one_pos)) ENNReal.ofReal_lt_top
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
    by_cases h0 : ‖X - embedPlane y‖ = 0
    · simp [h0]
    · rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_nonneg _),
        ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]
      exact mul_le_mul_left ((mul_le_mul_left (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg (X - embedPlane y))))) _).trans_eq
        (one_mul _)) _
  have hfar : ∫⁻ y in B \ embedPlane ⁻¹' Metric.ball X 1,
      ‖Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ * f y‖ₑ < ⊤ := by
    refine lt_of_le_of_lt ((setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff
      (embedPlane.continuous.measurable Metric.isOpen_ball.measurableSet)) fun y hy ↦ ?_).trans
      (lintegral_mono_set sdiff_subset))
      (integrableOn_edgeSingular_abs ha hC hf_meas hf).hasFiniteIntegral
    have hnot := hy.2; rw [mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hnot
    rw [← ofReal_norm, Real.eNorm_eq_ofReal (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((norm_exp_div_mul_le one_pos (norm_nonneg _)
      (not_lt.mp hnot)).trans_eq (by simp))
  exact lt_of_le_of_lt ((lintegral_mono_set fun y hy ↦ (em (y ∈ embedPlane ⁻¹' Metric.ball X 1)).imp
    (⟨hy, ·⟩) (⟨hy, ·⟩)).trans (lintegral_union_le _ _ _)) (ENNReal.add_lt_top.mpr ⟨hnear, hfar⟩)

/-- Continuity on `ℝ³` of the 3D Yukawa potential of an edge-singular planar density. -/
theorem continuous_yukawaPotential3D_of_edgeSingular {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {f : E2 → ℝ} (hf_meas : Measurable f)
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) :
    Continuous (yukawaPotential3D a f) := by
  set B := Metric.ball (0 : E2) a; let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by positivity
  have htr_le : ∀ n X y, ‖Real.exp (-‖X - embedPlane y‖) / max ‖X - embedPlane y‖ (δ n) * f y‖ ≤
      (δ n)⁻¹ * |f y| := fun n X y ↦
    norm_exp_div_mul_le (hδ_pos n) (norm_nonneg _) (le_max_right _ _)
  let V : ℕ → E3 → ℝ := fun n X ↦
    ∫ y in B, Real.exp (-‖X - embedPlane y‖) / max ‖X - embedPlane y‖ (δ n) * f y
  have hmeas_tr : ∀ n X, AEStronglyMeasurable
      (fun y ↦ Real.exp (-‖X - embedPlane y‖) / max ‖X - embedPlane y‖ (δ n) * f y)
      (volume.restrict B) := fun n X ↦ by
    have hn : Measurable (fun y : E2 ↦ ‖X - embedPlane y‖) := by fun_prop
    exact (((Real.continuous_exp.measurable.comp hn.neg).div
      (hn.max measurable_const)).mul hf_meas).aestronglyMeasurable
  have hV_cont : ∀ n, Continuous (V n) := fun n ↦
    continuous_of_dominated (bound := fun y ↦ (δ n)⁻¹ * |f y|) (hmeas_tr n)
      (fun X ↦ ae_of_all _ fun y ↦ htr_le n X y)
      ((integrableOn_edgeSingular_abs ha hC hf_meas hf).const_mul (δ n)⁻¹) (ae_of_all _ fun y ↦ by
        have hc : Continuous (fun X : E3 ↦ ‖X - embedPlane y‖) :=
          continuous_norm.comp (continuous_id.sub continuous_const)
        exact ((Real.continuous_exp.comp hc.neg).div (hc.max continuous_const)
          fun X ↦ (lt_of_lt_of_le (hδ_pos n) (le_max_right _ _)).ne').mul continuous_const)
  refine (Metric.tendstoUniformly_iff (p := atTop).mpr fun ε hε ↦ ?_).continuous
    (Eventually.of_forall hV_cont).frequently
  let K : ℝ := 48 * π * C / Real.sqrt a
  have htend : Tendsto (fun n : ℕ ↦ K * Real.sqrt (δ n)) atTop (𝓝 0) := by
    have h0 : Tendsto δ atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0).const_mul K
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with n hn X
  rw [dist_eq_norm, yukawaPotential3D_def]; dsimp only [V]
  have hint1 := integrableOn_yukawa3D_of_edgeSingular ha hC hf_meas hf X
  have hint2 := Integrable.mono' ((integrableOn_edgeSingular_abs ha hC hf_meas hf).const_mul
    (δ n)⁻¹) (hmeas_tr n X) (ae_of_all _ fun y ↦ htr_le n X y)
  rw [← integral_sub hint1 hint2]; let S := B ∩ embedPlane ⁻¹' Metric.ball X (δ n)
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter
    (embedPlane.continuous.measurable Metric.isOpen_ball.measurableSet)
  have hbound_e : ∫⁻ y in B, ‖Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ * f y -
      Real.exp (-‖X - embedPlane y‖) / max ‖X - embedPlane y‖ (δ n) * f y‖ₑ ≤
      ENNReal.ofReal (K * Real.sqrt (δ n)) := by
    refine le_trans ?_ (nearfield_edgeSingular_le ha hC hf_meas hf X (hδ_pos n))
    rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← lintegral_indicator hS_meas]
    refine lintegral_mono fun y ↦ ?_; by_cases hyB : y ∈ B
    · by_cases hyS : y ∈ embedPlane ⁻¹' Metric.ball X (δ n)
      · rw [Set.indicator_of_mem hyB, Set.indicator_of_mem (show y ∈ S from ⟨hyB, hyS⟩),
          Real.eNorm_eq_ofReal_abs, ← sub_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
        by_cases h0 : ‖X - embedPlane y‖ = 0
        · rw [h0, ENNReal.ofReal_zero, ENNReal.inv_zero]
          exact mul_le_mul_left (le_top : ENNReal.ofReal _ ≤ ⊤) _
        · have hpos : 0 < ‖X - embedPlane y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          have hlt : ‖X - embedPlane y‖ < δ n := by
            simpa [mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hyS
          rw [max_eq_right hlt.le, ← ENNReal.ofReal_inv_of_pos hpos]; gcongr
          rw [abs_of_nonneg (sub_nonneg.mpr
            (div_le_div_of_nonneg_left (Real.exp_nonneg _) hpos hlt.le))]
          have h1 : Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ ≤ ‖X - embedPlane y‖⁻¹ := by
            rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (by positivity)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
          linarith [div_nonneg (Real.exp_nonneg (-‖X - embedPlane y‖)) (hδ_pos n).le]
      · rw [Set.indicator_of_mem hyB, Set.indicator_of_notMem (fun h : y ∈ S ↦ hyS h.2)]
        rw [mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hyS
        simp [max_eq_left (not_lt.mp hyS)]
    · rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem (fun h : y ∈ S ↦ hyB h.1)]
  refine lt_of_le_of_lt ?_ hn
  have hdm : AEStronglyMeasurable (fun y ↦ ‖Real.exp (-‖X - embedPlane y‖) / ‖X - embedPlane y‖ *
      f y - Real.exp (-‖X - embedPlane y‖) / max ‖X - embedPlane y‖ (δ n) * f y‖)
      (volume.restrict B) := (hint1.sub hint2).norm.aestronglyMeasurable
  calc ‖∫ y in B, _‖ ≤ ∫ y in B, ‖_‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ y in B, ‖_‖ₑ).toReal := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _) hdm]
        congr 1; exact setLIntegral_congr_fun Metric.isOpen_ball.measurableSet fun _ _ ↦
          ofReal_norm _
    _ ≤ K * Real.sqrt (δ n) := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound_e).trans_eq
        (ENNReal.toReal_ofReal (by positivity))

/-- Decay at infinity of the 3D Yukawa potential of an edge-singular planar density. -/
theorem tendsto_yukawaPotential3D_cocompact_of_edgeSingular {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {f : E2 → ℝ} (hf_meas : Measurable f)
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) :
    Tendsto (yukawaPotential3D a f) (cocompact E3) (𝓝 0) := by
  let M : ℝ := 2 * π * a * C
  have hsub : Tendsto (fun X : E3 ↦ ‖X‖ - a) (cocompact E3) atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_norm_cocompact_atTop.atTop_add (tendsto_const_nhds (x := -a))
  refine squeeze_zero_norm' ?_ (by simpa using (tendsto_inv_atTop_zero.comp hsub).mul_const M)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (a + 1)] with X hX
  rw [yukawaPotential3D_def]; have hpos : 0 < ‖X‖ - a := by linarith
  have hle := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (integrableOn_yukawa3D_of_edgeSingular ha hC hf_meas hf X).norm
    ((integrableOn_edgeSingular_abs ha hC hf_meas hf).const_mul (‖X‖ - a)⁻¹)
    Metric.isOpen_ball.measurableSet fun y hy ↦ by
      have hy_lt : ‖y‖ < a := by simpa [Metric.mem_ball] using hy
      have htri := norm_sub_norm_le X (embedPlane y); rw [embedPlane.norm_map] at htri
      exact norm_exp_div_mul_le hpos (norm_nonneg _) (by linarith))
  have hint_abs : ∫ y in Metric.ball (0 : E2) a, |f y| ≤ M := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp hf_meas).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (lintegral_edgeSingular_total_le ha hC hf)).trans_eq (ENNReal.toReal_ofReal (by positivity))
  exact hle.trans ((integral_const_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hpos.le)))

/-- Planar trace identity for the 3D Yukawa potential on `embedPlane x`. -/
theorem yukawaPotential3D_embedPlane (a : ℝ) (f : E2 → ℝ) (x : E2) :
    yukawaPotential3D a f (embedPlane x) =
      ∫ y in Metric.ball (0 : E2) a, Real.exp (-‖x - y‖) / ‖x - y‖ * f y := by
  simp only [yukawaPotential3D_def, norm_embedPlane_sub]

/-- Continuity on `ℝ²` of the planar Yukawa potential of an edge-singular density. -/
theorem continuous_yukawaPotential_planar_of_edgeSingular {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {f : E2 → ℝ} (hf_meas : Measurable f)
    (hf : ∀ y ∈ Metric.ball (0 : E2) a, |f y| ≤ C / Real.sqrt (a ^ 2 - ‖y‖ ^ 2)) :
    Continuous (fun x : E2 ↦ ∫ y in Metric.ball (0 : E2) a, Real.exp (-‖x - y‖) / ‖x - y‖ * f y) :=
  ((continuous_yukawaPotential3D_of_edgeSingular ha hC hf_meas hf).comp embedPlane.continuous).congr
    fun x ↦ yukawaPotential3D_embedPlane a f x

/-! ### Non-vacuity witnesses -/

/-- Infinite-energy witness: `Measure.dirac 0` has infinite 2D Coulomb energy. -/
theorem coulombEnergyENNReal_dirac_zero : coulombEnergyENNReal (Measure.dirac (0 : E2)) = ⊤ := by
  simp [coulombEnergyENNReal_def, coulombPotentialENNReal_def]

/-- Finite positive potential witness: the 2D Coulomb potential of `Measure.dirac 0` at `x ≠ 0`. -/
theorem coulombPotentialENNReal_dirac_ne {x : E2} (hx : x ≠ 0) :
    coulombPotentialENNReal (Measure.dirac (0 : E2)) x = ENNReal.ofReal ‖x‖⁻¹ := by
  simp [coulombPotentialENNReal_def, coulombKernelENNReal_of_ne hx]

end PaperLib.ExponentialPotential
