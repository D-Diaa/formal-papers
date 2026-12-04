module

public import PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanFourier
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Algebraic Decay and Weighted `L¹` Bounds for the Archimedean Fourier Transform

Using the codimension-1 wall-pairing cancellation identity from
`PaperLib.AlgebraicGeometry.Toric.HeightZeta.ArchimedeanFourier`, this module proves algebraic
decay, a uniform weighted `L¹` integrable dominator, and an inverse-square decay bound for
`toricArchimedeanFourier Φ b s (x + i y)` on vertical half-spaces.

## Main declarations

- `PaperLib.AlgebraicGeometry.Toric.exists_norm_toricArchimedeanFourier_le`: algebraic decay bound.
- `PaperLib.AlgebraicGeometry.Toric.exists_integrable_toricArchimedeanFourier_dom`: uniform weighted
  `L¹`
  integrable dominator on vertical half-spaces.
- `PaperLib.AlgebraicGeometry.Toric.exists_norm_toricArchimedeanFourier_le_inv_one_add_sum_sq`:
  uniform
  inverse-square decay bound.

All results are proved under standard Lean axioms.
-/

public section

namespace PaperLib.AlgebraicGeometry.Toric

open TauCeti.Toric MeasureTheory Complex Filter Topology
open scoped BigOperators Real

universe u v

variable {N : Type u} {V : Type v} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private lemma finite_maximalFanCone (Φ : Fan i) :
    Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} :=
  Finite.of_injective (fun σ ↦ (⟨σ.1, (Φ.isMaximalCone_iff.mp σ.2).1⟩ : Φ.cones))
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : Φ.cones ↦ x.1) h)

/-- Algebraic decay bound for `toricArchimedeanFourier`: wall-pairing cancellation gains an extra
factor of `C * (1 + ‖s‖) / (1 + ∑ j, |x j|)` over the trivial triangle inequality. -/
theorem exists_norm_toricArchimedeanFourier_le
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (x y : Fin m → ℝ),
      (∀ ρ : Φ.Ray, toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ ≠ 0) →
      ‖toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤
        (C * (1 + ‖s‖)) / (1 + ∑ j : Fin m, |x j|) *
          ∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
            ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
              ‖toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ.1‖⁻¹ := by
  classical
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalFanCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  let Mj : Fin m → ℝ := fun j ↦ ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
    ∑ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, |maxConeCoord Φ hreg σ.2 ρ (i (b j))|
  let K : ℝ := 1 + ∑ j : Fin m, Mj j
  have hMj_nn : ∀ j, 0 ≤ Mj j := fun j ↦ Finset.sum_nonneg fun σ _ ↦ by
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
    rw [finsum_eq_sum_of_fintype]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hK_ge_one : 1 ≤ K := by
    have : 0 ≤ ∑ j : Fin m, Mj j := Finset.sum_nonneg fun j _ ↦ hMj_nn j
    dsimp only [K]; linarith
  refine ⟨K, by linarith, fun s x y hzero ↦ ?_⟩
  let t : Fin m → ℂ := fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I
  let F : ℂ := toricArchimedeanFourier Φ b s t
  let P : ℝ := ∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
    ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ρ.1‖⁻¹
  have hP_nonneg : 0 ≤ P := by
    dsimp only [P]; rw [finsum_eq_sum_of_fintype]
    refine Finset.sum_nonneg fun σ _ ↦ ?_
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have htriv : ‖F‖ ≤ P := by
    dsimp only [F, P]
    rw [toricArchimedeanFourier_def, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, norm_prod]
    exact le_of_eq (Finset.prod_congr rfl fun _ _ ↦ norm_inv _)
  have hcoord : ∀ j : Fin m, |x j| * ‖F‖ ≤ ‖s‖ * Mj j * P := fun j ↦ by
    let ej : Fin m → ℝ := Pi.single j (1 : ℝ)
    have hwp := mul_toricArchimedeanFourier_eq_wall_pairing Φ hreg hcomp b s t ej hzero
    have hst : ∑ k : Fin m, t k * (ej k : ℂ) = t j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [ej, Pi.single_eq_of_ne hkj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [ej]
    have hsv : ∑ k : Fin m, ej k • i (b k) = i (b j) := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [ej, Pi.single_eq_of_ne hkj])
        (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [ej]
    rw [hst, hsv] at hwp
    have h2pi_norm : |x j| ≤ ‖2 * (Real.pi : ℂ) * Complex.I * t j‖ := by
      have hre : |x j| ≤ ‖t j‖ := by
        rw [show x j = (t j).re by simp [t]]; exact Complex.abs_re_le_norm (t j)
      have hnorm : ‖2 * (Real.pi : ℂ) * Complex.I * t j‖ = 2 * Real.pi * ‖t j‖ := by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos]
      rw [hnorm]; nlinarith [Real.pi_gt_three, norm_nonneg (t j)]
    refine (mul_le_mul_of_nonneg_right h2pi_norm (norm_nonneg F)).trans ?_
    rw [← norm_mul, show (2 * (Real.pi : ℂ) * Complex.I * t j) * F =
        (2 * (Real.pi : ℂ) * Complex.I * t j) * toricArchimedeanFourier Φ b s t from rfl,
      hwp, norm_mul, norm_neg, finsum_eq_sum_of_fintype, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (norm_nonneg s)
    calc
      _ ≤ ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
            Mj j * ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ν.1‖⁻¹ := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          let _ : Fintype {ν : Φ.Ray // ν.toCone.1 ≤ σ.1} := Fintype.ofFinite _
          rw [norm_mul, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, norm_prod,
            show ∏ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, ‖(toricRayShift Φ b s t ν.1)⁻¹‖ =
              ∏ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ν.1‖⁻¹ from
              Finset.prod_congr rfl fun _ _ ↦ norm_inv _]
          refine mul_le_mul_of_nonneg_right ?_
            (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
          rw [finsum_eq_sum_of_fintype]
          refine (norm_sum_le _ _).trans <|
            (le_of_eq ((Finset.sum_congr rfl fun _ _ ↦ Complex.norm_real _).trans
              (finsum_eq_sum_of_fintype _).symm)).trans <|
            Finset.single_le_sum
              (f := fun τ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} ↦
                ∑ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ τ.1}, |maxConeCoord Φ hreg τ.2 ρ (i (b j))|)
              (fun τ _ ↦ by
                let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ τ.1} := Fintype.ofFinite _
                rw [finsum_eq_sum_of_fintype]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ σ)
      _ = Mj j * P := by
          rw [← Finset.mul_sum, show P = ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
            ∏ᶠ ν : {ν : Φ.Ray // ν.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ν.1‖⁻¹ from
            finsum_eq_sum_of_fintype _]
  have hsum_bound : (∑ j : Fin m, |x j|) * ‖F‖ ≤ K * ‖s‖ * P := by
    rw [Finset.sum_mul]
    calc
      ∑ j : Fin m, |x j| * ‖F‖ ≤ ∑ j : Fin m, ‖s‖ * Mj j * P :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
      _ = (∑ j : Fin m, Mj j) * ‖s‖ * P := by
        rw [Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ K * ‖s‖ * P := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg s)) hP_nonneg
  have hdenom_pos : 0 < 1 + ∑ j : Fin m, |x j| := by
    have : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have htotal : (1 + ∑ j : Fin m, |x j|) * ‖F‖ ≤ K * (1 + ‖s‖) * P := by
    have h1 : ‖F‖ ≤ K * P := htriv.trans (by nlinarith)
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀' hdenom_pos]; linarith

private lemma integrable_one_add_abs_rpow_neg {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun u : ℝ ↦ (1 + |u|) ^ (-(1 + δ))) volume := by
  have hdom : Integrable (fun u : ℝ ↦ ((1 : ℝ) + ‖u‖ ^ 2) ^ (-(1 + δ) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 1 + δ) (by simp [hδ])
  have hcont : Continuous (fun u : ℝ ↦ (1 + |u|) ^ (-(1 + δ))) :=
    (continuous_const.add continuous_abs).rpow_const fun u ↦
      Or.inl (by change 1 + |u| ≠ 0; linarith [abs_nonneg u])
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpos : 0 < 1 + |u| := by positivity
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have hsq : 1 + ‖u‖ ^ 2 ≤ (1 + |u|) ^ 2 := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg u]
  calc
    (1 + |u|) ^ (-(1 + δ)) = ((1 + |u|) ^ (2 : ℝ)) ^ (-(1 + δ) / 2) := by
      rw [← Real.rpow_mul hpos.le]; congr 1; ring
    _ = ((1 + |u|) ^ (2 : ℕ)) ^ (-(1 + δ) / 2) := by rw [Real.rpow_two]
    _ ≤ (1 + ‖u‖ ^ 2) ^ (-(1 + δ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)

private noncomputable def maxConeRayEquiv {Φ : Fan i} (hreg : Φ.IsRegular)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ) :
    Fin m ≃ {ρ : Φ.Ray // ρ.toCone.1 ≤ σ} := by
  have hcard := isMaximalCone_card_rays hreg b hσ
  let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hcard
  exact (Fintype.equivFinOfCardEq hcard).symm

private lemma abs_det_rayRowMatrix_eq_one {Φ : Fan i} (hreg : Φ.IsRegular)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N) {σ : PointedCone ℝ V} (hσ : Φ.IsMaximalCone σ)
    (e : Fin m ≃ {ρ : Φ.Ray // ρ.toCone.1 ≤ σ}) :
    |(Matrix.of fun k j : Fin m ↦ rayCoordVec Φ b (e k).1 j).det| = 1 := by
  have hT : (Matrix.of fun k j : Fin m ↦ rayCoordVec Φ b (e k).1 j).transpose =
      Matrix.of fun j k : Fin m ↦ rayCoordVec Φ b (e k).1 j := by ext j k; rfl
  rw [← Matrix.det_transpose, hT]
  exact isMaximalCone_abs_det_eq_one hreg b hσ e

private noncomputable def matrixLinearEquivOfAbsDetOne {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hdet : |A.det| = 1) :
    (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) :=
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr fun h ↦ by
    rw [h, abs_zero] at hdet; norm_num at hdet
  LinearEquiv.ofLinearMap (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
    (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv A hunit, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul A hunit, Matrix.toLin'_one])

private lemma measurePreserving_matrixLinearEquivOfAbsDetOne {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hdet : |A.det| = 1) :
    MeasurePreserving (matrixLinearEquivOfAbsDetOne A hdet) volume volume := by
  let e := matrixLinearEquivOfAbsDetOne A hdet
  have hcont : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
  have hdet_e : |LinearMap.det e.toLinearMap| = 1 := by
    change |LinearMap.det (Matrix.toLin' A)| = 1; rw [LinearMap.det_toLin']; exact hdet
  have hdet_symm : |LinearMap.det (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := by
    have hmul : LinearMap.det e.toLinearMap *
        LinearMap.det (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = 1 := by
      rw [← LinearMap.det_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    have habs : |LinearMap.det e.toLinearMap| *
        |LinearMap.det (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    rw [hdet_e, one_mul] at habs; exact habs
  refine ⟨hcont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hcont.measurable hs,
    Measure.addHaar_preimage_linearEquiv volume e s, hdet_symm, ENNReal.ofReal_one, one_mul]

private lemma norm_inv_toricRayShift_le (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    {c₀ R_s : ℝ} (hc₀ : 0 < c₀) (hR : 0 ≤ R_s) {s : ℂ} (hsR : ‖s‖ ≤ R_s) (x y : Fin m → ℝ)
    (ρ : Φ.Ray)
    (hre : c₀ ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re) :
    ‖toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ‖⁻¹ ≤
      (1 + (1 + R_s) / c₀) * (1 + |∑ j : Fin m, x j * rayCoordVec Φ b ρ j|)⁻¹ := by
  let t : Fin m → ℂ := fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I
  have hLre : c₀ ≤ ‖toricRayShift Φ b s t ρ‖ := hre.trans (Complex.re_le_norm _)
  have hL_pos : 0 < ‖toricRayShift Φ b s t ρ‖ := lt_of_lt_of_le hc₀ hLre
  have hLim := toricRayShift_im_add_im_smul Φ b s x y ρ
  have hdot_le : |∑ j : Fin m, x j * rayCoordVec Φ b ρ j| ≤ ‖toricRayShift Φ b s t ρ‖ + R_s := by
    have h2 : 2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j =
        (toricRayShift Φ b s t ρ).im - s.im := by linarith
    have h1 : 2 * Real.pi * |∑ j : Fin m, x j * rayCoordVec Φ b ρ j| ≤
        ‖toricRayShift Φ b s t ρ‖ + R_s := by
      calc
        2 * Real.pi * |∑ j : Fin m, x j * rayCoordVec Φ b ρ j|
            = |2 * Real.pi * ∑ j : Fin m, x j * rayCoordVec Φ b ρ j| := by
              rw [abs_mul, abs_of_pos (mul_pos two_pos Real.pi_pos)]
        _ = |(toricRayShift Φ b s t ρ).im - s.im| := by rw [h2]
        _ ≤ |(toricRayShift Φ b s t ρ).im| + |s.im| := abs_sub _ _
        _ ≤ ‖toricRayShift Φ b s t ρ‖ + ‖s‖ :=
              add_le_add (Complex.abs_im_le_norm _) (Complex.abs_im_le_norm _)
        _ ≤ ‖toricRayShift Φ b s t ρ‖ + R_s := by linarith
    nlinarith [Real.pi_gt_three, abs_nonneg (∑ j : Fin m, x j * rayCoordVec Φ b ρ j)]
  have hA_le : 1 + |∑ j : Fin m, x j * rayCoordVec Φ b ρ j| ≤
      (1 + (1 + R_s) / c₀) * ‖toricRayShift Φ b s t ρ‖ := by
    have hcoef_nn : 0 ≤ (1 + R_s) / c₀ := div_nonneg (by linarith) hc₀.le
    have hle1 := mul_le_mul_of_nonneg_left hLre hcoef_nn
    rw [div_mul_cancel₀ _ hc₀.ne'] at hle1; linarith
  have hA_pos : 0 < 1 + |∑ j : Fin m, x j * rayCoordVec Φ b ρ j| := by positivity
  rw [inv_le_iff_one_le_mul₀' hL_pos]
  have hinv_mul := inv_mul_cancel₀ hA_pos.ne'
  nlinarith [inv_pos.mpr hA_pos]

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Finset ι} {g : ι → α → ℝ} (hg : ∀ a ∈ s, Integrable (g a) μ) :
    Integrable (fun x ↦ ∑ a ∈ s, g a x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero α ℝ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma sum_finprod_inv_norm_nonneg (Φ : Fan i) {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    (s : ℂ) (t : Fin m → ℂ) :
    0 ≤ ∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
      ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ρ.1‖⁻¹ := by
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalFanCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
  rw [finprod_eq_prod_of_fintype]
  exact Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)

/-- Weighted `L¹` integrable dominator for `toricArchimedeanFourier`: on any bounded region
`‖s‖ ≤ R_s` and half-space `Re(toricRayShift Φ b s (x + i y) ρ) ≥ c₀ > 0`, the weighted norm
`(1 + ∑ j, |x j|) ^ α * ‖toricArchimedeanFourier ...‖` for `α < 1` is bounded uniformly in
`s` and `y` by an integrable function `M : (Fin m → ℝ) → ℝ`. -/
theorem exists_integrable_toricArchimedeanFourier_dom
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (hm : 1 ≤ m) (b : Module.Basis (Fin m) ℤ N)
    {c₀ R_s α : ℝ} (hc₀ : 0 < c₀) (hR : 0 ≤ R_s) (hα1 : α < 1) :
    ∃ M : (Fin m → ℝ) → ℝ, Integrable M volume ∧ (∀ x, 0 ≤ M x) ∧
      ∀ (s : ℂ) (x y : Fin m → ℝ), ‖s‖ ≤ R_s →
        (∀ ρ : Φ.Ray,
          c₀ ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re) →
        (1 + ∑ j : Fin m, |x j|) ^ α *
          ‖toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤ M x := by
  classical
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalFanCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  let _ : Fintype Φ.Ray := Fintype.ofFinite Φ.Ray
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := exists_norm_toricArchimedeanFourier_le Φ hreg hcomp b
  let δ : ℝ := (1 - α) / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_pos : 0 < δ := div_pos (by linarith) hm_pos
  let K₁ : ℝ := 1 + (1 + R_s) / c₀
  let Vmax : ℝ := 1 + ∑ ρ : Φ.Ray, ∑ j : Fin m, |rayCoordVec Φ b ρ j|
  have hVmax_ge_one : 1 ≤ Vmax := by
    have : 0 ≤ ∑ ρ : Φ.Ray, ∑ j : Fin m, |rayCoordVec Φ b ρ j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [Vmax]; linarith
  have hVmax_pos : 0 < Vmax := by linarith
  let C : ℝ := C₀ * (1 + R_s) * K₁ ^ m * Vmax ^ (1 - α)
  have hC_pos : 0 < C := by dsimp only [C, K₁]; positivity
  let e : ∀ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
      Fin m ≃ {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := fun σ ↦ maxConeRayEquiv hreg b σ.2
  let M : (Fin m → ℝ) → ℝ := fun x ↦
    C * ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
      ∏ k : Fin m, (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ (-(1 + δ))
  refine ⟨M, ?_, fun _ ↦ mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _), ?_⟩
  · refine (integrable_finset_sum' fun σ _ ↦ ?_).const_mul C
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j ↦ rayCoordVec Φ b (e σ k).1 j
    have hdetA : |A.det| = 1 := abs_det_rayRowMatrix_eq_one hreg b σ.2 (e σ)
    have hmp := measurePreserving_matrixLinearEquivOfAbsDetOne A hdetA
    have hprod_int := MeasureTheory.Integrable.fintype_prod (μ := fun _ : Fin m ↦ volume)
      (fun _ ↦ integrable_one_add_abs_rpow_neg hδ_pos)
    refine (hmp.integrable_comp_of_integrable hprod_int).congr
      (Filter.Eventually.of_forall fun x ↦ Finset.prod_congr rfl fun k _ ↦ ?_)
    have heval : matrixLinearEquivOfAbsDetOne A hdetA x k =
        ∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j := by
      change (A.mulVec x) k = _; simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [heval]
  · intro s x y hsR hre
    let t : Fin m → ℂ := fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I
    have hzero : ∀ ρ : Φ.Ray, toricRayShift Φ b s t ρ ≠ 0 := fun ρ h0 ↦ by
      have := hre ρ; rw [h0, Complex.zero_re] at this; linarith
    have hX_pos : 0 < 1 + ∑ j : Fin m, |x j| := by
      have : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    have hweight_cone : ∀ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        (1 + ∑ j : Fin m, |x j|) ^ α / (1 + ∑ j : Fin m, |x j|) ≤ Vmax ^ (1 - α) *
          ∏ k : Fin m, (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ (-δ) := fun σ ↦ by
      have hAk : ∀ k : Fin m, (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ δ ≤
            (Vmax * (1 + ∑ j : Fin m, |x j|)) ^ δ := fun k ↦ by
        refine Real.rpow_le_rpow (by positivity) ?_ hδ_pos.le
        have hsum_le : |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j| ≤
            Vmax * ∑ j : Fin m, |x j| := by
          calc
            _ ≤ ∑ j : Fin m, |x j| * |rayCoordVec Φ b (e σ k).1 j| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans
                    (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
            _ ≤ ∑ j : Fin m, |x j| * Vmax := by
                  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                  have h1 := Finset.single_le_sum (f := fun j' ↦ |rayCoordVec Φ b (e σ k).1 j'|)
                    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
                  have h2 := Finset.single_le_sum
                    (f := fun ρ : Φ.Ray ↦ ∑ j' : Fin m, |rayCoordVec Φ b ρ j'|)
                    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
                    (Finset.mem_univ (e σ k).1)
                  dsimp only [Vmax]; linarith
            _ = Vmax * ∑ j : Fin m, |x j| := by rw [← Finset.sum_mul, mul_comm]
        nlinarith
      have hprod_le : ∏ k : Fin m, (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ δ ≤
          Vmax ^ (1 - α) * (1 + ∑ j : Fin m, |x j|) ^ (1 - α) := by
        calc
          _ ≤ ∏ _k : Fin m, (Vmax * (1 + ∑ j : Fin m, |x j|)) ^ δ :=
                Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (by positivity) _) fun k _ ↦ hAk k
          _ = (Vmax * (1 + ∑ j : Fin m, |x j|)) ^ (δ * (m : ℝ)) := by
                rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
                  ← Real.rpow_mul (by positivity)]
          _ = Vmax ^ (1 - α) * (1 + ∑ j : Fin m, |x j|) ^ (1 - α) := by
                dsimp only [δ]
                rw [div_mul_cancel₀ _ hm_pos.ne', Real.mul_rpow hVmax_pos.le hX_pos.le]
      have hprod_pos : 0 < ∏ k : Fin m,
          (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ δ :=
        Finset.prod_pos fun _ _ ↦ Real.rpow_pos_of_pos (by positivity) _
      have hprod_inv : (∏ k : Fin m,
            (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ (-δ)) =
          (∏ k : Fin m, (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ δ)⁻¹ := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ Real.rpow_neg (by positivity) δ
      have hdiv_eq : (1 + ∑ j : Fin m, |x j|) ^ α / (1 + ∑ j : Fin m, |x j|) =
          ((1 + ∑ j : Fin m, |x j|) ^ (1 - α))⁻¹ := by
        have h1 : (1 + ∑ j : Fin m, |x j|) ^ α / (1 + ∑ j : Fin m, |x j|) ^ (1 : ℝ) =
            (1 + ∑ j : Fin m, |x j|) ^ (α - 1) := (Real.rpow_sub hX_pos α 1).symm
        rw [Real.rpow_one] at h1; rw [h1, ← Real.rpow_neg hX_pos.le]; congr 1; ring
      rw [hdiv_eq, hprod_inv, inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hX_pos _)]
      have hinv_mul := inv_mul_cancel₀ hprod_pos.ne'
      nlinarith [inv_pos.mpr hprod_pos]
    have hP_nn := sum_finprod_inv_norm_nonneg Φ b s t
    rw [finsum_eq_sum_of_fintype] at hP_nn
    calc
      (1 + ∑ j : Fin m, |x j|) ^ α * ‖toricArchimedeanFourier Φ b s t‖
          ≤ (C₀ * (1 + ‖s‖)) * (((1 + ∑ j : Fin m, |x j|) ^ α / (1 + ∑ j : Fin m, |x j|)) *
              ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
                ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ρ.1‖⁻¹) := by
            have h1 := mul_le_mul_of_nonneg_left (hdecay s x y hzero) (Real.rpow_nonneg hX_pos.le α)
            rw [finsum_eq_sum_of_fintype] at h1; exact h1.trans (le_of_eq (by ring))
      _ ≤ (C₀ * (1 + R_s)) * ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
            ((1 + ∑ j : Fin m, |x j|) ^ α / (1 + ∑ j : Fin m, |x j|)) *
              ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ρ.1‖⁻¹ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le)
              (mul_nonneg (div_nonneg (Real.rpow_nonneg hX_pos.le _) hX_pos.le) hP_nn)
      _ ≤ M x := by
            dsimp only [M, C]
            rw [mul_assoc (C₀ * (1 + R_s)), mul_assoc (C₀ * (1 + R_s))]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
            have hprod_eq : (∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
                  ‖toricRayShift Φ b s t ρ.1‖⁻¹) =
                ∏ k : Fin m, ‖toricRayShift Φ b s t (e σ k).1‖⁻¹ := by
              rw [finprod_eq_prod_of_fintype]
              exact (Fintype.prod_equiv (e σ) _ _ fun _ ↦ rfl).symm
            rw [hprod_eq]
            have hprod_bound : (∏ k : Fin m, ‖toricRayShift Φ b s t (e σ k).1‖⁻¹) ≤ K₁ ^ m *
                ∏ k : Fin m, (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|)⁻¹ := by
              calc
                _ ≤ ∏ k : Fin m,
                      (K₁ * (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|)⁻¹) :=
                      Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
                        fun k _ ↦ norm_inv_toricRayShift_le Φ b hc₀ hR hsR x y (e σ k).1 (hre _)
                _ = K₁ ^ m * ∏ k : Fin m,
                      (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|)⁻¹ := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                        Fintype.card_fin]
            have hprod_combine : (∏ k : Fin m,
                  (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ (-δ)) *
                (∏ k : Fin m, (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|)⁻¹) =
                ∏ k : Fin m,
                  (1 + |∑ j : Fin m, x j * rayCoordVec Φ b (e σ k).1 j|) ^ (-(1 + δ)) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun _ _ ↦ by
                rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
            have hstep := mul_le_mul (hweight_cone σ) hprod_bound
              (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
              (mul_nonneg (Real.rpow_nonneg hVmax_pos.le _)
                (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (by positivity) _))
            rw [← hprod_combine]; linarith

private lemma one_add_sum_le_prod_one_add {m : ℕ} (a : Fin m → ℝ) (ha : ∀ k, 0 ≤ a k) :
    1 + ∑ k : Fin m, a k ≤ ∏ k : Fin m, (1 + a k) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have hih := ih (fun k ↦ a k.succ) (fun k ↦ ha k.succ)
    have hsum : 0 ≤ ∑ k : Fin n, a k.succ := Finset.sum_nonneg fun k _ ↦ ha k.succ
    nlinarith [ha 0]

/-- Pointwise inverse-square decay bound for `toricArchimedeanFourier` on bounded `‖s‖ ≤ R_s` and
half-space `Re(toricRayShift Φ b s (x + i y) ρ) ≥ c₀ > 0`. -/
theorem exists_norm_toricArchimedeanFourier_le_inv_one_add_sum_sq
    (Φ : Fan i) (hreg : Φ.IsRegular) (hcomp : Φ.IsComplete)
    {m : ℕ} (b : Module.Basis (Fin m) ℤ N)
    {c₀ R_s : ℝ} (hc₀ : 0 < c₀) (hR : 0 ≤ R_s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℂ) (x y : Fin m → ℝ), ‖s‖ ≤ R_s →
      (∀ ρ : Φ.Ray,
        c₀ ≤ (toricRayShift Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I) ρ).re) →
      ‖toricArchimedeanFourier Φ b s (fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I)‖ ≤
        C / (1 + ∑ j : Fin m, |x j|) ^ 2 := by
  classical
  have : Finite {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := finite_maximalFanCone Φ
  let _ : Fintype {σ : PointedCone ℝ V // Φ.IsMaximalCone σ} := Fintype.ofFinite _
  obtain ⟨C₀, hC₀_pos, hdecay⟩ := exists_norm_toricArchimedeanFourier_le Φ hreg hcomp b
  let K₁ : ℝ := 1 + (1 + R_s) / c₀
  have hcone_inv : ∀ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
      ∃ B : ℝ, 0 < B ∧ ∀ x : Fin m → ℝ,
        1 + ∑ j : Fin m, |x j| ≤ B * ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
          (1 + |∑ j : Fin m, x j * rayCoordVec Φ b ρ.1 j|) := fun σ ↦ by
    let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
    let e := maxConeRayEquiv hreg b σ.2
    let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun k j ↦ rayCoordVec Φ b (e k).1 j
    have hdetA : |A.det| = 1 := abs_det_rayRowMatrix_eq_one hreg b σ.2 e
    let eLin := matrixLinearEquivOfAbsDetOne A hdetA
    let B : ℝ := 1 + ∑ j : Fin m, ∑ k : Fin m, |A⁻¹ j k|
    have hB_ge_one : 1 ≤ B := by
      have : 0 ≤ ∑ j : Fin m, ∑ k : Fin m, |A⁻¹ j k| :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [B]; linarith
    refine ⟨B, by linarith, fun x ↦ ?_⟩
    have hx_eq : ∀ j : Fin m, x j = ∑ k : Fin m, A⁻¹ j k * (eLin x k) := fun j ↦ by
      have h2 := congrFun (eLin.symm_apply_apply x) j; rw [← h2]; rfl
    have heval : ∀ k : Fin m, eLin x k = ∑ j : Fin m, x j * rayCoordVec Φ b (e k).1 j := fun k ↦ by
      change (A.mulVec x) k = _; simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hsum_le : ∑ j : Fin m, |x j| ≤ B * ∑ k : Fin m, |eLin x k| := by
      calc
        ∑ j : Fin m, |x j| ≤ ∑ j : Fin m, ∑ k : Fin m, |A⁻¹ j k| * |eLin x k| :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [hx_eq j]; exact (Finset.abs_sum_le_sum_abs _ _).trans
                  (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _))
        _ = ∑ k : Fin m, (∑ j : Fin m, |A⁻¹ j k|) * |eLin x k| := by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
        _ ≤ B * ∑ k : Fin m, |eLin x k| := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
                Finset.single_le_sum (f := fun k' ↦ |A⁻¹ j k'|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
              dsimp only [B]; linarith
    rw [finprod_eq_prod_of_fintype,
      (Fintype.prod_equiv e (fun k ↦ 1 + |eLin x k|) _ fun k ↦ by rw [heval k]).symm]
    nlinarith [one_add_sum_le_prod_one_add (fun k ↦ |eLin x k|) (fun _ ↦ abs_nonneg _)]
  choose B hB_pos hB_le using hcone_inv
  let C : ℝ := C₀ * (1 + R_s) * K₁ ^ m * (1 + ∑ σ, B σ)
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ}, B σ :=
      Finset.sum_nonneg fun σ _ ↦ (hB_pos σ).le
    dsimp only [C, K₁]; positivity
  refine ⟨C, hC_pos, fun s x y hsR hre ↦ ?_⟩
  let t : Fin m → ℂ := fun j ↦ (x j : ℂ) + (y j : ℂ) * Complex.I
  have hzero : ∀ ρ : Φ.Ray, toricRayShift Φ b s t ρ ≠ 0 := fun ρ h0 ↦ by
    have := hre ρ; rw [h0, Complex.zero_re] at this; linarith
  have hX_pos : 0 < 1 + ∑ j : Fin m, |x j| := by
    have : 0 ≤ ∑ j : Fin m, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hsum_cone : (∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
        ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ρ.1‖⁻¹) ≤
      K₁ ^ m * (1 + ∑ σ, B σ) / (1 + ∑ j : Fin m, |x j|) := by
    rw [finsum_eq_sum_of_fintype]
    have hle_sum : (∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
          ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ρ.1‖⁻¹) ≤
        ∑ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
          K₁ ^ m * B σ / (1 + ∑ j : Fin m, |x j|) := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      let _ : Fintype {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} := Fintype.ofFinite _
      have hcard : Fintype.card {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1} = m := by
        rw [← Nat.card_eq_fintype_card]; exact isMaximalCone_card_rays hreg b σ.2
      rw [finprod_eq_prod_of_fintype]
      calc
        _ ≤ ∏ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
              (K₁ * (1 + |∑ j : Fin m, x j * rayCoordVec Φ b ρ.1 j|)⁻¹) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
              fun ρ _ ↦ norm_inv_toricRayShift_le Φ b hc₀ hR hsR x y ρ.1 (hre _)
        _ = K₁ ^ m * (∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
              (1 + |∑ j : Fin m, x j * rayCoordVec Φ b ρ.1 j|))⁻¹ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard,
              finprod_eq_prod_of_fintype, Finset.prod_inv_distrib]
        _ ≤ K₁ ^ m * (B σ / (1 + ∑ j : Fin m, |x j|)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [K₁]; positivity)
            have hP_pos : 0 < ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1},
                (1 + |∑ j : Fin m, x j * rayCoordVec Φ b ρ.1 j|) := by
              rw [finprod_eq_prod_of_fintype]; exact Finset.prod_pos fun _ _ ↦ by positivity
            rw [inv_le_iff_one_le_mul₀' hP_pos, mul_div_assoc', one_le_div hX_pos, mul_comm]
            exact hB_le σ x
        _ = K₁ ^ m * B σ / (1 + ∑ j : Fin m, |x j|) := by ring
    refine hle_sum.trans ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by dsimp only [K₁]; positivity)) hX_pos.le
  calc
    ‖toricArchimedeanFourier Φ b s t‖
        ≤ (C₀ * (1 + ‖s‖)) / (1 + ∑ j : Fin m, |x j|) *
            ∑ᶠ σ : {σ : PointedCone ℝ V // Φ.IsMaximalCone σ},
              ∏ᶠ ρ : {ρ : Φ.Ray // ρ.toCone.1 ≤ σ.1}, ‖toricRayShift Φ b s t ρ.1‖⁻¹ :=
          hdecay s x y hzero
    _ ≤ (C₀ * (1 + R_s)) / (1 + ∑ j : Fin m, |x j|) *
          (K₁ ^ m * (1 + ∑ σ, B σ) / (1 + ∑ j : Fin m, |x j|)) :=
          mul_le_mul
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by linarith) hC₀_pos.le) hX_pos.le)
            hsum_cone (sum_finprod_inv_norm_nonneg Φ b s t) (by positivity)
    _ = C / (1 + ∑ j : Fin m, |x j|) ^ 2 := by rw [div_mul_div_comm, ← sq]; dsimp only [C]; ring


end PaperLib.AlgebraicGeometry.Toric
