module

public import PaperLib.Analysis.CoronaCauchyBeltrami.DiskPolar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Wolff's $L^1$ Duality Estimate for the Koszul Form on the Unit Disc

This module establishes the Wirtinger/Laplacian calculus for holomorphic expressions, the
normalized circle probability measure $\mu_{\mathrm{C}}$, the Koszul $(0, 1)$-form `koszulG`, and
Wolff's $L^1(\partial\mathbb{D})$ duality bound `wolff_L1_bound` used in the pure-proof in Lean with
standard axioms of
Carleson's corona theorem (`PaperLib.Analysis.CoronaCauchyBeltrami.DiskCorona`).
-/

open Set Metric Filter MeasureTheory Real
open Complex.DiskPolar
open scoped ENNReal NNReal Topology Real

namespace Complex

namespace DiskWolff

/-! ### Section 1: Wirtinger derivatives and Laplacians of holomorphic expressions -/

private lemma hasFDerivAt_of_differentiableAt_complex {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) :
    HasFDerivAt f ((ContinuousLinearMap.mul ℂ ℂ (deriv f z)).restrictScalars ℝ) z := by
  have h := hf.hasDerivAt.hasFDerivAt
  refine (h.restrictScalars ℝ).congr_fderiv ?_
  ext v
  simp [mul_comm]

private lemma dx_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dx f z = deriv f z := by
  rw [dx_def, (hasFDerivAt_of_differentiableAt_complex hf).fderiv]; simp

private lemma dy_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dy f z = I * deriv f z := by
  rw [dy_def, (hasFDerivAt_of_differentiableAt_complex hf).fderiv]; simp [mul_comm]

private lemma dz_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dz f z = deriv f z := by
  rw [dz_def, dx_hol hf, dy_hol hf]
  linear_combination -(deriv f z / 2) * Complex.I_sq

public lemma dzbar_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dzbar f z = 0 := by
  rw [dzbar_def, dx_hol hf, dy_hol hf]
  linear_combination (deriv f z / 2) * Complex.I_sq

private lemma hasFDerivAt_conj_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    HasFDerivAt (fun w ↦ starRingEnd ℂ (f w))
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((ContinuousLinearMap.mul ℂ ℂ (deriv f z)).restrictScalars ℝ)) z :=
  Complex.conjCLE.hasFDerivAt.comp z (hasFDerivAt_of_differentiableAt_complex hf)

private lemma dx_conj_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dx (fun w ↦ starRingEnd ℂ (f w)) z = starRingEnd ℂ (deriv f z) := by
  rw [dx_def, (hasFDerivAt_conj_hol hf).fderiv]; simp

private lemma dy_conj_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dy (fun w ↦ starRingEnd ℂ (f w)) z = -I * starRingEnd ℂ (deriv f z) := by
  rw [dy_def, (hasFDerivAt_conj_hol hf).fderiv]; simp [mul_comm]

private lemma dz_conj_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dz (fun w ↦ starRingEnd ℂ (f w)) z = 0 := by
  rw [dz_def, dx_conj_hol hf, dy_conj_hol hf]
  linear_combination (starRingEnd ℂ (deriv f z) / 2) * Complex.I_sq

private lemma dzbar_conj_hol {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dzbar (fun w ↦ starRingEnd ℂ (f w)) z = starRingEnd ℂ (deriv f z) := by
  rw [dzbar_def, dx_conj_hol hf, dy_conj_hol hf]
  linear_combination -(starRingEnd ℂ (deriv f z) / 2) * Complex.I_sq

private lemma dx_mul {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dx (fun w ↦ u w * v w) z = dx u z * v z + u z * dx v z := by
  rw [dx_def, (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv]; simp [dx_def]; ring

private lemma dy_mul {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dy (fun w ↦ u w * v w) z = dy u z * v z + u z * dy v z := by
  rw [dy_def, (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv]; simp [dy_def]; ring

private lemma dz_mul {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dz (fun w ↦ u w * v w) z = dz u z * v z + u z * dz v z := by
  rw [dz_def, dx_mul hu hv, dy_mul hu hv, dz_def, dz_def]; ring

public lemma dzbar_mul {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dzbar (fun w ↦ u w * v w) z = dzbar u z * v z + u z * dzbar v z := by
  rw [dzbar_def, dx_mul hu hv, dy_mul hu hv, dzbar_def, dzbar_def]; ring

private lemma dx_add {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dx (fun w ↦ u w + v w) z = dx u z + dx v z := by
  rw [dx_def, (hu.hasFDerivAt.fun_add hv.hasFDerivAt).fderiv]; simp [dx_def]

private lemma dy_add {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dy (fun w ↦ u w + v w) z = dy u z + dy v z := by
  rw [dy_def, (hu.hasFDerivAt.fun_add hv.hasFDerivAt).fderiv]; simp [dy_def]

private lemma dz_add {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dz (fun w ↦ u w + v w) z = dz u z + dz v z := by
  rw [dz_def, dx_add hu hv, dy_add hu hv, dz_def, dz_def]; ring

private lemma dzbar_add {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dzbar (fun w ↦ u w + v w) z = dzbar u z + dzbar v z := by
  rw [dzbar_def, dx_add hu hv, dy_add hu hv, dzbar_def, dzbar_def]; ring

private lemma dz_sub {u v : ℂ → ℂ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dz (fun w ↦ u w - v w) z = dz u z - dz v z := by
  have : (fun w ↦ u w - v w) = fun w ↦ u w + (-1 : ℂ) * v w := by funext w; ring
  have hneg : DifferentiableAt ℝ (fun w ↦ (-1 : ℂ) * v w) z :=
    (differentiableAt_const (-1 : ℂ)).fun_mul hv
  rw [this, dz_add hu hneg, dz_mul (differentiableAt_const (-1 : ℂ)) hv]
  simp [dz_def, dx_def, dy_def]; ring

private lemma dz_sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ} {z : ℂ}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) z) :
    dz (fun w ↦ ∑ i ∈ s, u i w) z = ∑ i ∈ s, dz (u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dz_def, dx_def, dy_def]
  | @insert a t ha ih =>
    have h1 : (fun w ↦ ∑ i ∈ insert a t, u i w) = fun w ↦ u a w + ∑ i ∈ t, u i w := by
      funext w; exact Finset.sum_insert ha
    have hdt : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ t, u i w) z :=
      DifferentiableAt.fun_sum fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    rw [h1, dz_add (hu a (Finset.mem_insert_self a t)) hdt,
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma dzbar_sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ} {z : ℂ}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) z) :
    dzbar (fun w ↦ ∑ i ∈ s, u i w) z = ∑ i ∈ s, dzbar (u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dzbar_def, dx_def, dy_def]
  | @insert a t ha ih =>
    have h1 : (fun w ↦ ∑ i ∈ insert a t, u i w) = fun w ↦ u a w + ∑ i ∈ t, u i w := by
      funext w; exact Finset.sum_insert ha
    have hdt : DifferentiableAt ℝ (fun w ↦ ∑ i ∈ t, u i w) z :=
      DifferentiableAt.fun_sum fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    rw [h1, dzbar_add (hu a (Finset.mem_insert_self a t)) hdt,
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma dz_inv {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) (hz : v z ≠ 0) :
    dz (fun w ↦ (v w)⁻¹) z = -dz v z / (v z) ^ 2 := by
  have h1 : (fun w ↦ v w * (v w)⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hv.continuousAt.eventually_ne hz] with w hw; exact mul_inv_cancel₀ hw
  have hdz1 : dz (fun w ↦ v w * (v w)⁻¹) z = 0 := by
    rw [dz_def, dx_def, dy_def, h1.fderiv_eq]; simp
  rw [dz_mul hv (hv.fun_inv hz)] at hdz1
  have h2 : v z * dz (fun w ↦ (v w)⁻¹) z = -(dz v z * (v z)⁻¹) :=
    eq_neg_of_add_eq_zero_right hdz1
  calc dz (fun w ↦ (v w)⁻¹) z = (v z)⁻¹ * (v z * dz (fun w ↦ (v w)⁻¹) z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = (v z)⁻¹ * -(dz v z * (v z)⁻¹) := by rw [h2]
    _ = -dz v z / (v z) ^ 2 := by field_simp [hz]

private lemma dzbar_inv {v : ℂ → ℂ} {z : ℂ} (hv : DifferentiableAt ℝ v z) (hz : v z ≠ 0) :
    dzbar (fun w ↦ (v w)⁻¹) z = -dzbar v z / (v z) ^ 2 := by
  have h1 : (fun w ↦ v w * (v w)⁻¹) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hv.continuousAt.eventually_ne hz] with w hw; exact mul_inv_cancel₀ hw
  have hdz1 : dzbar (fun w ↦ v w * (v w)⁻¹) z = 0 := by
    rw [dzbar_def, dx_def, dy_def, h1.fderiv_eq]; simp
  rw [dzbar_mul hv (hv.fun_inv hz)] at hdz1
  have h2 : v z * dzbar (fun w ↦ (v w)⁻¹) z = -(dzbar v z * (v z)⁻¹) :=
    eq_neg_of_add_eq_zero_right hdz1
  calc dzbar (fun w ↦ (v w)⁻¹) z = (v z)⁻¹ * (v z * dzbar (fun w ↦ (v w)⁻¹) z) := by
        rw [← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    _ = (v z)⁻¹ * -(dzbar v z * (v z)⁻¹) := by rw [h2]
    _ = -dzbar v z / (v z) ^ 2 := by field_simp [hz]

public lemma contDiffOn_real_of_hol {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : ContDiffOn ℝ 2 f s :=
  (hf.contDiffOn (n := (2 : ℕ)) hs).restrict_scalars ℝ

private lemma contDiffOn_real_norm_sq_hol {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) : ContDiffOn ℝ 2 (fun z ↦ ‖f z‖ ^ 2) s := by
  have h : (fun z ↦ ‖f z‖ ^ 2) = fun z ↦ (f z * starRingEnd ℂ (f z)).re := by
    funext z; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [h]
  exact Complex.reCLM.contDiff.comp_contDiffOn
    ((contDiffOn_real_of_hol hs hf).mul
      (Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_real_of_hol hs hf)))

private lemma norm_sq_hol_derivs {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {z : ℂ} (hz : z ∈ s) :
    dx (fun w ↦ ‖f w‖ ^ 2) z = 2 * (starRingEnd ℂ (f z) * deriv f z).re ∧
    dy (fun w ↦ ‖f w‖ ^ 2) z = -2 * (starRingEnd ℂ (f z) * deriv f z).im ∧
    lap (fun w ↦ ‖f w‖ ^ 2) z = 4 * ‖deriv f z‖ ^ 2 := by
  have h1 : ∀ w ∈ s, DifferentiableAt ℂ f w := fun w hw ↦ hf.differentiableAt (hs.mem_nhds hw)
  have h2 : ∀ w ∈ s, DifferentiableAt ℂ (deriv f) w := fun w hw ↦
    (hf.deriv hs).differentiableAt (hs.mem_nhds hw)
  have h_eq : (fun w ↦ ‖f w‖ ^ 2) = fun w ↦ (f w * starRingEnd ℂ (f w)).re := by
    funext w; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hdx_on : ∀ w ∈ s, dx (fun ζ ↦ ‖f ζ‖ ^ 2) w =
      2 * (starRingEnd ℂ (f w) * deriv f w).re := fun w hw ↦ by
    have hfw := h1 w hw
    have hd : HasFDerivAt (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ))
        (fderiv ℝ (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ)) w) w :=
      ((hfw.restrictScalars ℝ).fun_mul (hasFDerivAt_conj_hol hfw).differentiableAt).hasFDerivAt
    have hre : HasFDerivAt (fun ζ ↦ ‖f ζ‖ ^ 2)
        (Complex.reCLM.comp (fderiv ℝ (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ)) w)) w := by
      rw [h_eq]; exact Complex.reCLM.hasFDerivAt.comp w hd
    rw [dx_def, hre.fderiv, ContinuousLinearMap.comp_apply]
    change (dx (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ)) w).re = _
    rw [dx_mul (hfw.restrictScalars ℝ) (hasFDerivAt_conj_hol hfw).differentiableAt,
      dx_hol hfw, dx_conj_hol hfw, Complex.add_re]
    have hc : (f w * starRingEnd ℂ (deriv f w)).re = (starRingEnd ℂ (f w) * deriv f w).re := by
      rw [← Complex.conj_re (f w * starRingEnd ℂ (deriv f w))]; simp [mul_comm]
    rw [hc, mul_comm (deriv f w)]; ring
  have hdy_on : ∀ w ∈ s, dy (fun ζ ↦ ‖f ζ‖ ^ 2) w =
      -2 * (starRingEnd ℂ (f w) * deriv f w).im := fun w hw ↦ by
    have hfw := h1 w hw
    have hd : HasFDerivAt (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ))
        (fderiv ℝ (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ)) w) w :=
      ((hfw.restrictScalars ℝ).fun_mul (hasFDerivAt_conj_hol hfw).differentiableAt).hasFDerivAt
    have hre : HasFDerivAt (fun ζ ↦ ‖f ζ‖ ^ 2)
        (Complex.reCLM.comp (fderiv ℝ (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ)) w)) w := by
      rw [h_eq]; exact Complex.reCLM.hasFDerivAt.comp w hd
    rw [dy_def, hre.fderiv, ContinuousLinearMap.comp_apply]
    change (dy (fun ζ ↦ f ζ * starRingEnd ℂ (f ζ)) w).re = _
    rw [dy_mul (hfw.restrictScalars ℝ) (hasFDerivAt_conj_hol hfw).differentiableAt,
      dy_hol hfw, dy_conj_hol hfw, Complex.add_re]
    have hc1 : (I * deriv f w * starRingEnd ℂ (f w)).re =
        -(starRingEnd ℂ (f w) * deriv f w).im := by
      rw [mul_assoc, mul_comm (deriv f w), Complex.mul_re]; simp
    have hc2 : (f w * (-I * starRingEnd ℂ (deriv f w))).re =
        -(starRingEnd ℂ (f w) * deriv f w).im := by
      rw [← Complex.conj_re (f w * (-I * starRingEnd ℂ (deriv f w)))]
      simp only [map_mul, map_neg, Complex.conj_I, RingHomCompTriple.comp_apply,
        RingHom.id_apply, neg_neg, mul_left_comm, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub]
    rw [hc1, hc2]; ring
  refine ⟨hdx_on z hz, hdy_on z hz, ?_⟩
  let g : ℂ → ℂ := fun w ↦ starRingEnd ℂ (f w) * deriv f w
  have hg_diff : DifferentiableAt ℝ g z :=
    (hasFDerivAt_conj_hol (h1 z hz)).differentiableAt.fun_mul ((h2 z hz).restrictScalars ℝ)
  have hdx2 : dx (dx (fun w ↦ ‖f w‖ ^ 2)) z = 2 * (dx g z).re := by
    have hev : dx (fun w ↦ ‖f w‖ ^ 2) =ᶠ[𝓝 z] fun w ↦ 2 * (g w).re :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, hdx_on⟩
    rw [dx_def, hev.fderiv_eq]
    have hd : HasFDerivAt (fun w ↦ 2 * (g w).re)
        ((2 : ℝ) • (Complex.reCLM.comp (fderiv ℝ g z))) z :=
      (Complex.reCLM.hasFDerivAt.comp z hg_diff.hasFDerivAt).const_smul (2 : ℝ)
    rw [hd.fderiv]; simp [dx_def]
  have hdy2 : dy (dy (fun w ↦ ‖f w‖ ^ 2)) z = -2 * (dy g z).im := by
    have hev : dy (fun w ↦ ‖f w‖ ^ 2) =ᶠ[𝓝 z] fun w ↦ -2 * (g w).im :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, hdy_on⟩
    rw [dy_def, hev.fderiv_eq]
    have hd : HasFDerivAt (fun w ↦ -2 * (g w).im)
        ((-2 : ℝ) • (Complex.imCLM.comp (fderiv ℝ g z))) z :=
      (Complex.imCLM.hasFDerivAt.comp z hg_diff.hasFDerivAt).const_smul (-2 : ℝ)
    rw [hd.fderiv]; simp [dy_def]
  have hdxg : dx g z = starRingEnd ℂ (deriv f z) * deriv f z +
      starRingEnd ℂ (f z) * deriv (deriv f) z := by
    rw [dx_mul (hasFDerivAt_conj_hol (h1 z hz)).differentiableAt ((h2 z hz).restrictScalars ℝ),
      dx_conj_hol (h1 z hz), dx_hol (h2 z hz)]
  have hdyg : dy g z = -I * starRingEnd ℂ (deriv f z) * deriv f z +
      starRingEnd ℂ (f z) * (I * deriv (deriv f) z) := by
    rw [dy_mul (hasFDerivAt_conj_hol (h1 z hz)).differentiableAt ((h2 z hz).restrictScalars ℝ),
      dy_conj_hol (h1 z hz), dy_hol (h2 z hz)]
  have hnorm : (starRingEnd ℂ (deriv f z) * deriv f z).re = ‖deriv f z‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [lap_def, hdx2, hdy2, hdxg, hdyg, Complex.add_re, Complex.add_im, hnorm]
  have him1 : (-I * starRingEnd ℂ (deriv f z) * deriv f z).im = -‖deriv f z‖ ^ 2 := by
    rw [mul_assoc, mul_comm (starRingEnd ℂ (deriv f z)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.mul_im]
    simp only [Complex.neg_re, Complex.I_re, neg_zero, zero_mul, Complex.neg_im, Complex.I_im,
      neg_mul, one_mul, zero_add, neg_inj]
    exact Complex.ofReal_re _
  have him2 : (starRingEnd ℂ (f z) * (I * deriv (deriv f) z)).im =
      (starRingEnd ℂ (f z) * deriv (deriv f) z).re := by
    rw [← mul_assoc, mul_comm (starRingEnd ℂ (f z)) I, mul_assoc, Complex.mul_im]; simp
  rw [him1, him2]; ring

private lemma dx_real_mul {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dx (fun w ↦ u w * v w) z = dx u z * v z + u z * dx v z := by
  rw [dx_def, (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv]; simp [dx_def]; ring

private lemma dy_real_mul {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z)
    (hv : DifferentiableAt ℝ v z) :
    dy (fun w ↦ u w * v w) z = dy u z * v z + u z * dy v z := by
  rw [dy_def, (hu.hasFDerivAt.fun_mul hv.hasFDerivAt).fderiv]; simp [dy_def]; ring

private lemma lap_real_mul {u v : ℂ → ℝ} {s : Set ℂ} (hs : IsOpen s)
    (hu : ContDiffOn ℝ 2 u s) (hv : ContDiffOn ℝ 2 v s) {z : ℂ} (hz : z ∈ s) :
    lap (fun w ↦ u w * v w) z =
      lap u z * v z + 2 * (dx u z * dx v z + dy u z * dy v z) + u z * lap v z := by
  have hdu : ∀ w ∈ s, DifferentiableAt ℝ u w := fun w hw ↦
    (hu.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hw)
  have hdv : ∀ w ∈ s, DifferentiableAt ℝ v w := fun w hw ↦
    (hv.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hw)
  have hd_dir : ∀ {g : ℂ → ℝ} (hg : ContDiffOn ℝ 2 g s) (e : ℂ),
      DifferentiableAt ℝ (fun w ↦ fderiv ℝ g w e) z := fun hg e ↦ by
    have h1 := (hg.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := (1 : ℕ)) (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp _ h1).differentiableAt
      (by norm_num)
  have hev_x : dx (fun w ↦ u w * v w) =ᶠ[𝓝 z] fun w ↦ dx u w * v w + u w * dx v w :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, fun w hw ↦
      dx_real_mul (hdu w hw) (hdv w hw)⟩
  have hev_y : dy (fun w ↦ u w * v w) =ᶠ[𝓝 z] fun w ↦ dy u w * v w + u w * dy v w :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, fun w hw ↦
      dy_real_mul (hdu w hw) (hdv w hw)⟩
  have hdx2 : dx (dx (fun w ↦ u w * v w)) z =
      dx (dx u) z * v z + 2 * (dx u z * dx v z) + u z * dx (dx v) z := by
    rw [dx_def, hev_x.fderiv_eq]
    have hdxu : DifferentiableAt ℝ (dx u) z := hd_dir hu 1
    have hdxv : DifferentiableAt ℝ (dx v) z := hd_dir hv 1
    have h1 := (hdxu.hasFDerivAt.fun_mul (hdv z hz).hasFDerivAt).fun_add
      ((hdu z hz).hasFDerivAt.fun_mul hdxv.hasFDerivAt)
    rw [h1.fderiv]
    simp only [dx_def, add_apply, smul_apply, smul_eq_mul]; ring
  have hdy2 : dy (dy (fun w ↦ u w * v w)) z =
      dy (dy u) z * v z + 2 * (dy u z * dy v z) + u z * dy (dy v) z := by
    rw [dy_def, hev_y.fderiv_eq]
    have hdyu : DifferentiableAt ℝ (dy u) z := hd_dir hu I
    have hdyv : DifferentiableAt ℝ (dy v) z := hd_dir hv I
    have h1 := (hdyu.hasFDerivAt.fun_mul (hdv z hz).hasFDerivAt).fun_add
      ((hdu z hz).hasFDerivAt.fun_mul hdyv.hasFDerivAt)
    rw [h1.fderiv]
    simp only [dy_def, add_apply, smul_apply, smul_eq_mul]; ring
  rw [lap_def, hdx2, hdy2, lap_def, lap_def]; ring

private lemma sqrt_hol_derivs {F : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hF : DifferentiableOn ℂ F s) {ε : ℝ} (hε : 0 < ε) :
    let Rε : ℂ → ℝ := fun z ↦ Real.sqrt (‖F z‖ ^ 2 + ε ^ 2)
    ContDiffOn ℝ 2 Rε s ∧
    ∀ z ∈ s,
      (dx Rε z) ^ 2 + (dy Rε z) ^ 2 ≤ ‖deriv F z‖ ^ 2 ∧
      ‖deriv F z‖ ^ 2 / Rε z ≤ lap Rε z := by
  intro Rε
  let q : ℂ → ℝ := fun z ↦ ‖F z‖ ^ 2 + ε ^ 2
  have hq_pos : ∀ z, 0 < q z := fun z ↦ by positivity
  have hq_c2 : ContDiffOn ℝ 2 q s :=
    (contDiffOn_real_norm_sq_hol hs hF).add contDiffOn_const
  have hR_c2 : ContDiffOn ℝ 2 Rε s := fun z hz ↦
    ((Real.contDiffAt_sqrt (hq_pos z).ne').comp z
      (hq_c2.contDiffAt (hs.mem_nhds hz))).contDiffWithinAt
  refine ⟨hR_c2, fun z hz ↦ ?_⟩
  have hq_dx : ∀ w ∈ s, dx q w = dx (fun ζ ↦ ‖F ζ‖ ^ 2) w := fun w hw ↦ by
    have h1 := ((contDiffOn_real_norm_sq_hol hs hF).differentiableOn
      (by norm_num)).differentiableAt (hs.mem_nhds hw)
    rw [dx_def, show q = fun ζ ↦ ‖F ζ‖ ^ 2 + ε ^ 2 from rfl,
      (h1.hasFDerivAt.fun_add (hasFDerivAt_const (ε ^ 2) w)).fderiv]
    simp [dx_def]
  have hq_dy : ∀ w ∈ s, dy q w = dy (fun ζ ↦ ‖F ζ‖ ^ 2) w := fun w hw ↦ by
    have h1 := ((contDiffOn_real_norm_sq_hol hs hF).differentiableOn
      (by norm_num)).differentiableAt (hs.mem_nhds hw)
    rw [dy_def, show q = fun ζ ↦ ‖F ζ‖ ^ 2 + ε ^ 2 from rfl,
      (h1.hasFDerivAt.fun_add (hasFDerivAt_const (ε ^ 2) w)).fderiv]
    simp [dy_def]
  have hq_lap : lap q z = 4 * ‖deriv F z‖ ^ 2 := by
    have h1 : dx q =ᶠ[𝓝 z] dx (fun ζ ↦ ‖F ζ‖ ^ 2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, hq_dx⟩
    have h2 : dy q =ᶠ[𝓝 z] dy (fun ζ ↦ ‖F ζ‖ ^ 2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, hq_dy⟩
    rw [lap_def, dx_def, dy_def, h1.fderiv_eq, h2.fderiv_eq]
    exact (norm_sq_hol_derivs hs hF hz).2.2
  have hR_deriv : ∀ w ∈ s, HasFDerivAt Rε ((2 * Rε w)⁻¹ • fderiv ℝ q w) w := fun w hw ↦ by
    have hdq := (hq_c2.differentiableOn (by norm_num)).differentiableAt (hs.mem_nhds hw)
    have hsq := (Real.hasDerivAt_sqrt (hq_pos w).ne').hasFDerivAt.comp w hdq.hasFDerivAt
    refine hsq.congr_fderiv ?_
    ext v; simp [Rε, q, smul_eq_mul, div_eq_inv_mul]; ring
  have hR_dx : ∀ w ∈ s, dx Rε w = (2 * Rε w)⁻¹ * dx q w := fun w hw ↦ by
    rw [dx_def, (hR_deriv w hw).fderiv]; simp [dx_def]
  have hR_dy : ∀ w ∈ s, dy Rε w = (2 * Rε w)⁻¹ * dy q w := fun w hw ↦ by
    rw [dy_def, (hR_deriv w hw).fderiv]; simp [dy_def]
  have hgrad_q : (dx q z) ^ 2 + (dy q z) ^ 2 = 4 * ‖F z‖ ^ 2 * ‖deriv F z‖ ^ 2 := by
    have ⟨h1, h2, _⟩ := norm_sq_hol_derivs hs hF hz
    rw [hq_dx z hz, hq_dy z hz, h1, h2]
    have hnsq := Complex.normSq_apply (starRingEnd ℂ (F z) * deriv F z)
    rw [Complex.normSq_eq_norm_sq, norm_mul, RCLike.norm_conj] at hnsq
    nlinarith
  have hRpos : 0 < Rε z := Real.sqrt_pos.mpr (hq_pos z)
  have hRsq : (Rε z) ^ 2 = ‖F z‖ ^ 2 + ε ^ 2 := Real.sq_sqrt (hq_pos z).le
  constructor
  · rw [hR_dx z hz, hR_dy z hz]
    have h1 : ((2 * Rε z)⁻¹ * dx q z) ^ 2 + ((2 * Rε z)⁻¹ * dy q z) ^ 2 =
        (4 * (Rε z) ^ 2)⁻¹ * ((dx q z) ^ 2 + (dy q z) ^ 2) := by ring
    rw [h1, hgrad_q]
    have h4 : 0 < 4 * (Rε z) ^ 2 := by positivity
    rw [inv_mul_le_iff₀ h4]
    nlinarith [sq_nonneg ‖deriv F z‖, sq_nonneg ε]
  · have hdq_x : DifferentiableAt ℝ (dx q) z := by
      have h1 := (hq_c2.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := (1 : ℕ)) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.contDiffAt.comp _ h1).differentiableAt
        (by norm_num)
    have hdq_y : DifferentiableAt ℝ (dy q) z := by
      have h1 := (hq_c2.contDiffAt (hs.mem_nhds hz)).fderiv_right (m := (1 : ℕ)) (by norm_num)
      exact ((ContinuousLinearMap.apply ℝ ℝ (I : ℂ)).contDiff.contDiffAt.comp _ h1).differentiableAt
        (by norm_num)
    have hinv_diff : HasFDerivAt (fun w ↦ (2 * Rε w)⁻¹)
        ((-(2 * (Rε z) ^ 2)⁻¹) • ((2 * Rε z)⁻¹ • fderiv ℝ q z)) z := by
      have h2R : HasFDerivAt (fun w ↦ 2 * Rε w)
          ((2 : ℝ) • ((2 * Rε z)⁻¹ • fderiv ℝ q z)) z :=
        (hR_deriv z hz).const_smul (2 : ℝ)
      have hinv := (hasDerivAt_inv (by positivity : (2 * Rε z : ℝ) ≠ 0)).hasFDerivAt.comp z h2R
      refine hinv.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      field_simp [hRpos.ne']
    have hev_x : dx Rε =ᶠ[𝓝 z] fun w ↦ (2 * Rε w)⁻¹ * dx q w :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, hR_dx⟩
    have hev_y : dy Rε =ᶠ[𝓝 z] fun w ↦ (2 * Rε w)⁻¹ * dy q w :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, hR_dy⟩
    have hdx2 : dx (dx Rε) z =
        dx (dx q) z / (2 * Rε z) - (dx q z) ^ 2 / (4 * (Rε z) ^ 3) := by
      rw [dx_def, hev_x.fderiv_eq, (hinv_diff.fun_mul hdq_x.hasFDerivAt).fderiv]
      simp only [dx_def, add_apply, smul_apply, smul_eq_mul]
      field_simp [hRpos.ne']; ring
    have hdy2 : dy (dy Rε) z =
        dy (dy q) z / (2 * Rε z) - (dy q z) ^ 2 / (4 * (Rε z) ^ 3) := by
      rw [dy_def, hev_y.fderiv_eq, (hinv_diff.fun_mul hdq_y.hasFDerivAt).fderiv]
      simp only [dy_def, add_apply, smul_apply, smul_eq_mul]
      field_simp [hRpos.ne']; ring
    have hlap_eq : lap Rε z = (‖F z‖ ^ 2 + 2 * ε ^ 2) * ‖deriv F z‖ ^ 2 / (Rε z) ^ 3 := by
      rw [lap_def, hdx2, hdy2]
      have hcomb : dx (dx q) z / (2 * Rε z) - (dx q z) ^ 2 / (4 * (Rε z) ^ 3) +
          (dy (dy q) z / (2 * Rε z) - (dy q z) ^ 2 / (4 * (Rε z) ^ 3)) =
          lap q z / (2 * Rε z) - ((dx q z) ^ 2 + (dy q z) ^ 2) / (4 * (Rε z) ^ 3) := by
        rw [lap_def]; ring
      rw [hcomb, hq_lap, hgrad_q]
      field_simp [hRpos.ne']
      nlinarith [hRsq]
    rw [hlap_eq, div_le_div_iff₀ hRpos (by positivity)]
    have hR3 : (Rε z) ^ 3 = (‖F z‖ ^ 2 + ε ^ 2) * Rε z := by rw [pow_succ', hRsq, mul_comm]
    rw [hR3]
    have hnn : 0 ≤ ε ^ 2 * ‖deriv F z‖ ^ 2 * Rε z := by positivity
    linarith

private lemma lap_wolff_weight_ge {f F : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (hF : DifferentiableOn ℂ F s)
    (hfle : ∀ z ∈ s, ‖f z‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let Rε : ℂ → ℝ := fun z ↦ Real.sqrt (‖F z‖ ^ 2 + ε ^ 2)
    let u : ℂ → ℝ := fun z ↦ (‖f z‖ ^ 2 + 3) * Rε z
    ContDiffOn ℝ 2 u s ∧
    ∀ z ∈ s, 2 * ‖deriv f z‖ ^ 2 * Rε z + ‖deriv F z‖ ^ 2 / Rε z ≤ lap u z := by
  intro Rε u
  have hR := sqrt_hol_derivs hs hF hε
  have hf_c2 : ContDiffOn ℝ 2 (fun z ↦ ‖f z‖ ^ 2 + 3) s :=
    (contDiffOn_real_norm_sq_hol hs hf).add contDiffOn_const
  refine ⟨hf_c2.mul hR.1, fun z hz ↦ ?_⟩
  have hmul := lap_real_mul hs hf_c2 hR.1 hz
  have ⟨hgradR, hlapR⟩ := hR.2 z hz
  have ⟨hdx_f, hdy_f, hlap_f⟩ := norm_sq_hol_derivs hs hf hz
  have hdx_w : dx (fun w ↦ ‖f w‖ ^ 2 + 3) z = dx (fun w ↦ ‖f w‖ ^ 2) z := by
    have h1 := ((contDiffOn_real_norm_sq_hol hs hf).differentiableOn
      (by norm_num)).differentiableAt (hs.mem_nhds hz)
    rw [dx_def, (h1.hasFDerivAt.fun_add (hasFDerivAt_const (3 : ℝ) z)).fderiv]; simp [dx_def]
  have hdy_w : dy (fun w ↦ ‖f w‖ ^ 2 + 3) z = dy (fun w ↦ ‖f w‖ ^ 2) z := by
    have h1 := ((contDiffOn_real_norm_sq_hol hs hf).differentiableOn
      (by norm_num)).differentiableAt (hs.mem_nhds hz)
    rw [dy_def, (h1.hasFDerivAt.fun_add (hasFDerivAt_const (3 : ℝ) z)).fderiv]; simp [dy_def]
  have hlap_w : lap (fun w ↦ ‖f w‖ ^ 2 + 3) z = 4 * ‖deriv f z‖ ^ 2 := by
    have hev_x : dx (fun w ↦ ‖f w‖ ^ 2 + 3) =ᶠ[𝓝 z] dx (fun w ↦ ‖f w‖ ^ 2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, fun w hw ↦ by
        have h1 := ((contDiffOn_real_norm_sq_hol hs hf).differentiableOn
          (by norm_num)).differentiableAt (hs.mem_nhds hw)
        rw [dx_def, (h1.hasFDerivAt.fun_add (hasFDerivAt_const (3 : ℝ) w)).fderiv]; simp [dx_def]⟩
    have hev_y : dy (fun w ↦ ‖f w‖ ^ 2 + 3) =ᶠ[𝓝 z] dy (fun w ↦ ‖f w‖ ^ 2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨s, hs.mem_nhds hz, fun w hw ↦ by
        have h1 := ((contDiffOn_real_norm_sq_hol hs hf).differentiableOn
          (by norm_num)).differentiableAt (hs.mem_nhds hw)
        rw [dy_def, (h1.hasFDerivAt.fun_add (hasFDerivAt_const (3 : ℝ) w)).fderiv]; simp [dy_def]⟩
    rw [lap_def, dx_def, dy_def, hev_x.fderiv_eq, hev_y.fderiv_eq]; exact hlap_f
  have hgrad_w : (dx (fun w ↦ ‖f w‖ ^ 2 + 3) z) ^ 2 + (dy (fun w ↦ ‖f w‖ ^ 2 + 3) z) ^ 2 ≤
      4 * ‖deriv f z‖ ^ 2 := by
    rw [hdx_w, hdy_w, hdx_f, hdy_f]
    have hnsq := Complex.normSq_apply (starRingEnd ℂ (f z) * deriv f z)
    rw [Complex.normSq_eq_norm_sq, norm_mul, RCLike.norm_conj] at hnsq
    have hfn : ‖f z‖ ^ 2 ≤ 1 := by nlinarith [hfle z hz, norm_nonneg (f z)]
    nlinarith [sq_nonneg ‖deriv f z‖]
  have hRpos : 0 < Rε z := Real.sqrt_pos.mpr (by positivity)
  set a := dx (fun w ↦ ‖f w‖ ^ 2 + 3) z
  set b := dy (fun w ↦ ‖f w‖ ^ 2 + 3) z
  set c := dx Rε z
  set d := dy Rε z
  have hcs1 : -(a ^ 2 * Rε z / 2 + 2 * c ^ 2 / Rε z) ≤ 2 * (a * c) := by
    have hsq : 0 ≤ (a * Rε z + 2 * c) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (a * Rε z + 2 * c) ^ 2 / (2 * Rε z) := div_nonneg hsq (by positivity)
    have hident : (a * Rε z + 2 * c) ^ 2 / (2 * Rε z) =
        a ^ 2 * Rε z / 2 + 2 * (a * c) + 2 * c ^ 2 / Rε z := by field_simp [hRpos.ne']; ring
    linarith
  have hcs2 : -(b ^ 2 * Rε z / 2 + 2 * d ^ 2 / Rε z) ≤ 2 * (b * d) := by
    have hsq : 0 ≤ (b * Rε z + 2 * d) ^ 2 := sq_nonneg _
    have hdiv : 0 ≤ (b * Rε z + 2 * d) ^ 2 / (2 * Rε z) := div_nonneg hsq (by positivity)
    have hident : (b * Rε z + 2 * d) ^ 2 / (2 * Rε z) =
        b ^ 2 * Rε z / 2 + 2 * (b * d) + 2 * d ^ 2 / Rε z := by field_simp [hRpos.ne']; ring
    linarith
  have hterm3 : 3 * (‖deriv F z‖ ^ 2 / Rε z) ≤ (‖f z‖ ^ 2 + 3) * lap Rε z := by
    calc 3 * (‖deriv F z‖ ^ 2 / Rε z) ≤ (‖f z‖ ^ 2 + 3) * (‖deriv F z‖ ^ 2 / Rε z) := by
          gcongr; linarith [sq_nonneg ‖f z‖]
      _ ≤ (‖f z‖ ^ 2 + 3) * lap Rε z := by gcongr
  have hcd_le : 2 * (c ^ 2 + d ^ 2) / Rε z ≤ 2 * (‖deriv F z‖ ^ 2 / Rε z) := by
    rw [mul_div_assoc]; gcongr
  have hab_le : (a ^ 2 + b ^ 2) * Rε z / 2 ≤ 2 * ‖deriv f z‖ ^ 2 * Rε z := by
    nlinarith [hgrad_w, hRpos]
  change _ ≤ lap (fun w ↦ (‖f w‖ ^ 2 + 3) * Rε w) z
  rw [hmul, hlap_w]
  change 2 * ‖deriv f z‖ ^ 2 * Rε z + ‖deriv F z‖ ^ 2 / Rε z ≤
    4 * ‖deriv f z‖ ^ 2 * Rε z + 2 * (a * c + b * d) + (‖f z‖ ^ 2 + 3) * lap Rε z
  have hadd_cd : 2 * c ^ 2 / Rε z + 2 * d ^ 2 / Rε z = 2 * (c ^ 2 + d ^ 2) / Rε z := by ring
  have hadd_ab : a ^ 2 * Rε z / 2 + b ^ 2 * Rε z / 2 = (a ^ 2 + b ^ 2) * Rε z / 2 := by ring
  linarith

/-! ### Section 2: Normalized circle measure $\mu_{\mathrm{C}}$ and Wolff $L^1$ duality bound -/

@[expose] public section

/-- Normalized arc-length probability measure on $[0, 2\pi]$. -/
noncomputable def μC : Measure ℝ :=
  ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π))

/-- Explicit Wolff $L^1$ duality constant depending only on $(n, \delta)$. -/
noncomputable def wolffConst (n : ℕ) (δ : ℝ) : ℝ :=
  33 / δ ^ 4 + 32 * (n : ℝ) / δ ^ 6

/-- Denominator $\sum_m \|f_m(z)\|^2$ for the Koszul smooth partition of unity. -/
noncomputable def koszulS {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) : ℝ :=
  ∑ m : Fin n, ‖f m z‖ ^ 2

/-- Smooth Bézout partition of unity $\psi_j(z) = \overline{f_j(z)} / \sum_m |f_m(z)|^2$. -/
noncomputable def koszulPsi {n : ℕ} (f : Fin n → ℂ → ℂ) (j : Fin n) (z : ℂ) : ℂ :=
  starRingEnd ℂ (f j z) / (koszulS f z : ℂ)

/-- Koszul $(0, 1)$-form coefficients $G_{jk}$ associated with a smooth corona tuple. -/
noncomputable def koszulG {n : ℕ} (f : Fin n → ℂ → ℂ) (j k : Fin n) (z : ℂ) : ℂ :=
  (starRingEnd ℂ (f j z) * starRingEnd ℂ (deriv (f k) z) -
    starRingEnd ℂ (f k z) * starRingEnd ℂ (deriv (f j) z)) / ((koszulS f z : ℂ) ^ 2)

end

public section

lemma integrable_of_continuous_μC {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : Continuous g) : Integrable g μC := by
  have h1 : IntegrableOn g (Ioc 0 (2 * π)) volume := hg.integrableOn_Ioc
  rw [μC]
  exact h1.smul_measure ENNReal.ofReal_ne_top

lemma koszulPsi_def {n : ℕ} (f : Fin n → ℂ → ℂ) (j : Fin n) (z : ℂ) :
    koszulPsi f j z = starRingEnd ℂ (f j z) / (koszulS f z : ℂ) := rfl

instance instIsProbabilityMeasureμC : IsProbabilityMeasure μC := by
  refine ⟨?_⟩
  simp only [μC, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

lemma integral_μC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    ∫ θ, g θ ∂μC = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), g θ := by
  rw [μC, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    intervalIntegral.integral_of_le (by positivity)]

lemma wolffConst_nonneg (n : ℕ) {δ : ℝ} (hδ : 0 < δ) : 0 ≤ wolffConst n δ := by
  unfold wolffConst; positivity

lemma koszulS_ge {n : ℕ} {δ : ℝ} {f : Fin n → ℂ → ℂ} {s : Set ℂ}
    (hlow : ∀ z ∈ s, ∃ j : Fin n, δ ≤ ‖f j z‖) (hδ : 0 < δ) {z : ℂ} (hz : z ∈ s) :
    δ ^ 2 ≤ koszulS f z := by
  obtain ⟨j, hj⟩ := hlow z hz
  have h1 : δ ^ 2 ≤ ‖f j z‖ ^ 2 := by nlinarith [norm_nonneg (f j z)]
  exact h1.trans (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖f m z‖) (Finset.mem_univ j))

lemma koszulG_skew {n : ℕ} (f : Fin n → ℂ → ℂ) (j k : Fin n) (z : ℂ) :
    koszulG f k j z = -koszulG f j k z := by
  simp only [koszulG]; ring

@[simp]
lemma koszulG_self {n : ℕ} (f : Fin n → ℂ → ℂ) (j : Fin n) (z : ℂ) :
    koszulG f j j z = 0 := by
  simp [koszulG]

lemma koszulPsi_sum {n : ℕ} {δ : ℝ} {f : Fin n → ℂ → ℂ} {s : Set ℂ}
    (hlow : ∀ z ∈ s, ∃ j : Fin n, δ ≤ ‖f j z‖) (hδ : 0 < δ) {z : ℂ} (hz : z ∈ s) :
    ∑ j : Fin n, f j z * koszulPsi f j z = 1 := by
  have hSpos : 0 < koszulS f z := lt_of_lt_of_le (sq_pos_of_pos hδ) (koszulS_ge hlow hδ hz)
  have hSne : (koszulS f z : ℂ) ≠ 0 := by exact_mod_cast hSpos.ne'
  simp only [koszulPsi, mul_div_assoc', ← Finset.sum_div]
  have hnum : ∑ j : Fin n, f j z * starRingEnd ℂ (f j z) = (koszulS f z : ℂ) := by
    simp only [koszulS, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnum, div_self hSne]

end

private lemma integral_neg_two_log_mul_r :
    ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r = 1 / 2 := by
  let P : ℝ → ℝ := fun r ↦ r ^ 2 / 2 - r * (r * Real.log r)
  have hP_cont : ContinuousOn P (Icc 0 1) :=
    ((continuous_pow 2).div_const 2).continuousOn.sub
      (continuous_id.continuousOn.mul Real.continuous_mul_log.continuousOn)
  have hP_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt P ((-2 * Real.log r) * r) r := fun r hr ↦ by
    have hP_eq : P =ᶠ[𝓝 r] fun t ↦ t ^ 2 / 2 - t ^ 2 * Real.log t := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t _; simp only [P]; ring
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) r r := by
      simpa using (hasDerivAt_pow 2 r).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * Real.log t) (2 * r * Real.log r + r) r := by
      have h := (hasDerivAt_pow 2 r).fun_mul (Real.hasDerivAt_log hr.1.ne')
      refine h.congr_deriv ?_
      field_simp [hr.1.ne']; ring
    exact ((h1.fun_sub h2).congr_of_eventuallyEq hP_eq).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun r : ℝ ↦ (-2 * Real.log r) * r) volume 0 1 := by
    have hc : ContinuousOn (fun r : ℝ ↦ (-2 * Real.log r) * r) (Icc 0 1) :=
      (Real.continuous_mul_log.const_mul (-2)).continuousOn.congr fun r _ ↦ by ring
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hP_cont hP_deriv
    hint
  have hP0 : P 0 = 0 := by simp [P]
  have hP1 : P 1 = 1 / 2 := by simp [P]
  rw [hP1, hP0, sub_zero] at hftc
  exact hftc

public lemma koszul_c1_and_derivs {n : ℕ} {R δ : ℝ} (hδ : 0 < δ) {f : Fin n → ℂ → ℂ}
    (hf : ∀ j, DifferentiableOn ℂ (f j) (ball 0 R))
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ j : Fin n, δ ≤ ‖f j z‖) :
    (∀ j, ContDiffOn ℝ 1 (koszulPsi f j) (ball 0 R)) ∧
    (∀ j k, ContDiffOn ℝ 1 (koszulG f j k) (ball 0 R)) ∧
    (∀ j, ∀ z ∈ ball (0 : ℂ) R,
      dzbar (koszulPsi f j) z = -∑ k : Fin n, koszulG f j k z * f k z) ∧
    (∀ j k, ∀ z ∈ ball (0 : ℂ) R,
      dz (koszulG f j k) z =
        -2 * koszulG f j k z *
          (∑ m : Fin n, deriv (f m) z * starRingEnd ℂ (f m z)) / (koszulS f z : ℂ)) := by
  have hfc2 : ∀ j, ContDiffOn ℝ 2 (f j) (ball 0 R) := fun j ↦
    contDiffOn_real_of_hol isOpen_ball (hf j)
  have hf'c2 : ∀ j, ContDiffOn ℝ 2 (deriv (f j)) (ball 0 R) := fun j ↦
    contDiffOn_real_of_hol isOpen_ball ((hf j).deriv isOpen_ball)
  have hS_real_c1 : ContDiffOn ℝ 1 (koszulS f) (ball 0 R) :=
    ContDiffOn.sum fun m _ ↦ (contDiffOn_real_norm_sq_hol isOpen_ball (hf m)).of_le (by norm_num)
  have hS_real_ne : ∀ z ∈ ball (0 : ℂ) R, koszulS f z ≠ 0 := fun z hz ↦
    (lt_of_lt_of_le (sq_pos_of_pos hδ) (koszulS_ge hlow hδ hz)).ne'
  have hS_eq : (fun z ↦ (koszulS f z : ℂ)) =
      fun z ↦ ∑ m : Fin n, f m z * starRingEnd ℂ (f m z) := by
    funext z; simp only [koszulS, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hS_c1 : ContDiffOn ℝ 1 (fun z ↦ (koszulS f z : ℂ)) (ball 0 R) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hS_real_c1
  have hS_ne : ∀ z ∈ ball (0 : ℂ) R, (koszulS f z : ℂ) ≠ 0 := fun z hz ↦ by
    exact_mod_cast hS_real_ne z hz
  have hS_inv_c1 : ContDiffOn ℝ 1 (fun z ↦ ((koszulS f z : ℂ))⁻¹) (ball 0 R) := by
    have heq : (fun z ↦ ((koszulS f z : ℂ))⁻¹) = fun z ↦ (((koszulS f z)⁻¹ : ℝ) : ℂ) := by
      funext z; rw [Complex.ofReal_inv]
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp_contDiffOn (hS_real_c1.inv hS_real_ne)
  have hPsi_c1 : ∀ j, ContDiffOn ℝ 1 (koszulPsi f j) (ball 0 R) := fun j ↦ by
    have heq : koszulPsi f j = fun z ↦ starRingEnd ℂ (f j z) * ((koszulS f z : ℂ))⁻¹ := by
      funext z; rw [koszulPsi, div_eq_mul_inv]
    rw [heq]
    exact (Complex.conjCLE.contDiff.comp_contDiffOn ((hfc2 j).of_le (by norm_num))).mul hS_inv_c1
  have hG_c1 : ∀ j k, ContDiffOn ℝ 1 (koszulG f j k) (ball 0 R) := fun j k ↦ by
    have hnum : ContDiffOn ℝ 1 (fun z ↦ starRingEnd ℂ (f j z) * starRingEnd ℂ (deriv (f k) z) -
        starRingEnd ℂ (f k z) * starRingEnd ℂ (deriv (f j) z)) (ball 0 R) :=
      ((Complex.conjCLE.contDiff.comp_contDiffOn ((hfc2 j).of_le (by norm_num))).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hf'c2 k).of_le (by norm_num)))).sub
      ((Complex.conjCLE.contDiff.comp_contDiffOn ((hfc2 k).of_le (by norm_num))).mul
        (Complex.conjCLE.contDiff.comp_contDiffOn ((hf'c2 j).of_le (by norm_num))))
    have heq : koszulG f j k = fun z ↦ (starRingEnd ℂ (f j z) * starRingEnd ℂ (deriv (f k) z) -
        starRingEnd ℂ (f k z) * starRingEnd ℂ (deriv (f j) z)) *
        (((koszulS f z : ℂ))⁻¹) ^ 2 := by
      funext z; rw [koszulG, div_eq_mul_inv, inv_pow]
    rw [heq]
    exact hnum.mul (hS_inv_c1.pow 2)
  refine ⟨hPsi_c1, hG_c1, fun j z hz ↦ ?_, fun j k z hz ↦ ?_⟩
  · have hfm : ∀ m, DifferentiableAt ℂ (f m) z := fun m ↦
      (hf m).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdS : DifferentiableAt ℝ (fun w ↦ (koszulS f w : ℂ)) z :=
      (hS_c1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdbarS : dzbar (fun w ↦ (koszulS f w : ℂ)) z =
        ∑ m : Fin n, f m z * starRingEnd ℂ (deriv (f m) z) := by
      rw [hS_eq, dzbar_sum Finset.univ fun m _ ↦
        ((hfm m).restrictScalars ℝ).fun_mul (hasFDerivAt_conj_hol (hfm m)).differentiableAt]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dzbar_mul ((hfm m).restrictScalars ℝ) (hasFDerivAt_conj_hol (hfm m)).differentiableAt,
        dzbar_hol (hfm m), dzbar_conj_hol (hfm m), zero_mul, zero_add]
    have hdiv : koszulPsi f j = fun w ↦ starRingEnd ℂ (f j w) * ((koszulS f w : ℂ)⁻¹) := by
      funext w; rw [koszulPsi, div_eq_mul_inv]
    rw [hdiv, dzbar_mul (hasFDerivAt_conj_hol (hfm j)).differentiableAt (hdS.fun_inv (hS_ne z hz)),
      dzbar_conj_hol (hfm j), dzbar_inv hdS (hS_ne z hz), hdbarS]
    have hSsum : (koszulS f z : ℂ) = ∑ k : Fin n, f k z * starRingEnd ℂ (f k z) := by
      simpa using congrArg (fun g ↦ g z) hS_eq
    have hSne := hS_ne z hz
    simp only [koszulG, div_mul_eq_mul_div, ← Finset.sum_div, sub_mul, Finset.sum_sub_distrib]
    have h1 : (∑ x : Fin n, starRingEnd ℂ (f j z) * starRingEnd ℂ (deriv (f x) z) * f x z) =
        starRingEnd ℂ (f j z) * ∑ x : Fin n, f x z * starRingEnd ℂ (deriv (f x) z) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    have h2 : (∑ x : Fin n, starRingEnd ℂ (f x z) * starRingEnd ℂ (deriv (f j) z) * f x z) =
        (koszulS f z : ℂ) * starRingEnd ℂ (deriv (f j) z) := by
      rw [hSsum, Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [h1, h2]
    field_simp [hSne]
    ring
  · have hfm : ∀ m, DifferentiableAt ℂ (f m) z := fun m ↦
      (hf m).differentiableAt (isOpen_ball.mem_nhds hz)
    have hfm' : ∀ m, DifferentiableAt ℂ (deriv (f m)) z := fun m ↦
      ((hf m).deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdS : DifferentiableAt ℝ (fun w ↦ (koszulS f w : ℂ)) z :=
      (hS_c1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdzS : dz (fun w ↦ (koszulS f w : ℂ)) z =
        ∑ m : Fin n, deriv (f m) z * starRingEnd ℂ (f m z) := by
      rw [hS_eq, dz_sum Finset.univ fun m _ ↦
        ((hfm m).restrictScalars ℝ).fun_mul (hasFDerivAt_conj_hol (hfm m)).differentiableAt]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [dz_mul ((hfm m).restrictScalars ℝ) (hasFDerivAt_conj_hol (hfm m)).differentiableAt,
        dz_hol (hfm m), dz_conj_hol (hfm m), mul_zero, add_zero]
    let N : ℂ → ℂ := fun w ↦ starRingEnd ℂ (f j w) * starRingEnd ℂ (deriv (f k) w) -
      starRingEnd ℂ (f k w) * starRingEnd ℂ (deriv (f j) w)
    have hdN : DifferentiableAt ℝ N z :=
      ((hasFDerivAt_conj_hol (hfm j)).differentiableAt.fun_mul
        (hasFDerivAt_conj_hol (hfm' k)).differentiableAt).fun_sub
      ((hasFDerivAt_conj_hol (hfm k)).differentiableAt.fun_mul
        (hasFDerivAt_conj_hol (hfm' j)).differentiableAt)
    have hdzN : dz N z = 0 := by
      rw [dz_sub ((hasFDerivAt_conj_hol (hfm j)).differentiableAt.fun_mul
          (hasFDerivAt_conj_hol (hfm' k)).differentiableAt)
        ((hasFDerivAt_conj_hol (hfm k)).differentiableAt.fun_mul
          (hasFDerivAt_conj_hol (hfm' j)).differentiableAt),
        dz_mul (hasFDerivAt_conj_hol (hfm j)).differentiableAt
          (hasFDerivAt_conj_hol (hfm' k)).differentiableAt,
        dz_mul (hasFDerivAt_conj_hol (hfm k)).differentiableAt
          (hasFDerivAt_conj_hol (hfm' j)).differentiableAt,
        dz_conj_hol (hfm j), dz_conj_hol (hfm' k), dz_conj_hol (hfm k), dz_conj_hol (hfm' j)]
      ring
    have hS2 : DifferentiableAt ℝ (fun w ↦ (koszulS f w : ℂ) ^ 2) z := hdS.pow 2
    have hdzS2 : dz (fun w ↦ (koszulS f w : ℂ) ^ 2) z =
        2 * (koszulS f z : ℂ) * dz (fun w ↦ (koszulS f w : ℂ)) z := by
      have : (fun w ↦ (koszulS f w : ℂ) ^ 2) =
          fun w ↦ (koszulS f w : ℂ) * (koszulS f w : ℂ) := by funext w; ring
      rw [this, dz_mul hdS hdS]; ring
    have hGeq : koszulG f j k = fun w ↦ N w * ((koszulS f w : ℂ) ^ 2)⁻¹ := by
      funext w; rw [koszulG, div_eq_mul_inv]
    have hSne := hS_ne z hz
    rw [hGeq, dz_mul hdN (hS2.fun_inv (pow_ne_zero 2 hSne)), hdzN, zero_mul, zero_add,
      dz_inv hS2 (pow_ne_zero 2 hSne), hdzS2, hdzS]
    simp only [N]
    field_simp [hSne]

/-- Wolff $L^1$ duality estimate for the Koszul $(0, 1)$-form `koszulG f j k` against any
holomorphic test function $F$ on $B(0, R)$ ($R > 1$). -/
public lemma wolff_L1_bound {n : ℕ} {R δ : ℝ} (hR : 1 < R) (hδ : 0 < δ)
    {f : Fin n → ℂ → ℂ} (hf : ∀ j, DifferentiableOn ℂ (f j) (ball 0 R))
    (hfle : ∀ j, ∀ z ∈ ball (0 : ℂ) R, ‖f j z‖ ≤ 1)
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ j : Fin n, δ ≤ ‖f j z‖)
    (j k : Fin n) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 R)) :
    ‖(π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F (polarPt r θ)‖ ≤
      wolffConst n δ * ∫ θ, ‖F (eCircle θ)‖ ∂μC := by
  have ⟨_, hGc1, _, hdzG⟩ := koszul_c1_and_derivs hδ hf hlow
  have hFc1 : ContDiffOn ℝ 1 F (ball 0 R) :=
    (contDiffOn_real_of_hol isOpen_ball hF).of_le (by norm_num)
  have hHc1 : ContDiffOn ℝ 1 (fun z ↦ koszulG f j k z * F z) (ball 0 R) := (hGc1 j k).mul hFc1
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have hpol_mem : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, polarPt r θ ∈ closedBall (0 : ℂ) 1 :=
    fun r hr θ ↦ by rw [mem_closedBall_zero_iff, polarPt_norm hr.1]; exact hr.2
  have hpol_ball : ∀ r ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ, polarPt r θ ∈ ball (0 : ℂ) R := fun r hr θ ↦
    hsub (hpol_mem r hr θ)
  set I_val := (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, (r : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * π), koszulG f j k (polarPt r θ) * F (polarPt r θ)
  have hibp : I_val = (π : ℂ)⁻¹ * ∫ r in (0 : ℝ)..1, ((-2 * Real.log r * r : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * π),
        (koszulG f j k (polarPt r θ) * F (polarPt r θ) +
          polarPt r θ * dz (fun w ↦ koszulG f j k w * F w) (polarPt r θ)) := by
    simp only [I_val]; rw [disk_wolff_ibp hR hHc1]
  have hCW0 : 0 ≤ wolffConst n δ := wolffConst_nonneg n hδ
  have h_eps : ∀ ε > 0, ‖I_val‖ ≤ wolffConst n δ * (∫ θ, ‖F (eCircle θ)‖ ∂μC + ε) := by
    intro ε hε
    let Rε : ℂ → ℝ := fun z ↦ Real.sqrt (‖F z‖ ^ 2 + ε ^ 2)
    have hR_info := sqrt_hol_derivs isOpen_ball hF hε
    let Mε : ℝ := ∫ θ, Rε (eCircle θ) ∂μC
    have hMε_le : Mε ≤ ∫ θ, ‖F (eCircle θ)‖ ∂μC + ε := by
      have hcontF : Continuous (fun θ ↦ ‖F (eCircle θ)‖) :=
        (hF.continuousOn.comp_continuous continuous_eCircle fun θ ↦
          hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])).norm
      have hcontR : Continuous (fun θ ↦ Rε (eCircle θ)) :=
        hR_info.1.continuousOn.comp_continuous continuous_eCircle fun θ ↦
          hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
      have hintF : Integrable (fun θ ↦ ‖F (eCircle θ)‖) μC := by
        rw [μC]; exact (hcontF.integrableOn_Ioc).smul_measure ENNReal.ofReal_ne_top
      have hintR : Integrable (fun θ ↦ Rε (eCircle θ)) μC := by
        rw [μC]; exact (hcontR.integrableOn_Ioc).smul_measure ENNReal.ofReal_ne_top
      have hpt : ∀ θ, Rε (eCircle θ) ≤ ‖F (eCircle θ)‖ + ε := fun θ ↦ by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [norm_nonneg (F (eCircle θ))]
      calc Mε ≤ ∫ θ, (‖F (eCircle θ)‖ + ε) ∂μC :=
            integral_mono hintR (hintF.add (integrable_const ε)) hpt
        _ = (∫ θ, ‖F (eCircle θ)‖ ∂μC) + ε := by
            rw [integral_add hintF (integrable_const ε), integral_const, probReal_univ, one_smul]
    have hR_mean : ∀ r ∈ Icc (0 : ℝ) 1,
        ∫ θ in (0 : ℝ)..(2 * π), Rε (polarPt r θ) ≤ 2 * π * Mε := fun r hr ↦ by
      have hmono := (disk_green_and_mean_mono hR hR_info.1).2
        (fun z hz ↦ (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)).trans
          (hR_info.2 z (hsub hz)).2) r hr
      have hM : 2 * π * Mε = ∫ θ in (0 : ℝ)..(2 * π), Rε (eCircle θ) := by
        simp only [Mε, integral_μC, smul_eq_mul]
        field_simp [Real.pi_ne_zero]
      linarith
    have hR_cont : ContinuousOn Rε (closedBall 0 1) := hR_info.1.continuousOn.mono hsub
    have hfm_cont : ∀ m : Fin n,
        ContinuousOn (fun z ↦ ‖deriv (f m) z‖ ^ 2 * Rε z) (closedBall 0 1) := fun m ↦
      (((hf m).deriv isOpen_ball).continuousOn.mono hsub).norm.pow 2 |>.mul hR_cont
    have hF'_cont : ContinuousOn (fun z ↦ ‖deriv F z‖ ^ 2 / Rε z) (closedBall 0 1) :=
      (((hF.deriv isOpen_ball).continuousOn.mono hsub).norm.pow 2).div hR_cont
        fun z _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    have hqm_cont : ∀ m : Fin n, ContinuousOn
        (fun z ↦ 2 * ‖deriv (f m) z‖ ^ 2 * Rε z + ‖deriv F z‖ ^ 2 / Rε z) (closedBall 0 1) :=
      fun m ↦ by
        have h1 : ContinuousOn (fun z ↦ 2 * ‖deriv (f m) z‖ ^ 2 * Rε z) (closedBall 0 1) :=
          ((continuousOn_const (c := (2 : ℝ))).mul (hfm_cont m)).congr fun z _ ↦ by
            dsimp only [Pi.mul_apply]; ring
        exact h1.add hF'_cont
    have hint_log : ∀ {g : ℂ → ℝ}, ContinuousOn g (closedBall 0 1) →
        IntervalIntegrable (fun r : ℝ ↦ (-Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), g (polarPt r θ)) volume 0 1 := fun hg ↦
      ((Real.continuous_mul_log.neg.continuousOn.mul
        (continuousOn_polar_circleMean hg)).congr fun r _ ↦ by
          dsimp only [Pi.mul_apply, Pi.neg_apply]; ring).intervalIntegrable_of_Icc zero_le_one
    have hint_w : ∀ {g : ℂ → ℝ}, ContinuousOn g (closedBall 0 1) →
        IntervalIntegrable (fun r : ℝ ↦ (-2 * Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), g (polarPt r θ)) volume 0 1 := fun hg ↦
      (((Real.continuous_mul_log.const_mul (-2)).continuousOn.mul
        (continuousOn_polar_circleMean hg)).congr fun r _ ↦ by
          dsimp only [Pi.mul_apply]; ring).intervalIntegrable_of_Icc zero_le_one
    have h_green_m : ∀ m : Fin n,
        (2 * π)⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π),
              (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) ≤ 4 * Mε := fun m ↦ by
      have hW := lap_wolff_weight_ge isOpen_ball (hf m) hF (hfle m) hε
      set u : ℂ → ℝ := fun z ↦ (‖f m z‖ ^ 2 + 3) * Rε z
      have hGJ := (disk_green_and_mean_mono hR hW.1).1
      have hu0 : 0 ≤ u 0 := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      have hu_bd : (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), u (eCircle θ)) ≤ 4 * Mε := by
        have hcont_u : Continuous (fun θ ↦ u (eCircle θ)) :=
          hW.1.continuousOn.comp_continuous continuous_eCircle fun θ ↦
            hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
        have hcont_R : Continuous (fun θ ↦ Rε (eCircle θ)) :=
          hR_info.1.continuousOn.comp_continuous continuous_eCircle fun θ ↦
            hsub (by rw [mem_closedBall_zero_iff, eCircle_norm])
        have hle : ∫ θ in (0 : ℝ)..(2 * π), u (eCircle θ) ≤
            ∫ θ in (0 : ℝ)..(2 * π), 4 * Rε (eCircle θ) :=
          intervalIntegral.integral_mono_on (by positivity) (hcont_u.intervalIntegrable _ _)
            ((continuous_const.mul hcont_R).intervalIntegrable _ _) fun θ _ ↦ by
              have hfm1 : ‖f m (eCircle θ)‖ ≤ 1 := hfle m _ (hsub (by
                rw [mem_closedBall_zero_iff, eCircle_norm]))
              have hfm2 : ‖f m (eCircle θ)‖ ^ 2 + 3 ≤ 4 := by
                nlinarith [norm_nonneg (f m (eCircle θ))]
              exact mul_le_mul_of_nonneg_right hfm2 (Real.sqrt_nonneg _)
        rw [intervalIntegral.integral_const_mul] at hle
        have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
        calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), u (eCircle θ)
            ≤ (2 * π)⁻¹ * (4 * ∫ θ in (0 : ℝ)..(2 * π), Rε (eCircle θ)) := by gcongr
          _ = 4 * Mε := by simp only [Mε, integral_μC, smul_eq_mul]; ring
      have hcont_lap : ContinuousOn (lap u) (closedBall 0 1) := by
        have hfd : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (closedBall 0 1) := fun z hz ↦
          (((hW.1.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right (m := (1 : ℕ))
            (by norm_num)).fderiv_right (m := (0 : ℕ))
              (by norm_num)).continuousAt.continuousWithinAt
        have hdx2 : ContinuousOn (dx (dx u)) (closedBall 0 1) := by
          refine ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp
            (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (1 : ℂ)).continuous).comp_continuousOn hfd
              |>.congr fun z hz ↦ ?_
          have h1 := (hW.1.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right
            (m := (1 : ℕ)) (by norm_num)
          have h2 : HasFDerivAt (fun w ↦ fderiv ℝ u w 1)
              ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
            (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).hasFDerivAt.comp z
              (h1.differentiableAt (by norm_num)).hasFDerivAt
          change fderiv ℝ (fun w ↦ fderiv ℝ u w 1) z 1 = _
          rw [h2.fderiv]; rfl
        have hdy2 : ContinuousOn (dy (dy u)) (closedBall 0 1) := by
          refine ((ContinuousLinearMap.apply ℝ ℝ (I : ℂ)).continuous.comp
            (ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (I : ℂ)).continuous).comp_continuousOn hfd
              |>.congr fun z hz ↦ ?_
          have h1 := (hW.1.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right
            (m := (1 : ℕ)) (by norm_num)
          have h2 : HasFDerivAt (fun w ↦ fderiv ℝ u w I)
              ((ContinuousLinearMap.apply ℝ ℝ (I : ℂ)).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
            (ContinuousLinearMap.apply ℝ ℝ (I : ℂ)).hasFDerivAt.comp z
              (h1.differentiableAt (by norm_num)).hasFDerivAt
          change fderiv ℝ (fun w ↦ fderiv ℝ u w I) z I = _
          rw [h2.fderiv]; rfl
        exact hdx2.add hdy2
      let qm : ℂ → ℝ := fun z ↦ 2 * ‖deriv (f m) z‖ ^ 2 * Rε z + ‖deriv F z‖ ^ 2 / Rε z
      have hmono_int : ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), qm (polarPt r θ) ≤
          ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), lap u (polarPt r θ) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint_log (hqm_cont m))
          (hint_log hcont_lap) fun r hr ↦ ?_
        have hlr : 0 ≤ (-Real.log r) * r := by
          rcases eq_or_lt_of_le hr.1 with rfl | hrpos
          · simp
          · exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hrpos.le hr.2)) hrpos.le
        refine mul_le_mul_of_nonneg_left ?_ hlr
        exact intervalIntegral.integral_mono_on (by positivity)
          (((hqm_cont m).comp_continuous (continuous_polarPt_theta r)
            (hpol_mem r hr)).intervalIntegrable _ _)
          ((hcont_lap.comp_continuous (continuous_polarPt_theta r)
            (hpol_mem r hr)).intervalIntegrable _ _)
          fun θ _ ↦ hW.2 (polarPt r θ) (hpol_ball r hr θ)
      have h2pi_inv : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
      calc (2 * π)⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), qm (polarPt r θ)
          ≤ (2 * π)⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), lap u (polarPt r θ) :=
            mul_le_mul_of_nonneg_left hmono_int h2pi_inv
        _ = (2 * π)⁻¹ * (∫ θ in (0 : ℝ)..(2 * π), u (eCircle θ)) - u 0 := hGJ.symm
        _ ≤ 4 * Mε := by linarith
    let B : ℂ → ℝ := fun z ↦
      (1 / δ ^ 4) * Rε z +
      (1 / δ ^ 4 + (n : ℝ) / δ ^ 6) * (‖deriv (f j) z‖ ^ 2 + ‖deriv (f k) z‖ ^ 2) * Rε z +
      (2 / δ ^ 6) * (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 * Rε z) +
      (1 / δ ^ 4) * (‖deriv F z‖ ^ 2 / Rε z)
    have hpt_bd : ∀ z ∈ closedBall (0 : ℂ) 1,
        ‖koszulG f j k z * F z + z * dz (fun w ↦ koszulG f j k w * F w) z‖ ≤ B z := by
      intro z hz
      have hzb : z ∈ ball (0 : ℂ) R := hsub hz
      have hz1 : ‖z‖ ≤ 1 := by rwa [mem_closedBall_zero_iff] at hz
      have hRpos : 0 < Rε z := Real.sqrt_pos.mpr (by positivity)
      have hFR : ‖F z‖ ≤ Rε z := by
        rw [Real.le_sqrt (norm_nonneg _) (by positivity)]; linarith [sq_nonneg ε]
      have hSge : δ ^ 2 ≤ koszulS f z := koszulS_ge hlow hδ hzb
      have hSpos : 0 < koszulS f z := lt_of_lt_of_le (sq_pos_of_pos hδ) hSge
      have hG_bd : ‖koszulG f j k z‖ ≤ (‖deriv (f j) z‖ + ‖deriv (f k) z‖) / δ ^ 4 := by
        rw [koszulG, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hSpos.le]
        have hnum : ‖starRingEnd ℂ (f j z) * starRingEnd ℂ (deriv (f k) z) -
            starRingEnd ℂ (f k z) * starRingEnd ℂ (deriv (f j) z)‖ ≤
            ‖deriv (f j) z‖ + ‖deriv (f k) z‖ := by
          calc _ ≤ ‖starRingEnd ℂ (f j z) * starRingEnd ℂ (deriv (f k) z)‖ +
                ‖starRingEnd ℂ (f k z) * starRingEnd ℂ (deriv (f j) z)‖ := norm_sub_le _ _
            _ ≤ 1 * ‖deriv (f k) z‖ + 1 * ‖deriv (f j) z‖ := by
                gcongr
                · rw [norm_mul, RCLike.norm_conj, RCLike.norm_conj]
                  exact mul_le_mul_of_nonneg_right (hfle j z hzb) (norm_nonneg _)
                · rw [norm_mul, RCLike.norm_conj, RCLike.norm_conj]
                  exact mul_le_mul_of_nonneg_right (hfle k z hzb) (norm_nonneg _)
            _ = ‖deriv (f j) z‖ + ‖deriv (f k) z‖ := by ring
        calc _ ≤ (‖deriv (f j) z‖ + ‖deriv (f k) z‖) / (koszulS f z) ^ 2 := by gcongr
          _ ≤ (‖deriv (f j) z‖ + ‖deriv (f k) z‖) / δ ^ 4 := by
              gcongr; nlinarith [hSge, sq_nonneg δ]
      have hdzG_bd : ‖dz (koszulG f j k) z‖ ≤
          2 * ((‖deriv (f j) z‖ + ‖deriv (f k) z‖) * (∑ m : Fin n, ‖deriv (f m) z‖)) / δ ^ 6 := by
        rw [hdzG j k z hzb, norm_div, norm_mul, norm_mul, norm_neg, norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg hSpos.le]
        have hsum_bd : ‖∑ m : Fin n, deriv (f m) z * starRingEnd ℂ (f m z)‖ ≤
            ∑ m : Fin n, ‖deriv (f m) z‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
          rw [norm_mul, RCLike.norm_conj]
          exact mul_le_of_le_one_right (norm_nonneg _) (hfle m z hzb)
        have hnum : 2 * ‖koszulG f j k z‖ *
              ‖∑ m : Fin n, deriv (f m) z * starRingEnd ℂ (f m z)‖ ≤
            2 * ((‖deriv (f j) z‖ + ‖deriv (f k) z‖) / δ ^ 4) *
              (∑ m : Fin n, ‖deriv (f m) z‖) := by gcongr
        calc _ ≤ (2 * ((‖deriv (f j) z‖ + ‖deriv (f k) z‖) / δ ^ 4) *
                (∑ m : Fin n, ‖deriv (f m) z‖)) / δ ^ 2 := by gcongr
          _ = 2 * ((‖deriv (f j) z‖ + ‖deriv (f k) z‖) *
                (∑ m : Fin n, ‖deriv (f m) z‖)) / δ ^ 6 := by field_simp [hδ.ne']
      have hdG := ((hGc1 j k).differentiableOn (by norm_num)).differentiableAt
        (isOpen_ball.mem_nhds hzb)
      have hdF := (hF.differentiableAt (isOpen_ball.mem_nhds hzb)).restrictScalars ℝ
      rw [dz_mul hdG hdF, dz_hol (hF.differentiableAt (isOpen_ball.mem_nhds hzb))]
      have htri : ‖koszulG f j k z * F z + z * (dz (koszulG f j k) z * F z +
            koszulG f j k z * deriv F z)‖ ≤
          ‖koszulG f j k z‖ * ‖F z‖ + ‖dz (koszulG f j k) z‖ * ‖F z‖ +
            ‖koszulG f j k z‖ * ‖deriv F z‖ := by
        calc _ ≤ ‖koszulG f j k z * F z‖ + ‖z * (dz (koszulG f j k) z * F z +
              koszulG f j k z * deriv F z)‖ := norm_add_le _ _
          _ ≤ ‖koszulG f j k z‖ * ‖F z‖ + 1 * (‖dz (koszulG f j k) z‖ * ‖F z‖ +
              ‖koszulG f j k z‖ * ‖deriv F z‖) := by
              rw [norm_mul, norm_mul]
              gcongr
              exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
          _ = _ := by ring
      set aj := ‖deriv (f j) z‖
      set ak := ‖deriv (f k) z‖
      have ht1 : ‖koszulG f j k z‖ * ‖F z‖ ≤
          (1 / δ ^ 4) * (Rε z + (aj ^ 2 + ak ^ 2) * Rε z / 2) := by
        have h1 : aj + ak ≤ 1 + (aj ^ 2 + ak ^ 2) / 2 := by
          nlinarith [sq_nonneg (aj - 1), sq_nonneg (ak - 1)]
        calc ‖koszulG f j k z‖ * ‖F z‖
            ≤ ((aj + ak) / δ ^ 4) * Rε z := by gcongr
          _ ≤ ((1 + (aj ^ 2 + ak ^ 2) / 2) / δ ^ 4) * Rε z := by gcongr
          _ = (1 / δ ^ 4) * (Rε z + (aj ^ 2 + ak ^ 2) * Rε z / 2) := by ring
      have ht2 : ‖dz (koszulG f j k) z‖ * ‖F z‖ ≤
          ((n : ℝ) / δ ^ 6) * (aj ^ 2 + ak ^ 2) * Rε z +
            (2 / δ ^ 6) * (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 * Rε z) := by
        have hsum_amgm : (aj + ak) * (∑ m : Fin n, ‖deriv (f m) z‖) ≤
            (n : ℝ) / 2 * (aj ^ 2 + ak ^ 2) + ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 := by
          rw [Finset.mul_sum]
          calc ∑ m : Fin n, (aj + ak) * ‖deriv (f m) z‖
              ≤ ∑ m : Fin n, ((aj ^ 2 + ak ^ 2) / 2 + ‖deriv (f m) z‖ ^ 2) :=
                Finset.sum_le_sum fun m _ ↦ by
                  nlinarith [sq_nonneg (aj - ‖deriv (f m) z‖), sq_nonneg (ak - ‖deriv (f m) z‖)]
            _ = (n : ℝ) / 2 * (aj ^ 2 + ak ^ 2) + ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]; ring
        have hmul_sum : (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * Rε z =
            ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 * Rε z := Finset.sum_mul ..
        calc ‖dz (koszulG f j k) z‖ * ‖F z‖
            ≤ (2 * ((aj + ak) * (∑ m : Fin n, ‖deriv (f m) z‖)) / δ ^ 6) * Rε z := by gcongr
          _ ≤ (2 * ((n : ℝ) / 2 * (aj ^ 2 + ak ^ 2) + ∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) / δ ^ 6) *
                Rε z := by gcongr
          _ = ((n : ℝ) / δ ^ 6) * (aj ^ 2 + ak ^ 2) * Rε z +
                (2 / δ ^ 6) * ((∑ m : Fin n, ‖deriv (f m) z‖ ^ 2) * Rε z) := by ring
          _ = _ := by rw [hmul_sum]
      have ht3 : ‖koszulG f j k z‖ * ‖deriv F z‖ ≤
          (1 / δ ^ 4) * ((aj ^ 2 + ak ^ 2) * Rε z / 2 + ‖deriv F z‖ ^ 2 / Rε z) := by
        have ham : (aj + ak) * ‖deriv F z‖ ≤
            (aj ^ 2 + ak ^ 2) * Rε z / 2 + ‖deriv F z‖ ^ 2 / Rε z := by
          have h1 : 0 ≤ (aj * Rε z - ‖deriv F z‖) ^ 2 + (ak * Rε z - ‖deriv F z‖) ^ 2 := by
            positivity
          have h2 : 0 ≤ ((aj * Rε z - ‖deriv F z‖) ^ 2 +
              (ak * Rε z - ‖deriv F z‖) ^ 2) / (2 * Rε z) := div_nonneg h1 (by positivity)
          have h3 : ((aj * Rε z - ‖deriv F z‖) ^ 2 + (ak * Rε z - ‖deriv F z‖) ^ 2) / (2 * Rε z) =
              (aj ^ 2 + ak ^ 2) * Rε z / 2 + ‖deriv F z‖ ^ 2 / Rε z - (aj + ak) * ‖deriv F z‖ := by
            field_simp [hRpos.ne']; ring
          linarith
        calc ‖koszulG f j k z‖ * ‖deriv F z‖
            ≤ ((aj + ak) / δ ^ 4) * ‖deriv F z‖ := by gcongr
          _ = (1 / δ ^ 4) * ((aj + ak) * ‖deriv F z‖) := by ring
          _ ≤ _ := by gcongr
      have hB_eq : B z = (1 / δ ^ 4) * (Rε z + (aj ^ 2 + ak ^ 2) * Rε z / 2) +
          (((n : ℝ) / δ ^ 6) * (aj ^ 2 + ak ^ 2) * Rε z +
            (2 / δ ^ 6) * (∑ m : Fin n, ‖deriv (f m) z‖ ^ 2 * Rε z)) +
          (1 / δ ^ 4) * ((aj ^ 2 + ak ^ 2) * Rε z / 2 + ‖deriv F z‖ ^ 2 / Rε z) := by
        simp only [B, aj, ak]; ring
      linarith
    have hB_cont : ContinuousOn B (closedBall 0 1) := by
      refine (((continuousOn_const.mul hR_cont).add
        ((continuousOn_const.mul
          ((((hf j).deriv isOpen_ball).continuousOn.mono hsub).norm.pow 2 |>.add
            ((((hf k).deriv isOpen_ball).continuousOn.mono hsub).norm.pow 2))).mul hR_cont)).add
        (continuousOn_const.mul (continuousOn_finsetSum _ fun m _ ↦ hfm_cont m))).add
        (continuousOn_const.mul hF'_cont)
    have hpiece_R : π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
        ∫ θ in (0 : ℝ)..(2 * π), Rε (polarPt r θ) ≤ Mε := by
      have hle : ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), Rε (polarPt r θ) ≤
          ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r * (2 * π * Mε) := by
        have hint_rhs : IntervalIntegrable
            (fun r : ℝ ↦ (-2 * Real.log r) * r * (2 * π * Mε)) volume 0 1 :=
          (((Real.continuous_mul_log.const_mul (-2)).continuousOn.mul
            (continuousOn_const (c := 2 * π * Mε))).congr fun r _ ↦ by
              dsimp only [Pi.mul_apply]; ring).intervalIntegrable_of_Icc zero_le_one
        refine intervalIntegral.integral_mono_on zero_le_one (hint_w hR_cont) hint_rhs
          fun r hr ↦ ?_
        have hlr : 0 ≤ (-2 * Real.log r) * r := by
          rcases eq_or_lt_of_le hr.1 with rfl | hrpos
          · simp
          · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
              (Real.log_nonpos hrpos.le hr.2)) hrpos.le
        exact mul_le_mul_of_nonneg_left (hR_mean r hr) hlr
      rw [intervalIntegral.integral_mul_const, integral_neg_two_log_mul_r] at hle
      have h1 : π⁻¹ * ((1 / 2) * (2 * π * Mε)) = Mε := by field_simp [Real.pi_ne_zero]
      exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq h1
    have hpiece_m : ∀ m : Fin n, π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
        ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) ≤ 8 * Mε := by
      intro m
      have hle : ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) ≤
          2⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π),
              (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on zero_le_one (hint_log (hfm_cont m))
          ((hint_log (hqm_cont m)).const_mul (2⁻¹ : ℝ)) fun r hr ↦ ?_
        have hlr : 0 ≤ (-Real.log r) * r := by
          rcases eq_or_lt_of_le hr.1 with rfl | hrpos
          · simp
          · exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hrpos.le hr.2)) hrpos.le
        have hinner : ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) ≤
            2⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
              (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on (by positivity)
            (((hfm_cont m).comp_continuous (continuous_polarPt_theta r)
              (hpol_mem r hr)).intervalIntegrable _ _)
            ((((hqm_cont m).comp_continuous (continuous_polarPt_theta r)
              (hpol_mem r hr)).const_mul (2⁻¹ : ℝ)).intervalIntegrable _ _)
            fun θ _ ↦ by
              have hnn : 0 ≤ ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ) :=
                div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
              linarith
        calc (-Real.log r) * r * ∫ θ in (0 : ℝ)..(2 * π),
                ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)
            ≤ (-Real.log r) * r * (2⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
                (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                  ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))) :=
              mul_le_mul_of_nonneg_left hinner hlr
          _ = _ := by ring
      have h2 : ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) =
          2 * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext r; ring
      rw [h2]
      have hgm := h_green_m m
      have h1 : π⁻¹ * (2 * (2⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π),
            (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
              ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)))) =
          2 * ((2 * π)⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π),
            (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
              ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))) := by
        field_simp [Real.pi_ne_zero]
      calc π⁻¹ * (2 * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))
          ≤ π⁻¹ * (2 * (2⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π),
                (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                  ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)))) := by gcongr
        _ = 2 * ((2 * π)⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π),
                (2 * ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                  ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))) := h1
        _ ≤ 2 * (4 * Mε) := by gcongr
        _ = 8 * Mε := by ring
    have hpiece_F : π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
        ∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ) ≤ 16 * Mε := by
      have hle : ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ) ≤
          ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π),
              (2 * ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint_log hF'_cont)
          (hint_log (hqm_cont j)) fun r hr ↦ ?_
        have hlr : 0 ≤ (-Real.log r) * r := by
          rcases eq_or_lt_of_le hr.1 with rfl | hrpos
          · simp
          · exact mul_nonneg (neg_nonneg.mpr (Real.log_nonpos hrpos.le hr.2)) hrpos.le
        refine mul_le_mul_of_nonneg_left ?_ hlr
        exact intervalIntegral.integral_mono_on (by positivity)
          ((hF'_cont.comp_continuous (continuous_polarPt_theta r)
            (hpol_mem r hr)).intervalIntegrable _ _)
          (((hqm_cont j).comp_continuous (continuous_polarPt_theta r)
            (hpol_mem r hr)).intervalIntegrable _ _)
          fun θ _ ↦ by
            have hnn : 0 ≤ 2 * ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) :=
              mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.sqrt_nonneg _)
            linarith
      have h2 : ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ) =
          2 * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext r; ring
      rw [h2]
      have hgj := h_green_m j
      have h1 : π⁻¹ * (2 * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π),
            (2 * ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
              ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))) =
          4 * ((2 * π)⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π),
            (2 * ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
              ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))) := by
        field_simp [Real.pi_ne_zero]; ring
      calc π⁻¹ * (2 * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))
          ≤ π⁻¹ * (2 * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π),
                (2 * ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                  ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))) := by gcongr
        _ = 4 * ((2 * π)⁻¹ * ∫ r in (0 : ℝ)..1, (-Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π),
                (2 * ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                  ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))) := h1
        _ ≤ 4 * (4 * Mε) := by gcongr
        _ = 16 * Mε := by ring
    have hIB : ‖I_val‖ ≤ π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
        ∫ θ in (0 : ℝ)..(2 * π), B (polarPt r θ) := by
      rw [hibp, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      gcongr
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      have hcont_H : ContinuousOn (fun z ↦ koszulG f j k z * F z +
          z * dz (fun w ↦ koszulG f j k w * F w) z) (closedBall 0 1) := by
        have hfd : ContinuousOn (fderiv ℝ (fun w ↦ koszulG f j k w * F w)) (closedBall 0 1) :=
          fun z hz ↦ ((hHc1.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).fderiv_right
            (m := (0 : ℕ)) (by norm_num)).continuousAt.continuousWithinAt
        have hdx_c : ContinuousOn (dx (fun w ↦ koszulG f j k w * F w)) (closedBall 0 1) :=
          (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.comp_continuousOn hfd
        have hdy_c : ContinuousOn (dy (fun w ↦ koszulG f j k w * F w)) (closedBall 0 1) :=
          (ContinuousLinearMap.apply ℝ ℂ (I : ℂ)).continuous.comp_continuousOn hfd
        exact (hHc1.continuousOn.mono hsub).add
          (continuousOn_id.mul ((hdx_c.sub (continuousOn_const.mul hdy_c)).div_const 2))
      have hint_norm : IntervalIntegrable (fun r : ℝ ↦
          ‖((-2 * Real.log r * r : ℝ) : ℂ) * ∫ θ in (0 : ℝ)..(2 * π),
            (koszulG f j k (polarPt r θ) * F (polarPt r θ) +
              polarPt r θ * dz (fun w ↦ koszulG f j k w * F w) (polarPt r θ))‖) volume 0 1 := by
        have hlog : ContinuousOn (fun r : ℝ ↦ ((-2 * (r * Real.log r) : ℝ) : ℂ)) (Icc 0 1) :=
          (Complex.continuous_ofReal.comp
            (Real.continuous_mul_log.const_mul (-2))).continuousOn
        have hc := continuousOn_polar_circleMean hcont_H
        exact ((hlog.mul hc).congr fun r _ ↦ by
          dsimp only [Pi.mul_apply]; push_cast; ring).norm.intervalIntegrable_of_Icc zero_le_one
      refine intervalIntegral.integral_mono_on zero_le_one hint_norm (hint_w hB_cont) fun r hr ↦ ?_
      have hlr : 0 ≤ (-2 * Real.log r) * r := by
        rcases eq_or_lt_of_le hr.1 with rfl | hrpos
        · simp
        · exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num)
            (Real.log_nonpos hrpos.le hr.2)) hrpos.le
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      refine mul_le_mul_of_nonneg_left ?_ hlr
      refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans ?_
      exact intervalIntegral.integral_mono_on (by positivity)
        ((hcont_H.comp_continuous (continuous_polarPt_theta r)
          (hpol_mem r hr)).norm.intervalIntegrable _ _)
        ((hB_cont.comp_continuous (continuous_polarPt_theta r)
          (hpol_mem r hr)).intervalIntegrable _ _)
        fun θ _ ↦ hpt_bd (polarPt r θ) (hpol_mem r hr θ)
    have hB_exp : π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), B (polarPt r θ) =
        (1 / δ ^ 4) * (π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), Rε (polarPt r θ)) +
        (1 / δ ^ 4 + (n : ℝ) / δ ^ 6) *
          ((π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
           (π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f k) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))) +
        (2 / δ ^ 6) * ∑ m : Fin n,
          (π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
        (1 / δ ^ 4) * (π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) := by
      have hinner : ∀ r ∈ Icc (0 : ℝ) 1,
          ∫ θ in (0 : ℝ)..(2 * π), B (polarPt r θ) =
          (1 / δ ^ 4) * (∫ θ in (0 : ℝ)..(2 * π), Rε (polarPt r θ)) +
          (1 / δ ^ 4 + (n : ℝ) / δ ^ 6) *
            ((∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
             (∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f k) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))) +
          (2 / δ ^ 6) * (∑ m : Fin n,
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
          (1 / δ ^ 4) *
            (∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) := by
        intro r hr
        have hI_R : IntervalIntegrable (fun θ ↦ Rε (polarPt r θ)) volume 0 (2 * π) :=
          (hR_cont.comp_continuous (continuous_polarPt_theta r)
            (hpol_mem r hr)).intervalIntegrable _ _
        have hI_m : ∀ m : Fin n, IntervalIntegrable
            (fun θ ↦ ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) volume 0 (2 * π) :=
          fun m ↦ ((hfm_cont m).comp_continuous (continuous_polarPt_theta r)
            (hpol_mem r hr)).intervalIntegrable _ _
        have hI_sum : IntervalIntegrable
            (fun θ ↦ ∑ m : Fin n, ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))
            volume 0 (2 * π) := by
          convert IntervalIntegrable.sum Finset.univ fun m _ ↦ hI_m m using 1
          ext θ; simp
        have hI_F : IntervalIntegrable (fun θ ↦ ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ))
            volume 0 (2 * π) :=
          (hF'_cont.comp_continuous (continuous_polarPt_theta r)
            (hpol_mem r hr)).intervalIntegrable _ _
        have hB_rw : (fun θ ↦ B (polarPt r θ)) = fun θ ↦
            ((1 / δ ^ 4) * Rε (polarPt r θ) +
              (1 / δ ^ 4 + (n : ℝ) / δ ^ 6) *
                (‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ) +
                  ‖deriv (f k) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))) +
            (2 / δ ^ 6) * (∑ m : Fin n, ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
            (1 / δ ^ 4) * (‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) := by
          funext θ; simp only [B]; ring
        rw [hB_rw, intervalIntegral.integral_add
          (((hI_R.const_mul _).add (((hI_m j).add (hI_m k)).const_mul _)).add
            (hI_sum.const_mul _)) (hI_F.const_mul _),
          intervalIntegral.integral_add
            ((hI_R.const_mul _).add (((hI_m j).add (hI_m k)).const_mul _))
            (hI_sum.const_mul _),
          intervalIntegral.integral_add (hI_R.const_mul _) (((hI_m j).add (hI_m k)).const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hI_m j) (hI_m k),
          intervalIntegral.integral_finsetSum fun m _ ↦ hI_m m]
      have hcongr := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := 1)
        fun r hr ↦ congrArg ((-2 * Real.log r) * r * ·)
          (hinner r (by rwa [uIcc_of_le zero_le_one] at hr))
      rw [hcongr]
      have hIR := hint_w hR_cont
      have hIm : ∀ m : Fin n, IntervalIntegrable (fun r : ℝ ↦ (-2 * Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) volume 0 1 :=
        fun m ↦ hint_w (hfm_cont m)
      have hIm_sum : IntervalIntegrable (fun r : ℝ ↦ ∑ m : Fin n, (-2 * Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))
          volume 0 1 := by
        convert IntervalIntegrable.sum Finset.univ fun m _ ↦ hIm m using 1
        ext r; simp
      have hIF := hint_w hF'_cont
      have hsplit : (fun r : ℝ ↦ (-2 * Real.log r) * r *
          ((1 / δ ^ 4) * (∫ θ in (0 : ℝ)..(2 * π), Rε (polarPt r θ)) +
          (1 / δ ^ 4 + (n : ℝ) / δ ^ 6) *
            ((∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
             (∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f k) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))) +
          (2 / δ ^ 6) * (∑ m : Fin n,
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
          (1 / δ ^ 4) *
            (∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)))) =
          fun r : ℝ ↦
            (((1 / δ ^ 4) * ((-2 * Real.log r) * r * ∫ θ in (0 : ℝ)..(2 * π), Rε (polarPt r θ)) +
              (1 / δ ^ 4 + (n : ℝ) / δ ^ 6) *
                (((-2 * Real.log r) * r *
                    ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f j) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) +
                 ((-2 * Real.log r) * r *
                    ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f k) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)))) +
            (2 / δ ^ 6) * ∑ m : Fin n, ((-2 * Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ))) +
            (1 / δ ^ 4) * ((-2 * Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), ‖deriv F (polarPt r θ)‖ ^ 2 / Rε (polarPt r θ)) := by
        funext r
        have hsum_eq : (-2 * Real.log r) * r * ((2 / δ ^ 6) * ∑ m : Fin n,
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) =
            (2 / δ ^ 6) * ∑ m : Fin n, ((-2 * Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) := by
          rw [← mul_assoc, mul_comm ((-2 * Real.log r) * r), mul_assoc, Finset.mul_sum]
        rw [mul_add, mul_add, mul_add, hsum_eq]; ring
      rw [hsplit, intervalIntegral.integral_add
        (((hIR.const_mul _).add (((hIm j).add (hIm k)).const_mul _)).add
          (hIm_sum.const_mul _)) (hIF.const_mul _),
        intervalIntegral.integral_add
          ((hIR.const_mul _).add (((hIm j).add (hIm k)).const_mul _))
          (hIm_sum.const_mul _),
        intervalIntegral.integral_add (hIR.const_mul _) (((hIm j).add (hIm k)).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hIm j) (hIm k),
        intervalIntegral.integral_finsetSum fun m _ ↦ hIm m]
      have hpi_sum : π⁻¹ * ((2 / δ ^ 6) * ∑ m : Fin n, ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
          ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) =
          (2 / δ ^ 6) * ∑ m : Fin n, (π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
            ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) := by
        rw [← mul_assoc, mul_comm π⁻¹, mul_assoc, Finset.mul_sum]
      rw [mul_add, mul_add, mul_add, hpi_sum]
      ring
    have hsum_m : ∑ m : Fin n, (π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
        ∫ θ in (0 : ℝ)..(2 * π), ‖deriv (f m) (polarPt r θ)‖ ^ 2 * Rε (polarPt r θ)) ≤
        (n : ℝ) * (8 * Mε) := by
      calc _ ≤ ∑ _m : Fin n, (8 * Mε) := Finset.sum_le_sum fun m _ ↦ hpiece_m m
        _ = (n : ℝ) * (8 * Mε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfin : ‖I_val‖ ≤ wolffConst n δ * Mε := by
      calc ‖I_val‖ ≤ π⁻¹ * ∫ r in (0 : ℝ)..1, (-2 * Real.log r) * r *
              ∫ θ in (0 : ℝ)..(2 * π), B (polarPt r θ) := hIB
        _ ≤ (1 / δ ^ 4) * Mε + (1 / δ ^ 4 + (n : ℝ) / δ ^ 6) * (8 * Mε + 8 * Mε) +
              (2 / δ ^ 6) * ((n : ℝ) * (8 * Mε)) + (1 / δ ^ 4) * (16 * Mε) := by
            rw [hB_exp]
            have h1 := mul_le_mul_of_nonneg_left hpiece_R (by positivity : 0 ≤ 1 / δ ^ 4)
            have h2 := mul_le_mul_of_nonneg_left (add_le_add (hpiece_m j) (hpiece_m k))
              (by positivity : 0 ≤ 1 / δ ^ 4 + (n : ℝ) / δ ^ 6)
            have h3 := mul_le_mul_of_nonneg_left hsum_m (by positivity : 0 ≤ 2 / δ ^ 6)
            have h4 := mul_le_mul_of_nonneg_left hpiece_F (by positivity : 0 ≤ 1 / δ ^ 4)
            linarith
        _ = wolffConst n δ * Mε := by simp only [wolffConst]; ring
    exact hfin.trans (mul_le_mul_of_nonneg_left hMε_le hCW0)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hCWpos : 0 < wolffConst n δ := by unfold wolffConst; positivity
  have h1 := h_eps (η / wolffConst n δ) (div_pos hη hCWpos)
  have h2 : wolffConst n δ * (∫ θ, ‖F (eCircle θ)‖ ∂μC + η / wolffConst n δ) =
      wolffConst n δ * ∫ θ, ‖F (eCircle θ)‖ ∂μC + η := by
    field_simp [hCWpos.ne']
  linarith

end DiskWolff

end Complex
