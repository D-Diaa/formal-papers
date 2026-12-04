module

public import PaperLib.NumericalAnalysis.BoundaryElement.AngularModes
public import PaperLib.NumericalAnalysis.BoundaryElement.HelmholtzKernel

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Planar Helmholtz Graf Addition Theorem and QBX Multipole Expansions

Reusable infrastructure for 2D Helmholtz boundary integral equations and Quadrature by Expansion
(QBX) on `EuclideanSpace ℝ (Fin 2)` ($\Delta u + k^2 u = 0$), building on
`PaperLib.NumericalAnalysis.BoundaryElement.AngularModes` and
`PaperLib.NumericalAnalysis.BoundaryElement.HelmholtzKernel`.

## Main declarations

* `BoundaryElement.outgoingHelmholtzMultipole_neg`: parity reflection
  `outgoingHelmholtzMultipole n k (-z) = (-1)^n * outgoingHelmholtzMultipole n k z`.
* `BoundaryElement.outgoingHelmholtzMultipole_sub_hasSum`,
  `BoundaryElement.outgoingHelmholtzMultipole_sub_hasSum_center`,
  `BoundaryElement.outgoingHelmholtzMultipole_sub_left_hasSum_center`: Graf addition theorem for
  general integer-order outgoing cylindrical wavefunctions centered at `0` and at arbitrary
  `c : EuclideanSpace ℝ (Fin 2)`.
* `BoundaryElement.hankelH1Int_zero_norm_sub_hasSum`,
  `BoundaryElement.helmholtzSingleKernel_hasSum`,
  `BoundaryElement.hankelH1Int_one_normal_hasSum`,
  `BoundaryElement.helmholtzDoubleKernel_hasSum`: Graf expansions for the single-layer and
  normal-derivative double-layer Helmholtz kernels.
* `BoundaryElement.intervalIntegral_hankelH1Int_zero_hasSum`,
  `BoundaryElement.intervalIntegral_hankelH1Int_one_normal_hasSum`,
  `BoundaryElement.helmholtzSingleLayerPotential_hasSum_qbx`,
  `BoundaryElement.helmholtzDoubleLayerPotential_hasSum_qbx`: termwise integral interchange for
  `IntervalIntegrable` densities on compact curves, yielding convergent QBX local cylindrical
  expansions of `helmholtzSingleLayerPotential` and `helmholtzDoubleLayerPotential`.
* `BoundaryElement.hankelH1Int_zero_norm_sub_witness`,
  `BoundaryElement.intervalIntegral_hankelH1Int_zero_circle_witness`,
  `BoundaryElement.helmholtzSingleLayerPotential_qbx_witness`,
  `BoundaryElement.helmholtzDoubleLayerPotential_qbx_witness`: concrete non-vacuity witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open Real (besselJ besselYInt besselYSingularNat besselYSeriesNat eulerMascheroniConstant)
open Complex (hankelH1Int)
open Elasticity (outgoingHelmholtzMultipole polarPhasor)
open Laplacian (laplacian)
open PaperLib.BoundaryElement
open scoped ContDiff Interval Real RealInnerProductSpace Topology

namespace BoundaryElement

local notation "R2" => EuclideanSpace ℝ (Fin 2)
local notation "e0" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e1" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-! ### Section 1: Graf Addition Theorems for Outgoing Helmholtz Multipoles -/

section GrafAddition

private lemma euclideanFin2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private noncomputable def coordPartial (j : Fin 2) (f : R2 → ℂ) (x : R2) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

private lemma fderiv_apply_eq_coordPartial (f : R2 → ℂ) (x v : R2) :
    fderiv ℝ f x v = (v 0 : ℂ) * coordPartial 0 f x + (v 1 : ℂ) * coordPartial 1 f x := by
  have hv : v = v 0 • e0 + v 1 • e1 := euclideanFin2_ext (by simp) (by simp)
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, coordPartial, coordPartial]

private lemma laplacian_eq_coordPartial {f : R2 → ℂ} {x : R2} (hf : ContDiffAt ℝ 2 f x) :
    laplacian f x =
      coordPartial 0 (coordPartial 0 f) x + coordPartial 1 (coordPartial 1 f) x := by
  have hdf := (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have heval (j : Fin 2) : fderiv ℝ (coordPartial j f) x (EuclideanSpace.single j 1) =
      (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1)) (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fun y ↦ fderiv ℝ f y (EuclideanSpace.single j 1)) x _ = _
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]; simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, coordPartial, heval]

private lemma wirtinger_outgoingHelmholtzMultipole (n : ℤ) {k : ℝ} (hk : 0 < k) {w : R2}
    (hw : w ≠ 0) :
    wirtingerPlus (outgoingHelmholtzMultipole n k) w =
      -(k : ℂ) * outgoingHelmholtzMultipole (n + 1) k w ∧
    wirtingerMinus (outgoingHelmholtzMultipole n k) w =
      (k : ℂ) * outgoingHelmholtzMultipole (n - 1) k w := by
  have hpos := norm_pos_iff.mpr hw; have hkr := mul_pos hk hpos
  have hwC : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hp_ne := Elasticity.polarPhasor_ne_zero hw
  have hZ_diff : DifferentiableAt ℝ (fun r ↦ hankelH1Int n (k * r)) ‖w‖ :=
    ((Complex.contDiffAt_hankelH1Int n hkr).differentiableAt (by norm_num)).comp ‖w‖
      (differentiableAt_id.const_mul k)
  have hdZ : deriv (fun r ↦ hankelH1Int n (k * r)) ‖w‖ =
      (k : ℂ) * deriv (hankelH1Int n) (k * ‖w‖) := by
    have hd := ((Complex.contDiffAt_hankelH1Int n hkr).differentiableAt (by norm_num)).hasDerivAt
    exact (((hd.scomp ‖w‖ ((hasDerivAt_id' ‖w‖).const_mul k)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv).trans (by simp [Complex.real_smul])
  have h_eq : outgoingHelmholtzMultipole n k =
      Elasticity.cylindricalMultipole (fun r ↦ hankelH1Int n (k * r)) n :=
    funext (Elasticity.outgoingHelmholtzMultipole_def n k)
  have hf0 : fderiv ℝ (outgoingHelmholtzMultipole n k) w e0 =
      (deriv (fun r ↦ hankelH1Int n (k * r)) ‖w‖ / (‖w‖ : ℂ)) * (w 0 : ℂ) * polarPhasor w ^ n +
        (Complex.I * (n : ℂ) / (‖w‖ ^ 2 : ℂ)) * (-(w 1 : ℂ)) *
          outgoingHelmholtzMultipole n k w := by
    rw [h_eq, Elasticity.fderiv_cylindricalMultipole_apply n hw hZ_diff]; simp
  have hf1 : fderiv ℝ (outgoingHelmholtzMultipole n k) w e1 =
      (deriv (fun r ↦ hankelH1Int n (k * r)) ‖w‖ / (‖w‖ : ℂ)) * (w 1 : ℂ) * polarPhasor w ^ n +
        (Complex.I * (n : ℂ) / (‖w‖ ^ 2 : ℂ)) * (w 0 : ℂ) *
          outgoingHelmholtzMultipole n k w := by
    rw [h_eq, Elasticity.fderiv_cylindricalMultipole_apply n hw hZ_diff]; simp
  have hpp : (w 0 : ℂ) + Complex.I * (w 1 : ℂ) = (‖w‖ : ℂ) * polarPhasor w := by
    rw [Elasticity.polarPhasor_of_ne_zero hw]; field_simp [hwC]
  have hpm : (w 0 : ℂ) - Complex.I * (w 1 : ℂ) = (‖w‖ : ℂ) * (polarPhasor w)⁻¹ := by
    rw [← Elasticity.star_polarPhasor w, Complex.star_def, Elasticity.polarPhasor_of_ne_zero hw]
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    field_simp [hwC]; ring
  constructor
  · rw [wirtingerPlus_def, hf0, hf1, hdZ, (Complex.hasDerivAt_hankelH1Int n hkr).deriv,
      Elasticity.outgoingHelmholtzMultipole_def, Elasticity.outgoingHelmholtzMultipole_def]
    simp only [Elasticity.cylindricalMultipole_apply, zpow_add₀ hp_ne, zpow_one]; push_cast
    field_simp [hwC, hkC]
    linear_combination -((k : ℂ) * (‖w‖ : ℂ) * hankelH1Int (n + 1) (k * ‖w‖)) * hpp +
      ((n : ℂ) * hankelH1Int n (k * ‖w‖) * (w 0 : ℂ)) * Complex.I_sq
  · rw [wirtingerMinus_def, hf0, hf1, hdZ, (Complex.hasDerivAt_hankelH1Int_sub_div n hkr).deriv,
      Elasticity.outgoingHelmholtzMultipole_def, Elasticity.outgoingHelmholtzMultipole_def]
    simp only [Elasticity.cylindricalMultipole_apply, zpow_sub₀ hp_ne, zpow_one, div_eq_mul_inv]
    push_cast; field_simp [hwC, hkC, hp_ne]
    linear_combination ((k : ℂ) * (‖w‖ : ℂ) * hankelH1Int (n - 1) (k * ‖w‖) * polarPhasor w) *
        hpm - ((n : ℂ) * hankelH1Int n (k * ‖w‖) * (w 0 : ℂ) * polarPhasor w) * Complex.I_sq +
      ((k : ℂ) * hankelH1Int (n - 1) (k * ‖w‖) * (‖w‖ : ℂ) ^ 2) * mul_inv_cancel₀ hp_ne

private lemma sub_ne_zero_of_mem_ball {y z : R2} (hz : z ∈ Metric.ball 0 ‖y‖) : y - z ≠ 0 :=
  fun h0 ↦ by rw [sub_eq_zero] at h0; subst h0; simp at hz

private lemma fderiv_comp_sub_left {g : R2 → ℂ} {y z : R2} (hg : DifferentiableAt ℝ g (y - z)) :
    fderiv ℝ (fun w ↦ g (y - w)) z = -(fderiv ℝ g (y - z)) := by
  have hsub : HasFDerivAt (fun w : R2 ↦ y - w) (-ContinuousLinearMap.id ℝ R2) z :=
    ((hasFDerivAt_const y z).fun_sub (hasFDerivAt_id z)).congr_fderiv (by ext v; simp)
  have hd : HasFDerivAt (fun w ↦ g (y - w))
      ((fderiv ℝ g (y - z)).comp (-ContinuousLinearMap.id ℝ R2)) z :=
    (hg.hasFDerivAt.comp z hsub).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  rw [hd.fderiv]; ext v; simp

private lemma contDiffOn_comp_sub_left {g : R2 → ℂ} {y : R2}
    (hg : ∀ w ∈ Metric.ball 0 ‖y‖, ContDiffAt ℝ ∞ g (y - w)) :
    ContDiffOn ℝ ∞ (fun w ↦ g (y - w)) (Metric.ball 0 ‖y‖) := fun w hw ↦
  ((hg w hw).comp w (contDiffAt_const.sub contDiffAt_id)).contDiffWithinAt

private lemma laplacian_comp_sub_left {g : R2 → ℂ} {y z : R2} (hz : z ∈ Metric.ball 0 ‖y‖)
    (hg : ∀ w ∈ Metric.ball 0 ‖y‖, ContDiffAt ℝ ∞ g (y - w)) :
    laplacian (fun w ↦ g (y - w)) z = laplacian g (y - z) := by
  have hcd_cg (j : Fin 2) : ContDiffAt ℝ ∞ (coordPartial j g) (y - z) := by
    change ContDiffAt ℝ ∞ ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)) ∘
      fderiv ℝ g) (y - z)
    exact (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp
      (y - z) ((hg z hz).fderiv_right (m := ∞) (by simp))
  have h2 (j : Fin 2) :
      coordPartial j (coordPartial j (fun u ↦ g (y - u))) z = coordPartial j (coordPartial j g)
        (y - z) := by
    have hev : coordPartial j (fun u ↦ g (y - u)) =ᶠ[𝓝 z] fun u ↦ -coordPartial j g (y - u) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball 0 ‖y‖, Metric.isOpen_ball.mem_nhds hz,
        fun w hw ↦ by
          rw [coordPartial, fderiv_comp_sub_left ((hg w hw).differentiableAt (by simp))]; rfl⟩
    have hsub : HasFDerivAt (fun u : R2 ↦ y - u) (-ContinuousLinearMap.id ℝ R2) z :=
      ((hasFDerivAt_const y z).fun_sub (hasFDerivAt_id z)).congr_fderiv (by ext v; simp)
    have hneg : HasFDerivAt (fun u ↦ -coordPartial j g (y - u))
        (-(-(fderiv ℝ (coordPartial j g) (y - z)))) z :=
      (((hcd_cg j).differentiableAt (by simp)).hasFDerivAt.comp z hsub).neg.congr_fderiv
        (by ext v; simp)
    rw [coordPartial, hev.fderiv_eq, hneg.fderiv]; simp [coordPartial]
  rw [laplacian_eq_coordPartial (((contDiffOn_comp_sub_left hg).contDiffAt
      (Metric.isOpen_ball.mem_nhds hz)).of_le (by simp)),
    laplacian_eq_coordPartial ((hg z hz).of_le (by simp)), h2 0, h2 1]

private lemma wirtinger_iter_outgoingHelmholtzMultipole_sub (n : ℤ) {k : ℝ} (hk : 0 < k)
    {y : R2} : ∀ p : ℕ, ∀ w ∈ Metric.ball 0 ‖y‖,
      (wirtingerPlus^[p] (fun z ↦ outgoingHelmholtzMultipole n k (y - z))) w =
        (k : ℂ) ^ p * outgoingHelmholtzMultipole (n + p) k (y - w) ∧
      (wirtingerMinus^[p] (fun z ↦ outgoingHelmholtzMultipole n k (y - z))) w =
        (-(k : ℂ)) ^ p * outgoingHelmholtzMultipole (n - p) k (y - w) := by
  intro p; induction p with
  | zero => intro w _; simp
  | succ p ih =>
    intro w hw; have hsub_ne := sub_ne_zero_of_mem_ball hw
    have hdiff (m : ℤ) : DifferentiableAt ℝ (outgoingHelmholtzMultipole m k) (y - w) :=
      (Elasticity.contDiffAt_outgoingHelmholtzMultipole m hk hsub_ne).differentiableAt (by simp)
    have hdiff_sub (m : ℤ) :
        DifferentiableAt ℝ (fun u ↦ outgoingHelmholtzMultipole m k (y - u)) w :=
      (hdiff m).comp w ((differentiableAt_const y).sub differentiableAt_id)
    have hev_p : (wirtingerPlus^[p] (fun z ↦ outgoingHelmholtzMultipole n k (y - z))) =ᶠ[𝓝 w]
        fun u ↦ (k : ℂ) ^ p * outgoingHelmholtzMultipole (n + p) k (y - u) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball 0 ‖y‖, Metric.isOpen_ball.mem_nhds hw, fun u hu ↦ (ih u hu).1⟩
    have hev_m : (wirtingerMinus^[p] (fun z ↦ outgoingHelmholtzMultipole n k (y - z))) =ᶠ[𝓝 w]
        fun u ↦ (-(k : ℂ)) ^ p * outgoingHelmholtzMultipole (n - p) k (y - u) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Metric.ball 0 ‖y‖, Metric.isOpen_ball.mem_nhds hw, fun u hu ↦ (ih u hu).2⟩
    constructor
    · rw [Function.iterate_succ_apply', wirtingerPlus_def, hev_p.fderiv_eq,
        fderiv_const_mul (hdiff_sub _)]; simp only [smul_apply, smul_eq_mul]
      have hw1 : wirtingerPlus (fun u ↦ outgoingHelmholtzMultipole (n + p) k (y - u)) w =
          (k : ℂ) * outgoingHelmholtzMultipole (n + (p + 1 : ℕ)) k (y - w) := by
        simp only [wirtingerPlus_def, fderiv_comp_sub_left (hdiff (n + p)), neg_apply]
        rw [show -(fderiv ℝ (outgoingHelmholtzMultipole (n + ↑p) k) (y - w) e0) + Complex.I *
            -(fderiv ℝ (outgoingHelmholtzMultipole (n + ↑p) k) (y - w) e1) =
              -wirtingerPlus (outgoingHelmholtzMultipole (n + ↑p) k) (y - w) by
                simp [wirtingerPlus_def]; ring,
          (wirtinger_outgoingHelmholtzMultipole (n + p) hk hsub_ne).1]; push_cast; ring_nf
      rw [mul_left_comm Complex.I ((k : ℂ) ^ p), ← mul_add, ← wirtingerPlus_def, hw1, pow_succ']
      ring
    · rw [Function.iterate_succ_apply', wirtingerMinus_def, hev_m.fderiv_eq,
        fderiv_const_mul (hdiff_sub _)]; simp only [smul_apply, smul_eq_mul]
      have hw2 : wirtingerMinus (fun u ↦ outgoingHelmholtzMultipole (n - p) k (y - u)) w =
          -(k : ℂ) * outgoingHelmholtzMultipole (n - (p + 1 : ℕ)) k (y - w) := by
        simp only [wirtingerMinus_def, fderiv_comp_sub_left (hdiff (n - p)), neg_apply]
        rw [show -(fderiv ℝ (outgoingHelmholtzMultipole (n - ↑p) k) (y - w) e0) - Complex.I *
            -(fderiv ℝ (outgoingHelmholtzMultipole (n - ↑p) k) (y - w) e1) =
              -wirtingerMinus (outgoingHelmholtzMultipole (n - ↑p) k) (y - w) by
                simp [wirtingerMinus_def]; ring,
          (wirtinger_outgoingHelmholtzMultipole (n - p) hk hsub_ne).2]; push_cast; ring_nf
      rw [mul_left_comm Complex.I ((-(k : ℂ)) ^ p), ← mul_sub, ← wirtingerMinus_def, hw2,
        pow_succ']; ring

private lemma helmholtzModeCoeff_outgoingHelmholtzMultipole_sub (n m : ℤ) {k : ℝ} (hk : 0 < k)
    {y : R2} (hy : y ≠ 0) :
    helmholtzModeCoeff k m (fun z ↦ outgoingHelmholtzMultipole n k (y - z)) =
      outgoingHelmholtzMultipole (n + m) k y := by
  have h0 : (0 : R2) ∈ Metric.ball 0 ‖y‖ := by simp [norm_pos_iff.mpr hy]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  rw [helmholtzModeCoeff_def]; split_ifs with hm
  · obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have h := (wirtinger_iter_outgoingHelmholtzMultipole_sub n hk p 0 h0).1
    simp only [sub_zero, Int.toNat_natCast, zpow_natCast] at h ⊢
    rw [h, inv_mul_cancel_left₀ (pow_ne_zero p hkC)]
  · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have h := (wirtinger_iter_outgoingHelmholtzMultipole_sub n hk p 0 h0).2
    simp only [sub_zero, show m = -(p : ℤ) by omega, neg_neg, Int.toNat_natCast,
      zpow_natCast] at h ⊢
    rw [h, inv_mul_cancel_left₀ (pow_ne_zero p (neg_ne_zero.mpr hkC)), sub_eq_add_neg]

/-- Polar phasor reflection `Elasticity.polarPhasor (-z) = -Elasticity.polarPhasor z`. -/
lemma polarPhasor_neg (z : EuclideanSpace ℝ (Fin 2)) : polarPhasor (-z) = -polarPhasor z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [Elasticity.polarPhasor_of_ne_zero hnz, Elasticity.polarPhasor_of_ne_zero hz, norm_neg]
    simp only [PiLp.neg_apply, Complex.ofReal_neg]; ring

/-- **Parity reflection** of outgoing cylindrical Helmholtz multipoles:
`outgoingHelmholtzMultipole n k (-z) = (-1)^n * outgoingHelmholtzMultipole n k z`. -/
theorem outgoingHelmholtzMultipole_neg (n : ℤ) (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.outgoingHelmholtzMultipole n k (-z) =
      (-1 : ℂ) ^ n * Elasticity.outgoingHelmholtzMultipole n k z := by
  rw [Elasticity.outgoingHelmholtzMultipole_def, Elasticity.outgoingHelmholtzMultipole_def,
    Elasticity.cylindricalMultipole_apply, Elasticity.cylindricalMultipole_apply, norm_neg,
    polarPhasor_neg, show (-polarPhasor z) = (-1 : ℂ) * polarPhasor z by ring, mul_zpow]
  ring

/-- **Graf addition theorem** for the general outgoing cylindrical Helmholtz multipole
`Elasticity.outgoingHelmholtzMultipole n k (y - x)` centered at `0` when `‖x‖ < ‖y‖` (`k > 0`). -/
theorem outgoingHelmholtzMultipole_sub_hasSum (n : ℤ) {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : ‖x‖ < ‖y‖) :
    HasSum (fun m : ℤ ↦ Elasticity.outgoingHelmholtzMultipole (n + m) k y *
      ((Real.besselJ m (k * ‖x‖) : ℂ) * star (Elasticity.polarPhasor x ^ m)))
      (Elasticity.outgoingHelmholtzMultipole n k (y - x)) := by
  have hy : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxy; linarith [norm_nonneg x]
  have hf_cd : ContDiffOn ℝ ∞ (fun z ↦ outgoingHelmholtzMultipole n k (y - z))
      (Metric.ball 0 ‖y‖) :=
    contDiffOn_comp_sub_left fun w hw ↦
      Elasticity.contDiffAt_outgoingHelmholtzMultipole n hk (sub_ne_zero_of_mem_ball hw)
  have hf_helm : ∀ z ∈ Metric.ball 0 ‖y‖,
      laplacian (fun w ↦ outgoingHelmholtzMultipole n k (y - w)) z +
        (k : ℂ) ^ 2 * outgoingHelmholtzMultipole n k (y - z) = 0 := fun z hz ↦ by
    rw [laplacian_comp_sub_left hz fun w hw ↦
      Elasticity.contDiffAt_outgoingHelmholtzMultipole n hk (sub_ne_zero_of_mem_ball hw)]
    exact Elasticity.laplacian_outgoingHelmholtzMultipole_add_sq_eq_zero n hk
      (sub_ne_zero_of_mem_ball hz)
  simpa [helmholtzModeCoeff_outgoingHelmholtzMultipole_sub n _ hk hy] using
    hasSum_circleFourierMode_of_contDiffOn hk (norm_pos_iff.mpr hy) hf_cd hf_helm
      (by simpa [Metric.mem_ball] using hxy)

/-- **Center-shifted Graf addition theorem** for `outgoingHelmholtzMultipole n k (y - w)`
around an arbitrary expansion center `c` satisfying `‖w - c‖ < ‖y - c‖` (`k > 0`). -/
theorem outgoingHelmholtzMultipole_sub_hasSum_center (n : ℤ) {k : ℝ} (hk : 0 < k)
    {c w y : EuclideanSpace ℝ (Fin 2)} (hwyc : ‖w - c‖ < ‖y - c‖) :
    HasSum (fun m : ℤ ↦ Elasticity.outgoingHelmholtzMultipole (n + m) k (y - c) *
      ((Real.besselJ m (k * ‖w - c‖) : ℂ) * star (Elasticity.polarPhasor (w - c) ^ m)))
      (Elasticity.outgoingHelmholtzMultipole n k (y - w)) := by
  have h := outgoingHelmholtzMultipole_sub_hasSum n hk hwyc
  rwa [show (y - c) - (w - c) = y - w by abel] at h

/-- **Center-shifted Graf addition theorem** for `outgoingHelmholtzMultipole n k (w - y)`
matching `(-1)^n ∑_{m ∈ ℤ} H_{n+m}^{(1)}(k‖y-c‖) e^{i(n+m)θ(y-c)} J_m(k‖w-c‖) e^{-imθ(w-c)}`. -/
theorem outgoingHelmholtzMultipole_sub_left_hasSum_center (n : ℤ) {k : ℝ} (hk : 0 < k)
    {c w y : EuclideanSpace ℝ (Fin 2)} (hwyc : ‖w - c‖ < ‖y - c‖) :
    HasSum (fun m : ℤ ↦ (-1 : ℂ) ^ n *
      (Elasticity.outgoingHelmholtzMultipole (n + m) k (y - c) *
        ((Real.besselJ m (k * ‖w - c‖) : ℂ) * star (Elasticity.polarPhasor (w - c) ^ m))))
      (Elasticity.outgoingHelmholtzMultipole n k (w - y)) := by
  rw [show w - y = -(y - w) by abel, outgoingHelmholtzMultipole_neg]
  exact (outgoingHelmholtzMultipole_sub_hasSum_center n hk hwyc).mul_left ((-1 : ℂ) ^ n)

/-- **Graf addition theorem for the zeroth-order Hankel fundamental kernel**
`H_0^{(1)}(k ‖y - x‖)` when `‖x‖ < ‖y‖` and `0 < k`. -/
theorem hankelH1Int_zero_norm_sub_hasSum {k : ℝ} (hk : 0 < k)
    {x y : EuclideanSpace ℝ (Fin 2)} (hxy : ‖x‖ < ‖y‖) :
    HasSum (fun m : ℤ ↦ Elasticity.outgoingHelmholtzMultipole m k y *
      ((Real.besselJ m (k * ‖x‖) : ℂ) * star (Elasticity.polarPhasor x ^ m)))
      (Complex.hankelH1Int 0 (k * ‖y - x‖)) := by
  have h := outgoingHelmholtzMultipole_sub_hasSum 0 hk hxy
  rw [Elasticity.outgoingHelmholtzMultipole_def, Elasticity.cylindricalMultipole_apply, zpow_zero,
    mul_one] at h; simpa only [zero_add] using h

/-- **Graf addition theorem for the 2D outgoing Helmholtz single-layer kernel**
`helmholtzSingleKernel k w y` centered at `c` when `‖w - c‖ < ‖y - c‖` (`k > 0`). -/
theorem helmholtzSingleKernel_hasSum {k : ℝ} (hk : 0 < k)
    {c w y : EuclideanSpace ℝ (Fin 2)} (hwyc : ‖w - c‖ < ‖y - c‖) :
    HasSum (fun m : ℤ ↦ (Complex.I / 4) * Elasticity.outgoingHelmholtzMultipole m k (y - c) *
      ((Real.besselJ m (k * ‖w - c‖) : ℂ) * star (Elasticity.polarPhasor (w - c) ^ m)))
      (helmholtzSingleKernel k w y) := by
  have h := (hankelH1Int_zero_norm_sub_hasSum hk hwyc).mul_left (Complex.I / 4)
  rw [show (y - c) - (w - c) = -(w - y) by abel, norm_neg, ← helmholtzSingleKernel_def] at h
  refine h.congr_fun fun m ↦ by ring

private lemma fderiv_outgoingHelmholtzMultipole_eq (m : ℤ) {k : ℝ} (hk : 0 < k) {y : R2}
    (hy : y ≠ 0) (ν : R2) : fderiv ℝ (outgoingHelmholtzMultipole m k) y ν = -(k : ℂ) / 2 *
      (((ν 0 : ℂ) - Complex.I * (ν 1 : ℂ)) * outgoingHelmholtzMultipole (m + 1) k y -
        ((ν 0 : ℂ) + Complex.I * (ν 1 : ℂ)) * outgoingHelmholtzMultipole (m - 1) k y) := by
  obtain ⟨hw_p, hw_m⟩ := wirtinger_outgoingHelmholtzMultipole m hk hy
  have h0 : coordPartial 0 (outgoingHelmholtzMultipole m k) y =
      (wirtingerPlus (outgoingHelmholtzMultipole m k) y +
        wirtingerMinus (outgoingHelmholtzMultipole m k) y) / 2 := by
    simp [wirtingerPlus_def, wirtingerMinus_def, coordPartial]
  have h1 : coordPartial 1 (outgoingHelmholtzMultipole m k) y =
      -Complex.I * (wirtingerPlus (outgoingHelmholtzMultipole m k) y -
        wirtingerMinus (outgoingHelmholtzMultipole m k) y) / 2 := by
    simp only [wirtingerPlus_def, wirtingerMinus_def, coordPartial]; ring_nf
    simp [Complex.I_sq]
  rw [fderiv_apply_eq_coordPartial, h0, h1, hw_p, hw_m]; ring

/-- Translation invariance of the directional Fréchet derivative of
`z ↦ Elasticity.outgoingHelmholtzMultipole m k (z - c)` away from `z = c`. -/
lemma fderiv_outgoingHelmholtzMultipole_comp_sub_right (m : ℤ) {k : ℝ} (hk : 0 < k)
    {c y ν : EuclideanSpace ℝ (Fin 2)} (hyc : y ≠ c) :
    fderiv ℝ (fun z ↦ Elasticity.outgoingHelmholtzMultipole m k (z - c)) y ν =
      fderiv ℝ (Elasticity.outgoingHelmholtzMultipole m k) (y - c) ν := by
  have hd : DifferentiableAt ℝ (outgoingHelmholtzMultipole m k) (y - c) :=
    (Elasticity.contDiffAt_outgoingHelmholtzMultipole m hk (sub_ne_zero.mpr hyc)).differentiableAt
      (by simp)
  have hsub : HasFDerivAt (fun z : R2 ↦ z - c) (ContinuousLinearMap.id ℝ R2) y :=
    (hasFDerivAt_id y).sub_const c
  rw [show (fun z ↦ outgoingHelmholtzMultipole m k (z - c)) =
      outgoingHelmholtzMultipole m k ∘ fun z ↦ z - c from rfl,
    (hd.hasFDerivAt.comp y hsub).fderiv, ContinuousLinearMap.comp_id]

/-- **Graf addition theorem for the normal-derivative double-layer kernel**
`-k (⟪y - x, ν⟫ / ‖y - x‖) H_1^{(1)}(k ‖y - x‖)` when `‖x‖ < ‖y‖` and `0 < k`. -/
theorem hankelH1Int_one_normal_hasSum {k : ℝ} (hk : 0 < k)
    {x y ν : EuclideanSpace ℝ (Fin 2)} (hxy : ‖x‖ < ‖y‖) :
    HasSum (fun m : ℤ ↦ fderiv ℝ (Elasticity.outgoingHelmholtzMultipole m k) y ν *
      ((Real.besselJ m (k * ‖x‖) : ℂ) * star (Elasticity.polarPhasor x ^ m)))
      (-(k : ℂ) * ((⟪y - x, ν⟫ / ‖y - x‖ : ℝ) : ℂ) *
        Complex.hankelH1Int 1 (k * ‖y - x‖)) := by
  have hy : y ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hxy; linarith [norm_nonneg x]
  have hw := sub_ne_zero_of_mem_ball (by simpa [Metric.mem_ball] using hxy)
  have hcomb := (((outgoingHelmholtzMultipole_sub_hasSum 1 hk hxy).mul_left
      ((ν 0 : ℂ) - Complex.I * (ν 1 : ℂ))).sub
    ((outgoingHelmholtzMultipole_sub_hasSum (-1) hk hxy).mul_left
      ((ν 0 : ℂ) + Complex.I * (ν 1 : ℂ)))).mul_left (-(k : ℂ) / 2)
  have htarget : -(k : ℂ) / 2 *
      (((ν 0 : ℂ) - Complex.I * (ν 1 : ℂ)) * outgoingHelmholtzMultipole 1 k (y - x) -
        ((ν 0 : ℂ) + Complex.I * (ν 1 : ℂ)) * outgoingHelmholtzMultipole (-1) k (y - x)) =
      -(k : ℂ) * ((⟪y - x, ν⟫ / ‖y - x‖ : ℝ) : ℂ) * hankelH1Int 1 (k * ‖y - x‖) := by
    have hhwC : (‖y - x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    have hinner : ⟪y - x, ν⟫ = (y 0 - x 0) * ν 0 + (y 1 - x 1) * ν 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have hpm : polarPhasor (y - x) ^ (-1 : ℤ) =
        (((y 0 - x 0 : ℝ) : ℂ) - Complex.I * ((y 1 - x 1 : ℝ) : ℂ)) / (‖y - x‖ : ℂ) := by
      rw [zpow_neg_one, ← Elasticity.star_polarPhasor (y - x), Complex.star_def,
        Elasticity.polarPhasor_of_ne_zero hw]
      simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, PiLp.sub_apply]
      ring
    have hHneg : hankelH1Int (-1) (k * ‖y - x‖) = -hankelH1Int 1 (k * ‖y - x‖) := by simp
    rw [Elasticity.outgoingHelmholtzMultipole_def, Elasticity.cylindricalMultipole_apply,
      Elasticity.outgoingHelmholtzMultipole_def, Elasticity.cylindricalMultipole_apply,
      zpow_one, hpm, Elasticity.polarPhasor_of_ne_zero hw, hHneg, hinner]
    simp only [PiLp.sub_apply]; push_cast; field_simp [hhwC]; ring_nf; simp [Complex.I_sq]; ring
  rw [htarget] at hcomb; refine hcomb.congr_fun fun m ↦ ?_
  rw [fderiv_outgoingHelmholtzMultipole_eq m hk hy ν, show (1 : ℤ) + m = m + 1 by omega,
    show (-1 : ℤ) + m = m - 1 by omega]; ring

/-- **Graf addition theorem for the 2D outgoing Helmholtz double-layer kernel**
`helmholtzDoubleKernel k w y ν` centered at `c` when `‖w - c‖ < ‖y - c‖` (`k > 0`). -/
theorem helmholtzDoubleKernel_hasSum {k : ℝ} (hk : 0 < k)
    {c w y ν : EuclideanSpace ℝ (Fin 2)} (hwyc : ‖w - c‖ < ‖y - c‖) :
    HasSum (fun m : ℤ ↦
      (Complex.I / 4) * fderiv ℝ (Elasticity.outgoingHelmholtzMultipole m k) (y - c) ν *
        ((Real.besselJ m (k * ‖w - c‖) : ℂ) * star (Elasticity.polarPhasor (w - c) ^ m)))
      (helmholtzDoubleKernel k w y ν) := by
  have h := (hankelH1Int_one_normal_hasSum hk hwyc (ν := ν)).mul_left (Complex.I / 4)
  have hrhs : (Complex.I / 4) *
      (-(k : ℂ) * ((⟪(y - c) - (w - c), ν⟫ / ‖(y - c) - (w - c)‖ : ℝ) : ℂ) *
        hankelH1Int 1 (k * ‖(y - c) - (w - c)‖)) = helmholtzDoubleKernel k w y ν := by
    rw [show (y - c) - (w - c) = -(w - y) by abel, inner_neg_left, norm_neg, neg_div,
      Complex.ofReal_neg, helmholtzDoubleKernel_def]
    push_cast; ring
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ by ring

end GrafAddition

/-! ### Section 2: Uniform Tail Bounds and Compact-Curve Integral Interchange -/

section GrafIntegral

private lemma hasSum_exp_sq_half (r : ℝ) :
    HasSum (fun j : ℕ ↦ ((r / 2) ^ 2) ^ j / (j.factorial : ℝ)) (Real.exp ((r / 2) ^ 2)) := by
  simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ((r / 2) ^ 2)

private lemma abs_besselJ_int_le (m : ℤ) {x r₁ : ℝ} (hx : |x| ≤ r₁) :
    |besselJ (m : ℝ) x| ≤
      Real.exp ((r₁ / 2) ^ 2) * ((r₁ / 2) ^ m.natAbs / (m.natAbs.factorial : ℝ)) := by
  have hnat (n : ℕ) : |besselJ (n : ℝ) x| ≤
      Real.exp ((|x| / 2) ^ 2) * ((|x| / 2) ^ n / (n.factorial : ℝ)) := by
    have hterm (j : ℕ) : ‖(-1 : ℂ) ^ j * ((x : ℂ) / 2) ^ (2 * j + n) /
        (j.factorial * (j + n).factorial)‖ ≤
        (((|x| / 2) ^ 2) ^ j / (j.factorial : ℝ)) * ((|x| / 2) ^ n / (n.factorial : ℝ)) := by
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_div,
        Complex.norm_real, Complex.norm_ofNat, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
        pow_add, pow_mul]
      have hfac : (n.factorial : ℝ) ≤ ((j + n).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left n j))
      calc ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ n / ((j.factorial : ℝ) * (j + n).factorial)
          ≤ ((|x| / 2) ^ 2) ^ j * (|x| / 2) ^ n / ((j.factorial : ℝ) * n.factorial) := by gcongr
        _ = (((|x| / 2) ^ 2) ^ j / j.factorial) * ((|x| / 2) ^ n / n.factorial) := by ring
    have hdom := (hasSum_exp_sq_half |x|).mul_right ((|x| / 2) ^ n / (n.factorial : ℝ))
    have hsub := hdom.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    refine (Real.besselJ_eq_re n x ▸ Complex.abs_re_le_norm _).trans ?_
    rw [Complex.ofReal_natCast, ← (Complex.hasSum_besselJ_natCast n (x : ℂ)).tsum_eq]
    exact (norm_tsum_le_tsum_norm hsub).trans
      ((Summable.tsum_le_tsum hterm hsub hdom.summable).trans hdom.tsum_eq.le)
  have hr1 : 0 ≤ r₁ := (abs_nonneg x).trans hx
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · exact (hnat n).trans (mul_le_mul (Real.exp_le_exp.mpr (by gcongr))
      (by simp only [Int.natAbs_natCast]; gcongr) (by positivity) (Real.exp_pos _).le)
  · have hneg := Real.besselJ_neg_int (n : ℤ) x
    simp only [Int.cast_neg, Int.cast_natCast] at hneg
    rw [Int.cast_neg, Int.cast_natCast, hneg, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
      one_mul, Int.natAbs_neg, Int.natAbs_natCast]
    exact (hnat n).trans (mul_le_mul (Real.exp_le_exp.mpr (by gcongr)) (by gcongr) (by positivity)
      (Real.exp_pos _).le)

private lemma abs_besselYSeriesNat_le (m : ℕ) {y y₃ : ℝ} (hy0 : 0 ≤ y) (hy3 : y ≤ y₃) :
    |besselYSeriesNat m y| ≤ 2 * (y₃ / 2) ^ m * Real.exp ((y₃ / 2) ^ 2) := by
  have hharm (n : ℕ) : (harmonic n : ℝ) ≤ n := by
    induction n with
    | zero => simp
    | succ n _ =>
      rw [harmonic_succ]; push_cast
      linarith [inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)] : (1 : ℝ) ≤ n + 1)]
  have hharm0 (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
    induction n with | zero => simp | succ n _ => rw [harmonic_succ]; push_cast; positivity
  have hterm (k : ℕ) : |(-1 : ℝ) ^ k * ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
      ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * (y / 2) ^ (2 * k + m)| ≤
      (2 * (y₃ / 2) ^ m) * (((y₃ / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
    have hhn : (harmonic k : ℝ) + (harmonic (k + m) : ℝ) ≤ 2 * ((k + m).factorial : ℝ) := by
      have := hharm k; have := hharm (k + m)
      have : ((k + m : ℕ) : ℝ) ≤ ((k + m).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.self_le_factorial (k + m))
      push_cast at *; linarith [m.cast_nonneg (α := ℝ)]
    have hpow : |(y / 2) ^ (2 * k + m)| ≤ ((y₃ / 2) ^ 2) ^ k * (y₃ / 2) ^ m := by
      rw [abs_of_nonneg (by positivity), pow_add, pow_mul]; gcongr
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (add_nonneg (hharm0 k) (hharm0 (k + m))),
      abs_of_pos (by positivity : 0 < (k.factorial : ℝ) * ((k + m).factorial : ℝ))]
    have hk_pos : (0 : ℝ) < k.factorial := by positivity
    have hkm_pos : (0 : ℝ) < (k + m).factorial := by positivity
    calc ((harmonic k : ℝ) + (harmonic (k + m) : ℝ)) /
          ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) * |(y / 2) ^ (2 * k + m)|
        ≤ (2 * ((k + m).factorial : ℝ)) / ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) *
            (((y₃ / 2) ^ 2) ^ k * (y₃ / 2) ^ m) := by gcongr
      _ = (2 * (y₃ / 2) ^ m) * (((y₃ / 2) ^ 2) ^ k / (k.factorial : ℝ)) := by
        field_simp [hk_pos.ne', hkm_pos.ne']
  have hdom := (hasSum_exp_sq_half y₃).mul_left (2 * (y₃ / 2) ^ m)
  have hsub := hdom.summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm
  rw [← (Real.hasSum_besselYSeriesNat m y).tsum_eq]
  exact (Real.norm_eq_abs _ ▸ (norm_tsum_le_tsum_norm hsub)).trans
    ((Summable.tsum_le_tsum hterm hsub hdom.summable).trans hdom.tsum_eq.le)

private lemma abs_besselYSingularNat_mul_le {y₂ y₃ u : ℝ} (hy2 : 0 < y₂) (hu0 : 0 ≤ u)
    (hu2 : u < y₂) {j n : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n + 1) (hnj : n ≤ j + 1)
    {y : ℝ} (hy_lo : y₂ ≤ y) (hy_hi : y ≤ y₃) :
    |besselYSingularNat j y| * ((u / 2) ^ n / (n.factorial : ℝ)) ≤
      (y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * Real.exp ((y₃ / 2) ^ 2) * (u / y₂) ^ (n - 2) := by
  have hy_pos : 0 < y := hy2.trans_le hy_lo
  have hsum_exp : ∑ q ∈ Finset.range j, (((y₃ / 2) ^ 2) ^ q / (q.factorial : ℝ)) ≤
      Real.exp ((y₃ / 2) ^ 2) :=
    sum_le_hasSum (Finset.range j) (fun _ _ ↦ by positivity) (hasSum_exp_sq_half y₃)
  have hnonneg : 0 ≤ besselYSingularNat j y := by
    rw [Real.besselYSingularNat_def]
    exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (by positivity) (zpow_nonneg (by positivity) _)
  rw [abs_of_nonneg hnonneg, Real.besselYSingularNat_def, Finset.sum_mul]
  have hterm (q : ℕ) (hq : q ∈ Finset.range j) :
      (((j - 1 - q).factorial : ℝ) / (q.factorial : ℝ)) * (y / 2) ^ (2 * (q : ℤ) - (j : ℤ)) *
          ((u / 2) ^ n / (n.factorial : ℝ)) ≤
        ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * (u / y₂) ^ (n - 2)) *
          (((y₃ / 2) ^ 2) ^ q / (q.factorial : ℝ)) := by
    rw [Finset.mem_range] at hq
    have hfac : ((j - 1 - q).factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_n : (((j - 1 - q).factorial : ℝ) / (q.factorial : ℝ)) / (n.factorial : ℝ) ≤
        1 / (q.factorial : ℝ) := by
      rw [div_div, mul_comm (q.factorial : ℝ) (n.factorial : ℝ), ← div_div]
      exact div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr hfac) (by positivity)
    have hzpow : (y / 2) ^ (2 * (q : ℤ) - (j : ℤ)) =
        ((y / 2) ^ 2) ^ q * ((y / 2) ^ j)⁻¹ := by
      rw [zpow_sub₀ (by positivity), zpow_mul, zpow_natCast, zpow_natCast, div_eq_mul_inv]
      simp [pow_two]
    have hy_pow_le : ((y / 2) ^ j)⁻¹ ≤ ((y₂ / 2) ^ j)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) j)
    have hq_pow_le : ((y / 2) ^ 2) ^ q ≤ ((y₃ / 2) ^ 2) ^ q := by gcongr
    have hun : (u / 2) ^ n * ((y₂ / 2) ^ j)⁻¹ =
        (y₂ / 2)⁻¹ * ((u / y₂) ^ (j - 1) * (u / 2) ^ (n - (j - 1))) := by
      have h_u : (u / 2) ^ n = (u / 2) ^ (j - 1) * (u / 2) ^ (n - (j - 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega : j - 1 ≤ n)]
      have h_y : (y₂ / 2) ^ j = (y₂ / 2) * (y₂ / 2) ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hj1]
      have h_div : u / y₂ = (u / 2) / (y₂ / 2) := by field_simp [hy2.ne']
      have h_uy : (u / y₂) ^ (j - 1) = (u / 2) ^ (j - 1) * ((y₂ / 2) ^ (j - 1))⁻¹ := by
        rw [h_div, div_pow, div_eq_mul_inv]
      rw [h_u, h_y, mul_inv, h_uy]; ring
    have huy_le : (u / y₂) ^ (j - 1) ≤ (u / y₂) ^ (n - 2) :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hu2.le hy2.le) (by omega)
    have hu_rem_le : (u / 2) ^ (n - (j - 1)) ≤ (max 1 (u / 2)) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
        (pow_le_pow_right₀ (le_max_left 1 _) (by omega))
    calc (((j - 1 - q).factorial : ℝ) / (q.factorial : ℝ)) *
          (y / 2) ^ (2 * (q : ℤ) - (j : ℤ)) * ((u / 2) ^ n / (n.factorial : ℝ))
        = ((((j - 1 - q).factorial : ℝ) / (q.factorial : ℝ)) / (n.factorial : ℝ)) *
            ((y / 2) ^ 2) ^ q * ((u / 2) ^ n * ((y / 2) ^ j)⁻¹) := by rw [hzpow]; ring
      _ ≤ (1 / (q.factorial : ℝ)) * ((y₃ / 2) ^ 2) ^ q *
            ((u / 2) ^ n * ((y₂ / 2) ^ j)⁻¹) := by gcongr
      _ = (y₂ / 2)⁻¹ * ((u / y₂) ^ (j - 1) * (u / 2) ^ (n - (j - 1))) *
            (((y₃ / 2) ^ 2) ^ q / (q.factorial : ℝ)) := by rw [hun]; ring
      _ ≤ (y₂ / 2)⁻¹ * ((u / y₂) ^ (n - 2) * (max 1 (u / 2)) ^ 2) *
            (((y₃ / 2) ^ 2) ^ q / (q.factorial : ℝ)) := by gcongr
      _ = ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * (u / y₂) ^ (n - 2)) *
            (((y₃ / 2) ^ 2) ^ q / (q.factorial : ℝ)) := by ring
  calc ∑ q ∈ Finset.range j, _
      ≤ ∑ q ∈ Finset.range j, ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * (u / y₂) ^ (n - 2)) *
          (((y₃ / 2) ^ 2) ^ q / (q.factorial : ℝ)) := Finset.sum_le_sum hterm
    _ = ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * (u / y₂) ^ (n - 2)) *
          ∑ q ∈ Finset.range j, (((y₃ / 2) ^ 2) ^ q / (q.factorial : ℝ)) := by rw [← Finset.mul_sum]
    _ ≤ ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * (u / y₂) ^ (n - 2)) * Real.exp ((y₃ / 2) ^ 2) := by
        gcongr
    _ = _ := by ring

private lemma summable_hankelH1Int_uniform_bound {k x₀ r₂ r₃ : ℝ} (hk : 0 < k)
    (hx0 : 0 ≤ x₀) (hx2 : x₀ < r₂) (hr23 : r₂ ≤ r₃) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ m : ℤ, ∀ d : ℤ, d.natAbs ≤ 1 →
      ∀ ρ ∈ Icc r₂ r₃, ‖hankelH1Int (m + d) (k * ρ)‖ * |besselJ m (k * x₀)| ≤ B m := by
  have hr2 : 0 < r₂ := hx0.trans_lt hx2
  let y₂ := k * r₂; let y₃ := k * r₃; let u := k * x₀
  have hy2 := mul_pos hk hr2; have hy23 := mul_le_mul_of_nonneg_left hr23 hk.le
  have hy3_nn := hy2.le.trans hy23; have hu0 := mul_nonneg hk.le hx0
  have hu2 := mul_lt_mul_of_pos_left hx2 hk
  let Clog := 2 / π * (max |Real.log (y₂ / 2)| |Real.log (y₃ / 2)| + |eulerMascheroniConstant|)
  let C1 := Real.exp ((u / 2) ^ 2) *
    (1 + Clog + (1 / π) * (2 * max 1 (y₃ / 2) * Real.exp ((y₃ / 2) ^ 2)))
  let C2 := Real.exp ((u / 2) ^ 2) *
    ((1 / π) * ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * Real.exp ((y₃ / 2) ^ 2)))
  let A : ℕ → ℝ := fun n ↦
    C1 * ((max 1 (y₃ / 2) * (u / 2)) ^ n / (n.factorial : ℝ)) + C2 * (u / y₂) ^ (n - 2)
  have hA_sum : Summable A := ((Real.summable_pow_div_factorial _).mul_left C1).add (by
    rw [← summable_nat_add_iff 2]
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one hy2).mpr hu2)).mul_left C2)
  let B : ℤ → ℝ := fun m ↦ A m.natAbs
  refine ⟨B, summable_int_iff_summable_nat_and_neg.mpr
      ⟨hA_sum, hA_sum.congr fun n ↦ by simp [B]⟩, fun m d hd ρ hρ ↦ ?_⟩
  let n := m.natAbs; let j := (m + d).natAbs
  have hjn : j ≤ n + 1 := (Int.natAbs_add_le m d).trans (by omega)
  have hnj : n ≤ j + 1 := by
    have h := Int.natAbs_add_le (m + d) (-d)
    simp only [add_neg_cancel_right, Int.natAbs_neg] at h; omega
  have hy_lo := mul_le_mul_of_nonneg_left hρ.1 hk.le
  have hy_hi := mul_le_mul_of_nonneg_left hρ.2 hk.le
  have hy_pos := hy2.trans_le hy_lo
  have hJ_x0 :
      |besselJ (m : ℝ) (k * x₀)| ≤ Real.exp ((u / 2) ^ 2) * ((u / 2) ^ n / (n.factorial : ℝ)) := by
    simpa [u, n] using abs_besselJ_int_le m (r₁ := k * x₀)
      (by rw [abs_of_nonneg (mul_nonneg hk.le hx0)])
  have hH_eq : ‖hankelH1Int (m + d) (k * ρ)‖ = ‖hankelH1Int (j : ℤ) (k * ρ)‖ := by
    obtain ⟨q, hq | hq⟩ := Int.eq_nat_or_neg (m + d)
    · dsimp only [j]; rw [hq, Int.natAbs_natCast]
    · rw [hq, Complex.hankelH1Int_neg_int, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
        one_mul]
      dsimp only [j]; rw [hq, Int.natAbs_neg, Int.natAbs_natCast]
  have hH_bd : ‖hankelH1Int (j : ℤ) (k * ρ)‖ ≤
      1 + Clog + (1 / π) * |besselYSingularNat j (k * ρ)| +
        (1 / π) * (2 * (y₃ / 2) ^ j * Real.exp ((y₃ / 2) ^ 2)) := by
    rw [Complex.hankelH1Int_def]
    have htri : ‖(besselJ (j : ℤ) (k * ρ) : ℂ) + Complex.I * (besselYInt (j : ℤ) (k * ρ) : ℂ)‖ ≤
        |besselJ (j : ℤ) (k * ρ)| + |besselYInt (j : ℤ) (k * ρ)| :=
      (norm_add_le _ _).trans (by simp [Complex.norm_real, Complex.norm_I])
    have hJ1 : |besselJ (j : ℝ) (k * ρ)| ≤ 1 := by
      simpa using Real.abs_besselJ_int_le_one j (k * ρ)
    have hlog :
        |2 / π * (Real.log (k * ρ / 2) + eulerMascheroniConstant) * besselJ j (k * ρ)| ≤ Clog := by
      have hl_bd : |Real.log (k * ρ / 2)| ≤ max |Real.log (y₂ / 2)| |Real.log (y₃ / 2)| := by
        have hlo := Real.log_le_log (by positivity) (by linarith : y₂ / 2 ≤ k * ρ / 2)
        have hhi := Real.log_le_log (by positivity) (by linarith : k * ρ / 2 ≤ y₃ / 2)
        have := le_max_left |Real.log (y₂ / 2)| |Real.log (y₃ / 2)|
        have := neg_abs_le (Real.log (y₂ / 2))
        exact abs_le.mpr ⟨by linarith, hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / π)]
      calc 2 / π * |Real.log (k * ρ / 2) + eulerMascheroniConstant| * |besselJ (j : ℝ) (k * ρ)|
          ≤ 2 / π * (|Real.log (k * ρ / 2)| + |eulerMascheroniConstant|) * 1 := by
            gcongr; exact abs_add_le _ _
        _ ≤ Clog := by rw [mul_one]; dsimp [Clog]; gcongr
    have hser := abs_besselYSeriesNat_le j hy_pos.le hy_hi
    have hY : |besselYInt (j : ℤ) (k * ρ)| ≤ Clog + (1 / π) * |besselYSingularNat j (k * ρ)| +
        (1 / π) * (2 * (y₃ / 2) ^ j * Real.exp ((y₃ / 2) ^ 2)) := by
      rw [Real.besselYInt_natCast_of_pos j hy_pos]
      calc |2 / π * (Real.log (k * ρ / 2) + eulerMascheroniConstant) * besselJ j (k * ρ) -
            1 / π * besselYSingularNat j (k * ρ) - 1 / π * besselYSeriesNat j (k * ρ)|
          ≤ |2 / π * (Real.log (k * ρ / 2) + eulerMascheroniConstant) * besselJ j (k * ρ) -
              1 / π * besselYSingularNat j (k * ρ)| + |1 / π * besselYSeriesNat j (k * ρ)| :=
            abs_sub _ _
        _ ≤ |2 / π * (Real.log (k * ρ / 2) + eulerMascheroniConstant) * besselJ j (k * ρ)| +
            |1 / π * besselYSingularNat j (k * ρ)| + |1 / π * besselYSeriesNat j (k * ρ)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ Clog + (1 / π) * |besselYSingularNat j (k * ρ)| +
            (1 / π) * (2 * (y₃ / 2) ^ j * Real.exp ((y₃ / 2) ^ 2)) := by
            rw [abs_mul (1 / π), abs_mul (1 / π), abs_of_nonneg (by positivity : 0 ≤ 1 / π)]
            gcongr
    exact htri.trans (by linarith [Real.abs_besselJ_int_le_one j (k * ρ)])
  have hy3_pow : (y₃ / 2) ^ j ≤ max 1 (y₃ / 2) * (max 1 (y₃ / 2)) ^ n :=
    (pow_le_pow_left₀ (by positivity) (le_max_right 1 _) _).trans
      ((pow_le_pow_right₀ (le_max_left 1 _) hjn).trans_eq (pow_succ' _ _))
  have hmax_pow : (u / 2) ^ n ≤ (max 1 (y₃ / 2) * (u / 2)) ^ n := by
    rw [mul_pow]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (le_max_left 1 _))
  have hsing : (1 / π) * |besselYSingularNat j (k * ρ)| * ((u / 2) ^ n / (n.factorial : ℝ)) ≤
      (1 / π) * ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * Real.exp ((y₃ / 2) ^ 2)) *
        (u / y₂) ^ (n - 2) := by
    by_cases hj0 : j = 0
    · rw [hj0, Real.besselYSingularNat_zero, abs_zero, mul_zero, zero_mul]; positivity
    · rw [mul_assoc]
      calc (1 / π) * (|besselYSingularNat j (k * ρ)| * ((u / 2) ^ n / (n.factorial : ℝ)))
          ≤ (1 / π) * ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * Real.exp ((y₃ / 2) ^ 2) *
              (u / y₂) ^ (n - 2)) := mul_le_mul_of_nonneg_left (abs_besselYSingularNat_mul_le hy2
                hu0 hu2 (Nat.pos_of_ne_zero hj0) hjn hnj hy_lo hy_hi) (by positivity)
        _ = _ := by ring
  rw [hH_eq]
  calc ‖hankelH1Int (j : ℤ) (k * ρ)‖ * |besselJ (m : ℝ) (k * x₀)|
      ≤ (1 + Clog + (1 / π) * |besselYSingularNat j (k * ρ)| +
          (1 / π) * (2 * (y₃ / 2) ^ j * Real.exp ((y₃ / 2) ^ 2))) *
          (Real.exp ((u / 2) ^ 2) * ((u / 2) ^ n / (n.factorial : ℝ))) :=
        mul_le_mul hH_bd hJ_x0 (abs_nonneg _) (by positivity)
    _ = Real.exp ((u / 2) ^ 2) * ((1 + Clog) * ((u / 2) ^ n / (n.factorial : ℝ)) +
          (1 / π) * (2 * (y₃ / 2) ^ j * Real.exp ((y₃ / 2) ^ 2)) *
            ((u / 2) ^ n / (n.factorial : ℝ)) +
          (1 / π) * |besselYSingularNat j (k * ρ)| * ((u / 2) ^ n / (n.factorial : ℝ))) := by ring
    _ ≤ Real.exp ((u / 2) ^ 2) * ((1 + Clog) *
            ((max 1 (y₃ / 2) * (u / 2)) ^ n / (n.factorial : ℝ)) +
          (1 / π) * (2 * (max 1 (y₃ / 2) * (max 1 (y₃ / 2)) ^ n) * Real.exp ((y₃ / 2) ^ 2)) *
            ((u / 2) ^ n / (n.factorial : ℝ)) +
          (1 / π) * ((y₂ / 2)⁻¹ * (max 1 (u / 2)) ^ 2 * Real.exp ((y₃ / 2) ^ 2)) *
            (u / y₂) ^ (n - 2)) := by gcongr
    _ = B m := by dsimp [B, A, C1, C2]; rw [mul_pow]; ring

private lemma intervalIntegral_bessel_series_hasSum {k a b : ℝ} (hab : a ≤ b)
    {w T : ℝ → ℂ} (hw : IntervalIntegrable w volume a b) {x : R2}
    {K : ℤ → ℝ → ℂ} (hK_cont : ∀ m : ℤ, ContinuousOn (K m) (Icc a b))
    {B : ℤ → ℝ} (hB_sum : Summable B)
    (hK_bd : ∀ m : ℤ, ∀ t ∈ Icc a b, ‖K m t‖ * |besselJ m (k * ‖x‖)| ≤ B m)
    (hK_sum : ∀ t ∈ Icc a b, HasSum (fun m : ℤ ↦ K m t *
      ((besselJ m (k * ‖x‖) : ℂ) * star (polarPhasor x ^ m))) (T t)) :
    HasSum (fun m : ℤ ↦ (∫ t in a..b, w t * K m t) *
      ((besselJ m (k * ‖x‖) : ℂ) * star (polarPhasor x ^ m))) (∫ t in a..b, w t * T t) := by
  let F : ℤ → ℝ → ℂ :=
    fun m t ↦ w t * K m t * ((besselJ m (k * ‖x‖) : ℂ) * star (polarPhasor x ^ m))
  have hF_meas (m : ℤ) : AEStronglyMeasurable (F m) (volume.restrict (Ι a b)) := by
    have hkc : ContinuousOn
        (fun t ↦ K m t * ((besselJ m (k * ‖x‖) : ℂ) * star (polarPhasor x ^ m))) [[a, b]] :=
      (uIcc_of_le hab).symm ▸ (hK_cont m).mul continuousOn_const
    have hint := (hw.mul_continuousOn hkc).1.aestronglyMeasurable
    rw [uIoc_of_le hab]
    exact hint.congr (ae_of_all _ fun t ↦ by simp only [F]; ring)
  have hph (m : ℤ) : ‖star (polarPhasor x ^ m)‖ ≤ 1 := by
    by_cases hx0 : x = 0
    · subst hx0; rcases eq_or_ne m 0 with rfl | hm <;> simp [zero_zpow, *]
    · simp [Elasticity.norm_polarPhasor hx0]
  have htsum_eq : (fun t ↦ ∑' m : ℤ, ‖w t‖ * B m) = fun t ↦ ‖w t‖ * ∑' m : ℤ, B m :=
    funext fun t ↦ tsum_mul_left
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := a)
    (b := b) (F := F) (f := fun t ↦ w t * T t) (fun m t ↦ ‖w t‖ * B m) hF_meas
    (fun m ↦ ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hab] at ht; have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
      have hB_nn : 0 ≤ B m := (mul_nonneg (norm_nonneg _) (abs_nonneg _)).trans (hK_bd m t ht_icc)
      calc ‖F m t‖ =
            ‖w t‖ * (‖K m t‖ * |besselJ (m : ℝ) (k * ‖x‖)|) * ‖star (polarPhasor x ^ m)‖ := by
              dsimp [F]; simp [Complex.norm_real]; ring
        _ ≤ ‖w t‖ * B m * 1 := by have := hK_bd m t ht_icc; have := hph m; gcongr
        _ = ‖w t‖ * B m := mul_one _)
    (ae_of_all _ fun t _ ↦ hB_sum.mul_left ‖w t‖)
    (by rw [htsum_eq]; exact hw.norm.mul_const _)
    (ae_of_all _ fun t ht ↦ by
      rw [uIoc_of_le hab] at ht
      simpa [F, mul_assoc] using (hK_sum t (Ioc_subset_Icc_self ht)).mul_left (w t))
  refine hdom.congr_fun fun m ↦ ?_; simp only [F, intervalIntegral.integral_mul_const]

/-- **Compact-curve integral interchange for the zeroth-order Hankel kernel**
`∫_a^b w(t) H_0^{(1)}(k ‖γ(t) - x‖) dt` for `IntervalIntegrable w volume a b` when
`‖x‖ < ‖γ(t)‖` on `[a, b]`. -/
theorem intervalIntegral_hankelH1Int_zero_hasSum {k a b : ℝ} (hk : 0 < k) (hab : a ≤ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Icc a b))
    {w : ℝ → ℂ} (hw : IntervalIntegrable w volume a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hxy : ∀ t ∈ Icc a b, ‖x‖ < ‖γ t‖) :
    HasSum (fun m : ℤ ↦ (∫ t in a..b, w t * Elasticity.outgoingHelmholtzMultipole m k (γ t)) *
      ((Real.besselJ m (k * ‖x‖) : ℂ) * star (Elasticity.polarPhasor x ^ m)))
      (∫ t in a..b, w t * Complex.hankelH1Int 0 (k * ‖γ t - x‖)) := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨t₂, ht2, ht2_min⟩ := isCompact_Icc.exists_isMinOn hne hγ.norm
  obtain ⟨t₃, ht3, ht3_max⟩ := isCompact_Icc.exists_isMaxOn hne hγ.norm
  obtain ⟨B, hB_sum, hB_bd⟩ := summable_hankelH1Int_uniform_bound hk (norm_nonneg x)
    (hxy t₂ ht2) (ht2_min ht3)
  refine intervalIntegral_bessel_series_hasSum hab hw
    (fun m t ht ↦ (Elasticity.contDiffAt_outgoingHelmholtzMultipole m hk fun h0 ↦ by
      have := hxy t ht; rw [h0, norm_zero] at this
      linarith [norm_nonneg x]).continuousAt.comp_continuousWithinAt (hγ t ht))
    hB_sum (fun m t ht ↦ ?_) (fun t ht ↦ hankelH1Int_zero_norm_sub_hasSum hk (hxy t ht))
  have hγ_ne : γ t ≠ 0 := fun h0 ↦ by
    have := hxy t ht; rw [h0, norm_zero] at this; linarith [norm_nonneg x]
  rw [Elasticity.outgoingHelmholtzMultipole_def, Elasticity.cylindricalMultipole_apply, norm_mul,
    norm_zpow, Elasticity.norm_polarPhasor hγ_ne, one_zpow, mul_one]
  simpa using hB_bd m 0 (by simp) ‖γ t‖ ⟨ht2_min ht, ht3_max ht⟩

/-- **Compact-curve integral interchange for the normal-derivative double-layer kernel**
`∫_a^b w(t) (-k (⟪γ(t) - x, ν(t)⟫ / ‖γ(t) - x‖) H_1^{(1)}(k ‖γ(t) - x‖)) dt` for
`IntervalIntegrable w volume a b` when `‖x‖ < ‖γ(t)‖` on `[a, b]`. -/
theorem intervalIntegral_hankelH1Int_one_normal_hasSum {k a b : ℝ} (hk : 0 < k) (hab : a ≤ b)
    {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Icc a b))
    (hν : ContinuousOn ν (Icc a b)) {w : ℝ → ℂ} (hw : IntervalIntegrable w volume a b)
    {x : EuclideanSpace ℝ (Fin 2)} (hxy : ∀ t ∈ Icc a b, ‖x‖ < ‖γ t‖) :
    HasSum (fun m : ℤ ↦
      (∫ t in a..b, w t * fderiv ℝ (Elasticity.outgoingHelmholtzMultipole m k) (γ t) (ν t)) *
        ((Real.besselJ m (k * ‖x‖) : ℂ) * star (Elasticity.polarPhasor x ^ m)))
      (∫ t in a..b, w t * (-(k : ℂ) * ((⟪γ t - x, ν t⟫ / ‖γ t - x‖ : ℝ) : ℂ) *
        Complex.hankelH1Int 1 (k * ‖γ t - x‖))) := by
  have hne : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨t₂, ht2, ht2_min⟩ := isCompact_Icc.exists_isMinOn hne hγ.norm
  obtain ⟨t₃, ht3, ht3_max⟩ := isCompact_Icc.exists_isMaxOn hne hγ.norm
  obtain ⟨V, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hν.norm
  obtain ⟨B, hB_sum, hB_bd⟩ := summable_hankelH1Int_uniform_bound hk (norm_nonneg x)
    (hxy t₂ ht2) (ht2_min ht3)
  refine intervalIntegral_bessel_series_hasSum hab hw (fun m ↦ ?_) (hB_sum.mul_left (k * V))
    (fun m t ht ↦ ?_) (fun t ht ↦ hankelH1Int_one_normal_hasSum hk (hxy t ht))
  · have hΦ_cd : ContDiffOn ℝ 1 (outgoingHelmholtzMultipole m k) ({0}ᶜ) := fun y hy ↦
      ((Elasticity.contDiffAt_outgoingHelmholtzMultipole m hk (by simpa using hy)).of_le
        (by simp)).contDiffWithinAt
    exact ((hΦ_cd.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).comp hγ
      fun t ht h0 ↦ by
        have := hxy t ht; rw [Set.mem_singleton_iff.mp h0, norm_zero] at this
        linarith [norm_nonneg x]).clm_apply hν
  · have hγ_ne : γ t ≠ 0 := fun h0 ↦ by
      have := hxy t ht; rw [h0, norm_zero] at this; linarith [norm_nonneg x]
    have hV_t : ‖ν t‖ ≤ V := by simpa using hV t ht
    have hV_nn : 0 ≤ V := (norm_nonneg (ν t)).trans hV_t
    have hν_pm (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
        ‖(ν t 0 : ℂ) + (ε : ℂ) * Complex.I * (ν t 1 : ℂ)‖ ≤ V := by
      have hsq : ‖(ν t 0 : ℂ) + (ε : ℂ) * Complex.I * (ν t 1 : ℂ)‖ ^ 2 ≤ V ^ 2 := by
        have hnorm : (ν t 0) ^ 2 + (ε * ν t 1) ^ 2 = ‖ν t‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; rcases hε with rfl | rfl <;> simp
        rw [show (ν t 0 : ℂ) + (ε : ℂ) * Complex.I * (ν t 1 : ℂ) =
            (ν t 0 : ℂ) + (ε * ν t 1 : ℝ) * Complex.I by push_cast; ring,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, hnorm]
        exact pow_le_pow_left₀ (norm_nonneg _) hV_t 2
      nlinarith [norm_nonneg ((ν t 0 : ℂ) + (ε : ℂ) * Complex.I * (ν t 1 : ℂ)), hV_nn]
    have hν_p : ‖(ν t 0 : ℂ) + Complex.I * (ν t 1 : ℂ)‖ ≤ V := by simpa using hν_pm 1 (Or.inl rfl)
    have hν_m : ‖(ν t 0 : ℂ) - Complex.I * (ν t 1 : ℂ)‖ ≤ V := by
      simpa [sub_eq_add_neg] using hν_pm (-1) (Or.inr rfl)
    have hΦ_bd (d : ℤ) (hd : d.natAbs ≤ 1) :
        ‖outgoingHelmholtzMultipole (m + d) k (γ t)‖ * |besselJ m (k * ‖x‖)| ≤ B m := by
      rw [Elasticity.outgoingHelmholtzMultipole_def, Elasticity.cylindricalMultipole_apply,
        norm_mul, norm_zpow, Elasticity.norm_polarPhasor hγ_ne, one_zpow, mul_one]
      exact hB_bd m d hd ‖γ t‖ ⟨ht2_min ht, ht3_max ht⟩
    have hB_nn := (mul_nonneg (norm_nonneg _) (abs_nonneg _)).trans (hΦ_bd 0 (by simp))
    rw [fderiv_outgoingHelmholtzMultipole_eq m hk hγ_ne (ν t), norm_mul, norm_div, norm_neg,
      Complex.norm_real, Real.norm_of_nonneg hk.le, Complex.norm_ofNat]
    have htri : ‖((ν t 0 : ℂ) - Complex.I * (ν t 1 : ℂ)) *
            outgoingHelmholtzMultipole (m + 1) k (γ t) -
          ((ν t 0 : ℂ) + Complex.I * (ν t 1 : ℂ)) *
            outgoingHelmholtzMultipole (m - 1) k (γ t)‖ ≤
        V * ‖outgoingHelmholtzMultipole (m + 1) k (γ t)‖ +
          V * ‖outgoingHelmholtzMultipole (m - 1) k (γ t)‖ := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]; gcongr
    have h1 := hΦ_bd 1 (by simp)
    have hm1 : ‖outgoingHelmholtzMultipole (m - 1) k (γ t)‖ * |besselJ m (k * ‖x‖)| ≤ B m := by
      simpa [sub_eq_add_neg] using hΦ_bd (-1) (by simp)
    calc (k / 2) * ‖((ν t 0 : ℂ) - Complex.I * (ν t 1 : ℂ)) *
            outgoingHelmholtzMultipole (m + 1) k (γ t) -
            ((ν t 0 : ℂ) + Complex.I * (ν t 1 : ℂ)) *
            outgoingHelmholtzMultipole (m - 1) k (γ t)‖ * |besselJ m (k * ‖x‖)|
        ≤ (k / 2) * (V * ‖outgoingHelmholtzMultipole (m + 1) k (γ t)‖ +
              V * ‖outgoingHelmholtzMultipole (m - 1) k (γ t)‖) * |besselJ m (k * ‖x‖)| := by
            gcongr
      _ = (k / 2) * V * (‖outgoingHelmholtzMultipole (m + 1) k (γ t)‖ * |besselJ m (k * ‖x‖)| +
            ‖outgoingHelmholtzMultipole (m - 1) k (γ t)‖ * |besselJ m (k * ‖x‖)|) := by ring
      _ ≤ (k / 2) * V * (B m + B m) := by gcongr
      _ = (k * V) * B m := by ring

/-- **QBX local cylindrical expansion for the 2D Helmholtz single-layer potential** around center
`c` when `‖w - c‖ < ‖γ t - c‖` for all `t ∈ [a, b]`. -/
theorem helmholtzSingleLayerPotential_hasSum_qbx {k a b : ℝ} (hk : 0 < k) (hab : a ≤ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Icc a b))
    {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b)
    {c w : EuclideanSpace ℝ (Fin 2)} (hwyc : ∀ t ∈ Icc a b, ‖w - c‖ < ‖γ t - c‖) :
    HasSum (fun m : ℤ ↦ ((Complex.I / 4) * ∫ t in a..b,
        Elasticity.outgoingHelmholtzMultipole m k (γ t - c) *
          (curveSpeed (deriv γ) t : ℂ) * ψ t) *
        ((Real.besselJ m (k * ‖w - c‖) : ℂ) * star (Elasticity.polarPhasor (w - c) ^ m)))
      (helmholtzSingleLayerPotential k γ a b ψ w) := by
  have hw_int : IntervalIntegrable (fun t ↦ (curveSpeed (deriv γ) t : ℂ) * ψ t) volume a b :=
    hψ.continuousOn_mul ((uIcc_of_le hab).symm ▸ Complex.continuous_ofReal.comp_continuousOn hspeed)
  have h := (intervalIntegral_hankelH1Int_zero_hasSum hk hab (hγ.sub continuousOn_const) hw_int
    hwyc).mul_left (Complex.I / 4)
  dsimp only [Pi.sub_apply] at h
  have hrhs : (Complex.I / 4) * ∫ t in a..b, ((curveSpeed (deriv γ) t : ℂ) * ψ t) *
      hankelH1Int 0 (k * ‖(γ t - c) - (w - c)‖) = helmholtzSingleLayerPotential k γ a b ψ w := by
    rw [← intervalIntegral.integral_const_mul, helmholtzSingleLayerPotential_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show (γ t - c) - (w - c) = -(w - γ t) by abel, norm_neg, helmholtzSingleKernel_def]
    ring
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  have hint : ∫ t in a..b, ((curveSpeed (deriv γ) t : ℂ) * ψ t) *
      outgoingHelmholtzMultipole m k (γ t - c) =
      ∫ t in a..b, outgoingHelmholtzMultipole m k (γ t - c) *
        (curveSpeed (deriv γ) t : ℂ) * ψ t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hint]; ring

/-- **QBX local cylindrical expansion for the 2D Helmholtz double-layer potential** around center
`c` when `‖w - c‖ < ‖γ t - c‖` for all `t ∈ [a, b]`. -/
theorem helmholtzDoubleLayerPotential_hasSum_qbx {k a b : ℝ} (hk : 0 < k) (hab : a ≤ b)
    {γ ν : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : ContinuousOn γ (Icc a b))
    (hspeed : ContinuousOn (curveSpeed (deriv γ)) (Icc a b))
    (hν : ContinuousOn ν (Icc a b)) {ψ : ℝ → ℂ} (hψ : IntervalIntegrable ψ volume a b)
    {c w : EuclideanSpace ℝ (Fin 2)} (hwyc : ∀ t ∈ Icc a b, ‖w - c‖ < ‖γ t - c‖) :
    HasSum (fun m : ℤ ↦ ((Complex.I / 4) * ∫ t in a..b,
        fderiv ℝ (Elasticity.outgoingHelmholtzMultipole m k) (γ t - c) (ν t) *
          (curveSpeed (deriv γ) t : ℂ) * ψ t) *
        ((Real.besselJ m (k * ‖w - c‖) : ℂ) * star (Elasticity.polarPhasor (w - c) ^ m)))
      (helmholtzDoubleLayerPotential k γ ν a b ψ w) := by
  have hw_int : IntervalIntegrable (fun t ↦ (curveSpeed (deriv γ) t : ℂ) * ψ t) volume a b :=
    hψ.continuousOn_mul ((uIcc_of_le hab).symm ▸ Complex.continuous_ofReal.comp_continuousOn hspeed)
  have h := (intervalIntegral_hankelH1Int_one_normal_hasSum hk hab (hγ.sub continuousOn_const) hν
    hw_int hwyc).mul_left (Complex.I / 4)
  dsimp only [Pi.sub_apply] at h
  have hrhs : (Complex.I / 4) * ∫ t in a..b, ((curveSpeed (deriv γ) t : ℂ) * ψ t) *
      (-(k : ℂ) * ((⟪(γ t - c) - (w - c), ν t⟫ / ‖(γ t - c) - (w - c)‖ : ℝ) : ℂ) *
        hankelH1Int 1 (k * ‖(γ t - c) - (w - c)‖)) =
      helmholtzDoubleLayerPotential k γ ν a b ψ w := by
    rw [← intervalIntegral.integral_const_mul, helmholtzDoubleLayerPotential_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show (γ t - c) - (w - c) = -(w - γ t) by abel, inner_neg_left, norm_neg, neg_div,
      Complex.ofReal_neg, helmholtzDoubleKernel_def]
    push_cast; ring
  rw [hrhs] at h
  refine h.congr_fun fun m ↦ ?_
  have hint : ∫ t in a..b, ((curveSpeed (deriv γ) t : ℂ) * ψ t) *
      fderiv ℝ (outgoingHelmholtzMultipole m k) (γ t - c) (ν t) =
      ∫ t in a..b, fderiv ℝ (outgoingHelmholtzMultipole m k) (γ t - c) (ν t) *
        (curveSpeed (deriv γ) t : ℂ) * ψ t :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hint]; ring

end GrafIntegral

/-! ### Section 3: Non-Vacuity Witnesses -/

section Witnesses

private lemma norm_witness_half : ‖(!₂[1 / 2, 0] : R2)‖ = 1 / 2 := by
  have hsq : ‖(!₂[1 / 2, 0] : R2)‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  nlinarith [norm_nonneg (!₂[1 / 2, 0] : R2)]

private lemma hasDerivAt_unitCircleCurve (t : ℝ) : HasDerivAt unitCircleCurve
    (!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
      2 * Real.pi * Real.cos (2 * Real.pi * t)]) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hcos : HasDerivAt (fun s ↦ Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_cos (2 * Real.pi * t)).comp t hmul).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s ↦ Real.sin (2 * Real.pi * s))
      (2 * Real.pi * Real.cos (2 * Real.pi * t)) t :=
    ((Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hmul).congr_deriv (by ring)
  refine ((hcos.smul_const e0).fun_add (hsin.smul_const e1)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ euclideanFin2_ext (by simp [unitCircleCurve_apply_zero])
      (by simp [unitCircleCurve_apply_one])) |>.congr_deriv
    (euclideanFin2_ext (by simp) (by simp))

private lemma norm_unitCircleCurve (t : ℝ) : ‖unitCircleCurve t‖ = 1 := by
  have hsq : ‖unitCircleCurve t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [unitCircleCurve_apply_zero, unitCircleCurve_apply_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitCircleCurve t)]

private lemma curveSpeed_deriv_unitCircleCurve (t : ℝ) :
    curveSpeed (deriv unitCircleCurve) t = 2 * Real.pi := by
  rw [curveSpeed_apply, (hasDerivAt_unitCircleCurve t).deriv]
  have hsq : ‖(!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
      2 * Real.pi * Real.cos (2 * Real.pi * t)] : R2)‖ ^ 2 = (2 * Real.pi) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc _ = (2 * Real.pi) ^ 2 *
            (Real.sin (2 * Real.pi * t) ^ 2 + Real.cos (2 * Real.pi * t) ^ 2) := by ring
      _ = (2 * Real.pi) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  nlinarith [norm_nonneg (!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
    2 * Real.pi * Real.cos (2 * Real.pi * t)] : R2), Real.pi_pos]

private lemma outerUnitNormalParam_deriv_unitCircleCurve (t : ℝ) :
    outerUnitNormalParam (deriv unitCircleCurve) t = unitCircleCurve t := by
  rw [outerUnitNormalParam_apply, (hasDerivAt_unitCircleCurve t).deriv,
    show ‖(!₂[-(2 * Real.pi) * Real.sin (2 * Real.pi * t),
      2 * Real.pi * Real.cos (2 * Real.pi * t)] : R2)‖ = 2 * Real.pi from by
      simpa [curveSpeed_apply, (hasDerivAt_unitCircleCurve t).deriv] using
        curveSpeed_deriv_unitCircleCurve t]
  ext i; fin_cases i <;> simp <;> field_simp [Real.pi_ne_zero]

/-- **Graf pointwise kernel witness**: `H_0^{(1)}(\|(0, 2) - (1/2, 0)\|)` at `k = 1`. -/
theorem hankelH1Int_zero_norm_sub_witness :
    HasSum (fun m : ℤ ↦ Elasticity.outgoingHelmholtzMultipole m 1 (!₂[(0 : ℝ), 2]) *
        ((Real.besselJ m (1 * ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖) : ℂ) *
          star (Elasticity.polarPhasor (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ^ m)))
      (Complex.hankelH1Int 0
        (1 * ‖(!₂[(0 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) - !₂[(1 / 2 : ℝ), 0]‖)) := by
  refine hankelH1Int_zero_norm_sub_hasSum one_pos ?_
  have h2 : ‖(!₂[(0 : ℝ), 2] : R2)‖ = 2 := by
    have hsq : ‖(!₂[(0 : ℝ), 2] : R2)‖ ^ 2 = 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (!₂[(0 : ℝ), 2] : R2)]
  rw [norm_witness_half, h2]; norm_num

/-- **Circle-integral Graf witness** over `[0, 2π]` at radius `2` and target `(1/2, 0)`. -/
theorem intervalIntegral_hankelH1Int_zero_circle_witness :
    HasSum (fun m : ℤ ↦
        (∫ t in (0 : ℝ)..(2 * π),
          (1 : ℂ) * Elasticity.outgoingHelmholtzMultipole m 1 (polarVec 2 t)) *
          ((Real.besselJ m (1 * ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖) : ℂ) *
            star (Elasticity.polarPhasor (!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ^ m)))
      (∫ t in (0 : ℝ)..(2 * π),
        (1 : ℂ) * Complex.hankelH1Int 0 (1 * ‖polarVec 2 t - !₂[(1 / 2 : ℝ), 0]‖)) := by
  refine intervalIntegral_hankelH1Int_zero_hasSum one_pos Real.two_pi_pos.le
    ((contDiff_polarVec (n := 0)).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn
    intervalIntegrable_const fun t _ ↦ ?_
  dsimp only [Function.comp_def, id]; rw [norm_witness_half, norm_polarVec_of_nonneg (by norm_num)]
  norm_num

/-- **QBX single-layer witness** on `unitCircleCurve` (`[0, 1]`, `k = 1`, `ψ = 1`, `c = 0`,
`w = (1/2, 0)`). -/
theorem helmholtzSingleLayerPotential_qbx_witness :
    HasSum (fun m : ℤ ↦ ((Complex.I / 4) * ∫ t in (0 : ℝ)..(1 : ℝ),
        Elasticity.outgoingHelmholtzMultipole m 1 (unitCircleCurve t - 0) *
          (curveSpeed (deriv unitCircleCurve) t : ℂ) * (1 : ℂ)) *
        ((Real.besselJ m (1 * ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0‖) : ℂ) *
          star (Elasticity.polarPhasor
            ((!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0) ^ m)))
      (helmholtzSingleLayerPotential 1 unitCircleCurve 0 1 (fun _ ↦ 1) !₂[(1 / 2 : ℝ), 0]) := by
  refine helmholtzSingleLayerPotential_hasSum_qbx one_pos zero_le_one
    isClosedCurve_unitCircleCurve.continuousOn
    (continuousOn_const.congr fun t _ ↦ curveSpeed_deriv_unitCircleCurve t)
    intervalIntegrable_const fun t _ ↦ ?_
  rw [sub_zero, sub_zero, norm_witness_half, norm_unitCircleCurve]; norm_num

/-- **QBX double-layer witness** on `unitCircleCurve` (`[0, 1]`, `k = 1`, `ψ = 1`, `c = 0`,
`w = (1/2, 0)`). -/
theorem helmholtzDoubleLayerPotential_qbx_witness :
    let ν := outerUnitNormalParam (deriv unitCircleCurve)
    HasSum (fun m : ℤ ↦ ((Complex.I / 4) * ∫ t in (0 : ℝ)..(1 : ℝ),
        fderiv ℝ (Elasticity.outgoingHelmholtzMultipole m 1) (unitCircleCurve t - 0) (ν t) *
          (curveSpeed (deriv unitCircleCurve) t : ℂ) * (1 : ℂ)) *
        ((Real.besselJ m (1 * ‖(!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0‖) : ℂ) *
          star (Elasticity.polarPhasor
            ((!₂[(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0) ^ m)))
      (helmholtzDoubleLayerPotential 1 unitCircleCurve ν 0 1 (fun _ ↦ 1)
        !₂[(1 / 2 : ℝ), 0]) := by
  intro ν
  refine helmholtzDoubleLayerPotential_hasSum_qbx one_pos zero_le_one
    isClosedCurve_unitCircleCurve.continuousOn
    (continuousOn_const.congr fun t _ ↦ curveSpeed_deriv_unitCircleCurve t)
    (isClosedCurve_unitCircleCurve.continuousOn.congr fun t _ ↦
      outerUnitNormalParam_deriv_unitCircleCurve t)
    intervalIntegrable_const fun t _ ↦ ?_
  rw [sub_zero, sub_zero, norm_witness_half, norm_unitCircleCurve]; norm_num

end Witnesses

end BoundaryElement
