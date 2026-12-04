module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.Sets.Opens
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.NormRpow
import PaperLib.Analysis.PDE.StableSemilinear.SuperharmonicBall
import PaperLib.Analysis.PDE.StableSemilinear.SuperharmonicAnnulusKernel

/-!
# Distributional Superharmonicity and Weighted Annular Gradient L¹ Estimates

Distributional superharmonicity (`-Δ u ≥ 0`) on `EuclideanSpace ℝ (Fin n)` and weighted annular
gradient `L¹` estimates in dimension `n ≥ 3`:

1. **Distributional superharmonicity** (`IsDistributionalSuperharmonic`): locally integrable
   functions satisfying `-∫ x, u x * Δ φ x ≥ 0` for all nonnegative test functions `φ ∈ 𝓓(⊤, ℝ)`,
   with closure under addition, nonnegative scaling, `C²` superharmonicity, and smooth
   mollification (`Δ (φ.normed volume ⋆ u) ≤ 0`).
2. **Weighted annular gradient `L¹` estimate**: for `n ≥ 3` and `0 < r < R`, any `C²` or
   distributionally superharmonic `W^{1,1}_loc` function `u` with weak gradient `g` obeys
   `∫ x in ball 0 R \ closedBall 0 r, ‖g x‖ * ‖x‖ ^ (1 - n) ≤ C * (⨍_{A_in} |u| + ⨍_{A_out} |u|)`,
   where `A_in = ball 0 (r / 2) \ closedBall 0 (r / 4)` and
   `A_out = ball 0 (4 * R) \ closedBall 0 (2 * R)`.

## Main declarations

- `TauCeti.PDE.IsDistributionalSuperharmonic`: predicate for locally integrable functions
  satisfying `-Δ u ≥ 0` in the sense of distributions on `ℝⁿ`.
- `TauCeti.PDE.exists_setIntegral_norm_fderiv_mul_rpow_annulus_le`: weighted annular gradient
  `L¹` estimate for `C²` superharmonic functions in dimension `n ≥ 3`.
- `TauCeti.PDE.exists_setIntegral_norm_weakGrad_mul_rpow_annulus_le`: weighted annular gradient
  `L¹` estimate for distributionally superharmonic `W^{1,1}_loc` functions in dimension `n ≥ 3`.
- `TauCeti.PDE.isDistributionalSuperharmonic_neg_norm_sq` and
  `TauCeti.PDE.not_isDistributionalSuperharmonic_norm_sq`: non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin n)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric
  PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Distributional Superharmonicity -/

section DistributionalSuperharmonic

/-- A locally integrable function `u : ℝⁿ → ℝ` is **distributionally superharmonic** if
`-Δ u ≥ 0` in the sense of distributions: for every nonnegative test function
`φ ∈ 𝓓(⊤, ℝ)`, `0 ≤ -∫ x, u x * Δ φ x`. -/
def IsDistributionalSuperharmonic {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable u volume ∧
    ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
      (∀ x, 0 ≤ φ x) → 0 ≤ -∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x

/-- Definitional unfolding of `IsDistributionalSuperharmonic`. -/
theorem isDistributionalSuperharmonic_def {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDistributionalSuperharmonic u ↔
      LocallyIntegrable u volume ∧
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          (∀ x, 0 ≤ φ x) → 0 ≤ -∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := Iff.rfl

/-- Characterization of `IsDistributionalSuperharmonic` via nonpositive pairing with `Δ φ`. -/
@[simp, grind =]
theorem isDistributionalSuperharmonic_iff {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsDistributionalSuperharmonic u ↔
      LocallyIntegrable u volume ∧
        ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ),
          (∀ x, 0 ≤ φ x) → ∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ 0 := by
  simp [isDistributionalSuperharmonic_def]

/-- A distributionally superharmonic function is locally integrable with respect to `volume`. -/
theorem IsDistributionalSuperharmonic.locallyIntegrable {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsDistributionalSuperharmonic u) :
    LocallyIntegrable u volume := hu.1

/-- Pairing a distributionally superharmonic function with the Laplacian of any nonnegative
test function is nonpositive. -/
theorem IsDistributionalSuperharmonic.integral_mul_laplacian_nonpos {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsDistributionalSuperharmonic u)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ)) (hφ : ∀ x, 0 ≤ φ x) :
    ∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x ≤ 0 := neg_nonneg.1 (hu.2 φ hφ)

/-- Every `C²` function on `ℝⁿ` with `Δ u ≤ 0` everywhere is distributionally superharmonic. -/
theorem IsDistributionalSuperharmonic.of_contDiff {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (hΔ : ∀ x, Δ u x ≤ 0) :
    IsDistributionalSuperharmonic u := by
  refine ⟨hu.continuous.locallyIntegrable, fun φ hφ ↦ ?_⟩
  have hgreen := hu.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  rw [show ∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =
      ∫ x, (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * Δ u x by
    simpa only [smul_eq_mul, mul_comm (u _)] using hgreen, neg_nonneg]
  exact integral_nonpos_of_ae (.of_forall fun x ↦ mul_nonpos_of_nonneg_of_nonpos (hφ x) (hΔ x))

/-- Sum of two distributionally superharmonic functions is distributionally superharmonic. -/
theorem IsDistributionalSuperharmonic.add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : IsDistributionalSuperharmonic u) (hv : IsDistributionalSuperharmonic v) :
    IsDistributionalSuperharmonic (u + v) := by
  refine ⟨hu.1.add hv.1, fun φ hφ ↦ ?_⟩
  have hi (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : LocallyIntegrable w volume) :
      Integrable (fun x ↦ w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) volume := by
    simpa [smul_eq_mul] using hw.integrable_smul_right_of_hasCompactSupport
      ((φ.contDiff.of_le (by simp)).continuous_laplacian) φ.hasCompactSupport.laplacian
  have hadd : ∫ x, (u + v) x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =
      (∫ x, u x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) +
        ∫ x, v x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    simp_rw [Pi.add_apply, add_mul]; exact integral_add (hi u hu.1) (hi v hv.1)
  change 0 ≤ -∫ x, (u + v) x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
  rw [hadd, neg_add]; exact add_nonneg (hu.2 φ hφ) (hv.2 φ hφ)

/-- Nonnegative scalar multiple of a distributionally superharmonic function is distributionally
superharmonic. -/
theorem IsDistributionalSuperharmonic.smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsDistributionalSuperharmonic u) :
    IsDistributionalSuperharmonic (c • u) := by
  refine ⟨hu.1.smul c, fun φ hφ ↦ ?_⟩
  rw [show (fun x ↦ (c • u) x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) =
      fun x ↦ c * (u x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) by
    funext x; simp [smul_eq_mul, mul_assoc], integral_const_mul, ← mul_neg]
  exact mul_nonneg hc (hu.2 φ hφ)

/-- Mollifying a distributionally superharmonic function with a nonnegative `ContDiffBump` yields a
smooth function with pointwise nonpositive Laplacian. -/
theorem IsDistributionalSuperharmonic.laplacian_normed_convolution_nonpos {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsDistributionalSuperharmonic u)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x ≤ 0 := by
  have hΔ : Δ (φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x =
      ∫ t, u t * Δ (φ.normed volume) (x - t) := by
    rw [(convolution_flip (L := lsmul ℝ ℝ)).symm,
      φ.hasCompactSupport_normed.laplacian_convolution_right _ hu.locallyIntegrable
        (φ.contDiff_normed.of_le (n := ∞) (by simp))]
    simp_rw [convolution_def, flip_apply, lsmul_apply, smul_eq_mul, mul_comm (u _)]
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    ⟨fun t ↦ φ.normed volume (x - t), φ.contDiff_normed.comp (contDiff_const.sub contDiff_id),
      φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x), fun _ _ ↦ trivial⟩
  have hΔψ : ∀ t, Δ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) t = Δ (φ.normed volume) (x - t) :=
    fun t ↦ by
    have hcomp : (ψ : EuclideanSpace ℝ (Fin n) → ℝ) =
        fun z ↦ (fun w ↦ φ.normed volume ((-1 : ℝ) • w)) (z + (-x)) := by
      funext z; change φ.normed volume (x - z) = _; simp [neg_add_eq_sub]
    rw [hcomp, laplacian_comp_add_right (fun w ↦ φ.normed volume ((-1 : ℝ) • w)) (-x),
      laplacian_comp_smul_right]
    simp [neg_add_eq_sub]
  rw [hΔ]; simpa only [hΔψ] using hu.integral_mul_laplacian_nonpos ψ fun t ↦ φ.nonneg_normed _

end DistributionalSuperharmonic

/-! ### 2. Weighted Annular Gradient L¹ Estimate -/

section AnnulusEstimate

private lemma setIntegral_norm_fderiv_mul_rpow_annulus_le_raw {n : ℕ} (hn : 3 ≤ n)
    {r R K_η : ℝ} (hr : 0 < r) (hrR : r < R) (hKη : 0 < K_η)
    {η u : EuclideanSpace ℝ (Fin n) → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    (hη_rng : ∀ y, η y ∈ Icc 0 1) (hη_cs : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ ball 0 (4 * R) \ closedBall 0 (r / 4))
    (hη_one : ∀ y ∈ closedBall 0 (2 * R) \ ball 0 (r / 2), η =ᶠ[𝓝 y] 1)
    (hfdη_S : tsupport (fderiv ℝ η) ⊆
      (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R)))
    (hΔη_S : ∀ y ∉
      (ball 0 (r / 2) \ closedBall 0 (r / 4)) ∪ (ball 0 (4 * R) \ closedBall 0 (2 * R)),
      Δ η y = 0)
    (hbd_in : ∀ y ∈ ball 0 (r / 2) \ closedBall 0 (r / 4),
      ‖fderiv ℝ η y‖ ≤ K_η / r ∧ ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / r ^ 2 ∧
        |Δ η y| ≤ (n : ℝ) * (K_η / r ^ 2))
    (hbd_out : ∀ y ∈ ball 0 (4 * R) \ closedBall 0 (2 * R),
      ‖fderiv ℝ η y‖ ≤ K_η / R ∧ ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ K_η / R ^ 2 ∧
        |Δ η y| ≤ (n : ℝ) * (K_η / R ^ 2))
    (hu : ContDiff ℝ 2 u) (hΔu : ∀ x, Δ u x ≤ 0) :
    let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    let C₀ : ℝ := ((n : ℝ) * ωₙ)⁻¹
    let C_H : ℝ := ((n : ℝ) + 1) * C₀
    let C_conv : ℝ := (n : ℝ) * ωₙ * (6 * (2 : ℝ) ^ (n - 1 : ℕ))
    let C_ψ_in : ℝ := (n : ℝ) * K_η * (4 : ℝ) ^ (n - 2 : ℕ) +
      2 * K_η * ((n : ℝ) - 2) * (4 : ℝ) ^ (n - 1 : ℕ)
    let C_ψ_out : ℝ := (n : ℝ) * K_η * (1 : ℝ) ^ (n - 2 : ℕ) +
      2 * K_η * ((n : ℝ) - 2) * (1 : ℝ) ^ (n - 1 : ℕ)
    let C_ker_in : ℝ := C₀ * (2 : ℝ) ^ (n - 1 : ℕ) * ((n : ℝ) * ωₙ)
    let C_ker_out : ℝ := C₀ * ((n : ℝ) * ωₙ)
    let C_h_in : ℝ := (2 : ℝ) ^ n * ((n : ℝ) * ωₙ)
    let C_h_out : ℝ := (n : ℝ) * ωₙ
    let C_A_in : ℝ := C₀ * C_conv * C_ψ_in + (n : ℝ) * K_η * C_ker_in +
      2 * (n : ℝ) ^ 2 * (K_η * C_ker_in + K_η * C_H * C_h_in)
    let C_A_out : ℝ := C₀ * C_conv * C_ψ_out + (n : ℝ) * K_η * C_ker_out +
      2 * (n : ℝ) ^ 2 * (K_η * C_ker_out + K_η * C_H * C_h_out)
    ∫ x in ball 0 R \ closedBall 0 r, ‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ)) ≤
      (C_A_in * (r ^ (-(n : ℝ)) * ∫ y in ball 0 (r / 2) \ closedBall 0 (r / 4), |u y|)) +
        C_A_out * (R ^ (-(n : ℝ)) * ∫ y in ball 0 (4 * R) \ closedBall 0 (2 * R), |u y|) := by
  intro ωₙ C₀ C_H C_conv C_ψ_in C_ψ_out C_ker_in C_ker_out C_h_in C_h_out C_A_in C_A_out
  have : NeZero n := ⟨by omega⟩
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hR : 0 < R := hr.trans hrR
  have hω_pos : 0 < ωₙ := volume_real_unitBall_pos n
  let A : Set (EuclideanSpace ℝ (Fin n)) := ball 0 R \ closedBall 0 r
  let A_in : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (r / 2) \ closedBall 0 (r / 4)
  let A_out : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (4 * R) \ closedBall 0 (2 * R)
  let S : Set (EuclideanSpace ℝ (Fin n)) := A_in ∪ A_out
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (4 * R) \ closedBall 0 (r / 4)
  let U : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (5 * R) \ closedBall 0 (r / 8)
  have hA_m : MeasurableSet A := measurableSet_ball.diff measurableSet_closedBall
  have hAin_m : MeasurableSet A_in := measurableSet_ball.diff measurableSet_closedBall
  have hAout_m : MeasurableSet A_out := measurableSet_ball.diff measurableSet_closedBall
  have hS_m : MeasurableSet S := hAin_m.union hAout_m
  have hS₁_m : MeasurableSet S₁ := measurableSet_ball.diff measurableSet_closedBall
  have hU_open : IsOpen U := isOpen_ball.sdiff isClosed_closedBall
  have hη_U : tsupport η ⊆ U := hη_supp.trans (sdiff_subset_sdiff
    (ball_subset_ball (by linarith)) (closedBall_subset_closedBall (by linarith)))
  have hdisj : Disjoint A_in A_out := disjoint_left.2 fun y hy1 hy2 ↦ by
    have h1 : ‖y‖ < r / 2 := mem_ball_zero_iff.1 hy1.1
    have h2 : 2 * R < ‖y‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hy2.2)
    linarith
  have hdist : ∀ x ∈ A, ∀ y ∈ S, min (r / 2) R ≤ ‖x - y‖ := fun x hx y hy ↦ by
    have hx_lt : ‖x‖ < R := mem_ball_zero_iff.1 hx.1
    have hx_gt : r < ‖x‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hx.2)
    rcases hy with hy | hy
    · have hy_lt : ‖y‖ < r / 2 := mem_ball_zero_iff.1 hy.1
      exact (min_le_left _ _).trans (by linarith [norm_sub_norm_le x y])
    · have hy_gt : 2 * R < ‖y‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hy.2)
      exact (min_le_right _ _).trans (by linarith [norm_sub_norm_le y x, norm_sub_rev x y])
  have hu_int_S : IntegrableOn (fun y ↦ |u y|) S :=
    (hu.continuous.abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 (4 * R))).mono_set
      (union_subset (sdiff_subset.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)))) (sdiff_subset.trans ball_subset_closedBall))
  have hu_int_Ain : IntegrableOn (fun y ↦ |u y|) A_in := hu_int_S.mono_set subset_union_left
  have hu_int_Aout : IntegrableOn (fun y ↦ |u y|) A_out := hu_int_S.mono_set subset_union_right
  have hsplit := norm_fderiv_le_potential_split hn hU_open hS_m hη_cd
    (fun y ↦ (hη_rng y).1) hη_cs hη_U (fun x hx ↦ hη_one x (sdiff_subset_sdiff
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))) hx))
    hΔη_S hfdη_S hu.contDiffOn (fun x _ ↦ hΔu x) hu_int_S (lt_min (half_pos hr) hR) hdist
  have hg₁_nn : ∀ y, 0 ≤ η y * (-Δ u y) := fun y ↦ mul_nonneg (hη_rng y).1 (neg_nonneg.2 (hΔu y))
  have hg₁_cont : Continuous (fun y ↦ η y * (-Δ u y)) :=
    hη_cd.continuous.mul hu.continuous_laplacian.neg
  have hker_int_bd (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ S₁) :
      ∫⁻ x in A, ENNReal.ofReal (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) ≤
        ENNReal.ofReal (C₀ * C_conv * ‖y‖ ^ (2 - (n : ℝ))) := by
    have hy0 : y ≠ 0 := fun h ↦ by
      have := hy.2; rw [h, mem_closedBall_zero_iff, norm_zero] at this; linarith
    obtain ⟨hconv_int, hconv_le⟩ := integrable_and_integral_norm_sub_rpow_mul_norm_rpow_le hn hy0
    calc ∫⁻ x in A, ENNReal.ofReal
            (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ)))
        ≤ ∫⁻ x in A, ENNReal.ofReal (C₀ * (‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)))) :=
          setLIntegral_mono' hA_m fun x _ ↦ ENNReal.ofReal_le_ofReal (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (norm_fderiv_newtonianKernel_le_rpow hn (x - y))
              (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ ∫⁻ x, ENNReal.ofReal (C₀ * (‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)))) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (C₀ * ∫ x, ‖x - y‖ ^ (1 - (n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₀)]
          rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal hconv_int
            (.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (norm_nonneg _) _)), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (C₀ * C_conv * ‖y‖ ^ (2 - (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hconv_le (by positivity))
  have hI1_green := integral_cutoff_mul_neg_laplacian_rpow_le hn hr hrR hKη.le hη_cd hη_cs
    hη_supp hη_one (fun y hy ↦ ⟨(hbd_in y hy).1, (hbd_in y hy).2.2⟩)
    (fun y hy ↦ ⟨(hbd_out y hy).1, (hbd_out y hy).2.2⟩) hu
  have hI1 : ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal
        ((η y * (-Δ u y)) * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ)))) ≤
      ENNReal.ofReal (C₀ * C_conv *
        ((C_ψ_in * r ^ (-(n : ℝ)) * ∫ y in A_in, |u y|) +
          C_ψ_out * R ^ (-(n : ℝ)) * ∫ y in A_out, |u y|)) := by
    have hm_ker : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin n) ↦
        ‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) :=
      (((measurable_fderiv_newtonianKernel n (by omega)).comp
        (measurable_fst.sub measurable_snd)).norm).mul (by fun_prop)
    refine (setLIntegral_lintegral_ofReal_mul_le hS₁_m hg₁_cont.measurable hg₁_nn
      (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_supp h)])
      hm_ker hker_int_bd).trans ?_
    have hint1 : Integrable (fun y ↦ (η y * (-Δ u y)) * ‖y‖ ^ (2 - (n : ℝ))) := by
      refine ((hg₁_cont.integrable_of_hasCompactSupport hη_cs.mul_right).norm.mul_const
        ((r / 4) ^ (2 - (n : ℝ)))).mono'
        ((hg₁_cont.measurable.mul (by fun_prop)).aestronglyMeasurable) (.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ S₁
      · have hyr : r / 4 < ‖y‖ := not_le.1 (by simpa [S₁, mem_closedBall_zero_iff] using hy.2)
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hyr.le
          (by linarith)) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hη_supp h)]
    calc ∫⁻ y in S₁, ENNReal.ofReal ((η y * (-Δ u y)) * (C₀ * C_conv * ‖y‖ ^ (2 - (n : ℝ))))
        ≤ ∫⁻ y, ENNReal.ofReal ((C₀ * C_conv) * ((η y * (-Δ u y)) * ‖y‖ ^ (2 - (n : ℝ)))) :=
          (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun y ↦ by ring_nf)
      _ = ENNReal.ofReal (C₀ * C_conv) *
            ENNReal.ofReal (∫ y, (η y * (-Δ u y)) * ‖y‖ ^ (2 - (n : ℝ))) := by
          simp_rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C₀ * C_conv)]
          rw [lintegral_const_mul _ (show Measurable fun y : EuclideanSpace ℝ (Fin n) ↦
                ENNReal.ofReal ((η y * (-Δ u y)) * ‖y‖ ^ (2 - (n : ℝ))) from
              (hg₁_cont.measurable.mul (by fun_prop)).ennreal_ofReal),
            ofReal_integral_eq_lintegral_ofReal hint1 (.of_forall fun y ↦ mul_nonneg (hg₁_nn y)
              (Real.rpow_nonneg (norm_nonneg _) _))]
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hI1_green (by positivity))
  let K_tot : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun x y ↦
    (|Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
      2 * (n : ℝ) ^ 2 * (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
        ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ))
  have hm_K : Measurable (Function.uncurry K_tot) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |Δ η p.2|) := (continuous_abs.comp (hη_cd.of_le
          (by simp)).continuous_laplacian).measurable.comp measurable_snd
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖fderiv ℝ (newtonianKernel n) (p.1 - p.2)‖) :=
      ((measurable_fderiv_newtonianKernel n (by omega)).comp
        (measurable_fst.sub measurable_snd)).norm
    have hm3 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖fderiv ℝ (fderiv ℝ η) p.2‖) :=
      ((hη_cd.fderiv_right (m := 1) (by simp)).continuous_fderiv one_ne_zero).norm.measurable.comp
        measurable_snd
    have hm4 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖fderiv ℝ η p.2‖) :=
      ((hη_cd.of_le (by norm_num)).continuous_fderiv one_ne_zero).norm.measurable.comp
        measurable_snd
    exact ((hm1.mul hm2).add (measurable_const.mul ((hm3.mul hm2).add (hm4.mul
      (measurable_const.mul (by fun_prop)))))).mul (by fun_prop)
  have hA_sub_compl : A ⊆ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ := fun _ h ↦ h.2
  have hI23_in :
      ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (A_in.indicator (fun z ↦ |u z|) y * K_tot x y) ≤
        ENNReal.ofReal ((C_A_in - C₀ * C_conv * C_ψ_in) * r ^ (-(n : ℝ)) * ∫ y in A_in, |u y|) := by
    have hpow_half {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (m : ℕ) (hm : -s = m) :
        (t / 2) ^ s = (2 : ℝ) ^ m * t ^ s := by
      rw [Real.div_rpow ht zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, hm,
        Real.rpow_natCast, mul_comm]
    have hker_in (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ A_in) :
        ∫⁻ x in A, ENNReal.ofReal
          (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) ≤
          ENNReal.ofReal (C_ker_in * r ^ (2 - (n : ℝ))) := by
      have hpt_ker (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ A) :
          ‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ)) ≤
            (C₀ * (2 : ℝ) ^ (n - 1 : ℕ)) * ‖x‖ ^ (2 - 2 * (n : ℝ)) := by
        have hx_gt : r < ‖x‖ := not_le.1 (by simpa [A, mem_closedBall_zero_iff] using hx.2)
        have hy_lt : ‖y‖ < r / 2 := mem_ball_zero_iff.1 hy.1
        have h1 : ‖fderiv ℝ (newtonianKernel n) (x - y)‖ ≤
            C₀ * ((2 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (1 - (n : ℝ))) :=
          (norm_fderiv_newtonianKernel_le n (by omega) (x := x - y) (by linarith : 0 < ‖x‖ / 2)
            (by linarith [norm_sub_norm_le x y])).trans_eq (by
              rw [hpow_half (norm_nonneg x) (1 - (n : ℝ)) (n - 1) (by
                rw [Nat.cast_sub (by omega)]; ring)])
        calc ‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))
            ≤ (C₀ * ((2 : ℝ) ^ (n - 1 : ℕ) * ‖x‖ ^ (1 - (n : ℝ)))) * ‖x‖ ^ (1 - (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (C₀ * (2 : ℝ) ^ (n - 1 : ℕ)) * ‖x‖ ^ (2 - 2 * (n : ℝ)) := by
              rw [mul_assoc, mul_assoc, ← Real.rpow_add (hr.trans hx_gt),
                show (1 - (n : ℝ)) + (1 - (n : ℝ)) = 2 - 2 * (n : ℝ) by ring, ← mul_assoc]
      refine (setLIntegral_mono' hA_m fun x hx ↦
        ENNReal.ofReal_le_ofReal (hpt_ker x hx)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin n)) (s := 2 - 2 * (n : ℝ)) hr).2
          (by rw [finrank_euclideanSpace_fin]; linarith) |>.mono_set hA_sub_compl
          |>.const_mul _) (.of_forall fun _ ↦ by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (setIntegral_annulus_rpow_compl_le (s := 2 - 2 * (n : ℝ)) (r := r) (R := R)
          (by omega) hr (by linarith)) (by positivity)).trans_eq (by
          rw [show (n : ℝ) + (2 - 2 * (n : ℝ)) = 2 - (n : ℝ) by ring, ← mul_assoc]))
    have hh_in (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ A_in) :
        ∫⁻ x in A, ENNReal.ofReal (‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))) ≤
          ENNReal.ofReal (C_h_in * r ^ (1 - (n : ℝ))) := by
      have hpt_h (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ A) :
          ‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ)) ≤
            (2 : ℝ) ^ n * ‖x‖ ^ (1 - 2 * (n : ℝ)) := by
        have hx_gt : r < ‖x‖ := not_le.1 (by simpa [A, mem_closedBall_zero_iff] using hx.2)
        have hy_lt : ‖y‖ < r / 2 := mem_ball_zero_iff.1 hy.1
        have h1 : ‖x - y‖ ^ (-(n : ℝ)) ≤ (2 : ℝ) ^ n * ‖x‖ ^ (-(n : ℝ)) :=
          (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [norm_sub_norm_le x y])
            (by linarith)).trans_eq (hpow_half (norm_nonneg x) (-(n : ℝ)) n (by ring))
        calc ‖x - y‖ ^ (-(n : ℝ)) * ‖x‖ ^ (1 - (n : ℝ))
            ≤ ((2 : ℝ) ^ n * ‖x‖ ^ (-(n : ℝ))) * ‖x‖ ^ (1 - (n : ℝ)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (2 : ℝ) ^ n * ‖x‖ ^ (1 - 2 * (n : ℝ)) := by
              rw [mul_assoc, ← Real.rpow_add (hr.trans hx_gt),
                show -(n : ℝ) + (1 - (n : ℝ)) = 1 - 2 * (n : ℝ) by ring]
      refine (setLIntegral_mono' hA_m fun x hx ↦
        ENNReal.ofReal_le_ofReal (hpt_h x hx)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_norm_rpow_compl_closedBall_iff
        (E := EuclideanSpace ℝ (Fin n)) (s := 1 - 2 * (n : ℝ)) hr).2
          (by rw [finrank_euclideanSpace_fin]; linarith) |>.mono_set hA_sub_compl
          |>.const_mul _) (.of_forall fun _ ↦ by positivity), integral_const_mul]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
        (setIntegral_annulus_rpow_compl_le (s := 1 - 2 * (n : ℝ)) (r := r) (R := R)
          (by omega) hr (by linarith)) (by positivity)).trans_eq (by
          rw [show (n : ℝ) + (1 - 2 * (n : ℝ)) = 1 - (n : ℝ) by ring, ← mul_assoc]))
    refine (lintegral_annulus_branch_le (C_ker := C_ker_in) (C_h := C_h_in) (by omega) hA_m hAin_m
      hu.continuous hu_int_Ain hm_K hr hKη.le (by positivity) (by positivity) hbd_in
      hker_in hh_in).trans_eq ?_
    congr 1; dsimp [C_A_in]; ring
  have hI23_out :
      ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (A_out.indicator (fun z ↦ |u z|) y * K_tot x y) ≤
        ENNReal.ofReal ((C_A_out - C₀ * C_conv * C_ψ_out) * R ^ (-(n : ℝ)) *
          ∫ y in A_out, |u y|) := by
    refine (lintegral_annulus_branch_le (C_ker := C_ker_out) (C_h := C_h_out) (by omega) hA_m
      hAout_m hu.continuous hu_int_Aout hm_K hR hKη.le (by positivity) (by positivity) hbd_out
      (fun y hy ↦ ?_) (fun y hy ↦ ?_)).trans_eq ?_
    · refine (setLIntegral_mono' hA_m fun x hx ↦ ENNReal.ofReal_le_ofReal ?_).trans
        ((ofReal_integral_eq_lintegral_ofReal ((integrableOn_norm_rpow_ball
          (E := EuclideanSpace ℝ (Fin n)) (s := 1 - (n : ℝ))
            (by rw [finrank_euclideanSpace_fin]; linarith)).mono_set sdiff_subset
          |>.const_mul (C₀ * R ^ (1 - (n : ℝ))))
          (.of_forall fun _ ↦ by positivity)).symm.le.trans (ENNReal.ofReal_le_ofReal (by
            rw [integral_const_mul]
            exact (mul_le_mul_of_nonneg_left
              (setIntegral_annulus_rpow_ball_le (r := r) (R := R) hR) (by positivity)).trans_eq
              (by
                have hpow : R ^ (1 - (n : ℝ)) * R = R ^ (2 - (n : ℝ)) := by
                  conv_lhs => rhs; rw [← Real.rpow_one R]
                  rw [← Real.rpow_add hR]; ring_nf
                dsimp [C_ker_out, ωₙ]; rw [← hpow]; ring))))
      have hx_lt : ‖x‖ < R := mem_ball_zero_iff.1 hx.1
      have hy_gt : 2 * R < ‖y‖ := not_le.1 (by simpa [A_out, mem_closedBall_zero_iff] using hy.2)
      exact mul_le_mul_of_nonneg_right (norm_fderiv_newtonianKernel_le n (by omega) (x := x - y) hR
        (by linarith [norm_sub_norm_le y x, norm_sub_rev x y]))
        (Real.rpow_nonneg (norm_nonneg _) _)
    · refine (setLIntegral_mono' hA_m fun x hx ↦ ENNReal.ofReal_le_ofReal ?_).trans
        ((ofReal_integral_eq_lintegral_ofReal ((integrableOn_norm_rpow_ball
          (E := EuclideanSpace ℝ (Fin n)) (s := 1 - (n : ℝ))
            (by rw [finrank_euclideanSpace_fin]; linarith)).mono_set sdiff_subset
          |>.const_mul (R ^ (-(n : ℝ))))
          (.of_forall fun _ ↦ by positivity)).symm.le.trans (ENNReal.ofReal_le_ofReal (by
            rw [integral_const_mul]
            exact (mul_le_mul_of_nonneg_left
              (setIntegral_annulus_rpow_ball_le (r := r) (R := R) hR) (by positivity)).trans_eq
              (by
                have hpow : R ^ (-(n : ℝ)) * R = R ^ (1 - (n : ℝ)) := by
                  conv_lhs => rhs; rw [← Real.rpow_one R]
                  rw [← Real.rpow_add hR]; ring_nf
                dsimp [C_h_out, ωₙ]; rw [← hpow]; ring))))
      have hx_lt : ‖x‖ < R := mem_ball_zero_iff.1 hx.1
      have hy_gt : 2 * R < ‖y‖ := not_le.1 (by simpa [A_out, mem_closedBall_zero_iff] using hy.2)
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR
        (by linarith [norm_sub_norm_le y x, norm_sub_rev x y]) (by linarith))
        (Real.rpow_nonneg (norm_nonneg _) _)
    · congr 1; dsimp [C_A_out]; ring
  have hpt (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ A) :
      ENNReal.ofReal (‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ))) ≤
        (∫⁻ y, ENNReal.ofReal
          ((η y * (-Δ u y)) * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))))) +
        (∫⁻ y, ENNReal.ofReal (A_in.indicator (fun z ↦ |u z|) y * K_tot x y)) +
        ∫⁻ y, ENNReal.ofReal (A_out.indicator (fun z ↦ |u z|) y * K_tot x y) := by
    have hsplit_x := mul_le_mul_of_nonneg_right (hsplit x hx)
      (Real.rpow_nonneg (norm_nonneg x) (1 - (n : ℝ)))
    have hi_a : IntegrableOn
        (fun y ↦ |u y| * |Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖) S := by
      have hMΔ (y) (hy : y ∈ S) : |Δ η y| ≤
          max ((n : ℝ) * (K_η / r ^ 2)) ((n : ℝ) * (K_η / R ^ 2)) := by
        rcases hy with hy | hy
        · exact (hbd_in y hy).2.2.trans (le_max_left _ _)
        · exact (hbd_out y hy).2.2.trans (le_max_right _ _)
      refine (hu_int_S.const_mul (max ((n : ℝ) * (K_η / r ^ 2)) ((n : ℝ) * (K_η / R ^ 2)) *
        (C₀ * (min (r / 2) R) ^ (1 - (n : ℝ))))).mono'
        ((hu_int_S.aestronglyMeasurable.mul (continuous_abs.comp (hη_cd.of_le
          (by simp)).continuous_laplacian).measurable.aestronglyMeasurable).mul
          (((measurable_fderiv_newtonianKernel n (by omega)).comp
            (measurable_const.sub measurable_id)).norm.aestronglyMeasurable))
        ((ae_restrict_iff' hS_m).2 (.of_forall fun y hy ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul (mul_le_mul_of_nonneg_left (hMΔ y hy) (abs_nonneg _))
            (norm_fderiv_newtonianKernel_le n (by omega) (lt_min (half_pos hr) hR)
              (hdist x hx y hy)) (norm_nonneg _) (by positivity)).trans_eq (by ring)))
    have hi_b := integrableOn_abs_mul_cutoffKernel (by omega) hS_m hη_cd hu_int_S
        (C_H := C_H) (by positivity) fun y hy ↦ by
      have h1' : ‖fderiv ℝ η y‖ ≤ max (K_η / r) (K_η / R) := by
        rcases hy with hy | hy
        · exact (hbd_in y hy).1.trans (le_max_left _ _)
        · exact (hbd_out y hy).1.trans (le_max_right _ _)
      have h2' : ‖fderiv ℝ (fderiv ℝ η) y‖ ≤ max (K_η / r ^ 2) (K_η / R ^ 2) := by
        rcases hy with hy | hy
        · exact (hbd_in y hy).2.1.trans (le_max_left _ _)
        · exact (hbd_out y hy).2.1.trans (le_max_right _ _)
      exact add_le_add (mul_le_mul h2' (norm_fderiv_newtonianKernel_le n (by omega)
        (lt_min (half_pos hr) hR) (hdist x hx y hy)) (norm_nonneg _) (by positivity))
        (mul_le_mul h1' (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
          (lt_min (half_pos hr) hR) (hdist x hx y hy) (neg_nonpos.2 (Nat.cast_nonneg n)))
          (by positivity)) (by positivity) (by positivity))
    have hi_K : IntegrableOn (fun y ↦ |u y| * K_tot x y) S :=
      IntegrableOn.congr_fun ((hi_a.mul_const (‖x‖ ^ (1 - (n : ℝ)))).add
        ((hi_b.mul_const (‖x‖ ^ (1 - (n : ℝ)))).const_mul (2 * (n : ℝ) ^ 2)))
        (fun y _ ↦ by dsimp [K_tot]; ring) hS_m
    have h2_eq : (∫ y in S, |u y| * |Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖) *
          ‖x‖ ^ (1 - (n : ℝ)) +
        2 * (n : ℝ) ^ 2 * (∫ y in S, |u y| *
          (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
           ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ))))) * ‖x‖ ^ (1 - (n : ℝ)) =
        (∫ y, A_in.indicator (fun z ↦ |u z|) y * K_tot x y) +
          ∫ y, A_out.indicator (fun z ↦ |u z|) y * K_tot x y := by
      rw [← integral_mul_const, mul_assoc (2 * (n : ℝ) ^ 2), ← integral_mul_const,
        ← integral_const_mul, ← integral_add (hi_a.mul_const _) ((hi_b.mul_const _).const_mul _),
        show ∫ y in S, |u y| * |Δ η y| * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ *
            ‖x‖ ^ (1 - (n : ℝ)) + 2 * (n : ℝ) ^ 2 * (|u y| *
            (‖fderiv ℝ (fderiv ℝ η) y‖ * ‖fderiv ℝ (newtonianKernel n) (x - y)‖ +
              ‖fderiv ℝ η y‖ * (C_H * ‖x - y‖ ^ (-(n : ℝ)))) * ‖x‖ ^ (1 - (n : ℝ))) =
          ∫ y in S, |u y| * K_tot x y from setIntegral_congr_fun hS_m fun y _ ↦ by
            dsimp [K_tot]; ring,
        setIntegral_union hdisj hAout_m (hi_K.mono_set subset_union_left)
          (hi_K.mono_set subset_union_right),
        ← integral_indicator hAin_m, ← integral_indicator hAout_m]
      congr 1 <;> refine integral_congr_ae (.of_forall fun y ↦ ?_) <;>
        [by_cases hy : y ∈ A_in; by_cases hy : y ∈ A_out] <;> simp [hy]
    have h1_eq : (∫ y, (η y * (-Δ u y)) * ‖fderiv ℝ (newtonianKernel n) (x - y)‖) *
          ‖x‖ ^ (1 - (n : ℝ)) =
        ∫ y, (η y * (-Δ u y)) * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) := by
      rw [← integral_mul_const]; exact integral_congr_ae (.of_forall fun y ↦ by ring)
    have hle' : ‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ)) ≤
        (∫ y, (η y * (-Δ u y)) * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ)))) +
          (∫ y, A_in.indicator (fun z ↦ |u z|) y * K_tot x y) +
          ∫ y, A_out.indicator (fun z ↦ |u z|) y * K_tot x y := by
      refine hsplit_x.trans_eq ?_; rw [add_mul, add_mul, add_assoc, h1_eq, h2_eq, ← add_assoc]
    have hnn1 : 0 ≤ ∫ y, (η y * (-Δ u y)) *
        (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))) :=
      integral_nonneg fun y ↦ mul_nonneg (hg₁_nn y) (by positivity)
    have hnnK (T : Set (EuclideanSpace ℝ (Fin n))) :
        0 ≤ ∫ y, T.indicator (fun z ↦ |u z|) y * K_tot x y :=
      integral_nonneg fun _ ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
        (by dsimp [K_tot]; positivity)
    refine (ENNReal.ofReal_le_ofReal hle').trans ?_
    rw [ENNReal.ofReal_add (add_nonneg hnn1 (hnnK A_in)) (hnnK A_out),
      ENNReal.ofReal_add hnn1 (hnnK A_in)]
    exact add_le_add (add_le_add
        (ofReal_integral_le_lintegral_ofReal_of_nonneg fun y ↦
          mul_nonneg (hg₁_nn y) (by positivity))
        (ofReal_integral_le_lintegral_ofReal_of_nonneg fun _ ↦
          mul_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
            (by dsimp [K_tot]; positivity)))
      (ofReal_integral_le_lintegral_ofReal_of_nonneg fun _ ↦
        mul_nonneg (indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)
          (by dsimp [K_tot]; positivity))
  have h_int_A : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ))) A := by
    have h1 : IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ * r ^ (1 - (n : ℝ))) (closedBall 0 R) :=
      ((hu.continuous_fderiv (by norm_num)).norm.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R)).mul_const (r ^ (1 - (n : ℝ)))
    refine (h1.mono_set (sdiff_subset.trans ball_subset_closedBall)).mono'
      ((hu.continuous_fderiv (by norm_num)).norm.measurable.mul
        (measurable_norm.pow_const _)).aestronglyMeasurable
      ((ae_restrict_iff' hA_m).2 (.of_forall fun x hx ↦ by
        have hx_gt : r < ‖x‖ := not_le.1 (by simpa [A, mem_closedBall_zero_iff] using hx.2)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr hx_gt.le
          (by linarith)) (norm_nonneg _)))
  have hm_I1 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ∫⁻ y, ENNReal.ofReal
      ((η y * (-Δ u y)) * (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ)))) :=
    (((hg₁_cont.measurable.comp measurable_snd).mul ((((measurable_fderiv_newtonianKernel n
      (by omega)).comp (measurable_fst.sub measurable_snd)).norm).mul
      ((measurable_norm.comp measurable_fst).pow_const
        (1 - (n : ℝ))))).ennreal_ofReal).lintegral_prod_right'
  have hm_I2 {T : Set (EuclideanSpace ℝ (Fin n))} (hTm : MeasurableSet T) :
      Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
        ∫⁻ y, ENNReal.ofReal (T.indicator (fun z ↦ |u z|) y * K_tot x y) :=
    (((Measurable.indicator (hu.continuous.abs.measurable) hTm).comp measurable_snd).mul
      hm_K).ennreal_ofReal.lintegral_prod_right'
  have hm_I12 : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦
      (∫⁻ y, ENNReal.ofReal ((η y * (-Δ u y)) *
        (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))))) +
      ∫⁻ y, ENNReal.ofReal (A_in.indicator (fun z ↦ |u z|) y * K_tot x y) :=
    hm_I1.add (hm_I2 hAin_m)
  have hfinal_lint : ∫⁻ x in A, ENNReal.ofReal (‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ))) ≤
      ENNReal.ofReal (C_A_in * (r ^ (-(n : ℝ)) * ∫ y in A_in, |u y|) +
        C_A_out * (R ^ (-(n : ℝ)) * ∫ y in A_out, |u y|)) := by
    calc ∫⁻ x in A, ENNReal.ofReal (‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ)))
        ≤ (∫⁻ x in A, ∫⁻ y, ENNReal.ofReal ((η y * (-Δ u y)) *
              (‖fderiv ℝ (newtonianKernel n) (x - y)‖ * ‖x‖ ^ (1 - (n : ℝ))))) +
            (∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (A_in.indicator (fun z ↦ |u z|) y * K_tot x y)) +
            ∫⁻ x in A, ∫⁻ y, ENNReal.ofReal (A_out.indicator (fun z ↦ |u z|) y * K_tot x y) := by
          rw [← lintegral_add_left hm_I1, ← lintegral_add_left hm_I12]
          exact setLIntegral_mono' hA_m hpt
      _ ≤ ENNReal.ofReal (C₀ * C_conv *
            ((C_ψ_in * r ^ (-(n : ℝ)) * ∫ y in A_in, |u y|) +
              C_ψ_out * R ^ (-(n : ℝ)) * ∫ y in A_out, |u y|)) +
          ENNReal.ofReal ((C_A_in - C₀ * C_conv * C_ψ_in) * r ^ (-(n : ℝ)) *
            ∫ y in A_in, |u y|) +
          ENNReal.ofReal ((C_A_out - C₀ * C_conv * C_ψ_out) * R ^ (-(n : ℝ)) *
            ∫ y in A_out, |u y|) := add_le_add (add_le_add hI1 hI23_in) hI23_out
      _ = _ := by
          have hn2 : 0 ≤ (n : ℝ) - 2 := by linarith
          have hCψin_nn : 0 ≤ C_ψ_in := by dsimp [C_ψ_in]; positivity
          have hCψout_nn : 0 ≤ C_ψ_out := by dsimp [C_ψ_out]; positivity
          have h1 : 0 ≤ C_A_in - C₀ * C_conv * C_ψ_in := by
            dsimp [C_A_in]; linarith [show 0 ≤ (n : ℝ) * K_η * C_ker_in +
              2 * (n : ℝ) ^ 2 * (K_η * C_ker_in + K_η * C_H * C_h_in) by positivity]
          have h2 : 0 ≤ C_A_out - C₀ * C_conv * C_ψ_out := by
            dsimp [C_A_out]; linarith [show 0 ≤ (n : ℝ) * K_η * C_ker_out +
              2 * (n : ℝ) ^ 2 * (K_η * C_ker_out + K_η * C_H * C_h_out) by positivity]
          have h1' : 0 ≤ (C_A_in - C₀ * C_conv * C_ψ_in) * r ^ (-(n : ℝ)) *
              ∫ y in A_in, |u y| := mul_nonneg (mul_nonneg h1 (Real.rpow_nonneg hr.le _))
            (setIntegral_nonneg hAin_m fun _ _ ↦ abs_nonneg _)
          have h2' : 0 ≤ (C_A_out - C₀ * C_conv * C_ψ_out) * R ^ (-(n : ℝ)) *
              ∫ y in A_out, |u y| := mul_nonneg (mul_nonneg h2 (Real.rpow_nonneg hR.le _))
            (setIntegral_nonneg hAout_m fun _ _ ↦ abs_nonneg _)
          rw [← ENNReal.ofReal_add (by positivity) h1', ← ENNReal.ofReal_add (by positivity) h2']
          congr 1; ring
  rw [← ofReal_integral_eq_lintegral_ofReal h_int_A
    (.of_forall fun _ ↦ by positivity)] at hfinal_lint
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg ?_ (mul_nonneg
    (Real.rpow_nonneg hr.le _) (setIntegral_nonneg hAin_m fun _ _ ↦ abs_nonneg _)))
    (mul_nonneg ?_ (mul_nonneg (Real.rpow_nonneg hR.le _)
      (setIntegral_nonneg hAout_m fun _ _ ↦ abs_nonneg _))))).1 hfinal_lint
  · have : 0 ≤ (n : ℝ) - 2 := by linarith
    dsimp [C_A_in, C_ψ_in]; positivity
  · have : 0 ≤ (n : ℝ) - 2 := by linarith
    dsimp [C_A_out, C_ψ_out]; positivity

/-- **Weighted annular gradient `L¹` estimate for `C²` superharmonic functions.**
For every dimension `n ≥ 3`, there exists `C > 0` such that every `C²` function `u : ℝⁿ → ℝ` with
`Δ u ≤ 0` everywhere satisfies
`∫ x in ball 0 R \ closedBall 0 r, ‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - n) ≤`
`  C * (⨍_{A_in} |u| + ⨍_{A_out} |u|)`
for all `0 < r < R`. -/
theorem exists_setIntegral_norm_fderiv_mul_rpow_annulus_le (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R : ℝ}, 0 < r → r < R →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ 2 u → (∀ x, Δ u x ≤ 0) →
        ∫ x in ball 0 R \ closedBall 0 r, ‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ)) ≤
          C * ((⨍ z in ball 0 (r / 2) \ closedBall 0 (r / 4), |u z|) +
            ⨍ z in ball 0 (4 * R) \ closedBall 0 (2 * R), |u z|) := by
  obtain ⟨K_η, hK_η_pos, hcut⟩ := exists_annular_cutoff_bounds n
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  let ωₙ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω_pos : 0 < ωₙ := volume_real_unitBall_pos n
  let C₀ : ℝ := ((n : ℝ) * ωₙ)⁻¹
  let C_H : ℝ := ((n : ℝ) + 1) * C₀
  let C_conv : ℝ := (n : ℝ) * ωₙ * (6 * (2 : ℝ) ^ (n - 1 : ℕ))
  let C_ψ_in : ℝ := (n : ℝ) * K_η * (4 : ℝ) ^ (n - 2 : ℕ) +
    2 * K_η * ((n : ℝ) - 2) * (4 : ℝ) ^ (n - 1 : ℕ)
  let C_ψ_out : ℝ := (n : ℝ) * K_η * (1 : ℝ) ^ (n - 2 : ℕ) +
    2 * K_η * ((n : ℝ) - 2) * (1 : ℝ) ^ (n - 1 : ℕ)
  let C_ker_in : ℝ := C₀ * (2 : ℝ) ^ (n - 1 : ℕ) * ((n : ℝ) * ωₙ)
  let C_ker_out : ℝ := C₀ * ((n : ℝ) * ωₙ)
  let C_h_in : ℝ := (2 : ℝ) ^ n * ((n : ℝ) * ωₙ)
  let C_h_out : ℝ := (n : ℝ) * ωₙ
  let C_A_in : ℝ := C₀ * C_conv * C_ψ_in + (n : ℝ) * K_η * C_ker_in +
    2 * (n : ℝ) ^ 2 * (K_η * C_ker_in + K_η * C_H * C_h_in)
  let C_A_out : ℝ := C₀ * C_conv * C_ψ_out + (n : ℝ) * K_η * C_ker_out +
    2 * (n : ℝ) ^ 2 * (K_η * C_ker_out + K_η * C_H * C_h_out)
  let C : ℝ := max C_A_in C_A_out * ((4 : ℝ) ^ n * ωₙ) + 1
  have hCA_out_nn : 0 ≤ C_A_out := by
    have : 0 ≤ (n : ℝ) - 2 := by linarith
    dsimp [C_A_out, C_ψ_out]; positivity
  have hC_pos : 0 < C := by
    dsimp [C]; linarith [mul_nonneg (hCA_out_nn.trans (le_max_right C_A_in C_A_out))
      (by positivity : 0 ≤ (4 : ℝ) ^ n * ωₙ)]
  refine ⟨C, hC_pos, fun {r R} hr hrR u hu hΔu ↦ ?_⟩
  have hR : 0 < R := hr.trans hrR
  obtain ⟨η, hη_cd, hη_rng, hη_cs, hη_supp, hη_one, hfdη_S, hΔη_S, hbd_in, hbd_out⟩ :=
    hcut hr hrR
  have hraw := setIntegral_norm_fderiv_mul_rpow_annulus_le_raw hn hr hrR hK_η_pos hη_cd hη_rng
    hη_cs hη_supp hη_one hfdη_S hΔη_S hbd_in hbd_out hu hΔu
  have hr_avg := rpow_neg_mul_setIntegral_le_setAverage (n := n) (a := r / 4) (b := r / 2)
    (c := 4) (t := r) (u := u) (by omega) (by positivity) (by linarith) hr
    (by linarith : r / 2 ≤ 4 * r)
  have hR_avg := rpow_neg_mul_setIntegral_le_setAverage (n := n) (a := 2 * R) (b := 4 * R)
    (c := 4) (t := R) (u := u) (by omega) (by positivity) (by linarith) hR
    (le_rfl : 4 * R ≤ 4 * R)
  have ha1 : 0 ≤ r ^ (-(n : ℝ)) * ∫ y in ball 0 (r / 2) \ closedBall 0 (r / 4), |u y| :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (setIntegral_nonneg
      (measurableSet_ball.diff measurableSet_closedBall) fun _ _ ↦ abs_nonneg _)
  have ha2 : 0 ≤ R ^ (-(n : ℝ)) * ∫ y in ball 0 (4 * R) \ closedBall 0 (2 * R), |u y| :=
    mul_nonneg (Real.rpow_nonneg hR.le _) (setIntegral_nonneg
      (measurableSet_ball.diff measurableSet_closedBall) fun _ _ ↦ abs_nonneg _)
  have havg_nn (s : Set (EuclideanSpace ℝ (Fin n))) : 0 ≤ ⨍ z in s, |u z| := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ ↦ abs_nonneg _)
  calc ∫ x in ball 0 R \ closedBall 0 r, ‖fderiv ℝ u x‖ * ‖x‖ ^ (1 - (n : ℝ))
      ≤ (C_A_in * (r ^ (-(n : ℝ)) * ∫ y in ball 0 (r / 2) \ closedBall 0 (r / 4), |u y|)) +
          C_A_out * (R ^ (-(n : ℝ)) * ∫ y in ball 0 (4 * R) \ closedBall 0 (2 * R), |u y|) := hraw
    _ ≤ max C_A_in C_A_out *
          ((r ^ (-(n : ℝ)) * ∫ y in ball 0 (r / 2) \ closedBall 0 (r / 4), |u y|) +
            R ^ (-(n : ℝ)) * ∫ y in ball 0 (4 * R) \ closedBall 0 (2 * R), |u y|) := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) ha1)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) ha2)
    _ ≤ max C_A_in C_A_out *
          (((4 : ℝ) ^ n * ωₙ) * (⨍ z in ball 0 (r / 2) \ closedBall 0 (r / 4), |u z|) +
            ((4 : ℝ) ^ n * ωₙ) * ⨍ z in ball 0 (4 * R) \ closedBall 0 (2 * R), |u z|) :=
          mul_le_mul_of_nonneg_left (add_le_add hr_avg hR_avg) (hCA_out_nn.trans (le_max_right _ _))
    _ ≤ C * ((⨍ z in ball 0 (r / 2) \ closedBall 0 (r / 4), |u z|) +
          ⨍ z in ball 0 (4 * R) \ closedBall 0 (2 * R), |u z|) := by
          rw [← mul_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
            (add_nonneg (havg_nn _) (havg_nn _))

private lemma tendsto_setIntegral_norm_normed_convolution_mul {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : EuclideanSpace ℝ (Fin n) → F} (hf : LocallyIntegrable f volume)
    {φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hφ0 : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {ρ : ℝ} (hS_sub : S ⊆ closedBall 0 ρ)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_m : Measurable w) (hw_nn : ∀ x, 0 ≤ w x)
    {M : ℝ} (hM : 0 ≤ M) (hw_le : ∀ x ∈ S, w x ≤ M) :
    Tendsto (fun k ↦ ∫ x in S, ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ * w x)
      atTop (𝓝 (∫ x in S, ‖f x‖ * w x)) := by
  have hconv_cont (k) : Continuous ((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) :=
    (φ k).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
      (φ k).continuous_normed hf
  have hlint := tendsto_setLIntegral_enorm_normed_convolution_sub hφ0 hf (isCompact_closedBall 0 ρ)
  have hdiff_tend : Tendsto (fun k ↦ ∫ x in closedBall 0 ρ,
      ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖) atTop (𝓝 0) := by
    have h_eq (k) : ENNReal.ofReal (∫ x in closedBall 0 ρ,
          ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖) =
        ∫⁻ x in closedBall 0 ρ,
          ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ₑ := by
      have hi : IntegrableOn (fun x ↦ ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖)
          (closedBall 0 ρ) :=
        (((hconv_cont k).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).sub
          (hf.integrableOn_isCompact (isCompact_closedBall 0 ρ))).norm
      rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ ↦ norm_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_closedBall fun x _ ↦ ofReal_norm _
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlint.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall
      fun _ _ ↦ norm_nonneg _)]
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (by simpa only [← h_eq k] using hN k hk)
  have hf_int : IntegrableOn (fun x ↦ ‖f x‖ * w x) S :=
    ((hf.integrableOn_isCompact (isCompact_closedBall 0 ρ)).mono_set hS_sub
      |>.norm.mul_const M).mono'
      (hf.aestronglyMeasurable.restrict.norm.mul hw_m.aestronglyMeasurable)
      ((ae_restrict_iff' hS).2 (.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nn x))]
        exact mul_le_mul_of_nonneg_left (hw_le x hx) (norm_nonneg _)))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hdiff_tend.const_mul (M + 1)).eventually (Iio_mem_nhds (by simpa using hε)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hfk_int : IntegrableOn
      (fun x ↦ ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ * w x) S :=
    (((hconv_cont k).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).mono_set hS_sub
      |>.norm.mul_const M).mono'
      ((hconv_cont k).norm.aestronglyMeasurable.mul hw_m.aestronglyMeasurable)
      ((ae_restrict_iff' hS).2 (.of_forall fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hw_nn x))]
        exact mul_le_mul_of_nonneg_left (hw_le x hx) (norm_nonneg _)))
  have hdiff_int : IntegrableOn (fun x ↦ ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖)
      (closedBall 0 ρ) :=
    (((hconv_cont k).continuousOn.integrableOn_compact (isCompact_closedBall 0 ρ)).sub
      (hf.integrableOn_isCompact (isCompact_closedBall 0 ρ))).norm
  rw [Real.dist_eq, ← integral_sub hfk_int hf_int]
  calc |∫ x in S, ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ * w x - ‖f x‖ * w x|
      ≤ ∫ x in S, |‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x‖ * w x - ‖f x‖ * w x| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in S, M * ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ := by
        refine setIntegral_mono_on (hfk_int.sub hf_int).abs
          ((hdiff_int.mono_set hS_sub).const_mul M) hS fun x hx ↦ ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (hw_nn x), mul_comm M]
        exact mul_le_mul (abs_norm_sub_norm_le _ _) (hw_le x hx) (hw_nn x) (norm_nonneg _)
    _ = M * ∫ x in S, ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ :=
        integral_const_mul _ _
    _ ≤ (M + 1) * ∫ x in closedBall 0 ρ,
          ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] f) x - f x‖ :=
        mul_le_mul (by linarith) (setIntegral_mono_set hdiff_int
          (.of_forall fun _ ↦ norm_nonneg _) hS_sub.eventuallySubset)
          (setIntegral_nonneg hS fun _ _ ↦ norm_nonneg _) (by positivity)
    _ < ε := by
        simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (by positivity)
          (setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ norm_nonneg _))] using hN k hk

/-- **Weighted annular gradient `L¹` estimate for distributionally superharmonic `W^{1,1}_loc`
functions.** For every dimension `n ≥ 3`, there exists `C > 0` such that every locally integrable
distributionally superharmonic function `u` with weak gradient `g` on `ℝⁿ` satisfies
`∫ x in ball 0 R \ closedBall 0 r, ‖g x‖ * ‖x‖ ^ (1 - n) ≤ C * (⨍_{A_in} |u| + ⨍_{A_out} |u|)`
for all `0 < r < R`. -/
theorem exists_setIntegral_norm_weakGrad_mul_rpow_annulus_le (n : ℕ) (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ {r R : ℝ}, 0 < r → r < R →
      ∀ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
        HasWeakFDerivOn volume ⊤ u g → IsDistributionalSuperharmonic u →
        ∫ x in ball 0 R \ closedBall 0 r, ‖g x‖ * ‖x‖ ^ (1 - (n : ℝ)) ≤
          C * ((⨍ z in ball 0 (r / 2) \ closedBall 0 (r / 4), |u z|) +
            ⨍ z in ball 0 (4 * R) \ closedBall 0 (2 * R), |u z|) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_setIntegral_norm_fderiv_mul_rpow_annulus_le n hn
  refine ⟨C, hC_pos, fun {r R} hr hrR u g hg hu ↦ ?_⟩
  let φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ContDiffBump.shrinking one_pos
  have hφ0 := ContDiffBump.tendsto_rOut_shrinking one_pos (c := (0 : EuclideanSpace ℝ (Fin n)))
  let uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] u
  have hu_loc : LocallyIntegrable u volume := hu.locallyIntegrable
  have hg_loc : LocallyIntegrable g volume :=
    locallyIntegrableOn_univ.1 hg.locallyIntegrableOn_deriv
  have hfd_eq (k : ℕ) : fderiv ℝ (uk k) = (φ k).normed volume ⋆[lsmul ℝ ℝ, volume] g := by
    ext1 x
    have hflip : uk k = u ⋆[(lsmul ℝ ℝ).flip, volume] (φ k).normed volume :=
      (convolution_flip (L := lsmul ℝ ℝ)).symm
    rw [hflip, hg.fderiv_convolution_right hu_loc hg_loc _ (φ k).contDiff_normed
      (φ k).hasCompactSupport_normed x fun _ _ ↦ trivial, convolution_flip (L := lsmul ℝ ℝ)]
  have hle (k : ℕ) :
      ∫ x in ball 0 R \ closedBall 0 r,
        ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] g) x‖ * ‖x‖ ^ (1 - (n : ℝ)) ≤
      C * ((⨍ z in ball 0 (r / 2) \ closedBall 0 (r / 4), |uk k z|) +
        ⨍ z in ball 0 (4 * R) \ closedBall 0 (2 * R), |uk k z|) := by
    rw [← hfd_eq k]
    exact hC hr hrR (uk k) ((φ k).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      ((φ k).contDiff_normed (n := 2)) hu_loc) (hu.laplacian_normed_convolution_nonpos (φ k))
  let A : Set (EuclideanSpace ℝ (Fin n)) := ball 0 R \ closedBall 0 r
  have hL_tend : Tendsto (fun k ↦ ∫ x in A,
      ‖((φ k).normed volume ⋆[lsmul ℝ ℝ, volume] g) x‖ * ‖x‖ ^ (1 - (n : ℝ))) atTop
      (𝓝 (∫ x in A, ‖g x‖ * ‖x‖ ^ (1 - (n : ℝ)))) :=
    tendsto_setIntegral_norm_normed_convolution_mul hg_loc hφ0
      (measurableSet_ball.diff measurableSet_closedBall) (sdiff_subset.trans ball_subset_closedBall)
      (by fun_prop) (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hr.le _)
      fun x hx ↦ Real.rpow_le_rpow_of_nonpos hr
        (not_le.1 (by simpa [A, mem_closedBall_zero_iff] using hx.2)).le
        (by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn])
  have hAvg {a b : ℝ} (hb : 0 ≤ b) :
      Tendsto (fun k ↦ ⨍ z in ball 0 b \ closedBall 0 a, |uk k z|) atTop
        (𝓝 (⨍ z in ball 0 b \ closedBall 0 a, |u z|)) := by
    simp only [setAverage_eq, smul_eq_mul]
    refine Tendsto.const_mul _ ?_
    simpa only [Real.norm_eq_abs, mul_one] using
      tendsto_setIntegral_norm_normed_convolution_mul hu_loc hφ0
        (measurableSet_ball.diff measurableSet_closedBall)
        (sdiff_subset.trans ball_subset_closedBall) measurable_const (fun _ ↦ zero_le_one)
        zero_le_one fun _ _ ↦ le_rfl
  exact le_of_tendsto_of_tendsto hL_tend
    (((hAvg (by linarith)).add (hAvg (by linarith))).const_mul C) (.of_forall hle)

end AnnulusEstimate

/-! ### 3. Non-Vacuity Witnesses -/

section NonVacuity

/-- The quadratic function `x ↦ -‖x‖ ^ 2` satisfies `Δ (-‖x‖ ^ 2) = -2n ≤ 0` and is therefore
distributionally superharmonic. -/
theorem isDistributionalSuperharmonic_neg_norm_sq {n : ℕ} :
    IsDistributionalSuperharmonic (fun x : EuclideanSpace ℝ (Fin n) ↦ -‖x‖ ^ 2) :=
  IsDistributionalSuperharmonic.of_contDiff (contDiff_norm_sq ℝ).neg fun x ↦ by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ -‖x‖ ^ 2) = -(fun x ↦ ‖x‖ ^ 2) from rfl,
      laplacian_neg]
    simp only [Pi.neg_apply, laplacian_norm_sq, finrank_euclideanSpace_fin]
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- In dimension `n ≥ 1`, `x ↦ ‖x‖ ^ 2` has `Δ (‖x‖ ^ 2) = 2n > 0` and is therefore not
distributionally superharmonic. -/
theorem not_isDistributionalSuperharmonic_norm_sq {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsDistributionalSuperharmonic (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by
  intro h
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) :=
    ⟨b, b.contDiff, b.hasCompactSupport, fun _ _ ↦ trivial⟩
  have hle := h.integral_mul_laplacian_nonpos φ b.nonneg'
  have hgreen := (contDiff_norm_sq ℝ).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian
    (μ := volume) φ
  simp only [smul_eq_mul, laplacian_norm_sq, finrank_euclideanSpace_fin] at hgreen
  have hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 * Δ (φ : _ → ℝ) x := by
    rw [show (∫ x, ‖x‖ ^ 2 * Δ (φ : _ → ℝ) x) = ∫ x, Δ (φ : _ → ℝ) x * ‖x‖ ^ 2 from
      integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _), hgreen, integral_mul_const]
    exact mul_pos (b.integral_pos (μ := volume)) (by positivity)
  linarith

end NonVacuity

end TauCeti.PDE
