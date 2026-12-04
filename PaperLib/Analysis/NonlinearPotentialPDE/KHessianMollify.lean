/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.BallHessianSolver
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianBarrier
public import PaperLib.Analysis.NonlinearPotentialPDE.KHessianSubharmonic

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeDuality
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth Radial Mollification of Bounded $k$-Subharmonic Functions

Constructs a standard smooth radially symmetric mollifier `radMollifier ε` on
`E = EuclideanSpace ℝ (Fin (n + 1))` and proves:

1. Global `C^∞` regularity, support, integral normalization, and continuity convergence of
   `pvMoll ε f`.
2. First-order integration by parts `kh_int_mul_pDeriv_eq_neg` and second-order Green's
   identity `integral_mul_laplacian_eq_integral_laplacian_mul` on open subsets of `E`.
3. Radial Green potential `F ‖x‖` giving the exact harmonic radial mean-value identity and
   monotonicity `pvMoll ε₁ v ≤ pvMoll ε₂ v` for `C²` subharmonic functions, without polar
   coordinates or spherical surface integrals.
4. Shell-partition radial mean-value inequality for bounded upper semicontinuous functions
   satisfying harmonic comparison on balls, via Moreau–Yosida inf-convolution and Stone–Weierstrass
   approximation.
5. Preservation of `k`-admissibility, monotonicity in `ε`, upper bound `uR ≤ pvMoll ε uR`, and
   pointwise convergence `pvMoll ε uR x ↓ uR x` for bounded viscosity `k`-subharmonic functions.
-/

public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

namespace TauCeti.PDE

section KHessianMollify

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### 1. Standard Radial Mollifier and Convolution Properties -/

/-- Smooth radial cutoff `t ↦ smoothTransition (2 * (1 - t^2))`, equal to `1` for `|t| ≤ 1/2`,
strictly positive for `|t| < 1`, and `0` for `|t| ≥ 1`. -/
def radBump (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * (1 - t ^ 2))

theorem radBump_nonneg (t : ℝ) : 0 ≤ radBump t :=
  Real.smoothTransition.nonneg _

theorem radBump_le_one (t : ℝ) : radBump t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem radBump_eq_one_of_abs_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : radBump t = 1 := by
  unfold radBump
  apply Real.smoothTransition.one_of_one_le
  have hsq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg t]) ht
  linarith

theorem radBump_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : radBump t = 0 := by
  unfold radBump
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (1 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  linarith

theorem radBump_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < radBump t := by
  unfold radBump
  apply Real.smoothTransition.pos_of_pos
  have hsq : t ^ 2 < 1 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  linarith

theorem contDiff_radBump : ContDiff ℝ (⊤ : ℕ∞) radBump := by
  unfold radBump
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2)))

theorem contDiff_radBump_norm : ContDiff ℝ (⊤ : ℕ∞) (fun x : E => radBump ‖x‖) := by
  have heq : (fun x : E => radBump ‖x‖) =
      fun x : E => Real.smoothTransition (2 * (1 - ‖x‖ ^ 2)) := rfl
  rw [heq]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

theorem hasCompactSupport_radBump_norm : HasCompactSupport (fun x : E => radBump ‖x‖) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hx (radBump_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (norm_nonneg x)]; exact hnot.le))

/-- Normalization constant `∫_{ℝ^{n+1}} radBump ‖y‖ dy > 0`. -/
def radBumpIntegral (n : ℕ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin (n + 1)), radBump ‖y‖

theorem radBumpIntegral_pos (n : ℕ) : 0 < radBumpIntegral n := by
  unfold radBumpIntegral
  have hne : radBump ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ ≠ 0 := by
    rw [norm_zero, radBump_eq_one_of_abs_le_half (by norm_num)]
    exact one_ne_zero
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (contDiff_radBump_norm (n := n)).continuous hasCompactSupport_radBump_norm
    (fun y => radBump_nonneg ‖y‖) hne

/-- Standard smooth radially symmetric mollifier of radius `ε > 0` on `ℝ^{n+1}`. -/
@[expose] def radMollifier (ε : ℝ) (x : E) : ℝ :=
  (radBumpIntegral n)⁻¹ * ε⁻¹ ^ (n + 1) * radBump ‖ε⁻¹ • x‖

@[simp]
theorem radMollifier_def (ε : ℝ) (x : E) :
    radMollifier (n := n) ε x = (radBumpIntegral n)⁻¹ * ε⁻¹ ^ (n + 1) * radBump ‖ε⁻¹ • x‖ := rfl

theorem radMollifier_nonneg {ε : ℝ} (hε : 0 < ε) (x : E) : 0 ≤ radMollifier ε x := by
  unfold radMollifier
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (radBumpIntegral_pos n).le)
    (pow_nonneg (inv_nonneg.mpr hε.le) _)) (radBump_nonneg _)

theorem radMollifier_neg (ε : ℝ) (x : E) : radMollifier ε (-x) = radMollifier ε x := by
  simp only [radMollifier, smul_neg, norm_neg]

theorem radMollifier_eq_zero_of_le_norm {ε : ℝ} (hε : 0 < ε) {x : E} (hx : ε ≤ ‖x‖) :
    radMollifier ε x = 0 := by
  unfold radMollifier
  have hnorm : 1 ≤ |‖ε⁻¹ • x‖| := by
    rw [abs_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
      inv_mul_eq_div, one_le_div hε]
    exact hx
  rw [radBump_eq_zero_of_one_le_abs hnorm, mul_zero]

theorem contDiff_radMollifier (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radMollifier (n := n) ε) := by
  unfold radMollifier
  exact contDiff_const.mul ((contDiff_radBump_norm (n := n)).comp (contDiff_id.const_smul ε⁻¹))

theorem hasCompactSupport_radMollifier {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radMollifier (n := n) ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) ε) ?_
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hx (radMollifier_eq_zero_of_le_norm hε hnot.le)

theorem tsupport_radMollifier_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (radMollifier (n := n) ε) ⊆ closedBall (0 : E) ε := by
  refine closure_minimal ?_ isClosed_closedBall
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnot
  rw [mem_closedBall_zero_iff, not_le] at hnot
  exact hx (radMollifier_eq_zero_of_le_norm hε hnot.le)

theorem integral_radMollifier {ε : ℝ} (hε : 0 < ε) :
    ∫ x : E, radMollifier ε x = 1 := by
  unfold radMollifier
  rw [integral_const_mul,
    volume.integral_comp_inv_smul_of_nonneg (fun y : E => radBump ‖y‖) hε.le]
  have hfin : Module.finrank ℝ E = n + 1 := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  rw [hfin, smul_eq_mul]
  change (radBumpIntegral n)⁻¹ * ε⁻¹ ^ (n + 1) * (ε ^ (n + 1) * radBumpIntegral n) = 1
  have hI : radBumpIntegral n ≠ 0 := (radBumpIntegral_pos n).ne'
  have hεp : ε ^ (n + 1) ≠ 0 := pow_ne_zero _ hε.ne'
  rw [inv_pow]
  field_simp [hI, hεp]

/-- Radial mollification of `f : E → ℝ` at scale `ε > 0`. -/
def pvMoll (ε : ℝ) (f : E → ℝ) : E → ℝ :=
  (radMollifier (n := n) ε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

theorem mollify_apply (ε : ℝ) (f : E → ℝ) (x : E) :
    pvMoll ε f x = ∫ y : E, radMollifier ε y * f (x - y) := by
  rfl

theorem mollify_eq_integral_add (ε : ℝ) (f : E → ℝ) (x : E) :
    pvMoll ε f x = ∫ y : E, radMollifier ε y * f (x + y) := by
  rw [mollify_apply, ← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [radMollifier_neg, sub_neg_eq_add]

theorem mollify_eq_integral_sub (ε : ℝ) (f : E → ℝ) (x : E) :
    pvMoll ε f x = ∫ z : E, radMollifier ε (x - z) * f z := by
  rw [mollify_apply]
  exact integral_sub_left_eq_self (fun y => radMollifier ε y * f (x - y)) volume x |>.symm.trans
    (integral_congr_ae (Filter.Eventually.of_forall fun z => by simp [sub_sub_cancel]))

theorem contDiff_pvMoll {ε : ℝ} (hε : 0 < ε) {f : E → ℝ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (pvMoll ε f) :=
  (hasCompactSupport_radMollifier hε).contDiff_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_radMollifier ε) hf

theorem tendsto_mollify_of_continuousAt {f : E → ℝ} {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hf_int : ∀ ε ∈ Ioo 0 R, Integrable (fun y : E => radMollifier ε y * f (x₀ - y)))
    (hf_cont : ContinuousAt f x₀) :
    Tendsto (fun ε : ℝ => pvMoll ε f x₀) (𝓝[>] 0) (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hf_cont (η / 2) (half_pos hη)
  refine ⟨min δ R, lt_min hδ hR, fun ε hε_pos hε_lt => ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_ltδ : ε < δ := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε0] using hε_lt)
    (min_le_left _ _)
  have hε_ltR : ε < R := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε0] using hε_lt)
    (min_le_right _ _)
  rw [Real.dist_eq, mollify_apply]
  have h1 : f x₀ = ∫ y : E, radMollifier ε y * f x₀ := by
    rw [integral_mul_const, integral_radMollifier hε0, one_mul]
  have hint_r : Integrable (radMollifier (n := n) ε) :=
    (contDiff_radMollifier ε).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hε0)
  have hint_c : Integrable (fun y : E => radMollifier ε y * f x₀) := hint_r.mul_const (f x₀)
  rw [h1, ← integral_sub (hf_int ε ⟨hε0, hε_ltR⟩) hint_c]
  have hsub_eq : (fun y : E => radMollifier ε y * f (x₀ - y) - radMollifier ε y * f x₀) =
      fun y : E => radMollifier ε y * (f (x₀ - y) - f x₀) := funext fun y => by ring
  rw [hsub_eq]
  have hpt : ∀ y : E, ‖radMollifier ε y * (f (x₀ - y) - f x₀)‖ ≤
      radMollifier ε y * (η / 2) := fun y => by
    by_cases hy : ‖y‖ < ε
    · rw [norm_mul, Real.norm_of_nonneg (radMollifier_nonneg hε0 y), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (radMollifier_nonneg hε0 y)
      have hd : dist (x₀ - y) x₀ < δ := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans hε_ltδ
      have hlt : |f (x₀ - y) - f x₀| < η / 2 := by simpa [Real.dist_eq] using hδ_cont hd
      exact hlt.le
    · rw [radMollifier_eq_zero_of_le_norm hε0 (not_lt.mp hy), zero_mul, norm_zero, zero_mul]
  have hnorm_le : |∫ y : E, radMollifier ε y * (f (x₀ - y) - f x₀)| ≤ η / 2 := by
    calc |∫ y : E, radMollifier ε y * (f (x₀ - y) - f x₀)|
        ≤ ∫ y : E, ‖radMollifier ε y * (f (x₀ - y) - f x₀)‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun y : E => radMollifier ε y * (f (x₀ - y) - f x₀))
      _ ≤ ∫ y : E, radMollifier ε y * (η / 2) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hint_r.mul_const (η / 2)) (Filter.Eventually.of_forall hpt)
      _ = η / 2 := by rw [integral_mul_const, integral_radMollifier hε0, one_mul]
  linarith

/-! ### 2. First-Order Integration by Parts and Green's Identity on `ℝ^{n+1}` -/

/-- `i`-th coordinate partial derivative on `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[expose] def khPartDeriv (i : Fin (n + 1)) (u : E → ℝ) (x : E) : ℝ :=
  _root_.fderiv ℝ u x (EuclideanSpace.single i 1)

@[simp]
theorem khPartDeriv_def (i : Fin (n + 1)) (u : E → ℝ) (x : E) :
    khPartDeriv (n := n) i u x = _root_.fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

theorem hessianMatrix_eq_partialDeriv (u : E → ℝ) (x : E) (i j : Fin (n + 1)) :
    euclidHessian u x i j = khPartDeriv i (khPartDeriv j u) x := by
  rw [euclidHessian_apply]
  rfl

theorem trace_hessianMatrix_eq_sum_partialDeriv (u : E → ℝ) (x : E) :
    (euclidHessian u x).trace = ∑ i : Fin (n + 1), khPartDeriv i (khPartDeriv i u) x := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, hessianMatrix_eq_partialDeriv]

private theorem continuous_mul_of_tsupport_subset {U : Set E} (hU : IsOpen U) {f g : E → ℝ}
    (hf : ContinuousOn f U) (hg : Continuous g) (hsub : tsupport g ⊆ U) :
    Continuous (fun x : E => f x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
  · have hx_not : x ∉ tsupport g := fun h => hx (hsub h)
    have hev : (fun y : E => f y * g y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      have hopen : IsOpen (tsupport g)ᶜ := (isClosed_tsupport g).isOpen_compl
      filter_upwards [hopen.mem_nhds hx_not] with y hy
      have hg0 : g y = 0 := by
        by_contra hne
        exact hy (subset_tsupport g hne)
      simp [hg0]
    exact continuousAt_const.congr hev.symm

private theorem hasCompactSupport_mul_left {f g : E → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x : E => f x * g x) :=
  HasCompactSupport.mul_left hg

private theorem tsupport_partialDeriv_subset {v : E → ℝ} (i : Fin (n + 1)) :
    tsupport (khPartDeriv i v) ⊆ tsupport v := by
  refine closure_minimal ?_ (isClosed_tsupport v)
  intro x hx
  simp only [Function.mem_support, ne_eq] at hx
  by_contra hnot
  have hopen : IsOpen (tsupport v)ᶜ := (isClosed_tsupport v).isOpen_compl
  have hev : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    Filter.mem_of_superset (hopen.mem_nhds hnot) fun y hy => by
      by_contra hne; exact hy (subset_tsupport v hne)
  have hfd0 : _root_.fderiv ℝ v x = 0 := by
    rw [hev.fderiv_eq]; exact (hasFDerivAt_const (0 : ℝ) x).fderiv
  exact hx (by simp [khPartDeriv, hfd0])

/-- **First-order integration by parts on `ℝ^{n+1}`**: if `u ∈ C¹(U)`, `v ∈ C¹(E)` has compact
support with `tsupport v ⊆ U`, then `∫ u ∂_i v = -∫ (∂_i u) v`. -/
theorem kh_int_mul_pDeriv_eq_neg {U : Set E} (hU : IsOpen U) {u v : E → ℝ}
    (hu : ContDiffOn ℝ 1 u U) (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport v) (htsupp : tsupport v ⊆ U) (i : Fin (n + 1)) :
    ∫ x : E, u x * khPartDeriv i v x = - ∫ x : E, khPartDeriv i u x * v x := by
  have hdv_cont : Continuous (khPartDeriv i v) :=
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hdu_cont : ContinuousOn (khPartDeriv i u) U :=
    ((hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have htsupp_dv : tsupport (khPartDeriv i v) ⊆ U :=
    (tsupport_partialDeriv_subset i).trans htsupp
  have hsupp_dv : HasCompactSupport (khPartDeriv i v) :=
    HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
      ((subset_tsupport _).trans (tsupport_partialDeriv_subset i))
  have hint_udv : Integrable (fun x : E => u x * khPartDeriv i v x) :=
    (continuous_mul_of_tsupport_subset hU hu.continuousOn hdv_cont
      htsupp_dv).integrable_of_hasCompactSupport (hasCompactSupport_mul_left hsupp_dv)
  have hint_duv : Integrable (fun x : E => khPartDeriv i u x * v x) :=
    (continuous_mul_of_tsupport_subset hU hdu_cont hv.continuous
      htsupp).integrable_of_hasCompactSupport (hasCompactSupport_mul_left hsupp)
  have hint_uv : Integrable (fun x : E => u x * v x) :=
    (continuous_mul_of_tsupport_subset hU hu.continuousOn hv.continuous
      htsupp).integrable_of_hasCompactSupport (hasCompactSupport_mul_left hsupp)
  let e : E ≃ᵐ (ℝ × (Fin n → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
  have hslice_eq : ∀ (y : Fin n → ℝ) (t : ℝ),
      e.symm (t, y) = e.symm (0, y) + t • EuclideanSpace.single i (1 : ℝ) := fun y t => by
    ext j
    change (Fin.insertNth (α := fun _ => ℝ) i t y) j =
      (Fin.insertNth (α := fun _ => ℝ) i (0 : ℝ) y) j +
        t * (EuclideanSpace.single i (1 : ℝ)).ofLp j
    by_cases hji : j = i
    · subst hji
      simp [Fin.insertNth_apply_same, EuclideanSpace.single]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.insertNth_apply_succAbove, EuclideanSpace.single, Fin.succAbove_ne]
  have hslice_deriv : ∀ (y : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun s : ℝ => e.symm (s, y)) (EuclideanSpace.single i 1) t := fun y t => by
    have h1 : HasDerivAt (fun s : ℝ => e.symm (0, y) + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add
        (e.symm (0, y))
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => hslice_eq y s)
  have hslice_cont : ∀ y : Fin n → ℝ, Continuous (fun s : ℝ => e.symm (s, y)) := fun y =>
    (continuous_const.add (continuous_id.smul continuous_const)).congr fun s => (hslice_eq y s).symm
  have hcomp_udv :
      Integrable (fun p : ℝ × (Fin n → ℝ) => u (e.symm p) * khPartDeriv i v (e.symm p)) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_udv
  have hcomp_duv :
      Integrable (fun p : ℝ × (Fin n → ℝ) => khPartDeriv i u (e.symm p) * v (e.symm p)) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_duv
  have hcomp_uv :
      Integrable (fun p : ℝ × (Fin n → ℝ) => u (e.symm p) * v (e.symm p)) :=
    (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_uv
  have h1D : ∀ᵐ y : Fin n → ℝ ∂volume,
      ∫ t : ℝ, u (e.symm (t, y)) * khPartDeriv i v (e.symm (t, y)) =
        - ∫ t : ℝ, khPartDeriv i u (e.symm (t, y)) * v (e.symm (t, y)) := by
    filter_upwards [hcomp_udv.prod_left_ae, hcomp_duv.prod_left_ae, hcomp_uv.prod_left_ae]
      with y hy1 hy2 hy3
    refine MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun t => u (e.symm (t, y))) (u' := fun t => khPartDeriv i u (e.symm (t, y)))
      (v := fun t => v (e.symm (t, y))) (v' := fun t => khPartDeriv i v (e.symm (t, y)))
      (fun t ht => ?_) (fun t _ => ?_) hy1 hy2 hy3
    · have ht_mem : e.symm (t, y) ∈ tsupport v := by
        have hsub : tsupport (fun s => v (e.symm (s, y))) ⊆
            (fun s => e.symm (s, y)) ⁻¹' tsupport v :=
          closure_minimal (fun s hs => subset_tsupport v hs)
            ((isClosed_tsupport v).preimage (hslice_cont y))
        exact hsub ht
      have hdiff_u : DifferentiableAt ℝ u (e.symm (t, y)) :=
        (hu.contDiffAt (hU.mem_nhds (htsupp ht_mem))).differentiableAt one_ne_zero
      exact hdiff_u.hasFDerivAt.comp_hasDerivAt t (hslice_deriv y t)
    · exact (hv.differentiable one_ne_zero (e.symm (t, y))).hasFDerivAt.comp_hasDerivAt t
        (hslice_deriv y t)
  rw [← he_mp.symm.integral_comp' (g := fun x => u x * khPartDeriv i v x),
    ← he_mp.symm.integral_comp' (g := fun x => khPartDeriv i u x * v x)]
  change ∫ p : ℝ × (Fin n → ℝ), u (e.symm p) * khPartDeriv i v (e.symm p) ∂(volume.prod volume) =
    - ∫ p : ℝ × (Fin n → ℝ), khPartDeriv i u (e.symm p) * v (e.symm p) ∂(volume.prod volume)
  rw [integral_prod_symm _ hcomp_udv, integral_prod_symm _ hcomp_duv, ← integral_neg]
  exact integral_congr_ae h1D

/-- **Second-order Green's identity on `ℝ^{n+1}`**: if `u ∈ C²(U)`, `v ∈ C²(E)` has compact
support with `tsupport v ⊆ U`, then `∫ u (Δ v) = ∫ (Δ u) v`. -/
theorem integral_mul_laplacian_eq_integral_laplacian_mul {U : Set E} (hU : IsOpen U)
    {u v : E → ℝ} (hu : ContDiffOn ℝ 2 u U) (hv : ContDiff ℝ 2 v)
    (hsupp : HasCompactSupport v) (htsupp : tsupport v ⊆ U) :
    ∫ x : E, u x * (euclidHessian v x).trace = ∫ x : E, (euclidHessian u x).trace * v x := by
  have h1 : ∀ i : Fin (n + 1),
      ∫ x : E, u x * khPartDeriv i (khPartDeriv i v) x =
        ∫ x : E, khPartDeriv i (khPartDeriv i u) x * v x := fun i => by
    have hdv_c1 : ContDiff ℝ 1 (khPartDeriv i v) :=
      (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hdu_c1 : ContDiffOn ℝ 1 (khPartDeriv i u) U :=
      (hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
    have hsupp_dv : HasCompactSupport (khPartDeriv i v) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
        ((subset_tsupport _).trans (tsupport_partialDeriv_subset i))
    have htsupp_dv : tsupport (khPartDeriv i v) ⊆ U :=
      (tsupport_partialDeriv_subset i).trans htsupp
    rw [kh_int_mul_pDeriv_eq_neg hU (hu.of_le (by norm_num)) hdv_c1 hsupp_dv htsupp_dv i,
      kh_int_mul_pDeriv_eq_neg hU hdu_c1 (hv.of_le (by norm_num)) hsupp htsupp i, neg_neg]
  have hint_lhs : ∀ i : Fin (n + 1),
      Integrable (fun x : E => u x * khPartDeriv i (khPartDeriv i v) x) := fun i => by
    have hdv_c1 : ContDiff ℝ 1 (khPartDeriv i v) :=
      (hv.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hddv_cont : Continuous (khPartDeriv i (khPartDeriv i v)) :=
      (hdv_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have htsupp2 : tsupport (khPartDeriv i (khPartDeriv i v)) ⊆ U :=
      ((tsupport_partialDeriv_subset i).trans (tsupport_partialDeriv_subset i)).trans htsupp
    have hsupp2 : HasCompactSupport (khPartDeriv i (khPartDeriv i v)) :=
      HasCompactSupport.of_support_subset_isCompact hsupp.isCompact
        ((subset_tsupport _).trans
          ((tsupport_partialDeriv_subset i).trans (tsupport_partialDeriv_subset i)))
    exact (continuous_mul_of_tsupport_subset hU hu.continuousOn hddv_cont
      htsupp2).integrable_of_hasCompactSupport (hasCompactSupport_mul_left hsupp2)
  have hint_rhs : ∀ i : Fin (n + 1),
      Integrable (fun x : E => khPartDeriv i (khPartDeriv i u) x * v x) := fun i => by
    have hdu_c1 : ContDiffOn ℝ 1 (khPartDeriv i u) U :=
      (hu.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
    have hddu_cont : ContinuousOn (khPartDeriv i (khPartDeriv i u)) U :=
      (hdu_c1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
    exact (continuous_mul_of_tsupport_subset hU hddu_cont hv.continuous
      htsupp).integrable_of_hasCompactSupport (hasCompactSupport_mul_left hsupp)
  have hlhs_eq : (fun x : E => u x * (euclidHessian v x).trace) =
      fun x : E => ∑ i : Fin (n + 1), u x * khPartDeriv i (khPartDeriv i v) x :=
    funext fun x => by
      rw [trace_hessianMatrix_eq_sum_partialDeriv, Finset.mul_sum]
  have hrhs_eq : (fun x : E => (euclidHessian u x).trace * v x) =
      fun x : E => ∑ i : Fin (n + 1), khPartDeriv i (khPartDeriv i u) x * v x :=
    funext fun x => by
      rw [trace_hessianMatrix_eq_sum_partialDeriv, Finset.sum_mul]
  rw [hlhs_eq, hrhs_eq, integral_finsetSum _ fun i _ => hint_lhs i,
    integral_finsetSum _ fun i _ => hint_rhs i]
  exact Finset.sum_congr rfl fun i _ => h1 i

/-! ### 3. Exact Harmonic Ball Solver, Radial Green Potential, and Mean-Value Identities -/

/-- Exact classical harmonic Dirichlet solver on any ball `ball x₀ ρ` (`ρ > 0`) for smooth
boundary data `ψ ∈ C⁵(E)`. -/
theorem exists_ball_harmonic_classical_sol {x₀ : E} {ρ : ℝ} (hρ : 0 < ρ) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 5 ψ) :
    ∃ h : E → ℝ,
      ContinuousOn h (closedBall x₀ ρ) ∧
      ContDiffOn ℝ 4 h (ball x₀ ρ) ∧
      (∀ x ∈ ball x₀ ρ, (euclidHessian h x).trace = 0) ∧
      (∀ q ∈ sphere x₀ ρ, h q = ψ q) := by
  let q : E → ℝ := fun x => (1 / (2 * (n + 1 : ℝ))) * (‖x - x₀‖ ^ 2 - ρ ^ 2)
  have hq_cd : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_const.mul (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const)
  have hq_c5 : ContDiff ℝ 5 q := hq_cd.of_le (by norm_cast)
  have hq_c4 : ContDiff ℝ 4 q := hq_cd.of_le (by norm_cast)
  have hq_sph : ∀ y ∈ sphere x₀ ρ, q y = 0 := fun y hy => by
    have hn : ‖y - x₀‖ = ρ := by simpa [mem_sphere, dist_eq_norm] using hy
    simp [q, hn]
  have hq_hess : ∀ x : E, euclidHessian q x =
      (1 / (n + 1 : ℝ)) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := fun x => by
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    have heq : q = fun y => ((1 / (n + 1 : ℝ)) / 2) * ‖y - x₀‖ ^ 2 +
        (-(1 / (2 * (n + 1 : ℝ))) * ρ ^ 2) := funext fun y => by
      simp only [q]; field_simp [hpos]; ring
    rw [heq, hessianMatrix_quad_sub]
  obtain ⟨v, hv_cont, hv_c4, _, hv_pde, hv_bdry⟩ :=
    exists_ball_kHessian_classical_sol_on (k := 1) le_rfl (by omega) hρ
      (hψ.add hq_c5) contDiff_const (fun _ _ => zero_lt_one)
  refine ⟨fun x => v x - q x, hv_cont.sub hq_c4.continuous.continuousOn,
    hv_c4.sub hq_c4.contDiffOn, fun x hx => ?_, fun y hy => ?_⟩
  · rw [hessianMatrix_sub_on isOpen_ball hx (hv_c4.of_le (by norm_num))
      (hq_c4.of_le (by norm_num)).contDiffOn, Matrix.trace_sub, hq_hess x, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have htr : (euclidHessian v x).trace = 1 := by
      have hp := hv_pde x hx
      rw [kHessianOp_def, elemSymmMatrix_one (Nat.succ_pos n), pow_one] at hp
      exact hp
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [htr, Nat.cast_add, Nat.cast_one]
    field_simp [hpos]
    ring
  · dsimp only
    rw [hv_bdry y hy, hq_sph y hy, add_zero, sub_zero]

/-- **Radial Green potential**: given a continuous radial profile `q : ℝ → ℝ` constant on
`[0, δ₀]` (`δ₀ > 0`), vanishing on `[r', ∞)` (`δ₀ < r'`), and with zero radial moment
`∫ t in 0..r', t ^ n * q t = 0`, constructs a `C²(E)` radial function `v(x) = F ‖x‖` supported
in `closedBall 0 r'` such that `(euclidHessian v x).trace = q ‖x‖` everywhere on `E`.
Moreover, if `∫ t in 0..s, t ^ n * q t ≤ 0` for all `s ∈ [0, r']`, then `v x ≥ 0` everywhere. -/
private theorem exists_radial_green_potential {δ₀ r' : ℝ} (hδ₀ : 0 < δ₀) (hr' : δ₀ < r')
    {q : ℝ → ℝ} (hq_cont : Continuous q)
    (hq_const : ∀ t ∈ Icc (0 : ℝ) δ₀, q t = q 0)
    (hq_supp : ∀ t, r' ≤ t → q t = 0)
    (hq_mom : ∫ t in (0 : ℝ)..r', t ^ n * q t = 0) :
    ∃ v : E → ℝ,
      ContDiff ℝ 2 v ∧
      HasCompactSupport v ∧
      tsupport v ⊆ closedBall (0 : E) r' ∧
      (∀ x : E, (euclidHessian v x).trace = q ‖x‖) ∧
      ((∀ s ∈ Icc (0 : ℝ) r', ∫ t in (0 : ℝ)..s, t ^ n * q t ≤ 0) → ∀ x : E, 0 ≤ v x) := by
  let I : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, t ^ n * q t
  have hI_cont_integrand : Continuous (fun t : ℝ => t ^ n * q t) :=
    (continuous_pow n).mul hq_cont
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (s ^ n * q s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hI_cont_integrand.intervalIntegrable 0 s)
      hI_cont_integrand.stronglyMeasurable.stronglyMeasurableAtFilter hI_cont_integrand.continuousAt
  have hI_small : ∀ s ∈ Icc (0 : ℝ) δ₀, I s = (q 0 / (n + 1 : ℝ)) * s ^ (n + 1) := fun s hs => by
    have hcongr : EqOn (fun t : ℝ => t ^ n * q t) (fun t : ℝ => q 0 * t ^ n) (uIcc 0 s) := by
      intro t ht
      rw [uIcc_of_le hs.1] at ht
      dsimp only
      rw [hq_const t ⟨ht.1, ht.2.trans hs.2⟩, mul_comm]
    have h1 : I s = ∫ t in (0 : ℝ)..s, q 0 * t ^ n := intervalIntegral.integral_congr hcongr
    rw [h1, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero]
    ring
  have hI_large : ∀ s, r' ≤ s → I s = 0 := fun s hs => by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hI_cont_integrand.intervalIntegrable (μ := volume) 0 r')
      (hI_cont_integrand.intervalIntegrable (μ := volume) r' s)
    have hzero : ∫ t in r'..s, t ^ n * q t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [uIcc_of_le hs] at ht
        dsimp only
        rw [hq_supp t ht.1, mul_zero], intervalIntegral.integral_zero]
    dsimp only [I]
    rw [← hsplit, hq_mom, hzero, add_zero]
  let H : ℝ → ℝ := fun s => if s ≤ 0 then (q 0 / (n + 1 : ℝ)) * s else s ^ (-(n : ℤ)) * I s
  have hH_small : ∀ s ≤ δ₀, H s = (q 0 / (n + 1 : ℝ)) * s := fun s hs => by
    dsimp only [H]
    split_ifs with hs0
    · rfl
    · have hs_pos : 0 < s := not_le.mp hs0
      rw [hI_small s ⟨hs_pos.le, hs⟩, _root_.zpow_neg, zpow_natCast, pow_succ]
      have hsn : s ^ n ≠ 0 := pow_ne_zero n hs_pos.ne'
      field_simp [hsn]
  have hH_large : ∀ s, r' ≤ s → H s = 0 := fun s hs => by
    have hs_pos : 0 < s := (hδ₀.trans hr').trans_le hs
    dsimp only [H]
    split_ifs with hs0
    · linarith
    · rw [hI_large s hs, mul_zero]
  let H' : ℝ → ℝ := fun s => if s ≤ 0 then q 0 / (n + 1 : ℝ) else q s - (n : ℝ) * H s / s
  have hH'_small : ∀ s ≤ δ₀, H' s = q 0 / (n + 1 : ℝ) := fun s hs => by
    dsimp only [H']
    split_ifs with hs0
    · rfl
    · have hs_pos : 0 < s := not_le.mp hs0
      rw [hq_const s ⟨hs_pos.le, hs⟩, hH_small s hs]
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hs_pos.ne', hpos]
      ring
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (H' s) s := fun s => by
    by_cases hs : s < δ₀
    · have hev : H =ᶠ[𝓝 s] fun t => (q 0 / (n + 1 : ℝ)) * t :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hs) fun t ht => hH_small t ht.le
      have hd : HasDerivAt (fun t : ℝ => (q 0 / (n + 1 : ℝ)) * t) (q 0 / (n + 1 : ℝ)) s := by
        simpa using (hasDerivAt_id s).const_mul (q 0 / (n + 1 : ℝ))
      rw [hH'_small s hs.le]
      exact hd.congr_of_eventuallyEq hev
    · have hs_pos : 0 < s := hδ₀.trans_le (not_lt.mp hs)
      have hev : H =ᶠ[𝓝 s] fun t => t ^ (-(n : ℤ)) * I t :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs_pos) fun t ht => by
          change H t = t ^ (-(n : ℤ)) * I t
          dsimp only [H]
          split_ifs with h0
          · linarith [mem_Ioi.mp ht]
          · rfl
      have hz : HasDerivAt (fun t : ℝ => t ^ (-(n : ℤ)))
          ((-(n : ℝ)) * s ^ (-(n : ℤ) - 1)) s := by
        simpa only [Int.cast_neg, Int.cast_natCast] using
          hasDerivAt_zpow (-(n : ℤ)) s (Or.inl hs_pos.ne')
      have hmul := hz.mul (hI_deriv s)
      have hval : (-(n : ℝ)) * s ^ (-(n : ℤ) - 1) * I s +
          s ^ (-(n : ℤ)) * (s ^ n * q s) = H' s := by
        have hHs : H s = s ^ (-(n : ℤ)) * I s := by
          dsimp only [H]; split_ifs with h0
          · linarith
          · rfl
        have hH's : H' s = q s - (n : ℝ) * H s / s := by
          dsimp only [H']; split_ifs with h0
          · linarith
          · rfl
        rw [hH's, hHs, zpow_sub₀ hs_pos.ne', zpow_one, _root_.zpow_neg, zpow_natCast]
        have hsn : s ^ n ≠ 0 := pow_ne_zero n hs_pos.ne'
        field_simp [hs_pos.ne', hsn]
        ring
      exact (hval ▸ hmul).congr_of_eventuallyEq hev
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun s => (hH_deriv s).continuousAt
  have hH'_cont : Continuous H' := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s < δ₀
    · have hev : H' =ᶠ[𝓝 s] fun _ => q 0 / (n + 1 : ℝ) :=
        Filter.mem_of_superset (isOpen_Iio.mem_nhds hs) fun t ht => hH'_small t ht.le
      exact continuousAt_const.congr hev.symm
    · have hs_pos : 0 < s := hδ₀.trans_le (not_lt.mp hs)
      have hev : H' =ᶠ[𝓝 s] fun t => q t - (n : ℝ) * H t / t :=
        Filter.mem_of_superset (isOpen_Ioi.mem_nhds hs_pos) fun t ht => by
          change H' t = q t - (n : ℝ) * H t / t
          dsimp only [H']
          split_ifs with h0
          · linarith [mem_Ioi.mp ht]
          · rfl
      have hc : ContinuousAt (fun t => q t - (n : ℝ) * H t / t) s :=
        hq_cont.continuousAt.sub ((continuousAt_const.mul hH_cont.continuousAt).div
          continuousAt_id hs_pos.ne')
      exact hc.congr hev.symm
  have hH_c1 : ContDiff ℝ 1 H := contDiff_one_iff_deriv.mpr
    ⟨fun s => (hH_deriv s).differentiableAt, by
      have : deriv H = H' := funext fun s => (hH_deriv s).deriv
      rwa [this]⟩
  let F : ℝ → ℝ := fun s => ∫ u in r'..s, H u
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (H s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hH_cont.intervalIntegrable r' s)
      hH_cont.stronglyMeasurable.stronglyMeasurableAtFilter hH_cont.continuousAt
  have hF_c2 : ContDiff ℝ 2 F := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hF_deriv s).differentiableAt, by simp, ?_⟩
    have : deriv F = H := funext fun s => (hF_deriv s).deriv
    rwa [this]
  have hF_large : ∀ s, r' ≤ s → F s = 0 := fun s hs => by
    dsimp only [F]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
      rw [uIcc_of_le hs] at hu; exact hH_large u hu.1, intervalIntegral.integral_zero]
  have hF_small : ∀ s ∈ Icc (0 : ℝ) δ₀, F s = F 0 + (q 0 / (2 * (n + 1 : ℝ))) * s ^ 2 := by
    intro s hs
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hH_cont.intervalIntegrable (μ := volume) r' 0)
      (hH_cont.intervalIntegrable (μ := volume) 0 s)
    have h0s : ∫ u in (0 : ℝ)..s, H u = (q 0 / (2 * (n + 1 : ℝ))) * s ^ 2 := by
      have hcongr : EqOn H (fun u => (q 0 / (n + 1 : ℝ)) * u) (uIcc 0 s) := by
        intro u hu
        rw [uIcc_of_le hs.1] at hu
        exact hH_small u (hu.2.trans hs.2)
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
        show (fun u : ℝ => u) = fun u => u ^ 1 from funext fun u => (pow_one u).symm,
        integral_pow]
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
      ring
    dsimp only [F]
    rw [← hsplit, h0s]
  let v : E → ℝ := fun x => F ‖x‖
  have hv_small : ∀ x ∈ ball (0 : E) δ₀,
      v x = (q 0 / (n + 1 : ℝ)) / 2 * ‖x - 0‖ ^ 2 + F 0 := fun x hx => by
    have hn : ‖x‖ ≤ δ₀ := (mem_ball_zero_iff.mp hx).le
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    simp only [v, sub_zero, hF_small ‖x‖ ⟨norm_nonneg x, hn⟩]
    field_simp [hpos]
    ring
  have hv_c2 : ContDiff ℝ 2 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have hev : v =ᶠ[𝓝 (0 : E)] fun y => (q 0 / (n + 1 : ℝ)) / 2 * ‖y - 0‖ ^ 2 + F 0 :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hδ₀)) hv_small
      have hq2 : ContDiff ℝ 2 (fun y : E => (q 0 / (n + 1 : ℝ)) / 2 * ‖y - 0‖ ^ 2 + F 0) :=
        (contDiff_const.mul (((contDiff_norm_sq ℝ).of_le (by norm_cast)).comp
          (contDiff_id.sub contDiff_const))).add contDiff_const
      exact hq2.contDiffAt.congr_of_eventuallyEq hev
    · exact hF_c2.contDiffAt.comp x ((contDiffAt_norm ℝ hx).of_le (by norm_cast))
  have hv_tsupp : tsupport v ⊆ closedBall (0 : E) r' := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    simp only [Function.mem_support, ne_eq] at hx
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    exact hx (hF_large ‖x‖ hnot.le)
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r')
      ((subset_tsupport v).trans hv_tsupp)
  have hv_lap : ∀ x : E, (euclidHessian v x).trace = q ‖x‖ := fun x => by
    by_cases hx : x ∈ ball (0 : E) δ₀
    · have hev : v =ᶠ[𝓝 x] fun y => (q 0 / (n + 1 : ℝ)) / 2 * ‖y - 0‖ ^ 2 + F 0 :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hx) hv_small
      have hH_eq : euclidHessian v x =
          euclidHessian (fun y => (q 0 / (n + 1 : ℝ)) / 2 * ‖y - 0‖ ^ 2 + F 0) x := by
        ext i j
        have hfd_ev : ∀ᶠ z in 𝓝 x, _root_.fderiv ℝ v z =
            _root_.fderiv ℝ (fun y => (q 0 / (n + 1 : ℝ)) / 2 * ‖y - 0‖ ^ 2 + F 0) z :=
          hev.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
        have hfd_j : (fun z : E => _root_.fderiv ℝ v z (EuclideanSpace.single j 1)) =ᶠ[𝓝 x]
            fun z => _root_.fderiv ℝ (fun y => (q 0 / (n + 1 : ℝ)) / 2 * ‖y - 0‖ ^ 2 + F 0) z
              (EuclideanSpace.single j 1) := hfd_ev.mono fun z hz => by dsimp only; rw [hz]
        simp only [euclidHessian_apply]
        rw [hfd_j.fderiv_eq]
      rw [hH_eq, hessianMatrix_quad_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
        smul_eq_mul, Nat.cast_add, Nat.cast_one,
        hq_const ‖x‖ ⟨norm_nonneg x, (mem_ball_zero_iff.mp hx).le⟩]
      have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hpos]
    · have hx_ne : x ≠ 0 := fun h0 => hx (h0 ▸ mem_ball_self hδ₀)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      let D : Set E := {(0 : E)}ᶜ
      have hDo : IsOpen D := isClosed_singleton.isOpen_compl
      have hxD : x ∈ D := hx_ne
      have hnorm_c2 : ContDiffOn ℝ 2 (fun y : E => ‖y‖) D := fun y hy =>
        ((contDiffAt_norm ℝ hy).of_le (by norm_cast)).contDiffWithinAt
      have hcomp := hessianMatrix_comp_scalar hDo hF_c2 hnorm_c2 hxD
      have hdF : deriv F ‖x‖ = H ‖x‖ := (hF_deriv ‖x‖).deriv
      have hddF : deriv (deriv F) ‖x‖ = H' ‖x‖ := by
        have : deriv F = H := funext fun s => (hF_deriv s).deriv
        rw [this]; exact (hH_deriv ‖x‖).deriv
      have hgrad_norm : ∀ y : E, y ≠ 0 → gradient (fun z : E => ‖z‖) y = ‖y‖⁻¹ • y := fun y hy => by
        have hf : HasFDerivAt (fun z : E => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
          have hsq := (hasStrictFDerivAt_norm_sq y).hasFDerivAt
          have hsqrt := Real.hasDerivAt_sqrt (pow_pos (norm_pos_iff.mpr hy) 2).ne'
          have hc := hsqrt.comp_hasFDerivAt y hsq
          have heq : ((fun t : ℝ => √t) ∘ fun z : E => ‖z‖ ^ 2) = fun z : E => ‖z‖ :=
            funext fun z => Real.sqrt_sq (norm_nonneg z)
          rw [heq, Real.sqrt_sq (norm_nonneg y)] at hc
          have hL : (1 / (2 * ‖y‖)) • ((2 : ℕ) • innerSL ℝ y) = ‖y‖⁻¹ • innerSL ℝ y := by
            ext w; simp [two_smul, one_div, _root_.mul_inv_rev]; ring
          exact hL ▸ hc
        rw [gradient, hf.fderiv]
        apply (InnerProductSpace.toDual ℝ E).injective
        ext w
        simp [InnerProductSpace.toDual_apply_apply]
      have hnorm_sq : ∑ i : Fin (n + 1), (x.ofLp i) ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
      have hgrad_tr : (Matrix.vecMulVec (gradient (fun z : E => ‖z‖) x).ofLp
          (gradient (fun z : E => ‖z‖) x).ofLp).trace = 1 := by
        rw [hgrad_norm x hx_ne, Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.vecMulVec_apply, PiLp.smul_apply, smul_eq_mul]
        have hsum : ∑ i : Fin (n + 1), (‖x‖⁻¹ * x.ofLp i) * (‖x‖⁻¹ * x.ofLp i) =
            (‖x‖⁻¹) ^ 2 * ∑ i : Fin (n + 1), (x.ofLp i) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, hnorm_sq]
        field_simp [hx_pos.ne']
      have hhess_norm_tr : (euclidHessian (fun z : E => ‖z‖) x).trace = (n : ℝ) / ‖x‖ := by
        have hfd_ev : ∀ᶠ y in 𝓝 x, ∀ j : Fin (n + 1),
            _root_.fderiv ℝ (fun z : E => ‖z‖) y (EuclideanSpace.single j 1) =
              ‖y‖⁻¹ * y.ofLp j :=
          Filter.mem_of_superset (hDo.mem_nhds hxD) fun y hy j => by
            rw [← gradient_ofLp_eq_fderiv_single, hgrad_norm y hy, PiLp.smul_apply, smul_eq_mul]
        have hdiag : ∀ i : Fin (n + 1), euclidHessian (fun z : E => ‖z‖) x i i =
            ‖x‖⁻¹ - ‖x‖⁻¹ ^ 3 * (x.ofLp i) ^ 2 := fun i => by
          rw [euclidHessian_apply]
          have hcongr : (fun y : E => _root_.fderiv ℝ (fun z : E => ‖z‖) y
              (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] fun y => ‖y‖⁻¹ * y.ofLp i :=
            hfd_ev.mono fun y hy => hy i
          rw [hcongr.fderiv_eq]
          have hinv_fd : HasFDerivAt (fun y : E => ‖y‖⁻¹)
              ((-(‖x‖ ^ 2)⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)) x := by
            have h1 : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
              have h2 := ((contDiffAt_norm ℝ hx_ne).differentiableAt one_ne_zero).hasFDerivAt
              have h3 : _root_.fderiv ℝ (fun z : E => ‖z‖) x = ‖x‖⁻¹ • innerSL ℝ x := by
                ext w
                have hg := hgrad_norm x hx_ne
                have := congrArg (fun u : E => inner ℝ u w) hg
                simp only [gradient, InnerProductSpace.toDual_symm_apply, inner_smul_left,
                  conj_trivial] at this
                simpa [innerSL_apply_apply] using this
              rwa [h3] at h2
            exact (hasDerivAt_inv hx_pos.ne').comp_hasFDerivAt x h1
          have hcoord_fd : HasFDerivAt (fun y : E => y.ofLp i)
              (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
            (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
          have hprod := hinv_fd.mul hcoord_fd
          change _root_.fderiv ℝ ((fun y : E => ‖y‖⁻¹) * fun y : E => y.ofLp i) x
            (EuclideanSpace.single i 1) = _
          rw [hprod.fderiv]
          have hproj_one :
              (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single i (1 : ℝ)) = 1 := by
            change (EuclideanSpace.single i (1 : ℝ)).ofLp i = 1
            simp [EuclideanSpace.single]
          simp only [add_apply, smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
            hproj_one, smul_eq_mul, conj_trivial]
          field_simp [hx_pos.ne']
          ring
        rw [Matrix.trace]
        simp only [Matrix.diag_apply, hdiag, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
          Nat.cast_add, Nat.cast_one]
        rw [hnorm_sq]
        field_simp [hx_pos.ne']
        ring
      change (euclidHessian (fun y : E => F ‖y‖) x).trace = q ‖x‖
      rw [hcomp, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        hdF, hddF, hgrad_tr, hhess_norm_tr]
      have hH'x : H' ‖x‖ = q ‖x‖ - (n : ℝ) * H ‖x‖ / ‖x‖ := by
        dsimp only [H']; split_ifs with h0
        · linarith
        · rfl
      rw [hH'x]
      ring
  refine ⟨v, hv_c2, hv_supp, hv_tsupp, hv_lap, fun hneg x => ?_⟩
  dsimp only [v]
  by_cases hxr : r' ≤ ‖x‖
  · rw [hF_large ‖x‖ hxr]
  · have hx_lt : ‖x‖ < r' := not_le.mp hxr
    dsimp only [F]
    rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hx_lt.le fun u hu => ?_
    rw [neg_nonneg]
    have hu_pos_or : 0 = u ∨ 0 < u := eq_or_lt_of_le (norm_nonneg x |>.trans hu.1)
    rcases hu_pos_or with hu0 | hu_pos
    · rw [← hu0]; dsimp only [H]; simp
    · dsimp only [H]
      split_ifs with h0
      · linarith
      · exact mul_nonpos_of_nonneg_of_nonpos (zpow_nonneg hu_pos.le _)
          (hneg u ⟨hu_pos.le, hu.2⟩)

/-- **Harmonic radial mean-value identity**: if `h ∈ C²(ball 0 R)` is harmonic (`Δ h = 0`) and
`g : ℝ → ℝ` is continuous, constant on `[0, δ₀]`, and zero on `[r', ∞)` (`0 < δ₀ < r' < R`), then
`∫ x, h x * g ‖x‖ = (∫ x, g ‖x‖) * h 0`. -/
theorem integral_harmonic_mul_radial {R δ₀ r' : ℝ} (hδ₀ : 0 < δ₀) (hr' : δ₀ < r') (hrR : r' < R)
    {h : E → ℝ} (hh_c2 : ContDiffOn ℝ 2 h (ball (0 : E) R))
    (hh_harm : ∀ x ∈ ball (0 : E) R, (euclidHessian h x).trace = 0)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_const : ∀ t ∈ Icc (0 : ℝ) δ₀, g t = g 0)
    (hg_supp : ∀ t, r' ≤ t → g t = 0) :
    ∫ x : E, h x * g ‖x‖ = (∫ x : E, g ‖x‖) * h 0 := by
  have hg_ball_supp : HasCompactSupport (fun x : E => g ‖x‖) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) r') fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx
      by_contra hnot
      rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hx (hg_supp ‖x‖ hnot.le)
  have hg_tsupp : tsupport (fun x : E => g ‖x‖) ⊆ ball (0 : E) R :=
    (closure_minimal (fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx
      by_contra hnot
      rw [mem_closedBall_zero_iff, not_le] at hnot
      exact hx (hg_supp ‖x‖ hnot.le)) isClosed_closedBall).trans (closedBall_subset_ball hrR)
  have hrad_moll_eq : ∀ {δ : ℝ} (hδ : 0 < δ) (x : E),
      radMollifier (n := n) δ x =
        (radBumpIntegral n)⁻¹ * δ⁻¹ ^ (n + 1) * radBump (‖x‖ / δ) := fun {δ} hδ x => by
    unfold radMollifier
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), div_eq_inv_mul]
  have hmom_moll : ∀ {δ : ℝ} (hδ : 0 < δ) (hδr : δ < r'),
      0 < ∫ t in (0 : ℝ)..r', t ^ n *
        ((radBumpIntegral n)⁻¹ * δ⁻¹ ^ (n + 1) * radBump (t / δ)) := fun {δ} hδ hδr => by
    have hcont : Continuous (fun t : ℝ => t ^ n *
        ((radBumpIntegral n)⁻¹ * δ⁻¹ ^ (n + 1) * radBump (t / δ))) :=
      (continuous_pow n).mul (continuous_const.mul (contDiff_radBump.continuous.comp
        (continuous_id.div_const δ)))
    refine intervalIntegral.integral_pos (hδ.trans hδr) hcont.continuousOn (fun t ht => ?_)
      ⟨δ / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · exact mul_nonneg (pow_nonneg ht.1.le n) (mul_nonneg (mul_nonneg
        (inv_nonneg.mpr (radBumpIntegral_pos n).le) (pow_nonneg (inv_nonneg.mpr hδ.le) _))
        (radBump_nonneg _))
    · have hrb : radBump ((δ / 2) / δ) = 1 := radBump_eq_one_of_abs_le_half (by
        rw [div_div_cancel_left₀ hδ.ne']; norm_num)
      rw [hrb, mul_one]
      have h1 : 0 < (δ / 2) ^ n := pow_pos (half_pos hδ) n
      have h2 : 0 < (radBumpIntegral n)⁻¹ * δ⁻¹ ^ (n + 1) :=
        mul_pos (inv_pos.mpr (radBumpIntegral_pos n)) (pow_pos (inv_pos.mpr hδ) _)
      exact mul_pos h1 h2
  have hstep : ∀ δ : ℝ, 0 < δ → δ < min δ₀ r' →
      ∫ x : E, h x * g ‖x‖ = (∫ x : E, g ‖x‖) * pvMoll δ h 0 := fun δ hδ hδ_lt => by
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_lt_of_le hδ_lt (min_le_left _ _)
    have hδ_lt_r' : δ < r' := lt_of_lt_of_le hδ_lt (min_le_right _ _)
    let g₂ : ℝ → ℝ := fun t => (radBumpIntegral n)⁻¹ * δ⁻¹ ^ (n + 1) * radBump (t / δ)
    have hg₂_cont : Continuous g₂ :=
      continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const δ))
    have hden_pos : 0 < ∫ t in (0 : ℝ)..r', t ^ n * g₂ t := hmom_moll hδ hδ_lt_r'
    set c : ℝ := (∫ t in (0 : ℝ)..r', t ^ n * g t) / (∫ t in (0 : ℝ)..r', t ^ n * g₂ t)
    let q : ℝ → ℝ := fun t => g t - c * g₂ t
    have hq_cont : Continuous q := hg_cont.sub (continuous_const.mul hg₂_cont)
    have hq_const : ∀ t ∈ Icc (0 : ℝ) (δ / 2), q t = q 0 := fun t ht => by
      have hg_eq : g t = g 0 := hg_const t ⟨ht.1, by linarith [ht.2]⟩
      have hrb_t : radBump (t / δ) = 1 := radBump_eq_one_of_abs_le_half (by
        rw [abs_of_nonneg (div_nonneg ht.1 hδ.le), div_le_iff₀ hδ]; linarith [ht.2])
      have hrb_0 : radBump ((0 : ℝ) / δ) = 1 := radBump_eq_one_of_abs_le_half (by simp)
      dsimp only [q, g₂]
      rw [hg_eq, hrb_t, hrb_0]
    have hq_supp : ∀ t, r' ≤ t → q t = 0 := fun t ht => by
      have hg0 : g t = 0 := hg_supp t ht
      have hrb0 : radBump (t / δ) = 0 := radBump_eq_zero_of_one_le_abs (by
        rw [abs_of_nonneg (div_nonneg (by linarith) hδ.le), one_le_div hδ]; linarith)
      dsimp only [q, g₂]
      rw [hg0, hrb0, mul_zero, mul_zero, sub_self]
    have hq_mom : ∫ t in (0 : ℝ)..r', t ^ n * q t = 0 := by
      have heq : (fun t : ℝ => t ^ n * q t) = fun t => t ^ n * g t - c * (t ^ n * g₂ t) :=
        funext fun t => by dsimp only [q]; ring
      have hi1 : IntervalIntegrable (fun t : ℝ => t ^ n * g t) volume 0 r' :=
        ((continuous_pow n).mul hg_cont).intervalIntegrable 0 r'
      have hi2 : IntervalIntegrable (fun t : ℝ => c * (t ^ n * g₂ t)) volume 0 r' :=
        (continuous_const.mul ((continuous_pow n).mul hg₂_cont)).intervalIntegrable 0 r'
      rw [heq, intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hden_pos.ne', sub_self]
    obtain ⟨v, hv_c2, hv_supp, hv_tsupp, hv_lap, _⟩ :=
      exists_radial_green_potential (half_pos hδ) (by linarith) hq_cont hq_const hq_supp hq_mom
    have hv_tsupp_ball : tsupport v ⊆ ball (0 : E) R :=
      hv_tsupp.trans (closedBall_subset_ball hrR)
    have hzero_h : ∫ x : E, h x * q ‖x‖ = 0 := by
      have hl : (fun x : E => h x * q ‖x‖) = fun x => h x * (euclidHessian v x).trace :=
        funext fun x => by rw [hv_lap x]
      rw [hl, integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball hh_c2 hv_c2 hv_supp
        hv_tsupp_ball]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      change (euclidHessian h x).trace * v x = 0
      by_cases hx : x ∈ ball (0 : E) R
      · rw [hh_harm x hx, zero_mul]
      · have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hx (hv_tsupp_ball hm)
        rw [hv0, mul_zero]
    have hzero_1 : ∫ x : E, q ‖x‖ = 0 := by
      have hl : (fun x : E => q ‖x‖) = fun x => (1 : ℝ) * (euclidHessian v x).trace :=
        funext fun x => by rw [one_mul, hv_lap x]
      rw [hl, integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball
        (u := fun _ : E => (1 : ℝ)) contDiffOn_const hv_c2 hv_supp hv_tsupp_ball]
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
      change (euclidHessian (fun _ : E => (1 : ℝ)) x).trace * v x = 0
      have htr0 : (euclidHessian (fun _ : E => (1 : ℝ)) x).trace = 0 := by
        rw [trace_hessianMatrix_eq_sum_partialDeriv]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : khPartDeriv i (fun _ : E => (1 : ℝ)) = fun _ => 0 := funext fun y => by
          simp [khPartDeriv]
        rw [h1]
        simp [khPartDeriv]
      rw [htr0, zero_mul]
    have hg_int : Integrable (fun x : E => g ‖x‖) :=
      (hg_cont.comp continuous_norm).integrable_of_hasCompactSupport hg_ball_supp
    have hm_int : Integrable (radMollifier (n := n) δ) :=
      (contDiff_radMollifier δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radMollifier hδ)
    have hq_m : (fun x : E => q ‖x‖) = fun x => g ‖x‖ - c * radMollifier δ x := funext fun x => by
      dsimp only [q, g₂]; rw [hrad_moll_eq hδ x]
    rw [hq_m, integral_sub hg_int (hm_int.const_mul c), integral_const_mul,
      integral_radMollifier hδ, mul_one, sub_eq_zero] at hzero_1
    have hhg_int : Integrable (fun x : E => h x * g ‖x‖) :=
      (continuous_mul_of_tsupport_subset isOpen_ball hh_c2.continuousOn
        (hg_cont.comp continuous_norm) hg_tsupp).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_left hg_ball_supp)
    have hhm_int : Integrable (fun x : E => h x * radMollifier δ x) :=
      (continuous_mul_of_tsupport_subset isOpen_ball hh_c2.continuousOn
        (contDiff_radMollifier δ).continuous
        ((tsupport_radMollifier_subset hδ).trans
          (closedBall_subset_ball (hδ_lt_r'.trans hrR)))).integrable_of_hasCompactSupport
        (hasCompactSupport_mul_left (hasCompactSupport_radMollifier hδ))
    have hhq_m : (fun x : E => h x * q ‖x‖) =
        fun x => h x * g ‖x‖ - c * (h x * radMollifier δ x) := funext fun x => by
      dsimp only [q, g₂]; rw [hrad_moll_eq hδ x]; ring
    rw [hhq_m, integral_sub hhg_int (hhm_int.const_mul c), integral_const_mul,
      sub_eq_zero] at hzero_h
    have hmoll0 : ∫ x : E, h x * radMollifier δ x = pvMoll δ h 0 := by
      rw [mollify_eq_integral_add]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [zero_add, mul_comm]
    rw [hzero_h, hmoll0, hzero_1]
  have hR_pos : 0 < R := hδ₀.trans (hr'.trans hrR)
  have hmin_pos : 0 < min δ₀ r' := lt_min hδ₀ (hδ₀.trans hr')
  have hlim_moll : Tendsto (fun δ : ℝ => pvMoll δ h 0) (𝓝[>] 0) (𝓝 (h 0)) := by
    refine tendsto_mollify_of_continuousAt hR_pos (fun δ hδ => ?_)
      (hh_c2.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR_pos)))
    have hcont_sub : ContinuousOn (fun y : E => h ((0 : E) - y)) (ball (0 : E) R) := by
      refine hh_c2.continuousOn.comp (continuous_const.sub continuous_id).continuousOn ?_
      intro y hy
      simpa [mem_ball, dist_eq_norm] using hy
    have hts : tsupport (radMollifier (n := n) δ) ⊆ ball (0 : E) R :=
      (tsupport_radMollifier_subset hδ.1).trans (closedBall_subset_ball hδ.2)
    have hprod_cont : Continuous (fun y : E => radMollifier δ y * h ((0 : E) - y)) := by
      simpa only [mul_comm] using continuous_mul_of_tsupport_subset isOpen_ball hcont_sub
        (contDiff_radMollifier δ).continuous hts
    exact hprod_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hδ.1).mul_right
  have hlim_rhs : Tendsto (fun δ : ℝ => (∫ x : E, g ‖x‖) * pvMoll δ h 0) (𝓝[>] 0)
      (𝓝 ((∫ x : E, g ‖x‖) * h 0)) := tendsto_const_nhds.mul hlim_moll
  have hlim_const : Tendsto (fun δ : ℝ => (∫ x : E, g ‖x‖) * pvMoll δ h 0) (𝓝[>] 0)
      (𝓝 (∫ x : E, h x * g ‖x‖)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hmin_pos] with δ hδ
    exact hstep δ hδ.1 hδ.2
  exact tendsto_nhds_unique hlim_const hlim_rhs

/-- **Difference-of-mollifiers Green potential**: for `0 < δ < r`, there exists a nonnegative
`C²(E)` radial function `G` supported in `closedBall 0 r` with
`Δ G = radMollifier r - radMollifier δ` and strictly positive total integral `0 < ∫ y, G y`. -/
theorem exists_mollify_diff_green_potential {δ r : ℝ} (hδ : 0 < δ) (hδr : δ < r) :
    ∃ G : E → ℝ,
      ContDiff ℝ 2 G ∧
      HasCompactSupport G ∧
      tsupport G ⊆ closedBall (0 : E) r ∧
      (∀ x : E, 0 ≤ G x) ∧
      (∀ x : E, (euclidHessian G x).trace = radMollifier r x - radMollifier δ x) ∧
      0 < ∫ x : E, G x := by
  have hr : 0 < r := hδ.trans hδr
  let gR : ℝ → ℝ := fun t => (radBumpIntegral n)⁻¹ * r⁻¹ ^ (n + 1) * radBump (t / r)
  let gD : ℝ → ℝ := fun t => (radBumpIntegral n)⁻¹ * δ⁻¹ ^ (n + 1) * radBump (t / δ)
  let q : ℝ → ℝ := fun t => gR t - gD t
  have hq_cont : Continuous q :=
    (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const r))).sub
      (continuous_const.mul (contDiff_radBump.continuous.comp (continuous_id.div_const δ)))
  have hq_const : ∀ t ∈ Icc (0 : ℝ) (δ / 2), q t = q 0 := fun t ht => by
    have hrb_r : radBump (t / r) = 1 := radBump_eq_one_of_abs_le_half (by
      rw [abs_of_nonneg (div_nonneg ht.1 hr.le), div_le_iff₀ hr]; linarith [ht.2])
    have hrb_d : radBump (t / δ) = 1 := radBump_eq_one_of_abs_le_half (by
      rw [abs_of_nonneg (div_nonneg ht.1 hδ.le), div_le_iff₀ hδ]; linarith [ht.2])
    have hrb_0 : radBump 0 = 1 := radBump_eq_one_of_abs_le_half (by simp)
    dsimp only [q, gR, gD]
    rw [hrb_r, hrb_d, zero_div, zero_div, hrb_0]
  have hq_supp : ∀ t, r ≤ t → q t = 0 := fun t ht => by
    have hrb_r : radBump (t / r) = 0 := radBump_eq_zero_of_one_le_abs (by
      rw [abs_of_nonneg (div_nonneg (by linarith) hr.le), one_le_div hr]; linarith)
    have hrb_d : radBump (t / δ) = 0 := radBump_eq_zero_of_one_le_abs (by
      rw [abs_of_nonneg (div_nonneg (by linarith) hδ.le), one_le_div hδ]; linarith)
    dsimp only [q, gR, gD]
    rw [hrb_r, hrb_d, mul_zero, mul_zero, sub_self]
  have hscale : ∀ (ε s : ℝ), 0 < ε →
      ∫ t in (0 : ℝ)..s, t ^ n * (ε⁻¹ ^ (n + 1) * radBump (t / ε)) =
        ∫ u in (0 : ℝ)..(s / ε), u ^ n * radBump u := fun ε s hε => by
    have heq : (fun t : ℝ => t ^ n * (ε⁻¹ ^ (n + 1) * radBump (t / ε))) =
        fun t => ε⁻¹ * ((ε⁻¹ * t) ^ n * radBump (ε⁻¹ * t)) := funext fun t => by
      rw [mul_pow, div_eq_inv_mul]; ring
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => u ^ n * radBump u) (inv_ne_zero hε.ne'),
      smul_eq_mul, mul_zero, inv_inv, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, div_eq_inv_mul]
  have hmom_s : ∀ s : ℝ, ∫ t in (0 : ℝ)..s, t ^ n * q t =
      (radBumpIntegral n)⁻¹ *
        ((∫ u in (0 : ℝ)..(s / r), u ^ n * radBump u) -
          (∫ u in (0 : ℝ)..(s / δ), u ^ n * radBump u)) := fun s => by
    have heq : (fun t : ℝ => t ^ n * q t) = fun t =>
        (radBumpIntegral n)⁻¹ * (t ^ n * (r⁻¹ ^ (n + 1) * radBump (t / r)) -
          t ^ n * (δ⁻¹ ^ (n + 1) * radBump (t / δ))) := funext fun t => by
      dsimp only [q, gR, gD]; ring
    have hiR : IntervalIntegrable (fun t : ℝ => t ^ n * (r⁻¹ ^ (n + 1) * radBump (t / r)))
        volume 0 s :=
      ((continuous_pow n).mul (continuous_const.mul
        (contDiff_radBump.continuous.comp (continuous_id.div_const r)))).intervalIntegrable 0 s
    have hiD : IntervalIntegrable (fun t : ℝ => t ^ n * (δ⁻¹ ^ (n + 1) * radBump (t / δ)))
        volume 0 s :=
      ((continuous_pow n).mul (continuous_const.mul
        (contDiff_radBump.continuous.comp (continuous_id.div_const δ)))).intervalIntegrable 0 s
    rw [heq, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hiR hiD, hscale r s hr, hscale δ s hδ]
  have hcont_u : Continuous (fun u : ℝ => u ^ n * radBump u) :=
    (continuous_pow n).mul contDiff_radBump.continuous
  have hq_mom : ∫ t in (0 : ℝ)..r, t ^ n * q t = 0 := by
    rw [hmom_s r, div_self hr.ne']
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_u.intervalIntegrable (μ := volume) 0 1)
      (hcont_u.intervalIntegrable (μ := volume) 1 (r / δ))
    have htail : ∫ u in (1 : ℝ)..(r / δ), u ^ n * radBump u = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
        rw [uIcc_of_le ((one_lt_div hδ).mpr hδr).le] at hu
        dsimp only
        rw [radBump_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by linarith [hu.1])]; exact hu.1),
          mul_zero], intervalIntegral.integral_zero]
    rw [← hsplit, htail, add_zero, sub_self, mul_zero]
  have hq_le : ∀ s ∈ Icc (0 : ℝ) r, ∫ t in (0 : ℝ)..s, t ^ n * q t ≤ 0 := fun s hs => by
    rw [hmom_s s]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (radBumpIntegral_pos n).le) ?_
    have hle_div : s / r ≤ s / δ := div_le_div_of_nonneg_left hs.1 hδ hδr.le
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_u.intervalIntegrable (μ := volume) 0 (s / r))
      (hcont_u.intervalIntegrable (μ := volume) (s / r) (s / δ))
    have hnn : 0 ≤ ∫ u in (s / r)..(s / δ), u ^ n * radBump u :=
      intervalIntegral.integral_nonneg hle_div fun u hu =>
        mul_nonneg (pow_nonneg ((div_nonneg hs.1 hr.le).trans hu.1) n) (radBump_nonneg u)
    linarith
  obtain ⟨G, hG_c2, hG_supp, hG_tsupp, hG_lap, hG_nn_of⟩ :=
    exists_radial_green_potential (half_pos hδ) (by linarith) hq_cont hq_const hq_supp hq_mom
  have hG_nn : ∀ x : E, 0 ≤ G x := hG_nn_of hq_le
  have hG_lap_moll : ∀ x : E, (euclidHessian G x).trace =
      radMollifier r x - radMollifier δ x := fun x => by
    rw [hG_lap x]
    dsimp only [q, gR, gD]
    unfold radMollifier
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), div_eq_inv_mul]
  have hG_int_pos : 0 < ∫ x : E, G x := by
    have hex_ne : ∃ x : E, G x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hG_eq0 : G = 0 := funext hall
      have hlap0 : (euclidHessian G 0).trace = 0 := by
        rw [hG_eq0, trace_hessianMatrix_eq_sum_partialDeriv]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : khPartDeriv i (0 : E → ℝ) = fun _ => 0 := funext fun y => by
          simp [khPartDeriv]
        rw [h1]
        simp [khPartDeriv]
      have hdiff0 := hG_lap_moll 0
      rw [hlap0] at hdiff0
      have hr0 : radMollifier (n := n) r 0 = (radBumpIntegral n)⁻¹ * r⁻¹ ^ (n + 1) := by
        unfold radMollifier
        rw [smul_zero, norm_zero, radBump_eq_one_of_abs_le_half (by simp), mul_one]
      have hd0 : radMollifier (n := n) δ 0 = (radBumpIntegral n)⁻¹ * δ⁻¹ ^ (n + 1) := by
        unfold radMollifier
        rw [smul_zero, norm_zero, radBump_eq_one_of_abs_le_half (by simp), mul_one]
      rw [hr0, hd0] at hdiff0
      have hpow_lt : r⁻¹ ^ (n + 1) < δ⁻¹ ^ (n + 1) :=
        pow_lt_pow_left₀ (inv_strictAnti₀ hδ hδr) (inv_nonneg.mpr hr.le) (Nat.succ_ne_zero n)
      have hpos_c : 0 < (radBumpIntegral n)⁻¹ := inv_pos.mpr (radBumpIntegral_pos n)
      nlinarith
    obtain ⟨x_ne, hx_ne⟩ := hex_ne
    exact hG_c2.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hG_supp hG_nn hx_ne
  exact ⟨G, hG_c2, hG_supp, hG_tsupp, hG_nn, hG_lap_moll, hG_int_pos⟩

/-- Hessian commutes with left translation `y ↦ f (x₀ + y)`. -/
private lemma hessianMatrix_comp_add_left (f : E → ℝ) (x₀ y : E) :
    euclidHessian (fun z : E => f (x₀ + z)) y = euclidHessian f (x₀ + y) := by
  ext i j
  rw [hessianMatrix_eq_partialDeriv, hessianMatrix_eq_partialDeriv]
  have h1 : khPartDeriv j (fun z : E => f (x₀ + z)) =
      fun z => khPartDeriv j f (x₀ + z) := funext fun z => by
    simp only [khPartDeriv, fderiv_comp_add_left]
  rw [h1]
  have h2 : _root_.fderiv ℝ (fun z : E => khPartDeriv j f (x₀ + z)) y =
      _root_.fderiv ℝ (khPartDeriv j f) (x₀ + y) := fderiv_comp_add_left x₀
  exact congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h2

/-- **Green representation for the difference of mollifiers of a `C²` function**: if `0 < δ < r < R`
and `f ∈ C²(ball x₀ R)`, then for any difference-of-mollifiers Green potential `G`,
`pvMoll r f x₀ - pvMoll δ f x₀ = ∫ y, (euclidHessian f (x₀ + y)).trace * G y`. -/
theorem mollify_sub_mollify_eq_integral_laplacian {x₀ : E} {δ r R : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hrR : r < R)
    {f : E → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (ball x₀ R))
    {G : E → ℝ} (hG_c2 : ContDiff ℝ 2 G) (hG_supp : HasCompactSupport G)
    (hG_tsupp : tsupport G ⊆ closedBall (0 : E) r)
    (hG_lap : ∀ y : E, (euclidHessian G y).trace = radMollifier r y - radMollifier δ y) :
    pvMoll r f x₀ - pvMoll δ f x₀ =
      ∫ y : E, (euclidHessian f (x₀ + y)).trace * G y := by
  have hr : 0 < r := hδ.trans hδr
  let u : E → ℝ := fun y => f (x₀ + y)
  have hu_c2 : ContDiffOn ℝ 2 u (ball (0 : E) R) := by
    refine hf_c2.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => ?_
    simpa [mem_ball, dist_eq_norm] using hy
  have hgreen := integral_mul_laplacian_eq_integral_laplacian_mul isOpen_ball hu_c2 hG_c2 hG_supp
    (hG_tsupp.trans (closedBall_subset_ball hrR))
  have hr_int : Integrable (fun y : E => u y * radMollifier r y) :=
    (continuous_mul_of_tsupport_subset isOpen_ball hu_c2.continuousOn
      (contDiff_radMollifier r).continuous
      ((tsupport_radMollifier_subset hr).trans
        (closedBall_subset_ball hrR))).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_left (hasCompactSupport_radMollifier hr))
  have hd_int : Integrable (fun y : E => u y * radMollifier δ y) :=
    (continuous_mul_of_tsupport_subset isOpen_ball hu_c2.continuousOn
      (contDiff_radMollifier δ).continuous
      ((tsupport_radMollifier_subset hδ).trans
        (closedBall_subset_ball (hδr.trans hrR)))).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_left (hasCompactSupport_radMollifier hδ))
  have hlhs : ∫ y : E, u y * (euclidHessian G y).trace = pvMoll r f x₀ - pvMoll δ f x₀ := by
    have heq : (fun y : E => u y * (euclidHessian G y).trace) =
        fun y => u y * radMollifier r y - u y * radMollifier δ y := funext fun y => by
      rw [hG_lap y]; ring
    rw [heq, integral_sub hr_int hd_int, mollify_eq_integral_add, mollify_eq_integral_add]
    congr 1 <;> exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  rw [← hlhs, hgreen]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [hessianMatrix_comp_add_left])

/-- **Monotonicity of mollification for smooth subharmonic functions**: if `0 < δ < r < R`,
`f ∈ C²(ball x₀ R)`, and `Δ f ≥ 0` on `ball x₀ R`, then `pvMoll δ f x₀ ≤ pvMoll r f x₀`. -/
theorem mollify_mono_of_contDiffOn_subharmonic {x₀ : E} {δ r R : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hrR : r < R)
    {f : E → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (ball x₀ R))
    (hf_sub : ∀ y ∈ ball x₀ R, 0 ≤ (euclidHessian f y).trace) :
    pvMoll δ f x₀ ≤ pvMoll r f x₀ := by
  obtain ⟨G, hG_c2, hG_supp, hG_tsupp, hG_nn, hG_lap, _⟩ :=
    exists_mollify_diff_green_potential hδ hδr
  have hrep := mollify_sub_mollify_eq_integral_laplacian hδ hδr hrR hf_c2 hG_c2 hG_supp hG_tsupp
    hG_lap
  have hnn : 0 ≤ ∫ y : E, (euclidHessian f (x₀ + y)).trace * G y := by
    refine integral_nonneg fun y => ?_
    change 0 ≤ (euclidHessian f (x₀ + y)).trace * G y
    by_cases hy : y ∈ closedBall (0 : E) r
    · have hy_ball : x₀ + y ∈ ball x₀ R := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.mp hy).trans_lt hrR
      exact mul_nonneg (hf_sub (x₀ + y) hy_ball) (hG_nn y)
    · have hG0 : G y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hG_tsupp hm)
      rw [hG0, mul_zero]
  linarith

/-- **Sub-mean-value implies `Δ f ≥ 0`**: if `f ∈ C²(ball x₀ R)` satisfies
`f x₀ ≤ pvMoll r f x₀` for all `r ∈ (0, R)`, then `0 ≤ (euclidHessian f x₀).trace`. -/
theorem laplacian_nonneg_of_le_mollify {x₀ : E} {R : ℝ} (hR : 0 < R)
    {f : E → ℝ} (hf_c2 : ContDiffOn ℝ 2 f (ball x₀ R))
    (hle : ∀ r ∈ Ioo 0 R, f x₀ ≤ pvMoll r f x₀) :
    0 ≤ (euclidHessian f x₀).trace := by
  by_contra hneg
  push Not at hneg
  set c : ℝ := -(euclidHessian f x₀).trace / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have hlap_cont : ContinuousOn (fun y : E => (euclidHessian f y).trace) (ball x₀ R) := by
    have hcomp : ∀ i : Fin (n + 1),
        ContinuousOn (fun y : E => khPartDeriv i (khPartDeriv i f) y) (ball x₀ R) := fun i => by
      have h1 : ContDiffOn ℝ 1 (khPartDeriv i f) (ball x₀ R) :=
        (hf_c2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).clm_apply contDiffOn_const
      exact (h1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply continuousOn_const
    have hsum : ContinuousOn
        (fun y : E => ∑ i : Fin (n + 1), khPartDeriv i (khPartDeriv i f) y) (ball x₀ R) := by
      refine Finset.induction_on (s := (Finset.univ : Finset (Fin (n + 1)))) ?_ ?_
      · simp [continuousOn_const]
      · intro a s ha ih
        exact ((hcomp a).add ih).congr fun y _ => by simp [Finset.sum_insert ha]
    refine hsum.congr fun y _ => ?_
    rw [trace_hessianMatrix_eq_sum_partialDeriv]
  have hlap_ev : ∀ᶠ y in 𝓝 x₀, (euclidHessian f y).trace < -c :=
    (hlap_cont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).eventually
      (Iio_mem_nhds (by dsimp only [c]; linarith))
  obtain ⟨r₁, hr₁, hball_neg⟩ := Metric.mem_nhds_iff.mp hlap_ev
  set r : ℝ := min (r₁ / 2) (R / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁) (half_pos hR)
  have hr_lt_r₁ : r < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr_lt_R : r < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hlap_le_negc : ∀ y ∈ ball x₀ r, (euclidHessian f y).trace ≤ -c := fun y hy =>
    (hball_neg (ball_subset_ball hr_lt_r₁.le hy)).le
  obtain ⟨G, hG_c2, hG_supp, hG_tsupp, hG_nn, hG_lap, hG_int_pos⟩ :=
    exists_mollify_diff_green_potential (half_pos hr_pos) (half_lt_self hr_pos)
  have hrep := mollify_sub_mollify_eq_integral_laplacian (half_pos hr_pos) (half_lt_self hr_pos)
    hr_lt_R hf_c2 hG_c2 hG_supp hG_tsupp hG_lap
  have hG_int : Integrable G := hG_c2.continuous.integrable_of_hasCompactSupport hG_supp
  have hflG_int : Integrable (fun y : E => (euclidHessian f (x₀ + y)).trace * G y) := by
    have hcomp_cont : ContinuousOn (fun y : E => (euclidHessian f (x₀ + y)).trace)
        (ball (0 : E) R) := by
      refine hlap_cont.comp (continuous_const.add continuous_id).continuousOn fun y hy => ?_
      simpa [mem_ball, dist_eq_norm] using hy
    exact (continuous_mul_of_tsupport_subset isOpen_ball hcomp_cont hG_c2.continuous
      (hG_tsupp.trans (closedBall_subset_ball hr_lt_R))).integrable_of_hasCompactSupport
      (hasCompactSupport_mul_left hG_supp)
  have hdiff_le : pvMoll r f x₀ - pvMoll (r / 2) f x₀ ≤ -c * ∫ y : E, G y := by
    rw [hrep, ← integral_const_mul]
    refine integral_mono hflG_int (hG_int.const_mul (-c)) fun y => ?_
    by_cases hy : y ∈ closedBall (0 : E) r
    · have hy_r₁ : x₀ + y ∈ ball x₀ r₁ := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact (mem_closedBall_zero_iff.mp hy).trans_lt hr_lt_r₁
      exact mul_le_mul_of_nonneg_right (hball_neg hy_r₁).le (hG_nn y)
    · have hG0 : G y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hG_tsupp hm)
      rw [hG0, mul_zero, mul_zero]
  have hmono_neg : ∀ δ ∈ Ioo 0 (r / 2), pvMoll (r / 2) f x₀ ≤ pvMoll δ f x₀ := fun δ hδ => by
    have hnf_c2 : ContDiffOn ℝ 2 (-f) (ball x₀ r) := (hf_c2.mono (ball_subset_ball hr_lt_R.le)).neg
    have hnf_sub : ∀ y ∈ ball x₀ r, 0 ≤ (euclidHessian (-f) y).trace := fun y hy => by
      have hneg_hess : euclidHessian (-f) y = -euclidHessian f y := by
        ext i j
        rw [Matrix.neg_apply, hessianMatrix_eq_partialDeriv, hessianMatrix_eq_partialDeriv]
        have h1 : khPartDeriv j (-f) = fun z => -(khPartDeriv j f z) := funext fun z => by
          simp [khPartDeriv, fderiv_neg]
        rw [h1]
        have h2 : (fun z => -(khPartDeriv j f z)) = -(khPartDeriv j f) := rfl
        rw [h2]
        simp [khPartDeriv, fderiv_neg]
      rw [hneg_hess, Matrix.trace_neg]
      linarith [hlap_le_negc y hy]
    have hle_neg := mollify_mono_of_contDiffOn_subharmonic hδ.1 hδ.2 (half_lt_self hr_pos)
      hnf_c2 hnf_sub
    have hm_neg : ∀ ε : ℝ, pvMoll ε (-f) x₀ = -pvMoll ε f x₀ := fun ε => by
      rw [mollify_apply, mollify_apply, ← integral_neg]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => by simp [Pi.neg_apply])
    rw [hm_neg, hm_neg] at hle_neg
    linarith
  have hlim : Tendsto (fun δ : ℝ => pvMoll δ f x₀) (𝓝[>] 0) (𝓝 (f x₀)) := by
    refine tendsto_mollify_of_continuousAt hR (fun δ hδ => ?_)
      (hf_c2.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR)))
    have hcont_sub : ContinuousOn (fun y : E => f (x₀ - y)) (ball (0 : E) R) := by
      refine hf_c2.continuousOn.comp (continuous_const.sub continuous_id).continuousOn ?_
      intro y hy
      simpa [mem_ball, dist_eq_norm] using hy
    have hts : tsupport (radMollifier (n := n) δ) ⊆ ball (0 : E) R :=
      (tsupport_radMollifier_subset hδ.1).trans (closedBall_subset_ball hδ.2)
    have hprod_cont : Continuous (fun y : E => radMollifier δ y * f (x₀ - y)) := by
      simpa only [mul_comm] using continuous_mul_of_tsupport_subset isOpen_ball hcont_sub
        (contDiff_radMollifier δ).continuous hts
    exact hprod_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_radMollifier hδ.1).mul_right
  have hr2_le : pvMoll (r / 2) f x₀ ≤ f x₀ :=
    ge_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsGT (half_pos hr_pos)) hmono_neg)
  have hfr_le : f x₀ ≤ pvMoll r f x₀ := hle r ⟨hr_pos, hr_lt_R⟩
  nlinarith

end KHessianMollify

end TauCeti.PDE

end
