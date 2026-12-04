module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RationalTrace
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Periodic Smooth Subharmonic Strip Data and Total Riesz Mass

This module defines `Dynamics.PeriodicSubharmonicStrip` for $1$-periodic bounded $C^2$ functions on
horizontal strips $\mathbb{R} \times (-2R, 2R)$ with nonnegative Laplacian $\rho = u_{xx} + u_{yy}$,
instantiates it to the normalized log-Frobenius norm of analytic $\mathrm{SL}(2, \mathbb{C})$
cocycle iterates, and proves the total Riesz mass bound
$\int_{-R}^R \int_0^1 \rho(x, y)\,dx\,dy \le 35 B / R$.

## Main declarations

- `Dynamics.PeriodicSubharmonicStrip`, `Dynamics.PeriodicSubharmonicStrip.rho`
- `Dynamics.frobNormSq`, `Dynamics.l2_opNorm_sq_le_frobNormSq`,
  `Dynamics.frobNormSq_le_four_mul_l2_opNorm_sq`
- `Dynamics.logSumNormSqData`, `Dynamics.cocycleSubharmonicData`,
  `Dynamics.cocycleSubharmonicData_u_eq`, `Dynamics.cocycleSubharmonicData_u_diff_bounds`
- `Dynamics.integral_integral_swap_rect`, `Dynamics.riesz_mass_le`
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real ENNReal Matrix Matrix.Norms.L2Operator Interval

local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Periodic Subharmonic Data Structure and Smooth Log-Frobenius Instantiation -/

section SubharmonicData

/-- A bounded $1$-periodic function $u(x, y)$ on $\mathbb{R} \times (-2R, 2R)$ with explicit
continuous first and second partial derivatives and nonnegative Laplacian
$\rho = u_{xx} + u_{yy} \ge 0$. -/
structure PeriodicSubharmonicStrip (R B : ℝ) where
  /-- The underlying $1$-periodic function $u(x, y)$ on $\mathbb{R} \times (-2R, 2R)$. -/
  u : ℝ → ℝ → ℝ
  /-- First horizontal partial derivative $u_x(x, y)$. -/
  ux : ℝ → ℝ → ℝ
  /-- Second horizontal partial derivative $u_{xx}(x, y)$. -/
  uxx : ℝ → ℝ → ℝ
  /-- First vertical partial derivative $u_y(x, y)$. -/
  uy : ℝ → ℝ → ℝ
  /-- Second vertical partial derivative $u_{yy}(x, y)$. -/
  uyy : ℝ → ℝ → ℝ
  hR : 0 < R
  hB : 0 < B
  hu_nonneg : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), 0 ≤ u x y
  hu_le : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), u x y ≤ B
  hper : ∀ y ∈ Ioo (-(2 * R)) (2 * R), Function.Periodic (fun x ↦ u x y) 1
  hper_x : ∀ y ∈ Ioo (-(2 * R)) (2 * R), Function.Periodic (fun x ↦ ux x y) 1
  hderiv_x : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), HasDerivAt (fun t ↦ u t y) (ux x y) x
  hderiv_xx : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), HasDerivAt (fun t ↦ ux t y) (uxx x y) x
  hderiv_y : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), HasDerivAt (fun s ↦ u x s) (uy x y) y
  hderiv_yy : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), HasDerivAt (fun s ↦ uy x s) (uyy x y) y
  hcont_u :
    ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R))
  hcont_ux :
    ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R))
  hcont_uxx :
    ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R))
  hcont_uy :
    ContinuousOn (fun p : ℝ × ℝ ↦ uy p.1 p.2) (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R))
  hcont_uyy :
    ContinuousOn (fun p : ℝ × ℝ ↦ uyy p.1 p.2) (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R))
  hlap_nonneg : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), 0 ≤ uxx x y + uyy x y

/-- The Laplacian (Riesz density) $\rho(x, y) = u_{xx}(x, y) + u_{yy}(x, y) \ge 0$. -/
@[expose] def PeriodicSubharmonicStrip.rho {R B : ℝ} (D : PeriodicSubharmonicStrip R B)
    (x y : ℝ) : ℝ :=
  D.uxx x y + D.uyy x y

theorem PeriodicSubharmonicStrip.rho_eq {R B : ℝ} (D : PeriodicSubharmonicStrip R B) (x y : ℝ) :
    D.rho x y = D.uxx x y + D.uyy x y := rfl

theorem PeriodicSubharmonicStrip.rho_nonneg {R B : ℝ} (D : PeriodicSubharmonicStrip R B)
    (x : ℝ) {y : ℝ} (hy : y ∈ Ioo (-(2 * R)) (2 * R)) : 0 ≤ D.rho x y :=
  D.hlap_nonneg x y hy

theorem PeriodicSubharmonicStrip.hcont_rho {R B : ℝ} (D : PeriodicSubharmonicStrip R B) :
    ContinuousOn (fun p : ℝ × ℝ ↦ D.rho p.1 p.2) (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) :=
  D.hcont_uxx.add D.hcont_uyy

/-- Squared Frobenius norm $\sum_{i, j} |M_{ij}|^2$ of a $2 \times 2$ complex matrix. -/
noncomputable def frobNormSq (M : Mat2ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2

@[simp]
theorem frobNormSq_zero : frobNormSq 0 = 0 := by
  simp [frobNormSq]

/-- Elementary equivalence $\|M\|_2^2 \le \|M\|_F^2$ on $2 \times 2$ matrices. -/
theorem l2_opNorm_sq_le_frobNormSq (M : Mat2ℂ) : ‖M‖ ^ 2 ≤ frobNormSq M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  have hfnn : 0 ≤ frobNormSq M := by dsimp only [frobNormSq]; positivity
  have hbound : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ ≤ Real.sqrt (frobNormSq M) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
    have hv_sq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v‖ ^ 2 ≤
        frobNormSq M * ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      dsimp only [frobNormSq]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Matrix.toEuclideanCLM_apply_apply]
      calc ‖∑ j : Fin 2, M i j * v j‖ ^ 2
          ≤ (∑ j : Fin 2, ‖M i j * v j‖) ^ 2 := by
            gcongr; exact norm_sum_le _ _
        _ = (∑ j : Fin 2, ‖M i j‖ * ‖v j‖) ^ 2 := by simp_rw [norm_mul]
        _ ≤ (∑ j : Fin 2, ‖M i j‖ ^ 2) * (∑ j : Fin 2, ‖v j‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hnn : 0 ≤ Real.sqrt (frobNormSq M) * ‖v‖ := by positivity
    nlinarith [Real.sq_sqrt hfnn,
      sq_nonneg ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M v‖]
  calc ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ ^ 2
      ≤ (Real.sqrt (frobNormSq M)) ^ 2 := by gcongr
    _ = frobNormSq M := Real.sq_sqrt hfnn

/-- Elementary equivalence $\|M\|_F^2 \le 4 \|M\|_2^2$ on $2 \times 2$ matrices. -/
theorem frobNormSq_le_four_mul_l2_opNorm_sq (M : Mat2ℂ) : frobNormSq M ≤ 4 * ‖M‖ ^ 2 := by
  have hentry : ∀ i j : Fin 2, ‖M i j‖ ≤ ‖M‖ := fun i j ↦ by
    let e : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single j 1
    have he : ‖e‖ = 1 := by simp [e]
    have hcoord : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M e) i = M i j := by
      rw [Matrix.toEuclideanCLM_apply_apply]; simp [e, EuclideanSpace.single]
    calc ‖M i j‖ = ‖(Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M e) i‖ := by rw [hcoord]
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M e‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M‖ * ‖e‖ :=
          ContinuousLinearMap.le_opNorm _ e
      _ = ‖M‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM, he, mul_one]
  dsimp only [frobNormSq]
  calc (∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2)
      ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, ‖M‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have := hentry i j; gcongr
    _ = 4 * ‖M‖ ^ 2 := by simp; ring

private lemma lagrange_complex_cauchy_schwarz {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖∑ a : ι, star (u a) * v a‖ ^ 2 ≤ (∑ a : ι, ‖u a‖ ^ 2) * (∑ a : ι, ‖v a‖ ^ 2) := by
  have hid : ∑ a : ι, ∑ b : ι, ‖u a * v b - u b * v a‖ ^ 2 =
      2 * ((∑ a : ι, ‖u a‖ ^ 2) * (∑ a : ι, ‖v a‖ ^ 2) -
        ‖∑ a : ι, star (u a) * v a‖ ^ 2) := by
    have hterm : ∀ a b : ι, ‖u a * v b - u b * v a‖ ^ 2 =
        ‖u a‖ ^ 2 * ‖v b‖ ^ 2 + ‖u b‖ ^ 2 * ‖v a‖ ^ 2 -
          2 * ((star (u a) * v a) * star (star (u b) * v b)).re := by
      intro a b
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ a : ι, ∑ b : ι, ‖u a‖ ^ 2 * ‖v b‖ ^ 2) =
        (∑ a : ι, ‖u a‖ ^ 2) * (∑ b : ι, ‖v b‖ ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
    have h2 : (∑ a : ι, ∑ b : ι, ‖u b‖ ^ 2 * ‖v a‖ ^ 2) =
        (∑ a : ι, ‖u a‖ ^ 2) * (∑ b : ι, ‖v b‖ ^ 2) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [Finset.mul_sum]
    have h3 : (∑ a : ι, ∑ b : ι, 2 * ((star (u a) * v a) * star (star (u b) * v b)).re) =
        2 * ‖∑ a : ι, star (u a) * v a‖ ^ 2 := by
      set W : ℂ := ∑ a : ι, star (u a) * v a
      have hW : (W * star W).re = ‖W‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      rw [← hW]
      have hsum : W * star W =
          ∑ a : ι, ∑ b : ι, (star (u a) * v a) * star (star (u b) * v b) := by
        dsimp only [W]
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
      rw [hsum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Complex.re_sum, Finset.mul_sum]
    rw [h1, h2, h3]; ring
  have hnn : 0 ≤ ∑ a : ι, ∑ b : ι, ‖u a * v b - u b * v a‖ ^ 2 := by positivity
  linarith

private lemma hasDerivAt_re_of_hasDerivAt {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s ↦ (γ s).re) v.re t := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_im_of_hasDerivAt {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s ↦ (γ s).im) v.im t := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h

private lemma hasDerivAt_star_mul_re {γ₁ γ₂ : ℝ → ℂ} {v₁ v₂ : ℂ} {t : ℝ}
    (h₁ : HasDerivAt γ₁ v₁ t) (h₂ : HasDerivAt γ₂ v₂ t) :
    HasDerivAt (fun s ↦ (star (γ₁ s) * γ₂ s).re)
      ((star v₁ * γ₂ t).re + (star (γ₁ t) * v₂).re) t := by
  have heq : (fun s ↦ (star (γ₁ s) * γ₂ s).re) =
      fun s ↦ (γ₁ s).re * (γ₂ s).re + (γ₁ s).im * (γ₂ s).im := by
    ext s; simp
  rw [heq]
  have hr := (hasDerivAt_re_of_hasDerivAt h₁).mul (hasDerivAt_re_of_hasDerivAt h₂)
  have hi := (hasDerivAt_im_of_hasDerivAt h₁).mul (hasDerivAt_im_of_hasDerivAt h₂)
  convert hr.add hi using 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma hasDerivAt_norm_sq_of_hasDerivAt {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (h : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * (star (γ t) * v).re) t := by
  have heq : (fun s ↦ ‖γ s‖ ^ 2) = fun s ↦ (star (γ s) * γ s).re := by
    ext s; rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  rw [heq]
  convert hasDerivAt_star_mul_re h h using 1
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma deriv_periodic_of_differentiableOn {U : Set ℂ} {g : ℂ → ℂ}
    (hU : IsOpen U) (hU_shift : ∀ z ∈ U, z + 1 ∈ U)
    (hg : DifferentiableOn ℂ g U) (hper : ∀ z ∈ U, g (z + 1) = g z) :
    ∀ z ∈ U, deriv g (z + 1) = deriv g z := by
  intro z hz
  have hd : HasDerivAt g (deriv g (z + 1)) (z + 1) :=
    (hg.differentiableAt (hU.mem_nhds (hU_shift z hz))).hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ ↦ g (w + 1)) (deriv g (z + 1)) z := by
    have h := hd.comp z ((hasDerivAt_id z).add_const (1 : ℂ))
    simpa [Function.comp_def] using h
  have heq : (fun w : ℂ ↦ g (w + 1)) =ᶠ[𝓝 z] g :=
    Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw ↦ hper w hw
  exact (hcomp.congr_of_eventuallyEq heq.symm).deriv.symm

private lemma hasDerivAt_holomorphic_horiz {g : ℂ → ℂ} {z : ℂ} {x y : ℝ}
    (hz : z = (x : ℂ) + (y : ℂ) * I) (hg : DifferentiableAt ℂ g z) :
    HasDerivAt (fun t : ℝ ↦ g ((t : ℂ) + (y : ℂ) * I)) (deriv g z) x := by
  have hd : HasDerivAt g (deriv g z) ((x : ℂ) + (y : ℂ) * I) := hz ▸ hg.hasDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * I) 1 x := by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y : ℂ) * I)
  have hfd := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hline
  change HasDerivAt (fun t : ℝ ↦ g ((t : ℂ) + (y : ℂ) * I)) _ x at hfd
  simpa using hfd

private lemma hasDerivAt_holomorphic_vert {g : ℂ → ℂ} {z : ℂ} {x y : ℝ}
    (hz : z = (x : ℂ) + (y : ℂ) * I) (hg : DifferentiableAt ℂ g z) :
    HasDerivAt (fun s : ℝ ↦ g ((x : ℂ) + (s : ℂ) * I)) (I * deriv g z) y := by
  have hd : HasDerivAt g (deriv g z) ((x : ℂ) + (y : ℂ) * I) := hz ▸ hg.hasDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * I) I y := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x : ℂ)
  have hfd := (hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hline
  change HasDerivAt (fun s : ℝ ↦ g ((x : ℂ) + (s : ℂ) * I)) _ y at hfd
  simpa [mul_comm] using hfd

/-- Construct `PeriodicSubharmonicStrip` from a finite family of $1$-periodic holomorphic functions
on $S_{2R}$ whose squared norm sum lies in $[1, 4 e^{2 n M}]$, scaled by $(2n)^{-1}$. -/
noncomputable def logSumNormSqData {ι : Type*} [Fintype ι] {R M : ℝ} {n : ℕ}
    (hR : 0 < R) (hM : 0 < M) (hn : 0 < n)
    (f : ι → ℂ → ℂ)
    (hdiff : ∀ a, DifferentiableOn ℂ (f a) (TransferCocycle.horizontalStrip (2 * R)))
    (hper : ∀ a, ∀ z ∈ TransferCocycle.horizontalStrip (2 * R), f a (z + 1) = f a z)
    (hlo : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R), 1 ≤ ∑ a : ι, ‖f a z‖ ^ 2)
    (hhi : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ∑ a : ι, ‖f a z‖ ^ 2 ≤ 4 * Real.exp (2 * (n : ℝ) * M)) :
    PeriodicSubharmonicStrip R (M + 1) := by
  let U : Set ℂ := TransferCocycle.horizontalStrip (2 * R)
  have hU_open : IsOpen U := TransferCocycle.isOpen_horizontalStrip (2 * R)
  have hU_shift : ∀ z ∈ U, z + 1 ∈ U := fun z hz ↦ by
    simpa [U, TransferCocycle.mem_horizontalStrip] using hz
  have hana : ∀ a, AnalyticOnNhd ℂ (f a) U := fun a ↦
    (hdiff a).analyticOnNhd hU_open
  have hdiff1 : ∀ a, DifferentiableOn ℂ (deriv (f a)) U := fun a ↦
    (hana a).deriv.differentiableOn
  have hdiff2 : ∀ a, DifferentiableOn ℂ (deriv (deriv (f a))) U := fun a ↦
    (hana a).deriv.deriv.differentiableOn
  have hper1 : ∀ a, ∀ z ∈ U, deriv (f a) (z + 1) = deriv (f a) z := fun a ↦
    deriv_periodic_of_differentiableOn hU_open hU_shift (hdiff a) (hper a)
  let c : ℝ := (2 * (n : ℝ))⁻¹
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let zpt : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * I
  have hzpt_mem : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), zpt (x, y) ∈ U := fun x y hy ↦ by
    rw [TransferCocycle.mem_horizontalStrip]
    simpa [zpt] using abs_lt.mpr hy
  have hzpt_cont : Continuous zpt :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let S : ℝ → ℝ → ℝ := fun x y ↦ ∑ a : ι, ‖f a (zpt (x, y))‖ ^ 2
  let Sx : ℝ → ℝ → ℝ := fun x y ↦
    2 * ∑ a : ι, (star (f a (zpt (x, y))) * deriv (f a) (zpt (x, y))).re
  let Sxx : ℝ → ℝ → ℝ := fun x y ↦
    2 * ∑ a : ι, (‖deriv (f a) (zpt (x, y))‖ ^ 2 +
      (star (f a (zpt (x, y))) * deriv (deriv (f a)) (zpt (x, y))).re)
  let Sy : ℝ → ℝ → ℝ := fun x y ↦
    2 * ∑ a : ι, (star (f a (zpt (x, y))) * (I * deriv (f a) (zpt (x, y)))).re
  let Syy : ℝ → ℝ → ℝ := fun x y ↦
    2 * ∑ a : ι, (‖deriv (f a) (zpt (x, y))‖ ^ 2 -
      (star (f a (zpt (x, y))) * deriv (deriv (f a)) (zpt (x, y))).re)
  have hS_ge : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), 1 ≤ S x y := fun x y hy ↦
    hlo _ (hzpt_mem x y hy)
  have hS_pos : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), 0 < S x y := fun x y hy ↦
    lt_of_lt_of_le zero_lt_one (hS_ge x y hy)
  have hdx_f : ∀ a x, ∀ y ∈ Ioo (-(2 * R)) (2 * R),
      HasDerivAt (fun t : ℝ ↦ f a (zpt (t, y))) (deriv (f a) (zpt (x, y))) x :=
    fun a x y hy ↦ hasDerivAt_holomorphic_horiz rfl
      ((hdiff a).differentiableAt (hU_open.mem_nhds (hzpt_mem x y hy)))
  have hdx_f1 : ∀ a x, ∀ y ∈ Ioo (-(2 * R)) (2 * R),
      HasDerivAt (fun t : ℝ ↦ deriv (f a) (zpt (t, y)))
        (deriv (deriv (f a)) (zpt (x, y))) x :=
    fun a x y hy ↦ hasDerivAt_holomorphic_horiz rfl
      ((hdiff1 a).differentiableAt (hU_open.mem_nhds (hzpt_mem x y hy)))
  have hdy_f : ∀ a x, ∀ y ∈ Ioo (-(2 * R)) (2 * R),
      HasDerivAt (fun s : ℝ ↦ f a (zpt (x, s))) (I * deriv (f a) (zpt (x, y))) y :=
    fun a x y hy ↦ hasDerivAt_holomorphic_vert rfl
      ((hdiff a).differentiableAt (hU_open.mem_nhds (hzpt_mem x y hy)))
  have hdy_f1 : ∀ a x, ∀ y ∈ Ioo (-(2 * R)) (2 * R),
      HasDerivAt (fun s : ℝ ↦ deriv (f a) (zpt (x, s)))
        (I * deriv (deriv (f a)) (zpt (x, y))) y :=
    fun a x y hy ↦ hasDerivAt_holomorphic_vert rfl
      ((hdiff1 a).differentiableAt (hU_open.mem_nhds (hzpt_mem x y hy)))
  have hdx_S : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), HasDerivAt (fun t ↦ S t y) (Sx x y) x := by
    intro x y hy
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      fun a _ ↦ hasDerivAt_norm_sq_of_hasDerivAt (hdx_f a x y hy)
    simpa [S, Sx, Finset.mul_sum] using hsum
  have hdx_Sx : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R),
      HasDerivAt (fun t ↦ Sx t y) (Sxx x y) x := by
    intro x y hy
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      hasDerivAt_star_mul_re (hdx_f a x y hy) (hdx_f1 a x y hy)
    convert hsum.const_mul 2 using 1
    dsimp only [Sxx]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hnorm : (star (deriv (f a) (zpt (x, y))) * deriv (f a) (zpt (x, y))).re =
        ‖deriv (f a) (zpt (x, y))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    rw [hnorm]
  have hdy_S : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R), HasDerivAt (fun s ↦ S x s) (Sy x y) y := by
    intro x y hy
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      fun a _ ↦ hasDerivAt_norm_sq_of_hasDerivAt (hdy_f a x y hy)
    simpa [S, Sy, Finset.mul_sum] using hsum
  have hdy_Sy : ∀ x, ∀ y ∈ Ioo (-(2 * R)) (2 * R),
      HasDerivAt (fun s ↦ Sy x s) (Syy x y) y := by
    intro x y hy
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun a _ ↦
      hasDerivAt_star_mul_re (hdy_f a x y hy)
        ((hdy_f1 a x y hy).const_mul I)
    convert hsum.const_mul 2 using 1
    dsimp only [Syy]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : (star (I * deriv (f a) (zpt (x, y))) * (I * deriv (f a) (zpt (x, y)))).re =
        ‖deriv (f a) (zpt (x, y))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    have h2 : (star (f a (zpt (x, y))) * (I * (I * deriv (deriv (f a)) (zpt (x, y))))).re =
        -(star (f a (zpt (x, y))) * deriv (deriv (f a)) (zpt (x, y))).re := by
      have hI2 : I * (I * deriv (deriv (f a)) (zpt (x, y))) =
          -deriv (deriv (f a)) (zpt (x, y)) := by
        rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
      rw [hI2, mul_neg, Complex.neg_re]
    rw [h1, h2, sub_eq_add_neg]
  have hcont_f : ∀ a, ContinuousOn (fun p : ℝ × ℝ ↦ f a (zpt p))
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) := fun a ↦
    (hdiff a).continuousOn.comp hzpt_cont.continuousOn fun p hp ↦ hzpt_mem p.1 p.2 hp.2
  have hcont_f1 : ∀ a, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (f a) (zpt p))
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) := fun a ↦
    (hdiff1 a).continuousOn.comp hzpt_cont.continuousOn fun p hp ↦ hzpt_mem p.1 p.2 hp.2
  have hcont_f2 : ∀ a, ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (f a)) (zpt p))
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) := fun a ↦
    (hdiff2 a).continuousOn.comp hzpt_cont.continuousOn fun p hp ↦ hzpt_mem p.1 p.2 hp.2
  have hcont_S : ContinuousOn (fun p : ℝ × ℝ ↦ S p.1 p.2)
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) :=
    continuousOn_finsetSum _ fun a _ ↦ ((hcont_f a).norm).pow 2
  have hcont_Sx : ContinuousOn (fun p : ℝ × ℝ ↦ Sx p.1 p.2)
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) :=
    continuousOn_const.mul <| continuousOn_finsetSum _ fun a _ ↦
      Complex.continuous_re.comp_continuousOn
        ((continuous_star.comp_continuousOn (hcont_f a)).mul (hcont_f1 a))
  have hcont_Sxx : ContinuousOn (fun p : ℝ × ℝ ↦ Sxx p.1 p.2)
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) :=
    continuousOn_const.mul <| continuousOn_finsetSum _ fun a _ ↦
      (((hcont_f1 a).norm).pow 2).add <|
        Complex.continuous_re.comp_continuousOn
          ((continuous_star.comp_continuousOn (hcont_f a)).mul (hcont_f2 a))
  have hcont_Sy : ContinuousOn (fun p : ℝ × ℝ ↦ Sy p.1 p.2)
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) :=
    continuousOn_const.mul <| continuousOn_finsetSum _ fun a _ ↦
      Complex.continuous_re.comp_continuousOn
        ((continuous_star.comp_continuousOn (hcont_f a)).mul
          (continuousOn_const.mul (hcont_f1 a)))
  have hcont_Syy : ContinuousOn (fun p : ℝ × ℝ ↦ Syy p.1 p.2)
      (Set.univ ×ˢ Ioo (-(2 * R)) (2 * R)) :=
    continuousOn_const.mul <| continuousOn_finsetSum _ fun a _ ↦
      (((hcont_f1 a).norm).pow 2).sub <|
        Complex.continuous_re.comp_continuousOn
          ((continuous_star.comp_continuousOn (hcont_f a)).mul (hcont_f2 a))
  refine
    { u := fun x y ↦ c * Real.log (S x y)
      ux := fun x y ↦ c * (Sx x y / S x y)
      uxx := fun x y ↦ c * ((Sxx x y * S x y - Sx x y ^ 2) / S x y ^ 2)
      uy := fun x y ↦ c * (Sy x y / S x y)
      uyy := fun x y ↦ c * ((Syy x y * S x y - Sy x y ^ 2) / S x y ^ 2)
      hR := hR
      hB := by linarith
      hu_nonneg := fun x y hy ↦ mul_nonneg hc_pos.le (Real.log_nonneg (hS_ge x y hy))
      hu_le := fun x y hy ↦ ?_
      hper := fun y hy x ↦ ?_
      hper_x := fun y hy x ↦ ?_
      hderiv_x := fun x y hy ↦ ((hdx_S x y hy).log (hS_pos x y hy).ne').const_mul c
      hderiv_xx := fun x y hy ↦ ?_
      hderiv_y := fun x y hy ↦ ((hdy_S x y hy).log (hS_pos x y hy).ne').const_mul c
      hderiv_yy := fun x y hy ↦ ?_
      hcont_u := continuousOn_const.mul
        (hcont_S.log fun p hp ↦ (hS_pos p.1 p.2 hp.2).ne')
      hcont_ux := continuousOn_const.mul
        (hcont_Sx.div hcont_S fun p hp ↦ (hS_pos p.1 p.2 hp.2).ne')
      hcont_uxx := continuousOn_const.mul
        (((hcont_Sxx.mul hcont_S).sub (hcont_Sx.pow 2)).div (hcont_S.pow 2)
          fun p hp ↦ pow_ne_zero 2 (hS_pos p.1 p.2 hp.2).ne')
      hcont_uy := continuousOn_const.mul
        (hcont_Sy.div hcont_S fun p hp ↦ (hS_pos p.1 p.2 hp.2).ne')
      hcont_uyy := continuousOn_const.mul
        (((hcont_Syy.mul hcont_S).sub (hcont_Sy.pow 2)).div (hcont_S.pow 2)
          fun p hp ↦ pow_ne_zero 2 (hS_pos p.1 p.2 hp.2).ne')
      hlap_nonneg := fun x y hy ↦ ?_ }
  · have hlog_le : Real.log (S x y) ≤ Real.log 4 + 2 * (n : ℝ) * M := by
      have h1 : Real.log (S x y) ≤ Real.log (4 * Real.exp (2 * (n : ℝ) * M)) :=
        Real.log_le_log (hS_pos x y hy) (hhi _ (hzpt_mem x y hy))
      rwa [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (4 : ℝ) = 2 * 2 := by norm_num
        _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he1 he1 (by norm_num) (Real.exp_pos _).le
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    dsimp only [c]
    rw [inv_mul_le_iff₀ hn_pos]
    nlinarith
  · have harg : zpt (x + 1, y) = zpt (x, y) + 1 := by
      dsimp only [zpt]; push_cast; ring
    have hSeq : S (x + 1) y = S x y := by
      dsimp only [S]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [harg, hper a _ (hzpt_mem x y hy)]
    dsimp only; rw [hSeq]
  · have harg : zpt (x + 1, y) = zpt (x, y) + 1 := by
      dsimp only [zpt]; push_cast; ring
    have hSeq : S (x + 1) y = S x y := by
      dsimp only [S]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [harg, hper a _ (hzpt_mem x y hy)]
    have hSxeq : Sx (x + 1) y = Sx x y := by
      dsimp only [Sx]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [harg, hper a _ (hzpt_mem x y hy), hper1 a _ (hzpt_mem x y hy)]
    dsimp only; rw [hSeq, hSxeq]
  · convert ((hdx_Sx x y hy).div (hdx_S x y hy) (hS_pos x y hy).ne').const_mul c using 1
    ring
  · convert ((hdy_Sy x y hy).div (hdy_S x y hy) (hS_pos x y hy).ne').const_mul c using 1
    ring
  · have hsum_lap : Sxx x y + Syy x y = 4 * ∑ a : ι, ‖deriv (f a) (zpt (x, y))‖ ^ 2 := by
      dsimp only [Sxx, Syy]
      rw [← mul_add, ← Finset.sum_add_distrib]
      have : ∀ a : ι,
          (‖deriv (f a) (zpt (x, y))‖ ^ 2 +
            (star (f a (zpt (x, y))) * deriv (deriv (f a)) (zpt (x, y))).re) +
          (‖deriv (f a) (zpt (x, y))‖ ^ 2 -
            (star (f a (zpt (x, y))) * deriv (deriv (f a)) (zpt (x, y))).re) =
          2 * ‖deriv (f a) (zpt (x, y))‖ ^ 2 := fun _ ↦ by ring
      simp_rw [this, ← Finset.mul_sum]; ring
    have hgrad_sq : Sx x y ^ 2 + Sy x y ^ 2 =
        4 * ‖∑ a : ι, star (f a (zpt (x, y))) * deriv (f a) (zpt (x, y))‖ ^ 2 := by
      set W : ℂ := ∑ a : ι, star (f a (zpt (x, y))) * deriv (f a) (zpt (x, y))
      have hSx_eq : Sx x y = 2 * W.re := by
        dsimp only [Sx, W]; rw [Complex.re_sum]
      have hSy_eq : Sy x y = -2 * W.im := by
        dsimp only [Sy, W]
        have hterm : ∀ a : ι,
            (star (f a (zpt (x, y))) * (I * deriv (f a) (zpt (x, y)))).re =
            -(star (f a (zpt (x, y))) * deriv (f a) (zpt (x, y))).im := by
          intro a
          simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
        simp_rw [hterm, Finset.sum_neg_distrib, Complex.im_sum]; ring
      rw [hSx_eq, hSy_eq, Complex.sq_norm, Complex.normSq_apply]; ring
    have hcs := lagrange_complex_cauchy_schwarz
      (fun a ↦ f a (zpt (x, y))) (fun a ↦ deriv (f a) (zpt (x, y)))
    have hnum : 0 ≤ (Sxx x y + Syy x y) * S x y - (Sx x y ^ 2 + Sy x y ^ 2) := by
      rw [hsum_lap, hgrad_sq]
      dsimp only [S]
      linarith
    have hcomb : c * ((Sxx x y * S x y - Sx x y ^ 2) / S x y ^ 2) +
        c * ((Syy x y * S x y - Sy x y ^ 2) / S x y ^ 2) =
        c * (((Sxx x y + Syy x y) * S x y - (Sx x y ^ 2 + Sy x y ^ 2)) / S x y ^ 2) := by
      ring
    rw [hcomb]
    exact mul_nonneg hc_pos.le (div_nonneg hnum (sq_nonneg _))

/-- Smooth log-Frobenius subharmonic data for the $n$-step cocycle iterate $A_n(\beta, \cdot)$. -/
noncomputable def cocycleSubharmonicData {R M : ℝ} {A : ℂ → SL2ℂ}
    (hR : 0 < R) (hM : 0 < M) (hA : TransferCocycle.IsAnalyticCocycle (2 * R) A)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R), ‖(A z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) {n : ℕ} (hn : 0 < n) :
    PeriodicSubharmonicStrip R (M + 1) := by
  let f : Fin 2 × Fin 2 → ℂ → ℂ := fun p z ↦
    (TransferCocycle.complexIterate β A n z : Mat2ℂ) p.1 p.2
  have hdiff : ∀ p, DifferentiableOn ℂ (f p) (TransferCocycle.horizontalStrip (2 * R)) := by
    intro p
    have hmat := TransferCocycle.differentiableOn_complexIterate (α := β) hA n
    let L : Mat2ℂ →L[ℂ] ℂ := LinearMap.mkContinuous
      { toFun := fun M ↦ M p.1 p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      2 fun M ↦ by
        have h1 : ‖M p.1 p.2‖ ^ 2 ≤ frobNormSq M := by
          dsimp only [frobNormSq]
          have hj : ‖M p.1 p.2‖ ^ 2 ≤ ∑ j : Fin 2, ‖M p.1 j‖ ^ 2 :=
            Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖M p.1 j‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.2)
          have hi : (∑ j : Fin 2, ‖M p.1 j‖ ^ 2) ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖M i j‖ ^ 2 :=
            Finset.single_le_sum (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖ ^ 2)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p.1)
          exact hj.trans hi
        have h2 : ‖M p.1 p.2‖ ^ 2 ≤ (2 * ‖M‖) ^ 2 := by
          have := frobNormSq_le_four_mul_l2_opNorm_sq M
          nlinarith
        change ‖M p.1 p.2‖ ≤ 2 * ‖M‖
        nlinarith [norm_nonneg (M p.1 p.2), norm_nonneg M]
    intro z hz
    exact L.differentiableAt.comp_differentiableWithinAt z (hmat z hz)
  have hper : ∀ p, ∀ z ∈ TransferCocycle.horizontalStrip (2 * R), f p (z + 1) = f p z := by
    intro p z hz
    dsimp only [f]
    rw [TransferCocycle.periodic_complexIterate (α := β) hA n z hz]
  have hnorm_it : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ‖(TransferCocycle.complexIterate β A n z : Mat2ℂ)‖ ≤ Real.exp ((n : ℝ) * M) := by
    intro z hz
    clear f hdiff hper hn
    induction n with
    | zero =>
      simp only [TransferCocycle.complexIterate_zero, Matrix.SpecialLinearGroup.coe_one,
        Nat.cast_zero, zero_mul, Real.exp_zero]
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      have h1 : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (1 : Mat2ℂ) =
          ContinuousLinearMap.id ℂ _ := by
        ext v i; simp
      rw [h1]
      exact ContinuousLinearMap.norm_id_le
    | succ k ih =>
      rw [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
      have hz_shift : z + (k : ℂ) * (β : ℂ) ∈ TransferCocycle.horizontalStrip (2 * R) := by
        have hrew : (((k : ℝ) * β : ℝ) : ℂ) = (k : ℂ) * (β : ℂ) := by push_cast; rfl
        rw [← hrew]; exact TransferCocycle.add_ofReal_mem_horizontalStrip hz _
      calc ‖(A (z + (k : ℂ) * (β : ℂ)) : Mat2ℂ) *
              (TransferCocycle.complexIterate β A k z : Mat2ℂ)‖
          ≤ ‖(A (z + (k : ℂ) * (β : ℂ)) : Mat2ℂ)‖ *
              ‖(TransferCocycle.complexIterate β A k z : Mat2ℂ)‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ Real.exp M * Real.exp ((k : ℝ) * M) :=
            mul_le_mul (hbound _ hz_shift) ih (norm_nonneg _) (Real.exp_pos _).le
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * M) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
  have hsum_eq : ∀ z, ∑ p : Fin 2 × Fin 2, ‖f p z‖ ^ 2 =
      frobNormSq (TransferCocycle.complexIterate β A n z : Mat2ℂ) := fun z ↦ by
    dsimp only [frobNormSq, f]; exact Fintype.sum_prod_type _
  refine logSumNormSqData hR hM hn f hdiff hper (fun z _ ↦ ?_) (fun z hz ↦ ?_)
  · rw [hsum_eq]
    have h1 : (1 : ℝ) ≤ ‖(TransferCocycle.complexIterate β A n z : Mat2ℂ)‖ :=
      Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _
    calc (1 : ℝ) = 1 ^ 2 := by ring
      _ ≤ ‖(TransferCocycle.complexIterate β A n z : Mat2ℂ)‖ ^ 2 := by gcongr
      _ ≤ frobNormSq (TransferCocycle.complexIterate β A n z : Mat2ℂ) :=
          l2_opNorm_sq_le_frobNormSq _
  · rw [hsum_eq]
    calc frobNormSq (TransferCocycle.complexIterate β A n z : Mat2ℂ)
        ≤ 4 * ‖(TransferCocycle.complexIterate β A n z : Mat2ℂ)‖ ^ 2 :=
          frobNormSq_le_four_mul_l2_opNorm_sq _
      _ ≤ 4 * (Real.exp ((n : ℝ) * M)) ^ 2 := by
          gcongr; exact hnorm_it z hz
      _ = 4 * Real.exp (2 * (n : ℝ) * M) := by
          rw [← Real.exp_nat_mul]; congr 2; ring

theorem cocycleSubharmonicData_u_eq {R M : ℝ} {A : ℂ → SL2ℂ}
    (hR : 0 < R) (hM : 0 < M) (hA : TransferCocycle.IsAnalyticCocycle (2 * R) A)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R), ‖(A z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) {n : ℕ} (hn : 0 < n) (x y : ℝ) :
    (cocycleSubharmonicData hR hM hA hbound β hn).u x y =
      (2 * (n : ℝ))⁻¹ *
        Real.log (frobNormSq
          (TransferCocycle.complexIterate β A n ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ)) := by
  dsimp only [cocycleSubharmonicData, logSumNormSqData, frobNormSq]
  congr 2
  exact Fintype.sum_prod_type fun p : Fin 2 × Fin 2 ↦
    ‖(TransferCocycle.complexIterate β A n ((x : ℂ) + (y : ℂ) * I) : Mat2ℂ) p.1 p.2‖ ^ 2

theorem cocycleSubharmonicData_u_diff_bounds {R M : ℝ} {A : ℂ → SL2ℂ}
    (hR : 0 < R) (hM : 0 < M) (hA : TransferCocycle.IsAnalyticCocycle (2 * R) A)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R), ‖(A z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ ≤
      (cocycleSubharmonicData hR hM hA hbound β hn).u x 0 ∧
    (cocycleSubharmonicData hR hM hA hbound β hn).u x 0 ≤
      (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)‖ +
        Real.log 2 / (n : ℝ) := by
  rw [cocycleSubharmonicData_u_eq]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  set N : Mat2ℂ := (TransferCocycle.complexIterate β A n (x : ℂ) : Mat2ℂ)
  have hN_ge : 1 ≤ ‖N‖ := Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _
  have hN_pos : 0 < ‖N‖ := lt_of_lt_of_le zero_lt_one hN_ge
  have hF_pos : 0 < frobNormSq N :=
    lt_of_lt_of_le (by positivity) (l2_opNorm_sq_le_frobNormSq N)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · have h1 : Real.log (‖N‖ ^ 2) ≤ Real.log (frobNormSq N) :=
      Real.log_le_log (by positivity) (l2_opNorm_sq_le_frobNormSq N)
    rw [Real.log_pow] at h1
    have h2 : (2 * (n : ℝ))⁻¹ * (2 * Real.log ‖N‖) = (n : ℝ)⁻¹ * Real.log ‖N‖ := by
      field_simp [hn_pos.ne']
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (by simpa using h1) (by positivity)
  · have h1 : Real.log (frobNormSq N) ≤ Real.log (4 * ‖N‖ ^ 2) :=
      Real.log_le_log hF_pos (frobNormSq_le_four_mul_l2_opNorm_sq N)
    rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hN_pos.ne'), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    have h2 : (2 * (n : ℝ))⁻¹ * (2 * Real.log 2 + 2 * Real.log ‖N‖) =
        (n : ℝ)⁻¹ * Real.log ‖N‖ + Real.log 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left (by simpa using h1) (by positivity)

end SubharmonicData

/-! ### 2. Total Riesz Mass Bound via Quartic Cutoff -/

section RieszMass

/-- Fubini's theorem for a jointly continuous function on $[a, b] \times [c, d]$. -/
theorem integral_integral_swap_rect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ → ℝ → E}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    (∫ y in c..d, ∫ x in a..b, g x y) = ∫ x in a..b, ∫ y in c..d, g x y := by
  simp_rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hcd]
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
    rw [Measure.prod_restrict]
    have hsub : Ioc a b ×ˢ Ioc c d ⊆ Icc a b ×ˢ Icc c d :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    exact (hg.integrableOn_compact hcomp).mono_set hsub
  exact (MeasureTheory.integral_integral_swap hint).symm

/-- Continuity of a parameter-dependent interval integral of a jointly continuous function on a
compact rectangle. -/
theorem continuousOn_intervalIntegral_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} {g : ℝ → ℝ → E}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a b ×ˢ uIcc c d)) :
    ContinuousOn (fun x ↦ ∫ t in c..d, g x t) (Icc a b) := by
  have hcomp : IsCompact (Icc a b ×ˢ uIcc c d) := isCompact_Icc.prod isCompact_uIcc
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a b ×ˢ uIcc c d) :=
    hcomp.uniformContinuousOn_of_continuous hg
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  set L : ℝ := |d - c| + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / L) (div_pos hε hL)
  refine ⟨δ, hδ_pos, fun y hy hdist ↦ ?_⟩
  have hint_y : IntervalIntegrable (fun t ↦ g y t) volume c d :=
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hy, ht⟩).intervalIntegrable
  have hint_x : IntervalIntegrable (fun t ↦ g x t) volume c d :=
    (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hx, ht⟩).intervalIntegrable
  rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_y hint_x]
  have hle : ‖∫ t in c..d, (g y t - g x t)‖ ≤ (ε / L) * |d - c| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht' : t ∈ uIcc c d := uIoc_subset_uIcc ht
    have hpd : dist (y, t) (x, t) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
    have hgt := hδ (y, t) ⟨hy, ht'⟩ (x, t) ⟨hx, ht'⟩ hpd
    rw [dist_eq_norm] at hgt
    exact hgt.le
  calc ‖∫ t in c..d, (g y t - g x t)‖ ≤ (ε / L) * |d - c| := hle
    _ < (ε / L) * L := mul_lt_mul_of_pos_left (by dsimp only [L]; linarith) (div_pos hε hL)
    _ = ε := div_mul_cancel₀ ε hL.ne'

/-- Total Riesz mass bound $\int_{-R}^R \int_0^1 \rho(x, y)\,dx\,dy \le \frac{35 B}{R}$ using
the smooth quartic cutoff $\varphi(y) = (a^2 - y^2)^2$ on $[-a, a]$ with $a = \frac{3}{2} R$. -/
theorem riesz_mass_le {R B : ℝ} (D : PeriodicSubharmonicStrip R B) :
    (∫ y in (-R)..R, ∫ x in (0 : ℝ)..1, D.rho x y) ≤ 35 * B / R := by
  have hR := D.hR
  have hB := D.hB
  set a : ℝ := (3 / 2 : ℝ) * R
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < 2 * R := by dsimp only [a]; linarith
  have hR_lt_a : R < a := by dsimp only [a]; linarith
  have hsub_a : Icc (-a) a ⊆ Ioo (-(2 * R)) (2 * R) := fun y hy ↦
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  let φ : ℝ → ℝ := fun y ↦ (a ^ 2 - y ^ 2) ^ 2
  let φ' : ℝ → ℝ := fun y ↦ -4 * y * (a ^ 2 - y ^ 2)
  let φ'' : ℝ → ℝ := fun y ↦ 12 * y ^ 2 - 4 * a ^ 2
  have hφ_deriv : ∀ y, HasDerivAt φ (φ' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ a ^ 2 - s ^ 2) (-(2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_sub (a ^ 2)
    convert h1.pow 2 using 1; dsimp only [φ']; ring
  have hφ'_deriv : ∀ y, HasDerivAt φ' (φ'' y) y := fun y ↦ by
    have heq : φ' = fun s : ℝ ↦ 4 * s ^ 3 - 4 * a ^ 2 * s := by
      ext s; dsimp only [φ']; ring
    rw [heq]
    have h1 := ((hasDerivAt_pow 3 y).const_mul 4).fun_sub
      ((hasDerivAt_id y).const_mul (4 * a ^ 2))
    convert h1 using 1
    · ext s; simp only [id]
    · dsimp only [φ'']; norm_num; ring
  have huxx_zero : ∀ y ∈ Icc (-a) a, (∫ x in (0 : ℝ)..1, D.uxx x y) = 0 := by
    intro y hy
    have hy' := hsub_a hy
    have hcont : ContinuousOn (fun x ↦ D.uxx x y) (Icc 0 1) :=
      D.hcont_uxx.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ ↦ ⟨trivial, hy'⟩)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ D.hderiv_xx x y hy')
      (hcont.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable]
    have hp := D.hper_x y hy' 0
    rw [zero_add] at hp; linarith
  have hrho_eq_uyy : ∀ y ∈ Icc (-a) a,
      (∫ x in (0 : ℝ)..1, D.rho x y) = ∫ x in (0 : ℝ)..1, D.uyy x y := by
    intro y hy
    have hy' := hsub_a hy
    have h1 : ContinuousOn (fun x ↦ D.uxx x y) (Icc 0 1) :=
      D.hcont_uxx.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ ↦ ⟨trivial, hy'⟩)
    have h2 : ContinuousOn (fun x ↦ D.uyy x y) (Icc 0 1) :=
      D.hcont_uyy.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ ↦ ⟨trivial, hy'⟩)
    dsimp only [PeriodicSubharmonicStrip.rho]
    rw [intervalIntegral.integral_add
      (h1.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      (h2.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable,
      huxx_zero y hy, zero_add]
  have hibp_x : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ y in (-a)..a, φ y * D.uyy x y) = ∫ y in (-a)..a, φ'' y * D.u x y := by
    intro x _
    have hcont_uyy : ContinuousOn (fun y ↦ D.uyy x y) (Icc (-a) a) :=
      D.hcont_uyy.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy ↦ ⟨trivial, hsub_a hy⟩)
    have hcont_uy : ContinuousOn (fun y ↦ D.uy x y) (Icc (-a) a) :=
      D.hcont_uy.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy ↦ ⟨trivial, hsub_a hy⟩)
    have hcont_φ' : Continuous φ' := by dsimp only [φ']; fun_prop
    have hcont_φ'' : Continuous φ'' := by dsimp only [φ'']; fun_prop
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -a) (b := a) (u := φ) (u' := φ') (v := fun y ↦ D.uy x y) (v' := fun y ↦ D.uyy x y)
      (fun y _ ↦ hφ_deriv y)
      (fun y hy ↦ D.hderiv_yy x y (hsub_a (by rwa [uIcc_of_le (by linarith)] at hy)))
      (hcont_φ'.intervalIntegrable _ _)
      (hcont_uyy.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
    have hφ_end : φ a = 0 ∧ φ (-a) = 0 := by
      dsimp only [φ]; constructor <;> ring
    rw [hφ_end.1, hφ_end.2, zero_mul, zero_mul, sub_self, zero_sub] at h1
    have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := -a) (b := a) (u := φ') (u' := φ'') (v := fun y ↦ D.u x y) (v' := fun y ↦ D.uy x y)
      (fun y _ ↦ hφ'_deriv y)
      (fun y hy ↦ D.hderiv_y x y (hsub_a (by rwa [uIcc_of_le (by linarith)] at hy)))
      (hcont_φ''.intervalIntegrable _ _)
      (hcont_uy.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
    have hφ'_end : φ' a = 0 ∧ φ' (-a) = 0 := by
      dsimp only [φ']; constructor <;> ring
    rw [hφ'_end.1, hφ'_end.2, zero_mul, zero_mul, sub_self, zero_sub] at h2
    rw [h1, h2, neg_neg]
  have hupper_x : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ y in (-a)..a, φ'' y * D.u x y) ≤ 16 * a ^ 3 * B := by
    intro x _
    have hcont_int : ContinuousOn (fun y ↦ φ'' y * D.u x y) (Icc (-a) a) :=
      (by dsimp only [φ'']; fun_prop : Continuous φ'').continuousOn.mul <|
        D.hcont_u.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy ↦ ⟨trivial, hsub_a hy⟩)
    have hconst : (∫ _ in (-a)..a, (8 * a ^ 2 * B)) = 16 * a ^ 3 * B := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hcont_int.mono (by rw [uIcc_of_le (by linarith)])).intervalIntegrable
      intervalIntegrable_const fun y hy ↦ ?_
    have hy2 : y ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos ha_pos]; exact abs_le.mpr hy)
    have hφ''_le : φ'' y ≤ 8 * a ^ 2 := by dsimp only [φ'']; nlinarith
    have hu_nn := D.hu_nonneg x y (hsub_a hy)
    have hu_le := D.hu_le x y (hsub_a hy)
    nlinarith [sq_nonneg a]
  have hweighted_le :
      (∫ y in (-a)..a, φ y * ∫ x in (0 : ℝ)..1, D.rho x y) ≤ 16 * a ^ 3 * B := by
    have hstep1 : (∫ y in (-a)..a, φ y * ∫ x in (0 : ℝ)..1, D.rho x y) =
        ∫ y in (-a)..a, ∫ x in (0 : ℝ)..1, φ y * D.uyy x y := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le (by linarith)] at hy
      rw [hrho_eq_uyy y hy, ← intervalIntegral.integral_const_mul]
    rw [hstep1]
    have hcont_rect : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2 * D.uyy p.1 p.2)
        (Icc 0 1 ×ˢ Icc (-a) a) :=
      ((by dsimp only [φ]; fun_prop : Continuous φ).comp continuous_snd).continuousOn.mul
        (D.hcont_uyy.mono (Set.prod_mono (subset_univ _) hsub_a))
    rw [integral_integral_swap_rect zero_le_one (by linarith) hcont_rect]
    have hconst : (∫ _ in (0 : ℝ)..1, (16 * a ^ 3 * B)) = 16 * a ^ 3 * B := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hconst]
    have hcont_outer : ContinuousOn (fun x ↦ ∫ y in (-a)..a, φ y * D.uyy x y) (Icc 0 1) := by
      have hsub_c : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2 * D.uyy p.1 p.2)
          (Icc 0 1 ×ˢ uIcc (-a) a) := by
        rwa [uIcc_of_le (by linarith)]
      exact continuousOn_intervalIntegral_param hsub_c
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_outer.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      intervalIntegrable_const fun x hx ↦ ?_
    rw [hibp_x x hx]; exact hupper_x x hx
  let g : ℝ → ℝ := fun y ↦ ∫ x in (0 : ℝ)..1, D.rho x y
  have hg_cont : ContinuousOn g (Icc (-a) a) := by
    have hcont_rho_rect : ContinuousOn (fun p : ℝ × ℝ ↦ D.rho p.2 p.1)
        (Icc (-a) a ×ˢ uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact D.hcont_rho.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun p hp ↦ ⟨trivial, hsub_a hp.1⟩
    exact continuousOn_intervalIntegral_param hcont_rho_rect
  have hg_nn : ∀ y ∈ Icc (-a) a, 0 ≤ g y := fun y hy ↦
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ D.rho_nonneg x (hsub_a hy)
  have hφg_cont : ContinuousOn (fun y ↦ φ y * g y) (Icc (-a) a) :=
    (by dsimp only [φ]; fun_prop : Continuous φ).continuousOn.mul hg_cont
  have hφg_int : ∀ u v, u ∈ Icc (-a) a → v ∈ Icc (-a) a →
      IntervalIntegrable (fun y ↦ φ y * g y) volume u v := fun u v hu hv ↦
    (hφg_cont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hsplit : (∫ y in (-a)..a, φ y * g y) =
      (∫ y in (-a)..(-R), φ y * g y) + (∫ y in (-R)..R, φ y * g y) +
        (∫ y in R..a, φ y * g y) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hφg_int (-a) (-R) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
      (hφg_int (-R) R ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hφg_int (-a) R ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
      (hφg_int R a ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)
    linarith
  have hleft_nn : 0 ≤ ∫ y in (-a)..(-R), φ y * g y :=
    intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
      mul_nonneg (sq_nonneg _) (hg_nn y ⟨hy.1, by linarith [hy.2]⟩)
  have hright_nn : 0 ≤ ∫ y in R..a, φ y * g y :=
    intervalIntegral.integral_nonneg (by linarith) fun y hy ↦
      mul_nonneg (sq_nonneg _) (hg_nn y ⟨by linarith [hy.1], hy.2⟩)
  have hmid_ge : ((25 / 16 : ℝ) * R ^ 4) * (∫ y in (-R)..R, g y) ≤
      ∫ y in (-R)..R, φ y * g y := by
    rw [← intervalIntegral.integral_const_mul]
    have hg_R : IntervalIntegrable g volume (-R) R :=
      (hg_cont.mono (by rw [uIcc_of_le (by linarith)]; exact fun y hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
    refine intervalIntegral.integral_mono_on (by linarith)
      (hg_R.const_mul ((25 / 16 : ℝ) * R ^ 4))
      (hφg_int (-R) R ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩) fun y hy ↦ ?_
    have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hR]; exact abs_le.mpr hy)
    have hφ_ge : (25 / 16 : ℝ) * R ^ 4 ≤ φ y := by
      dsimp only [φ, a]
      have h1 : (5 / 4 : ℝ) * R ^ 2 ≤ ((3 / 2 : ℝ) * R) ^ 2 - y ^ 2 := by nlinarith
      nlinarith [sq_nonneg R]
    exact mul_le_mul_of_nonneg_right hφ_ge (hg_nn y ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hfinal : ((25 / 16 : ℝ) * R ^ 4) * (∫ y in (-R)..R, g y) ≤ 54 * R ^ 3 * B := by
    have h16a : 16 * a ^ 3 * B = 54 * R ^ 3 * B := by dsimp only [a]; ring
    linarith [hweighted_le, hsplit, hleft_nn, hright_nn, hmid_ge]
  rw [le_div_iff₀ hR]
  nlinarith [sq_nonneg R, pow_pos hR 3]

end RieszMass

end Dynamics
