module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

import PaperLib.Analysis.ODE.Floquet
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Commuting Linear ODEs, Matrix Exponential Pencils, and Periodic Averages

This module provides foundational identities, uniqueness, and asymptotic Lyapunov-exponent bounds
for commuting matrix exponential pencils $e^{\alpha(t) I + \beta(t) B}$ and periodic averages under
standard Lean axioms:

- `Matrix.exp_add_smul_one_smul`: splitting `exp (a • 1 + b • B) = Real.exp a • exp (b • B)`.
- `Matrix.hasDerivAt_exp_add_smul_one_smul`: derivative of `s ↦ Real.exp (α s) • exp (β s • B)`.
- `ODE.eq_of_hasDerivAt_matrix_mulVec`: global uniqueness for `x' t = A t *ᵥ x t`.
- `Matrix.tendsto_inv_mul_log_opNorm_exp_pencil_atTop`: asymptotic $\ell^2$ operator-norm growth
  rate `-d + B.spectralAbscissa` when `α t / t → -d` and `β t / t → 1`.
- `Matrix.eventually_inv_mul_log_norm_exp_pencil_mulVec_le`: upper Lyapunov exponent bound for
  every nonzero initial vector `x₀`.
- `Matrix.exists_ne_zero_tendsto_inv_mul_log_norm_exp_pencil_mulVec`: existence of a nonzero initial
  vector `x₀` attaining the exact Lyapunov exponent `-d + B.spectralAbscissa`.
- `Function.Periodic.tendsto_inv_mul_intervalIntegral_atTop`: Cesàro average limit
  `t⁻¹ * ∫ s in 0..t, f s → T⁻¹ * ∫ s in 0..T, f s` for `T`-periodic integrable functions.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Matrix

/-- Splitting the matrix exponential of a real linear pencil `a • 1 + b • B` into the scalar
exponential `Real.exp a` times `NormedSpace.exp (b • B)`. -/
theorem exp_add_smul_one_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (a b : ℝ) :
    NormedSpace.exp (a • (1 : Matrix ι ι ℝ) + b • B) =
      Real.exp a • NormedSpace.exp (b • B) := by
  have hcomm : Commute (a • (1 : Matrix ι ι ℝ)) (b • B) :=
    ((Commute.one_left B).smul_left a).smul_right b
  have h1 : NormedSpace.exp (a • (1 : Matrix ι ι ℝ)) = Real.exp a • (1 : Matrix ι ι ℝ) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).injective <|
      show toEuclideanCLM (n := ι) (𝕜 := ℝ) _ = toEuclideanCLM (n := ι) (𝕜 := ℝ) _ by
        rw [Matrix.toEuclideanCLM_exp_rclike, map_smul, map_one, NormedSpace.exp_real_smul_one,
          map_smul, map_one]
  rw [Matrix.exp_add_of_commute _ _ hcomm, h1, smul_mul_assoc, one_mul]

/-- Derivative of a time-dependent matrix exponential pencil
`s ↦ Real.exp (α s) • NormedSpace.exp (β s • B)` at `t`. -/
theorem hasDerivAt_exp_add_smul_one_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {α β : ℝ → ℝ} {α' β' t : ℝ}
    (hα : HasDerivAt α α' t) (hβ : HasDerivAt β β' t) :
    HasDerivAt (fun s ↦ Real.exp (α s) • NormedSpace.exp (β s • B))
      ((α' • (1 : Matrix ι ι ℝ) + β' • B) *
        (Real.exp (α t) • NormedSpace.exp (β t • B))) t := by
  have h1 : HasDerivAt (fun s ↦ Real.exp (α s)) (Real.exp (α t) * α') t := hα.exp
  open scoped Matrix.Norms.Operator in
  have h2 : HasDerivAt (fun s ↦ NormedSpace.exp (β s • B))
      (β' • (NormedSpace.exp (β t • B) * B)) t :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) B (β t)).scomp t hβ
  open scoped Matrix.Norms.Operator in
  refine (h1.smul h2).congr_deriv ?_
  have hcomm : Commute B (NormedSpace.exp (β t • B)) :=
    open scoped Matrix.Norms.Operator in ((Commute.refl B).smul_right (β t)).exp_right
  rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, hcomm.eq]
  simp only [smul_smul]
  rw [add_comm, mul_comm (Real.exp (α t)) α', mul_comm (Real.exp (α t)) β']

end Matrix

namespace ODE

/-- **Uniqueness of global solutions to homogeneous time-varying matrix ODEs.** If
`A : ℝ → Matrix ι ι ℝ` is continuous and `x, y : ℝ → ι → ℝ` satisfy `x' t = A t *ᵥ x t` and
`y' t = A t *ᵥ y t` everywhere on `ℝ` with `x 0 = y 0`, then `x t = y t` for all `t : ℝ`. -/
theorem eq_of_hasDerivAt_matrix_mulVec {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℝ} (hA : Continuous A) {x y : ℝ → ι → ℝ}
    (hx : ∀ t, HasDerivAt x (A t *ᵥ x t) t) (hy : ∀ t, HasDerivAt y (A t *ᵥ y t) t)
    (h0 : x 0 = y 0) (t : ℝ) : x t = y t := by
  classical
  rw [TauCeti.eq_dysonSeriesLeft_mulVec hA hx t, TauCeti.eq_dysonSeriesLeft_mulVec hA hy t, h0]

end ODE

namespace Matrix

section L2OpNormPencil

open scoped Matrix.Norms.L2Operator

/-- **Asymptotic $\ell^2$ operator-norm growth rate of a matrix exponential pencil.** If
`α t / t → -d` and `β t / t → 1` as `t → +∞`, then
`t⁻¹ * Real.log ‖Real.exp (α t) • NormedSpace.exp (β t • B)‖ → -d + B.spectralAbscissa`. -/
theorem tendsto_inv_mul_log_opNorm_exp_pencil_atTop {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (B : Matrix ι ι ℝ) (d : ℝ) {α β : ℝ → ℝ}
    (hα : Tendsto (fun t : ℝ ↦ α t / t) atTop (𝓝 (-d)))
    (hβ : Tendsto (fun t : ℝ ↦ β t / t) atTop (𝓝 1)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log ‖Real.exp (α t) • NormedSpace.exp (β t • B)‖)
      atTop (𝓝 (-d + B.spectralAbscissa)) := by
  have hβ_top : Tendsto β atTop atTop := by
    have hmul : Tendsto (fun t : ℝ ↦ (β t / t) * t) atTop atTop :=
      Tendsto.pos_mul_atTop zero_lt_one hβ tendsto_id
    refine hmul.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
    exact div_mul_cancel₀ (β t) ht
  have hB_comp : Tendsto (fun t : ℝ ↦ (β t)⁻¹ * Real.log ‖NormedSpace.exp (β t • B)‖)
      atTop (𝓝 B.spectralAbscissa) :=
    (Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop B).comp hβ_top
  have hB_lim : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log ‖NormedSpace.exp (β t • B)‖)
      atTop (𝓝 B.spectralAbscissa) := by
    have hmul : Tendsto
        (fun t : ℝ ↦ (β t / t) * ((β t)⁻¹ * Real.log ‖NormedSpace.exp (β t • B)‖))
        atTop (𝓝 (1 * B.spectralAbscissa)) := hβ.mul hB_comp
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hβ_top.eventually_gt_atTop 0] with t ht
    field_simp [ht.ne']
  refine (hα.add hB_lim).congr fun t ↦ ?_
  have hnorm_pos : ‖NormedSpace.exp (β t • B)‖ ≠ 0 := by
    intro h0
    have hmat0 : NormedSpace.exp (β t • B) = 0 := norm_eq_zero.mp h0
    have hu : IsUnit (0 : Matrix ι ι ℝ) := hmat0 ▸ Matrix.isUnit_exp (β t • B)
    exact not_isUnit_zero hu
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' hnorm_pos, Real.log_exp, mul_add, inv_mul_eq_div,
    div_eq_inv_mul (α t) t]

end L2OpNormPencil

/-- **Upper Lyapunov exponent bound along trajectories of a commuting matrix pencil.** For every
nonzero initial vector `x₀ : ι → ℝ` and every `δ > 0`, eventually as `t → +∞`,
`t⁻¹ * Real.log ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ ≤`
`-d + B.spectralAbscissa + δ`. -/
theorem eventually_inv_mul_log_norm_exp_pencil_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (B : Matrix ι ι ℝ) (d : ℝ) {α β : ℝ → ℝ}
    (hα : Tendsto (fun t : ℝ ↦ α t / t) atTop (𝓝 (-d)))
    (hβ : Tendsto (fun t : ℝ ↦ β t / t) atTop (𝓝 1))
    (x₀ : ι → ℝ) (hx₀ : x₀ ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop,
      t⁻¹ * Real.log ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ ≤
        -d + B.spectralAbscissa + δ := by
  open scoped Matrix.Norms.L2Operator in
  let v₀ : EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm x₀
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ hx₀ <| by
    simpa [v₀] using congrArg (EuclideanSpace.equiv ι ℝ) h
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  have hlim : Tendsto (fun t : ℝ ↦
      t⁻¹ * Real.log ‖Real.exp (α t) • NormedSpace.exp (β t • B)‖ + t⁻¹ * Real.log ‖v₀‖)
      atTop (𝓝 (-d + B.spectralAbscissa)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_inv_mul_log_opNorm_exp_pencil_atTop B d hα hβ).add
        (tendsto_inv_atTop_zero.mul_const (Real.log ‖v₀‖))
  have hev_lt := hlim.eventually (gt_mem_nhds (by linarith : -d + B.spectralAbscissa <
    -d + B.spectralAbscissa + δ))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_lt] with t ht0 ht_lt
  set M : Matrix ι ι ℝ := Real.exp (α t) • NormedSpace.exp (β t • B)
  have hvec_ne : M *ᵥ x₀ ≠ 0 := by
    intro h0
    dsimp only [M] at h0
    rw [Matrix.smul_mulVec, smul_eq_zero] at h0
    rcases h0 with hexp0 | hexp_vec0
    · exact (Real.exp_pos (α t)).ne' hexp0
    · obtain ⟨u, hu⟩ := Matrix.isUnit_exp (β t • B)
      apply hx₀
      calc x₀ = (1 : Matrix ι ι ℝ) *ᵥ x₀ := (Matrix.one_mulVec x₀).symm
        _ = ((↑u⁻¹ : Matrix ι ι ℝ) * ↑u) *ᵥ x₀ := by rw [Units.inv_mul]
        _ = (↑u⁻¹ : Matrix ι ι ℝ) *ᵥ (NormedSpace.exp (β t • B) *ᵥ x₀) := by
            rw [Matrix.mulVec_mulVec, hu]
        _ = 0 := by rw [hexp_vec0, Matrix.mulVec_zero]
  have hvec_pos : 0 < ‖M *ᵥ x₀‖ := norm_pos_iff.mpr hvec_ne
  have hnorm_le : ‖M *ᵥ x₀‖ ≤ ‖M‖ * ‖v₀‖ := by
    have h1 : ‖M *ᵥ x₀‖ ≤ ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x₀)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        PiLp.norm_apply_le ((EuclideanSpace.equiv ι ℝ).symm (M *ᵥ x₀)) i
    have h2 : ‖(EuclideanSpace.equiv ι ℝ).symm (M *ᵥ v₀)‖ ≤ ‖M‖ * ‖v₀‖ :=
      Matrix.l2_opNorm_mulVec M v₀
    exact h1.trans (by simpa [v₀] using h2)
  have hM_pos : 0 < ‖M‖ := by
    by_contra hle
    push Not at hle
    have hM0 : ‖M‖ = 0 := le_antisymm hle (norm_nonneg M)
    rw [hM0, zero_mul] at hnorm_le
    linarith
  have hlog : Real.log ‖M *ᵥ x₀‖ ≤ Real.log ‖M‖ + Real.log ‖v₀‖ := by
    rw [← Real.log_mul hM_pos.ne' hv₀_pos.ne']
    exact Real.log_le_log hvec_pos hnorm_le
  have hmul : t⁻¹ * Real.log ‖M *ᵥ x₀‖ ≤ t⁻¹ * Real.log ‖M‖ + t⁻¹ * Real.log ‖v₀‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht0.le)
  exact hmul.trans ht_lt.le

private lemma exp_smul_mulVec_real_imag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (a b : ℝ) (x y : ι → ℝ)
    (hx : B *ᵥ x = a • x - b • y) (hy : B *ᵥ y = b • x + a • y) (s : ℝ) :
    NormedSpace.exp (s • B) *ᵥ x =
      Real.exp (a * s) • (Real.cos (b * s) • x - Real.sin (b * s) • y) := by
  let sol : ℝ → (ι → ℝ) := fun r ↦
    Real.exp (a * r) • (Real.cos (b * r) • x - Real.sin (b * r) • y)
  have hsol_deriv : ∀ r : ℝ, HasDerivAt sol (B *ᵥ sol r) r := fun r ↦ by
    have de := (Real.hasDerivAt_exp _).comp r ((hasDerivAt_id r).const_mul a)
    have dc := (Real.hasDerivAt_cos _).comp r ((hasDerivAt_id r).const_mul b)
    have ds := (Real.hasDerivAt_sin _).comp r ((hasDerivAt_id r).const_mul b)
    refine (de.smul ((dc.smul_const x).sub (ds.smul_const y))).congr_deriv ?_
    dsimp only [sol]
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hx, hy]
    ext i
    simp only [Function.comp_def, id_eq, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hexp_deriv : ∀ r : ℝ,
      HasDerivAt (fun u ↦ NormedSpace.exp (u • B) *ᵥ x)
        (B *ᵥ (NormedSpace.exp (r • B) *ᵥ x)) r := fun r ↦ by
    have hd_mat : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • B))
        (B * NormedSpace.exp (r • B)) r := by
      simpa using hasDerivAt_exp_add_smul_one_smul B (hasDerivAt_const r 0) (hasDerivAt_id r)
    open scoped Matrix.Norms.Operator in
    let L : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
      ((Matrix.mulVecBilin ℝ ℝ).flip x).toContinuousLinearMap
    rw [Matrix.mulVec_mulVec]
    exact L.hasFDerivAt.comp_hasDerivAt r hd_mat
  have h0 : (fun u : ℝ ↦ NormedSpace.exp (u • B) *ᵥ x) 0 = sol 0 := by
    simp [sol]
  exact _root_.ODE.eq_of_hasDerivAt_matrix_mulVec continuous_const hexp_deriv hsol_deriv h0 s

private lemma exists_eigenvector_bounds_exp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (B : Matrix ι ι ℝ) :
    ∃ (x₀ : ι → ℝ) (m M : ℝ), x₀ ≠ 0 ∧ 0 < m ∧ 0 < M ∧
      ∀ s : ℝ, m * Real.exp (B.spectralAbscissa * s) ≤ ‖NormedSpace.exp (s • B) *ᵥ x₀‖ ∧
        ‖NormedSpace.exp (s • B) *ᵥ x₀‖ ≤ M * Real.exp (B.spectralAbscissa * s) := by
  obtain ⟨z, hz_mem, hz_re⟩ := Matrix.exists_mem_spectrum_re_eq_spectralAbscissa B
  have hdet0 : (z • (1 : Matrix ι ι ℂ) - B.toComplex).det = 0 := by
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hz_mem
    exact hz_mem
  obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet0
  have hw_eig : B.toComplex *ᵥ w = z • w := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm] at hw0
    exact hw0
  let u : ι → ℝ := fun i ↦ (w i).re
  let v : ι → ℝ := fun i ↦ (w i).im
  have hBu : B *ᵥ u = z.re • u - z.im • v := by
    ext i
    have hre := congrArg Complex.re (congrFun hw_eig i)
    simp only [Matrix.toComplex_real, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Pi.smul_apply, smul_eq_mul, Pi.sub_apply, u, v] at hre ⊢
    exact hre
  have hBv : B *ᵥ v = z.im • u + z.re • v := by
    ext i
    have him := congrArg Complex.im (congrFun hw_eig i)
    simp only [Matrix.toComplex_real, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Pi.smul_apply, smul_eq_mul, Pi.add_apply, u, v] at him ⊢
    linarith
  by_cases hzim : z.im = 0
  · have hBu' : B *ᵥ u = z.re • u := by rw [hBu, hzim, zero_smul, sub_zero]
    have hBv' : B *ᵥ v = z.re • v := by rw [hBv, hzim, zero_smul, zero_add]
    by_cases hu : u ≠ 0
    · refine ⟨u, ‖u‖, ‖u‖, hu, norm_pos_iff.mpr hu, norm_pos_iff.mpr hu, fun s ↦ ?_⟩
      have hsol := exp_smul_mulVec_real_imag B z.re 0 u v (by simpa using hBu')
        (by simpa using hBv') s
      simp only [zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] at hsol
      rw [hsol, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, hz_re]
      exact ⟨le_rfl, le_rfl⟩
    · push Not at hu
      have hv : v ≠ 0 := fun hv0 ↦ hw_ne <| funext fun i ↦
        Complex.ext (congrFun hu i) (congrFun hv0 i)
      refine ⟨v, ‖v‖, ‖v‖, hv, norm_pos_iff.mpr hv, norm_pos_iff.mpr hv, fun s ↦ ?_⟩
      have hsol := exp_smul_mulVec_real_imag B z.re 0 v (-u) (by simpa using hBv')
        (by rw [Matrix.mulVec_neg, hBu', smul_neg]; simp) s
      simp only [zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, sub_zero] at hsol
      rw [hsol, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, hz_re]
      exact ⟨le_rfl, le_rfl⟩
  · have hu : u ≠ 0 := by
      intro hu0
      have h0 : z.im • v = 0 := by
        have := hBu
        rw [hu0, Matrix.mulVec_zero, smul_zero, zero_sub, eq_comm, neg_eq_zero] at this
        exact this
      have hv0 : v = 0 := (smul_eq_zero.mp h0).resolve_left hzim
      exact hw_ne (funext fun i ↦ Complex.ext (congrFun hu0 i) (congrFun hv0 i))
    have hlin : ∀ c₁ c₂ : ℝ, c₁ • u + c₂ • v = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hsum
      have hBsum : B *ᵥ (c₁ • u + c₂ • v) = 0 := by rw [hsum, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBu, hBv] at hBsum
      have hrew : c₁ • (z.re • u - z.im • v) + c₂ • (z.im • u + z.re • v) =
          z.re • (c₁ • u + c₂ • v) + z.im • (c₂ • u - c₁ • v) := by
        ext i; simp; ring
      rw [hrew, hsum, smul_zero, zero_add, smul_eq_zero] at hBsum
      have hortho : c₂ • u - c₁ • v = 0 := hBsum.resolve_left hzim
      have hsq : (c₁ ^ 2 + c₂ ^ 2) • u = 0 := by
        calc (c₁ ^ 2 + c₂ ^ 2) • u
          _ = c₁ • (c₁ • u + c₂ • v) + c₂ • (c₂ • u - c₁ • v) := by ext i; simp; ring
          _ = 0 := by rw [hsum, hortho, smul_zero, smul_zero, add_zero]
      have hsq0 : c₁ ^ 2 + c₂ ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hu
      exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c₁, sq_nonneg c₂]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg c₁, sq_nonneg c₂])⟩
    let g : ℝ → ℝ := fun θ ↦ ‖Real.cos θ • u - Real.sin θ • v‖
    have hg_cont : Continuous g :=
      ((Real.continuous_cos.smul continuous_const).sub
        (Real.continuous_sin.smul continuous_const)).norm
    obtain ⟨θ₀, _, hθ₀⟩ := isCompact_Icc.exists_isMinOn
      ⟨(0 : ℝ), le_rfl, Real.two_pi_pos.le⟩ hg_cont.continuousOn
    have hm_pos : 0 < g θ₀ := by
      refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ ?_
      have hvec0 : Real.cos θ₀ • u + (-Real.sin θ₀) • v = 0 := by
        simpa [g, sub_eq_add_neg, neg_smul] using norm_eq_zero.mp h0.symm
      obtain ⟨hc, hs⟩ := hlin (Real.cos θ₀) (-Real.sin θ₀) hvec0
      have h1 := Real.cos_sq_add_sin_sq θ₀
      rw [hc, neg_eq_zero.mp hs] at h1
      norm_num at h1
    have hm_le : ∀ φ : ℝ, g θ₀ ≤ g φ := fun φ ↦ by
      let k : ℤ := ⌊φ / (2 * Real.pi)⌋
      let θ : ℝ := φ - k * (2 * Real.pi)
      have hθ0 : 0 ≤ θ := by
        have := mul_le_mul_of_nonneg_right (Int.floor_le (φ / (2 * Real.pi)))
          Real.two_pi_pos.le
        rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at this
        linarith
      have hθ2pi : θ ≤ 2 * Real.pi := by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (φ / (2 * Real.pi)))
          Real.two_pi_pos
        rw [div_mul_cancel₀ φ Real.two_pi_pos.ne'] at this
        linarith
      have hg_eq : g θ = g φ := by
        dsimp only [g, θ]
        rw [Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi]
      exact hg_eq ▸ hθ₀ ⟨hθ0, hθ2pi⟩
    have hM_pos : 0 < ‖u‖ + ‖v‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hu) (norm_nonneg v)
    refine ⟨u, g θ₀, ‖u‖ + ‖v‖, hu, hm_pos, hM_pos, fun s ↦ ?_⟩
    have hsol := exp_smul_mulVec_real_imag B z.re z.im u v hBu hBv s
    have hnorm_eq : ‖NormedSpace.exp (s • B) *ᵥ u‖ =
        g (z.im * s) * Real.exp (B.spectralAbscissa * s) := by
      rw [hsol, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hz_re, mul_comm]
    rw [hnorm_eq]
    refine ⟨mul_le_mul_of_nonneg_right (hm_le (z.im * s)) (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le⟩
    calc g (z.im * s)
      _ = ‖Real.cos (z.im * s) • u - Real.sin (z.im * s) • v‖ := rfl
      _ ≤ ‖Real.cos (z.im * s) • u‖ + ‖Real.sin (z.im * s) • v‖ := norm_sub_le _ _
      _ = |Real.cos (z.im * s)| * ‖u‖ + |Real.sin (z.im * s)| * ‖v‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖u‖ + 1 * ‖v‖ := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = ‖u‖ + ‖v‖ := by ring

/-- **Attainment of the spectral abscissa Lyapunov exponent along a trajectory.** There exists a
nonzero initial vector `x₀ : ι → ℝ` such that
`t⁻¹ * Real.log ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ → -d + B.spectralAbscissa`
as `t → +∞` whenever `α t / t → -d` and `β t / t → 1`. -/
theorem exists_ne_zero_tendsto_inv_mul_log_norm_exp_pencil_mulVec
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (B : Matrix ι ι ℝ) (d : ℝ) {α β : ℝ → ℝ}
    (hα : Tendsto (fun t : ℝ ↦ α t / t) atTop (𝓝 (-d)))
    (hβ : Tendsto (fun t : ℝ ↦ β t / t) atTop (𝓝 1)) :
    ∃ x₀ : ι → ℝ, x₀ ≠ 0 ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖)
        atTop (𝓝 (-d + B.spectralAbscissa)) := by
  obtain ⟨x₀, m, M, hx₀, hm, hM, hbounds⟩ := exists_eigenvector_bounds_exp_mulVec B
  refine ⟨x₀, hx₀, ?_⟩
  have hbase : Tendsto (fun t : ℝ ↦ α t / t + B.spectralAbscissa * (β t / t))
      atTop (𝓝 (-d + B.spectralAbscissa)) := by
    simpa only [mul_one] using hα.add (hβ.const_mul B.spectralAbscissa)
  have hlow : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log m + (α t / t + B.spectralAbscissa * (β t / t)))
      atTop (𝓝 (-d + B.spectralAbscissa)) := by
    simpa only [zero_mul, zero_add] using
      (tendsto_inv_atTop_zero.mul_const (Real.log m)).add hbase
  have hup : Tendsto (fun t : ℝ ↦ t⁻¹ * Real.log M + (α t / t + B.spectralAbscissa * (β t / t)))
      atTop (𝓝 (-d + B.spectralAbscissa)) := by
    simpa only [zero_mul, zero_add] using
      (tendsto_inv_atTop_zero.mul_const (Real.log M)).add hbase
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    obtain ⟨hl, _⟩ := hbounds (β t)
    have hnorm_eq : ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ =
        Real.exp (α t) * ‖NormedSpace.exp (β t • B) *ᵥ x₀‖ := by
      rw [Matrix.smul_mulVec, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hm_pos : 0 < m * Real.exp (α t + B.spectralAbscissa * β t) := by positivity
    have hle : m * Real.exp (α t + B.spectralAbscissa * β t) ≤
        ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ := by
      rw [hnorm_eq, Real.exp_add]
      calc m * (Real.exp (α t) * Real.exp (B.spectralAbscissa * β t))
        _ = Real.exp (α t) * (m * Real.exp (B.spectralAbscissa * β t)) := by ring
        _ ≤ Real.exp (α t) * ‖NormedSpace.exp (β t • B) *ᵥ x₀‖ :=
            mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le
    have hlog := Real.log_le_log hm_pos hle
    rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht0.le)
    refine hmul.trans_eq' ?_
    field_simp [ht0.ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    obtain ⟨_, hu⟩ := hbounds (β t)
    have hnorm_eq : ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ =
        Real.exp (α t) * ‖NormedSpace.exp (β t • B) *ᵥ x₀‖ := by
      rw [Matrix.smul_mulVec, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnorm_pos : 0 < ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ := by
      rw [hnorm_eq]
      exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le (by positivity) (hbounds (β t)).1)
    have hle : ‖(Real.exp (α t) • NormedSpace.exp (β t • B)) *ᵥ x₀‖ ≤
        M * Real.exp (α t + B.spectralAbscissa * β t) := by
      rw [hnorm_eq, Real.exp_add]
      calc Real.exp (α t) * ‖NormedSpace.exp (β t • B) *ᵥ x₀‖
        _ ≤ Real.exp (α t) * (M * Real.exp (B.spectralAbscissa * β t)) :=
            mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
        _ = M * (Real.exp (α t) * Real.exp (B.spectralAbscissa * β t)) := by ring
    have hlog := Real.log_le_log hnorm_pos hle
    rw [Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr ht0.le)
    refine hmul.trans_eq ?_
    field_simp [ht0.ne']

end Matrix

namespace Function.Periodic

/-- **Asymptotic Cesàro average of a periodic locally integrable function.** If `f : ℝ → ℝ` is
`T`-periodic with `0 < T` and interval integrable on `[0, T]`, then
`t⁻¹ * ∫ s in 0..t, f s → T⁻¹ * ∫ s in 0..T, f s` as `t → +∞`. -/
theorem tendsto_inv_mul_intervalIntegral_atTop {f : ℝ → ℝ} {T : ℝ}
    (hf : Function.Periodic f T) (hT : 0 < T)
    (hint : IntervalIntegrable f volume 0 T) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ∫ s in (0 : ℝ)..t, f s) atTop
      (𝓝 (T⁻¹ * ∫ s in (0 : ℝ)..T, f s)) := by
  set m : ℝ := sInf ((fun t ↦ ∫ x in (0 : ℝ)..t, f x) '' Set.Icc 0 T)
  set M : ℝ := sSup ((fun t ↦ ∫ x in (0 : ℝ)..t, f x) '' Set.Icc 0 T)
  set I : ℝ := ∫ x in (0 : ℝ)..T, f x
  have hfloor : Tendsto (fun t : ℝ ↦ t⁻¹ * (⌊t / T⌋ : ℝ)) atTop (𝓝 T⁻¹) := by
    have hlow_f : Tendsto (fun t : ℝ ↦ T⁻¹ - t⁻¹) atTop (𝓝 T⁻¹) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := T⁻¹)).sub tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_f (tendsto_const_nhds (x := T⁻¹)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
      have h1 : t / T - 1 < (⌊t / T⌋ : ℝ) := Int.sub_one_lt_floor (t / T)
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ht0)
      refine h2.le.trans_eq' ?_
      field_simp [ht0.ne', hT.ne']
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
      have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ht0.le)
      refine h2.trans_eq ?_
      field_simp [ht0.ne', hT.ne']
  have hlow : Tendsto (fun t : ℝ ↦ t⁻¹ * m + (t⁻¹ * (⌊t / T⌋ : ℝ)) * I) atTop (𝓝 (T⁻¹ * I)) := by
    simpa only [zero_mul, zero_add] using
      (tendsto_inv_atTop_zero.mul_const m).add (hfloor.mul_const I)
  have hup : Tendsto (fun t : ℝ ↦ t⁻¹ * M + (t⁻¹ * (⌊t / T⌋ : ℝ)) * I) atTop (𝓝 (T⁻¹ * I)) := by
    simpa only [zero_mul, zero_add] using
      (tendsto_inv_atTop_zero.mul_const M).add (hfloor.mul_const I)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    have hle := hf.sInf_add_zsmul_le_integral_of_pos hint hT t
    rw [zsmul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le)
    rwa [mul_add, ← mul_assoc] at hmul
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht0
    have hle := hf.integral_le_sSup_add_zsmul_of_pos hint hT t
    rw [zsmul_eq_mul] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr ht0.le)
    rwa [mul_add, ← mul_assoc] at hmul

end Function.Periodic

end
