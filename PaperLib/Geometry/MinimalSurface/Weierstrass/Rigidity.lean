module

public import PaperLib.Geometry.MinimalSurface.Weierstrass.Mobius
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Local-to-Global Spherical Conformal Rigidity and Spinor Equivariance

Local-to-global rigidity of spherical conformal isometries on preconnected open planar domains,
the $\mathrm{SU}(2) \to \mathrm{SO}(3)$ spinor rotation matrix intertwining inverse stereographic
projection and the Weierstrass isotropic vector, and benchmark witnesses:

1. **Local-to-global rigidity on preconnected open domains**:
   power-series order-of-contact proof at the origin (`eventuallyEq_id_of_sphericalIsometry_zero`)
   and analytic continuation (`isSphericalIsometryOn_iff_exists_su2Mobius`) characterizing all
   solutions on any preconnected open set `Ω ⊆ ℂ`.
2. **$\mathrm{SU}(2) \to \mathrm{SO}(3)$ spinor rotation matrix and equivariance
   (`su2RotationMatrix`)**:
   orthogonality scaling `Rᵀ * R = R * Rᵀ = (‖a‖² + ‖c‖²)² • 1`, determinant
   `det R = (‖a‖² + ‖c‖²)³`, membership in `Matrix.specialOrthogonalGroup (Fin 3) ℝ` when
   `‖a‖² + ‖c‖² = 1`, equivariance of inverse stereographic projection, and quadratic spinor
   transformation of the Weierstrass isotropic vector
   `ψ(w) = ((1/2)(1 - w²), (i/2)(1 + w²), w)`.
3. **Canonical positive and negative benchmark witnesses**:
   Cayley rotation (`a = 1, c = -1` on `{1}ᶜ`) versus Euclidean dilation `w ↦ 2 * w` and
   squaring `w ↦ w ^ 2` on `ℂ`.

## Main declarations

- `WeierstrassMinimalSurface.eventuallyEq_id_of_sphericalIsometry_zero`,
  `WeierstrassMinimalSurface.isSphericalIsometryOn_iff_exists_su2Mobius`.
- `WeierstrassMinimalSurface.su2RotationMatrix`,
  `WeierstrassMinimalSurface.su2RotationMatrix_transpose_mul_self`,
  `WeierstrassMinimalSurface.su2RotationMatrix_mul_transpose_self`,
  `WeierstrassMinimalSurface.su2RotationMatrix_det`,
  `WeierstrassMinimalSurface.su2RotationMatrix_mem_specialOrthogonalGroup`,
  `WeierstrassMinimalSurface.su2RotationMatrix_mulVec_stereo`,
  `WeierstrassMinimalSurface.su2RotationMatrix_weierstrassQuad`.
- `WeierstrassMinimalSurface.isSphericalIsometryOn_cayley`,
  `WeierstrassMinimalSurface.not_isSphericalIsometryOn_mul_two`,
  `WeierstrassMinimalSurface.not_isSphericalIsometryOn_sq`.
-/

@[expose] public section

open Filter Function Matrix Set Topology

noncomputable section

namespace WeierstrassMinimalSurface

private lemma norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa [Complex.star_def] using Complex.mul_conj' z

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_norm_sq]

private lemma isOpen_linear_ne_zero (c d : ℂ) : IsOpen {z : ℂ | c * z + d ≠ 0} :=
  isOpen_ne_fun (continuous_const.mul continuous_id |>.add continuous_const) continuous_const

private lemma exists_sq_eq_complex (Δ : ℂ) : ∃ s : ℂ, s ^ 2 = Δ := by
  set r : ℝ := ‖Δ‖
  by_cases him : Δ.im = 0
  · by_cases hre : 0 ≤ Δ.re
    · refine ⟨Real.sqrt Δ.re, Complex.ext ?_ ?_⟩
      · rw [sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← sq,
          Real.sq_sqrt hre]
      · rw [sq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
          him]
    · push Not at hre
      have hneg : 0 ≤ -Δ.re := by linarith
      refine ⟨Real.sqrt (-Δ.re) * Complex.I, Complex.ext ?_ ?_⟩
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_sub]
        linarith [Real.sq_sqrt hneg]
      · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, him]
  · set x : ℝ := Real.sqrt ((r + Δ.re) / 2)
    set y : ℝ := (if 0 ≤ Δ.im then 1 else -1) * Real.sqrt ((r - Δ.re) / 2)
    have hr_ge : |Δ.re| ≤ r := Complex.abs_re_le_norm Δ
    have hx_nn : 0 ≤ (r + Δ.re) / 2 := by linarith [neg_le_of_abs_le hr_ge]
    have hy_nn : 0 ≤ (r - Δ.re) / 2 := by linarith [le_of_abs_le hr_ge]
    have hxy_prod : 2 * (x * y) = Δ.im := by
      have hprod : Real.sqrt ((r + Δ.re) / 2) * Real.sqrt ((r - Δ.re) / 2) = |Δ.im| / 2 := by
        rw [← Real.sqrt_mul hx_nn,
          show ((r + Δ.re) / 2) * ((r - Δ.re) / 2) = (r ^ 2 - Δ.re ^ 2) / 4 by ring,
          norm_sq_eq_re_im Δ, add_sub_cancel_left,
          show Δ.im ^ 2 / 4 = (Δ.im / 2) ^ 2 by ring,
          Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [x, y]
      rw [show 2 * (Real.sqrt ((r + Δ.re) / 2) *
          ((if 0 ≤ Δ.im then 1 else -1) * Real.sqrt ((r - Δ.re) / 2))) =
          2 * (if 0 ≤ Δ.im then 1 else -1) *
            (Real.sqrt ((r + Δ.re) / 2) * Real.sqrt ((r - Δ.re) / 2)) by ring, hprod]
      split_ifs with hsign
      · rw [abs_of_nonneg hsign]; ring
      · push Not at hsign; rw [abs_of_neg hsign]; ring
    refine ⟨⟨x, y⟩, Complex.ext ?_ ?_⟩
    · rw [sq, Complex.mul_re]; dsimp only
      have hx2 : x * x = (r + Δ.re) / 2 := by simpa [x, sq] using Real.sq_sqrt hx_nn
      have hy2 : y * y = (r - Δ.re) / 2 := by
        have hs2 : (if 0 ≤ Δ.im then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
        calc y * y = (if 0 ≤ Δ.im then 1 else -1) ^ 2 *
              Real.sqrt ((r - Δ.re) / 2) ^ 2 := by dsimp only [y]; ring
          _ = (r - Δ.re) / 2 := by rw [hs2, one_mul, Real.sq_sqrt hy_nn]
      linarith
    · rw [sq, Complex.mul_im]; dsimp only; linarith

/-! ### 1. Local-to-global spherical rigidity on preconnected open domains -/

/-- Radial ray vanishing lemma for `eventuallyEq_id_of_sphericalIsometry_zero`: if `2 ≤ n`,
`f(z) = z + z^n g(z)` and `f'(z) = 1 + z^(n-1) P(z)` near `0` with `P(0) = n g(0)`, and `f`
satisfies the spherical conformal factor equation on `B(0, ε)`, then `Re(u^(n-1) g(0)) = 0` for
every unit complex number `u`. -/
private lemma ray_re_eq_zero_of_sphericalIsometry_expansion {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 2 ≤ n) (hf_an : AnalyticAt ℂ f 0) (hg_an : AnalyticAt ℂ g 0)
    (hf_exp : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z + z ^ n * g z)
    (hderiv_exp : ∀ᶠ z in 𝓝 (0 : ℂ),
      deriv f z = 1 + z ^ (n - 1) * ((n : ℂ) * g z + z * deriv g z))
    (hiso : ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖deriv f z‖ = (1 + ‖f z‖ ^ 2) / (1 + ‖z‖ ^ 2))
    {u : ℂ} (hu : ‖u‖ = 1) :
    (u ^ (n - 1) * g 0).re = 0 := by
  set P : ℂ → ℂ := fun z ↦ (n : ℂ) * g z + z * deriv g z
  have hP_cont : ContinuousAt P 0 :=
    (continuousAt_const.mul hg_an.continuousAt).add (continuousAt_id.mul hg_an.deriv.continuousAt)
  have hP0 : P 0 = (n : ℂ) * g 0 := by simp [P]
  obtain ⟨δ, hδ_pos, hδ_all⟩ := Metric.eventually_nhds_iff_ball.mp
    (hf_exp.and (hderiv_exp.and (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))))
  set L : ℝ := 2 * (n : ℝ) * (u ^ (n - 1) * g 0).re
  set Φ : ℝ → ℝ := fun t ↦
    (2 * (u ^ (n - 1) * P ((t : ℂ) * u)).re + t ^ (n - 1) * ‖P ((t : ℂ) * u)‖ ^ 2) * (1 + t ^ 2) ^ 2
  set Ψ : ℝ → ℝ := fun t ↦
    t ^ 2 * (2 * (star u * u ^ n * g ((t : ℂ) * u)).re + t ^ (n - 1) * ‖g ((t : ℂ) * u)‖ ^ 2) *
      (2 + ‖f ((t : ℂ) * u)‖ ^ 2 + t ^ 2)
  have hΦ_eq_Ψ : Φ =ᶠ[𝓝[>] (0 : ℝ)] Ψ := by
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ_pos, fun t ht_dist ht_pos ↦ ?_⟩
    rw [Set.mem_Ioi] at ht_pos
    have ht_lt : t < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
    have hnorm_tu : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_real, hu, mul_one, Real.norm_of_nonneg ht_pos.le]
    obtain ⟨hft, hdft, htu_ε⟩ :=
      hδ_all ((t : ℂ) * u) (by rwa [Metric.mem_ball, dist_zero_right, hnorm_tu])
    have hiso_t := hiso ((t : ℂ) * u) htu_ε
    rw [hnorm_tu] at hiso_t
    have h1t_ne : 1 + t ^ 2 ≠ 0 := by positivity
    have hsq_eq :
        (‖deriv f ((t : ℂ) * u)‖ ^ 2 - 1) * (1 + t ^ 2) ^ 2 =
          (‖f ((t : ℂ) * u)‖ ^ 2 - t ^ 2) * (2 + ‖f ((t : ℂ) * u)‖ ^ 2 + t ^ 2) := by
      have hmul_iso : ‖deriv f ((t : ℂ) * u)‖ * (1 + t ^ 2) = 1 + ‖f ((t : ℂ) * u)‖ ^ 2 :=
        ((div_eq_iff h1t_ne).mp hiso_t.symm).symm
      have hsq : (‖deriv f ((t : ℂ) * u)‖ * (1 + t ^ 2)) ^ 2 =
          (1 + ‖f ((t : ℂ) * u)‖ ^ 2) ^ 2 := congrArg (fun x : ℝ ↦ x ^ 2) hmul_iso
      linarith [show (‖deriv f ((t : ℂ) * u)‖ * (1 + t ^ 2)) ^ 2 =
        ‖deriv f ((t : ℂ) * u)‖ ^ 2 * (1 + t ^ 2) ^ 2 by ring]
    have hd_norm :
        ‖deriv f ((t : ℂ) * u)‖ ^ 2 - 1 =
          t ^ (n - 1) * (2 * (u ^ (n - 1) * P ((t : ℂ) * u)).re +
            t ^ (n - 1) * ‖P ((t : ℂ) * u)‖ ^ 2) := by
      rw [hdft]
      set Q : ℂ := u ^ (n - 1) * P ((t : ℂ) * u)
      change ‖1 + ((t : ℂ) * u) ^ (n - 1) * P ((t : ℂ) * u)‖ ^ 2 - 1 = _
      rw [show 1 + ((t : ℂ) * u) ^ (n - 1) * P ((t : ℂ) * u) = 1 + ((t ^ (n - 1) : ℝ) : ℂ) * Q by
        simp only [Q, mul_pow, Complex.ofReal_pow]; ring, norm_sq_eq_re_im]
      have hQ2 : Q.re ^ 2 + Q.im ^ 2 = ‖P ((t : ℂ) * u)‖ ^ 2 := by
        rw [← norm_sq_eq_re_im Q, norm_mul, norm_pow, hu, one_pow, one_mul]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      linear_combination (t ^ (n - 1)) ^ 2 * hQ2
    have hf_norm :
        ‖f ((t : ℂ) * u)‖ ^ 2 - t ^ 2 =
          t ^ (n - 1) * (t ^ 2 * (2 * (star u * u ^ n * g ((t : ℂ) * u)).re +
            t ^ (n - 1) * ‖g ((t : ℂ) * u)‖ ^ 2)) := by
      rw [hft]
      set R : ℂ := u ^ n * g ((t : ℂ) * u)
      rw [show (t : ℂ) * u + ((t : ℂ) * u) ^ n * g ((t : ℂ) * u) =
            (t : ℂ) * u + ((t ^ n : ℝ) : ℂ) * R by simp only [R, mul_pow, Complex.ofReal_pow]; ring,
        norm_sq_eq_re_im]
      have hu2 : u.re ^ 2 + u.im ^ 2 = 1 := by
        have := (norm_sq_eq_re_im u).symm; rwa [hu, one_pow] at this
      have hR2 : R.re ^ 2 + R.im ^ 2 = ‖g ((t : ℂ) * u)‖ ^ 2 := by
        rw [← norm_sq_eq_re_im R, norm_mul, norm_pow, hu, one_pow, one_mul]
      have hre_uR : u.re * R.re + u.im * R.im = (star u * u ^ n * g ((t : ℂ) * u)).re := by
        rw [mul_assoc]; change u.re * R.re + u.im * R.im = (star u * R).re; simp [Complex.mul_re]
      have hexp :
          (((t : ℂ) * u + ((t ^ n : ℝ) : ℂ) * R).re ^ 2 +
            ((t : ℂ) * u + ((t ^ n : ℝ) : ℂ) * R).im ^ 2 - t ^ 2) =
            t ^ 2 * (u.re ^ 2 + u.im ^ 2 - 1) + 2 * (t * t ^ n) * (u.re * R.re + u.im * R.im) +
              (t ^ n) ^ 2 * (R.re ^ 2 + R.im ^ 2) := by
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hexp, hu2, sub_self, mul_zero, zero_add,
        show t * t ^ n = t ^ (n - 1) * t ^ 2 by
          rw [← pow_add, show n - 1 + 2 = n + 1 by omega, pow_succ'],
        show (t ^ n) ^ 2 = t ^ (n - 1) * (t ^ 2 * t ^ (n - 1)) by
          rw [(pow_mul t n 2).symm, ← pow_add, ← pow_add,
            show n - 1 + (2 + (n - 1)) = n * 2 by omega],
        hre_uR, hR2]; ring
    rw [hd_norm, hf_norm] at hsq_eq
    exact mul_right_cancel₀ (pow_ne_zero (n - 1) ht_pos.ne') (by dsimp only [Φ, Ψ]; linarith)
  have htu_cont : Continuous (fun t : ℝ ↦ (t : ℂ) * u) :=
    Complex.continuous_ofReal.mul continuous_const
  have hP_cont_t : ContinuousAt (fun t : ℝ ↦ P ((t : ℂ) * u)) 0 :=
    ContinuousAt.comp (g := P) (f := fun t : ℝ ↦ (t : ℂ) * u) (by simpa using hP_cont)
      (htu_cont.continuousAt (x := (0 : ℝ)))
  have hΦ_cont : ContinuousAt Φ 0 :=
    ((continuous_const.continuousAt.mul
      (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hP_cont_t))).add
      ((continuous_pow (n - 1)).continuousAt.mul (hP_cont_t.norm.pow 2))).mul
      (((continuous_const.add (continuous_pow 2)).pow 2).continuousAt)
  have hΦ0 : Φ 0 = L := by
    dsimp only [Φ, L]
    rw [Complex.ofReal_zero, zero_mul, hP0, zero_pow (by omega : n - 1 ≠ 0), zero_mul, add_zero]
    norm_num; ring
  have hΦ_lim : Tendsto Φ (𝓝 0) (𝓝 L) := by have h := hΦ_cont.tendsto; rwa [hΦ0] at h
  have hg_cont_t : ContinuousAt (fun t : ℝ ↦ g ((t : ℂ) * u)) 0 :=
    ContinuousAt.comp (g := g) (f := fun t : ℝ ↦ (t : ℂ) * u) (by simpa using hg_an.continuousAt)
      (htu_cont.continuousAt (x := (0 : ℝ)))
  have hf_cont_t : ContinuousAt (fun t : ℝ ↦ f ((t : ℂ) * u)) 0 :=
    ContinuousAt.comp (g := f) (f := fun t : ℝ ↦ (t : ℂ) * u) (by simpa using hf_an.continuousAt)
      (htu_cont.continuousAt (x := (0 : ℝ)))
  have hΨ_cont : ContinuousAt Ψ 0 :=
    ((continuous_pow 2).continuousAt.mul
      ((continuous_const.continuousAt.mul
        (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hg_cont_t))).add
        ((continuous_pow (n - 1)).continuousAt.mul (hg_cont_t.norm.pow 2)))).mul
      ((continuousAt_const.add (hf_cont_t.norm.pow 2)).add (continuous_pow 2).continuousAt)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ_lim : Tendsto Ψ (𝓝 0) (𝓝 0) := by have h := hΨ_cont.tendsto; rwa [hΨ0] at h
  have hL_zero : L = 0 := tendsto_nhds_unique (hΦ_lim.mono_left nhdsWithin_le_nhds)
    ((hΨ_lim.mono_left nhdsWithin_le_nhds).congr' hΦ_eq_Ψ.symm)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  dsimp only [L] at hL_zero; nlinarith

/-- **Normalized local rigidity at the origin**: if `f : ℂ → ℂ` is holomorphic on `Metric.ball 0 ε`
(`0 < ε`) with `f 0 = 0`, `deriv f 0 = 1`, and `‖deriv f z‖ = (1 + ‖f z‖ ^ 2) / (1 + ‖z‖ ^ 2)` on
`Metric.ball 0 ε`, then `f =ᶠ[𝓝 0] id`. -/
theorem eventuallyEq_id_of_sphericalIsometry_zero {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 ε))
    (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    (hiso : ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖deriv f z‖ = (1 + ‖f z‖ ^ 2) / (1 + ‖z‖ ^ 2)) :
    f =ᶠ[𝓝 0] id := by
  have hf_an : AnalyticAt ℂ f 0 :=
    hf_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
  by_contra hnot_eq
  have hnot_sub : ¬∀ᶠ z in 𝓝 (0 : ℂ), (fun w ↦ f w - w) z = 0 := fun hsub ↦
    hnot_eq (hsub.mono fun _ hz ↦ sub_eq_zero.mp hz)
  obtain ⟨n, g, hg_an, hg0_ne, hfg⟩ :=
    ((hf_an.sub analyticAt_id).exists_eventuallyEq_pow_smul_ne_zero_iff).mpr hnot_sub
  have hf_exp : ∀ᶠ z in 𝓝 (0 : ℂ), f z = z + z ^ n * g z := by
    filter_upwards [hfg] with z hz
    have hz' : f z - z = z ^ n * g z := by simpa [sub_zero, smul_eq_mul] using hz
    linear_combination hz'
  have hn_ne_zero : n ≠ 0 := by
    rintro rfl; have h0 := hf_exp.self_of_nhds; simp [hf0] at h0; exact hg0_ne h0.symm
  have hn_ne_one : n ≠ 1 := by
    rintro rfl
    have hderiv_eq : deriv f 0 = deriv (fun z : ℂ ↦ z + z * g z) 0 :=
      Filter.EventuallyEq.deriv_eq (hf_exp.mono fun _ hz ↦ by simpa using hz)
    have hhas : HasDerivAt (fun z : ℂ ↦ z + z * g z) (1 + (1 * g 0 + 0 * deriv g 0)) 0 :=
      (hasDerivAt_id 0).add ((hasDerivAt_id 0).mul hg_an.differentiableAt.hasDerivAt)
    rw [hhas.deriv, hf'0] at hderiv_eq
    exact hg0_ne (by linear_combination -hderiv_eq)
  have hn_ge_two : 2 ≤ n := by omega
  have hderiv_exp :
      ∀ᶠ z in 𝓝 (0 : ℂ), deriv f z = 1 + z ^ (n - 1) * ((n : ℂ) * g z + z * deriv g z) := by
    filter_upwards [Filter.EventuallyEq.deriv hf_exp, hg_an.eventually_analyticAt] with z hz hgz
    rw [hz]
    have hmul : HasDerivAt (fun w : ℂ ↦ w ^ n * g w)
        (((n : ℂ) * z ^ (n - 1)) * g z + z ^ n * deriv g z) z :=
      (hasDerivAt_pow n z).mul hgz.differentiableAt.hasDerivAt
    have hadd : HasDerivAt (fun x ↦ x + x ^ n * g x)
        (1 + (((n : ℂ) * z ^ (n - 1)) * g z + z ^ n * deriv g z)) z :=
      (hasDerivAt_id z).add hmul
    rw [hadd.deriv, show z ^ n = z ^ (n - 1) * z by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    ring
  have hre0 : (g 0).re = 0 := by
    simpa using ray_re_eq_zero_of_sphericalIsometry_expansion hε hn_ge_two hf_an hg_an hf_exp
      hderiv_exp hiso norm_one
  have him0 : (g 0).im = 0 := by
    set θ : ℝ := -(Real.pi / (2 * ((n - 1 : ℕ) : ℝ)))
    set u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hu_pow : u ^ (n - 1) = -Complex.I := by
      rw [← Complex.exp_nat_mul]
      have hθ : ((n - 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) =
          ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        have hn1_c_ne : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [θ, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
          Complex.ofReal_ofNat, Complex.ofReal_natCast]
        field_simp [hn1_c_ne]
      rw [hθ, Complex.exp_mul_I,
        show Complex.cos ((-Real.pi / 2 : ℝ) : ℂ) = 0 by
          rw [← Complex.ofReal_cos, neg_div, Real.cos_neg, Real.cos_pi_div_two,
            Complex.ofReal_zero],
        show Complex.sin ((-Real.pi / 2 : ℝ) : ℂ) = -1 by
          rw [← Complex.ofReal_sin, neg_div, Real.sin_neg, Real.sin_pi_div_two, Complex.ofReal_neg,
            Complex.ofReal_one]]
      ring
    have htest := ray_re_eq_zero_of_sphericalIsometry_expansion hε hn_ge_two hf_an hg_an hf_exp
      hderiv_exp hiso (Complex.norm_exp_ofReal_mul_I θ)
    rwa [hu_pow, show (-Complex.I * g 0).re = (g 0).im by simp [Complex.mul_re]] at htest
  exact hg0_ne (Complex.ext hre0 him0)

/-- Local germ extraction around a point `w₀ ∈ Ω` of a spherical conformal isometry `h`: produces
a normalized pair `(a, c)` (`‖a‖ ^ 2 + ‖c‖ ^ 2 = 1`) satisfying
`(c * w + star a) * h w = a * w - star c` on a neighborhood of `w₀`. -/
private lemma exists_local_su2_germ_of_sphericalIsometry {h : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hh : IsSphericalIsometryOn h Ω) {w₀ : ℂ} (hw₀ : w₀ ∈ Ω) :
    ∃ a c : ℂ, ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧
      (fun w ↦ (c * w + star a) * h w) =ᶠ[𝓝 w₀] (fun w ↦ a * w - star c) := by
  set s₁ : ℝ := Real.sqrt (1 + ‖w₀‖ ^ 2)
  set a₁ : ℂ := ((s₁⁻¹ : ℝ) : ℂ)
  set c₁ : ℂ := -(star w₀) / s₁
  obtain ⟨hn₁, hd₁, hf₁0⟩ := su2CenterFromZero_spec w₀
  set z₀ : ℂ := h w₀
  set s₂ : ℝ := Real.sqrt (1 + ‖z₀‖ ^ 2)
  set a₂ : ℂ := ((s₂⁻¹ : ℝ) : ℂ)
  set c₂ : ℂ := star z₀ / s₂
  obtain ⟨hn₂, hd₂, ht₂0, hinv₂⟩ := su2CenterToZero_spec z₀
  have hcont_from : ContinuousAt (su2CenterFromZero w₀) 0 :=
    (hasDerivAt_su2Mobius a₁ c₁ 0 hd₁).continuousAt
  have hcont_h : ContinuousAt h w₀ := (hh.1.analyticAt (hΩ.mem_nhds hw₀)).continuousAt
  have hev₁ : ∀ᶠ ζ in 𝓝 (0 : ℂ), c₁ * ζ + star a₁ ≠ 0 :=
    (isOpen_linear_ne_zero c₁ (star a₁)).mem_nhds hd₁
  have hev_Ω : ∀ᶠ ζ in 𝓝 (0 : ℂ), su2CenterFromZero w₀ ζ ∈ Ω :=
    hcont_from.tendsto (hf₁0.symm ▸ hΩ.mem_nhds hw₀)
  have hev₂ : ∀ᶠ ζ in 𝓝 (0 : ℂ), c₂ * h (su2CenterFromZero w₀ ζ) + star a₂ ≠ 0 := by
    have hcomp_cont : ContinuousAt (fun ζ ↦ h (su2CenterFromZero w₀ ζ)) 0 :=
      ContinuousAt.comp (by rwa [hf₁0]) hcont_from
    exact hcomp_cont.tendsto ((isOpen_linear_ne_zero c₂ (star a₂)).mem_nhds (by rwa [hf₁0]))
  obtain ⟨ε, hε_pos, hε_sub⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hev₁.and (hev_Ω.and hev₂))
  set B : Set ℂ := Metric.ball 0 ε
  have h0B : (0 : ℂ) ∈ B := Metric.mem_ball_self hε_pos
  have hiso_from : IsSphericalIsometryOn (su2CenterFromZero w₀) B :=
    isSphericalIsometryOn_su2Mobius (by linarith) (fun ζ hζ ↦ (hε_sub ζ hζ).1)
  have hiso_to : IsSphericalIsometryOn (su2CenterToZero z₀) {z : ℂ | c₂ * z + star a₂ ≠ 0} :=
    isSphericalIsometryOn_su2Mobius (by linarith) (fun _ hz ↦ hz)
  set g₀ : ℂ → ℂ := su2CenterToZero z₀ ∘ (h ∘ su2CenterFromZero w₀)
  have hiso_g₀ : IsSphericalIsometryOn g₀ B :=
    hiso_to.comp (hh.comp hiso_from (fun ζ hζ ↦ (hε_sub ζ hζ).2.1))
      (fun ζ hζ ↦ (hε_sub ζ hζ).2.2)
  have hg₀_zero : g₀ 0 = 0 := by simp [g₀, hf₁0, z₀]
  set u : ℂ := deriv g₀ 0
  have hu_norm : ‖u‖ = 1 := by simpa [u, hg₀_zero] using hiso_g₀.2 0 h0B
  have hstar_u_mul : star u * u = 1 := by
    rw [star_mul_self_eq_norm_sq, hu_norm, one_pow, Complex.ofReal_one]
  have hmul_star_u : u * star u = 1 := by rw [mul_comm, hstar_u_mul]
  set f : ℂ → ℂ := fun ζ ↦ star u * g₀ ζ
  have hf_deriv : ∀ ζ ∈ B, deriv f ζ = star u * deriv g₀ ζ := fun ζ hζ ↦
    ((differentiableAt_of_deriv_ne_zero (hiso_g₀.deriv_ne_zero hζ)).hasDerivAt.const_mul
      (star u)).deriv
  have hf_id : f =ᶠ[𝓝 0] id :=
    eventuallyEq_id_of_sphericalIsometry_zero hε_pos (hiso_g₀.1.const_mul (star u))
      (by simp [f, hg₀_zero]) (by rw [hf_deriv 0 h0B]; exact hstar_u_mul)
      (fun ζ hζ ↦ by
        rw [hf_deriv ζ hζ, norm_mul, norm_star, hu_norm, one_mul, hiso_g₀.2 ζ hζ]
        simp [f, hu_norm])
  obtain ⟨v, hv_sq⟩ := exists_sq_eq_complex u
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv_sq, hu_norm]
    nlinarith [norm_nonneg v]
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hv_star : v * star v = 1 := by
    rw [mul_star_self_eq_norm_sq, hv_norm, one_pow, Complex.ofReal_one]
  have hv_div_star : v / star v = u := by
    rw [div_eq_iff (star_ne_zero.mpr hv_ne), ← hv_sq, sq]; linear_combination -v * hv_star
  set a₃ : ℂ := v * a₁
  set c₃ : ℂ := star v * (-c₁)
  have hn₃ : ‖a₃‖ ^ 2 + ‖c₃‖ ^ 2 = 1 := by
    simp only [a₃, c₃, norm_mul, norm_star, norm_neg, hv_norm, one_mul]; exact hn₁
  set a : ℂ := star a₂ * a₃ - star (-c₂) * c₃
  set c : ℂ := (-c₂) * a₃ + star (star a₂) * c₃
  have hac_norm : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 := by
    have hprod :
        ‖star a₂ * a₃ - star (-c₂) * c₃‖ ^ 2 + ‖(-c₂) * a₃ + star (star a₂) * c₃‖ ^ 2 =
          (‖a₂‖ ^ 2 + ‖c₂‖ ^ 2) * (‖a₃‖ ^ 2 + ‖c₃‖ ^ 2) := by
      simp only [norm_sq_eq_re_im, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
    dsimp only [a, c]; rw [hprod, hn₂, hn₃, mul_one]
  obtain ⟨_, hd₁_to, ht₁0, hinv₁⟩ := su2CenterToZero_spec w₀
  have hmc₁ : -c₁ = star w₀ / s₁ := by simp [c₁, neg_div]
  have hto₁_eq : su2CenterToZero w₀ = su2Mobius a₁ (-c₁) := by
    ext w; change su2Mobius a₁ (star w₀ / s₁) w = su2Mobius a₁ (-c₁) w; rw [hmc₁]
  have hfrom₂_eq : su2CenterFromZero z₀ = su2Mobius (star a₂) (-c₂) := by
    ext ξ; change su2Mobius a₂ (-(star z₀) / s₂) ξ = su2Mobius (star a₂) (-c₂) ξ
    rw [show star a₂ = a₂ by simp [a₂], show -c₂ = -(star z₀) / s₂ by simp [c₂, neg_div]]
  have hd₁_to' : (-c₁) * w₀ + star a₁ ≠ 0 := by rwa [hmc₁]
  have hcont_to₁ : ContinuousAt (su2CenterToZero w₀) w₀ := by
    rw [hto₁_eq]; exact (hasDerivAt_su2Mobius a₁ (-c₁) w₀ hd₁_to').continuousAt
  have hev_in_B : ∀ᶠ w in 𝓝 w₀, su2CenterToZero w₀ w ∈ B :=
    hcont_to₁.tendsto (ht₁0.symm ▸ Metric.isOpen_ball.mem_nhds h0B)
  have hev_fid_at_to : ∀ᶠ w in 𝓝 w₀, f (su2CenterToZero w₀ w) = su2CenterToZero w₀ w :=
    hcont_to₁.tendsto (ht₁0.symm ▸ hf_id)
  refine ⟨a, c, hac_norm, ?_⟩
  filter_upwards [(isOpen_linear_ne_zero (-c₁) (star a₁)).mem_nhds hd₁_to',
    hev_in_B, hev_fid_at_to] with w hwp hwinB hfw
  set ζ : ℂ := su2CenterToZero w₀ w
  have hw_rec : su2CenterFromZero w₀ ζ = w := hinv₁ w (by rwa [← hmc₁])
  have hg₀_ζ : g₀ ζ = u * ζ := by
    calc g₀ ζ = (u * star u) * g₀ ζ := by rw [hmul_star_u, one_mul]
      _ = u * f ζ := by simp [f, mul_assoc]
      _ = u * ζ := by rw [hfw]
  have hden_hw : c₂ * h w + star a₂ ≠ 0 := by simpa [hw_rec] using (hε_sub ζ hwinB).2.2
  have hg₀_def : su2CenterToZero z₀ (h w) = u * ζ := by simpa [g₀, hw_rec] using hg₀_ζ
  have hhw_eq : h w = su2Mobius a c w := by
    have hrec₂ := hinv₂ (h w) hden_hw
    rw [hg₀_def] at hrec₂
    have hpole₃ : c₃ * w + star a₃ ≠ 0 := by
      change star v * (-c₁) * w + star (v * a₁) ≠ 0
      rw [star_mul, show star v * (-c₁) * w + star a₁ * star v =
        star v * ((-c₁) * w + star a₁) by ring]
      exact mul_ne_zero (star_ne_zero.mpr hv_ne) hwp
    rw [← hrec₂, hfrom₂_eq,
      show u * ζ = su2Mobius v 0 ζ by
        rw [su2Mobius_def, zero_mul, zero_add, star_zero, sub_zero, mul_div_right_comm,
          hv_div_star],
      show su2Mobius v 0 ζ = su2Mobius a₃ c₃ w by
        have hζ : ζ = su2Mobius a₁ (-c₁) w := by rw [← hto₁_eq]
        rw [hζ, su2Mobius_comp v 0 a₁ (-c₁) w hwp]; simp [a₃, c₃],
      su2Mobius_comp (star a₂) (-c₂) a₃ c₃ w hpole₃]
  have hpole_uζ : (-c₂) * (u * ζ) + star (star a₂) ≠ 0 := by
    have hto₂_eq : su2CenterToZero z₀ = su2Mobius a₂ c₂ := rfl
    rw [← hg₀_def, hto₂_eq]; exact (su2Mobius_inv_left hn₂ hden_hw).1
  have hpole_ac : c * w + star a ≠ 0 := by
    set D₁ : ℂ := (-c₁) * w + star a₁
    have hζ_D₁ : ζ * D₁ = a₁ * w + star c₁ := by
      rw [show ζ = (a₁ * w - star (-c₁)) / D₁ by rw [← su2Mobius_def, ← hto₁_eq],
        div_mul_cancel₀ _ hwp, star_neg, sub_neg_eq_add]
    have hu_v : star v * u = v := by
      rw [← hv_div_star, mul_div_cancel₀ _ (star_ne_zero.mpr hv_ne)]
    have hfac : c * w + star a = (star v * D₁) * ((-c₂) * (u * ζ) + star (star a₂)) := by
      calc c * w + star a
          = ((-c₂) * (v * a₁) + a₂ * (star v * (-c₁))) * w +
              (a₂ * (star a₁ * star v) - c₂ * (star c₁ * v)) := by
              dsimp only [a, c, a₃, c₃]; simp only [star_sub, star_mul, star_neg, star_star]; ring
        _ = (-c₂) * v * (a₁ * w + star c₁) + a₂ * star v * ((-c₁) * w + star a₁) := by ring
        _ = (-c₂) * v * (ζ * D₁) + a₂ * star v * D₁ := by rw [hζ_D₁]
        _ = (-c₂) * (star v * u) * (ζ * D₁) + a₂ * star v * D₁ := by rw [hu_v]
        _ = (star v * D₁) * ((-c₂) * (u * ζ) + star (star a₂)) := by rw [star_star]; ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hv_ne) hwp) hpole_uζ
  rw [hhw_eq, su2Mobius_def, mul_div_cancel₀ _ hpole_ac]

/-- **Local-to-global spherical conformal rigidity**: on any preconnected open domain `Ω ⊆ ℂ`,
a map `h : ℂ → ℂ` satisfies `IsSphericalIsometryOn h Ω` if and only if `h` agrees on `Ω` with a
normalized $\mathrm{SU}(2)$ Möbius transformation `su2Mobius a c` (`‖a‖ ^ 2 + ‖c‖ ^ 2 = 1`) whose
denominator `c * w + star a` is nowhere vanishing on `Ω`. -/
theorem isSphericalIsometryOn_iff_exists_su2Mobius {h : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) :
    IsSphericalIsometryOn h Ω ↔
      ∃ a c : ℂ, ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1 ∧
        ∀ w ∈ Ω, c * w + star a ≠ 0 ∧ h w = su2Mobius a c w := by
  constructor
  · intro hh
    rcases Ω.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact ⟨1, 0, by simp, fun _ hw ↦ False.elim hw⟩
    · obtain ⟨a, c, hac_norm, hrel_nhds⟩ := exists_local_su2_germ_of_sphericalIsometry hΩ hh hw₀
      have han_lhs : AnalyticOnNhd ℂ (fun w ↦ (c * w + star a) * h w) Ω := fun w hw ↦
        ((analyticAt_const.mul analyticAt_id).add analyticAt_const).mul
          (hh.1.analyticAt (hΩ.mem_nhds hw))
      have han_rhs : AnalyticOnNhd ℂ (fun w ↦ a * w - star c) Ω := fun _ _ ↦
        (analyticAt_const.mul analyticAt_id).sub analyticAt_const
      have heq_on : EqOn (fun w ↦ (c * w + star a) * h w) (fun w ↦ a * w - star c) Ω :=
        han_lhs.eqOn_of_preconnected_of_eventuallyEq han_rhs hconn hw₀ hrel_nhds
      refine ⟨a, c, hac_norm, fun w hw ↦ ?_⟩
      have hlin_w : (c * w + star a) * h w = a * w - star c := heq_on hw
      have hpole_w : c * w + star a ≠ 0 := by
        intro hp0
        have hnum0 : a * w - star c = 0 := by rw [← hlin_w, hp0, zero_mul]
        have hac_c : ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hac_norm
        have hw_zero : w = 0 := by
          calc w = ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ) * w := by rw [hac_c, one_mul]
            _ = (star a * a + star c * c) * w := by
                rw [star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq]; push_cast; rfl
            _ = star a * (a * w - star c) + star c * (c * w + star a) := by ring
            _ = 0 := by rw [hnum0, hp0, mul_zero, mul_zero, add_zero]
        rw [hw_zero, mul_zero, zero_add] at hp0
        rw [hw_zero, mul_zero, zero_sub, neg_eq_zero] at hnum0
        rw [star_eq_zero.mp hp0, star_eq_zero.mp hnum0, norm_zero, zero_pow two_ne_zero,
          add_zero] at hac_norm
        exact zero_ne_one hac_norm
      exact ⟨hpole_w, by rw [su2Mobius_def, eq_div_iff hpole_w, mul_comm, hlin_w]⟩
  · rintro ⟨a, c, hac, hΩ_ac⟩
    have hiso_ac : IsSphericalIsometryOn (su2Mobius a c) Ω :=
      isSphericalIsometryOn_su2Mobius (by linarith) (fun w hw ↦ (hΩ_ac w hw).1)
    refine ⟨hiso_ac.1.congr (fun w hw ↦ (hΩ_ac w hw).2), fun w hw ↦ ?_⟩
    have heq_nhds : h =ᶠ[𝓝 w] su2Mobius a c :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ.mem_nhds hw, fun z hz ↦ (hΩ_ac z hz).2⟩
    rw [heq_nhds.deriv_eq, (hΩ_ac w hw).2]
    exact hiso_ac.2 w hw

/-! ### 2. $\mathrm{SU}(2) \to \mathrm{SO}(3)$ spinor rotation matrix and equivariance -/

/-- The explicit $3 \times 3$ real spinor rotation matrix $R(a, c)$ associated to `(a, c) : ℂ × ℂ`:
- Row 0: `[(a ^ 2 - c ^ 2).re, (c ^ 2 - a ^ 2).im, 2 * (a * star c).re]`
- Row 1: `[(a ^ 2 + c ^ 2).im, (a ^ 2 + c ^ 2).re, 2 * (a * star c).im]`
- Row 2: `[-2 * (a * c).re, 2 * (a * c).im, ‖a‖ ^ 2 - ‖c‖ ^ 2]`. -/
def su2RotationMatrix (a c : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (a ^ 2 - c ^ 2).re
    | 0, 1 => (c ^ 2 - a ^ 2).im
    | 0, 2 => 2 * (a * star c).re
    | 1, 0 => (a ^ 2 + c ^ 2).im
    | 1, 1 => (a ^ 2 + c ^ 2).re
    | 1, 2 => 2 * (a * star c).im
    | 2, 0 => -2 * (a * c).re
    | 2, 1 => 2 * (a * c).im
    | 2, 2 => ‖a‖ ^ 2 - ‖c‖ ^ 2

/-- Definitional entrywise unfolding of `su2RotationMatrix`. -/
theorem su2RotationMatrix_def (a c : ℂ) (i j : Fin 3) :
    su2RotationMatrix a c i j =
      match i, j with
      | 0, 0 => (a ^ 2 - c ^ 2).re
      | 0, 1 => (c ^ 2 - a ^ 2).im
      | 0, 2 => 2 * (a * star c).re
      | 1, 0 => (a ^ 2 + c ^ 2).im
      | 1, 1 => (a ^ 2 + c ^ 2).re
      | 1, 2 => 2 * (a * star c).im
      | 2, 0 => -2 * (a * c).re
      | 2, 1 => 2 * (a * c).im
      | 2, 2 => ‖a‖ ^ 2 - ‖c‖ ^ 2 := rfl

@[simp, grind =]
theorem su2RotationMatrix_one_zero : su2RotationMatrix 1 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2RotationMatrix_def]

@[simp, grind =]
theorem su2RotationMatrix_neg (a c : ℂ) :
    su2RotationMatrix (-a) (-c) = su2RotationMatrix a c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2RotationMatrix_def]

/-- Column-orthogonality scaling identity:
`(su2RotationMatrix a c)ᵀ * su2RotationMatrix a c = (‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 2 • 1`. -/
theorem su2RotationMatrix_transpose_mul_self (a c : ℂ) :
    (su2RotationMatrix a c).transpose * su2RotationMatrix a c =
      ((‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        su2RotationMatrix_def, Fin.sum_univ_three]
      rw [norm_sq_eq_re_im a, norm_sq_eq_re_im c]
      simp [sq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Row-orthogonality scaling identity:
`su2RotationMatrix a c * (su2RotationMatrix a c)ᵀ = (‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 2 • 1`. -/
theorem su2RotationMatrix_mul_transpose_self (a c : ℂ) :
    su2RotationMatrix a c * (su2RotationMatrix a c).transpose =
      ((‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
        su2RotationMatrix_def, Fin.sum_univ_three]
      rw [norm_sq_eq_re_im a, norm_sq_eq_re_im c]
      simp [sq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Exact determinant formula: `det (su2RotationMatrix a c) = (‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 3`. -/
theorem su2RotationMatrix_det (a c : ℂ) :
    (su2RotationMatrix a c).det = (‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 3 := by
  simp only [Matrix.det_fin_three, su2RotationMatrix_def, Fin.isValue]
  rw [norm_sq_eq_re_im a, norm_sq_eq_re_im c]
  simp [sq, pow_three, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- When `‖a‖ ^ 2 + ‖c‖ ^ 2 = 1`, `su2RotationMatrix a c` belongs to $\mathrm{SO}(3)$
(`Matrix.specialOrthogonalGroup (Fin 3) ℝ`). -/
theorem su2RotationMatrix_mem_specialOrthogonalGroup {a c : ℂ}
    (hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1) :
    su2RotationMatrix a c ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
    su2RotationMatrix_mul_transpose_self, su2RotationMatrix_det, hac, one_pow, one_pow, one_smul]
  exact ⟨rfl, rfl⟩

/-- **Stereographic equivariance**: for the inverse stereographic projection
`s(w) = (2 Re w / (1 + ‖w‖ ^ 2), 2 Im w / (1 + ‖w‖ ^ 2), (‖w‖ ^ 2 - 1) / (1 + ‖w‖ ^ 2))`,
any normalized pair `(a, c)` (`‖a‖ ^ 2 + ‖c‖ ^ 2 = 1`) satisfies
`su2RotationMatrix a c *ᵥ s w = s (su2Mobius a c w)` away from the pole `c * w + star a = 0`. -/
theorem su2RotationMatrix_mulVec_stereo {a c w : ℂ}
    (hac : ‖a‖ ^ 2 + ‖c‖ ^ 2 = 1) (hw : c * w + star a ≠ 0) :
    let s : ℂ → Fin 3 → ℝ := fun z ↦
      ![(2 * z.re) / (1 + ‖z‖ ^ 2), (2 * z.im) / (1 + ‖z‖ ^ 2),
        (‖z‖ ^ 2 - 1) / (1 + ‖z‖ ^ 2)]
    su2RotationMatrix a c *ᵥ s w = s (su2Mobius a c w) := by
  intro s
  set N : ℂ := a * w - star c
  set D : ℂ := c * w + star a
  have hD2_ne : ‖D‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have h1w_ne : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
  have h1m_eq : 1 + ‖su2Mobius a c w‖ ^ 2 = (1 + ‖w‖ ^ 2) / ‖D‖ ^ 2 := by
    simpa [D, hac, one_mul] using one_add_norm_su2Mobius_sq a c w hw
  have hre_div : (su2Mobius a c w).re = (N * star D).re / ‖D‖ ^ 2 := by
    change (N / D).re = _
    simp only [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      Complex.normSq_eq_norm_sq, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have him_div : (su2Mobius a c w).im = (N * star D).im / ‖D‖ ^ 2 := by
    change (N / D).im = _
    simp only [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_eq_norm_sq, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hnorm_div : ‖su2Mobius a c w‖ ^ 2 = ‖N‖ ^ 2 / ‖D‖ ^ 2 := by
    change ‖N / D‖ ^ 2 = _; rw [norm_div, div_pow]
  have hs_re_im : a.re ^ 2 + a.im ^ 2 + (c.re ^ 2 + c.im ^ 2) = 1 := by
    rwa [norm_sq_eq_re_im a, norm_sq_eq_re_im c] at hac
  ext i; fin_cases i
  · change (su2RotationMatrix a c *ᵥ s w) 0 = s (su2Mobius a c w) 0
    simp only [Matrix.mulVec, dotProduct, su2RotationMatrix_def, s, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hre_div, h1m_eq]; field_simp [hD2_ne, h1w_ne]; rw [norm_sq_eq_re_im w]
    simp [N, D, sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  · change (su2RotationMatrix a c *ᵥ s w) 1 = s (su2Mobius a c w) 1
    simp only [Matrix.mulVec, dotProduct, su2RotationMatrix_def, s, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [him_div, h1m_eq]; field_simp [hD2_ne, h1w_ne]; rw [norm_sq_eq_re_im w]
    simp [N, D, sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  · change (su2RotationMatrix a c *ᵥ s w) 2 = s (su2Mobius a c w) 2
    simp only [Matrix.mulVec, dotProduct, su2RotationMatrix_def, s, Fin.sum_univ_three,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h1m_eq, hnorm_div]; field_simp [hD2_ne, h1w_ne]
    rw [norm_sq_eq_re_im w, norm_sq_eq_re_im N, norm_sq_eq_re_im D,
      norm_sq_eq_re_im a, norm_sq_eq_re_im c]
    simp [N, D, sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; linarith

/-- **Weierstrass quadratic spinor equivariance**: for the isotropic complex vector
`ψ(w) = (1/2 * (1 - w ^ 2), (I/2) * (1 + w ^ 2), w)` and **arbitrary** `a c w : ℂ` with
`c * w + star a ≠ 0`,
`(c * w + star a) ^ 2 * ψ (su2Mobius a c w) i = ∑ j, su2RotationMatrix a c i j * ψ w j`. -/
theorem su2RotationMatrix_weierstrassQuad (a c w : ℂ) (hw : c * w + star a ≠ 0) :
    let ψ : ℂ → Fin 3 → ℂ :=
      fun z ↦ ![(1 / 2 : ℂ) * (1 - z ^ 2), (Complex.I / 2) * (1 + z ^ 2), z]
    ∀ i : Fin 3,
      (c * w + star a) ^ 2 * ψ (su2Mobius a c w) i =
        ∑ j : Fin 3, (su2RotationMatrix a c i j : ℂ) * ψ w j := by
  intro ψ i
  have h0 : (c * w + star a) ^ 2 * ((1 / 2 : ℂ) * (1 - su2Mobius a c w ^ 2)) =
      (1 / 2 : ℂ) * ((c * w + star a) ^ 2 - (a * w - star c) ^ 2) := by
    rw [su2Mobius_def]; field_simp [hw]
  have h1 : (c * w + star a) ^ 2 * ((Complex.I / 2) * (1 + su2Mobius a c w ^ 2)) =
      (Complex.I / 2) * ((c * w + star a) ^ 2 + (a * w - star c) ^ 2) := by
    rw [su2Mobius_def]; field_simp [hw]
  have h2 : (c * w + star a) ^ 2 * su2Mobius a c w = (c * w + star a) * (a * w - star c) := by
    rw [su2Mobius_def]; field_simp [hw]
  fin_cases i
  · change (c * w + star a) ^ 2 * ((1 / 2 : ℂ) * (1 - su2Mobius a c w ^ 2)) = _
    rw [h0, Fin.sum_univ_three]
    simp only [su2RotationMatrix_def, ψ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    apply Complex.ext <;>
      · simp [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
  · change (c * w + star a) ^ 2 * ((Complex.I / 2) * (1 + su2Mobius a c w ^ 2)) = _
    rw [h1, Fin.sum_univ_three]
    simp only [su2RotationMatrix_def, ψ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    apply Complex.ext <;>
      · simp [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
  · change (c * w + star a) ^ 2 * su2Mobius a c w = _
    rw [h2, Fin.sum_univ_three]
    simp only [su2RotationMatrix_def, ψ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [norm_sq_eq_re_im a, norm_sq_eq_re_im c]
    apply Complex.ext <;>
      · simp [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.conj_re, Complex.conj_im]; ring

/-! ### 3. Benchmark positive and negative witnesses -/

/-- **Positive witness (Cayley spherical rotation)**: `su2Mobius 1 (-1)` (`w ↦ (w + 1) / (-w + 1)`)
is a spherical conformal isometry on the punctured plane `{1}ᶜ`. -/
theorem isSphericalIsometryOn_cayley :
    IsSphericalIsometryOn (su2Mobius 1 (-1)) ({1}ᶜ : Set ℂ) := by
  refine isSphericalIsometryOn_su2Mobius (by norm_num) (fun w hw hpole ↦ ?_)
  rw [Set.mem_compl_singleton_iff] at hw
  simp only [neg_one_mul, star_one] at hpole
  exact hw (neg_add_eq_zero.mp hpole)

/-- **Negative witness (Euclidean dilation)**: `w ↦ 2 * w` is holomorphic on `ℂ` with nonvanishing
derivative, yet fails `IsSphericalIsometryOn` on `Set.univ` (already at `w = 0`). -/
theorem not_isSphericalIsometryOn_mul_two :
    ¬IsSphericalIsometryOn (fun w : ℂ ↦ (2 : ℂ) * w) Set.univ := by
  intro hiso
  have h0 := hiso.2 0 (Set.mem_univ 0)
  have hd : deriv (fun w : ℂ ↦ (2 : ℂ) * w) 0 = 2 := by
    have h : HasDerivAt (fun w : ℂ ↦ (2 : ℂ) * w) ((2 : ℂ) * 1) 0 :=
      (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
    rw [h.deriv, mul_one]
  rw [hd] at h0; norm_num at h0

/-- **Negative witness (complex squaring)**: `w ↦ w ^ 2` fails `IsSphericalIsometryOn` on
`Set.univ` (its derivative vanishes at `w = 0`, violating conformal metric preservation). -/
theorem not_isSphericalIsometryOn_sq :
    ¬IsSphericalIsometryOn (fun w : ℂ ↦ w ^ 2) Set.univ := by
  intro hiso
  have h0 := hiso.deriv_ne_zero (Set.mem_univ (0 : ℂ))
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ 2) ((2 : ℂ) * (0 : ℂ) ^ (2 - 1)) 0 :=
    hasDerivAt_pow 2 (0 : ℂ)
  exact h0 (by rw [hpow.deriv]; norm_num)

end WeierstrassMinimalSurface
end
