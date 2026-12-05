module

public import PaperLib.Analysis.StokesOseenExterior.ExteriorHardy.LerayCutoff

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Biharmonic Dipole Classification and Stokes' Logarithmic Dipole

This module establishes the Euler–Cauchy radial dipole classification and Stokes' explicit
planar logarithmic dipole mode:

1. **Euler–Cauchy radial dipole operator (`radialDipoleOp`)**: exact factorization, kernel
   classification (`radialDipoleOp_eq_zero_iff`), fourth-order biharmonic classification
   (`biharmonic_radialDipoleOp_eq_zero_iff`), uniqueness of the $(r^3, r \log r, r, r^{-1})$
   basis expansion (`radialDipole_basis_unique`), and sublogarithmic $o(r \log r)$ no-slip
   vanishing (`eq_zero_of_biharmonic_radialDipoleOp_sublogarithmic`).
2. **Stokes' planar logarithmic dipole mode**: radial profile `stokesParadoxDipoleProfile`,
   velocity `stokesParadoxDipoleVel`, and pressure `stokesParadoxDipolePress`; exact span of the
   $o(r^3)$ no-slip biharmonic dipole subspace (`eq_mul_stokesParadoxDipoleProfile_of_subcubic`);
   smooth homogeneous classical Stokes PDE satisfaction on $\mathbb{R}^2 \setminus \{0\}$ with
   vanishing on $\|x\| = a$ (`stokesParadoxDipole_isHomogeneousStokes`) and classical
   divergence-free bridge (`isClassicalDivergenceFreeOn_stokesParadoxDipoleVel`); and logarithmic
   far-field blowup as $\|x\| \to +\infty$ (`tendsto_norm_stokesParadoxDipoleVel_cocompact`).

## Main declarations

* `PDE.radialDipoleOp`, `PDE.radialDipoleOp_def`, `PDE.radialDipoleOp_zero`,
  `PDE.radialDipoleOp_eq_zero_iff`, `PDE.biharmonic_radialDipoleOp_eq_zero_iff`,
  `PDE.radialDipole_basis_unique`, `PDE.eq_zero_of_biharmonic_radialDipoleOp_sublogarithmic`:
  Euler–Cauchy dipole operator kernel, fourth-order biharmonic classification, coefficient
  uniqueness, and sublogarithmic no-slip vanishing.
* `PDE.stokesParadoxDipoleProfile`, `PDE.stokesParadoxDipoleProfile_def`,
  `PDE.stokesParadoxDipoleProfile_self`, `PDE.stokesParadoxDipoleVel`,
  `PDE.stokesParadoxDipoleVel_def`, `PDE.stokesParadoxDipolePress`,
  `PDE.stokesParadoxDipolePress_def`, `PDE.stokesParadoxDipolePress_zero_right`,
  `PDE.stokesParadoxDipolePress_zero_visc`, `PDE.eq_mul_stokesParadoxDipoleProfile_of_subcubic`,
  `PDE.stokesParadoxDipole_isHomogeneousStokes`,
  `PDE.isClassicalDivergenceFreeOn_stokesParadoxDipoleVel`,
  `PDE.tendsto_norm_stokesParadoxDipoleVel_cocompact`: Stokes' planar logarithmic dipole mode,
  $o(r^3)$ no-slip span characterization, homogeneous Stokes PDE satisfaction on
  $\mathbb{R}^2 \setminus \{0\}$, classical divergence-free bridge, and far-field blowup.
-/

public section

noncomputable section

namespace PDE

open Filter InnerProductSpace Laplacian Set TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Biharmonic dipole classification and Stokes' logarithmic dipole -/

/-- The Euler–Cauchy radial dipole differential operator
$(L_1 g)(r) = g''(r) + r^{-1} g'(r) - r^{-2} g(r)$. -/
def radialDipoleOp (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv g) r + r⁻¹ * deriv g r - (r ^ 2)⁻¹ * g r

/-- Definitional unfolding of the Euler–Cauchy radial dipole operator `radialDipoleOp`. -/
theorem radialDipoleOp_def (g : ℝ → ℝ) (r : ℝ) :
    radialDipoleOp g r = deriv (deriv g) r + r⁻¹ * deriv g r - (r ^ 2)⁻¹ * g r := by rfl

/-- The radial dipole operator annihilates the zero function. -/
@[simp, grind =] theorem radialDipoleOp_zero (r : ℝ) : radialDipoleOp 0 r = 0 := by
  simp [radialDipoleOp_def]

private lemma factor_radialDipoleOp {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ s ^ 3 * deriv (fun t ↦ t⁻¹ * g t) s) (r ^ 2 * radialDipoleOp g r) r := by
  have hg_nhds : ContDiffAt ℝ 2 g r := hg.contDiffAt (Ioi_mem_nhds hr)
  have hgd : DifferentiableAt ℝ g r := hg_nhds.differentiableAt (by norm_num)
  have hg'd : DifferentiableAt ℝ (deriv g) r :=
    ((hg.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffAt
      (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
  have h1_ev : deriv (fun t ↦ t⁻¹ * g t) =ᶠ[𝓝 r] fun s ↦ -(s ^ 2)⁻¹ * g s + s⁻¹ * deriv g s := by
    filter_upwards [Ioi_mem_nhds hr, hg_nhds.eventually (by simp)] with s hs hgs
    exact ((hasDerivAt_inv hs.ne').fun_mul (hgs.differentiableAt (by norm_num)).hasDerivAt).deriv
  have hd_inner : HasDerivAt (fun s ↦ -(s ^ 2)⁻¹ * g s + s⁻¹ * deriv g s)
      (2 * (r ^ 3)⁻¹ * g r - 2 * (r ^ 2)⁻¹ * deriv g r + r⁻¹ * deriv (deriv g) r) r := by
    have h_inv2 : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)⁻¹) (2 * (r ^ 3)⁻¹) r := by
      refine (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).neg).congr_deriv ?_
      norm_num; field_simp [hr.ne']
    exact ((h_inv2.fun_mul hgd.hasDerivAt).add
      ((hasDerivAt_inv hr.ne').fun_mul hg'd.hasDerivAt)).congr_deriv (by ring)
  refine ((hasDerivAt_pow 3 r).fun_mul (hd_inner.congr_of_eventuallyEq h1_ev)).congr_deriv ?_
  rw [h1_ev.eq_of_nhds]; simp only [radialDipoleOp]; field_simp [hr.ne']; ring

/-- **Kernel of the radial dipole operator $L_1$.** For $g \in C^2((0, \infty); \mathbb{R})$,
$(L_1 g)(r) = 0$ for all $r > 0$ if and only if $g(r) = C r + D / r$ on $(0, \infty)$. -/
theorem radialDipoleOp_eq_zero_iff {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioi 0)) :
    (∀ r > 0, radialDipoleOp g r = 0) ↔ ∃ C D : ℝ, ∀ r > 0, g r = C * r + D / r := by
  constructor
  · intro h0
    let H : ℝ → ℝ := fun s ↦ s ^ 3 * deriv (fun t ↦ t⁻¹ * g t) s
    have hH_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt H 0 r := fun r hr ↦ by
      have hf := factor_radialDipoleOp hg hr
      rwa [h0 r hr, mul_zero] at hf
    obtain ⟨c₁, hc₁⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hH_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hH_deriv r hr).deriv)
    let K : ℝ → ℝ := fun r ↦ r⁻¹ * g r + (c₁ / 2) * (r ^ 2)⁻¹
    have hK_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt K 0 r := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hgd : DifferentiableAt ℝ g r :=
        (hg.contDiffAt (Ioi_mem_nhds hr0)).differentiableAt (by norm_num)
      have hd1 : HasDerivAt (fun t ↦ t⁻¹ * g t) (c₁ * (r ^ 3)⁻¹) r := by
        refine ((hasDerivAt_inv hr0.ne').fun_mul
          hgd.hasDerivAt).differentiableAt.hasDerivAt.congr_deriv ?_
        have hHr := hc₁ r hr; dsimp only [H] at hHr
        calc deriv (fun t ↦ t⁻¹ * g t) r
            = r ^ 3 * deriv (fun t ↦ t⁻¹ * g t) r * (r ^ 3)⁻¹ := by field_simp [hr0.ne']
          _ = c₁ * (r ^ 3)⁻¹ := by rw [hHr]
      have hd2 : HasDerivAt (fun t : ℝ ↦ (c₁ / 2) * (t ^ 2)⁻¹) (-(c₁ * (r ^ 3)⁻¹)) r :=
        (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr0.ne')).const_mul (c₁ / 2)).congr_deriv
          (by norm_num; field_simp [hr0.ne'])
      exact (hd1.add hd2).congr_deriv (by ring)
    obtain ⟨C, hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun r hr ↦ (hK_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ (hK_deriv r hr).deriv)
    refine ⟨C, -(c₁ / 2), fun r hr ↦ ?_⟩
    have hKr := hC r hr; dsimp only [K] at hKr
    have hval : r⁻¹ * g r = C - (c₁ / 2) * (r ^ 2)⁻¹ := by linarith
    calc g r = r * (r⁻¹ * g r) := by field_simp [hr.ne']
      _ = r * (C - (c₁ / 2) * (r ^ 2)⁻¹) := by rw [hval]
      _ = C * r + -(c₁ / 2) / r := by field_simp [hr.ne']; ring
  · rintro ⟨C, D, hCD⟩ r hr
    have hev : g =ᶠ[𝓝 r] fun s ↦ C * s + D * s⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; rw [hCD s hs, div_eq_mul_inv]
    have hd1 : ∀ᶠ s in 𝓝 r, HasDerivAt (fun t ↦ C * t + D * t⁻¹) (C - D * (s ^ 2)⁻¹) s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact (((hasDerivAt_id' s).const_mul C).add
        ((hasDerivAt_inv hs.ne').const_mul D)).congr_deriv (by ring)
    have hg'_ev : deriv g =ᶠ[𝓝 r] fun s ↦ C - D * (s ^ 2)⁻¹ := by
      filter_upwards [hev.deriv, hd1] with s hs1 hs2; rw [hs1, hs2.deriv]
    have hd2 : HasDerivAt (fun s ↦ C - D * (s ^ 2)⁻¹) (2 * D * (r ^ 3)⁻¹) r := by
      refine ((hasDerivAt_const r C).sub
        (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul D)).congr_deriv ?_
      norm_num; field_simp [hr.ne']
    rw [radialDipoleOp_def, hg'_ev.deriv_eq, hd2.deriv, hg'_ev.eq_of_nhds, hCD r hr]
    field_simp [hr.ne']; ring

private lemma hasDerivAt_radialDipole_basis (A B C D : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t ↦ A * t ^ 3 + B * t * Real.log t + C * t + D / t)
      (3 * A * s ^ 2 + B * Real.log s + (B + C) - D * (s ^ 2)⁻¹) s := by
  rw [show (fun t : ℝ ↦ A * t ^ 3 + B * t * Real.log t + C * t + D / t) =
    fun t ↦ A * t ^ 3 + B * t * Real.log t + C * t + D * t⁻¹ by funext t; simp [div_eq_mul_inv]]
  refine (((((hasDerivAt_pow 3 s).const_mul A).fun_add
    (((hasDerivAt_id' s).const_mul B).fun_mul (Real.hasDerivAt_log hs.ne'))).fun_add
    ((hasDerivAt_id' s).const_mul C)).fun_add ((hasDerivAt_inv hs.ne').const_mul D)).congr_deriv ?_
  field_simp [hs.ne']; ring

private lemma radialDipoleOp_basis_eval (A B C D : ℝ) {r : ℝ} (hr : 0 < r) :
    radialDipoleOp (fun s ↦ A * s ^ 3 + B * s * Real.log s + C * s + D / s) r =
      8 * A * r + 2 * B / r := by
  have hfp' : deriv (fun s ↦ A * s ^ 3 + B * s * Real.log s + C * s + D / s) =ᶠ[𝓝 r]
      fun s ↦ 3 * A * s ^ 2 + B * Real.log s + (B + C) - D * (s ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
      using (hasDerivAt_radialDipole_basis A B C D hs).deriv
  have hd2 : HasDerivAt (fun s ↦ 3 * A * s ^ 2 + B * Real.log s + (B + C) - D * (s ^ 2)⁻¹)
      (6 * A * r + B * r⁻¹ + 2 * D * (r ^ 3)⁻¹) r :=
    (((((hasDerivAt_pow 2 r).const_mul (3 * A)).fun_add
      ((Real.hasDerivAt_log hr.ne').const_mul B)).fun_add (hasDerivAt_const r (B + C))).fun_sub
      (((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr.ne')).const_mul D)).congr_deriv
      (by norm_num; field_simp [hr.ne']; ring)
  rw [radialDipoleOp_def, hfp'.deriv_eq, hd2.deriv, hfp'.eq_of_nhds]
  field_simp [hr.ne']; ring

/-- **Euler–Cauchy dipole biharmonic classification.** A function $f : \mathbb{R} \to \mathbb{R}$
belongs to $C^4((0, \infty); \mathbb{R})$ and satisfies $L_1(L_1 f)(r) = 0$ for all $r > 0$ if
and only if $f(r) = A r^3 + B r \log r + C r + D / r$ on $(0, \infty)$ for constants
$A, B, C, D \in \mathbb{R}$. -/
theorem biharmonic_radialDipoleOp_eq_zero_iff {f : ℝ → ℝ} :
    (ContDiffOn ℝ 4 f (Ioi 0) ∧ ∀ r > 0, radialDipoleOp (radialDipoleOp f) r = 0) ↔
      ∃ A B C D : ℝ, ∀ r > 0, f r = A * r ^ 3 + B * r * Real.log r + C * r + D / r := by
  have hlog_cd : ∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n Real.log (Ioi 0) := fun {n} r (hr : 0 < r) ↦
    (Real.contDiffAt_log.mpr hr.ne').contDiffWithinAt
  constructor
  · rintro ⟨hf4, hbih⟩
    have hf' : ContDiffOn ℝ 3 (deriv f) (Ioi 0) :=
      hf4.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hLf_cd : ContDiffOn ℝ 2 (radialDipoleOp f) (Ioi 0) :=
      ((hf'.deriv_of_isOpen isOpen_Ioi (by norm_num)).add
        ((contDiffOn_id.inv fun _ (hr : (0 : ℝ) < _) ↦ hr.ne').mul (hf'.of_le (by norm_num)))).sub
        (((contDiffOn_id.pow 2).inv fun _ (hr : (0 : ℝ) < _) ↦ pow_ne_zero 2 hr.ne').mul
          (hf4.of_le (by norm_num)))
    obtain ⟨c₁, c₂, hc⟩ := (radialDipoleOp_eq_zero_iff hLf_cd).mp hbih
    let A := c₁ / 8; let B := c₂ / 2
    let fp : ℝ → ℝ := fun s ↦ A * s ^ 3 + B * s * Real.log s
    have hfp_cd : ContDiffOn ℝ 2 fp (Ioi 0) :=
      (contDiffOn_const.mul (contDiffOn_id.pow 3)).add
        ((contDiffOn_const.mul contDiffOn_id).mul hlog_cd)
    have hdiff_ker : ∀ r > 0, radialDipoleOp (fun s ↦ f s - fp s) r = 0 := by
      intro r hr
      have hf_nhds : ContDiffAt ℝ 2 f r := (hf4.of_le (by norm_num)).contDiffAt (Ioi_mem_nhds hr)
      have hfp_nhds : ContDiffAt ℝ 2 fp r := hfp_cd.contDiffAt (Ioi_mem_nhds hr)
      have hd1_ev : deriv (fun s ↦ f s - fp s) =ᶠ[𝓝 r] fun s ↦ deriv f s - deriv fp s := by
        filter_upwards [hf_nhds.eventually (by simp), hfp_nhds.eventually (by simp)] with s hfs hfps
        exact ((hfs.differentiableAt (by norm_num)).hasDerivAt.fun_sub
          (hfps.differentiableAt (by norm_num)).hasDerivAt).deriv
      have hf'd : DifferentiableAt ℝ (deriv f) r :=
        (hf'.contDiffAt (Ioi_mem_nhds hr)).differentiableAt (by norm_num)
      have hfp'd : DifferentiableAt ℝ (deriv fp) r :=
        ((hfp_cd.deriv_of_isOpen isOpen_Ioi (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).contDiffAt
          (Ioi_mem_nhds hr)).differentiableAt one_ne_zero
      have hd2_eq : deriv (deriv (fun s ↦ f s - fp s)) r =
          deriv (deriv f) r - deriv (deriv fp) r := by
        rw [hd1_ev.deriv_eq, (hf'd.hasDerivAt.fun_sub hfp'd.hasDerivAt).deriv]
      have hLfp : radialDipoleOp fp r = c₁ * r + c₂ / r := by
        have h0 := radialDipoleOp_basis_eval A B 0 0 hr
        simp only [zero_mul, zero_div, add_zero] at h0
        rw [h0]; simp only [A, B]; ring
      rw [radialDipoleOp_def, hd2_eq, hd1_ev.eq_of_nhds]
      have hLf := hc r hr
      dsimp only [radialDipoleOp] at hLf hLfp; linarith
    obtain ⟨C, D, hCD⟩ :=
      (radialDipoleOp_eq_zero_iff ((hf4.of_le (by norm_num)).sub hfp_cd)).mp hdiff_ker
    refine ⟨A, B, C, D, fun r hr ↦ ?_⟩
    have := hCD r hr; dsimp only [fp] at this; linarith
  · rintro ⟨A, B, C, D, hABCD⟩
    let g : ℝ → ℝ := fun s ↦ A * s ^ 3 + B * s * Real.log s + C * s + D / s
    have hg_cd : ContDiffOn ℝ 4 g (Ioi 0) :=
      (((contDiffOn_const.mul (contDiffOn_id.pow 3)).add
        ((contDiffOn_const.mul contDiffOn_id).mul hlog_cd)).add
        (contDiffOn_const.mul contDiffOn_id)).add
        (contDiffOn_const.div contDiffOn_id fun r (hr : 0 < r) ↦ hr.ne')
    refine ⟨hg_cd.congr fun r hr ↦ hABCD r hr, fun r hr ↦ ?_⟩
    have hev_Lf : radialDipoleOp f =ᶠ[𝓝 r] fun s ↦ 8 * A * s + (2 * B) / s := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      have hs_eq : f =ᶠ[𝓝 s] g := by
        filter_upwards [Ioi_mem_nhds hs] with t ht using hABCD t ht
      rw [radialDipoleOp_def, hs_eq.eq_of_nhds, hs_eq.deriv.eq_of_nhds, hs_eq.deriv.deriv_eq,
        ← radialDipoleOp_def, radialDipoleOp_basis_eval A B C D hs, mul_div_assoc]
    have h_ker : radialDipoleOp (fun s ↦ 8 * A * s + (2 * B) / s) r = 0 := by
      have hcd2 : ContDiffOn ℝ 2 (fun s : ℝ ↦ 8 * A * s + (2 * B) / s) (Ioi 0) :=
        (contDiffOn_const.mul contDiffOn_id).add
          (contDiffOn_const.div contDiffOn_id fun s (hs : 0 < s) ↦ hs.ne')
      exact (radialDipoleOp_eq_zero_iff hcd2).mpr ⟨8 * A, 2 * B, fun _ _ ↦ rfl⟩ r hr
    rw [radialDipoleOp_def, hev_Lf.eq_of_nhds, hev_Lf.deriv.eq_of_nhds, hev_Lf.deriv.deriv_eq]
    exact h_ker

private lemma eq_zero_lead_of_subcubic {f : ℝ → ℝ} {A B C D : ℝ}
    (hf : ∀ r > 0, f r = A * r ^ 3 + B * r * Real.log r + C * r + D / r)
    (hsub : Tendsto (fun r ↦ f r / r ^ 3) atTop (𝓝 0)) : A = 0 := by
  have hlog_sq : Tendsto (fun r : ℝ ↦ Real.log r / r ^ 2) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_two).tendsto_div_nhds_zero.congr fun r ↦ by rw [Real.rpow_two]
  have ht : Tendsto (fun r : ℝ ↦ A + B * (Real.log r / r ^ 2) + C * (r ^ 2)⁻¹ + D * (r ^ 4)⁻¹)
      atTop (𝓝 (A + B * 0 + C * 0 + D * 0)) :=
    ((tendsto_const_nhds.add (hlog_sq.const_mul B)).add
      ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul C)).add
      ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 4 ≠ 0))).const_mul D)
  have h0 : Tendsto (fun r : ℝ ↦ A + B * (Real.log r / r ^ 2) + C * (r ^ 2)⁻¹ + D * (r ^ 4)⁻¹)
      atTop (𝓝 0) := hsub.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [hf r hr]; field_simp [hr.ne'])
  simpa using tendsto_nhds_unique ht h0

private lemma eq_zero_log_of_sublogarithmic {f : ℝ → ℝ} {B C D : ℝ}
    (hf : ∀ r > 0, f r = 0 * r ^ 3 + B * r * Real.log r + C * r + D / r)
    (hsub : Tendsto (fun r ↦ f r / (r * Real.log r)) atTop (𝓝 0)) : B = 0 := by
  have hinv_log : Tendsto (fun r : ℝ ↦ (Real.log r)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have ht : Tendsto (fun r : ℝ ↦ B + C * (Real.log r)⁻¹ + D * ((r ^ 2)⁻¹ * (Real.log r)⁻¹))
      atTop (𝓝 (B + C * 0 + D * (0 * 0))) :=
    (tendsto_const_nhds.add (hinv_log.const_mul C)).add
      (((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).mul
        hinv_log).const_mul D)
  have h0 : Tendsto (fun r : ℝ ↦ B + C * (Real.log r)⁻¹ + D * ((r ^ 2)⁻¹ * (Real.log r)⁻¹))
      atTop (𝓝 0) := hsub.congr' (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
    have hr : 0 < r := zero_lt_one.trans hr1
    have hlog : 0 < Real.log r := Real.log_pos hr1
    rw [hf r hr, zero_mul, zero_add]; field_simp [hr.ne', hlog.ne'])
  simpa using tendsto_nhds_unique ht h0

/-- **Uniqueness of the Euler–Cauchy dipole biharmonic basis expansion.** -/
theorem radialDipole_basis_unique {A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : ℝ}
    (h : ∀ r > 0, A₁ * r ^ 3 + B₁ * r * Real.log r + C₁ * r + D₁ / r =
      A₂ * r ^ 3 + B₂ * r * Real.log r + C₂ * r + D₂ / r) :
    A₁ = A₂ ∧ B₁ = B₂ ∧ C₁ = C₂ ∧ D₁ = D₂ := by
  let a := A₁ - A₂; let b := B₁ - B₂; let c := C₁ - C₂; let d := D₁ - D₂
  have hzero : ∀ r > 0, (0 : ℝ) = a * r ^ 3 + b * r * Real.log r + c * r + d / r := fun r hr ↦ by
    have hsub : (A₁ * r ^ 3 + B₁ * r * Real.log r + C₁ * r + D₁ / r) -
        (A₂ * r ^ 3 + B₂ * r * Real.log r + C₂ * r + D₂ / r) = 0 := sub_eq_zero.mpr (h r hr)
    dsimp only [a, b, c, d]; linear_combination -hsub
  have ha0 : a = 0 := eq_zero_lead_of_subcubic (f := fun _ ↦ 0) hzero (by simp)
  have hb0 : b = 0 := eq_zero_log_of_sublogarithmic (f := fun _ ↦ 0)
    (fun r hr ↦ by simpa [ha0] using hzero r hr) (by simp)
  have h1 := hzero 1 zero_lt_one; have h2 := hzero 2 zero_lt_two
  rw [ha0, hb0] at h1 h2; norm_num at h1 h2
  exact ⟨sub_eq_zero.mp ha0, sub_eq_zero.mp hb0, by linarith, by linarith⟩

/-- **Sublogarithmic no-slip vanishing on the dipole mode.** Every $f \in C^4((0, \infty))$
solving $L_1(L_1 f) = 0$ on $(0, \infty)$ with $f(a) = 0$, $f'(a) = 0$ ($a > 0$), and
$f(r) / (r \log r) \to 0$ as $r \to +\infty$ vanishes identically on $(0, \infty)$. -/
theorem eq_zero_of_biharmonic_radialDipoleOp_sublogarithmic
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 4 f (Ioi 0))
    (hbih : ∀ r > 0, radialDipoleOp (radialDipoleOp f) r = 0)
    (hfa : f a = 0) (hdfa : deriv f a = 0)
    (hsub : Tendsto (fun r ↦ f r / (r * Real.log r)) atTop (𝓝 0)) :
    ∀ r > 0, f r = 0 := by
  obtain ⟨A, B, C, D, hABCD⟩ := biharmonic_radialDipoleOp_eq_zero_iff.mp ⟨hf, hbih⟩
  have hdiv_r3 : Tendsto (fun r : ℝ ↦ f r / r ^ 3) atTop (𝓝 0) := by
    have hlog_sq : Tendsto (fun r : ℝ ↦ Real.log r / r ^ 2) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop zero_lt_two).tendsto_div_nhds_zero.congr
        fun r ↦ by rw [Real.rpow_two]
    have hprod : Tendsto (fun r ↦ (f r / (r * Real.log r)) * (Real.log r / r ^ 2))
        atTop (𝓝 0) := by simpa using hsub.mul hlog_sq
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr1
    have hr : 0 < r := zero_lt_one.trans hr1
    have hlog : 0 < Real.log r := Real.log_pos hr1
    field_simp [hr.ne', hlog.ne']
  have hA0 : A = 0 := eq_zero_lead_of_subcubic hABCD hdiv_r3
  have hB0 : B = 0 := eq_zero_log_of_sublogarithmic
    (fun r hr ↦ by rw [← hA0]; exact hABCD r hr) hsub
  have hev_a : f =ᶠ[𝓝 a] fun s ↦ A * s ^ 3 + B * s * Real.log s + C * s + D / s := by
    filter_upwards [Ioi_mem_nhds ha] with s hs using hABCD s hs
  have hda : C - D * (a ^ 2)⁻¹ = 0 := by
    rw [← hdfa, hev_a.deriv_eq, (hasDerivAt_radialDipole_basis A B C D ha).deriv, hA0, hB0]; ring
  have hval_a : C * a + D / a = 0 := by have := hABCD a ha; rw [hfa, hA0, hB0] at this; linarith
  have hder_a : C * a - D / a = 0 := by
    calc C * a - D / a = a * (C - D * (a ^ 2)⁻¹) := by field_simp [ha.ne']
      _ = 0 := by rw [hda, mul_zero]
  have hC0 : C = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (by linarith : 2 * C * a = 0)).resolve_right
      ha.ne')).resolve_left two_ne_zero
  have hD0 : D = 0 := by
    rw [hC0, zero_mul, zero_add, div_eq_zero_iff] at hval_a; exact hval_a.resolve_right ha.ne'
  intro r hr; simp [hABCD r hr, hA0, hB0, hC0, hD0]

/-- Stokes' planar logarithmic dipole radial profile
$f_{\mathrm{St}}(r) = r \log(r / a) - \frac{r}{2} + \frac{a^2}{2 r}$. -/
def stokesParadoxDipoleProfile (a r : ℝ) : ℝ :=
  r * Real.log (r / a) - r / 2 + a ^ 2 / (2 * r)

/-- Definitional unfolding of Stokes' logarithmic dipole radial profile
`stokesParadoxDipoleProfile`. -/
theorem stokesParadoxDipoleProfile_def (a r : ℝ) :
    stokesParadoxDipoleProfile a r = r * Real.log (r / a) - r / 2 + a ^ 2 / (2 * r) := by rfl

/-- For `a ≠ 0`, Stokes' logarithmic dipole radial profile vanishes at the cylinder radius
`r = a`. -/
@[simp, grind =] theorem stokesParadoxDipoleProfile_self {a : ℝ} (ha : a ≠ 0) :
    stokesParadoxDipoleProfile a a = 0 := by
  rw [stokesParadoxDipoleProfile_def, div_self ha, Real.log_one]
  field_simp [ha]
  ring

/-- Stokes' planar logarithmic dipole velocity field
$u_{\mathrm{St}}(x) = \nabla^\perp(f_{\mathrm{St}}(\|x\|) x_1 / \|x\|)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
def stokesParadoxDipoleVel (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarSkewGrad (fun y ↦ stokesParadoxDipoleProfile a ‖y‖ * y 1 / ‖y‖) x

/-- Definitional unfolding of Stokes' planar logarithmic dipole velocity field
`stokesParadoxDipoleVel`. -/
theorem stokesParadoxDipoleVel_def (a : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesParadoxDipoleVel a x =
      planarSkewGrad (fun y ↦ stokesParadoxDipoleProfile a ‖y‖ * y 1 / ‖y‖) x := by rfl

/-- Stokes' planar dipole pressure field $p_{\mathrm{St}}(x) = -2 \nu x_0 / \|x\|^2$. -/
def stokesParadoxDipolePress (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * ν * x 0 / ‖x‖ ^ 2

/-- Definitional unfolding of Stokes' planar dipole pressure field `stokesParadoxDipolePress`. -/
theorem stokesParadoxDipolePress_def (ν : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    stokesParadoxDipolePress ν x = -2 * ν * x 0 / ‖x‖ ^ 2 := by rfl

/-- Stokes' planar dipole pressure field evaluates to `0` at the origin. -/
@[simp, grind =] theorem stokesParadoxDipolePress_zero_right (ν : ℝ) :
    stokesParadoxDipolePress ν 0 = 0 := by
  simp [stokesParadoxDipolePress_def]

/-- Stokes' planar dipole pressure field vanishes at zero viscosity $\nu = 0$. -/
@[simp, grind =] theorem stokesParadoxDipolePress_zero_visc (x : EuclideanSpace ℝ (Fin 2)) :
    stokesParadoxDipolePress 0 x = 0 := by
  simp [stokesParadoxDipolePress_def]

/-- **Span of $o(r^3)$ no-slip dipole biharmonic profiles.** A function
$f : \mathbb{R} \to \mathbb{R}$
belongs to $C^4((0, \infty))$ and satisfies $L_1(L_1 f) = 0$ on $(0, \infty)$, $f(a) = f'(a) = 0$,
and $f(r) / r^3 \to 0$ as $r \to +\infty$ if and only if $f(r) = B f_{\mathrm{St}}(r)$ on
$(0, \infty)$ for some $B \in \mathbb{R}$. -/
theorem eq_mul_stokesParadoxDipoleProfile_of_subcubic {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} :
    (ContDiffOn ℝ 4 f (Ioi 0) ∧ (∀ r > 0, radialDipoleOp (radialDipoleOp f) r = 0) ∧
      f a = 0 ∧ deriv f a = 0 ∧ Tendsto (fun r ↦ f r / r ^ 3) atTop (𝓝 0)) ↔
      ∃ B : ℝ, ∀ r > 0, f r = B * stokesParadoxDipoleProfile a r := by
  constructor
  · rintro ⟨hf, hbih, hfa, hdfa, hsub3⟩
    obtain ⟨A, B, C, D, hABCD⟩ := biharmonic_radialDipoleOp_eq_zero_iff.mp ⟨hf, hbih⟩
    have hA0 : A = 0 := eq_zero_lead_of_subcubic hABCD hsub3
    have hev_a : f =ᶠ[𝓝 a] fun s ↦ A * s ^ 3 + B * s * Real.log s + C * s + D / s := by
      filter_upwards [Ioi_mem_nhds ha] with s hs using hABCD s hs
    have hda : deriv f a = B * Real.log a + (B + C) - D * (a ^ 2)⁻¹ := by
      rw [hev_a.deriv_eq, (hasDerivAt_radialDipole_basis A B C D ha).deriv, hA0]; ring
    have hval_a : B * a * Real.log a + C * a + D / a = 0 := by
      have := hABCD a ha; rw [hfa, hA0] at this; linarith
    have hder_a : B * a * Real.log a + (B + C) * a - D / a = 0 := by
      have : B * Real.log a + (B + C) - D * (a ^ 2)⁻¹ = 0 := by rw [← hda, hdfa]
      calc B * a * Real.log a + (B + C) * a - D / a
          = a * (B * Real.log a + (B + C) - D * (a ^ 2)⁻¹) := by field_simp [ha.ne']
        _ = 0 := by rw [this, mul_zero]
    have hC_eq : C = -B * (Real.log a + 1 / 2) := by
      have : (2 * C + B * (2 * Real.log a + 1)) * a = 0 := by linarith
      have hsum : 2 * C + B * (2 * Real.log a + 1) = 0 :=
        (mul_eq_zero.mp this).resolve_right ha.ne'
      linarith
    have hD_eq : D = B * a ^ 2 / 2 := by
      have : D / a = B * a / 2 := by linarith [hval_a, hder_a]
      calc D = (D / a) * a := by field_simp [ha.ne']
        _ = B * a ^ 2 / 2 := by rw [this]; ring
    refine ⟨B, fun r hr ↦ ?_⟩
    rw [hABCD r hr, hA0, hC_eq, hD_eq, stokesParadoxDipoleProfile_def,
      Real.log_div hr.ne' ha.ne']
    field_simp [hr.ne']; ring
  · rintro ⟨B, hB⟩
    let C0 : ℝ := -B * (Real.log a + 1 / 2); let D0 : ℝ := B * a ^ 2 / 2
    have hexp : ∀ r > 0, f r = 0 * r ^ 3 + B * r * Real.log r + C0 * r + D0 / r := fun r hr ↦ by
      rw [hB r hr, stokesParadoxDipoleProfile_def, Real.log_div hr.ne' ha.ne']
      simp only [C0, D0]; field_simp [hr.ne']; ring
    obtain ⟨hf4, hbih⟩ := biharmonic_radialDipoleOp_eq_zero_iff.mpr ⟨0, B, C0, D0, hexp⟩
    have hfa : f a = 0 := by simp [hB a ha, ha.ne']
    have hdfa : deriv f a = 0 := by
      have hev_a : f =ᶠ[𝓝 a] fun s ↦ 0 * s ^ 3 + B * s * Real.log s + C0 * s + D0 / s := by
        filter_upwards [Ioi_mem_nhds ha] with s hs using hexp s hs
      rw [hev_a.deriv_eq, (hasDerivAt_radialDipole_basis 0 B C0 D0 ha).deriv]
      simp only [C0, D0]; field_simp [ha.ne']; ring
    have hsub3 : Tendsto (fun r ↦ f r / r ^ 3) atTop (𝓝 0) := by
      have hlog_sq : Tendsto (fun r : ℝ ↦ Real.log r / r ^ 2) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop zero_lt_two).tendsto_div_nhds_zero.congr
          fun r ↦ by rw [Real.rpow_two]
      have ht : Tendsto (fun r : ℝ ↦ B * (Real.log r / r ^ 2) + C0 * (r ^ 2)⁻¹ + D0 * (r ^ 4)⁻¹)
          atTop (𝓝 (B * 0 + C0 * 0 + D0 * 0)) :=
        ((hlog_sq.const_mul B).add
          ((tendsto_inv_atTop_zero.comp
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul C0)).add
          ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 4 ≠ 0))).const_mul D0)
      have ht0 : Tendsto (fun r ↦ B * (Real.log r / r ^ 2) + C0 * (r ^ 2)⁻¹ + D0 * (r ^ 4)⁻¹)
          atTop (𝓝 0) := by simpa using ht
      refine ht0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [hexp r hr]; field_simp [hr.ne']; ring
    exact ⟨hf4, hbih, hfa, hdfa, hsub3⟩

private lemma norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma stokesParadoxDipoleVel_decomp {a : ℝ} (ha : 0 < a)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    stokesParadoxDipoleVel a x =
      (Real.log ‖x‖ - Real.log a + 1 / 2) • e₀ -
        (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-2 : ℝ)) • x +
        (a ^ 2 / 2) • (-(‖x‖ ^ (-2 : ℝ) • e₀) + ((2 : ℝ) * (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-4 : ℝ))) • x) := by
  intro e₀
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    Real.log (‖y‖ / a) - 1 / 2 + a ^ 2 / (2 * ‖y‖ ^ 2)
  have hev : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      stokesParadoxDipoleProfile a ‖y‖ * y 1 / ‖y‖) =ᶠ[𝓝 x]
      fun y ↦ g y * (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [stokesParadoxDipoleProfile_def, g, EuclideanSpace.proj, PiLp.proj_apply]
    field_simp [hny.ne']
  have hd_log : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖ / a))
      ((‖x‖ ^ 2)⁻¹ • innerSL ℝ x) x := by
    refine ((TauCeti.hasFDerivAt_log_norm_of_ne hx).sub_const (Real.log a)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact Real.log_div (norm_pos_iff.mpr hy).ne' ha.ne'
  have hd_inv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ a ^ 2 / (2 * ‖y‖ ^ 2))
      ((-(a ^ 2 * (‖x‖ ^ 4)⁻¹)) • innerSL ℝ x) x := by
    have h1 := (TauCeti.hasFDerivAt_norm_rpow_of_ne (-2 : ℝ) hx).const_smul (a ^ 2 / 2)
    refine (h1.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [eventually_ne_nhds hx] with y hy
      simp only [Pi.smul_apply, smul_eq_mul, Real.rpow_neg (norm_nonneg y), Real.rpow_two]
      field_simp [(norm_pos_iff.mpr hy).ne']
    · ext v
      rw [show (-2 - 2 : ℝ) = -4 by norm_num, Real.rpow_neg hnx.le, Real.rpow_ofNat]
      simp only [smul_apply, coe_innerSL_apply, smul_eq_mul]; ring
  have hd_g : HasFDerivAt g (((‖x‖ ^ 2)⁻¹ - a ^ 2 * (‖x‖ ^ 4)⁻¹) • innerSL ℝ x) x := by
    refine ((hd_log.sub_const (1 / 2 : ℝ)).fun_add hd_inv).congr_fderiv ?_
    ext v; simp only [add_apply, smul_apply, coe_innerSL_apply, smul_eq_mul]; ring
  have hd_prod := hd_g.fun_mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  rw [stokesParadoxDipoleVel_def, planarSkewGrad_def, hev.fderiv_eq, hd_prod.fderiv]
  have hp2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by rw [Real.rpow_neg hnx.le, Real.rpow_two]
  have hp4 : ‖x‖ ^ (-4 : ℝ) = (‖x‖ ^ 4)⁻¹ := by rw [Real.rpow_neg hnx.le, Real.rpow_ofNat]
  have hlog_div : Real.log (‖x‖ / a) = Real.log ‖x‖ - Real.log a := Real.log_div hnx.ne' ha.ne'
  have hnsq := norm_sq_fin_two x
  have hnz2 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rw [hnsq]; positivity
  ext i
  fin_cases i
  · simp only [g, e₀, hp2, hp4, hlog_div, EuclideanSpace.single, Fin.isValue, PiLp.proj_apply,
      add_apply, smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, coe_innerSL_apply, ne_eq,
      one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, zero_add, Fin.zero_eta,
      PiLp.sub_apply, PiLp.smul_apply, zero_ne_one, sub_zero, one_div, smul_add, smul_neg,
      PiLp.add_apply, PiLp.neg_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Fin.sum_univ_two, dotProduct]
    have h4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by nlinarith [hnsq]
    rw [h4, ← hnsq]; field_simp [hnz2]; ring
  · simp only [g, e₀, hp2, hp4, hlog_div, EuclideanSpace.single, Fin.isValue, PiLp.proj_apply,
      add_apply, smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one, coe_innerSL_apply, ne_eq,
      one_ne_zero, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, zero_add,
      PiLp.sub_apply, PiLp.smul_apply, zero_ne_one, one_div, smul_add, smul_neg,
      PiLp.add_apply, PiLp.neg_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Fin.sum_univ_two, dotProduct, Fin.mk_one, add_zero]
    ring

/-- **Exact homogeneous Stokes PDE and boundary vanishing for the Stokes paradox dipole.** For
$a > 0$ and any $\nu \in \mathbb{R}$, `(stokesParadoxDipoleVel a, stokesParadoxDipolePress ν)`
is $C^\infty$ on $\mathbb{R}^2 \setminus \{0\}$, solves the homogeneous classical Stokes
equations there, and vanishes identically on the circle $\|x\| = a$. -/
theorem stokesParadoxDipole_isHomogeneousStokes {a : ℝ} (ha : 0 < a) (ν : ℝ) :
    ContDiffOn ℝ ∞ (stokesParadoxDipoleVel a) ({0}ᶜ) ∧
    ContDiffOn ℝ ∞ (stokesParadoxDipolePress ν) ({0}ᶜ) ∧
    (∀ x ≠ 0, pointwiseDiv (stokesParadoxDipoleVel a) x = 0) ∧
    (∀ x ≠ 0, -(ν • Δ (stokesParadoxDipoleVel a) x) +
      ∇ (stokesParadoxDipolePress ν) x = 0) ∧
    (∀ x, ‖x‖ = a → stokesParadoxDipoleVel a x = 0) := by
  let Ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun y ↦ stokesParadoxDipoleProfile a ‖y‖ * y 1 / ‖y‖
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ ({0}ᶜ) := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hprof : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (Real.log (‖y‖ / a) - 1 / 2 + a ^ 2 / (2 * ‖y‖ ^ 2)) * y 1) x := by
      have hlog : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (‖y‖ / a)) x :=
        (Real.contDiffAt_log.mpr (div_pos hnx ha).ne').comp x
          ((contDiffAt_norm ℝ hx).div_const a)
      have hinv : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ a ^ 2 / (2 * ‖y‖ ^ 2)) x :=
        contDiffAt_const.div (contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt))
          (mul_ne_zero two_ne_zero (pow_ne_zero 2 hnx.ne'))
      exact ((hlog.sub contDiffAt_const).add hinv).mul
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
    refine (hprof.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [eventually_ne_nhds hx] with y hy
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    simp only [Ψ, stokesParadoxDipoleProfile_def]; field_simp [hny.ne']
  have hu_cd : ContDiffOn ℝ ∞ (stokesParadoxDipoleVel a) ({0}ᶜ) := by
    let e₀' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁' : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hdΨ : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) ({0}ᶜ) :=
      hΨ_cd.fderiv_of_isOpen isOpen_compl_singleton (by simp)
    have hsub : ContDiffOn ℝ ∞
        (fun x ↦ fderiv ℝ Ψ x e₁' • e₀' - fderiv ℝ Ψ x e₀' • e₁') ({0}ᶜ) :=
      ((hdΨ.clm_apply contDiffOn_const).smul contDiffOn_const).sub
        ((hdΨ.clm_apply contDiffOn_const).smul contDiffOn_const)
    exact hsub.congr fun x _ ↦ by rw [stokesParadoxDipoleVel_def, planarSkewGrad_def]
  have hp_cd : ContDiffOn ℝ ∞ (stokesParadoxDipolePress ν) ({0}ᶜ) := fun x hx ↦
    (((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).contDiffAt).div
      (contDiff_norm_sq ℝ).contDiffAt (pow_ne_zero 2 (norm_pos_iff.mpr hx).ne')).contDiffWithinAt
  refine ⟨hu_cd, hp_cd, fun x hx ↦ pointwiseDiv_planarSkewGrad_eq_zero
    ((hΨ_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).of_le (by simp)), ?_, ?_⟩
  · intro x hx
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let q₂ := fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫_ℝ * ‖y‖ ^ (-2 : ℝ)
    let q₄ := fun y : EuclideanSpace ℝ (Fin 2) ↦ ⟪e₀, y⟫_ℝ * ‖y‖ ^ (-4 : ℝ)
    let U₁ := fun y : EuclideanSpace ℝ (Fin 2) ↦ (Real.log ‖y‖ - Real.log a + 1 / 2) • e₀
    let U₂ := fun y : EuclideanSpace ℝ (Fin 2) ↦ -(q₂ y • y)
    let V₁ := fun y : EuclideanSpace ℝ (Fin 2) ↦ -(‖y‖ ^ (-2 : ℝ) • e₀)
    let V₂ := fun y : EuclideanSpace ℝ (Fin 2) ↦ ((2 : ℝ) * q₄ y) • y
    let U₃ := (a ^ 2 / 2) • (V₁ + V₂)
    have hev_u : stokesParadoxDipoleVel a =ᶠ[𝓝 x] (U₁ + U₂) + U₃ := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      rw [stokesParadoxDipoleVel_decomp ha hy]
      simp [U₁, U₂, U₃, V₁, V₂, q₂, q₄, e₀, sub_eq_add_neg, add_assoc]
    have hfin2 : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    have hcd_rpow : ∀ p : ℝ, ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ p) x :=
      fun p ↦ (contDiffAt_norm (n := 2) ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)
    have hcd_q₂ : ContDiffAt ℝ 2 q₂ x := (toDual ℝ _ e₀).contDiff.contDiffAt.mul (hcd_rpow (-2))
    have hcd_q₄ : ContDiffAt ℝ 2 q₄ x := (toDual ℝ _ e₀).contDiff.contDiffAt.mul (hcd_rpow (-4))
    have hcd_log : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Real.log ‖y‖ - Real.log a + 1 / 2) x :=
      (((Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm ℝ hx)).sub
        contDiffAt_const).add contDiffAt_const
    have hcd_U₁ : ContDiffAt ℝ 2 U₁ x := hcd_log.smul contDiffAt_const
    have hcd_U₂ : ContDiffAt ℝ 2 U₂ x := (hcd_q₂.smul contDiffAt_id).neg
    have hcd_V₁ : ContDiffAt ℝ 2 V₁ x := ((hcd_rpow (-2)).smul contDiffAt_const).neg
    have hcd_V₂ : ContDiffAt ℝ 2 V₂ x := (contDiffAt_const.mul hcd_q₄).smul contDiffAt_id
    have hΔ_U₁ : Δ U₁ x = 0 := by
      rw [hcd_log.laplacian_fun_smul contDiffAt_const]
      have h1 : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) x :=
        (Real.contDiffAt_log.mpr (norm_ne_zero_iff.mpr hx)).comp x (contDiffAt_norm ℝ hx)
      have hΔ_l : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖ - Real.log a + 1 / 2) x =
          0 := by
        rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖ - Real.log a + 1 / 2) =
          (fun y ↦ Real.log ‖y‖) + fun _ ↦ -Real.log a + 1 / 2 by funext y; simp; ring,
          h1.laplacian_add contDiffAt_const, TauCeti.laplacian_log_norm_of_ne hx, hfin2]
        simp
      rw [hΔ_l]; simp
    have hΔ_id : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) x = 0 := by
      rw [TauCeti.laplacian_eq_traceL, show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y) =
        fun _ ↦ ContinuousLinearMap.id ℝ _ from funext fun _ ↦ fderiv_fun_id, fderiv_fun_const,
        Pi.zero_apply, map_zero]
    have hΔ_U₂ : Δ U₂ x = -((2 : ℝ) • ∇ q₂ x) := by
      have h1 : U₂ = -(fun y ↦ q₂ y • y) := rfl
      rw [h1, congrFun laplacian_neg x, Pi.neg_apply,
        hcd_q₂.laplacian_fun_smul (g := fun y ↦ y) contDiffAt_id, hΔ_id,
        TauCeti.laplacian_inner_mul_norm_rpow_of_ne e₀ (-2) hx, hfin2]
      simp [fderiv_fun_id]
    have hgrad_q₄ : ∇ q₄ x = ‖x‖ ^ (-4 : ℝ) • e₀ + (-4 * ⟪e₀, x⟫_ℝ * ‖x‖ ^ (-6 : ℝ)) • x := by
      have hd1 : HasFDerivAt (fun y ↦ ⟪e₀, y⟫_ℝ) (toDual ℝ _ e₀) x := (toDual ℝ _ e₀).hasFDerivAt
      have hd2 := TauCeti.hasFDerivAt_norm_rpow_of_ne (-4) hx
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [inner_gradient_left, (hd1.fun_mul hd2).fderiv]
      simp only [add_apply, smul_apply, toDual_apply_apply, coe_innerSL_apply, smul_eq_mul,
        inner_add_left, inner_smul_left, RCLike.conj_to_real]
      rw [show (-4 - 2 : ℝ) = -6 by norm_num]; ring
    have hΔ_U₃ : Δ U₃ x = 0 := by
      have hΔ1 : Δ V₁ x = -(4 * ‖x‖ ^ (-4 : ℝ)) • e₀ := by
        have h1 : V₁ = -(fun y ↦ ‖y‖ ^ (-2 : ℝ) • e₀) := rfl
        rw [h1, congrFun laplacian_neg x, Pi.neg_apply,
          (hcd_rpow (-2)).laplacian_fun_smul (g := fun _ ↦ e₀) contDiffAt_const,
          TauCeti.laplacian_norm_rpow_of_ne (-2) hx, hfin2]
        simp only [laplacian_const, smul_zero, fderiv_fun_const, Pi.zero_apply, zero_apply,
          zero_add]
        rw [show (-2 - 2 : ℝ) = -4 by norm_num]; module
      have hΔ2 : Δ V₂ x = (4 * ‖x‖ ^ (-4 : ℝ)) • e₀ := by
        have h2q4_cd : ContDiffAt ℝ 2 (fun y ↦ (2 : ℝ) * q₄ y) x := contDiffAt_const.mul hcd_q₄
        rw [h2q4_cd.laplacian_fun_smul (g := fun y ↦ y) contDiffAt_id, hΔ_id, smul_zero, zero_add]
        have h2q4_eq : (fun y ↦ (2 : ℝ) * q₄ y) = (2 : ℝ) • q₄ := rfl
        rw [h2q4_eq, TauCeti.gradient_const_smul, RCLike.conj_to_real,
          laplacian_smul (2 : ℝ) hcd_q₄, TauCeti.laplacian_inner_mul_norm_rpow_of_ne e₀ (-4) hx,
          hfin2, fderiv_fun_id, ContinuousLinearMap.id_apply, hgrad_q₄]
        rw [show (-4 - 2 : ℝ) = -6 by norm_num]; simp only [smul_add, smul_smul]; module
      have h31 : Δ U₃ x = (a ^ 2 / 2) • Δ (V₁ + V₂) x :=
        laplacian_smul (a ^ 2 / 2) (hcd_V₁.add hcd_V₂)
      have h32 : Δ (V₁ + V₂) x = Δ V₁ x + Δ V₂ x := hcd_V₁.laplacian_add hcd_V₂
      rw [h31, h32, hΔ1, hΔ2]; simp
    have hΔ_all : Δ (stokesParadoxDipoleVel a) x = -((2 : ℝ) • ∇ q₂ x) := by
      have ha1 : Δ ((U₁ + U₂) + U₃) x = Δ (U₁ + U₂) x + Δ U₃ x :=
        (hcd_U₁.add hcd_U₂).laplacian_add ((hcd_V₁.add hcd_V₂).const_smul (a ^ 2 / 2))
      have ha2 : Δ (U₁ + U₂) x = Δ U₁ x + Δ U₂ x := hcd_U₁.laplacian_add hcd_U₂
      rw [(laplacian_congr_nhds hev_u).eq_of_nhds, ha1, ha2, hΔ_U₁, hΔ_U₂, hΔ_U₃,
        zero_add, add_zero]
    have hev_p : stokesParadoxDipolePress ν =ᶠ[𝓝 x] (-2 * ν) • q₂ := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      simp only [stokesParadoxDipolePress_def, q₂, e₀, Pi.smul_apply, smul_eq_mul,
        EuclideanSpace.inner_single_left, one_mul, RCLike.conj_to_real,
        Real.rpow_neg (norm_nonneg y), Real.rpow_two]
      ring
    have hgrad_p : ∇ (stokesParadoxDipolePress ν) x = (-2 * ν) • ∇ q₂ x := by
      rw [gradient, hev_p.fderiv_eq, show ∇ q₂ x = (toDual ℝ _).symm (fderiv ℝ q₂ x) from rfl,
        fderiv_const_smul (hcd_q₂.differentiableAt (by norm_num)), map_smul]
    rw [hΔ_all, hgrad_p]; module
  · intro x hxa
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hxa]; exact ha)
    rw [stokesParadoxDipoleVel_decomp ha hx0, hxa]
    have hp2 : a ^ (-2 : ℝ) = (a ^ 2)⁻¹ := by rw [Real.rpow_neg ha.le, Real.rpow_two]
    have hp4 : a ^ (-4 : ℝ) = (a ^ 4)⁻¹ := by rw [Real.rpow_neg ha.le, Real.rpow_ofNat]
    ext i; fin_cases i <;>
      (simp [hp2, hp4, EuclideanSpace.single]; field_simp [ha.ne']; ring)

/-- **Logarithmic far-field blowup of the planar Stokes paradox dipole velocity.** For $a > 0$,
$\|u_{\mathrm{St}}(x)\| \to +\infty$ as $\|x\| \to +\infty$. -/
theorem tendsto_norm_stokesParadoxDipoleVel_cocompact {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ ‖stokesParadoxDipoleVel a x‖) (cocompact _) atTop := by
  have hnorm_top := tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))
  have hlow_top : Tendsto (fun r : ℝ ↦ Real.log r - Real.log a - 1 / 2 - a ^ 2 / 2) atTop atTop :=
    ((Real.tendsto_log_atTop.atTop_add tendsto_const_nhds).atTop_add
      tendsto_const_nhds).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ (hlow_top.comp hnorm_top)
  filter_upwards [hnorm_top.eventually_ge_atTop (max 1 a)] with x hx
  have hx1 : 1 ≤ ‖x‖ := (le_max_left 1 a).trans hx
  have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hx1)
  rw [stokesParadoxDipoleVel_decomp ha hx0]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0 : ‖e₀‖ = 1 := by simp [e₀]
  have hp2 : ‖x‖ ^ (-2 : ℝ) = (‖x‖ ^ 2)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two]
  have hp4 : ‖x‖ ^ (-4 : ℝ) = (‖x‖ ^ 4)⁻¹ := by
    rw [Real.rpow_neg (norm_nonneg x), Real.rpow_ofNat]
  have hlog_ge : 0 ≤ Real.log ‖x‖ - Real.log a :=
    sub_nonneg.mpr (Real.log_le_log ha ((le_max_right 1 a).trans hx))
  have h1_norm : ‖(Real.log ‖x‖ - Real.log a + 1 / 2) • e₀‖ =
      Real.log ‖x‖ - Real.log a + 1 / 2 := by
    rw [norm_smul, he0, mul_one, Real.norm_of_nonneg (by linarith)]
  have hnx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  have h2_norm : ‖(⟪e₀, x⟫_ℝ * ‖x‖ ^ (-2 : ℝ)) • x‖ ≤ 1 := by
    rw [norm_smul, hp2, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (pow_pos hnx_pos 2)]
    have hcs : |⟪e₀, x⟫_ℝ| ≤ ‖x‖ := by simpa [he0] using abs_real_inner_le_norm e₀ x
    calc |⟪e₀, x⟫_ℝ| * (‖x‖ ^ 2)⁻¹ * ‖x‖ ≤ ‖x‖ * (‖x‖ ^ 2)⁻¹ * ‖x‖ := by gcongr
      _ = 1 := by field_simp [hnx_pos.ne']
  have h3_norm : ‖(a ^ 2 / 2) • (-(‖x‖ ^ (-2 : ℝ) • e₀) +
      ((2 : ℝ) * (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-4 : ℝ))) • x)‖ ≤ a ^ 2 / 2 := by
    have hunit : ‖-(‖x‖ ^ (-2 : ℝ) • e₀) + ((2 : ℝ) * (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-4 : ℝ))) • x‖ ^ 2 =
        ((‖x‖ ^ 2)⁻¹) ^ 2 := by
      have hnsq := norm_sq_fin_two x
      have hnz : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by rw [hnsq]; positivity
      rw [EuclideanSpace.norm_sq_eq]
      simp only [e₀, hp2, hp4, Fin.sum_univ_two, Fin.isValue, PiLp.add_apply, PiLp.neg_apply,
        PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, EuclideanSpace.inner_single_left,
        one_mul, RCLike.conj_to_real, smul_eq_mul, Real.norm_eq_abs, sq_abs, ite_true, ite_false,
        one_ne_zero, mul_one, mul_zero, neg_zero, zero_add]
      have h4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2) ^ 2 := by nlinarith [hnsq]
      rw [h4, ← hnsq]; field_simp [hnz]; ring
    have hnorm_inv : ‖-(‖x‖ ^ (-2 : ℝ) • e₀) + ((2 : ℝ) * (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-4 : ℝ))) • x‖ =
        (‖x‖ ^ 2)⁻¹ := by
      nlinarith [norm_nonneg (-(‖x‖ ^ (-2 : ℝ) • e₀) +
        ((2 : ℝ) * (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-4 : ℝ))) • x), inv_nonneg.mpr (sq_nonneg ‖x‖)]
    rw [norm_smul, hnorm_inv, Real.norm_of_nonneg (by positivity : 0 ≤ a ^ 2 / 2)]
    have hinv_le1 : (‖x‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    nlinarith
  set X := (Real.log ‖x‖ - Real.log a + 1 / 2) • e₀
  set Y := (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-2 : ℝ)) • x
  set Z := (a ^ 2 / 2) • (-(‖x‖ ^ (-2 : ℝ) • e₀) + ((2 : ℝ) * (⟪e₀, x⟫_ℝ * ‖x‖ ^ (-4 : ℝ))) • x)
  have hle1 : ‖X‖ ≤ ‖X - Y + Z‖ + (‖Y‖ + ‖Z‖) :=
    (le_of_eq (congrArg norm (by abel : X = (X - Y + Z) + (Y - Z)))).trans
      ((norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _))
  dsimp only [Function.comp_apply]; linarith [h1_norm, h2_norm, h3_norm, hle1]

/-- Stokes' planar logarithmic dipole velocity field is classically divergence-free on
$\mathbb{R}^2 \setminus \{0\}$ (`TauCeti.PDE.IsClassicalDivergenceFreeOn`). -/
theorem isClassicalDivergenceFreeOn_stokesParadoxDipoleVel {a : ℝ} (ha : 0 < a) :
    IsClassicalDivergenceFreeOn ({0}ᶜ) (stokesParadoxDipoleVel a) :=
  have h := stokesParadoxDipole_isHomogeneousStokes ha 0
  ⟨h.1.differentiableOn (by simp), fun x hx ↦ h.2.2.1 x hx⟩

end PDE
