/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import Mathlib.LinearAlgebra.Determinant

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Ward Bäcklund Map, Reduced Toda Equation, Tod Ansatz, and Superposition Convexity

Develops the Ward Bäcklund coordinate transformation from axisymmetric harmonic functions on the
meridional half-plane $\{\rho > 0\}$ to the 2D reduced Toda (continuum Toda / Boyer–Finley)
equation $(e^u)_{\xi\xi} + u_{x_2 x_2} = 0$, the Harmark–Tod metric coefficients $(V, e^{2\nu}, F)$
and their equivalence with the LeBrun–Toda system via axisymmetric harmonic conjugates, scale and
affine-radial homogeneities, barycenter superposition convexity for the Tod positivity condition
$V > 0$, the explicit Taub-NUT generating family $U_n$, and sharp positive/negative witnesses.

## Main declarations

* `TauCeti.PDE.wardCoord`, `TauCeti.PDE.wardDet`, `TauCeti.PDE.partialRho_wardCoord_fst`,
  `TauCeti.PDE.partialZ_wardCoord_fst`, `TauCeti.PDE.partialRho_wardCoord_snd`,
  `TauCeti.PDE.partialZ_wardCoord_snd`, `TauCeti.PDE.det_fderiv_wardCoord`,
  `TauCeti.PDE.fderiv_wardCoord_fst_sq_add_mul_snd_sq`.
* `TauCeti.PDE.wardD1`, `TauCeti.PDE.wardD2`, `TauCeti.PDE.ward_reducedToda_eq_zero`,
  `TauCeti.PDE.ward_reducedToda_eq_neg_mul_partialZ_laplacian`,
  `TauCeti.PDE.reducedToda_comp_localInverse_eq_zero`.
* `TauCeti.PDE.todMetricV`, `TauCeti.PDE.todExpTwoNu`, `TauCeti.PDE.todTwistF`,
  `TauCeti.PDE.todMetricV_eq_wardCoord`, `TauCeti.PDE.todTwistF_eq_wardCoord`,
  `TauCeti.PDE.wardD1_todTwistF_eq_neg_wardD2_todMetricV`, `TauCeti.PDE.wardD2_todTwistF_eq`,
  `TauCeti.PDE.todAffineMap`, `TauCeti.PDE.todMetricV_comp_todAffineMap`.
* `TauCeti.PDE.sq_barycenter_le_mul_barycenter`, `TauCeti.PDE.sq_barycenter_lt_mul_barycenter`,
  `TauCeti.PDE.IsTodAdmissibleAt`, `TauCeti.PDE.IsTodAdmissibleOn`, `TauCeti.PDE.todInequality_iff`,
  `TauCeti.PDE.isTodAdmissibleAt_iff`, `TauCeti.PDE.IsTodAdmissibleOn.pos_linear_comb`,
  `TauCeti.PDE.IsTodAdmissibleOn.convex_comb`, `TauCeti.PDE.IsTodAdmissibleOn.sum`.
* `TauCeti.PDE.taubNutPot`, `TauCeti.PDE.taubNutConj`, `TauCeti.PDE.todMetricV_taubNutPot`,
  `TauCeti.PDE.todTwistF_taubNutPot`, `TauCeti.PDE.isTodAdmissibleOn_asympPot_add_logPot`,
  `TauCeti.PDE.exists_isTodAdmissibleOn`, `TauCeti.PDE.not_isTodAdmissibleOn_axisymmetricAsympPot`.
-/

@[expose] public section
noncomputable section

namespace TauCeti.PDE

open Filter Set Topology
open scoped ContDiff

/-! ### Internal partial-derivative calculus helpers -/

private lemma fderiv_apply_eq_partials {f : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p v = v.1 * partialRho f p + v.2 * partialZ f p := by
  conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partialRho_eq_fderiv hf, ← partialZ_eq_fderiv hf]

private lemma partialRho_congr_nhds {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (heq : f =ᶠ[𝓝 p] g) :
    partialRho f p = partialRho g p := by
  have hev : (fun r ↦ f (r, p.2)) =ᶠ[𝓝 p.1] fun r ↦ g (r, p.2) :=
    heq.comp_tendsto (continuousAt_id.prodMk continuousAt_const).tendsto
  rw [partialRho_def, hev.deriv_eq, partialRho_def]

private lemma partialZ_congr_nhds {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (heq : f =ᶠ[𝓝 p] g) :
    partialZ f p = partialZ g p := by
  have hev : (fun z ↦ f (p.1, z)) =ᶠ[𝓝 p.2] fun z ↦ g (p.1, z) :=
    heq.comp_tendsto (continuousAt_const.prodMk continuousAt_id).tendsto
  rw [partialZ_def, hev.deriv_eq, partialZ_def]

private lemma partialRho_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho (fun q ↦ c * f q) p = c * partialRho f p := by
  rw [partialRho_def, deriv_const_mul_field, ← partialRho_def]

private lemma partialZ_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ c * f q) p = c * partialZ f p := by
  rw [partialZ_def, deriv_const_mul_field, ← partialZ_def]

private lemma partialRho_fun_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialRho (fun q ↦ f q + g q) p = partialRho f p + partialRho g p := partialRho_add hf hg

private lemma partialZ_fun_add {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZ (fun q ↦ f q + g q) p = partialZ f p + partialZ g p := partialZ_add hf hg

private lemma partialRho_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialRho (fun q ↦ f q * g q) p = partialRho f p * g p + f p * partialRho g p := by
  rw [partialRho_def]
  exact ((hasDerivAt_partialRho_slice hf).fun_mul (hasDerivAt_partialRho_slice hg)).deriv

private lemma partialZ_mul {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialZ (fun q ↦ f q * g q) p = partialZ f p * g p + f p * partialZ g p := by
  rw [partialZ_def]
  exact ((hasDerivAt_partialZ_slice hf).fun_mul (hasDerivAt_partialZ_slice hg)).deriv

private lemma partials_linear_comb {U₁ U₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU₁ : ContDiffAt ℝ 2 U₁ p) (hU₂ : ContDiffAt ℝ 2 U₂ p) (a₁ a₂ : ℝ) :
    let W : ℝ × ℝ → ℝ := fun q ↦ a₁ * U₁ q + a₂ * U₂ q
    partialRho W p = a₁ * partialRho U₁ p + a₂ * partialRho U₂ p ∧
      partialZ W p = a₁ * partialZ U₁ p + a₂ * partialZ U₂ p ∧
      partialZ (partialRho W) p =
        a₁ * partialZ (partialRho U₁) p + a₂ * partialZ (partialRho U₂) p ∧
      partialZ (partialZ W) p =
        a₁ * partialZ (partialZ U₁) p + a₂ * partialZ (partialZ U₂) p := by
  intro W
  have hmem := (hU₁.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).and
    (hU₂.eventually (by simp : (2 : ℕ∞ω) ≠ ∞))
  have hev_r : partialRho W =ᶠ[𝓝 p] fun q ↦ a₁ * partialRho U₁ q + a₂ * partialRho U₂ q :=
    hmem.mono fun q ⟨hq1, hq2⟩ ↦ by dsimp only [W]; rw [partialRho_fun_add
      ((hq1.differentiableAt (by norm_num)).const_mul a₁)
      ((hq2.differentiableAt (by norm_num)).const_mul a₂),
      partialRho_const_mul, partialRho_const_mul]
  have hev_z : partialZ W =ᶠ[𝓝 p] fun q ↦ a₁ * partialZ U₁ q + a₂ * partialZ U₂ q :=
    hmem.mono fun q ⟨hq1, hq2⟩ ↦ by dsimp only [W]; rw [partialZ_fun_add
      ((hq1.differentiableAt (by norm_num)).const_mul a₁)
      ((hq2.differentiableAt (by norm_num)).const_mul a₂),
      partialZ_const_mul, partialZ_const_mul]
  have hUr₁ := (contDiffAt_partialRho (m := 1) hU₁ (by norm_num)).differentiableAt one_ne_zero
  have hUr₂ := (contDiffAt_partialRho (m := 1) hU₂ (by norm_num)).differentiableAt one_ne_zero
  have hUz₁ := (contDiffAt_partialZ (m := 1) hU₁ (by norm_num)).differentiableAt one_ne_zero
  have hUz₂ := (contDiffAt_partialZ (m := 1) hU₂ (by norm_num)).differentiableAt one_ne_zero
  refine ⟨hev_r.eq_of_nhds, hev_z.eq_of_nhds, ?_, ?_⟩
  · rw [partialZ_congr_nhds hev_r, partialZ_fun_add (hUr₁.const_mul a₁) (hUr₂.const_mul a₂),
      partialZ_const_mul, partialZ_const_mul]
  · rw [partialZ_congr_nhds hev_z, partialZ_fun_add (hUz₁.const_mul a₁) (hUz₂.const_mul a₂),
      partialZ_const_mul, partialZ_const_mul]

private lemma det_prod_end (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ := LinearEquiv.finTwoArrow ℝ ℝ
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by ext <;> simp [b, e, Pi.basisFun_apply]
  have hb1 : b 1 = (0, 1) := by ext <;> simp [b, e, Pi.basisFun_apply]
  simp [LinearMap.toMatrix_apply, hb0, hb1, b, e]

/-! ### 1. Ward Bäcklund coordinate map, Jacobian, and reduced Toda equation -/

/-- Ward coordinate map $(\xi, x_2) = (\frac{1}{2} \rho\,\partial_\rho U,
-\frac{1}{2} \partial_z U)$ associated to $U : \mathbb{R}^2 \to \mathbb{R}$. -/
def wardCoord (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((1 / 2) * p.1 * partialRho U p, -(1 / 2) * partialZ U p)

theorem wardCoord_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wardCoord U p = ((1 / 2) * p.1 * partialRho U p, -(1 / 2) * partialZ U p) := rfl

@[simp, grind =] theorem wardCoord_fst (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (wardCoord U p).1 = (1 / 2) * p.1 * partialRho U p := rfl

@[simp, grind =] theorem wardCoord_snd (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (wardCoord U p).2 = -(1 / 2) * partialZ U p := rfl

/-- Jacobian determinant $\Delta = \frac{\rho}{4}\bigl((\partial_{zz} U)^2 +
(\partial_{\rho z} U)^2\bigr)$ of the Ward coordinate map. -/
def wardDet (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 / 4) * (partialZ (partialZ U) p ^ 2 + partialZ (partialRho U) p ^ 2)

theorem wardDet_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wardDet U p = (p.1 / 4) * (partialZ (partialZ U) p ^ 2 + partialZ (partialRho U) p ^ 2) := rfl

theorem wardDet_nonneg {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : 0 ≤ p.1) : 0 ≤ wardDet U p := by
  rw [wardDet_def]; positivity

@[simp, grind =] theorem wardDet_pos_iff (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    0 < wardDet U p ↔
      p ∈ meridionalHalfPlane ∧ (partialZ (partialZ U) p ≠ 0 ∨ partialZ (partialRho U) p ≠ 0) := by
  rw [wardDet_def, mem_meridionalHalfPlane_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hp1, hne⟩ ↦ ?_⟩
  · have hp1 : 0 < p.1 := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg (show p.1 / 4 ≤ 0 by linarith)
        (by positivity : 0 ≤ partialZ (partialZ U) p ^ 2 + partialZ (partialRho U) p ^ 2)]
    refine ⟨hp1, ?_⟩
    by_contra hab; push Not at hab; rw [hab.1, hab.2] at h; norm_num at h
  · rcases hne with h1 | h2 <;> exact mul_pos (by linarith) (by positivity)

/-- Radial partial derivative $\partial_\rho \xi = -\frac{1}{2} \rho\,\partial_{zz} U$ for a $C^2$
function $U$ satisfying $\Delta_{\mathrm{ax}} U(p) = 0$ at $\rho \neq 0$. -/
theorem partialRho_wardCoord_fst {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hp : p.1 ≠ 0) (hharm : axisymmetricLaplacian U p = 0) :
    partialRho (fun q ↦ (wardCoord U q).1) p = -(1 / 2) * p.1 * partialZ (partialZ U) p := by
  have hUr := (contDiffAt_partialRho hU (by norm_num)).differentiableAt one_ne_zero
  have hd : HasDerivAt (fun r ↦ (1 / 2) * r * partialRho U (r, p.2))
      ((1 / 2) * 1 * partialRho U p + (1 / 2) * p.1 * partialRho (partialRho U) p) p.1 :=
    ((hasDerivAt_id p.1).const_mul (1 / 2 : ℝ)).fun_mul (hasDerivAt_partialRho_slice hUr)
  rw [partialRho_def]; dsimp only [wardCoord_fst]; rw [hd.deriv]
  rw [axisymmetricLaplacian_def] at hharm
  have hrel : p.1 * partialRho (partialRho U) p + partialRho U p +
      p.1 * partialZ (partialZ U) p = 0 := by field_simp [hp] at hharm; linarith
  linarith

/-- Axial partial derivative $\partial_z \xi = \frac{1}{2} \rho\,\partial_{\rho z} U$. -/
theorem partialZ_wardCoord_fst (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ (wardCoord U q).1) p = (1 / 2) * p.1 * partialZ (partialRho U) p :=
  partialZ_const_mul ((1 / 2) * p.1) (partialRho U) p

/-- Radial derivative $\partial_\rho x_2 = -\frac{1}{2} \partial_{\rho z} U$ for $C^2$ $U$. -/
theorem partialRho_wardCoord_snd {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hU : ContDiffAt ℝ 2 U p) :
    partialRho (fun q ↦ (wardCoord U q).2) p = -(1 / 2) * partialZ (partialRho U) p := by
  rw [show (fun q ↦ (wardCoord U q).2) = fun q ↦ -(1 / 2 : ℝ) * partialZ U q from rfl,
    partialRho_const_mul, partialRho_partialZ_comm hU]

/-- Axial partial derivative $\partial_z x_2 = -\frac{1}{2} \partial_{zz} U$. -/
theorem partialZ_wardCoord_snd (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ (wardCoord U q).2) p = -(1 / 2) * partialZ (partialZ U) p :=
  partialZ_const_mul (-(1 / 2 : ℝ)) (partialZ U) p

private lemma differentiableAt_wardCoord {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hU : ContDiffAt ℝ 2 U p) :
    DifferentiableAt ℝ (wardCoord U) p :=
  (((differentiableAt_const (1 / 2 : ℝ)).fun_mul differentiableAt_fst).fun_mul
    ((contDiffAt_partialRho hU (by norm_num)).differentiableAt one_ne_zero)).prodMk
    ((differentiableAt_const (-(1 / 2 : ℝ))).fun_mul
      ((contDiffAt_partialZ hU (by norm_num)).differentiableAt one_ne_zero))

private lemma fderiv_wardCoord_apply {U : ℝ × ℝ → ℝ} {p v : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hp : p.1 ≠ 0) (hharm : axisymmetricLaplacian U p = 0) :
    fderiv ℝ (wardCoord U) p v =
      (v.1 * (-(1 / 2) * p.1 * partialZ (partialZ U) p) +
        v.2 * ((1 / 2) * p.1 * partialZ (partialRho U) p),
       v.1 * (-(1 / 2) * partialZ (partialRho U) p) +
        v.2 * (-(1 / 2) * partialZ (partialZ U) p)) := by
  have hdw := differentiableAt_wardCoord hU
  have hd1 : DifferentiableAt ℝ (fun q ↦ (wardCoord U q).1) p := differentiableAt_fst.comp p hdw
  have hd2 : DifferentiableAt ℝ (fun q ↦ (wardCoord U q).2) p := differentiableAt_snd.comp p hdw
  have hf1 : (fderiv ℝ (wardCoord U) p v).1 = fderiv ℝ (fun q ↦ (wardCoord U q).1) p v := by
    simpa [Function.comp_def] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp p hdw.hasFDerivAt).fderiv.symm
  have hf2 : (fderiv ℝ (wardCoord U) p v).2 = fderiv ℝ (fun q ↦ (wardCoord U q).2) p v := by
    simpa [Function.comp_def] using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L v)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp p hdw.hasFDerivAt).fderiv.symm
  ext
  · rw [hf1, fderiv_apply_eq_partials hd1, partialRho_wardCoord_fst hU hp hharm,
      partialZ_wardCoord_fst]
  · rw [hf2, fderiv_apply_eq_partials hd2, partialRho_wardCoord_snd hU, partialZ_wardCoord_snd]

theorem partialRho_wardCoord_fst_mul_partialZ_snd_sub {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hp : p.1 ≠ 0) (hharm : axisymmetricLaplacian U p = 0) :
    partialRho (fun q ↦ (wardCoord U q).1) p * partialZ (fun q ↦ (wardCoord U q).2) p -
      partialZ (fun q ↦ (wardCoord U q).1) p * partialRho (fun q ↦ (wardCoord U q).2) p =
      wardDet U p := by
  rw [partialRho_wardCoord_fst hU hp hharm, partialZ_wardCoord_snd, partialZ_wardCoord_fst,
    partialRho_wardCoord_snd hU, wardDet_def]; ring

/-- The determinant of the Fréchet derivative of `wardCoord U` at $p$ equals `wardDet U p`. -/
theorem det_fderiv_wardCoord {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hp : p.1 ≠ 0) (hharm : axisymmetricLaplacian U p = 0) :
    LinearMap.det (fderiv ℝ (wardCoord U) p).toLinearMap = wardDet U p := by
  rw [det_prod_end]
  change (fderiv ℝ (wardCoord U) p (1, 0)).1 * (fderiv ℝ (wardCoord U) p (0, 1)).2 -
      (fderiv ℝ (wardCoord U) p (0, 1)).1 * (fderiv ℝ (wardCoord U) p (1, 0)).2 = wardDet U p
  rw [fderiv_wardCoord_apply hU hp hharm, fderiv_wardCoord_apply hU hp hharm, wardDet_def]; ring

/-- **Conformal pullback identity**: for $C^2$ axisymmetric harmonic $U$ at $\rho \neq 0$,
$d\xi(v)^2 + \rho^2\,dx_2(v)^2 = \frac{\rho^2}{4}\bigl((\partial_{zz} U)^2 +
(\partial_{\rho z} U)^2\bigr)(v_1^2 + v_2^2)$ for every $v \in \mathbb{R}^2$. -/
theorem fderiv_wardCoord_fst_sq_add_mul_snd_sq {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hp : p.1 ≠ 0) (hharm : axisymmetricLaplacian U p = 0) (v : ℝ × ℝ) :
    (fderiv ℝ (wardCoord U) p v).1 ^ 2 + p.1 ^ 2 * (fderiv ℝ (wardCoord U) p v).2 ^ 2 =
      (p.1 ^ 2 / 4) * (partialZ (partialZ U) p ^ 2 + partialZ (partialRho U) p ^ 2) *
        (v.1 ^ 2 + v.2 ^ 2) := by
  rw [fderiv_wardCoord_apply hU hp hharm]; ring

/-- First inverse-Jacobian pushforward operator $D_\xi g =
(-\partial_{zz} U\,\partial_\rho g + \partial_{\rho z} U\,\partial_z g) / (2 \Delta)$. -/
def wardD1 (U g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-partialZ (partialZ U) p * partialRho g p + partialZ (partialRho U) p * partialZ g p) /
    (2 * wardDet U p)

/-- Second pushforward operator $D_{x_2} g = (-\rho\,\partial_{\rho z} U\,\partial_\rho g -
\rho\,\partial_{zz} U\,\partial_z g) / (2 \Delta)$. -/
def wardD2 (U g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (-p.1 * partialZ (partialRho U) p * partialRho g p -
    p.1 * partialZ (partialZ U) p * partialZ g p) / (2 * wardDet U p)

theorem wardD1_def (U g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wardD1 U g p = (-partialZ (partialZ U) p * partialRho g p +
      partialZ (partialRho U) p * partialZ g p) / (2 * wardDet U p) := rfl

theorem wardD2_def (U g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wardD2 U g p = (-p.1 * partialZ (partialRho U) p * partialRho g p -
      p.1 * partialZ (partialZ U) p * partialZ g p) / (2 * wardDet U p) := rfl

theorem wardD1_const (U : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : wardD1 U (fun _ ↦ c) p = 0 := by
  simp [wardD1_def, partialRho_def, partialZ_def]

theorem wardD2_const (U : ℝ × ℝ → ℝ) (c : ℝ) (p : ℝ × ℝ) : wardD2 U (fun _ ↦ c) p = 0 := by
  simp [wardD2_def, partialRho_def, partialZ_def]

private lemma partials_fst_sq (p : ℝ × ℝ) :
    partialRho (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 2 * p.1 ∧
      partialZ (fun q : ℝ × ℝ ↦ q.1 ^ 2) p = 0 :=
  ⟨by rw [partialRho_def]; simp [pow_one], by rw [partialZ_def]; exact deriv_const p.2 (p.1 ^ 2)⟩

theorem wardD1_fst_sq (U : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hdet : wardDet U p ≠ 0) :
    wardD1 U (fun q ↦ q.1 ^ 2) p = -p.1 * partialZ (partialZ U) p / wardDet U p := by
  rw [wardD1_def, (partials_fst_sq p).1, (partials_fst_sq p).2]; field_simp [hdet]; ring

theorem wardD2_fst_sq (U : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hdet : wardDet U p ≠ 0) :
    wardD2 U (fun q ↦ q.1 ^ 2) p = -p.1 ^ 2 * partialZ (partialRho U) p / wardDet U p := by
  rw [wardD2_def, (partials_fst_sq p).1, (partials_fst_sq p).2]; field_simp [hdet]; ring

theorem wardD1_log_fst_sq (U : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hdet : wardDet U p ≠ 0) :
    wardD1 U (fun q ↦ Real.log (q.1 ^ 2)) p = -partialZ (partialZ U) p / (p.1 * wardDet U p) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [← funext axisymmetricLogPot_def, wardD1_def, partialRho_axisymmetricLogPot hp,
    partialZ_axisymmetricLogPot]; field_simp [hp1.ne', hdet]; ring

theorem wardD2_log_fst_sq (U : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hdet : wardDet U p ≠ 0) :
    wardD2 U (fun q ↦ Real.log (q.1 ^ 2)) p = -partialZ (partialRho U) p / wardDet U p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [← funext axisymmetricLogPot_def, wardD2_def, partialRho_axisymmetricLogPot hp,
    partialZ_axisymmetricLogPot]; field_simp [hp1.ne', hdet]; ring

private lemma fderiv_of_wardCoord_localInverse {U : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {q₀ w : ℝ × ℝ} (hU : ContDiffAt ℝ 2 U (Ψ q₀)) (hp₀ : (Ψ q₀).1 ≠ 0)
    (hharm : axisymmetricLaplacian U (Ψ q₀) = 0) (hdet : wardDet U (Ψ q₀) ≠ 0)
    (hΨ : DifferentiableAt ℝ Ψ q₀) (hinv : ∀ᶠ q in 𝓝 q₀, wardCoord U (Ψ q) = q) :
    fderiv ℝ Ψ q₀ w =
      ((-partialZ (partialZ U) (Ψ q₀) * w.1 -
          (Ψ q₀).1 * partialZ (partialRho U) (Ψ q₀) * w.2) / (2 * wardDet U (Ψ q₀)),
       (partialZ (partialRho U) (Ψ q₀) * w.1 -
          (Ψ q₀).1 * partialZ (partialZ U) (Ψ q₀) * w.2) / (2 * wardDet U (Ψ q₀))) := by
  have hdw := differentiableAt_wardCoord hU
  have hev : (wardCoord U ∘ Ψ) =ᶠ[𝓝 q₀] id := hinv
  have hid := ((hdw.hasFDerivAt.comp q₀ hΨ.hasFDerivAt).congr_of_eventuallyEq hev.symm).unique
    (hasFDerivAt_id q₀)
  have hcomp : fderiv ℝ (wardCoord U) (Ψ q₀) (fderiv ℝ Ψ q₀ w) = w := by
    simpa using congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ ↦ L w) hid
  set v := fderiv ℝ Ψ q₀ w
  rw [fderiv_wardCoord_apply hU hp₀ hharm, Prod.mk.injEq] at hcomp
  obtain ⟨h1, h2⟩ := hcomp
  have hdet' := wardDet_def U (Ψ q₀)
  ext <;> dsimp only <;> field_simp [hdet]
  · linear_combination -partialZ (partialZ U) (Ψ q₀) * h1 -
      (Ψ q₀).1 * partialZ (partialRho U) (Ψ q₀) * h2 + 2 * v.1 * hdet'
  · linear_combination partialZ (partialRho U) (Ψ q₀) * h1 -
      (Ψ q₀).1 * partialZ (partialZ U) (Ψ q₀) * h2 + 2 * v.2 * hdet'

/-- Chain rule for $\partial_\rho(g \circ \Psi)(q_0)$ along a local inverse of `wardCoord U`. -/
theorem partialRho_comp_of_wardCoord_localInverse {U g : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {p₀ q₀ : ℝ × ℝ} (hU : ContDiffAt ℝ 2 U p₀) (hp₀ : p₀.1 ≠ 0)
    (hharm : axisymmetricLaplacian U p₀ = 0) (hdet : wardDet U p₀ ≠ 0)
    (hg : DifferentiableAt ℝ g p₀) (hΨ : DifferentiableAt ℝ Ψ q₀) (hΨ₀ : Ψ q₀ = p₀)
    (hinv : ∀ᶠ q in 𝓝 q₀, wardCoord U (Ψ q) = q) :
    partialRho (g ∘ Ψ) q₀ = wardD1 U g p₀ := by
  subst hΨ₀; rw [partialRho_of_hasFDerivAt (hg.hasFDerivAt.comp q₀ hΨ.hasFDerivAt),
    ContinuousLinearMap.comp_apply, fderiv_apply_eq_partials hg,
    fderiv_of_wardCoord_localInverse hU hp₀ hharm hdet hΨ hinv, wardD1_def]; ring

/-- Chain rule for $\partial_z(g \circ \Psi)(q_0)$ along a local right-inverse of `wardCoord U`. -/
theorem partialZ_comp_of_wardCoord_localInverse {U g : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ}
    {p₀ q₀ : ℝ × ℝ} (hU : ContDiffAt ℝ 2 U p₀) (hp₀ : p₀.1 ≠ 0)
    (hharm : axisymmetricLaplacian U p₀ = 0) (hdet : wardDet U p₀ ≠ 0)
    (hg : DifferentiableAt ℝ g p₀) (hΨ : DifferentiableAt ℝ Ψ q₀) (hΨ₀ : Ψ q₀ = p₀)
    (hinv : ∀ᶠ q in 𝓝 q₀, wardCoord U (Ψ q) = q) :
    partialZ (g ∘ Ψ) q₀ = wardD2 U g p₀ := by
  subst hΨ₀; rw [partialZ_of_hasFDerivAt (hg.hasFDerivAt.comp q₀ hΨ.hasFDerivAt),
    ContinuousLinearMap.comp_apply, fderiv_apply_eq_partials hg,
    fderiv_of_wardCoord_localInverse hU hp₀ hharm hdet hΨ hinv, wardD2_def]; ring

private lemma contDiffAt_wardDet {m n : ℕ∞ω} {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ n U p) (hmn : m + 2 ≤ n) : ContDiffAt ℝ m (wardDet U) p := by
  have hm2 : (m + 1) + 1 ≤ n := by
    calc (m + 1) + 1 = m + 2 := by rw [add_assoc]; norm_num
      _ ≤ n := hmn
  rw [funext (wardDet_def U)]
  exact (contDiffAt_fst.div_const (4 : ℝ)).mul
    (((contDiffAt_partialZ (contDiffAt_partialZ hU hm2) le_rfl).pow 2).add
      ((contDiffAt_partialZ (contDiffAt_partialRho hU hm2) le_rfl).pow 2))

private lemma contDiffAt_wardD1 {U g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 3 U p) (hg : ContDiffAt ℝ 2 g p) (hdet : wardDet U p ≠ 0) :
    ContDiffAt ℝ 1 (wardD1 U g) p := by
  rw [funext (wardD1_def U g)]
  exact ((((contDiffAt_partialZ (m := 1) (contDiffAt_partialZ (m := 2) hU (by norm_num))
      (by norm_num)).neg.mul (contDiffAt_partialRho (m := 1) hg (by norm_num))).add
    ((contDiffAt_partialZ (m := 1) (contDiffAt_partialRho (m := 2) hU (by norm_num))
      (by norm_num)).mul (contDiffAt_partialZ (m := 1) hg (by norm_num)))).div
    (contDiffAt_const.mul (contDiffAt_wardDet (m := 1) hU (by norm_num)))
    (mul_ne_zero two_ne_zero hdet))

private lemma contDiffAt_wardD2 {U g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 3 U p) (hg : ContDiffAt ℝ 2 g p) (hdet : wardDet U p ≠ 0) :
    ContDiffAt ℝ 1 (wardD2 U g) p := by
  rw [funext (wardD2_def U g)]
  exact (((contDiffAt_fst.neg.mul (contDiffAt_partialZ (m := 1)
      (contDiffAt_partialRho (m := 2) hU (by norm_num)) (by norm_num))).mul
      (contDiffAt_partialRho (m := 1) hg (by norm_num))).sub
    ((contDiffAt_fst.mul (contDiffAt_partialZ (m := 1)
      (contDiffAt_partialZ (m := 2) hU (by norm_num)) (by norm_num))).mul
      (contDiffAt_partialZ (m := 1) hg (by norm_num)))).div
    (contDiffAt_const.mul (contDiffAt_wardDet (m := 1) hU (by norm_num)))
    (mul_ne_zero two_ne_zero hdet)

private lemma nhds_wardCoord_localInverse
    {U g : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ q₀ : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hp₀ : p₀ ∈ Ω) (hdet : wardDet U p₀ ≠ 0) (hg : ContDiffAt ℝ 2 g p₀)
    (hΨ : ContDiffAt ℝ 1 Ψ q₀) (hΨ₀ : Ψ q₀ = p₀)
    (hinv : ∀ᶠ q in 𝓝 q₀, wardCoord U (Ψ q) = q) :
    ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 2 U (Ψ q) ∧ (Ψ q).1 ≠ 0 ∧ axisymmetricLaplacian U (Ψ q) = 0 ∧
      wardDet U (Ψ q) ≠ 0 ∧ DifferentiableAt ℝ g (Ψ q) ∧ DifferentiableAt ℝ Ψ q ∧
      (∀ᶠ r in 𝓝 q, wardCoord U (Ψ r) = r) := by
  have hΨ_cont : Tendsto Ψ (𝓝 q₀) (𝓝 p₀) := hΨ₀ ▸ hΨ.continuousAt.tendsto
  have hdet_cont := (contDiffAt_wardDet (m := 0) (hU.contDiffAt (hΩ.mem_nhds hp₀))
    (by norm_num)).continuousAt
  filter_upwards [hΨ_cont.eventually (hΩ.mem_nhds hp₀),
    hΨ_cont.eventually (hdet_cont.eventually_ne hdet),
    hΨ_cont.eventually (hg.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)),
    hΨ.eventually (by simp : (1 : ℕ∞ω) ≠ ∞), hinv.eventually_nhds] with q hqΩ hqd hqg hqΨ hqi
  exact ⟨(hU.contDiffAt (hΩ.mem_nhds hqΩ)).of_le (by norm_num),
    ((mem_meridionalHalfPlane_iff _).mp (hΩsub hqΩ)).ne',
    (isAxisymmetricHarmonicOn_iff U Ω).mp hharm _ hqΩ, hqd,
    hqg.differentiableAt (by norm_num), hqΨ.differentiableAt one_ne_zero, hqi⟩

/-- Second-order chain rule $\partial_{\rho\rho}(g \circ \Psi)(q_0) = D_\xi(D_\xi g)(p_0)$ along a
local $C^1$ right-inverse $\Psi$ of `wardCoord U`. -/
theorem partialRho_partialRho_comp_of_wardCoord_localInverse
    {U g : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ q₀ : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hp₀ : p₀ ∈ Ω) (hdet : wardDet U p₀ ≠ 0) (hg : ContDiffAt ℝ 2 g p₀)
    (hΨ : ContDiffAt ℝ 1 Ψ q₀) (hΨ₀ : Ψ q₀ = p₀)
    (hinv : ∀ᶠ q in 𝓝 q₀, wardCoord U (Ψ q) = q) :
    partialRho (partialRho (g ∘ Ψ)) q₀ = wardD1 U (wardD1 U g) p₀ := by
  have hUp3 := hU.contDiffAt (hΩ.mem_nhds hp₀)
  rw [partialRho_congr_nhds ((nhds_wardCoord_localInverse hΩ hΩsub hU hharm hp₀ hdet hg hΨ hΨ₀
    hinv).mono fun _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
      partialRho_comp_of_wardCoord_localInverse h1 h2 h3 h4 h5 h6 rfl h7)]
  exact partialRho_comp_of_wardCoord_localInverse (hUp3.of_le (by norm_num))
    ((mem_meridionalHalfPlane_iff _).mp (hΩsub hp₀)).ne'
    ((isAxisymmetricHarmonicOn_iff U Ω).mp hharm _ hp₀) hdet
    ((contDiffAt_wardD1 hUp3 hg hdet).differentiableAt one_ne_zero)
    (hΨ.differentiableAt one_ne_zero) hΨ₀ hinv

/-- Second-order chain rule $\partial_{zz}(g \circ \Psi)(q_0) = D_{x_2}(D_{x_2} g)(p_0)$ along a
local $C^1$ right-inverse $\Psi$ of `wardCoord U`. -/
theorem partialZ_partialZ_comp_of_wardCoord_localInverse
    {U g : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ q₀ : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hp₀ : p₀ ∈ Ω) (hdet : wardDet U p₀ ≠ 0) (hg : ContDiffAt ℝ 2 g p₀)
    (hΨ : ContDiffAt ℝ 1 Ψ q₀) (hΨ₀ : Ψ q₀ = p₀)
    (hinv : ∀ᶠ q in 𝓝 q₀, wardCoord U (Ψ q) = q) :
    partialZ (partialZ (g ∘ Ψ)) q₀ = wardD2 U (wardD2 U g) p₀ := by
  have hUp3 := hU.contDiffAt (hΩ.mem_nhds hp₀)
  rw [partialZ_congr_nhds ((nhds_wardCoord_localInverse hΩ hΩsub hU hharm hp₀ hdet hg hΨ hΨ₀
    hinv).mono fun _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦
      partialZ_comp_of_wardCoord_localInverse h1 h2 h3 h4 h5 h6 rfl h7)]
  exact partialZ_comp_of_wardCoord_localInverse (hUp3.of_le (by norm_num))
    ((mem_meridionalHalfPlane_iff _).mp (hΩsub hp₀)).ne'
    ((isAxisymmetricHarmonicOn_iff U Ω).mp hharm _ hp₀) hdet
    ((contDiffAt_wardD2 hUp3 hg hdet).differentiableAt one_ne_zero)
    (hΨ.differentiableAt one_ne_zero) hΨ₀ hinv

/-- **Exact Ward–Toda identity**: for any $C^3$ function $U$ on open $\Omega \subseteq \{\rho > 0\}$
at $p \in \Omega$ with $\Delta(p) \neq 0$, $D_\xi(D_\xi(\rho^2))(p) +
D_{x_2}(D_{x_2}(\log \rho^2))(p) =
-\frac{\partial_{\rho z} U(p)}{2 \Delta(p)^2}\,\partial_z(\rho\,\Delta_{\mathrm{ax}} U)(p)$. -/
theorem ward_reducedToda_eq_neg_mul_partialZ_laplacian
    {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane) (hU : ContDiffOn ℝ 3 U Ω)
    (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) :
    wardD1 U (wardD1 U (fun q ↦ q.1 ^ 2)) p +
      wardD2 U (wardD2 U (fun q ↦ Real.log (q.1 ^ 2))) p =
      -(partialZ (partialRho U) p / (2 * wardDet U p ^ 2)) *
        partialZ (fun q ↦ q.1 * axisymmetricLaplacian U q) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩsub hp)
  have hUp3 : ContDiffAt ℝ 3 U p := hU.contDiffAt (hΩ.mem_nhds hp)
  have hdet_cont := (contDiffAt_wardDet (m := 0) hUp3 (by norm_num)).continuousAt
  have hA := (contDiffAt_partialZ (m := 1)
    (contDiffAt_partialZ (m := 2) hUp3 (by norm_num)) (by norm_num)).differentiableAt one_ne_zero
  have hB := (contDiffAt_partialZ (m := 1)
    (contDiffAt_partialRho (m := 2) hUp3 (by norm_num)) (by norm_num)).differentiableAt one_ne_zero
  have hD := (contDiffAt_wardDet (m := 1) hUp3 (by norm_num)).differentiableAt one_ne_zero
  have hev1 : wardD1 U (fun q ↦ q.1 ^ 2) =ᶠ[𝓝 p]
      fun q ↦ -q.1 * partialZ (partialZ U) q / wardDet U q :=
    (hdet_cont.eventually_ne hdet).mono fun _ hq ↦ wardD1_fst_sq U hq
  have hev2 : wardD2 U (fun q ↦ Real.log (q.1 ^ 2)) =ᶠ[𝓝 p]
      fun q ↦ -partialZ (partialRho U) q / wardDet U q := by
    filter_upwards [hΩ.mem_nhds hp, hdet_cont.eventually_ne hdet] with q hqΩ hqd
    exact wardD2_log_fst_sq U (hΩsub hqΩ) hqd
  have hr1 := (partialRho_congr_nhds hev1).trans ((partialRho_def _ p).trans
    (((hasDerivAt_id' p.1).fun_neg.fun_mul (hasDerivAt_partialRho_slice hA)).fun_div
      (hasDerivAt_partialRho_slice hD) hdet).deriv)
  have hz1 := (partialZ_congr_nhds hev1).trans ((partialZ_def _ p).trans
    (((hasDerivAt_partialZ_slice hA).const_mul (-p.1)).fun_div
      (hasDerivAt_partialZ_slice hD) hdet).deriv)
  have hr2 := (partialRho_congr_nhds hev2).trans ((partialRho_def _ p).trans
    ((hasDerivAt_partialRho_slice hB).fun_neg.fun_div
      (hasDerivAt_partialRho_slice hD) hdet).deriv)
  have hz2 := (partialZ_congr_nhds hev2).trans ((partialZ_def _ p).trans
    ((hasDerivAt_partialZ_slice hB).fun_neg.fun_div (hasDerivAt_partialZ_slice hD) hdet).deriv)
  have hr_det : partialRho (wardDet U) p =
      (1 / 4) * (partialZ (partialZ U) p ^ 2 + partialZ (partialRho U) p ^ 2) +
        (p.1 / 2) * (partialZ (partialZ U) p * partialRho (partialZ (partialZ U)) p +
          partialZ (partialRho U) p * partialRho (partialZ (partialRho U)) p) := by
    rw [partialRho_def]; dsimp only [wardDet]
    have hdm := (((hasDerivAt_id' p.1).div_const (4 : ℝ)).fun_mul
      (((hasDerivAt_partialRho_slice hA).fun_mul (hasDerivAt_partialRho_slice hA)).fun_add
        ((hasDerivAt_partialRho_slice hB).fun_mul (hasDerivAt_partialRho_slice hB)))).deriv
    simp only [sq] at *; rw [hdm]; ring
  have hcomm_A : partialRho (partialZ (partialZ U)) p = partialZ (partialZ (partialRho U)) p :=
    (partialRho_partialZ_comm (contDiffAt_partialZ (m := 2) hUp3 (by norm_num))).trans
      (partialZ_congr_nhds (((hUp3.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).eventually
        (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hq ↦ partialRho_partialZ_comm hq))
  have hcomm_B : partialRho (partialZ (partialRho U)) p = partialZ (partialRho (partialRho U)) p :=
    partialRho_partialZ_comm (contDiffAt_partialRho (m := 2) hUp3 (by norm_num))
  have hz_lap : partialZ (fun q ↦ q.1 * axisymmetricLaplacian U q) p =
      p.1 * partialZ (partialRho (partialRho U)) p + partialZ (partialRho U) p +
        p.1 * partialZ (partialZ (partialZ U)) p := by
    have hev_lap : (fun z ↦ p.1 * axisymmetricLaplacian U (p.1, z)) =
        fun z ↦ p.1 * partialRho (partialRho U) (p.1, z) + partialRho U (p.1, z) +
          p.1 * partialZ (partialZ U) (p.1, z) := funext fun _ ↦ by
      rw [axisymmetricLaplacian_def]; field_simp [hp1.ne']
    have hUrr := (contDiffAt_partialRho (m := 1) (contDiffAt_partialRho (m := 2) hUp3
      (by norm_num)) (by norm_num)).differentiableAt one_ne_zero
    have hUr := (contDiffAt_partialRho (m := 2) hUp3 (by norm_num)).differentiableAt (by norm_num)
    rw [partialZ_def, hev_lap]
    exact ((((hasDerivAt_partialZ_slice hUrr).const_mul p.1).fun_add
      (hasDerivAt_partialZ_slice hUr)).fun_add
      ((hasDerivAt_partialZ_slice hA).const_mul p.1)).deriv
  rw [wardD1_def, wardD2_def, hr1, hz1, hr2, hz2, hr_det, hz_lap, hcomm_A, hcomm_B]
  field_simp [hdet]; rw [wardDet_def]; ring

/-- **Ward Bäcklund Theorem (operator form)**: if $U$ is $C^3$ and axisymmetric harmonic on an open
set $\Omega \subseteq \{\rho > 0\}$, then $(e^u)_{\xi\xi} + u_{x_2 x_2} = 0$ holds at every
$p \in \Omega$ with $\Delta(p) \neq 0$, where $u = \log(\rho^2)$. -/
theorem ward_reducedToda_eq_zero {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) :
    wardD1 U (wardD1 U (fun q ↦ q.1 ^ 2)) p +
      wardD2 U (wardD2 U (fun q ↦ Real.log (q.1 ^ 2))) p = 0 := by
  rw [ward_reducedToda_eq_neg_mul_partialZ_laplacian hΩ hΩsub hU hp hdet]
  have hev : (fun q ↦ q.1 * axisymmetricLaplacian U q) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hp) fun q hq ↦ by
      dsimp only; rw [(isAxisymmetricHarmonicOn_iff U Ω).mp hharm q hq, mul_zero]
  rw [partialZ_congr_nhds hev]; simp [partialZ_def]

/-- **Ward Bäcklund Theorem (coordinate PDE form)**: for any local $C^1$ right-inverse $\Psi$ of
`wardCoord U` around $q_0 = \mathrm{wardCoord}\,U(p_0)$, $u := (\log \rho^2) \circ \Psi$ satisfies
$\partial_{\rho\rho}(e^u)(q_0) + \partial_{zz} u(q_0) = 0$. -/
theorem reducedToda_comp_localInverse_eq_zero
    {U : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p₀ q₀ : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hp₀ : p₀ ∈ Ω) (hdet : wardDet U p₀ ≠ 0)
    (hΨ : ContDiffAt ℝ 1 Ψ q₀) (hΨ₀ : Ψ q₀ = p₀)
    (hinv : ∀ᶠ q in 𝓝 q₀, wardCoord U (Ψ q) = q) :
    let u : ℝ × ℝ → ℝ := (fun r ↦ Real.log (r.1 ^ 2)) ∘ Ψ
    partialRho (partialRho (fun q ↦ Real.exp (u q))) q₀ + partialZ (partialZ u) q₀ = 0 := by
  intro u
  have hΨ_cont : Tendsto Ψ (𝓝 q₀) (𝓝 p₀) := hΨ₀ ▸ hΨ.continuousAt.tendsto
  have hev_exp : (fun q ↦ Real.exp (u q)) =ᶠ[𝓝 q₀] (fun r : ℝ × ℝ ↦ r.1 ^ 2) ∘ Ψ :=
    (hΨ_cont.eventually (hΩ.mem_nhds hp₀)).mono fun _ hqΩ ↦
      Real.exp_log (sq_pos_of_pos ((mem_meridionalHalfPlane_iff _).mp (hΩsub hqΩ)))
  have hcd_log : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ Real.log (r.1 ^ 2)) p₀ := by
    rw [← funext axisymmetricLogPot_def]
    exact (contDiffOn_axisymmetricLogPot 2).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds (hΩsub hp₀))
  rw [partialRho_congr_nhds (hev_exp.eventually_nhds.mono fun _ hq ↦ partialRho_congr_nhds hq),
    partialRho_partialRho_comp_of_wardCoord_localInverse hΩ hΩsub hU hharm hp₀ hdet
      (contDiff_fst.pow 2).contDiffAt hΨ hΨ₀ hinv,
    partialZ_partialZ_comp_of_wardCoord_localInverse hΩ hΩsub hU hharm hp₀ hdet hcd_log hΨ hΨ₀ hinv]
  exact ward_reducedToda_eq_zero hΩ hΩsub hU hharm hp₀ hdet

/-! ### 2. Harmark–Tod metric coefficients, LeBrun–Toda system, and homogeneities -/

private lemma wardD1_congr_nhds {U f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (heq : f =ᶠ[𝓝 p] g) :
    wardD1 U f p = wardD1 U g p := by
  rw [wardD1_def, partialRho_congr_nhds heq, partialZ_congr_nhds heq, wardD1_def]

private lemma wardD2_congr_nhds {U f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (heq : f =ᶠ[𝓝 p] g) :
    wardD2 U f p = wardD2 U g p := by
  rw [wardD2_def, partialRho_congr_nhds heq, partialZ_congr_nhds heq, wardD2_def]

private lemma wardD1_const_mul (U : ℝ × ℝ → ℝ) (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wardD1 U (fun q ↦ c * f q) p = c * wardD1 U f p := by
  rw [wardD1_def, partialRho_const_mul, partialZ_const_mul, wardD1_def]; ring

private lemma wardD2_const_mul (U : ℝ × ℝ → ℝ) (c : ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wardD2 U (fun q ↦ c * f q) p = c * wardD2 U f p := by
  rw [wardD2_def, partialRho_const_mul, partialZ_const_mul, wardD2_def]; ring

private lemma wardD1_add {U f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    wardD1 U (fun q ↦ f q + g q) p = wardD1 U f p + wardD1 U g p := by
  rw [wardD1_def, partialRho_fun_add hf hg, partialZ_fun_add hf hg, wardD1_def, wardD1_def]; ring

private lemma wardD2_add {U f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    wardD2 U (fun q ↦ f q + g q) p = wardD2 U f p + wardD2 U g p := by
  rw [wardD2_def, partialRho_fun_add hf hg, partialZ_fun_add hf hg, wardD2_def, wardD2_def]; ring

private lemma wardD1_mul {U f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    wardD1 U (fun q ↦ f q * g q) p = wardD1 U f p * g p + f p * wardD1 U g p := by
  rw [wardD1_def, partialRho_mul hf hg, partialZ_mul hf hg, wardD1_def, wardD1_def]; ring

private lemma wardD2_mul {U f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    wardD2 U (fun q ↦ f q * g q) p = wardD2 U f p * g p + f p * wardD2 U g p := by
  rw [wardD2_def, partialRho_mul hf hg, partialZ_mul hf hg, wardD2_def, wardD2_def]; ring

private lemma wardD1_wardCoord_fst {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hp : p.1 ≠ 0) (hharm : axisymmetricLaplacian U p = 0)
    (hdet : wardDet U p ≠ 0) : wardD1 U (fun q ↦ (wardCoord U q).1) p = 1 := by
  rw [wardD1_def, partialRho_wardCoord_fst hU hp hharm, partialZ_wardCoord_fst]
  field_simp [hdet]; rw [wardDet_def]; ring

private lemma wardD2_wardCoord_fst {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hp : p.1 ≠ 0) (hharm : axisymmetricLaplacian U p = 0) :
    wardD2 U (fun q ↦ (wardCoord U q).1) p = 0 := by
  rw [wardD2_def, partialRho_wardCoord_fst hU hp hharm, partialZ_wardCoord_fst]; ring

private lemma wardD1_wardCoord_snd {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hU : ContDiffAt ℝ 2 U p) :
    wardD1 U (fun q ↦ (wardCoord U q).2) p = 0 := by
  rw [wardD1_def, partialRho_wardCoord_snd hU, partialZ_wardCoord_snd]; ring

private lemma wardD2_wardCoord_snd {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U p) (hdet : wardDet U p ≠ 0) :
    wardD2 U (fun q ↦ (wardCoord U q).2) p = 1 := by
  rw [wardD2_def, partialRho_wardCoord_snd hU, partialZ_wardCoord_snd]
  field_simp [hdet]; rw [wardDet_def]; ring

private lemma sum_sq_partials_ne_zero_of_wardDet_ne_zero {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hdet : wardDet U p ≠ 0) : partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2 ≠ 0 :=
  fun h0 ↦ hdet (by rw [wardDet_def, add_comm, h0, mul_zero])

/-- Harmark–Tod metric coefficient $V = -\frac{1}{k}\bigl(\rho\,\partial_\rho U +
(\partial_\rho U)^2 \partial_{zz} U / ((\partial_{\rho z} U)^2 + (\partial_{zz} U)^2)\bigr)$. -/
def todMetricV (k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / k) * (p.1 * partialRho U p + partialRho U p ^ 2 * partialZ (partialZ U) p /
    (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2))

/-- Harmark–Tod conformal factor $e^{2\nu} = \frac{1}{4} V \rho^2 ((\partial_{\rho z} U)^2 +
(\partial_{zz} U)^2)$. -/
def todExpTwoNu (k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 4) * todMetricV k U p * p.1 ^ 2 *
    (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2)

/-- Harmark–Tod twist potential $F = -\frac{1}{k}\bigl(-\rho (\partial_\rho U)^2
\partial_{\rho z} U / ((\partial_{\rho z} U)^2 + (\partial_{zz} U)^2) + \rho^2 \partial_z U +
2 H\bigr)$. -/
def todTwistF (k : ℝ) (U H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / k) * (-p.1 * partialRho U p ^ 2 * partialZ (partialRho U) p /
    (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) +
    p.1 ^ 2 * partialZ U p + 2 * H p)

theorem todMetricV_def (k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todMetricV k U p = -(1 / k) * (p.1 * partialRho U p +
      partialRho U p ^ 2 * partialZ (partialZ U) p /
        (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2)) := rfl

theorem todExpTwoNu_def (k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todExpTwoNu k U p = (1 / 4) * todMetricV k U p * p.1 ^ 2 *
      (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) := rfl

theorem todTwistF_def (k : ℝ) (U H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todTwistF k U H p = -(1 / k) * (-p.1 * partialRho U p ^ 2 * partialZ (partialRho U) p /
      (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) +
      p.1 ^ 2 * partialZ U p + 2 * H p) := rfl

theorem todExpTwoNu_eq_mul_wardDet (k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todExpTwoNu k U p = todMetricV k U p * p.1 * wardDet U p := by
  rw [todExpTwoNu_def, wardDet_def]; ring

/-- Equivalence of `todMetricV` with $V = \frac{1}{k}(-2\xi + \xi^2\,D_\xi(\log \rho^2))$. -/
theorem todMetricV_eq_wardCoord (k : ℝ) {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hdet : wardDet U p ≠ 0) :
    todMetricV k U p = (1 / k) * (-2 * (wardCoord U p).1 +
      (wardCoord U p).1 ^ 2 * wardD1 U (fun q ↦ Real.log (q.1 ^ 2)) p) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hsum := sum_sq_partials_ne_zero_of_wardDet_ne_zero hdet
  rw [todMetricV_def, wardCoord_fst, wardD1_log_fst_sq U hp hdet]
  field_simp [hp1.ne', hdet, hsum]; rw [wardDet_def]; ring

/-- Pushforward derivative $D_\xi H$ of an axisymmetric harmonic conjugate $H$ of $U$. -/
theorem wardD1_of_isAxisymmetricConjugateOn {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hconj : IsAxisymmetricConjugateOn U H Ω) (hp : p ∈ Ω) :
    wardD1 U H p = (p.1 / (2 * wardDet U p)) *
      (partialRho U p * partialZ (partialRho U) p + partialZ U p * partialZ (partialZ U) p) := by
  obtain ⟨h1, h2⟩ := (isAxisymmetricConjugateOn_iff U H Ω).mp hconj p hp
  rw [wardD1_def, h1, h2]; ring

/-- Pushforward derivative $D_{x_2} H$ of an axisymmetric harmonic conjugate $H$ of $U$. -/
theorem wardD2_of_isAxisymmetricConjugateOn {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hconj : IsAxisymmetricConjugateOn U H Ω) (hp : p ∈ Ω) :
    wardD2 U H p = -(p.1 ^ 2 / (2 * wardDet U p)) *
      (partialRho U p * partialZ (partialZ U) p - partialZ U p * partialZ (partialRho U) p) := by
  obtain ⟨h1, h2⟩ := (isAxisymmetricConjugateOn_iff U H Ω).mp hconj p hp
  rw [wardD2_def, h1, h2]; ring

theorem wardD1_eq_wardCoord_of_isAxisymmetricConjugateOn {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hΩsub : Ω ⊆ meridionalHalfPlane) (hconj : IsAxisymmetricConjugateOn U H Ω)
    (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) :
    wardD1 U H p = -(wardCoord U p).1 * wardD2 U (fun q ↦ Real.log (q.1 ^ 2)) p +
      (wardCoord U p).2 * wardD1 U (fun q ↦ q.1 ^ 2) p := by
  rw [wardD1_of_isAxisymmetricConjugateOn hconj hp, wardCoord_fst, wardCoord_snd,
    wardD2_log_fst_sq U (hΩsub hp) hdet, wardD1_fst_sq U hdet]; field_simp [hdet]

theorem wardD2_eq_wardCoord_of_isAxisymmetricConjugateOn {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hconj : IsAxisymmetricConjugateOn U H Ω) (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) :
    wardD2 U H p = (wardCoord U p).1 * wardD1 U (fun q ↦ q.1 ^ 2) p +
      (wardCoord U p).2 * wardD2 U (fun q ↦ q.1 ^ 2) p := by
  rw [wardD2_of_isAxisymmetricConjugateOn hconj hp, wardCoord_fst, wardCoord_snd,
    wardD1_fst_sq U hdet, wardD2_fst_sq U hdet]; field_simp [hdet]; ring

/-- Equivalence of `todTwistF` with Tod's formula
$F = -\frac{1}{k}\bigl(\xi^2\,D_{x_2}(\log \rho^2) - 2 x_2 \rho^2 + 2 H\bigr)$. -/
theorem todTwistF_eq_wardCoord (k : ℝ) (U H : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hdet : wardDet U p ≠ 0) :
    todTwistF k U H p =
      -(1 / k) * ((wardCoord U p).1 ^ 2 * wardD2 U (fun q ↦ Real.log (q.1 ^ 2)) p -
        2 * (wardCoord U p).2 * p.1 ^ 2 + 2 * H p) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hsum := sum_sq_partials_ne_zero_of_wardDet_ne_zero hdet
  rw [todTwistF_def, wardCoord_fst, wardCoord_snd, wardD2_log_fst_sq U hp hdet]
  field_simp [hp1.ne', hdet, hsum]; rw [wardDet_def]; ring

private lemma comm_firstOrder_op {a₁ b₁ a₂ b₂ f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ha₁ : DifferentiableAt ℝ a₁ p) (hb₁ : DifferentiableAt ℝ b₁ p)
    (ha₂ : DifferentiableAt ℝ a₂ p) (hb₂ : DifferentiableAt ℝ b₂ p) (hf : ContDiffAt ℝ 2 f p) :
    let D₁ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun g q ↦ a₁ q * partialRho g q + b₁ q * partialZ g q
    let D₂ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ := fun g q ↦ a₂ q * partialRho g q + b₂ q * partialZ g q
    D₁ (D₂ f) p - D₂ (D₁ f) p =
      (D₁ a₂ p - D₂ a₁ p) * partialRho f p + (D₁ b₂ p - D₂ b₁ p) * partialZ f p := by
  intro D₁ D₂
  have hfr := (contDiffAt_partialRho (m := 1) hf (by norm_num)).differentiableAt one_ne_zero
  have hfz := (contDiffAt_partialZ (m := 1) hf (by norm_num)).differentiableAt one_ne_zero
  have hexp (a b : ℝ × ℝ → ℝ) (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
      partialRho (fun q ↦ a q * partialRho f q + b q * partialZ f q) p =
        partialRho a p * partialRho f p + a p * partialRho (partialRho f) p +
          (partialRho b p * partialZ f p + b p * partialRho (partialZ f) p) ∧
      partialZ (fun q ↦ a q * partialRho f q + b q * partialZ f q) p =
        partialZ a p * partialRho f p + a p * partialZ (partialRho f) p +
          (partialZ b p * partialZ f p + b p * partialZ (partialZ f) p) :=
    ⟨by rw [partialRho_fun_add (ha.fun_mul hfr) (hb.fun_mul hfz), partialRho_mul ha hfr,
          partialRho_mul hb hfz],
     by rw [partialZ_fun_add (ha.fun_mul hfr) (hb.fun_mul hfz), partialZ_mul ha hfr,
          partialZ_mul hb hfz]⟩
  obtain ⟨hr1, hz1⟩ := hexp a₁ b₁ ha₁ hb₁
  obtain ⟨hr2, hz2⟩ := hexp a₂ b₂ ha₂ hb₂
  dsimp only [D₁, D₂]; rw [hr2, hz2, hr1, hz1, partialRho_partialZ_comm hf]; ring

/-- Commutativity $D_\xi(D_{x_2} g)(p) = D_{x_2}(D_\xi g)(p)$ of the Ward pushforward operators
when $U$ is $C^3$ and axisymmetric harmonic on $\Omega$. -/
theorem wardD1_wardD2_comm {U g : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) (hg : ContDiffAt ℝ 2 g p) :
    wardD1 U (wardD2 U g) p = wardD2 U (wardD1 U g) p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp (hΩsub hp)
  have hUp3 : ContDiffAt ℝ 3 U p := hU.contDiffAt (hΩ.mem_nhds hp)
  have hUzz := contDiffAt_partialZ (m := 1) (contDiffAt_partialZ (m := 2) hUp3 (by norm_num))
    (by norm_num)
  have hUrz := contDiffAt_partialZ (m := 1) (contDiffAt_partialRho (m := 2) hUp3 (by norm_num))
    (by norm_num)
  have hd_cd := contDiffAt_wardDet (m := 1) hUp3 (by norm_num)
  have h2d : 2 * wardDet U p ≠ 0 := mul_ne_zero two_ne_zero hdet
  have h2d_cd := (contDiffAt_const (c := (2 : ℝ))).mul hd_cd
  let a₁ : ℝ × ℝ → ℝ := fun q ↦ -partialZ (partialZ U) q / (2 * wardDet U q)
  let b₁ : ℝ × ℝ → ℝ := fun q ↦ partialZ (partialRho U) q / (2 * wardDet U q)
  let a₂ : ℝ × ℝ → ℝ := fun q ↦ -q.1 * partialZ (partialRho U) q / (2 * wardDet U q)
  let b₂ : ℝ × ℝ → ℝ := fun q ↦ -q.1 * partialZ (partialZ U) q / (2 * wardDet U q)
  have ha₁ : DifferentiableAt ℝ a₁ p := (hUzz.neg.div h2d_cd h2d).differentiableAt one_ne_zero
  have hb₁ : DifferentiableAt ℝ b₁ p := (hUrz.div h2d_cd h2d).differentiableAt one_ne_zero
  have ha₂ : DifferentiableAt ℝ a₂ p :=
    ((contDiffAt_fst.neg.mul hUrz).div h2d_cd h2d).differentiableAt one_ne_zero
  have hb₂ : DifferentiableAt ℝ b₂ p :=
    ((contDiffAt_fst.neg.mul hUzz).div h2d_cd h2d).differentiableAt one_ne_zero
  have hD1_fn (f : ℝ × ℝ → ℝ) : wardD1 U f = fun q ↦ a₁ q * partialRho f q + b₁ q * partialZ f q :=
    funext fun q ↦ by dsimp only [a₁, b₁]; rw [wardD1_def]; ring
  have hD2_fn (f : ℝ × ℝ → ℝ) : wardD2 U f = fun q ↦ a₂ q * partialRho f q + b₂ q * partialZ f q :=
    funext fun q ↦ by dsimp only [a₂, b₂]; rw [wardD2_def]; ring
  have hD1_pt (f : ℝ × ℝ → ℝ) : a₁ p * partialRho f p + b₁ p * partialZ f p = wardD1 U f p :=
    (congrFun (hD1_fn f) p).symm
  have hD2_pt (f : ℝ × ℝ → ℝ) : a₂ p * partialRho f p + b₂ p * partialZ f p = wardD2 U f p :=
    (congrFun (hD2_fn f) p).symm
  have hcomm (f : ℝ × ℝ → ℝ) (hf : ContDiffAt ℝ 2 f p) :
      wardD1 U (wardD2 U f) p - wardD2 U (wardD1 U f) p =
        (wardD1 U a₂ p - wardD2 U a₁ p) * partialRho f p +
          (wardD1 U b₂ p - wardD2 U b₁ p) * partialZ f p := by
    have hc := comm_firstOrder_op ha₁ hb₁ ha₂ hb₂ hf; dsimp only at hc
    rwa [← hD2_fn, ← hD1_fn, hD1_pt, hD2_pt, hD1_pt, hD2_pt, hD1_pt, hD2_pt] at hc
  have hξ_cd : ContDiffAt ℝ 2 (fun q ↦ (wardCoord U q).1) p :=
    (contDiffAt_const.mul contDiffAt_fst).mul (contDiffAt_partialRho (m := 2) hUp3 (by norm_num))
  have hx₂_cd : ContDiffAt ℝ 2 (fun q ↦ (wardCoord U q).2) p :=
    contDiffAt_const.mul (contDiffAt_partialZ (m := 2) hUp3 (by norm_num))
  have hnhds : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 U q ∧ q.1 ≠ 0 ∧ axisymmetricLaplacian U q = 0 ∧
      wardDet U q ≠ 0 := by
    filter_upwards [hΩ.mem_nhds hp, hd_cd.continuousAt.eventually_ne hdet] with q hqΩ hqd
    exact ⟨(hU.contDiffAt (hΩ.mem_nhds hqΩ)).of_le (by norm_num),
      ((mem_meridionalHalfPlane_iff q).mp (hΩsub hqΩ)).ne',
      (isAxisymmetricHarmonicOn_iff U Ω).mp hharm q hqΩ, hqd⟩
  have heq1 : (wardD1 U a₂ p - wardD2 U a₁ p) * partialRho (fun q ↦ (wardCoord U q).1) p +
      (wardD1 U b₂ p - wardD2 U b₁ p) * partialZ (fun q ↦ (wardCoord U q).1) p = 0 := by
    rw [← hcomm _ hξ_cd,
      wardD1_congr_nhds (hnhds.mono fun _ hq ↦ wardD2_wardCoord_fst hq.1 hq.2.1 hq.2.2.1),
      wardD2_congr_nhds (hnhds.mono fun _ hq ↦ wardD1_wardCoord_fst hq.1 hq.2.1 hq.2.2.1 hq.2.2.2),
      wardD1_const, wardD2_const, sub_zero]
  have heq2 : (wardD1 U a₂ p - wardD2 U a₁ p) * partialRho (fun q ↦ (wardCoord U q).2) p +
      (wardD1 U b₂ p - wardD2 U b₁ p) * partialZ (fun q ↦ (wardCoord U q).2) p = 0 := by
    rw [← hcomm _ hx₂_cd,
      wardD1_congr_nhds (hnhds.mono fun _ hq ↦ wardD2_wardCoord_snd hq.1 hq.2.2.2),
      wardD2_congr_nhds (hnhds.mono fun _ hq ↦ wardD1_wardCoord_snd hq.1),
      wardD1_const, wardD2_const, sub_zero]
  have hdet_jac := partialRho_wardCoord_fst_mul_partialZ_snd_sub
    (hUp3.of_le (by norm_num)) hp1.ne' ((isAxisymmetricHarmonicOn_iff U Ω).mp hharm p hp)
  have hc₁ : wardD1 U a₂ p - wardD2 U a₁ p = 0 := mul_right_cancel₀ hdet <| by
    linear_combination partialZ (fun q ↦ (wardCoord U q).2) p * heq1 -
      partialZ (fun q ↦ (wardCoord U q).1) p * heq2 - (wardD1 U a₂ p - wardD2 U a₁ p) * hdet_jac
  have hc₂ : wardD1 U b₂ p - wardD2 U b₁ p = 0 := mul_right_cancel₀ hdet <| by
    linear_combination -partialRho (fun q ↦ (wardCoord U q).2) p * heq1 +
      partialRho (fun q ↦ (wardCoord U q).1) p * heq2 - (wardD1 U b₂ p - wardD2 U b₁ p) * hdet_jac
  have hcg := hcomm g hg; rw [hc₁, hc₂] at hcg; linarith

private lemma wardD_todTwistF_parts (k : ℝ) {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hH : DifferentiableAt ℝ H p) (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) :
    wardD1 U (todTwistF k U H) p =
      -(1 / k) * (2 * (wardCoord U p).1 * wardD2 U (fun q ↦ Real.log (q.1 ^ 2)) p +
        (wardCoord U p).1 ^ 2 * wardD1 U (wardD2 U (fun q ↦ Real.log (q.1 ^ 2))) p -
        2 * (wardCoord U p).2 * wardD1 U (fun q ↦ q.1 ^ 2) p + 2 * wardD1 U H p) ∧
    wardD2 U (todTwistF k U H) p =
      -(1 / k) * ((wardCoord U p).1 ^ 2 * wardD2 U (wardD2 U (fun q ↦ Real.log (q.1 ^ 2))) p -
        2 * p.1 ^ 2 - 2 * (wardCoord U p).2 * wardD2 U (fun q ↦ q.1 ^ 2) p + 2 * wardD2 U H p) ∧
    wardD2 U (todMetricV k U) p =
      (1 / k) * ((wardCoord U p).1 ^ 2 * wardD2 U (wardD1 U (fun q ↦ Real.log (q.1 ^ 2))) p) := by
  have hp_half : p ∈ meridionalHalfPlane := hΩsub hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp_half
  have hUp3 : ContDiffAt ℝ 3 U p := hU.contDiffAt (hΩ.mem_nhds hp)
  have hUp2 : ContDiffAt ℝ 2 U p := hUp3.of_le (by norm_num)
  have hharm_p := (isAxisymmetricHarmonicOn_iff U Ω).mp hharm p hp
  have hd_cont := (contDiffAt_wardDet (m := 0) hUp3 (by norm_num)).continuousAt
  let u : ℝ × ℝ → ℝ := fun q ↦ Real.log (q.1 ^ 2)
  have hu_cd : ContDiffAt ℝ 2 u p := by
    change ContDiffAt ℝ 2 (fun q ↦ Real.log (q.1 ^ 2)) p; rw [← funext axisymmetricLogPot_def]
    exact (contDiffOn_axisymmetricLogPot 2).contDiffAt (isOpen_meridionalHalfPlane.mem_nhds hp_half)
  have hξ : DifferentiableAt ℝ (fun q ↦ (wardCoord U q).1) p :=
    differentiableAt_fst.comp p (differentiableAt_wardCoord hUp2)
  have hx₂ : DifferentiableAt ℝ (fun q ↦ (wardCoord U q).2) p :=
    differentiableAt_snd.comp p (differentiableAt_wardCoord hUp2)
  have hξ2 : DifferentiableAt ℝ (fun q ↦ (wardCoord U q).1 ^ 2) p := by
    simpa only [sq] using hξ.fun_mul hξ
  have hr2 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2) p := by
    simpa only [sq] using differentiableAt_fst.fun_mul differentiableAt_fst
  have hD1u := (contDiffAt_wardD1 hUp3 hu_cd hdet).differentiableAt one_ne_zero
  have hD2u := (contDiffAt_wardD2 hUp3 hu_cd hdet).differentiableAt one_ne_zero
  have hevF : todTwistF k U H =ᶠ[𝓝 p] fun q ↦ -(1 / k) * (((wardCoord U q).1 ^ 2 * wardD2 U u q +
      (-2 * (wardCoord U q).2) * q.1 ^ 2) + 2 * H q) := by
    filter_upwards [hΩ.mem_nhds hp, hd_cont.eventually_ne hdet] with q hqΩ hqd
    rw [todTwistF_eq_wardCoord k U H (hΩsub hqΩ) hqd]; ring
  have hevV : todMetricV k U =ᶠ[𝓝 p]
      fun q ↦ (1 / k) * (-2 * (wardCoord U q).1 + (wardCoord U q).1 ^ 2 * wardD1 U u q) := by
    filter_upwards [hΩ.mem_nhds hp, hd_cont.eventually_ne hdet] with q hqΩ hqd
    exact todMetricV_eq_wardCoord k (hΩsub hqΩ) hqd
  have hξ2_D1 : wardD1 U (fun q ↦ (wardCoord U q).1 ^ 2) p = 2 * (wardCoord U p).1 := by
    have h := wardD1_mul (U := U) hξ hξ; simp only [← sq] at h
    rw [h, wardD1_wardCoord_fst hUp2 hp1.ne' hharm_p hdet]; ring
  have hξ2_D2 : wardD2 U (fun q ↦ (wardCoord U q).1 ^ 2) p = 0 := by
    have h := wardD2_mul (U := U) hξ hξ; simp only [← sq] at h
    rw [h, wardD2_wardCoord_fst hUp2 hp1.ne' hharm_p]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [wardD1_congr_nhds hevF, wardD1_const_mul,
      wardD1_add ((hξ2.fun_mul hD2u).fun_add ((hx₂.const_mul (-2)).fun_mul hr2)) (hH.const_mul 2),
      wardD1_add (hξ2.fun_mul hD2u) ((hx₂.const_mul (-2)).fun_mul hr2),
      wardD1_mul hξ2 hD2u, wardD1_mul (hx₂.const_mul (-2)) hr2,
      wardD1_const_mul U (-2) (fun q ↦ (wardCoord U q).2), wardD1_const_mul U 2 H,
      hξ2_D1, wardD1_wardCoord_snd hUp2]; dsimp only [u]; ring
  · rw [wardD2_congr_nhds hevF, wardD2_const_mul,
      wardD2_add ((hξ2.fun_mul hD2u).fun_add ((hx₂.const_mul (-2)).fun_mul hr2)) (hH.const_mul 2),
      wardD2_add (hξ2.fun_mul hD2u) ((hx₂.const_mul (-2)).fun_mul hr2),
      wardD2_mul hξ2 hD2u, wardD2_mul (hx₂.const_mul (-2)) hr2,
      wardD2_const_mul U (-2) (fun q ↦ (wardCoord U q).2), wardD2_const_mul U 2 H,
      hξ2_D2, wardD2_wardCoord_snd hUp2 hdet]; dsimp only [u]; ring
  · rw [wardD2_congr_nhds hevV, wardD2_const_mul,
      wardD2_add (hξ.const_mul (-2)) (hξ2.fun_mul hD1u), wardD2_const_mul,
      wardD2_wardCoord_fst hUp2 hp1.ne' hharm_p, wardD2_mul hξ2 hD1u, hξ2_D2]
    dsimp only [u]; ring

/-- **First twist compatibility PDE**: $D_\xi F_{k, U, H}(p) = -D_{x_2} V_{k, U}(p)$ for a $C^3$
axisymmetric harmonic function $U$ with conjugate $H$ on open $\Omega \subseteq \{\rho > 0\}$. -/
theorem wardD1_todTwistF_eq_neg_wardD2_todMetricV (k : ℝ) {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hconj : IsAxisymmetricConjugateOn U H Ω) (hH : DifferentiableAt ℝ H p)
    (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) :
    wardD1 U (todTwistF k U H) p = -wardD2 U (todMetricV k U) p := by
  have hu_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Real.log (q.1 ^ 2)) p := by
    rw [← funext axisymmetricLogPot_def]
    exact (contDiffOn_axisymmetricLogPot 2).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds (hΩsub hp))
  obtain ⟨h1, _, h3⟩ := wardD_todTwistF_parts k hΩ hΩsub hU hharm hH hp hdet
  rw [h1, h3, wardD1_eq_wardCoord_of_isAxisymmetricConjugateOn hΩsub hconj hp hdet,
    wardD1_wardD2_comm hΩ hΩsub hU hharm hp hdet hu_cd]; ring

/-- **Second twist compatibility PDE**: for a $C^3$ axisymmetric harmonic function $U$ with
conjugate $H$ on open $\Omega \subseteq \{\rho > 0\}$, $D_{x_2} F_{k, U, H} =
-\frac{1}{k}\bigl(\xi^2\,D_{x_2}(D_{x_2}(\log \rho^2)) - 2\rho^2 +
2\xi\,\rho^2\,D_\xi(\log \rho^2)\bigr)$. -/
theorem wardD2_todTwistF_eq (k : ℝ) {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU : ContDiffOn ℝ 3 U Ω) (hharm : IsAxisymmetricHarmonicOn U Ω)
    (hconj : IsAxisymmetricConjugateOn U H Ω) (hH : DifferentiableAt ℝ H p)
    (hp : p ∈ Ω) (hdet : wardDet U p ≠ 0) :
    wardD2 U (todTwistF k U H) p =
      -(1 / k) * ((wardCoord U p).1 ^ 2 * wardD2 U (wardD2 U (fun q ↦ Real.log (q.1 ^ 2))) p -
        2 * p.1 ^ 2 +
        2 * (wardCoord U p).1 * p.1 ^ 2 * wardD1 U (fun q ↦ Real.log (q.1 ^ 2)) p) := by
  have hp_half : p ∈ meridionalHalfPlane := hΩsub hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp_half
  rw [(wardD_todTwistF_parts k hΩ hΩsub hU hharm hH hp hdet).2.1,
    wardD2_eq_wardCoord_of_isAxisymmetricConjugateOn hconj hp hdet,
    wardD1_fst_sq U hdet, wardD1_log_fst_sq U hp_half hdet]
  field_simp [hp1.ne', hdet]; ring

theorem todMetricV_eq_one_div_mul (k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todMetricV k U p = (1 / k) * todMetricV 1 U p := by rw [todMetricV_def, todMetricV_def]; ring

theorem todExpTwoNu_eq_one_div_mul (k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todExpTwoNu k U p = (1 / k) * todExpTwoNu 1 U p := by
  rw [todExpTwoNu_def, todExpTwoNu_def, todMetricV_eq_one_div_mul]; ring

theorem todTwistF_eq_one_div_mul (k : ℝ) (U H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todTwistF k U H p = (1 / k) * todTwistF 1 U H p := by rw [todTwistF_def, todTwistF_def]; ring

theorem todMetricV_mul_left (c k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todMetricV (c * k) U p = c⁻¹ * todMetricV k U p := by
  rw [todMetricV_def, todMetricV_def]; field_simp

theorem todExpTwoNu_mul_left (c k : ℝ) (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todExpTwoNu (c * k) U p = c⁻¹ * todExpTwoNu k U p := by
  rw [todExpTwoNu_def, todExpTwoNu_def, todMetricV_mul_left]; ring

theorem todTwistF_mul_left (c k : ℝ) (U H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    todTwistF (c * k) U H p = c⁻¹ * todTwistF k U H p := by
  rw [todTwistF_def, todTwistF_def]; field_simp

/-- Affine-radial meridional transformation $h_{a, b}(\rho, z) = (|a| \rho, a z + b)$. -/
def todAffineMap (a b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (|a| * p.1, a * p.2 + b)

theorem todAffineMap_def (a b : ℝ) (p : ℝ × ℝ) :
    todAffineMap a b p = (|a| * p.1, a * p.2 + b) := rfl

@[simp, grind =] theorem todAffineMap_fst (a b : ℝ) (p : ℝ × ℝ) :
    (todAffineMap a b p).1 = |a| * p.1 := rfl

@[simp, grind =] theorem todAffineMap_snd (a b : ℝ) (p : ℝ × ℝ) :
    (todAffineMap a b p).2 = a * p.2 + b := rfl

private lemma partialRho_comp_todAffineMap (f : ℝ × ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) :
    partialRho (fun q ↦ f (todAffineMap a b q)) p = |a| * partialRho f (todAffineMap a b p) := by
  simpa [partialRho_def, todAffineMap_def] using
    deriv_comp_mul_left (|a|) (fun r ↦ f (r, a * p.2 + b)) p.1

private lemma partialZ_comp_todAffineMap (f : ℝ × ℝ → ℝ) (a b : ℝ) (p : ℝ × ℝ) :
    partialZ (fun q ↦ f (todAffineMap a b q)) p = a * partialZ f (todAffineMap a b p) := by
  rw [partialZ_def]
  have h1 := deriv_comp_mul_left a (fun w ↦ f (|a| * p.1, w + b)) p.2
  have h2 := deriv_comp_add_const (fun w ↦ f (|a| * p.1, w)) b (a * p.2)
  dsimp only [todAffineMap] at h1 h2 ⊢; rw [h1, h2, smul_eq_mul, partialZ_def]

private lemma partials_scale_comp_todAffineMap (U : ℝ × ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (p : ℝ × ℝ) :
    let W : ℝ × ℝ → ℝ := fun q ↦ |a|⁻¹ * U (todAffineMap a b q)
    partialRho W p = partialRho U (todAffineMap a b p) ∧
      partialZ W p = (|a|⁻¹ * a) * partialZ U (todAffineMap a b p) ∧
      partialRho (partialRho W) p = |a| * partialRho (partialRho U) (todAffineMap a b p) ∧
      partialZ (partialRho W) p = a * partialZ (partialRho U) (todAffineMap a b p) ∧
      partialZ (partialZ W) p = |a| * partialZ (partialZ U) (todAffineMap a b p) := by
  intro W
  have ha_abs : |a| ≠ 0 := (abs_pos.mpr ha).ne'
  have hr_fn : partialRho W = fun q ↦ partialRho U (todAffineMap a b q) := funext fun q ↦ by
    dsimp only [W]
    rw [partialRho_const_mul, partialRho_comp_todAffineMap, inv_mul_cancel_left₀ ha_abs]
  have hz_fn : partialZ W = fun q ↦ (|a|⁻¹ * a) * partialZ U (todAffineMap a b q) := funext fun q ↦
    by dsimp only [W]; rw [partialZ_const_mul, partialZ_comp_todAffineMap, mul_assoc]
  refine ⟨congrFun hr_fn p, congrFun hz_fn p, by rw [hr_fn, partialRho_comp_todAffineMap],
    by rw [hr_fn, partialZ_comp_todAffineMap], ?_⟩
  rw [hz_fn, partialZ_const_mul, partialZ_comp_todAffineMap]
  rcases lt_or_gt_of_ne ha with hn | hp'
  · rw [abs_of_neg hn]; field_simp [ha]
  · rw [abs_of_pos hp']; field_simp [ha]

theorem axisymmetricLaplacian_comp_todAffineMap (U : ℝ × ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (p : ℝ × ℝ) :
    axisymmetricLaplacian (fun q ↦ |a|⁻¹ * U (todAffineMap a b q)) p =
      |a| * axisymmetricLaplacian U (todAffineMap a b p) := by
  have ha_abs : |a| ≠ 0 := (abs_pos.mpr ha).ne'
  obtain ⟨hr, _, hrr, _, hzz⟩ := partials_scale_comp_todAffineMap U ha b p
  rw [axisymmetricLaplacian_def, hrr, hzz, hr, axisymmetricLaplacian_def, todAffineMap_fst]
  by_cases hp0 : p.1 = 0
  · simp [hp0]; ring
  · field_simp [ha_abs, hp0]

theorem IsAxisymmetricHarmonicOn.comp_todAffineMap {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) (hU : IsAxisymmetricHarmonicOn U Ω) :
    IsAxisymmetricHarmonicOn (fun q ↦ |a|⁻¹ * U (todAffineMap a b q))
      {p | todAffineMap a b p ∈ Ω} := fun p hp ↦ by
  rw [axisymmetricLaplacian_comp_todAffineMap U ha b p,
    (isAxisymmetricHarmonicOn_iff U Ω).mp hU _ hp, mul_zero]

theorem IsAxisymmetricConjugateOn.comp_todAffineMap {U H : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) (h : IsAxisymmetricConjugateOn U H Ω) :
    IsAxisymmetricConjugateOn (fun q ↦ |a|⁻¹ * U (todAffineMap a b q))
      (fun q ↦ (a * |a|)⁻¹ * H (todAffineMap a b q)) {p | todAffineMap a b p ∈ Ω} := by
  intro p hp
  have ha_abs : |a| ≠ 0 := (abs_pos.mpr ha).ne'
  obtain ⟨h1, h2⟩ := (isAxisymmetricConjugateOn_iff U H Ω).mp h (todAffineMap a b p) hp
  obtain ⟨hrU, hzU, _, _, _⟩ := partials_scale_comp_todAffineMap U ha b p
  rw [hrU, hzU, partialRho_const_mul, partialRho_comp_todAffineMap,
    partialZ_const_mul, partialZ_comp_todAffineMap, h1, h2, todAffineMap_fst]
  exact ⟨by field_simp [ha, ha_abs]; rw [sq_abs], by field_simp [ha, ha_abs]⟩

/-- Affine-radial homogeneity of `todMetricV` for $a \neq 0$. -/
theorem todMetricV_comp_todAffineMap (k : ℝ) (U : ℝ × ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (p : ℝ × ℝ) :
    todMetricV k (fun q ↦ |a|⁻¹ * U (todAffineMap a b q)) p =
      |a|⁻¹ * todMetricV k U (todAffineMap a b p) := by
  have ha_abs : |a| ≠ 0 := (abs_pos.mpr ha).ne'
  obtain ⟨hr, _, _, hrz, hzz⟩ := partials_scale_comp_todAffineMap U ha b p
  rw [todMetricV_def, hrz, hzz, hr, todMetricV_def, todAffineMap_fst,
    mul_pow, mul_pow, ← sq_abs a, ← mul_add, div_mul_eq_div_div]
  have hcancel : partialRho U (todAffineMap a b p) ^ 2 *
      (|a| * partialZ (partialZ U) (todAffineMap a b p)) / |a| ^ 2 =
      |a|⁻¹ * (partialRho U (todAffineMap a b p) ^ 2 *
        partialZ (partialZ U) (todAffineMap a b p)) := by field_simp [ha_abs]
  rw [hcancel]; field_simp [ha_abs]

/-- Affine-radial homogeneity of `todExpTwoNu` for $a \neq 0$. -/
theorem todExpTwoNu_comp_todAffineMap (k : ℝ) (U : ℝ × ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (p : ℝ × ℝ) :
    todExpTwoNu k (fun q ↦ |a|⁻¹ * U (todAffineMap a b q)) p =
      |a|⁻¹ * todExpTwoNu k U (todAffineMap a b p) := by
  obtain ⟨_, _, _, hrz, hzz⟩ := partials_scale_comp_todAffineMap U ha b p
  rw [todExpTwoNu_def, todMetricV_comp_todAffineMap k U ha b p, hrz, hzz, todExpTwoNu_def,
    todAffineMap_fst, mul_pow, mul_pow, mul_pow, sq_abs]; ring

/-- Affine-radial homogeneity of `todTwistF` for $a \neq 0$. -/
theorem todTwistF_comp_todAffineMap (k : ℝ) (U H : ℝ × ℝ → ℝ) {a : ℝ} (ha : a ≠ 0) (b : ℝ)
    (p : ℝ × ℝ) :
    todTwistF k (fun q ↦ |a|⁻¹ * U (todAffineMap a b q))
      (fun q ↦ (a * |a|)⁻¹ * H (todAffineMap a b q)) p =
      (a * |a|)⁻¹ * todTwistF k U H (todAffineMap a b p) := by
  have ha_abs : |a| ≠ 0 := (abs_pos.mpr ha).ne'
  obtain ⟨hr, hz, _, hrz, hzz⟩ := partials_scale_comp_todAffineMap U ha b p
  rw [todTwistF_def, hrz, hzz, hr, hz, todTwistF_def, todAffineMap_fst,
    mul_pow, mul_pow, mul_pow, sq_abs, ← mul_add, div_mul_eq_div_div]
  have hcancel : -p.1 * partialRho U (todAffineMap a b p) ^ 2 *
      (a * partialZ (partialRho U) (todAffineMap a b p)) / a ^ 2 =
      (a * |a|)⁻¹ * (-(|a| * p.1) * partialRho U (todAffineMap a b p) ^ 2 *
        partialZ (partialRho U) (todAffineMap a b p)) := by field_simp [ha, ha_abs]
  rw [hcancel]; field_simp [ha, ha_abs]

/-! ### 3. Barycenter superposition convexity for Tod admissibility -/

private lemma two_mul_le_cross {α₁ α₂ β₁ β₂ γ₁ γ₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (h₁ : α₁ ^ 2 ≤ β₁ * γ₁) (h₂ : α₂ ^ 2 ≤ β₂ * γ₂) :
    2 * α₁ * α₂ ≤ β₁ * γ₂ + β₂ * γ₁ := by
  have hprod : α₁ ^ 2 * α₂ ^ 2 ≤ (β₁ * γ₁) * (β₂ * γ₂) :=
    mul_le_mul h₁ h₂ (sq_nonneg α₂) (mul_nonneg hβ₁ hγ₁)
  have hcsq : (2 * α₁ * α₂) ^ 2 ≤ (β₁ * γ₂ + β₂ * γ₁) ^ 2 := by
    nlinarith [sq_nonneg (β₁ * γ₂ - β₂ * γ₁)]
  have hsum : 0 ≤ β₁ * γ₂ + β₂ * γ₁ := by positivity
  nlinarith [sq_nonneg (β₁ * γ₂ + β₂ * γ₁ - 2 * α₁ * α₂)]

/-- **Quadratic-cone barycenter inequality**: if $\beta_i \ge 0$, $\gamma_i \ge 0$, $a_i \ge 0$, and
$\alpha_i^2 \le \beta_i \gamma_i$ for $i = 1, 2$, then
$(a_1 \alpha_1 + a_2 \alpha_2)^2 \le (a_1 \beta_1 + a_2 \beta_2)(a_1 \gamma_1 + a_2 \gamma_2)$. -/
theorem sq_barycenter_le_mul_barycenter {α₁ α₂ β₁ β₂ γ₁ γ₂ a₁ a₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (h₁ : α₁ ^ 2 ≤ β₁ * γ₁) (h₂ : α₂ ^ 2 ≤ β₂ * γ₂) :
    (a₁ * α₁ + a₂ * α₂) ^ 2 ≤ (a₁ * β₁ + a₂ * β₂) * (a₁ * γ₁ + a₂ * γ₂) := by
  have hcross := two_mul_le_cross hβ₁ hβ₂ hγ₁ hγ₂ h₁ h₂
  linarith [mul_nonneg (sq_nonneg a₁) (sub_nonneg.mpr h₁),
    mul_nonneg (sq_nonneg a₂) (sub_nonneg.mpr h₂),
    mul_nonneg (mul_nonneg ha₁ ha₂) (sub_nonneg.mpr hcross)]

/-- **Strict quadratic-cone barycenter inequality (one strict summand)**: if $\beta_i \ge 0$,
$\gamma_i \ge 0$, $a_1 > 0$, $a_2 \ge 0$, $\alpha_1^2 < \beta_1 \gamma_1$, and
$\alpha_2^2 \le \beta_2 \gamma_2$, then
$(a_1 \alpha_1 + a_2 \alpha_2)^2 < (a_1 \beta_1 + a_2 \beta_2)(a_1 \gamma_1 + a_2 \gamma_2)$. -/
theorem sq_barycenter_lt_mul_barycenter_left {α₁ α₂ β₁ β₂ γ₁ γ₂ a₁ a₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (h₁ : α₁ ^ 2 < β₁ * γ₁) (h₂ : α₂ ^ 2 ≤ β₂ * γ₂) :
    (a₁ * α₁ + a₂ * α₂) ^ 2 < (a₁ * β₁ + a₂ * β₂) * (a₁ * γ₁ + a₂ * γ₂) := by
  have hcross := two_mul_le_cross hβ₁ hβ₂ hγ₁ hγ₂ h₁.le h₂
  linarith [mul_pos (sq_pos_of_pos ha₁) (sub_pos.mpr h₁),
    mul_nonneg (sq_nonneg a₂) (sub_nonneg.mpr h₂),
    mul_nonneg (mul_nonneg ha₁.le ha₂) (sub_nonneg.mpr hcross)]

/-- **Strict quadratic-cone barycenter inequality**: if $\beta_i \ge 0$, $\gamma_i \ge 0$,
$a_1 > 0$, $a_2 > 0$, and $\alpha_i^2 < \beta_i \gamma_i$ for $i = 1, 2$, then
$(a_1 \alpha_1 + a_2 \alpha_2)^2 < (a_1 \beta_1 + a_2 \beta_2)(a_1 \gamma_1 + a_2 \gamma_2)$. -/
theorem sq_barycenter_lt_mul_barycenter {α₁ α₂ β₁ β₂ γ₁ γ₂ a₁ a₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (h₁ : α₁ ^ 2 < β₁ * γ₁) (h₂ : α₂ ^ 2 < β₂ * γ₂) :
    (a₁ * α₁ + a₂ * α₂) ^ 2 < (a₁ * β₁ + a₂ * β₂) * (a₁ * γ₁ + a₂ * γ₂) :=
  sq_barycenter_lt_mul_barycenter_left hβ₁ hβ₂ hγ₁ hγ₂ ha₁ ha₂.le h₁ h₂.le

/-- Pointwise Tod admissibility at $p = (\rho, z)$: $\partial_{zz} U < 0$, $\partial_\rho U > 0$,
and $\rho\,\partial_\rho U + (\partial_\rho U)^2 \partial_{zz} U / ((\partial_{\rho z} U)^2 +
(\partial_{zz} U)^2) < 0$. -/
def IsTodAdmissibleAt (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  partialZ (partialZ U) p < 0 ∧ 0 < partialRho U p ∧
    p.1 * partialRho U p +
      partialRho U p ^ 2 * partialZ (partialZ U) p /
        (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) < 0

theorem isTodAdmissibleAt_def (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsTodAdmissibleAt U p ↔
      partialZ (partialZ U) p < 0 ∧ 0 < partialRho U p ∧
        p.1 * partialRho U p +
          partialRho U p ^ 2 * partialZ (partialZ U) p /
            (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) < 0 := Iff.rfl

/-- Set-wise Tod admissibility predicate on $\Omega \subseteq \mathbb{R}^2$. -/
def IsTodAdmissibleOn (U : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) : Prop := ∀ p ∈ Ω, IsTodAdmissibleAt U p

theorem isTodAdmissibleOn_def (U : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsTodAdmissibleOn U Ω ↔ ∀ p ∈ Ω, IsTodAdmissibleAt U p := Iff.rfl

@[simp, grind =] theorem isTodAdmissibleOn_iff (U : ℝ × ℝ → ℝ) (Ω : Set (ℝ × ℝ)) :
    IsTodAdmissibleOn U Ω ↔ ∀ p ∈ Ω, IsTodAdmissibleAt U p := Iff.rfl

/-- Equivalence of the Tod positivity inequality with the quadratic cone inequality
$(\partial_{\rho z} U)^2 < -\partial_{zz} U(\rho^{-1}\partial_\rho U + \partial_{zz} U)$ on
`meridionalHalfPlane`. -/
theorem todInequality_iff {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) (hzz : partialZ (partialZ U) p < 0) (hr : 0 < partialRho U p) :
    p.1 * partialRho U p +
        partialRho U p ^ 2 * partialZ (partialZ U) p /
          (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) < 0 ↔
      partialZ (partialRho U) p ^ 2 <
        -partialZ (partialZ U) p * (partialRho U p / p.1 + partialZ (partialZ U) p) := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hS : 0 < partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_neg hzz)
  have hstep : p.1 * partialRho U p +
      partialRho U p ^ 2 * partialZ (partialZ U) p /
        (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) < 0 ↔
      partialRho U p ^ 2 * partialZ (partialZ U) p <
        -(p.1 * partialRho U p) * (partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) :=
    ⟨fun h ↦ (div_lt_iff₀ hS).mp (by linarith), fun h ↦ by linarith [(div_lt_iff₀ hS).mpr h]⟩
  rw [hstep]
  have hid : -partialZ (partialZ U) p * (partialRho U p / p.1 + partialZ (partialZ U) p) =
      -(partialRho U p * partialZ (partialZ U) p / p.1) - partialZ (partialZ U) p ^ 2 := by ring
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmul : partialRho U p * partialZ (partialZ U) p / p.1 <
        -(partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) := by
      rw [div_lt_iff₀ hp1]; nlinarith
    linarith [hid]
  · have hmul : partialRho U p * partialZ (partialZ U) p <
        -(partialZ (partialRho U) p ^ 2 + partialZ (partialZ U) p ^ 2) * p.1 := by
      rw [← div_lt_iff₀ hp1]; linarith [hid]
    nlinarith

/-- Quadratic characterization of `IsTodAdmissibleAt` on `meridionalHalfPlane`. -/
theorem isTodAdmissibleAt_iff {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    IsTodAdmissibleAt U p ↔
      partialZ (partialZ U) p < 0 ∧ 0 < partialRho U p ∧
        partialZ (partialRho U) p ^ 2 <
          -partialZ (partialZ U) p * (partialRho U p / p.1 + partialZ (partialZ U) p) := by
  rw [isTodAdmissibleAt_def]
  exact and_congr_right fun hzz ↦ and_congr_right fun hr ↦ todInequality_iff hp hzz hr

namespace IsTodAdmissibleAt
theorem wardDet_pos {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : IsTodAdmissibleAt U p) (hp : p ∈ meridionalHalfPlane) : 0 < wardDet U p :=
  (wardDet_pos_iff U p).mpr ⟨hp, Or.inl h.1.ne⟩

theorem todMetricV_pos {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : IsTodAdmissibleAt U p) {k : ℝ} (hk : 0 < k) : 0 < todMetricV k U p := by
  rw [todMetricV_def]; nlinarith [one_div_pos.mpr hk, h.2.2]

theorem todExpTwoNu_pos {U : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (h : IsTodAdmissibleAt U p) (hp : p ∈ meridionalHalfPlane) {k : ℝ} (hk : 0 < k) :
    0 < todExpTwoNu k U p := by
  rw [todExpTwoNu_eq_mul_wardDet]
  exact mul_pos (mul_pos (h.todMetricV_pos hk) ((mem_meridionalHalfPlane_iff p).mp hp))
    (h.wardDet_pos hp)

/-- Pointwise preservation of `IsTodAdmissibleAt` under positive linear combinations. -/
theorem pos_linear_comb {U₁ U₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane)
    (hU₁ : ContDiffAt ℝ 2 U₁ p) (hU₂ : ContDiffAt ℝ 2 U₂ p)
    (h₁ : IsTodAdmissibleAt U₁ p) (h₂ : IsTodAdmissibleAt U₂ p)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsTodAdmissibleAt (fun q ↦ a₁ * U₁ q + a₂ * U₂ q) p := by
  rw [isTodAdmissibleAt_iff hp] at h₁ h₂ ⊢
  obtain ⟨⟨hzz₁, hr₁, hq₁⟩, ⟨hzz₂, hr₂, hq₂⟩⟩ := And.intro h₁ h₂
  obtain ⟨hrW, _, hrzW, hzzW⟩ := partials_linear_comb hU₁ hU₂ a₁ a₂
  have hγ₁ : 0 ≤ partialRho U₁ p / p.1 + partialZ (partialZ U₁) p := by
    nlinarith [sq_nonneg (partialZ (partialRho U₁) p), neg_pos.mpr hzz₁]
  have hγ₂ : 0 ≤ partialRho U₂ p / p.1 + partialZ (partialZ U₂) p := by
    nlinarith [sq_nonneg (partialZ (partialRho U₂) p), neg_pos.mpr hzz₂]
  have hlt := sq_barycenter_lt_mul_barycenter (neg_pos.mpr hzz₁).le (neg_pos.mpr hzz₂).le
    hγ₁ hγ₂ ha₁ ha₂ hq₁ hq₂
  rw [hzzW, hrW, hrzW]; exact ⟨by nlinarith, by positivity, hlt.trans_eq (by ring)⟩
end IsTodAdmissibleAt

namespace IsTodAdmissibleOn
theorem mono {U : ℝ × ℝ → ℝ} {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (h : IsTodAdmissibleOn U Ω₂) (hsub : Ω₁ ⊆ Ω₂) : IsTodAdmissibleOn U Ω₁ :=
  fun p hp ↦ h p (hsub hp)

theorem translateZ {U : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)} (z₀ : ℝ) (h : IsTodAdmissibleOn U Ω) :
    IsTodAdmissibleOn (fun q ↦ U (q.1, q.2 - z₀)) {p | (p.1, p.2 - z₀) ∈ Ω} := by
  intro p hp
  have hz : partialZ (fun q ↦ U (q.1, q.2 - z₀)) = fun q ↦ partialZ U (q.1, q.2 - z₀) :=
    funext fun q ↦ deriv_comp_sub_const (fun z ↦ U (q.1, z)) z₀ q.2
  have hzz : partialZ (partialZ (fun q ↦ U (q.1, q.2 - z₀))) p =
      partialZ (partialZ U) (p.1, p.2 - z₀) := by
    rw [hz]; exact deriv_comp_sub_const (fun z ↦ partialZ U (p.1, z)) z₀ p.2
  have hrz : partialZ (partialRho (fun q ↦ U (q.1, q.2 - z₀))) p =
      partialZ (partialRho U) (p.1, p.2 - z₀) :=
    deriv_comp_sub_const (fun z ↦ partialRho U (p.1, z)) z₀ p.2
  rw [isTodAdmissibleAt_def, hzz, hrz, show partialRho (fun q ↦ U (q.1, q.2 - z₀)) p =
    partialRho U (p.1, p.2 - z₀) from rfl]
  exact h (p.1, p.2 - z₀) hp

/-- **Superposition convexity (positive linear combinations)**: if $U_1, U_2$ are $C^2$ and
Tod-admissible on an open set $\Omega \subseteq \{\rho > 0\}$, then $a_1 U_1 + a_2 U_2$ is
Tod-admissible on $\Omega$ for all $a_1, a_2 > 0$. -/
theorem pos_linear_comb {U₁ U₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU₁ : ContDiffOn ℝ 2 U₁ Ω) (hU₂ : ContDiffOn ℝ 2 U₂ Ω)
    (h₁ : IsTodAdmissibleOn U₁ Ω) (h₂ : IsTodAdmissibleOn U₂ Ω)
    {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    IsTodAdmissibleOn (fun p ↦ a₁ * U₁ p + a₂ * U₂ p) Ω := fun p hp ↦
  IsTodAdmissibleAt.pos_linear_comb (hΩsub hp) (hU₁.contDiffAt (hΩ.mem_nhds hp))
    (hU₂.contDiffAt (hΩ.mem_nhds hp)) (h₁ p hp) (h₂ p hp) ha₁ ha₂

/-- **Superposition convexity (barycenters)**: if $U_1, U_2$ are $C^2$ and Tod-admissible on an
open set $\Omega \subseteq \{\rho > 0\}$, then $(1 - t) U_1 + t U_2$ is Tod-admissible on $\Omega$
for every $t \in (0, 1)$. -/
theorem convex_comb {U₁ U₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU₁ : ContDiffOn ℝ 2 U₁ Ω) (hU₂ : ContDiffOn ℝ 2 U₂ Ω)
    (h₁ : IsTodAdmissibleOn U₁ Ω) (h₂ : IsTodAdmissibleOn U₂ Ω)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    IsTodAdmissibleOn (fun p ↦ (1 - t) * U₁ p + t * U₂ p) Ω :=
  pos_linear_comb hΩ hΩsub hU₁ hU₂ h₁ h₂ (sub_pos.mpr ht1) ht0

theorem todMetricV_pos_of_pos_linear_comb {U₁ U₂ : ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hU₁ : ContDiffOn ℝ 2 U₁ Ω) (hU₂ : ContDiffOn ℝ 2 U₂ Ω)
    (h₁ : IsTodAdmissibleOn U₁ Ω) (h₂ : IsTodAdmissibleOn U₂ Ω)
    {a₁ a₂ k : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hk : 0 < k) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    0 < todMetricV k (fun q ↦ a₁ * U₁ q + a₂ * U₂ q) p :=
  (pos_linear_comb hΩ hΩsub hU₁ hU₂ h₁ h₂ ha₁ ha₂ p hp).todMetricV_pos hk

/-- **Finite positive superposition**: any nonempty finite sum $\sum_{i \in s} a_i U_i$ with
$a_i > 0$ of $C^2$ Tod-admissible potentials on an open set $\Omega \subseteq \{\rho > 0\}$ is
Tod-admissible on $\Omega$. -/
theorem sum {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {a : ι → ℝ} {U : ι → ℝ × ℝ → ℝ}
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩsub : Ω ⊆ meridionalHalfPlane)
    (hcd : ∀ i ∈ s, ContDiffOn ℝ 2 (U i) Ω)
    (ha : ∀ i ∈ s, 0 < a i) (hU : ∀ i ∈ s, IsTodAdmissibleOn (U i) Ω) :
    IsTodAdmissibleOn (fun p ↦ ∑ i ∈ s, a i * U i p) Ω := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    have hm := Finset.mem_singleton_self i
    simpa [show (fun p ↦ a i * U i p) = fun p ↦ (a i / 2) * U i p + (a i / 2) * U i p from
      funext fun _ ↦ by ring] using
      pos_linear_comb hΩ hΩsub (hcd i hm) (hcd i hm) (hU i hm) (hU i hm)
        (half_pos (ha i hm)) (half_pos (ha i hm))
  | cons i t hit _ ih =>
    have hcd_sum : ContDiffOn ℝ 2 (fun p ↦ ∑ j ∈ t, a j * U j p) Ω :=
      ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul (hcd j (Finset.mem_cons_of_mem hj))
    have hadm_sum := ih (fun j hj ↦ hcd j (Finset.mem_cons_of_mem hj))
      (fun j hj ↦ ha j (Finset.mem_cons_of_mem hj)) (fun j hj ↦ hU j (Finset.mem_cons_of_mem hj))
    simpa only [Finset.sum_cons hit, one_mul] using
      pos_linear_comb hΩ hΩsub (hcd i (Finset.mem_cons_self i t)) hcd_sum
        (hU i (Finset.mem_cons_self i t)) hadm_sum (ha i (Finset.mem_cons_self i t)) zero_lt_one
end IsTodAdmissibleOn

/-! ### 4. Taub-NUT generating family and `[Nontrivial]` admissibility witnesses -/

/-- Taub-NUT axisymmetric harmonic potential $U_n(\rho, z) = U_0(\rho, z) + 2 n \log(\rho^2)$. -/
def taubNutPot (n : ℝ) (p : ℝ × ℝ) : ℝ := axisymmetricAsympPot p + 2 * n * axisymmetricLogPot p

/-- Harmonic conjugate $H_n(\rho, z) = H_0(\rho, z) + 4 n z$ of `taubNutPot n`. -/
def taubNutConj (n : ℝ) (p : ℝ × ℝ) : ℝ := axisymmetricAsympConj p + 2 * n * axisymmetricLogConj p

theorem taubNutPot_def (n : ℝ) (p : ℝ × ℝ) :
    taubNutPot n p = axisymmetricAsympPot p + 2 * n * axisymmetricLogPot p := rfl

theorem taubNutConj_def (n : ℝ) (p : ℝ × ℝ) :
    taubNutConj n p = axisymmetricAsympConj p + 2 * n * axisymmetricLogConj p := rfl

theorem contDiffOn_taubNutPot (n : ℝ) (m : ℕ∞ω) :
    ContDiffOn ℝ m (taubNutPot n) meridionalHalfPlane :=
  (contDiffOn_axisymmetricAsympPot m).add (contDiffOn_const.mul (contDiffOn_axisymmetricLogPot m))

theorem isAxisymmetricHarmonicOn_taubNutPot (n : ℝ) :
    IsAxisymmetricHarmonicOn (taubNutPot n) meridionalHalfPlane := by
  rw [show taubNutPot n = axisymmetricAsympPot + (2 * n) • axisymmetricLogPot from
    funext fun _ ↦ by simp [taubNutPot_def, smul_eq_mul, mul_assoc]]
  exact isAxisymmetricHarmonicOn_axisymmetricAsympPot.add
    (fun _ hp ↦ (contDiffOn_axisymmetricAsympPot 2).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp))
    (fun _ hp ↦ (contDiffOn_const.mul (contDiffOn_axisymmetricLogPot 2)).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp))
    (isAxisymmetricHarmonicOn_axisymmetricLogPot.smul (2 * n))

theorem isAxisymmetricConjugateOn_taubNutPot (n : ℝ) :
    IsAxisymmetricConjugateOn (taubNutPot n) (taubNutConj n) meridionalHalfPlane := by
  rw [show taubNutPot n = axisymmetricAsympPot + (2 * n) • axisymmetricLogPot from
      funext fun _ ↦ by simp [taubNutPot_def, smul_eq_mul, mul_assoc],
    show taubNutConj n = axisymmetricAsympConj + (2 * n) • axisymmetricLogConj from
      funext fun _ ↦ by simp [taubNutConj_def, smul_eq_mul, mul_assoc]]
  exact isAxisymmetricConjugateOn_axisymmetricAsympPot.add
    (fun _ hp ↦ ((contDiffOn_axisymmetricAsympPot 1).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero)
    (fun _ hp ↦ ((contDiffOn_const.mul (contDiffOn_axisymmetricLogPot 1)).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero)
    (fun _ hp ↦ ((contDiffOn_axisymmetricAsympConj 1).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hp)).differentiableAt one_ne_zero)
    (fun _ _ ↦ (contDiff_const.mul (contDiff_axisymmetricLogConj 1)).contDiffAt.differentiableAt
      one_ne_zero)
    (isAxisymmetricConjugateOn_axisymmetricLogPot.smul (2 * n))

private lemma partials_taubNutPot (n : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (taubNutPot n) p = 2 * (meridionalRadius p + 2 * n) / p.1 ∧
      partialZ (taubNutPot n) p = -2 * Real.log ((meridionalRadius p + p.2) / p.1) ∧
      partialZ (partialRho (taubNutPot n)) p = 2 * p.2 / (p.1 * meridionalRadius p) ∧
      partialZ (partialZ (taubNutPot n)) p = -2 / meridionalRadius p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hnhds := isOpen_meridionalHalfPlane.mem_nhds hp
  obtain ⟨hr, hz, hrz, hzz⟩ := partials_linear_comb
    ((contDiffOn_axisymmetricAsympPot 2).contDiffAt hnhds)
    ((contDiffOn_axisymmetricLogPot 2).contDiffAt hnhds) 1 (2 * n)
  have hrz_log : partialZ (partialRho axisymmetricLogPot) p = 0 := by
    rw [partialZ_congr_nhds (Filter.eventually_of_mem hnhds fun _ hq ↦
      partialRho_axisymmetricLogPot hq), partialZ_def]; exact deriv_const p.2 (2 / p.1)
  have hzz_log : partialZ (partialZ axisymmetricLogPot) p = 0 := by
    rw [funext partialZ_axisymmetricLogPot, partialZ_def]; exact deriv_const p.2 0
  rw [show taubNutPot n = fun q ↦ 1 * axisymmetricAsympPot q + (2 * n) * axisymmetricLogPot q from
    funext fun _ ↦ by simp [taubNutPot_def]]
  exact ⟨by rw [hr, partialRho_axisymmetricAsympPot hp, partialRho_axisymmetricLogPot hp]
            field_simp [hp1.ne'],
    by rw [hz, partialZ_axisymmetricAsympPot hp, partialZ_axisymmetricLogPot]; ring,
    by rw [hrz, partialZ_partialRho_axisymmetricAsympPot hp, hrz_log]; ring,
    by rw [hzz, partialZ_partialZ_axisymmetricAsympPot hp, hzz_log]; ring⟩

private lemma sum_sq_partials_taubNutPot (n : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (partialRho (taubNutPot n)) p ^ 2 + partialZ (partialZ (taubNutPot n)) p ^ 2 =
      4 / p.1 ^ 2 := by
  obtain ⟨_, _, hrz, hzz⟩ := partials_taubNutPot n hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [hrz, hzz]; field_simp [hp1.ne', hR.ne']; linarith [meridionalRadius_sq p]

/-- Exact Taub-NUT metric potential $V_{4n, U_n} = 1 + 2n / R$ for $n \neq 0$. -/
theorem todMetricV_taubNutPot {n : ℝ} (hn : n ≠ 0) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    todMetricV (4 * n) (taubNutPot n) p = 1 + 2 * n / meridionalRadius p := by
  obtain ⟨hr, _, _, hzz⟩ := partials_taubNutPot n hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [todMetricV_def, sum_sq_partials_taubNutPot n hp, hr, hzz]
  field_simp [hn, hp1.ne', hR.ne']; ring

/-- Exact Taub-NUT conformal factor $e^{2\nu_{4n, U_n}} = 1 + 2n / R$ for $n \neq 0$. -/
theorem todExpTwoNu_taubNutPot {n : ℝ} (hn : n ≠ 0) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    todExpTwoNu (4 * n) (taubNutPot n) p = 1 + 2 * n / meridionalRadius p := by
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  rw [todExpTwoNu_def, todMetricV_taubNutPot hn hp, sum_sq_partials_taubNutPot n hp]
  field_simp [hp1.ne']

/-- Exact Taub-NUT twist potential $F_{4n, U_n, H_n} = 2 n z / R$ for $n \neq 0$. -/
theorem todTwistF_taubNutPot {n : ℝ} (hn : n ≠ 0) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    todTwistF (4 * n) (taubNutPot n) (taubNutConj n) p = 2 * n * p.2 / meridionalRadius p := by
  obtain ⟨hr, hz, hrz, _⟩ := partials_taubNutPot n hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [todTwistF_def, sum_sq_partials_taubNutPot n hp, hr, hz, hrz, taubNutConj_def,
    axisymmetricAsympConj_def, axisymmetricLogConj_def]
  field_simp [hn, hp1.ne', hR.ne']; ring

/-- For every $n > 0$, `taubNutPot n` satisfies `IsTodAdmissibleOn` on `meridionalHalfPlane`. -/
theorem isTodAdmissibleOn_taubNutPot {n : ℝ} (hn : 0 < n) :
    IsTodAdmissibleOn (taubNutPot n) meridionalHalfPlane := by
  intro p hp
  obtain ⟨hr, _, _, hzz⟩ := partials_taubNutPot n hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [isTodAdmissibleAt_def, sum_sq_partials_taubNutPot n hp, hr, hzz]
  refine ⟨div_neg_of_neg_of_pos (by norm_num) hR, by positivity, ?_⟩
  have hval : p.1 * (2 * (meridionalRadius p + 2 * n) / p.1) +
      (2 * (meridionalRadius p + 2 * n) / p.1) ^ 2 * (-2 / meridionalRadius p) /
        (4 / p.1 ^ 2) = -4 * n * (meridionalRadius p + 2 * n) / meridionalRadius p := by
    field_simp [hp1.ne', hR.ne']; ring
  rw [hval]; exact div_neg_of_neg_of_pos (by nlinarith) hR

/-- For every $n > 0$ and shift $c \in \mathbb{R}$, $(\rho, z) \mapsto U_0(\rho, z - c) +
2 n \log(\rho^2)$ satisfies `IsTodAdmissibleOn` on `meridionalHalfPlane`. -/
theorem isTodAdmissibleOn_asympPot_add_logPot {n : ℝ} (hn : 0 < n) (c : ℝ) :
    IsTodAdmissibleOn (fun p ↦ axisymmetricAsympPot (p.1, p.2 - c) +
      2 * n * axisymmetricLogPot (p.1, p.2 - c)) meridionalHalfPlane :=
  fun p hp ↦ (isTodAdmissibleOn_taubNutPot hn).translateZ c p hp

theorem isTodAdmissibleOn_asympPot_add_two_logPot :
    IsTodAdmissibleOn (fun p ↦ axisymmetricAsympPot p + 2 * axisymmetricLogPot p)
      meridionalHalfPlane := by
  rw [show (fun p ↦ axisymmetricAsympPot p + 2 * axisymmetricLogPot p) = taubNutPot 1 from
    funext fun p ↦ by rw [taubNutPot_def]; ring]
  exact isTodAdmissibleOn_taubNutPot zero_lt_one

/-- Existential non-vacuity witness for `IsTodAdmissibleOn` on `meridionalHalfPlane`. -/
theorem exists_isTodAdmissibleOn :
    ∃ U : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ U meridionalHalfPlane ∧
      IsAxisymmetricHarmonicOn U meridionalHalfPlane ∧ IsTodAdmissibleOn U meridionalHalfPlane :=
  ⟨taubNutPot 1, contDiffOn_taubNutPot 1 ∞, isAxisymmetricHarmonicOn_taubNutPot 1,
    isTodAdmissibleOn_taubNutPot zero_lt_one⟩

/-- At the boundary $n = 0$, `axisymmetricAsympPot` has identically vanishing Harmark–Tod potential
$V_{k, U_0} = 0$ on `meridionalHalfPlane`. -/
theorem todMetricV_axisymmetricAsympPot_eq_zero (k : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) : todMetricV k axisymmetricAsympPot p = 0 := by
  obtain ⟨hr, _, _, hzz⟩ := partials_taubNutPot 0 hp
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [show axisymmetricAsympPot = taubNutPot 0 from funext fun _ ↦ by simp [taubNutPot_def],
    todMetricV_def, sum_sq_partials_taubNutPot 0 hp, hr, hzz]
  field_simp [hp1.ne', hR.ne']; ring

theorem not_isTodAdmissibleAt_axisymmetricAsympPot {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    ¬ IsTodAdmissibleAt axisymmetricAsympPot p := fun hadm ↦ by
  have hpos := hadm.todMetricV_pos (k := 1) zero_lt_one
  rw [todMetricV_axisymmetricAsympPot_eq_zero 1 hp] at hpos; exact lt_irrefl 0 hpos

/-- Sharp boundary negative witness: `axisymmetricAsympPot` fails `IsTodAdmissibleOn`. -/
theorem not_isTodAdmissibleOn_axisymmetricAsympPot :
    ¬ IsTodAdmissibleOn axisymmetricAsympPot meridionalHalfPlane := fun h ↦
  not_isTodAdmissibleAt_axisymmetricAsympPot (p := (1, 0)) (by simp) (h (1, 0) (by simp))

/-- Existential non-tautology witness: there exists a smooth axisymmetric harmonic potential with
$\partial_{zz} U < 0$ and $\partial_\rho U > 0$ that fails `IsTodAdmissibleOn`. -/
theorem exists_not_isTodAdmissibleOn :
    ∃ U : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ U meridionalHalfPlane ∧
      IsAxisymmetricHarmonicOn U meridionalHalfPlane ∧
      (∀ p ∈ meridionalHalfPlane, partialZ (partialZ U) p < 0 ∧ 0 < partialRho U p) ∧
      ¬ IsTodAdmissibleOn U meridionalHalfPlane := by
  refine ⟨axisymmetricAsympPot, contDiffOn_axisymmetricAsympPot ∞,
    isAxisymmetricHarmonicOn_axisymmetricAsympPot, fun p hp ↦ ?_,
    not_isTodAdmissibleOn_axisymmetricAsympPot⟩
  have hp1 : 0 < p.1 := (mem_meridionalHalfPlane_iff p).mp hp
  have hR : 0 < meridionalRadius p := meridionalRadius_pos hp
  rw [partialZ_partialZ_axisymmetricAsympPot hp, partialRho_axisymmetricAsympPot hp]
  exact ⟨div_neg_of_neg_of_pos (by norm_num) hR, by positivity⟩

end TauCeti.PDE
