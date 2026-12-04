/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SubLaplacian.Sobolev.Basic

import PaperLib.Analysis.SubLaplacian.Sobolev.Extend
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Weak $p$-Sub-Laplacian Pairing and Classical-to-Weak Bridge

This file defines the nonlinear weak $p$-sub-Laplacian pairing
`SubLaplacian.weakSubLaplaceForm` on `SubLaplacian.horizSobolev`,
$$
  \mathcal{A}_{p,X}(u, v) \coloneqq
    \int_\Omega \langle \lvert\nabla_X u\rvert^{p-2} \nabla_X u, \nabla_X v \rangle\,d\mu,
$$
and establishes its dual $L^{p/(p-1)}$ flux integrability, continuous linear test pairing
`SubLaplacian.weakSubLaplaceFormL`, Hölder bound, algebraic homogeneity/negation/diagonal
identities, Minty–Browder monotonicity, joint continuity on $S_X^{1,p}(\Omega) \times
S_X^{1,p}(\Omega)$, and the classical-to-weak integration-by-parts bridge on open domains $\Omega$
for `SubLaplacian.pSubLaplacian` and `SubLaplacian.subLaplacian`.

## Main declarations

* `SubLaplacian.weakSubLaplaceForm`, `SubLaplacian.weakSubLaplaceFormL`.
* `SubLaplacian.memLp_pLaplaceVec_horizGrad`,
  `SubLaplacian.integrable_inner_pLaplaceVec_horizGrad`,
  `SubLaplacian.abs_weakSubLaplaceForm_le`,
  `SubLaplacian.weakSubLaplaceForm_self`,
  `SubLaplacian.weakSubLaplaceForm_sub_nonneg`.
* `SubLaplacian.continuous_pLaplaceVec_compLp`,
  `SubLaplacian.continuous_weakSubLaplaceForm`.
* `SubLaplacian.setIntegral_pSubLaplacian_mul_eq`,
  `SubLaplacian.setIntegral_subLaplacian_mul_eq`,
  `SubLaplacian.weakSubLaplaceForm_ofContMDiff_ofCompactContMDiff`,
  `SubLaplacian.weakSubLaplaceForm_two_ofContMDiff_ofCompactContMDiff`.
* `SubLaplacian.horizSobolev.integral_norm_value_rpow_eq_norm_rpow`,
  `SubLaplacian.horizSobolev.integral_norm_grad_rpow_eq_norm_rpow`,
  `SubLaplacian.horizSobolev.continuous_integral_norm_value_rpow`,
  `SubLaplacian.horizSobolev.continuous_integral_norm_grad_rpow`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Manifold NNReal Topology

namespace SubLaplacian

section NormPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Integral representation of the $L^p$ value norm raised to $p$ on $S_X^{1,p}(\Omega)$. -/
theorem horizSobolev.integral_norm_value_rpow_eq_norm_rpow (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    ∫ x in Ω, ‖horizSobolev.value u x‖ ^ p.toReal ∂μ = ‖horizSobolev.value u‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  exact Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (horizSobolev.value u)

/-- Integral representation of the $L^p$ horizontal gradient norm raised to $p$ on
$S_X^{1,p}(\Omega)$. -/
theorem horizSobolev.integral_norm_grad_rpow_eq_norm_rpow (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    ∫ x in Ω, ‖horizSobolev.grad u x‖ ^ p.toReal ∂μ = ‖horizSobolev.grad u‖ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  exact Lp.integral_norm_rpow_eq_norm_rpow hp0 hp_top (horizSobolev.grad u)

/-- Continuity of $u \mapsto \int_\Omega \lvert u_{\mathrm{val}}\rvert^p\,d\mu$ on
$S_X^{1,p}(\Omega)$ for finite $1 \le p < \infty$. -/
theorem horizSobolev.continuous_integral_norm_value_rpow (hp_top : p ≠ ∞) :
    Continuous fun u : horizSobolev I μ Ω X p ↦
      ∫ x in Ω, ‖horizSobolev.value u x‖ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  simpa only [horizSobolev.integral_norm_value_rpow_eq_norm_rpow hp_top] using
    ((horizSobolev.valueL (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p)).continuous.congr
      fun u ↦ horizSobolev.valueL_apply u).norm.rpow_const fun _ ↦ Or.inr hp_pos.le

/-- Continuity of $u \mapsto \int_\Omega \lvert \nabla_X u\rvert^p\,d\mu$ on
$S_X^{1,p}(\Omega)$ for finite $1 \le p < \infty$. -/
theorem horizSobolev.continuous_integral_norm_grad_rpow (hp_top : p ≠ ∞) :
    Continuous fun u : horizSobolev I μ Ω X p ↦
      ∫ x in Ω, ‖horizSobolev.grad u x‖ ^ p.toReal ∂μ := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp_top
  simpa only [horizSobolev.integral_norm_grad_rpow_eq_norm_rpow hp_top] using
    ((horizSobolev.gradL (I := I) (μ := μ) (Ω := Ω) (X := X) (p := p)).continuous.congr
      fun u ↦ horizSobolev.gradL_apply u).norm.rpow_const fun _ ↦ Or.inr hp_pos.le

end NormPower

section WeakSubLaplaceForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The **weak $p$-sub-Laplacian pairing** on $S_X^{1,p}(\Omega)$:
$\mathcal{A}_{p,X}(u, v) = \int_\Omega \langle \lvert\nabla_X u\rvert^{p-2} \nabla_X u,
\nabla_X v \rangle\,d\mu$. -/
def weakSubLaplaceForm (u v : horizSobolev I μ Ω X p) : ℝ :=
  ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad u x),
    horizSobolev.grad v x⟫_ℝ ∂μ

/-- Definitional unfolding of `weakSubLaplaceForm u v`. -/
theorem weakSubLaplaceForm_def (u v : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u v =
      ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad u x),
        horizSobolev.grad v x⟫_ℝ ∂μ := by
  rw [weakSubLaplaceForm]

private lemma conjExponent_props (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ENNReal.conjExponent p ≠ 0 ∧ ENNReal.conjExponent p ≠ ∞ ∧
      (ENNReal.conjExponent p).toReal = p.toReal / (p.toReal - 1) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  exact ⟨ENNReal.HolderConjugate.ne_zero (ENNReal.conjExponent p) p,
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt (ENNReal.conjExponent p) p).mpr hp1).ne,
    (ENNReal.HolderConjugate.toReal (q := ENNReal.conjExponent p) hp_gt).conjugate_eq⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- For $1 < p < \infty$, composing an $L^p$ vector field with `pLaplaceVec` lands in
$L^{p/(p-1)}$. -/
theorem memLp_pLaplaceVec_of_memLp {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {f : α → F} (hf : MemLp f p ν) :
    MemLp (fun x ↦ TauCeti.PDE.pLaplaceVec p.toReal (f x)) (ENNReal.conjExponent p) ν := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
  rw [← integrable_norm_rpow_iff
    ((TauCeti.PDE.continuous_pLaplaceVec hp_gt).comp_aestronglyMeasurable hf.aestronglyMeasurable)
    hq0 hq_top]
  have hnorm_eq : (fun x ↦ ‖TauCeti.PDE.pLaplaceVec p.toReal (f x)‖ ^
      (ENNReal.conjExponent p).toReal) = fun x ↦ ‖f x‖ ^ p.toReal := by
    funext x
    rw [TauCeti.PDE.norm_pLaplaceVec hp_gt, hq_eq, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
  rw [hnorm_eq]
  exact hf.integrable_norm_rpow (zero_lt_one.trans hp1).ne' hp_top

/-- For $1 < p < \infty$ and $u \in S_X^{1,p}(\Omega)$, the nonlinear flux
$\lvert\nabla_X u\rvert^{p-2}\nabla_X u$ belongs to $L^{p/(p-1)}(\Omega, \mu; \mathbb{R}^N)$. -/
theorem memLp_pLaplaceVec_horizGrad (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    MemLp (fun x ↦ TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad u x))
      (ENNReal.conjExponent p) (μ.restrict (Ω : Set M)) :=
  memLp_pLaplaceVec_of_memLp hp1 hp_top (horizSobolev.memLp_grad u)

/-- The $L^{p/(p-1)}(\Omega)$ norm of the flux $\lvert\nabla_X u\rvert^{p-2}\nabla_X u$ equals
$\|\nabla_X u\|_{L^p(\Omega)}^{p-1}$. -/
theorem norm_toLp_pLaplaceVec_horizGrad (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    ‖(memLp_pLaplaceVec_horizGrad hp1 hp_top u).toLp _‖ =
      ‖horizSobolev.grad u‖ ^ (p.toReal - 1) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
  have hq_pos : 0 < (ENNReal.conjExponent p).toReal := ENNReal.toReal_pos hq0 hq_top
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  set J := (memLp_pLaplaceVec_horizGrad hp1 hp_top u).toLp _
  have hJ_pow : ‖J‖ ^ (ENNReal.conjExponent p).toReal = ‖horizSobolev.grad u‖ ^ p.toReal := by
    rw [← Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top J,
      ← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp1).ne' hp_top
        (horizSobolev.grad u)]
    refine integral_congr_ae
      ((memLp_pLaplaceVec_horizGrad hp1 hp_top u).coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, TauCeti.PDE.norm_pLaplaceVec hp_gt, hq_eq, ← Real.rpow_mul (norm_nonneg _),
      mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
  rw [← Real.rpow_rpow_inv (norm_nonneg J) hq_pos.ne', hJ_pow, hq_eq,
    ← Real.rpow_mul (norm_nonneg _), inv_div]
  congr 1
  field_simp [hp_pos.ne']

/-- Integrability of the pointwise pairing integrand $\langle J_p(\nabla_X u), \nabla_X v\rangle$
on $\Omega$ for $1 < p < \infty$. -/
theorem integrable_inner_pLaplaceVec_horizGrad (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : horizSobolev I μ Ω X p) :
    Integrable (fun x ↦
      ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad u x),
        horizSobolev.grad v x⟫_ℝ) (μ.restrict (Ω : Set M)) :=
  memLp_one_iff_integrable.mp <|
    (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).memLp_of_bilin
      1 (memLp_pLaplaceVec_horizGrad hp1 hp_top u) (horizSobolev.memLp_grad v)

/-- Bundled continuous linear functional $v \mapsto \mathcal{A}_{p,X}(u, v)$ on
$S_X^{1,p}(\Omega)$ for $1 < p < \infty$. -/
def weakSubLaplaceFormL (hp1 : 1 < p) (hp_top : p ≠ ∞) (u : horizSobolev I μ Ω X p) :
    horizSobolev I μ Ω X p →L[ℝ] ℝ :=
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  (((innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
    (μ.restrict (Ω : Set M)) (ENNReal.conjExponent p) p
    ((memLp_pLaplaceVec_horizGrad hp1 hp_top u).toLp _)).comp horizSobolev.gradL)

@[simp, grind =]
theorem weakSubLaplaceFormL_apply (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : horizSobolev I μ Ω X p) :
    weakSubLaplaceFormL hp1 hp_top u v = weakSubLaplaceForm u v := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  simp only [weakSubLaplaceFormL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, horizSobolev.gradL_apply, weakSubLaplaceForm]
  refine integral_congr_ae
    ((memLp_pLaplaceVec_horizGrad hp1 hp_top u).coeFn_toLp.mono fun x hx ↦ ?_)
  dsimp only
  rw [hx, innerSL_apply_apply]

private lemma grad_zero_eq : horizSobolev.grad (0 : horizSobolev I μ Ω X p) = 0 := by
  rw [← horizSobolev.gradL_apply, map_zero]

@[simp, grind =]
theorem weakSubLaplaceForm_zero_right (u : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u 0 = 0 := by
  rw [weakSubLaplaceForm, grad_zero_eq]
  exact integral_eq_zero_of_ae
    ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))).mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [hx, inner_zero_right])

@[simp, grind =]
theorem weakSubLaplaceForm_zero_left (v : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm 0 v = 0 := by
  rw [weakSubLaplaceForm, grad_zero_eq]
  exact integral_eq_zero_of_ae
    ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))).mono fun _ hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢
      rw [hx, TauCeti.PDE.pLaplaceVec_zero, inner_zero_left])

@[simp, grind =]
theorem weakSubLaplaceForm_neg_left (u v : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm (-u) v = -weakSubLaplaceForm u v := by
  have hneg : horizSobolev.grad (-u) = -horizSobolev.grad u := by
    rw [← horizSobolev.gradL_apply, map_neg, horizSobolev.gradL_apply]
  rw [weakSubLaplaceForm, weakSubLaplaceForm, hneg, ← integral_neg]
  exact integral_congr_ae ((Lp.coeFn_neg (horizSobolev.grad u)).mono fun _ hx ↦ by
    dsimp only [Pi.neg_apply] at hx ⊢
    rw [hx, TauCeti.PDE.pLaplaceVec_neg, inner_neg_left])

@[simp, grind =]
theorem weakSubLaplaceForm_neg_right (u v : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u (-v) = -weakSubLaplaceForm u v := by
  have hneg : horizSobolev.grad (-v) = -horizSobolev.grad v := by
    rw [← horizSobolev.gradL_apply, map_neg, horizSobolev.gradL_apply]
  rw [weakSubLaplaceForm, weakSubLaplaceForm, hneg, ← integral_neg]
  exact integral_congr_ae ((Lp.coeFn_neg (horizSobolev.grad v)).mono fun _ hx ↦ by
    dsimp only [Pi.neg_apply] at hx ⊢
    rw [hx, inner_neg_right])

theorem weakSubLaplaceForm_smul_left_of_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {c : ℝ} (hc : 0 ≤ c) (u v : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm (c • u) v = c ^ (p.toReal - 1) * weakSubLaplaceForm u v := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hsmul : horizSobolev.grad (c • u) = c • horizSobolev.grad u := by
    rw [← horizSobolev.gradL_apply, map_smul, horizSobolev.gradL_apply]
  rw [weakSubLaplaceForm, weakSubLaplaceForm, hsmul, ← integral_const_mul]
  refine integral_congr_ae ((Lp.coeFn_smul c (horizSobolev.grad u)).mono fun x hx ↦ ?_)
  dsimp only [Pi.smul_apply] at hx ⊢
  rw [hx, TauCeti.PDE.pLaplaceVec_smul_of_nonneg hp_gt hc, real_inner_smul_left]

theorem weakSubLaplaceForm_smul_left (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (c : ℝ) (u v : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm (c • u) v =
      (|c| ^ (p.toReal - 2) * c) * weakSubLaplaceForm u v := by
  rcases le_total 0 c with hc | hc
  · rw [weakSubLaplaceForm_smul_left_of_nonneg hp1 hp_top hc, abs_of_nonneg hc]
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
      simp [Real.zero_rpow (sub_ne_zero.mpr hp_gt.ne')]
    · congr 1
      rw [← Real.rpow_add_one hc_pos.ne' (p.toReal - 2)]
      congr 1
      ring
  · have hsmul_neg : c • u = -((-c) • u) :=
      Subtype.ext (by rw [SetLike.val_smul, NegMemClass.coe_neg, SetLike.val_smul, neg_smul,
        neg_neg])
    rw [hsmul_neg, weakSubLaplaceForm_neg_left,
      weakSubLaplaceForm_smul_left_of_nonneg hp1 hp_top (neg_nonneg.mpr hc), abs_of_nonpos hc]
    rcases eq_or_lt_of_le hc with rfl | hc_neg
    · have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
      simp [Real.zero_rpow (sub_ne_zero.mpr hp_gt.ne')]
    · have hcp : 0 < -c := neg_pos.mpr hc_neg
      have hpow : (-c) ^ (p.toReal - 1) = (-c) ^ (p.toReal - 2) * (-c) := by
        rw [← Real.rpow_add_one hcp.ne' (p.toReal - 2)]
        congr 1
        ring
      rw [← neg_mul]
      congr 1
      calc -((-c) ^ (p.toReal - 1))
          = -((-c) ^ (p.toReal - 2) * (-c)) := by rw [hpow]
        _ = (-c) ^ (p.toReal - 2) * c := by ring

theorem weakSubLaplaceForm_add_right (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v₁ v₂ : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u (v₁ + v₂) = weakSubLaplaceForm u v₁ + weakSubLaplaceForm u v₂ := by
  simp only [← weakSubLaplaceFormL_apply hp1 hp_top, map_add]

theorem weakSubLaplaceForm_sub_right (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v₁ v₂ : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u (v₁ - v₂) = weakSubLaplaceForm u v₁ - weakSubLaplaceForm u v₂ := by
  simp only [← weakSubLaplaceFormL_apply hp1 hp_top, map_sub]

theorem weakSubLaplaceForm_smul_right (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (c : ℝ) (u v : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u (c • v) = c * weakSubLaplaceForm u v := by
  simpa only [← weakSubLaplaceFormL_apply hp1 hp_top, smul_eq_mul] using
    map_smul (weakSubLaplaceFormL hp1 hp_top u) c v

/-- Diagonal energy identity $\mathcal{A}_{p,X}(u, u) = \int_\Omega \lvert\nabla_X u\rvert^p\,d\mu =
\|\nabla_X u\|_{L^p(\Omega)}^p$. -/
theorem weakSubLaplaceForm_self (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u u = ‖horizSobolev.grad u‖ ^ p.toReal := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  rw [weakSubLaplaceForm,
    ← Lp.integral_norm_rpow_eq_norm_rpow (zero_lt_one.trans hp1).ne' hp_top (horizSobolev.grad u)]
  exact integral_congr_ae
    (Eventually.of_forall fun x ↦ TauCeti.PDE.inner_pLaplaceVec_self hp_gt _)

theorem weakSubLaplaceForm_nonneg_self (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    0 ≤ weakSubLaplaceForm u u := by
  rw [weakSubLaplaceForm_self hp1 hp_top]
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem weakSubLaplaceForm_self_eq_zero_iff (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    weakSubLaplaceForm u u = 0 ↔ horizSobolev.grad u = 0 := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  rw [weakSubLaplaceForm_self hp1 hp_top, Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne',
    norm_eq_zero]

/-- **Hölder bound** $\lvert\mathcal{A}_{p,X}(u, v)\rvert \le
\|\nabla_X u\|_{L^p(\Omega)}^{p-1}\|\nabla_X v\|_{L^p(\Omega)}$. -/
theorem abs_weakSubLaplaceForm_le (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : horizSobolev I μ Ω X p) :
    |weakSubLaplaceForm u v| ≤ ‖horizSobolev.grad u‖ ^ (p.toReal - 1) * ‖horizSobolev.grad v‖ := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  set J := (memLp_pLaplaceVec_horizGrad hp1 hp_top u).toLp _
  set h1 :=
    (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).holder
      1 J (horizSobolev.grad v)
  have hpair_eq : weakSubLaplaceForm u v = ∫ x, h1 x ∂μ.restrict (Ω : Set M) := by
    rw [weakSubLaplaceForm]
    refine integral_congr_ae ?_
    filter_upwards
      [(innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).coeFn_holder
        (r := (1 : ℝ≥0∞)) J (horizSobolev.grad v),
        (memLp_pLaplaceVec_horizGrad hp1 hp_top u).coeFn_toLp] with x hh hx
    dsimp only [h1] at hh ⊢
    rw [hh, hx, innerSL_apply_apply]
  have hnorm_inner :
      ‖(innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [innerSL_apply_norm, one_mul]
  calc |weakSubLaplaceForm u v|
      = ‖∫ x, h1 x ∂μ.restrict (Ω : Set M)‖ := by rw [hpair_eq, Real.norm_eq_abs]
    _ ≤ ‖h1‖ := by simpa only [L1.integral_eq_integral] using L1.norm_integral_le h1
    _ ≤ 1 * ‖J‖ * ‖horizSobolev.grad v‖ :=
        ((innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ]
          ℝ).norm_holder_apply_apply_le (r := (1 : ℝ≥0∞)) J (horizSobolev.grad v)).trans
            (by gcongr)
    _ = ‖horizSobolev.grad u‖ ^ (p.toReal - 1) * ‖horizSobolev.grad v‖ := by
        rw [one_mul, norm_toLp_pLaplaceVec_horizGrad hp1 hp_top u]

/-- Integrated monotonicity $0 \le \mathcal{A}_{p,X}(u, u - v) - \mathcal{A}_{p,X}(v, u - v)$. -/
theorem weakSubLaplaceForm_sub_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u v : horizSobolev I μ Ω X p) :
    0 ≤ weakSubLaplaceForm u (u - v) - weakSubLaplaceForm v (u - v) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hint_u := integrable_inner_pLaplaceVec_horizGrad hp1 hp_top u (u - v)
  have hint_v := integrable_inner_pLaplaceVec_horizGrad hp1 hp_top v (u - v)
  rw [weakSubLaplaceForm, weakSubLaplaceForm, ← integral_sub hint_u hint_v]
  refine integral_nonneg_of_ae ?_
  have hsub : horizSobolev.grad (u - v) = horizSobolev.grad u - horizSobolev.grad v := by
    rw [← horizSobolev.gradL_apply, map_sub, horizSobolev.gradL_apply, horizSobolev.gradL_apply]
  rw [hsub]
  filter_upwards [Lp.coeFn_sub (horizSobolev.grad u) (horizSobolev.grad v)] with x hx
  dsimp only [Pi.zero_apply]
  rw [hx, Pi.sub_apply, ← inner_sub_left]
  exact TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hp_gt _ _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [MeasurableSpace M] [OpensMeasurableSpace M] in
/-- Continuity of $g \mapsto J_p \circ g$ from $L^p(\Omega, \mu; F)$ into
$L^{p/(p-1)}(\Omega, \mu; F)$ for $1 < p < \infty$. -/
theorem continuous_pLaplaceVec_compLp {α F : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
      ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
    Continuous (fun u : Lp F p ν ↦
      (memLp_pLaplaceVec_of_memLp hp1 hp_top (Lp.memLp u)).toLp _ :
      Lp F p ν → Lp F (ENNReal.conjExponent p) ν) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  rw [continuous_iff_seqContinuous]
  intro u g hu
  let Φ : Lp F p ν → Lp F (ENNReal.conjExponent p) ν := fun w ↦
    (memLp_pLaplaceVec_of_memLp hp1 hp_top (Lp.memLp w)).toLp _
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, H, hms, hH_mem, hgH, hlim_ae, hdom_ae⟩ :=
    exists_subseq_ae_tendsto_dom_of_tendsto_Lp hp_top (hu.comp hns)
  refine ⟨ms, ?_⟩
  let bound : α → ℝ := fun x ↦ ‖H x‖ ^ (p.toReal - 1)
  have hbound_meas : AEStronglyMeasurable bound ν :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hp_gt).le).comp_aestronglyMeasurable
      hH_mem.norm.aestronglyMeasurable)
  have hbound_memLp : MemLp bound (ENNReal.conjExponent p) ν := by
    rw [← integrable_norm_rpow_iff hbound_meas hq0 hq_top]
    have hpow : (fun x ↦ ‖bound x‖ ^ (ENNReal.conjExponent p).toReal) =
        fun x ↦ ‖H x‖ ^ p.toReal := by
      funext x
      have hnn : 0 ≤ ‖H x‖ := norm_nonneg _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), hq_eq,
        ← Real.rpow_mul hnn, mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne']
    rw [hpow]
    exact hH_mem.integrable_norm_rpow (zero_lt_one.trans hp1).ne' hp_top
  have h_eLp : Tendsto (fun j ↦ eLpNorm (⇑(Φ (u (ns (ms j)))) - ⇑(Φ g))
      (ENNReal.conjExponent p) ν) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hq_top
      (Eventually.of_forall fun j ↦ Lp.aestronglyMeasurable _) hbound_memLp (C := 2)
      (Eventually.of_forall fun j ↦ ?_) ?_
    · filter_upwards [(memLp_pLaplaceVec_of_memLp hp1 hp_top
        (Lp.memLp (u (ns (ms j))))).coeFn_toLp,
        (memLp_pLaplaceVec_of_memLp hp1 hp_top (Lp.memLp g)).coeFn_toLp,
        hdom_ae j] with x hx1 hx2 hle_j
      rw [hx1, hx2]
      have h1 : ‖TauCeti.PDE.pLaplaceVec p.toReal (u (ns (ms j)) x)‖ ≤ bound x := by
        rw [TauCeti.PDE.norm_pLaplaceVec hp_gt]
        exact Real.rpow_le_rpow (norm_nonneg _) (hle_j.trans (le_abs_self _))
          (sub_pos.mpr hp_gt).le
      have h2 : ‖TauCeti.PDE.pLaplaceVec p.toReal (g x)‖ ≤ bound x := by
        rw [TauCeti.PDE.norm_pLaplaceVec hp_gt]
        exact Real.rpow_le_rpow (norm_nonneg _) ((hgH x).trans (le_abs_self _))
          (sub_pos.mpr hp_gt).le
      have hnorm_le : ‖TauCeti.PDE.pLaplaceVec p.toReal (u (ns (ms j)) x) -
          TauCeti.PDE.pLaplaceVec p.toReal (g x)‖ ≤ 2 * ‖bound x‖ := by
        calc ‖TauCeti.PDE.pLaplaceVec p.toReal (u (ns (ms j)) x) -
              TauCeti.PDE.pLaplaceVec p.toReal (g x)‖
            ≤ ‖TauCeti.PDE.pLaplaceVec p.toReal (u (ns (ms j)) x)‖ +
              ‖TauCeti.PDE.pLaplaceVec p.toReal (g x)‖ := norm_sub_le _ _
          _ ≤ bound x + bound x := add_le_add h1 h2
          _ = 2 * bound x := by ring
          _ ≤ 2 * ‖bound x‖ := by gcongr; exact le_abs_self _
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_ofNat,
        ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal hnorm_le
    · have hpt : ∀ j, (Φ (u (ns (ms j))) : α → F) =ᵐ[ν]
          fun x ↦ TauCeti.PDE.pLaplaceVec p.toReal (u (ns (ms j)) x) := fun j ↦
        (memLp_pLaplaceVec_of_memLp hp1 hp_top (Lp.memLp (u (ns (ms j))))).coeFn_toLp
      filter_upwards [ae_all_iff.mpr hpt,
        (memLp_pLaplaceVec_of_memLp hp1 hp_top (Lp.memLp g)).coeFn_toLp,
        hlim_ae] with x hxj hxg hx_lim
      have h_cont : Tendsto (fun j ↦ TauCeti.PDE.pLaplaceVec p.toReal (u (ns (ms j)) x))
          atTop (𝓝 (TauCeti.PDE.pLaplaceVec p.toReal (g x))) :=
        ((TauCeti.PDE.continuous_pLaplaceVec hp_gt).tendsto (g x)).comp hx_lim
      rw [hxg]
      refine h_cont.congr' (.of_forall fun j ↦ ?_)
      exact (hxj j).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_lim : Tendsto (fun j ↦ (eLpNorm (⇑(Φ (u (ns (ms j)))) - ⇑(Φ g))
      (ENNReal.conjExponent p) ν).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h_eLp
    simpa only [Function.comp_def, ENNReal.toReal_zero] using hcomp
  refine hnorm_lim.congr fun j ↦ ?_
  dsimp only [Φ, Function.comp_apply]
  rw [Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_sub _ _)]

/-- Joint continuity of the weak $p$-sub-Laplacian pairing
$(u, v) \mapsto \mathcal{A}_{p,X}(u, v)$ on $S_X^{1,p}(\Omega) \times S_X^{1,p}(\Omega)$ for
$1 < p < \infty$. -/
theorem continuous_weakSubLaplaceForm (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    Continuous (fun uv : horizSobolev I μ Ω X p × horizSobolev I μ Ω X p ↦
      weakSubLaplaceForm uv.1 uv.2) := by
  let _ : Fact (1 ≤ ENNReal.conjExponent p) :=
    ⟨ENNReal.HolderConjugate.one_le (ENNReal.conjExponent p) p⟩
  let Φ : Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) →
      Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.conjExponent p) (μ.restrict (Ω : Set M)) :=
    fun w ↦ (memLp_pLaplaceVec_of_memLp hp1 hp_top (Lp.memLp w)).toLp _
  have hΦ : Continuous Φ := continuous_pLaplaceVec_compLp hp1 hp_top
  let B : Lp (EuclideanSpace ℝ (Fin N)) (ENNReal.conjExponent p) (μ.restrict (Ω : Set M)) ×
      Lp (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M)) → ℝ :=
    fun ab ↦ (innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
      (μ.restrict (Ω : Set M)) (ENNReal.conjExponent p) p ab.1 ab.2
  have hB : Continuous B :=
    ((innerSL ℝ : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).lpPairing
      (μ.restrict (Ω : Set M)) (ENNReal.conjExponent p) p).continuous₂
  have h_eq : (fun uv : horizSobolev I μ Ω X p × horizSobolev I μ Ω X p ↦
      weakSubLaplaceForm uv.1 uv.2) =
      fun uv ↦ B (Φ (horizSobolev.gradL uv.1), horizSobolev.gradL uv.2) := by
    funext ⟨u, v⟩
    dsimp only [B, Φ]
    rw [ContinuousLinearMap.lpPairing_eq_integral, weakSubLaplaceForm]
    refine integral_congr_ae
      ((memLp_pLaplaceVec_of_memLp hp1 hp_top (Lp.memLp (horizSobolev.grad u))).coeFn_toLp.mono
        fun x hx ↦ ?_)
    dsimp only
    rw [horizSobolev.gradL_apply, horizSobolev.gradL_apply, hx, innerSL_apply_apply]
  rw [h_eq]
  exact hB.comp ((hΦ.comp (horizSobolev.gradL.continuous.comp continuous_fst)).prodMk
    (horizSobolev.gradL.continuous.comp continuous_snd))

/-- Strict monotonicity characterization on `horizSobolev`:
$\mathcal{A}_{p,X}(u, u - v) - \mathcal{A}_{p,X}(v, u - v) = 0 \iff \nabla_X u = \nabla_X v$. -/
theorem weakSubLaplaceForm_sub_eq_zero_iff (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {u v : horizSobolev I μ Ω X p} :
    weakSubLaplaceForm u (u - v) - weakSubLaplaceForm v (u - v) = 0 ↔
      horizSobolev.grad u = horizSobolev.grad v := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  refine ⟨fun h0 ↦ ?_, fun hgrad ↦ ?_⟩
  · have hint_u := integrable_inner_pLaplaceVec_horizGrad hp1 hp_top u (u - v)
    have hint_v := integrable_inner_pLaplaceVec_horizGrad hp1 hp_top v (u - v)
    set φ : M → ℝ := fun x ↦
      ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad u x) -
          TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad v x),
        horizSobolev.grad u x - horizSobolev.grad v x⟫_ℝ
    have hsub : (horizSobolev.grad (u - v) : M → EuclideanSpace ℝ (Fin N))
        =ᵐ[μ.restrict (Ω : Set M)]
        (horizSobolev.grad u : M → EuclideanSpace ℝ (Fin N)) -
          (horizSobolev.grad v : M → EuclideanSpace ℝ (Fin N)) := by
      have hg : horizSobolev.grad (u - v) = horizSobolev.grad u - horizSobolev.grad v := by
        rw [← horizSobolev.gradL_apply, map_sub, horizSobolev.gradL_apply, horizSobolev.gradL_apply]
      rw [hg]
      exact Lp.coeFn_sub (horizSobolev.grad u) (horizSobolev.grad v)
    have hφ_ae : (fun x ↦
        ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad u x),
          horizSobolev.grad (u - v) x⟫_ℝ -
        ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad v x),
          horizSobolev.grad (u - v) x⟫_ℝ) =ᵐ[μ.restrict (Ω : Set M)] φ :=
      hsub.mono fun x hx ↦ by dsimp only [φ]; rw [hx, Pi.sub_apply, inner_sub_left]
    have hint_eq : ∫ x, φ x ∂μ.restrict (Ω : Set M) = 0 := by
      rw [← integral_congr_ae hφ_ae, integral_sub hint_u hint_v, ← weakSubLaplaceForm_def,
        ← weakSubLaplaceForm_def, h0]
    have hφ_zero : φ =ᵐ[μ.restrict (Ω : Set M)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun x ↦ TauCeti.PDE.inner_pLaplaceVec_sub_nonneg hp_gt _ _)
        ((hint_u.sub hint_v).congr hφ_ae)).mp hint_eq
    exact Lp.ext (hφ_zero.mono fun x hx ↦
      (TauCeti.PDE.inner_pLaplaceVec_sub_eq_zero_iff hp_gt).mp hx)
  · have hsub_zero : horizSobolev.grad (u - v) = 0 := by
      rw [← horizSobolev.gradL_apply, map_sub, horizSobolev.gradL_apply, horizSobolev.gradL_apply,
        hgrad, sub_self]
    have hpz : ∀ w : horizSobolev I μ Ω X p, weakSubLaplaceForm w (u - v) = 0 := fun w ↦ by
      rw [weakSubLaplaceForm, hsub_zero]
      exact integral_eq_zero_of_ae
        ((Lp.coeFn_zero (EuclideanSpace ℝ (Fin N)) p (μ.restrict (Ω : Set M))).mono fun _ hx ↦ by
          dsimp only [Pi.zero_apply] at hx ⊢
          rw [hx, inner_zero_right])
    rw [hpz u, hpz v, sub_self]

end WeakSubLaplaceForm

section ClassicalBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ⊤ M] [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma setIntegral_fieldAdjoint_mul_eq_setIntegral_mul_horizDeriv
    {Xk : (x : M) → TangentSpace I x} (hXk : ContMDiff I I.tangent 1 (T% Xk))
    {Ω : Set M} (hΩ : IsOpen Ω) {g φ : M → ℝ}
    (hg : ContMDiffOn I 𝓘(ℝ) 1 g Ω) (hφ : ContMDiff I 𝓘(ℝ) 1 φ)
    (hφc : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, fieldAdjoint I Xk g x * φ x ∂TauCeti.riemannianVolume I M =
      ∫ x in Ω, g x * horizDeriv I Xk φ x ∂TauCeti.riemannianVolume I M := by
  have hibp := setIntegral_horizDeriv_mul_eq_setIntegral_mul_fieldAdjoint hXk hΩ hg hφ hφc hsub
  have hdivc : Continuous (TauCeti.Manifold.divergence I Xk) :=
    (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
      (by norm_num) (by simpa using hXk)).continuous
  have hcont_div : Continuous (fun x ↦ g x * TauCeti.Manifold.divergence I Xk x * φ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hcg : ContinuousAt g x := hg.continuousOn.continuousAt (hΩ.mem_nhds hx)
      exact (hcg.mul hdivc.continuousAt).mul hφ.continuous.continuousAt
    · have hzero : (fun y ↦ g y * TauCeti.Manifold.divergence I Xk y * φ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsub h)] with y hy
        simp [hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hzero
  have hint_div : IntegrableOn (fun x ↦ g x * TauCeti.Manifold.divergence I Xk x * φ x) Ω
      (TauCeti.riemannianVolume I M) :=
    (hcont_div.integrable_of_hasCompactSupport hφc.mul_left).integrableOn
  have hcont_dh : Continuous (fun x ↦ horizDeriv I Xk g x * φ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hdg : ContinuousAt (horizDeriv I Xk g) x :=
        (continuousOn_horizDeriv hΩ hXk.continuous.continuousOn hg).continuousAt
          (hΩ.mem_nhds hx)
      exact hdg.mul hφ.continuous.continuousAt
    · have hzero : (fun y ↦ horizDeriv I Xk g y * φ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsub h)] with y hy
        simp [hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hzero
  have hint_dh : IntegrableOn (fun x ↦ horizDeriv I Xk g x * φ x) Ω
      (TauCeti.riemannianVolume I M) :=
    (hcont_dh.integrable_of_hasCompactSupport hφc.mul_left).integrableOn
  have hcont_gh : Continuous (fun x ↦ g x * horizDeriv I Xk φ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hcg : ContinuousAt g x := hg.continuousOn.continuousAt (hΩ.mem_nhds hx)
      exact hcg.mul (continuous_horizDeriv hXk.continuous hφ).continuousAt
    · have hne : x ∉ tsupport φ := fun h ↦ hx (hsub h)
      have hnh : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hne
      have hzero : (fun y ↦ g y * horizDeriv I Xk φ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hnh] with y hy
        simp [horizDeriv_eq_zero_of_notMem_tsupport hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hzero
  have hint_gh : IntegrableOn (fun x ↦ g x * horizDeriv I Xk φ x) Ω
      (TauCeti.riemannianVolume I M) :=
    (hcont_gh.integrable_of_hasCompactSupport (hφc.horizDeriv I).mul_left).integrableOn
  have hL : (fun x ↦ fieldAdjoint I Xk g x * φ x) =
      fun x ↦ -(g x * TauCeti.Manifold.divergence I Xk x * φ x + horizDeriv I Xk g x * φ x) := by
    funext x
    rw [fieldAdjoint_def, ← horizDeriv_def]
    ring
  have hR : (fun x ↦ g x * fieldAdjoint I Xk φ x) =
      fun x ↦ -(g x * TauCeti.Manifold.divergence I Xk x * φ x + g x * horizDeriv I Xk φ x) := by
    funext x
    rw [fieldAdjoint_def, ← horizDeriv_def]
    ring
  have hL_int : ∫ x in Ω, fieldAdjoint I Xk g x * φ x ∂TauCeti.riemannianVolume I M =
      -(∫ x in Ω, g x * TauCeti.Manifold.divergence I Xk x * φ x ∂TauCeti.riemannianVolume I M +
        ∫ x in Ω, horizDeriv I Xk g x * φ x ∂TauCeti.riemannianVolume I M) := by
    rw [integral_congr_ae (.of_forall fun x ↦ congrFun hL x), integral_neg,
      integral_add hint_div hint_dh]
  have hR_int : ∫ x in Ω, g x * fieldAdjoint I Xk φ x ∂TauCeti.riemannianVolume I M =
      -(∫ x in Ω, g x * TauCeti.Manifold.divergence I Xk x * φ x ∂TauCeti.riemannianVolume I M +
        ∫ x in Ω, g x * horizDeriv I Xk φ x ∂TauCeti.riemannianVolume I M) := by
    rw [integral_congr_ae (.of_forall fun x ↦ congrFun hR x), integral_neg,
      integral_add hint_div hint_gh]
  rw [hL_int, hibp, hR_int]
  ring

/-- **Local integration by parts for the $p$-sub-Laplacian** on an open domain `Ω ⊆ M`, for $u$
whose nonlinear flux `pLaplaceVec p (horizGradAt I X u)` is $C^1(\Omega)$ and test function
`φ ∈ C_c^1(Ω)`. -/
theorem setIntegral_pSubLaplacian_mul_eq {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x}
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k))) {Ω : Set M} (hΩ : IsOpen Ω)
    {p : ℝ} {u φ : M → ℝ}
    (hflux : ∀ k, ContMDiffOn I 𝓘(ℝ) 1
      (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k) Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, pSubLaplacian I X p u x * φ x ∂TauCeti.riemannianVolume I M =
      ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec p (horizGradAt I X u x), horizGradAt I X φ x⟫_ℝ
        ∂TauCeti.riemannianVolume I M := by
  have hcontL : ∀ k : Fin N, Continuous (fun x ↦
      fieldAdjoint I (X k) (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k) x *
        φ x) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hfk : ContMDiffAt I 𝓘(ℝ) 1
          (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k) x :=
        (hflux k x hx).contMDiffAt (hΩ.mem_nhds hx)
      have hdiv_at : ContinuousAt (TauCeti.Manifold.divergence I (X k)) x :=
        (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
          (by norm_num) (by simpa using hX k)).continuous.continuousAt
      have hdf : ContinuousAt
          (horizDeriv I (X k) (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k)) x :=
        (continuousOn_horizDeriv hΩ (hX k).continuous.continuousOn (hflux k)).continuousAt
          (hΩ.mem_nhds hx)
      have hadj_at : ContinuousAt
          (fieldAdjoint I (X k)
            (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k)) x := by
        have hfun : fieldAdjoint I (X k)
            (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k) =
            fun y ↦ -((TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k *
              TauCeti.Manifold.divergence I (X k) y +
              horizDeriv I (X k) (fun z ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u z)) k) y) :=
          funext fun y ↦ by rw [fieldAdjoint_def, ← horizDeriv_def]
        rw [hfun]
        exact ((hfk.continuousAt.mul hdiv_at).add hdf).neg
      exact hadj_at.mul hφ.continuous.continuousAt
    · have hzero : (fun y ↦
          fieldAdjoint I (X k) (fun z ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u z)) k) y *
            φ y) =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (hsub h)] with y hy
        simp [hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hzero
  have hintL : ∀ k ∈ Finset.univ, IntegrableOn
      (fun x ↦ fieldAdjoint I (X k)
        (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k) x * φ x)
      Ω (TauCeti.riemannianVolume I M) := fun k _ ↦
    ((hcontL k).integrable_of_hasCompactSupport hφc.mul_left).integrableOn
  have hcontR : ∀ k : Fin N, Continuous (fun x ↦
      (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u x)) k * horizDeriv I (X k) φ x) := by
    intro k
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ Ω
    · have hfk : ContinuousAt
          (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k) x :=
        (hflux k).continuousOn.continuousAt (hΩ.mem_nhds hx)
      exact hfk.mul (continuous_horizDeriv (hX k).continuous hφ).continuousAt
    · have hne : x ∉ tsupport φ := fun h ↦ hx (hsub h)
      have hnh : (tsupport φ)ᶜ ∈ 𝓝 x := (isClosed_tsupport φ).isOpen_compl.mem_nhds hne
      have hzero : (fun y ↦
          (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k * horizDeriv I (X k) φ y) =ᶠ[𝓝 x]
          0 := by
        filter_upwards [hnh] with y hy
        simp [horizDeriv_eq_zero_of_notMem_tsupport hy]
      exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hzero
  have hintR : ∀ k ∈ Finset.univ, IntegrableOn
      (fun x ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u x)) k * horizDeriv I (X k) φ x)
      Ω (TauCeti.riemannianVolume I M) := fun k _ ↦
    ((hcontR k).integrable_of_hasCompactSupport (hφc.horizDeriv I).mul_left).integrableOn
  have hL : (fun x ↦ pSubLaplacian I X p u x * φ x) =
      fun x ↦ ∑ k : Fin N, fieldAdjoint I (X k)
        (fun y ↦ (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u y)) k) x * φ x := by
    funext x
    rw [pSubLaplacian_def, Finset.sum_mul]
  have hR : (fun x ↦ ⟪TauCeti.PDE.pLaplaceVec p (horizGradAt I X u x), horizGradAt I X φ x⟫_ℝ) =
      fun x ↦ ∑ k : Fin N,
        (TauCeti.PDE.pLaplaceVec p (horizGradAt I X u x)) k * horizDeriv I (X k) φ x := by
    funext x
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, mul_comm, horizGradAt_apply]
  rw [hL, hR, integral_finsetSum _ hintL, integral_finsetSum _ hintR]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact setIntegral_fieldAdjoint_mul_eq_setIntegral_mul_horizDeriv (hX k) hΩ (hflux k) hφ hφc hsub

/-- **Local integration by parts for the linear sub-Laplacian** on an open domain `Ω ⊆ M`, for
`u ∈ C²(Ω)` and `φ ∈ C_c¹(Ω)`. -/
theorem setIntegral_subLaplacian_mul_eq {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x}
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k))) {Ω : Set M} (hΩ : IsOpen Ω)
    {u φ : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u Ω)
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, subLaplacian I X u x * φ x ∂TauCeti.riemannianVolume I M =
      ∫ x in Ω, ⟪horizGradAt I X u x, horizGradAt I X φ x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
  have hflux : ∀ k, ContMDiffOn I 𝓘(ℝ) 1
      (fun y ↦ (TauCeti.PDE.pLaplaceVec 2 (horizGradAt I X u y)) k) Ω := by
    intro k
    simpa only [TauCeti.PDE.pLaplaceVec_two, horizGradAt_apply, horizDeriv_def] using
      (hu.contMDiffOn_mvfderiv_apply hΩ (hX k).contMDiffOn (by norm_num))
  simpa only [pSubLaplacian_two, TauCeti.PDE.pLaplaceVec_two] using
    setIntegral_pSubLaplacian_mul_eq hX hΩ hflux hφ hφc hsub

/-- **Classical-to-weak bridge for the $p$-sub-Laplacian**: for $u \in C^1(\Omega) \cap
S_X^{1,p}(\Omega)$ with $C^1(\Omega)$ flux and $\varphi \in C_c^1(\Omega)$, the weak pairing
$\mathcal{A}_{p,X}(u, \varphi)$ equals $\int_\Omega (\mathcal{L}_p u)\,\varphi\,dV$. -/
theorem weakSubLaplaceForm_ofContMDiff_ofCompactContMDiff {Ω : Opens M} {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x}
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k))) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u φ : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 1 u (Ω : Set M))
    (hu_mem : MemLp u p ((TauCeti.riemannianVolume I M).restrict (Ω : Set M)))
    (hug_mem : MemLp (horizGradAt I X u) p ((TauCeti.riemannianVolume I M).restrict (Ω : Set M)))
    (hflux : ∀ k, ContMDiffOn I 𝓘(ℝ) 1
      (fun y ↦ (TauCeti.PDE.pLaplaceVec p.toReal (horizGradAt I X u y)) k) (Ω : Set M))
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (Ω : Set M)) :
    weakSubLaplaceForm
      (horizSobolev.ofContMDiff (I := I) (μ := TauCeti.riemannianVolume I M) (Ω := Ω) (X := X)
        (p := p) hu hu_mem hug_mem)
      (horizSobolevZero.toHorizSobolev
        (horizSobolevZero.ofCompactContMDiff (I := I) (μ := TauCeti.riemannianVolume I M)
          (Ω := Ω) (X := X) (p := p) (fun k ↦ (hX k).continuous) hφ hφc hsub)) =
      ∫ x in Ω, pSubLaplacian I X p.toReal u x * φ x ∂TauCeti.riemannianVolume I M := by
  rw [weakSubLaplaceForm_def]
  have hgu := horizSobolev.grad_ofContMDiff_ae (I := I) (μ := TauCeti.riemannianVolume I M)
    (Ω := Ω) (X := X) (p := p) hu hu_mem hug_mem
  have hgφ : horizSobolev.grad (horizSobolevZero.toHorizSobolev
      (horizSobolevZero.ofCompactContMDiff (I := I) (μ := TauCeti.riemannianVolume I M)
        (Ω := Ω) (X := X) (p := p) (fun k ↦ (hX k).continuous) hφ hφc hsub))
      =ᵐ[(TauCeti.riemannianVolume I M).restrict (Ω : Set M)] horizGradAt I X φ := by
    rw [horizSobolevZero.grad_toHorizSobolev]
    exact horizSobolevZero.grad_ofCompactContMDiff_ae (fun k ↦ (hX k).continuous) hφ hφc hsub
  have hint_eq : ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizSobolev.grad
      (horizSobolev.ofContMDiff (I := I) (μ := TauCeti.riemannianVolume I M) (Ω := Ω) (X := X)
        (p := p) hu hu_mem hug_mem) x),
      horizSobolev.grad (horizSobolevZero.toHorizSobolev
        (horizSobolevZero.ofCompactContMDiff (I := I) (μ := TauCeti.riemannianVolume I M)
          (Ω := Ω) (X := X) (p := p) (fun k ↦ (hX k).continuous) hφ hφc hsub)) x⟫_ℝ
      ∂TauCeti.riemannianVolume I M =
      ∫ x in Ω, ⟪TauCeti.PDE.pLaplaceVec p.toReal (horizGradAt I X u x),
        horizGradAt I X φ x⟫_ℝ ∂TauCeti.riemannianVolume I M := by
    refine integral_congr_ae ?_
    filter_upwards [hgu, hgφ] with x hx1 hx2
    rw [hx1, hx2]
  rw [hint_eq]
  exact (setIntegral_pSubLaplacian_mul_eq hX Ω.isOpen hflux hφ hφc hsub).symm

/-- **Classical-to-weak bridge for the linear sub-Laplacian**: for $u \in C^2(\Omega) \cap
S_X^{1,2}(\Omega)$ and $\varphi \in C_c^1(\Omega)$, $\mathcal{A}_{2,X}(u, \varphi) =
\int_\Omega (\mathcal{L} u)\,\varphi\,dV$. -/
theorem weakSubLaplaceForm_two_ofContMDiff_ofCompactContMDiff {Ω : Opens M} {N : ℕ}
    {X : Fin N → (x : M) → TangentSpace I x}
    (hX : ∀ k, ContMDiff I I.tangent 1 (T% (X k)))
    {u φ : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ) 2 u (Ω : Set M))
    (hu_mem : MemLp u 2 ((TauCeti.riemannianVolume I M).restrict (Ω : Set M)))
    (hug_mem : MemLp (horizGradAt I X u) 2 ((TauCeti.riemannianVolume I M).restrict (Ω : Set M)))
    (hφ : ContMDiff I 𝓘(ℝ) 1 φ) (hφc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (Ω : Set M)) :
    weakSubLaplaceForm
      (horizSobolev.ofContMDiff (I := I) (μ := TauCeti.riemannianVolume I M) (Ω := Ω) (X := X)
        (p := 2) (hu.of_le (by norm_num)) hu_mem hug_mem)
      (horizSobolevZero.toHorizSobolev
        (horizSobolevZero.ofCompactContMDiff (I := I) (μ := TauCeti.riemannianVolume I M)
          (Ω := Ω) (X := X) (p := 2) (fun k ↦ (hX k).continuous) hφ hφc hsub)) =
      ∫ x in Ω, subLaplacian I X u x * φ x ∂TauCeti.riemannianVolume I M := by
  have hflux : ∀ k, ContMDiffOn I 𝓘(ℝ) 1
      (fun y ↦ (TauCeti.PDE.pLaplaceVec (2 : ℝ≥0∞).toReal (horizGradAt I X u y)) k)
      (Ω : Set M) := by
    intro k
    simpa only [ENNReal.toReal_ofNat, TauCeti.PDE.pLaplaceVec_two, horizGradAt_apply,
      horizDeriv_def] using
      (hu.contMDiffOn_mvfderiv_apply Ω.isOpen (hX k).contMDiffOn (by norm_num))
  simpa only [ENNReal.toReal_ofNat, pSubLaplacian_two] using
    weakSubLaplaceForm_ofContMDiff_ofCompactContMDiff hX (hu.of_le (by norm_num)) hu_mem hug_mem
      hflux hφ hφc hsub

end ClassicalBridge

section WeakSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MeasurableSpace M] [OpensMeasurableSpace M]
  {μ : Measure M} {Ω : Opens M} {N : ℕ} {X : Fin N → (x : M) → TangentSpace I x}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma continuous_signedPow_real {r : ℝ} (hr : 1 < r) :
    Continuous fun t : ℝ ↦ |t| ^ (r - 2) * t := by
  have heq : (fun t : ℝ ↦ |t| ^ (r - 2) * t) =
      fun t ↦ TauCeti.PDE.pLaplaceVec r ((EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ t) 0 := by
    funext t
    rw [TauCeti.PDE.pLaplaceVec_def]
    have hnorm : ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))‖ = |t| := by
      rw [EuclideanSpace.norm_eq]
      simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    change |t| ^ (r - 2) * t =
      (‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))‖ ^ (r - 2) •
        (WithLp.toLp 2 (fun _ : Fin 1 ↦ t) : EuclideanSpace ℝ (Fin 1))) 0
    rw [hnorm]
    simp
  rw [heq]
  have hmap : Continuous (fun t : ℝ ↦
      ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ : Fin 1 ↦ t))) :=
    (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_id)
  exact (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.comp
    ((TauCeti.PDE.continuous_pLaplaceVec hr).comp hmap)

/-- For $1 < p < \infty$ and $u \in S_X^{1,p}(\Omega)$, the signed power
$\lvert u_{\mathrm{val}}\rvert^{p-2} u_{\mathrm{val}}$ lies in $L^{p/(p-1)}(\Omega, \mu)$. -/
theorem memLp_signedPow_horizSobolev_value (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) :
    MemLp (fun x ↦ |horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x)
      (ENNReal.conjExponent p) (μ.restrict (Ω : Set M)) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  obtain ⟨hq0, hq_top, hq_eq⟩ := conjExponent_props hp1 hp_top
  rw [← integrable_norm_rpow_iff
    ((continuous_signedPow_real hp_gt).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (horizSobolev.value u))) hq0 hq_top]
  have hnorm_eq : (fun x ↦ ‖|horizSobolev.value u x| ^ (p.toReal - 2) *
      horizSobolev.value u x‖ ^ (ENNReal.conjExponent p).toReal) =
      fun x ↦ ‖horizSobolev.value u x‖ ^ p.toReal := by
    funext x
    rcases eq_or_ne (horizSobolev.value u x) 0 with hx0 | hx0
    · have hq_pos : 0 < (ENNReal.conjExponent p).toReal := ENNReal.toReal_pos hq0 hq_top
      have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
      simp [hx0, Real.zero_rpow hq_pos.ne', Real.zero_rpow hp_pos.ne']
    · have hax : ‖|horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x‖ =
          |horizSobolev.value u x| ^ (p.toReal - 1) := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_add_one (abs_ne_zero.mpr hx0) (p.toReal - 2)]
        congr 1; ring
      rw [hax, hq_eq, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (sub_pos.mpr hp_gt).ne',
        Real.norm_eq_abs]
  rw [hnorm_eq]
  exact (horizSobolev.memLp_value u).integrable_norm_rpow (zero_lt_one.trans hp1).ne' hp_top

/-- Integrability of $\lvert u\rvert^{p-2} u\,\varphi$ on $\Omega$ for $1 < p < \infty$,
$u \in S_X^{1,p}(\Omega)$, and $\varphi \in \mathring{S}_X^{1,p}(\Omega)$. -/
theorem integrable_signedPow_horizSobolev_value_mul (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (u : horizSobolev I μ Ω X p) (φ : horizSobolevZero I μ Ω X p) :
    Integrable (fun x ↦
      (|horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x) *
        horizSobolevZero.value φ x) (μ.restrict (Ω : Set M)) := by
  simpa only [ContinuousLinearMap.mul_apply'] using memLp_one_iff_integrable.mp <|
    (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
      (memLp_signedPow_horizSobolev_value hp1 hp_top u) (horizSobolevZero.memLp_value φ)

/-- **Weak $p$-sub-Laplacian supersolution** on $\Omega$ with parameter $\lambda$:
$\mathcal{A}_{p,X}(u, \varphi) \ge \lambda \int_\Omega \lvert u\rvert^{p-2} u\,\varphi\,d\mu$
for all nonnegative $\varphi \in \mathring{S}_X^{1,p}(\Omega)$. -/
def IsWeakPSubLaplaceSupersol (lam : ℝ) (u : horizSobolev I μ Ω X p) : Prop :=
  ∀ φ : horizSobolevZero I μ Ω X p,
    (∀ᵐ x ∂μ.restrict (Ω : Set M), 0 ≤ horizSobolevZero.value φ x) →
    lam * ∫ x in Ω,
        (|horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x) *
          horizSobolevZero.value φ x ∂μ ≤
      weakSubLaplaceForm u (horizSobolevZero.toHorizSobolev φ)

/-- **Weak $p$-sub-Laplacian subsolution** on $\Omega$ with parameter $\lambda$:
$\mathcal{A}_{p,X}(u, \varphi) \le \lambda \int_\Omega \lvert u\rvert^{p-2} u\,\varphi\,d\mu$
for all nonnegative $\varphi \in \mathring{S}_X^{1,p}(\Omega)$. -/
def IsWeakPSubLaplaceSubsol (lam : ℝ) (u : horizSobolev I μ Ω X p) : Prop :=
  ∀ φ : horizSobolevZero I μ Ω X p,
    (∀ᵐ x ∂μ.restrict (Ω : Set M), 0 ≤ horizSobolevZero.value φ x) →
    weakSubLaplaceForm u (horizSobolevZero.toHorizSobolev φ) ≤
      lam * ∫ x in Ω,
        (|horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x) *
          horizSobolevZero.value φ x ∂μ

/-- **Weak $p$-sub-Laplacian solution / eigenfunction** on $\Omega$ with parameter $\lambda$:
$u \in \mathring{S}_X^{1,p}(\Omega)$ satisfies
$\mathcal{A}_{p,X}(u, \varphi) = \lambda \int_\Omega \lvert u\rvert^{p-2} u\,\varphi\,d\mu$
for all $\varphi \in \mathring{S}_X^{1,p}(\Omega)$. -/
def IsWeakPSubLaplaceSol (lam : ℝ) (u : horizSobolevZero I μ Ω X p) : Prop :=
  ∀ φ : horizSobolevZero I μ Ω X p,
    weakSubLaplaceForm (horizSobolevZero.toHorizSobolev u)
        (horizSobolevZero.toHorizSobolev φ) =
      lam * ∫ x in Ω,
        (|horizSobolevZero.value u x| ^ (p.toReal - 2) * horizSobolevZero.value u x) *
          horizSobolevZero.value φ x ∂μ

theorem isWeakPSubLaplaceSupersol_iff (lam : ℝ) (u : horizSobolev I μ Ω X p) :
    IsWeakPSubLaplaceSupersol lam u ↔
      ∀ φ : horizSobolevZero I μ Ω X p,
        (∀ᵐ x ∂μ.restrict (Ω : Set M), 0 ≤ horizSobolevZero.value φ x) →
        lam * ∫ x in Ω,
            (|horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x) *
              horizSobolevZero.value φ x ∂μ ≤
          weakSubLaplaceForm u (horizSobolevZero.toHorizSobolev φ) := by
  rw [IsWeakPSubLaplaceSupersol]

theorem isWeakPSubLaplaceSubsol_iff (lam : ℝ) (u : horizSobolev I μ Ω X p) :
    IsWeakPSubLaplaceSubsol lam u ↔
      ∀ φ : horizSobolevZero I μ Ω X p,
        (∀ᵐ x ∂μ.restrict (Ω : Set M), 0 ≤ horizSobolevZero.value φ x) →
        weakSubLaplaceForm u (horizSobolevZero.toHorizSobolev φ) ≤
          lam * ∫ x in Ω,
            (|horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x) *
              horizSobolevZero.value φ x ∂μ := by
  rw [IsWeakPSubLaplaceSubsol]

theorem isWeakPSubLaplaceSol_iff (lam : ℝ) (u : horizSobolevZero I μ Ω X p) :
    IsWeakPSubLaplaceSol lam u ↔
      ∀ φ : horizSobolevZero I μ Ω X p,
        weakSubLaplaceForm (horizSobolevZero.toHorizSobolev u)
            (horizSobolevZero.toHorizSobolev φ) =
          lam * ∫ x in Ω,
            (|horizSobolevZero.value u x| ^ (p.toReal - 2) * horizSobolevZero.value u x) *
              horizSobolevZero.value φ x ∂μ := by
  rw [IsWeakPSubLaplaceSol]

theorem IsWeakPSubLaplaceSol.toSupersol {lam : ℝ} {u : horizSobolevZero I μ Ω X p}
    (h : IsWeakPSubLaplaceSol lam u) :
    IsWeakPSubLaplaceSupersol lam (horizSobolevZero.toHorizSobolev u) := by
  intro φ _
  simpa only [horizSobolevZero.value_toHorizSobolev] using (h φ).ge

theorem IsWeakPSubLaplaceSol.toSubsol {lam : ℝ} {u : horizSobolevZero I μ Ω X p}
    (h : IsWeakPSubLaplaceSol lam u) :
    IsWeakPSubLaplaceSubsol lam (horizSobolevZero.toHorizSobolev u) := by
  intro φ _
  simpa only [horizSobolevZero.value_toHorizSobolev] using (h φ).le

theorem isWeakPSubLaplaceSupersol_neg_iff (lam : ℝ) (u : horizSobolev I μ Ω X p) :
    IsWeakPSubLaplaceSupersol lam (-u) ↔ IsWeakPSubLaplaceSubsol lam u := by
  have hval : (horizSobolev.value (-u) : M → ℝ) =ᵐ[μ.restrict (Ω : Set M)]
      -horizSobolev.value u := by
    rw [← horizSobolev.valueL_apply, map_neg, horizSobolev.valueL_apply]
    exact Lp.coeFn_neg _
  have hint_neg : ∀ φ : horizSobolevZero I μ Ω X p,
      ∫ x in Ω, (|horizSobolev.value (-u) x| ^ (p.toReal - 2) * horizSobolev.value (-u) x) *
        horizSobolevZero.value φ x ∂μ =
      -(∫ x in Ω, (|horizSobolev.value u x| ^ (p.toReal - 2) * horizSobolev.value u x) *
        horizSobolevZero.value φ x ∂μ) := by
    intro φ
    rw [← integral_neg]
    refine integral_congr_ae (hval.mono fun x hx ↦ ?_)
    dsimp only [Pi.neg_apply] at hx ⊢
    rw [hx, abs_neg]
    ring
  simp only [IsWeakPSubLaplaceSupersol, IsWeakPSubLaplaceSubsol, weakSubLaplaceForm_neg_left,
    hint_neg, mul_neg, neg_le_neg_iff]

theorem isWeakPSubLaplaceSol_neg_iff (lam : ℝ) (u : horizSobolevZero I μ Ω X p) :
    IsWeakPSubLaplaceSol lam (-u) ↔ IsWeakPSubLaplaceSol lam u := by
  have hval : (horizSobolevZero.value (-u) : M → ℝ) =ᵐ[μ.restrict (Ω : Set M)]
      -horizSobolevZero.value u := by
    rw [← horizSobolevZero.valueL_apply, map_neg, horizSobolevZero.valueL_apply]
    exact Lp.coeFn_neg _
  have hint_neg : ∀ φ : horizSobolevZero I μ Ω X p,
      ∫ x in Ω, (|horizSobolevZero.value (-u) x| ^ (p.toReal - 2) *
          horizSobolevZero.value (-u) x) * horizSobolevZero.value φ x ∂μ =
      -(∫ x in Ω, (|horizSobolevZero.value u x| ^ (p.toReal - 2) *
          horizSobolevZero.value u x) * horizSobolevZero.value φ x ∂μ) := by
    intro φ
    rw [← integral_neg]
    refine integral_congr_ae (hval.mono fun x hx ↦ ?_)
    dsimp only [Pi.neg_apply] at hx ⊢
    rw [hx, abs_neg]
    ring
  have hto : horizSobolevZero.toHorizSobolev (-u) = -horizSobolevZero.toHorizSobolev u := by
    rw [← horizSobolevZero.toHorizSobolevL_apply, map_neg, horizSobolevZero.toHorizSobolevL_apply]
  simp only [IsWeakPSubLaplaceSol, hto, weakSubLaplaceForm_neg_left, hint_neg, mul_neg, neg_inj]

private lemma signedPow_smul_real {r c t : ℝ} :
    |c * t| ^ (r - 2) * (c * t) = (|c| ^ (r - 2) * c) * (|t| ^ (r - 2) * t) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_mul, mul_zero, zero_mul]
  · rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg t)]
    ring

theorem IsWeakPSubLaplaceSupersol.smul_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {lam c : ℝ} (hc : 0 ≤ c) {u : horizSobolev I μ Ω X p}
    (hu : IsWeakPSubLaplaceSupersol lam u) :
    IsWeakPSubLaplaceSupersol lam (c • u) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  intro φ hφ
  have hval : (horizSobolev.value (c • u) : M → ℝ) =ᵐ[μ.restrict (Ω : Set M)]
      c • horizSobolev.value u := by
    rw [← horizSobolev.valueL_apply, map_smul, horizSobolev.valueL_apply]
    exact Lp.coeFn_smul c _
  have hint : ∫ x in Ω, (|horizSobolev.value (c • u) x| ^ (p.toReal - 2) *
      horizSobolev.value (c • u) x) * horizSobolevZero.value φ x ∂μ =
      c ^ (p.toReal - 1) * ∫ x in Ω, (|horizSobolev.value u x| ^ (p.toReal - 2) *
        horizSobolev.value u x) * horizSobolevZero.value φ x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hval.mono fun x hx ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx, signedPow_smul_real, abs_of_nonneg hc]
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · simp [Real.zero_rpow (sub_ne_zero.mpr hp_gt.ne')]
    · rw [← Real.rpow_add_one hc_pos.ne' (p.toReal - 2),
        show p.toReal - 2 + 1 = p.toReal - 1 by ring]
      ring
  rw [weakSubLaplaceForm_smul_left_of_nonneg hp1 hp_top hc, hint, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hu φ hφ) (Real.rpow_nonneg hc _)

theorem IsWeakPSubLaplaceSubsol.smul_nonneg (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {lam c : ℝ} (hc : 0 ≤ c) {u : horizSobolev I μ Ω X p}
    (hu : IsWeakPSubLaplaceSubsol lam u) :
    IsWeakPSubLaplaceSubsol lam (c • u) := by
  have hneg : -(c • u) = c • (-u) :=
    Subtype.ext (by rw [NegMemClass.coe_neg, SetLike.val_smul, SetLike.val_smul,
      NegMemClass.coe_neg, smul_neg])
  rw [← isWeakPSubLaplaceSupersol_neg_iff, hneg]
  exact ((isWeakPSubLaplaceSupersol_neg_iff lam u).mpr hu).smul_nonneg hp1 hp_top hc

theorem IsWeakPSubLaplaceSol.smul (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {lam : ℝ} (c : ℝ) {u : horizSobolevZero I μ Ω X p}
    (hu : IsWeakPSubLaplaceSol lam u) :
    IsWeakPSubLaplaceSol lam (c • u) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  intro φ
  have hval : (horizSobolevZero.value (c • u) : M → ℝ) =ᵐ[μ.restrict (Ω : Set M)]
      c • horizSobolevZero.value u := by
    rw [← horizSobolevZero.valueL_apply, map_smul, horizSobolevZero.valueL_apply]
    exact Lp.coeFn_smul c _
  have hint : ∫ x in Ω, (|horizSobolevZero.value (c • u) x| ^ (p.toReal - 2) *
      horizSobolevZero.value (c • u) x) * horizSobolevZero.value φ x ∂μ =
      (|c| ^ (p.toReal - 2) * c) * ∫ x in Ω, (|horizSobolevZero.value u x| ^ (p.toReal - 2) *
        horizSobolevZero.value u x) * horizSobolevZero.value φ x ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hval.mono fun x hx ↦ ?_)
    dsimp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
    rw [hx, signedPow_smul_real]
    ring
  have hto : horizSobolevZero.toHorizSobolev (c • u) = c • horizSobolevZero.toHorizSobolev u := by
    rw [← horizSobolevZero.toHorizSobolevL_apply, map_smul, horizSobolevZero.toHorizSobolevL_apply]
  rw [hto, weakSubLaplaceForm_smul_left hp1 hp_top, hint, hu φ]
  ring

end WeakSolutions

end SubLaplacian

end
