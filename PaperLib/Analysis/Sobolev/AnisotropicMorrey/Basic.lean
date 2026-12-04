/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Anisotropic $W^{(2,1)}_q(\mathbb{R}^2)$ Predicate and Basic API

Distributional definition and basic algebraic, almost-everywhere congruence, translation, and
classical $C^2$ membership API for the anisotropic Sobolev space $W^{(2,1)}_q(\mathbb{R}^2)$.

## Main declarations

* `TauCeti.MemAnisoW21`: distributional $W^{(2,1)}_q(\mathbb{R}^2)$ predicate.
* `TauCeti.memAnisoW21_def`, `TauCeti.memAnisoW21_iff`: unfolding and `@[simp]` characterization.
* `TauCeti.MemAnisoW21.memLp`, `TauCeti.MemAnisoW21.memLp_xx`, `TauCeti.MemAnisoW21.memLp_y`,
  `TauCeti.MemAnisoW21.integral_mul_xx`, `TauCeti.MemAnisoW21.integral_mul_y`:
  extractors for $L^q$ membership and weak anisotropic derivative identities.
* `TauCeti.memAnisoW21_zero`, `TauCeti.MemAnisoW21.congr_ae`, `TauCeti.MemAnisoW21.smul`,
  `TauCeti.MemAnisoW21.add`, `TauCeti.MemAnisoW21.neg`, `TauCeti.MemAnisoW21.sub`,
  `TauCeti.MemAnisoW21.translate`, `TauCeti.memAnisoW21_of_contDiff`: closure and classical $C^2$
  membership lemmas.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped ContDiff

local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "e₀" => (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
local notation "e₁" => (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))

section Predicate

/-- Distributional membership in the anisotropic Sobolev space $W^{(2,1)}_q(\mathbb{R}^2)$:
$u, u_{xx}, u_y \in L^q(\mathbb{R}^2)$ satisfy the integration-by-parts identities against every
$C^\infty_c(\mathbb{R}^2)$ test function. -/
def MemAnisoW21 (q : ℝ) (u uxx uy : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal q) volume ∧
  MemLp uxx (ENNReal.ofReal q) volume ∧
  MemLp uy (ENNReal.ofReal q) volume ∧
  ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ z, u z * fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single 0 1)) z
      (EuclideanSpace.single 0 1) = ∫ z, uxx z * φ z) ∧
    (∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single 1 1) = - ∫ z, uy z * φ z)

/-- Definitional unfolding of `TauCeti.MemAnisoW21`. -/
theorem memAnisoW21_def (q : ℝ) (u uxx uy : EuclideanSpace ℝ (Fin 2) → ℝ) :
    MemAnisoW21 q u uxx uy ↔
      MemLp u (ENNReal.ofReal q) volume ∧ MemLp uxx (ENNReal.ofReal q) volume ∧
      MemLp uy (ENNReal.ofReal q) volume ∧
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z, u z * fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single 0 1)) z
          (EuclideanSpace.single 0 1) = ∫ z, uxx z * φ z) ∧
        (∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single 1 1) = - ∫ z, uy z * φ z) :=
  Iff.rfl

@[simp, grind =]
theorem memAnisoW21_iff (q : ℝ) (u uxx uy : EuclideanSpace ℝ (Fin 2) → ℝ) :
    MemAnisoW21 q u uxx uy ↔
      MemLp u (ENNReal.ofReal q) volume ∧ MemLp uxx (ENNReal.ofReal q) volume ∧
      MemLp uy (ENNReal.ofReal q) volume ∧
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ z, u z * fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single 0 1)) z
          (EuclideanSpace.single 0 1) = ∫ z, uxx z * φ z) ∧
        (∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single 1 1) = - ∫ z, uy z * φ z) :=
  Iff.rfl

/-- `L^q` membership of `u` extracted from `MemAnisoW21`. -/
theorem MemAnisoW21.memLp {q : ℝ} {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy) :
    MemLp u (ENNReal.ofReal q) volume := h.1

/-- `L^q` membership of `u_{xx}` extracted from `MemAnisoW21`. -/
theorem MemAnisoW21.memLp_xx {q : ℝ} {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy) :
    MemLp uxx (ENNReal.ofReal q) volume := h.2.1

/-- `L^q` membership of `u_y` extracted from `MemAnisoW21`. -/
theorem MemAnisoW21.memLp_y {q : ℝ} {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy) :
    MemLp uy (ENNReal.ofReal q) volume := h.2.2.1

/-- Weak second-order $x$-derivative identity extracted from `MemAnisoW21`. -/
theorem MemAnisoW21.integral_mul_xx {q : ℝ} {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy)
    {φ : E₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ z, u z * fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single 0 1)) z
      (EuclideanSpace.single 0 1) = ∫ z, uxx z * φ z :=
  (h.2.2.2 φ hφ hφc).1

/-- Weak first-order $y$-derivative identity extracted from `MemAnisoW21`. -/
theorem MemAnisoW21.integral_mul_y {q : ℝ} {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy)
    {φ : E₂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ z, u z * fderiv ℝ φ z (EuclideanSpace.single 1 1) = - ∫ z, uy z * φ z :=
  (h.2.2.2 φ hφ hφc).2

private lemma contDiff_dir {f : E₂ → ℝ} {n : WithTop ℕ∞} (hf : ContDiff ℝ (n + 1) f)
    (v : E₂) : ContDiff ℝ n (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

private lemma hasCompactSupport_dir {f : E₂ → ℝ} (hf : HasCompactSupport f) (v : E₂) :
    HasCompactSupport (fun w ↦ fderiv ℝ f w v) :=
  (hf.fderiv ℝ).comp_left (g := fun A : E₂ →L[ℝ] ℝ ↦ A v) (by simp)

private lemma integrable_mul_of_memLp_of_hasCompactSupport {q : ℝ} (hq : 1 ≤ q)
    {f g : E₂ → ℝ} (hf : MemLp f (ENNReal.ofReal q) volume)
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun z ↦ f z * g z) volume := by
  have hloc := hf.locallyIntegrable (by simpa using ENNReal.ofReal_le_ofReal hq)
  exact (integrableOn_iff_integrable_of_support_subset fun z hz ↦
    subset_tsupport g (Function.support_mul_subset_right f g hz)).1
    ((hloc.integrableOn_isCompact hgc.isCompact).mul_continuousOn hg.continuousOn hgc.isCompact)

private lemma integral_mul_fderiv_eq_neg_of_c1 {f g : E₂ → ℝ}
    (hf : Differentiable ℝ f) (hfc : Continuous f) {v : E₂}
    (hfc1 : Continuous (fun z ↦ fderiv ℝ f z v))
    (hg : Differentiable ℝ g) (hgc : Continuous g) (hgc' : Continuous (fun z ↦ fderiv ℝ g z v))
    (hgs : HasCompactSupport g) :
    ∫ z, f z * fderiv ℝ g z v = - ∫ z, fderiv ℝ f z v * g z :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hfc1.mul hgc).integrable_of_hasCompactSupport hgs.mul_left)
    ((hfc.mul hgc').integrable_of_hasCompactSupport (hasCompactSupport_dir hgs v).mul_left)
    ((hfc.mul hgc).integrable_of_hasCompactSupport hgs.mul_left)
    (fun z _ ↦ hf z) (fun z _ ↦ hg z)

/-- The zero triple belongs to `MemAnisoW21 q` for every exponent `q`. -/
theorem memAnisoW21_zero (q : ℝ) : MemAnisoW21 q 0 0 0 :=
  ⟨MemLp.zero, MemLp.zero, MemLp.zero, fun _ _ _ ↦ by simp⟩

/-- `MemAnisoW21` is invariant under almost-everywhere equality. -/
theorem MemAnisoW21.congr_ae {q : ℝ} {u u' uxx uxx' uy uy' : E₂ → ℝ}
    (h : MemAnisoW21 q u uxx uy) (hu : u =ᵐ[volume] u')
    (hxx : uxx =ᵐ[volume] uxx') (hy : uy =ᵐ[volume] uy') :
    MemAnisoW21 q u' uxx' uy' := by
  refine ⟨h.memLp.ae_eq hu, h.memLp_xx.ae_eq hxx, h.memLp_y.ae_eq hy, fun φ hφ hφc ↦ ?_⟩
  have h1 : (fun z ↦ u' z * fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single 0 1)) z
      (EuclideanSpace.single 0 1)) =ᵐ[volume]
      fun z ↦ u z * fderiv ℝ (fun w ↦ fderiv ℝ φ w (EuclideanSpace.single 0 1)) z
        (EuclideanSpace.single 0 1) :=
    hu.symm.mono fun z hz ↦ by dsimp only; rw [hz]
  have h2 : (fun z ↦ uxx' z * φ z) =ᵐ[volume] fun z ↦ uxx z * φ z :=
    hxx.symm.mono fun z hz ↦ by dsimp only; rw [hz]
  have h3 : (fun z ↦ u' z * fderiv ℝ φ z (EuclideanSpace.single 1 1)) =ᵐ[volume]
      fun z ↦ u z * fderiv ℝ φ z (EuclideanSpace.single 1 1) :=
    hu.symm.mono fun z hz ↦ by dsimp only; rw [hz]
  have h4 : (fun z ↦ uy' z * φ z) =ᵐ[volume] fun z ↦ uy z * φ z :=
    hy.symm.mono fun z hz ↦ by dsimp only; rw [hz]
  rw [integral_congr_ae h1, integral_congr_ae h2, integral_congr_ae h3, integral_congr_ae h4]
  exact h.2.2.2 φ hφ hφc

/-- Scalar multiplication preserves `MemAnisoW21`. -/
theorem MemAnisoW21.smul {q : ℝ} (c : ℝ) {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy) :
    MemAnisoW21 q (c • u) (c • uxx) (c • uy) := by
  refine ⟨h.memLp.const_smul c, h.memLp_xx.const_smul c, h.memLp_y.const_smul c,
    fun φ hφ hφc ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  exact ⟨by rw [h.integral_mul_xx hφ hφc], by rw [h.integral_mul_y hφ hφc, mul_neg]⟩

/-- Addition preserves `MemAnisoW21` for `1 ≤ q`. -/
theorem MemAnisoW21.add {q : ℝ} (hq : 1 ≤ q) {u₁ uxx₁ uy₁ u₂ uxx₂ uy₂ : E₂ → ℝ}
    (h₁ : MemAnisoW21 q u₁ uxx₁ uy₁) (h₂ : MemAnisoW21 q u₂ uxx₂ uy₂) :
    MemAnisoW21 q (u₁ + u₂) (uxx₁ + uxx₂) (uy₁ + uy₂) := by
  refine ⟨h₁.memLp.add h₂.memLp, h₁.memLp_xx.add h₂.memLp_xx, h₁.memLp_y.add h₂.memLp_y,
    fun φ hφ hφc ↦ ?_⟩
  have hφ0 := contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₀
  have hi (f : E₂ → ℝ) (hf : MemLp f (ENNReal.ofReal q) volume) {g : E₂ → ℝ}
      (hg : Continuous g) (hgc : HasCompactSupport g) :=
    integrable_mul_of_memLp_of_hasCompactSupport hq hf hg hgc
  simp only [Pi.add_apply, add_mul]
  exact ⟨by rw [integral_add (hi _ h₁.memLp (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ0 e₀).continuous
      (hasCompactSupport_dir (hasCompactSupport_dir hφc e₀) e₀))
      (hi _ h₂.memLp (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ0 e₀).continuous
      (hasCompactSupport_dir (hasCompactSupport_dir hφc e₀) e₀)),
      integral_add (hi _ h₁.memLp_xx hφ.continuous hφc) (hi _ h₂.memLp_xx hφ.continuous hφc),
      h₁.integral_mul_xx hφ hφc, h₂.integral_mul_xx hφ hφc],
    by rw [integral_add (hi _ h₁.memLp (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₁).continuous
      (hasCompactSupport_dir hφc e₁))
      (hi _ h₂.memLp (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₁).continuous
      (hasCompactSupport_dir hφc e₁)),
      integral_add (hi _ h₁.memLp_y hφ.continuous hφc) (hi _ h₂.memLp_y hφ.continuous hφc),
      h₁.integral_mul_y hφ hφc, h₂.integral_mul_y hφ hφc, neg_add]⟩

/-- Negation preserves `MemAnisoW21`. -/
theorem MemAnisoW21.neg {q : ℝ} {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy) :
    MemAnisoW21 q (-u) (-uxx) (-uy) := by simpa using h.smul (-1)

/-- Subtraction preserves `MemAnisoW21` for `1 ≤ q`. -/
theorem MemAnisoW21.sub {q : ℝ} (hq : 1 ≤ q) {u₁ uxx₁ uy₁ u₂ uxx₂ uy₂ : E₂ → ℝ}
    (h₁ : MemAnisoW21 q u₁ uxx₁ uy₁) (h₂ : MemAnisoW21 q u₂ uxx₂ uy₂) :
    MemAnisoW21 q (u₁ - u₂) (uxx₁ - uxx₂) (uy₁ - uy₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hq h₂.neg

/-- Translation invariance of `MemAnisoW21`. -/
theorem MemAnisoW21.translate {q : ℝ} {u uxx uy : E₂ → ℝ} (h : MemAnisoW21 q u uxx uy)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    MemAnisoW21 q (fun z ↦ u (z + z₀)) (fun z ↦ uxx (z + z₀)) (fun z ↦ uy (z + z₀)) := by
  have hmp : MeasurePreserving (· + z₀) volume volume := measurePreserving_add_right volume z₀
  refine ⟨h.memLp.comp_measurePreserving hmp, h.memLp_xx.comp_measurePreserving hmp,
    h.memLp_y.comp_measurePreserving hmp, fun φ hφ hφc ↦ ?_⟩
  let ψ : E₂ → ℝ := fun w ↦ φ (w - z₀)
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hd1 (w v : E₂) : fderiv ℝ ψ w v = fderiv ℝ φ (w - z₀) v := by
    have hc := (hφ.differentiable (by simp) (w - z₀)).hasFDerivAt.comp w
      ((hasFDerivAt_id w).sub_const z₀)
    simpa [ψ, Function.comp_def] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L v) hc.fderiv
  have hd2 (w : E₂) : fderiv ℝ (fun t ↦ fderiv ℝ ψ t e₀) w e₀ =
      fderiv ℝ (fun t ↦ fderiv ℝ φ t e₀) (w - z₀) e₀ := by
    rw [show (fun t ↦ fderiv ℝ ψ t e₀) = fun t ↦ fderiv ℝ φ (t - z₀) e₀ from
      funext fun t ↦ hd1 t e₀]
    have hc := ((contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₀).differentiable (by simp)
      (w - z₀)).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z₀)
    simpa [Function.comp_def] using congrArg (fun L : E₂ →L[ℝ] ℝ ↦ L e₀) hc.fderiv
  have h_eq (a b : E₂ → ℝ) (hab : ∀ z, b z = a (z + z₀)) : (∫ z, b z) = ∫ w, a w := by
    rw [← integral_add_right_eq_self a z₀]; exact integral_congr_ae (ae_of_all _ hab)
  rw [h_eq (fun w ↦ u w * fderiv ℝ (fun t ↦ fderiv ℝ ψ t e₀) w e₀)
      (fun z ↦ u (z + z₀) * fderiv ℝ (fun t ↦ fderiv ℝ φ t e₀) z e₀)
      (fun z ↦ by rw [hd2 (z + z₀), add_sub_cancel_right]),
    h_eq (fun w ↦ uxx w * ψ w) (fun z ↦ uxx (z + z₀) * φ z) (fun z ↦ by simp [ψ]),
    h_eq (fun w ↦ u w * fderiv ℝ ψ w e₁) (fun z ↦ u (z + z₀) * fderiv ℝ φ z e₁)
      (fun z ↦ by rw [hd1 (z + z₀) e₁, add_sub_cancel_right]),
    h_eq (fun w ↦ uy w * ψ w) (fun z ↦ uy (z + z₀) * φ z) (fun z ↦ by simp [ψ])]
  exact h.2.2.2 ψ hψ (hφc.comp_homeomorph (Homeomorph.subRight z₀))

/-- Classical `C^2` functions whose values and anisotropic derivatives lie in `L^q` belong to
`MemAnisoW21`. -/
theorem memAnisoW21_of_contDiff {q : ℝ} {u : E₂ → ℝ} (hu : ContDiff ℝ 2 u)
    (huL : MemLp u (ENNReal.ofReal q) volume)
    (hxxL : MemLp (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single 0 1)) z
      (EuclideanSpace.single 0 1)) (ENNReal.ofReal q) volume)
    (hyL : MemLp (fun z ↦ fderiv ℝ u z (EuclideanSpace.single 1 1))
      (ENNReal.ofReal q) volume) :
    MemAnisoW21 q u
      (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single 0 1)) z
        (EuclideanSpace.single 0 1))
      (fun z ↦ fderiv ℝ u z (EuclideanSpace.single 1 1)) := by
  refine ⟨huL, hxxL, hyL, fun φ hφ hφc ↦ ?_⟩
  have hu0 := contDiff_dir (n := 1) hu e₀
  have hφ0 := contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₀
  have hφ0c := hasCompactSupport_dir hφc e₀
  have hibp1 := integral_mul_fderiv_eq_neg_of_c1 (hu.differentiable (by norm_num)) hu.continuous
    hu0.continuous (hφ0.differentiable (by simp)) hφ0.continuous
    (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ0 e₀).continuous hφ0c
  have hibp2 := integral_mul_fderiv_eq_neg_of_c1 (hu0.differentiable one_ne_zero) hu0.continuous
    (contDiff_dir (n := 0) hu0 e₀).continuous (hφ.differentiable (by simp)) hφ.continuous
    hφ0.continuous hφc
  have hibp_y := integral_mul_fderiv_eq_neg_of_c1 (hu.differentiable (by norm_num)) hu.continuous
    (contDiff_dir (n := 1) hu e₁).continuous (hφ.differentiable (by simp)) hφ.continuous
    (contDiff_dir (n := (∞ : WithTop ℕ∞)) hφ e₁).continuous hφc
  exact ⟨by rw [hibp1, hibp2, neg_neg], hibp_y⟩

end Predicate

end TauCeti
