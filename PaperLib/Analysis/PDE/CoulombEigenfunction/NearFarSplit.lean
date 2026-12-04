/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.DerivativeBootstrap
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Near/Far Yukawa Splitting for Single-Particle Coulomb Derivatives

Provides the inductive regularity predicate `SingleParticleBound`, shifted-particle geometry
estimates, measurability and linear-multiplier helpers, and the near/far Yukawa resolvent
decomposition for weak Coulomb eigenfunctions:

* `SingleParticleBound`, `rDist_shift_gt_half`, `psi_shift_bound_of_ih`: coordinate-shift
  regularity and exponential bounds inside `ball 0 (rDist R i z / 2048)`.
* `far_term_U_integral_le`, `far_term_smooth_and_bounds`: $C^\infty$ regularity and
  $\Lambda^{-1} r_0^{-(k-1)} e^{-\kappa \|z\|}$ derivative bounds for the far Yukawa integral.
* `coulomb_near_far_decomp`: exact near/far splitting of $\psi'(z + e_i(u))$ into the constant
  term, smooth far integral, near-linear Yukawa term, near $V_i$ term, and near $V_{\hat{i}}$
  term.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace

section NearFarSplit

/-! ### Measurability, Linear Multipliers, and Difference-Quotient Helpers -/

private lemma isNegInvariant_volume_config' (N : ℕ) :
    (volume : Measure (Config N)).IsNegInvariant :=
  ⟨(LinearIsometryEquiv.neg ℝ).measurePreserving.map_eq⟩

private lemma exp_neg_mul_norm_le_tri' {E : Type*} [NormedAddCommGroup E] {κ : ℝ}
    (hκ : 0 ≤ κ) (x y : E) :
    Real.exp (-κ * ‖y‖) ≤ Real.exp (-κ * ‖x‖) * Real.exp (κ * ‖x - y‖) := by
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  have := norm_add_le (x - y) y; rw [sub_add_cancel] at this; nlinarith

/-- Measurability of the total Coulomb potential `coulombPotential R Z`. -/
theorem coulombPotential_measurable {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : Measurable (coulombPotential (N := N) R Z) := by
  rw [funext (coulombPotential_def R Z)]
  refine (Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun j _ ↦
    measurable_const.div ((PiLp.continuous_apply 2 _ j).sub
      continuous_const).norm.measurable).neg.add
    (Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦ by
      split_ifs
      · exact measurable_const.div (((PiLp.continuous_apply 2 _ j).sub
          (PiLp.continuous_apply 2 _ k)).norm.measurable)
      · exact measurable_const)

/-- Measurability of the single-particle Coulomb potential `particlePotential R Z i`. -/
theorem particlePotential_measurable {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) : Measurable (particlePotential (N := N) R Z i) := by
  rw [funext (particlePotential_def R Z i)]
  exact (Finset.measurable_sum _ fun _ _ ↦
    measurable_const.div ((PiLp.continuous_apply 2 _ i).sub
      continuous_const).norm.measurable).neg.add
    (Finset.measurable_sum _ fun k _ ↦ measurable_const.div (((PiLp.continuous_apply 2 _ i).sub
      (PiLp.continuous_apply 2 _ k)).norm.measurable))

/-- Measurability of the reduced Coulomb potential `coulombPotentialWithout R Z i`. -/
theorem coulombPotentialWithout_measurable {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) : Measurable (coulombPotentialWithout (N := N) R Z i) := by
  rw [show coulombPotentialWithout (N := N) R Z i =
      fun x ↦ coulombPotential R Z x - particlePotential R Z i x from
    funext fun x ↦ by linarith [coulombPotential_eq_without_add_particle R Z i x]]
  exact (coulombPotential_measurable R Z).sub (particlePotential_measurable R Z i)

/-- Global exponential-weighted difference bound combining local Kato Lipschitz and decay. -/
theorem norm_psi_sub_le_global_exp {N : ℕ} {κ C_kato M₀ : ℝ} (hκ : 0 ≤ κ)
    (hCk : 0 ≤ C_kato) (hM₀ : 0 ≤ M₀) {ψ' : Config N → ℂ}
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    (x y : Config N) :
    ‖ψ' y - ψ' x‖ ≤ (C_kato + 2 * M₀) * (1 + Real.exp (κ * ‖x - y‖)) *
      Real.exp (-κ * ‖x‖) * ‖x - y‖ := by
  have hexp_ge : 1 ≤ 1 + Real.exp (κ * ‖x - y‖) := by
    linarith [(Real.exp_pos (κ * ‖x - y‖)).le]
  by_cases h1 : ‖x - y‖ ≤ 1
  · rw [norm_sub_rev]
    have hc : C_kato ≤ (C_kato + 2 * M₀) * (1 + Real.exp (κ * ‖x - y‖)) := by nlinarith
    exact (hLip x y h1).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) (norm_nonneg _)).trans_eq (by ring))
  · push Not at h1
    have hle : M₀ ≤ C_kato + 2 * M₀ := by linarith
    have h1le : 1 ≤ ‖x - y‖ := h1.le
    calc ‖ψ' y - ψ' x‖ ≤ ‖ψ' y‖ + ‖ψ' x‖ := norm_sub_le _ _
      _ ≤ M₀ * (Real.exp (-κ * ‖x‖) * Real.exp (κ * ‖x - y‖)) +
            M₀ * Real.exp (-κ * ‖x‖) :=
          add_le_add ((hdec y).trans (mul_le_mul_of_nonneg_left
            (exp_neg_mul_norm_le_tri' hκ x y) hM₀)) (hdec x)
      _ = M₀ * (1 + Real.exp (κ * ‖x - y‖)) * Real.exp (-κ * ‖x‖) * 1 := by ring
      _ ≤ (C_kato + 2 * M₀) * (1 + Real.exp (κ * ‖x - y‖)) *
            Real.exp (-κ * ‖x‖) * ‖x - y‖ := by
          gcongr

/-- Continuous linear map embedding `ℝ³` into the `i`-th particle coordinate of `Config N`. -/
@[expose]
def particleEmbedCLM {N : ℕ} (i : Fin N) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] Config N :=
  LinearMap.mkContinuous
    { toFun := particleEmbed i, map_add' := particleEmbed_add i, map_smul' := particleEmbed_smul i }
    1 fun u ↦ by rw [LinearMap.coe_mk, AddHom.coe_mk, one_mul, norm_particleEmbed]

@[simp]
theorem particleEmbedCLM_apply {N : ℕ} (i : Fin N) (u : EuclideanSpace ℝ (Fin 3)) :
    particleEmbedCLM i u = particleEmbed i u := by simp [particleEmbedCLM]

theorem norm_particleEmbedCLM_le {N : ℕ} (i : Fin N) : ‖particleEmbedCLM i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Real-linear multiplication by a complex scalar `c : ℂ` on `ℂ`. -/
@[expose]
def mulCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := (c * ·)
      map_add' := mul_add c
      map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring }
    ‖c‖ fun x ↦ (norm_mul c x).le

@[simp]
theorem mulCLM_apply (c z : ℂ) : mulCLM c z = c * z := by simp [mulCLM]

theorem norm_mulCLM_le (c : ℂ) : ‖mulCLM c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

/-- Real-linear multiplication by `c : ℂ` on `m`-linear maps `(ℝ³)^m → ℂ`. -/
@[expose]
def mulComplexCLM (m : ℕ) (c : ℂ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
  LinearMap.mkContinuous
    { toFun := (mulCLM c).compContinuousMultilinearMap
      map_add' := fun M₁ M₂ ↦ by ext w; simp [mulCLM_apply, mul_add]
      map_smul' := fun r M ↦ by ext w; simp [mulCLM_apply, Complex.real_smul]; ring }
    ‖c‖ fun M ↦ (ContinuousLinearMap.norm_compContinuousMultilinearMap_le (mulCLM c) M).trans
      (mul_le_mul_of_nonneg_right (norm_mulCLM_le c) (norm_nonneg M))

@[simp]
theorem mulComplexCLM_apply (m : ℕ) (c : ℂ)
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 3)) ℂ)
    (w : Fin m → EuclideanSpace ℝ (Fin 3)) :
    mulComplexCLM m c M w = c * M w := by simp [mulComplexCLM, mulCLM_apply]

theorem norm_mulComplexCLM_le (m : ℕ) (c : ℂ) : ‖mulComplexCLM m c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

/-- If `f` is `ContDiffOn ℝ 2` on `ball 0 ρ`, then `fderiv ℝ f` is `ContDiffOn ℝ 1` there. -/
theorem contDiffOn_fderiv_of_succ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ρ : ℝ} {f : EuclideanSpace ℝ (Fin 3) → F} (hf : ContDiffOn ℝ 2 f (ball 0 ρ)) :
    ContDiffOn ℝ 1 (fderiv ℝ f) (ball 0 ρ) :=
  hf.fderiv_of_isOpen isOpen_ball (by norm_cast)

/-- Coordinate difference-quotient bound from an `fderiv` bound on `ball 0 ρ`. -/
theorem norm_diffQuot_le_of_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin 3) → F} {ρ B : ℝ}
    (hg : ContDiffOn ℝ 1 g (ball 0 ρ)) (hB : ∀ u ∈ ball 0 ρ, ‖fderiv ℝ g u‖ ≤ B)
    (a : Fin 3) {s : ℝ} (hs0 : s ≠ 0) (hs : |s| < ρ) :
    ‖s⁻¹ • (g (s • EuclideanSpace.single a (1 : ℝ)) - g 0)‖ ≤ B := by
  let e := EuclideanSpace.single a (1 : ℝ)
  have hmem : ∀ t ∈ uIcc (0 : ℝ) s, t • e ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) ρ :=
    fun t ht ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
      have hs' := abs_lt.mp hs
      rcases le_total 0 s with hs_nn | hs_np
      · rw [uIcc_of_le hs_nn] at ht; rw [abs_of_nonneg ht.1]; exact ht.2.trans_lt hs'.2
      · rw [uIcc_of_ge hs_np] at ht; rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, hs'.1, hs'.2]
  simpa [e] using norm_sub_div_le_of_hasDerivAt (f := fun t : ℝ ↦ g (t • e))
    (f' := fun t : ℝ ↦ fderiv ℝ g (t • e) e) hs0
    (fun t ht ↦ by
      have hfd := ((hg.differentiableOn one_ne_zero (t • e) (hmem t ht)).differentiableAt
        (isOpen_ball.mem_nhds (hmem t ht))).hasFDerivAt
      have hc := hfd.comp_hasDerivAt t ((hasDerivAt_id t).smul_const e)
      simp only [one_smul] at hc; exact hc)
    (fun t ht ↦ ((fderiv ℝ g (t • e)).le_opNorm e).trans
      (by rw [norm_euclideanSingle a, mul_one]; exact hB _ (hmem t ht)))

/-- Coordinate difference-quotient oscillation bound from an `α`-Hölder modulus of `fderiv`. -/
theorem norm_diffQuot_sub_diffQuot_holder_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin 3) → F} {ε L α : ℝ} (hε : 0 < ε)
    (hL : 0 ≤ L) (hα : 0 ≤ α) (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ε)))
    (hmod : ∀ u ∈ ball 0 (2 * ε), ‖fderiv ℝ g u - fderiv ℝ g 0‖ ≤ L * ‖u‖ ^ α)
    (a : Fin 3) {s₁ s₂ : ℝ} (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0) (hs₁ : |s₁| ≤ ε)
    (hs₂ : |s₂| ≤ ε) :
    ‖s₁⁻¹ • (g (s₁ • EuclideanSpace.single a (1 : ℝ)) - g 0) -
        s₂⁻¹ • (g (s₂ • EuclideanSpace.single a (1 : ℝ)) - g 0)‖ ≤
      2 * (L * ε ^ α) := by
  let e := EuclideanSpace.single a (1 : ℝ)
  have hsub : ∀ s ∈ Icc (-ε) ε, s • e ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * ε) :=
    fun s hs ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
      exact (abs_le.mpr hs).trans_lt (by linarith)
  have hstep : ∀ {t : ℝ}, t ≠ 0 → |t| ≤ ε →
      ‖t⁻¹ • (g (t • e) - g 0) - fderiv ℝ g 0 e‖ ≤ L * ε ^ α :=
    fun {t} ht0 htε ↦ by
      have hu_sub : uIcc (0 : ℝ) t ⊆ Icc (-ε) ε := fun s hs ↦ by
        have htab := abs_le.mp htε
        rcases le_total 0 t with htn | htn
        · rw [uIcc_of_le htn] at hs; exact ⟨by linarith [hs.1], hs.2.trans htab.2⟩
        · rw [uIcc_of_ge htn] at hs; exact ⟨htab.1.trans hs.1, hs.2.trans hε.le⟩
      let φ : ℝ → F := fun r ↦ g (r • e) - r • fderiv ℝ g 0 e
      have hres := norm_sub_div_le_of_hasDerivAt (f := φ)
        (f' := fun r ↦ fderiv ℝ g (r • e) e - fderiv ℝ g 0 e) ht0 (fun s hs ↦ by
          have hm := hsub s (hu_sub hs)
          have hfd := ((hg.differentiableOn one_ne_zero (s • e) hm).differentiableAt
            (isOpen_ball.mem_nhds hm)).hasFDerivAt
          have hd1 : HasDerivAt (fun y ↦ g (y • e)) (fderiv ℝ g (s • e) e) s := by
            have hc := hfd.comp_hasDerivAt s ((hasDerivAt_id s).smul_const e)
            simp only [one_smul] at hc; exact hc
          rw [show φ = (fun y ↦ g (y • e)) - (fun y ↦ y • fderiv ℝ g 0 e) from rfl]
          exact hd1.sub
            (by simpa using (hasDerivAt_id s).smul_const (fderiv ℝ g 0 e))) fun s hs ↦ by
          have hm := hu_sub hs
          calc ‖(fderiv ℝ g (s • e) - fderiv ℝ g 0) e‖
              ≤ ‖fderiv ℝ g (s • e) - fderiv ℝ g 0‖ * ‖e‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ L * ‖s • e‖ ^ α := by
                rw [norm_euclideanSingle a, mul_one]; exact hmod _ (hsub s hm)
            _ ≤ L * ε ^ α := by
                rw [norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
                exact mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg s) (abs_le.mpr hm) hα) hL
      have heq : t⁻¹ • (φ t - φ 0) = t⁻¹ • (g (t • e) - g 0) - fderiv ℝ g 0 e := by
        simp only [φ, zero_smul, sub_zero, smul_sub, inv_smul_smul₀ ht0]; abel
      rwa [heq] at hres
  calc ‖s₁⁻¹ • (g (s₁ • e) - g 0) - s₂⁻¹ • (g (s₂ • e) - g 0)‖
      = ‖(s₁⁻¹ • (g (s₁ • e) - g 0) - fderiv ℝ g 0 e) -
          (s₂⁻¹ • (g (s₂ • e) - g 0) - fderiv ℝ g 0 e)‖ := by abel_nf
    _ ≤ ‖s₁⁻¹ • (g (s₁ • e) - g 0) - fderiv ℝ g 0 e‖ +
          ‖s₂⁻¹ • (g (s₂ • e) - g 0) - fderiv ℝ g 0 e‖ := norm_sub_le _ _
    _ ≤ L * ε ^ α + L * ε ^ α := add_le_add (hstep hs₁0 hs₁) (hstep hs₂0 hs₂)
    _ = 2 * (L * ε ^ α) := by ring

/-- Coordinate difference-quotient oscillation bound from a directional Lipschitz bound on
`fderiv ℝ g` along axis `a`. -/
theorem norm_diffQuot_sub_diffQuot_of_fderiv_lip_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : EuclideanSpace ℝ (Fin 3) → F} {ε L : ℝ} (hε : 0 < ε)
    (hL : 0 ≤ L) (hg : ContDiffOn ℝ 1 g (ball 0 (2 * ε))) (a : Fin 3)
    (hlip : ∀ s : ℝ, |s| ≤ ε →
      ‖fderiv ℝ g (s • EuclideanSpace.single a (1 : ℝ)) - fderiv ℝ g 0‖ ≤ L * |s|)
    {s₁ s₂ : ℝ} (hs₁0 : s₁ ≠ 0) (hs₂0 : s₂ ≠ 0) (hs₁ : |s₁| ≤ ε)
    (hs₂ : |s₂| ≤ ε) :
    ‖s₁⁻¹ • (g (s₁ • EuclideanSpace.single a (1 : ℝ)) - g 0) -
        s₂⁻¹ • (g (s₂ • EuclideanSpace.single a (1 : ℝ)) - g 0)‖ ≤ 2 * L * ε := by
  let e := EuclideanSpace.single a (1 : ℝ)
  have hsub : ∀ s ∈ Icc (-ε) ε, s • e ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (2 * ε) :=
    fun s hs ↦ by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, norm_euclideanSingle a, mul_one]
      exact (abs_le.mpr hs).trans_lt (by linarith)
  have hstep : ∀ {t : ℝ}, t ≠ 0 → |t| ≤ ε →
      ‖t⁻¹ • (g (t • e) - g 0) - fderiv ℝ g 0 e‖ ≤ L * ε := fun {t} ht0 htε ↦ by
    have hu_sub : uIcc (0 : ℝ) t ⊆ Icc (-ε) ε := fun s hs ↦ by
      have htab := abs_le.mp htε
      rcases le_total 0 t with htn | htn
      · rw [uIcc_of_le htn] at hs; exact ⟨by linarith [hs.1], hs.2.trans htab.2⟩
      · rw [uIcc_of_ge htn] at hs; exact ⟨htab.1.trans hs.1, hs.2.trans hε.le⟩
    let φ : ℝ → F := fun r ↦ g (r • e) - r • fderiv ℝ g 0 e
    have hres := norm_sub_div_le_of_hasDerivAt (f := φ)
      (f' := fun r ↦ fderiv ℝ g (r • e) e - fderiv ℝ g 0 e) ht0 (fun s hs ↦ by
        have hm := hsub s (hu_sub hs)
        have hfd := ((hg.differentiableOn one_ne_zero (s • e) hm).differentiableAt
          (isOpen_ball.mem_nhds hm)).hasFDerivAt
        have hd1 : HasDerivAt (fun y ↦ g (y • e)) (fderiv ℝ g (s • e) e) s := by
          have hc := hfd.comp_hasDerivAt s ((hasDerivAt_id s).smul_const e)
          simp only [one_smul] at hc; exact hc
        rw [show φ = (fun y ↦ g (y • e)) - (fun y ↦ y • fderiv ℝ g 0 e) from rfl]
        exact hd1.sub
          (by simpa using (hasDerivAt_id s).smul_const (fderiv ℝ g 0 e))) fun s hs ↦ by
        have hm := hu_sub hs
        calc ‖(fderiv ℝ g (s • e) - fderiv ℝ g 0) e‖
            ≤ ‖fderiv ℝ g (s • e) - fderiv ℝ g 0‖ * ‖e‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ L * |s| := by
              rw [norm_euclideanSingle a, mul_one]; exact hlip s (abs_le.mpr hm)
          _ ≤ L * ε := mul_le_mul_of_nonneg_left (abs_le.mpr hm) hL
    have heq : t⁻¹ • (φ t - φ 0) = t⁻¹ • (g (t • e) - g 0) - fderiv ℝ g 0 e := by
      simp only [φ, zero_smul, sub_zero, smul_sub, inv_smul_smul₀ ht0]; abel
    rwa [heq] at hres
  calc ‖s₁⁻¹ • (g (s₁ • e) - g 0) - s₂⁻¹ • (g (s₂ • e) - g 0)‖
      = ‖(s₁⁻¹ • (g (s₁ • e) - g 0) - fderiv ℝ g 0 e) -
          (s₂⁻¹ • (g (s₂ • e) - g 0) - fderiv ℝ g 0 e)‖ := by abel_nf
    _ ≤ ‖s₁⁻¹ • (g (s₁ • e) - g 0) - fderiv ℝ g 0 e‖ +
          ‖s₂⁻¹ • (g (s₂ • e) - g 0) - fderiv ℝ g 0 e‖ := norm_sub_le _ _
    _ ≤ L * ε + L * ε := add_le_add (hstep hs₁0 hs₁) (hstep hs₂0 hs₂)
    _ = 2 * L * ε := by ring

/-- `ContDiff ℝ 1` regularity of a Yukawa convolution from Fréchet differentiability and a
$1/2$-Hölder modulus on `fderiv`. -/
theorem yukawaConv_contDiff_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {lam M C : ℝ} (hlam : 0 < lam) {g : E → F} (hM : ∀ᵐ y, ‖g y‖ ≤ M) (hC : 0 < C)
    (hmod : ∀ x y : E, ‖fderiv ℝ (yukawaConv lam g) x - fderiv ℝ (yukawaConv lam g) y‖ ≤
      C * lam ^ (-1 / 2 : ℝ) * M * ‖x - y‖ ^ (1 / 2 : ℝ))
    {g' : E → E →L[ℝ] F} (hfd : ∀ x : E, HasFDerivAt (yukawaConv lam g) (g' x) x) :
    ContDiff ℝ 1 (yukawaConv lam g) := by
  obtain ⟨y₀, hy₀⟩ := hM.exists
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hy₀
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hfd x).differentiableAt, continuous_iff_continuousAt.mpr fun x ↦ ?_⟩
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set K : ℝ := C * lam ^ (-1 / 2 : ℝ) * M + 1
  have hK : 0 < K := by positivity
  refine ⟨(ε / K) ^ 2, by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hrpow : ‖y - x‖ ^ (1 / 2 : ℝ) < ε / K := by
    calc ‖y - x‖ ^ (1 / 2 : ℝ) < ((ε / K) ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (norm_nonneg _) hy (by norm_num)
      _ = ε / K := by
          rw [← Real.rpow_natCast (ε / K) 2, ← Real.rpow_mul (by positivity)]
          norm_num
  have hle : C * lam ^ (-1 / 2 : ℝ) * M < K := by dsimp [K]; linarith
  calc ‖fderiv ℝ (yukawaConv lam g) y - fderiv ℝ (yukawaConv lam g) x‖
      ≤ C * lam ^ (-1 / 2 : ℝ) * M * ‖y - x‖ ^ (1 / 2 : ℝ) := hmod y x
    _ ≤ C * lam ^ (-1 / 2 : ℝ) * M * (ε / K) :=
        mul_le_mul_of_nonneg_left hrpow.le (by positivity)
    _ < K * (ε / K) := mul_lt_mul_of_pos_right hle (by positivity)
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-! ### Induction Predicate, Shift Geometry, Far Term, and Near/Far Decomposition -/

/-- Inductive single-particle $C^m$ regularity and exponentially decaying derivative bound for
particle `i` up to order `m`. -/
@[expose]
def SingleParticleBound {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (κ : ℝ) (ψ' : Config N → ℂ) (m : ℕ) (B : ℕ → ℝ) : Prop :=
  (∀ x : Config N, 0 < rDist R i x →
    ContDiffOn ℝ m (fun u ↦ ψ' (x + particleEmbed i u)) (ball 0 (rDist R i x / 4))) ∧
  (∀ k ≤ m, 0 < B k ∧ ∀ x : Config N, 0 < rDist R i x →
    ‖singleDeriv ψ' i k x‖ ≤ B k * (rDist R i x)⁻¹ ^ (k - 1) * Real.exp (-κ * ‖x‖))

/-- Shift geometry inside `ball 0 (rDist R i z / 2048)` when
`‖w‖ < 17 * (rDist R i z / 128)`. -/
theorem rDist_shift_gt_half {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {z w : Config N} {u : EuclideanSpace ℝ (Fin 3)}
    (hz : 0 < rDist R i z) (hw : ‖w‖ < 17 * (rDist R i z / 128))
    (hu : u ∈ ball 0 (rDist R i z / 2048)) :
    rDist R i z / 2 < rDist R i (z - w + particleEmbed i u) ∧
      rDist R i z / 2 < rDist R i (z - w) ∧
      ‖z - (z - w + particleEmbed i u)‖ ≤ 18 * (rDist R i z / 128) ∧
      18 * (rDist R i z / 128) ≤ rDist R i z ∧
      ball (0 : EuclideanSpace ℝ (Fin 3)) (rDist R i z / 2048) ⊆
        ball 0 (rDist R i (z - w) / 4) := by
  set r₀ := rDist R i z
  have hu_n : ‖particleEmbed i u‖ < r₀ / 2048 := by
    rw [norm_particleEmbed]; exact mem_ball_zero_iff.mp hu
  have hdiff1 : ‖z - (z - w + particleEmbed i u)‖ ≤ 18 * (r₀ / 128) := by
    rw [show z - (z - w + particleEmbed i u) = w - particleEmbed i u by abel]
    exact (norm_sub_le _ _).trans (by linarith [hw, hu_n])
  have hr_zw : r₀ / 2 < rDist R i (z - w) := by
    have hlip := abs_rDist_sub_le R i z (z - w); rw [sub_sub_cancel] at hlip
    linarith [(abs_sub_le_iff.mp hlip).1, hw]
  have hr_zwu : r₀ / 2 < rDist R i (z - w + particleEmbed i u) := by
    have hlip := abs_rDist_sub_le R i z (z - w + particleEmbed i u)
    linarith [(abs_sub_le_iff.mp hlip).1, hdiff1]
  refine ⟨hr_zwu, hr_zw, hdiff1, by linarith, fun (v : EuclideanSpace ℝ (Fin 3)) hv ↦ ?_⟩
  rw [mem_ball_zero_iff] at hv ⊢; linarith

/-- Shifted regularity and derivative bounds on `ball 0 (rDist R i z / 2048)` from the
induction hypothesis `SingleParticleBound R i κ ψ' m B`. -/
theorem psi_shift_bound_of_ih {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) {κ : ℝ} (hκ : 0 < κ) {ψ' : Config N → ℂ} {m : ℕ} {B : ℕ → ℝ}
    (hIH : SingleParticleBound R i κ ψ' m B) {z w : Config N}
    (hz : 0 < rDist R i z) (hw : ‖w‖ < 17 * (rDist R i z / 128)) :
    let r₀ := rDist R i z
    let ρ := r₀ / 2048
    ContDiffOn ℝ m (fun u ↦ ψ' (z - w + particleEmbed i u)) (ball 0 ρ) ∧
    ∀ k ≤ m, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u‖ ≤
        B k * 2 ^ (k - 1) * Real.exp κ * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖) := by
  set r₀ := rDist R i z; set ρ := r₀ / 2048
  have hgeom0 := rDist_shift_gt_half R i hz hw
    (mem_ball_self (by positivity : 0 < ρ) : (0 : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 ρ)
  have hrzw : 0 < rDist R i (z - w) := lt_trans (by positivity) hgeom0.2.1
  refine ⟨(hIH.1 (z - w) hrzw).mono hgeom0.2.2.2.2, fun k hk u hu ↦ ?_⟩
  have hgeom := rDist_shift_gt_half R i hz hw hu
  have hsd := (hIH.2 k hk).2 (z - w + particleEmbed i u) (lt_trans (by positivity) hgeom.1)
  have hBk_nn : 0 ≤ B k := (hIH.2 k hk).1.le
  rw [singleDeriv_add_particleEmbed] at hsd
  have hinv_le :
      (rDist R i (z - w + particleEmbed i u))⁻¹ ^ (k - 1) ≤
        2 ^ (k - 1) * r₀⁻¹ ^ (k - 1) := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (inv_nonneg.mpr (rDist_nonneg R i _)) ?_ (k - 1)
    rw [show (2 : ℝ) * r₀⁻¹ = (r₀ / 2)⁻¹ by rw [inv_div]; ring]
    exact inv_anti₀ (by positivity) hgeom.1.le
  have hexp_le :
      Real.exp (-κ * ‖z - w + particleEmbed i u‖) ≤
        Real.exp κ * Real.exp (-κ * ‖z‖) := by
    have htri := exp_neg_mul_norm_le_tri' hκ.le z (z - w + particleEmbed i u)
    have hdist1 : ‖z - (z - w + particleEmbed i u)‖ ≤ 1 :=
      hgeom.2.2.1.trans (hgeom.2.2.2.1.trans (rDist_le_one R i z))
    have hexp1 : Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) ≤ Real.exp κ :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-κ * ‖z - w + particleEmbed i u‖)
        ≤ Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - (z - w + particleEmbed i u)‖) := htri
      _ ≤ Real.exp (-κ * ‖z‖) * Real.exp κ :=
          mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
      _ = Real.exp κ * Real.exp (-κ * ‖z‖) := by ring
  calc ‖iteratedFDeriv ℝ k (fun v ↦ ψ' (z - w + particleEmbed i v)) u‖
      ≤ B k * (rDist R i (z - w + particleEmbed i u))⁻¹ ^ (k - 1) *
          Real.exp (-κ * ‖z - w + particleEmbed i u‖) := hsd
    _ ≤ B k * (2 ^ (k - 1) * r₀⁻¹ ^ (k - 1)) * (Real.exp κ * Real.exp (-κ * ‖z‖)) := by
        gcongr
    _ = B k * 2 ^ (k - 1) * Real.exp κ * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖) := by ring

/-- Weighted integrable majorant `U` for `yukawaKernel (lam / 4) (z - y) * ‖g_far y‖`. -/
theorem far_term_U_integral_le {N M : ℕ} [Nontrivial (Config N)]
    (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) {E κ C_kato M₀ r₀ Λ Cmom : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato)
    (hM₀ : 0 ≤ M₀) (hr₀ : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    (hΛ : max (8 * κ + |E| + 1) 1 ≤ Λ) {ψ' : Config N → ℂ}
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    (hCmom : ∀ {l : ℝ}, 0 < l →
      Integrable (fun z : Config N ↦ ‖z‖ * yukawaKernel l z) volume ∧
        (∫ z : Config N, ‖z‖ * yukawaKernel l z) ≤ Cmom * l⁻¹ ^ 3)
    (z : Config N) :
    let δ := r₀ / 128
    let lam := 128 * Λ / r₀
    let g_far : Config N → ℂ := fun y ↦
      ((lam ^ 2 + E : ℝ) : ℂ) * ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
        ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
    let d : ℝ := (Module.finrank ℝ (Config N) : ℝ)
    let K_far : ℝ := 2 * (C_kato + 2 * M₀) * (Cmom * (4 : ℝ) ^ 3 +
        (2 : ℝ) ^ (d / 2) / 2 * Cmom * (8 : ℝ) ^ 3) +
      M₀ * (2 : ℝ) ^ (d / 2) * coulombWeight N Z * 4
    ∃ U : Config N → ℝ, Integrable U volume ∧ (∀ y, 0 ≤ U y) ∧
      (∀ᵐ y, yukawaKernel (lam / 4) (z - y) * ‖g_far y‖ ≤ U y) ∧
      (∫ y, U y) ≤ K_far * lam⁻¹ * Real.exp (-κ * ‖z‖) := by
  have : (volume : Measure (Config N)).IsNegInvariant := isNegInvariant_volume_config' N
  dsimp only; set δ := r₀ / 128; set lam := 128 * Λ / r₀; set Kψ := C_kato + 2 * M₀
  have hKψ : 0 ≤ Kψ := by positivity
  have hΛ1 : 1 ≤ Λ := le_trans (le_max_right _ _) hΛ
  have hΛ_ge : 8 * κ + |E| + 1 ≤ Λ := le_trans (le_max_left _ _) hΛ
  have hlam : 0 < lam := by positivity
  have hlam_ge_Λ : Λ ≤ lam := by dsimp [lam]; rw [le_div_iff₀ hr₀]; nlinarith
  have h2κ4 : 2 * κ ≤ lam / 4 := by linarith [abs_nonneg E, hΛ_ge, hlam_ge_Λ]
  have hlam_sq_le : lam ^ 2 + |E| ≤ 2 * lam ^ 2 := by
    have h1 : 1 ≤ lam := hΛ1.trans hlam_ge_Λ
    have hE : |E| ≤ lam := by linarith [hΛ_ge, hlam_ge_Λ]
    nlinarith
  have hI1_4 : Integrable (fun y ↦ yukawaKernel (lam / 4) (z - y) * ‖z - y‖) volume := by
    simpa [mul_comm] using (hCmom (by positivity : 0 < lam / 4)).1.comp_sub_left z
  have hI1_8 : Integrable (fun y ↦ yukawaKernel (lam / 8) (z - y) * ‖z - y‖) volume := by
    simpa [mul_comm] using (hCmom (by positivity : 0 < lam / 8)).1.comp_sub_left z
  obtain ⟨hIV, hIV_le⟩ := integral_yukawaKernel_mul_abs_coulombPotential_exp_le R Z hκ.le
    (by positivity : 0 < lam / 4) h2κ4 z
  let U₁ : Config N → ℝ := fun y ↦
    (lam ^ 2 + |E|) * Kψ * Real.exp (-κ * ‖z‖) *
      (yukawaKernel (lam / 4) (z - y) * ‖z - y‖ +
        (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
          (yukawaKernel (lam / 8) (z - y) * ‖z - y‖))
  let U₂ : Config N → ℝ := fun y ↦
    M₀ * Real.exp (-κ * ‖z‖) *
      (Real.exp (κ * ‖z - y‖) * yukawaKernel (lam / 4) (z - y) * |coulombPotential R Z y|)
  let U : Config N → ℝ := U₁ + U₂
  have hU1_int : Integrable U₁ volume := (hI1_4.add (hI1_8.const_mul _)).const_mul _
  have hU2_int : Integrable U₂ volume := hIV.const_mul _
  refine ⟨U, hU1_int.add hU2_int, fun y ↦ by
    have := yukawaKernel_nonneg (lam / 4) (z - y); have := yukawaKernel_nonneg (lam / 8) (z - y)
    dsimp only [U, Pi.add_apply, U₁, U₂]; positivity, ?_, ?_⟩
  · have hne0 : ∀ᵐ y : Config N, z - y ≠ 0 := by
      rw [ae_iff, show {y : Config N | ¬z - y ≠ 0} = {z} by ext y; simp [sub_eq_zero, eq_comm]]
      exact measure_singleton z
    filter_upwards [hne0] with y hy
    have hcut : |1 - radialCutoff (16 * δ) (z - y)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [radialCutoff_nonneg (16 * δ) (z - y),
        radialCutoff_le_one (16 * δ) (z - y)]
    have hlamE : |lam ^ 2 + E| ≤ lam ^ 2 + |E| :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (sq_pos_of_pos hlam)])
    have hg_bd : ‖((lam ^ 2 + E : ℝ) : ℂ) *
            ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
          ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y‖ ≤
        (lam ^ 2 + |E|) * Kψ * (1 + Real.exp (κ * ‖z - y‖)) *
            Real.exp (-κ * ‖z‖) * ‖z - y‖ +
          |coulombPotential R Z y| * (M₀ * Real.exp (-κ * ‖z‖) * Real.exp (κ * ‖z - y‖)) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul hlamE (mul_le_mul hcut (norm_psi_sub_le_global_exp hκ.le hCk hM₀
          hdec hLip z y) (norm_nonneg _) zero_le_one) (by positivity)
          (by positivity)).trans_eq (by ring)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hdec y).trans ((mul_le_mul_of_nonneg_left
          (exp_neg_mul_norm_le_tri' hκ.le z y) hM₀).trans_eq (by ring))) (abs_nonneg _)
    have hexp' : Real.exp (κ * ‖z - y‖) * yukawaKernel (lam / 4) (z - y) * ‖z - y‖ ≤
        (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
          (yukawaKernel (lam / 8) (z - y) * ‖z - y‖) :=
      (mul_le_mul_of_nonneg_right (exp_mul_yukawaKernel_le hκ.le (by positivity : 0 < lam / 4)
        h2κ4 hy) (norm_nonneg _)).trans_eq
        (by rw [show lam / 4 / 2 = lam / 8 by ring]; ring)
    refine (mul_le_mul_of_nonneg_left hg_bd (yukawaKernel_nonneg _ _)).trans ?_
    have hstep1 : yukawaKernel (lam / 4) (z - y) * ((lam ^ 2 + |E|) * Kψ *
          (1 + Real.exp (κ * ‖z - y‖)) * Real.exp (-κ * ‖z‖) * ‖z - y‖) ≤ U₁ y := by
      rw [show yukawaKernel (lam / 4) (z - y) *
            ((lam ^ 2 + |E|) * Kψ * (1 + Real.exp (κ * ‖z - y‖)) *
              Real.exp (-κ * ‖z‖) * ‖z - y‖) =
          (lam ^ 2 + |E|) * Kψ * Real.exp (-κ * ‖z‖) *
            (yukawaKernel (lam / 4) (z - y) * ‖z - y‖ +
              Real.exp (κ * ‖z - y‖) * yukawaKernel (lam / 4) (z - y) * ‖z - y‖) by ring]
      dsimp only [U₁]; gcongr
    dsimp only [U, Pi.add_apply, U₂]
    nlinarith [mul_nonneg (mul_nonneg (yukawaKernel_nonneg (lam / 4) (z - y))
      (abs_nonneg (coulombPotential R Z y))) (exp_pos (-κ * ‖z‖)).le]
  · have hI1_4_le :
        ∫ y, yukawaKernel (lam / 4) (z - y) * ‖z - y‖ ≤
          Cmom * (4 : ℝ) ^ 3 * lam⁻¹ ^ 3 := by
      rw [integral_sub_left_eq_self (fun w ↦ yukawaKernel (lam / 4) w * ‖w‖),
        show (fun w : Config N ↦ yukawaKernel (lam / 4) w * ‖w‖) =
          fun w ↦ ‖w‖ * yukawaKernel (lam / 4) w from funext fun _ ↦ mul_comm _ _]
      exact (hCmom (by positivity : 0 < lam / 4)).2.trans_eq (by ring)
    have hI1_8_le :
        ∫ y, yukawaKernel (lam / 8) (z - y) * ‖z - y‖ ≤
          Cmom * (8 : ℝ) ^ 3 * lam⁻¹ ^ 3 := by
      rw [integral_sub_left_eq_self (fun w ↦ yukawaKernel (lam / 8) w * ‖w‖),
        show (fun w : Config N ↦ yukawaKernel (lam / 8) w * ‖w‖) =
          fun w ↦ ‖w‖ * yukawaKernel (lam / 8) w from funext fun _ ↦ mul_comm _ _]
      exact (hCmom (by positivity : 0 < lam / 8)).2.trans_eq (by ring)
    dsimp only [U, Pi.add_apply]; rw [integral_add hU1_int hU2_int]
    have hlam_cube : lam ^ 2 * lam⁻¹ ^ 3 = lam⁻¹ := by field_simp [hlam.ne']
    have hsum_le : (∫ y, yukawaKernel (lam / 4) (z - y) * ‖z - y‖) +
          (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
            ∫ y, yukawaKernel (lam / 8) (z - y) * ‖z - y‖ ≤
        (Cmom * (4 : ℝ) ^ 3 +
          (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 * Cmom * (8 : ℝ) ^ 3) *
          lam⁻¹ ^ 3 := by
      have h2pos := rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        ((Module.finrank ℝ (Config N) : ℝ) / 2)
      nlinarith
    have hsum_nn : 0 ≤ (∫ y, yukawaKernel (lam / 4) (z - y) * ‖z - y‖) +
        (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
          ∫ y, yukawaKernel (lam / 8) (z - y) * ‖z - y‖ := by
      have h1_nn : 0 ≤ ∫ y, yukawaKernel (lam / 4) (z - y) * ‖z - y‖ :=
        integral_nonneg fun _ ↦ mul_nonneg (yukawaKernel_nonneg _ _) (norm_nonneg _)
      have h2_nn : 0 ≤ ∫ y, yukawaKernel (lam / 8) (z - y) * ‖z - y‖ :=
        integral_nonneg fun _ ↦ mul_nonneg (yukawaKernel_nonneg _ _) (norm_nonneg _)
      positivity
    have h1 : ∫ y, U₁ y ≤ 2 * Kψ * (Cmom * (4 : ℝ) ^ 3 +
            (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 * Cmom * (8 : ℝ) ^ 3) *
          lam⁻¹ * Real.exp (-κ * ‖z‖) := by
      change ∫ y, (lam ^ 2 + |E|) * Kψ * Real.exp (-κ * ‖z‖) * _ ≤ _
      rw [integral_const_mul, integral_add hI1_4 (hI1_8.const_mul _), integral_const_mul]
      calc (lam ^ 2 + |E|) * Kψ * Real.exp (-κ * ‖z‖) *
              ((∫ y, yukawaKernel (lam / 4) (z - y) * ‖z - y‖) +
                (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
                  ∫ y, yukawaKernel (lam / 8) (z - y) * ‖z - y‖)
          ≤ (2 * lam ^ 2) * Kψ * Real.exp (-κ * ‖z‖) *
              ((Cmom * (4 : ℝ) ^ 3 +
                (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 *
                  Cmom * (8 : ℝ) ^ 3) * lam⁻¹ ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hlam_sq_le hKψ) (exp_pos _).le) hsum_le hsum_nn
              (by positivity)
        _ = 2 * Kψ * (Cmom * (4 : ℝ) ^ 3 +
              (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) / 2 * Cmom * (8 : ℝ) ^ 3) *
              (lam ^ 2 * lam⁻¹ ^ 3) * Real.exp (-κ * ‖z‖) := by ring
        _ = _ := by rw [hlam_cube]
    have h2 : ∫ y, U₂ y ≤ M₀ * (2 : ℝ) ^ ((Module.finrank ℝ (Config N) : ℝ) / 2) *
          coulombWeight N Z * 4 * lam⁻¹ * Real.exp (-κ * ‖z‖) := by
      change ∫ y, M₀ * Real.exp (-κ * ‖z‖) * _ ≤ _
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hIV_le (by positivity)).trans_eq (by rw [inv_div]; ring)
    exact (add_le_add h1 h2).trans_eq (by dsimp [Kψ]; ring)

/-- Smoothness and $\Lambda^{-1}$-decaying derivative bounds for the far Yukawa integral `F_far`
on `ball 0 (r₀ / 2048)`. -/
theorem far_term_smooth_and_bounds {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {E κ C_kato M₀ : ℝ} (hκ : 0 < κ) (hCk : 0 ≤ C_kato)
    (hM₀ : 0 ≤ M₀) {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hLip : ∀ x y, ‖x - y‖ ≤ 1 →
      ‖ψ' x - ψ' y‖ ≤ C_kato * Real.exp (-κ * ‖x‖) * ‖x - y‖)
    (m : ℕ) :
    ∃ C_far : ℕ → ℝ, (∀ k, 0 < C_far k) ∧
      ∀ {r₀ Λ : ℝ}, 0 < r₀ → r₀ ≤ 1 → max (8 * κ + |E| + 1) 1 ≤ Λ →
        ∀ z : Config N,
        let δ := r₀ / 128
        let lam := 128 * Λ / r₀
        let ρ := r₀ / 2048
        let g_far : Config N → ℂ := fun y ↦
          ((lam ^ 2 + E : ℝ) : ℂ) * ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
            ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
        let F_far : EuclideanSpace ℝ (Fin 3) → ℂ := fun u ↦
          ∫ y, farYukawaKernel lam (4 * δ) (z + particleEmbed i u - y) • g_far y
        ContDiffOn ℝ (m + 2) F_far (ball 0 ρ) ∧
        ∀ k ≤ m + 2, 1 ≤ k → ∀ u ∈ ball 0 ρ,
          ‖iteratedFDeriv ℝ k F_far u‖ ≤
            C_far k * Λ⁻¹ * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖) := by
  have hnt : Nontrivial (Config N) := ⟨⟨0, dirVec i 0, fun h ↦ by
    have := congrArg (fun z : Config N ↦ ‖z‖) h; simp at this⟩⟩
  choose Csh hCsh_pos hCsh using
    fun k : ℕ ↦ exists_norm_iteratedFDeriv_farYukawaKernel_shift_le (E := Config N) k
  obtain ⟨Cmom, hCmom_pos, hCmom⟩ := exists_integral_norm_mul_yukawaKernel_le (Config N)
  set d : ℝ := (Module.finrank ℝ (Config N) : ℝ)
  have hWnn := coulombWeight_nonneg N Z
  set K_far : ℝ := 2 * (C_kato + 2 * M₀) * (Cmom * (4 : ℝ) ^ 3 +
      (2 : ℝ) ^ (d / 2) / 2 * Cmom * (8 : ℝ) ^ 3) +
    M₀ * (2 : ℝ) ^ (d / 2) * coulombWeight N Z * 4
  have hK_nn : 0 ≤ K_far := by positivity
  refine ⟨fun k ↦ Csh k * (32 : ℝ) ^ k * K_far + 1,
    fun k ↦ by have := hCsh_pos k; positivity, fun {r₀ Λ} hr₀ hr₁ hΛ z ↦ ?_⟩
  dsimp only
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hΛ)
  set δ := r₀ / 128; set lam := 128 * Λ / r₀; set ρ := r₀ / 2048
  have hδ : 0 < δ := by positivity
  have hlam : 0 < lam := by positivity
  have hρ : 0 < ρ := by positivity
  set g_far : Config N → ℂ := fun y ↦
    ((lam ^ 2 + E : ℝ) : ℂ) * ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
      ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
  let G : Config N → EuclideanSpace ℝ (Fin 3) → ℂ := fun y u ↦
    farYukawaKernel lam (4 * δ) (z + particleEmbed i u - y) • g_far y
  have hG_eq : ∀ y u, G y u =
      farYukawaKernel lam (4 * δ) ((z - y) + particleEmbedCLM i u) • g_far y := fun y u ↦ by
    dsimp [G, particleEmbedCLM]; congr 1; abel_nf
  have hG_cd : ∀ y, ContDiffOn ℝ (m + 2) (G y) (ball 0 ρ) := fun y ↦ by
    have hφ : ContDiff ℝ ∞
        (fun u ↦ farYukawaKernel lam (4 * δ) ((z - y) + particleEmbedCLM i u)) :=
      (contDiff_farYukawaKernel hlam (by positivity : 0 < 4 * δ)).comp
        (contDiff_const.add (particleEmbedCLM i).contDiff)
    rw [show G y = fun u ↦
        farYukawaKernel lam (4 * δ) ((z - y) + particleEmbedCLM i u) • g_far y
      from funext (hG_eq y)]
    exact ((hφ.of_le (by simp)).smul contDiff_const).contDiffOn
  let B : ℕ → Config N → ℝ := fun k y ↦
    Csh k * (32 * r₀⁻¹) ^ k * yukawaKernel (lam / 4) (z - y) * ‖g_far y‖
  have hg_meas : AEStronglyMeasurable g_far volume :=
    ((continuous_const.mul ((continuous_const.sub ((contDiff_radialCutoff (16 * δ)).continuous.comp
      (continuous_const.sub continuous_id))).smul
        (hcont.sub continuous_const))).aestronglyMeasurable).sub
      ((Complex.continuous_ofReal.measurable.comp
        (coulombPotential_measurable R Z)).aestronglyMeasurable.mul hcont.aestronglyMeasurable)
  have hmeas : ∀ k ≤ m + 2, ∀ u ∈ ball 0 ρ,
      AEStronglyMeasurable (fun y ↦ iteratedFDeriv ℝ k (G y) u) volume := fun k _ u _ ↦ by
    let φ : Config N → EuclideanSpace ℝ (Fin 3) → ℝ := fun y v ↦
      farYukawaKernel lam (4 * δ) ((z - y) + particleEmbedCLM i v)
    let Lφ : Config N →
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) ℝ :=
      fun y ↦ iteratedFDeriv ℝ k (φ y) u
    have hLφ_eq : ∀ y, Lφ y =
        (iteratedFDeriv ℝ k (farYukawaKernel (E := Config N) lam (4 * δ))
          ((z - y) + particleEmbedCLM i u)).compContinuousLinearMap
            (fun _ ↦ particleEmbedCLM i) :=
      fun y ↦ by
        let sh : Config N → ℝ := fun w ↦ farYukawaKernel lam (4 * δ) ((z - y) + w)
        have hcd_sh : ContDiff ℝ k sh :=
          ((contDiff_farYukawaKernel hlam (by positivity : 0 < 4 * δ)).comp
            (contDiff_const.add contDiff_id)).of_le (by simp)
        dsimp only [Lφ, φ]
        rw [show (fun v ↦ farYukawaKernel lam (4 * δ) (z - y + particleEmbedCLM i v)) =
          sh ∘ (particleEmbedCLM i) from rfl,
          (particleEmbedCLM i).iteratedFDeriv_comp_right hcd_sh u le_rfl,
          iteratedFDeriv_comp_add_left]
    have hLφ_cont : Continuous Lφ := by
      rw [show Lφ = fun y ↦ (iteratedFDeriv ℝ k (farYukawaKernel (E := Config N) lam (4 * δ))
          ((z - y) + particleEmbedCLM i u)).compContinuousLinearMap (fun _ ↦ particleEmbedCLM i)
        from funext hLφ_eq]
      have hcd_far := ((contDiff_farYukawaKernel (E := Config N) hlam
        (by positivity : 0 < 4 * δ)).of_le (by simp)).continuous_iteratedFDeriv (n := k) le_rfl
      exact (ContinuousMultilinearMap.compContinuousLinearMapL
        (fun _ ↦ particleEmbedCLM i)).continuous.comp
        (hcd_far.comp ((continuous_const.sub continuous_id).add continuous_const))
    let ofR :
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) ℝ →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
      LinearMap.mkContinuous
        { toFun := Complex.ofRealCLM.compContinuousMultilinearMap
          map_add' := fun M₁ M₂ ↦ by ext w; simp [Complex.ofRealCLM_apply]
          map_smul' := fun r M ↦ by ext w; simp [Complex.ofRealCLM_apply, Complex.real_smul] }
        1 fun M ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ by
          simpa using M.le_opNorm w
    have heq_G : ∀ y, iteratedFDeriv ℝ k (G y) u = g_far y • ofR (Lφ y) := fun y ↦ by
      let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (g_far y)
      have hcd_φ : ContDiffAt ℝ k (φ y) u :=
        ((contDiff_farYukawaKernel hlam (by positivity : 0 < 4 * δ)).comp
          (contDiff_const.add (particleEmbedCLM i).contDiff)).contDiffAt.of_le (by simp)
      rw [show G y = L ∘ φ y from funext (hG_eq y),
        L.iteratedFDeriv_comp_left hcd_φ (i := k) le_rfl]
      ext w; simp [L, ofR, Lφ, Complex.real_smul, mul_comm]
    simp_rw [heq_G]; exact hg_meas.smul (ofR.continuous.comp hLφ_cont).aestronglyMeasurable
  have hbound : ∀ k ≤ m + 2, ∀ᵐ y, ∀ u ∈ ball 0 ρ,
      ‖iteratedFDeriv ℝ k (G y) u‖ ≤ B k y :=
    fun k _ ↦ ae_of_all _ fun y u hu ↦ by
      let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (g_far y)
      have hL_norm : ‖L‖ ≤ ‖g_far y‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun r ↦ by
          rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, norm_smul,
            Real.norm_eq_abs, mul_comm]
      have hcd_φ : ContDiff ℝ k (fun v ↦ farYukawaKernel (E := Config N) lam (4 * δ)
          ((z - y) + particleEmbedCLM i v)) :=
        ((contDiff_farYukawaKernel hlam (by positivity : 0 < 4 * δ)).comp
          (contDiff_const.add (particleEmbedCLM i).contDiff)).of_le (by simp)
      rw [show G y = L ∘ fun v ↦ farYukawaKernel lam (4 * δ) ((z - y) + particleEmbedCLM i v)
        from funext (hG_eq y), L.iteratedFDeriv_comp_left hcd_φ.contDiffAt (i := k) le_rfl]
      refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
      have hu_norm : ‖particleEmbedCLM i u‖ ≤ (4 * δ) / 8 := by
        rw [show particleEmbedCLM i u = particleEmbed i u from rfl, norm_particleEmbed]
        have := mem_ball_zero_iff.mp hu; dsimp [ρ, δ] at this ⊢; linarith
      have hsh := hCsh k hlam (by positivity : 0 < 4 * δ) (z := z - y)
        (w := particleEmbedCLM i u) hu_norm
      have hcd_s :
          ContDiff ℝ k (fun w : Config N ↦ farYukawaKernel lam (4 * δ) ((z - y) + w)) :=
        ((contDiff_farYukawaKernel hlam (by positivity : 0 < 4 * δ)).comp
          (contDiff_const.add contDiff_id)).of_le (by simp)
      have hcomp_bd : ‖iteratedFDeriv ℝ k
            (fun v ↦ farYukawaKernel (E := Config N) lam (4 * δ)
              ((z - y) + particleEmbedCLM i v)) u‖ ≤
          Csh k * (32 * r₀⁻¹) ^ k * yukawaKernel (lam / 4) (z - y) := by
        rw [show (fun v ↦
            farYukawaKernel (E := Config N) lam (4 * δ) ((z - y) + particleEmbedCLM i v)) =
            (fun w ↦ farYukawaKernel lam (4 * δ) ((z - y) + w)) ∘ particleEmbedCLM i from rfl,
          (particleEmbedCLM i).iteratedFDeriv_comp_right hcd_s u le_rfl]
        refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
        have hprod : ∏ _ : Fin k, ‖particleEmbedCLM i‖ ≤ 1 := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact pow_le_one₀ (norm_nonneg _) (norm_particleEmbedCLM_le i)
        rw [iteratedFDeriv_comp_add_left]
        calc _ ≤ (Csh k * (4 * δ)⁻¹ ^ k * yukawaKernel (lam / 4) (z - y)) * 1 :=
              mul_le_mul hsh hprod (by positivity) (mul_nonneg (mul_nonneg (hCsh_pos k).le
                (by positivity)) (yukawaKernel_nonneg _ _))
          _ = Csh k * (32 * r₀⁻¹) ^ k * yukawaKernel (lam / 4) (z - y) := by
              rw [mul_one, show (4 * δ)⁻¹ = 32 * r₀⁻¹ by dsimp [δ]; ring]
      exact (mul_le_mul hL_norm hcomp_bd (norm_nonneg _) (norm_nonneg _)).trans_eq
        (by dsimp [B]; ring)
  obtain ⟨U, hU_int, hU_nn, hU_ae, hU_bd⟩ :=
    far_term_U_integral_le R Z hκ hCk hM₀ hr₀ hr₁ hΛ hdec hLip hCmom z
  have hB_int_and_bd : ∀ k ≤ m + 2, Integrable (B k) volume ∧ (1 ≤ k → ∫ y, B k y ≤
      (Csh k * (32 : ℝ) ^ k * K_far + 1) * Λ⁻¹ * r₀⁻¹ ^ (k - 1) *
        Real.exp (-κ * ‖z‖)) :=
    fun k _ ↦ by
      have hCsh_nn : 0 ≤ Csh k := (hCsh_pos k).le
      have hcoeff_nn : 0 ≤ Csh k * (32 * r₀⁻¹) ^ k := by positivity
      have hB_meas : AEStronglyMeasurable (B k) volume :=
        (((integrable_yukawaKernel (E := Config N)
            (by positivity : 0 < lam / 4)).aestronglyMeasurable.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub_left_of_right_invariant volume z)).const_mul _).mul
            hg_meas.norm
      have hB_le : ∀ᵐ y, ‖B k y‖ ≤ (Csh k * (32 * r₀⁻¹) ^ k) * U y :=
        hU_ae.mono fun y hy ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hcoeff_nn (yukawaKernel_nonneg _ _))
            (norm_nonneg _))]
          calc B k y =
                Csh k * (32 * r₀⁻¹) ^ k *
                  (yukawaKernel (lam / 4) (z - y) * ‖g_far y‖) := by
                dsimp [B]; ring
            _ ≤ Csh k * (32 * r₀⁻¹) ^ k * U y := mul_le_mul_of_nonneg_left hy hcoeff_nn
      have hB_int : Integrable (B k) volume := (hU_int.const_mul _).mono' hB_meas hB_le
      refine ⟨hB_int, fun hk1 ↦ ?_⟩
      have hstep := (integral_mono_ae hB_int (hU_int.const_mul _) (hB_le.mono fun y hy ↦ by
        rwa [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hcoeff_nn (yukawaKernel_nonneg _ _))
          (norm_nonneg _))] at hy)).trans
        ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hU_bd hcoeff_nn))
      have hrk : r₀⁻¹ ^ k * lam⁻¹ = (128 : ℝ)⁻¹ * Λ⁻¹ * r₀⁻¹ ^ (k - 1) := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk1)
        simp only [Nat.succ_sub_one]; dsimp [lam]; rw [pow_succ, inv_div]
        field_simp [hr₀.ne', hΛ_pos.ne']
      calc ∫ y, B k y ≤
            Csh k * (32 : ℝ) ^ k * K_far * (r₀⁻¹ ^ k * lam⁻¹) *
              Real.exp (-κ * ‖z‖) :=
            hstep.trans_eq (by rw [mul_pow]; ring)
        _ = (Csh k * (32 : ℝ) ^ k * K_far * (128 : ℝ)⁻¹) *
              (Λ⁻¹ * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖)) := by rw [hrk]; ring
        _ ≤ (Csh k * (32 : ℝ) ^ k * K_far + 1) *
              (Λ⁻¹ * r₀⁻¹ ^ (k - 1) * Real.exp (-κ * ‖z‖)) := by
            have hck_nn : 0 ≤ Csh k * (32 : ℝ) ^ k * K_far := by positivity
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  obtain ⟨hcd, heq_int⟩ := contDiffOn_integral_of_dominated_iteratedFDeriv (m + 2) hG_cd
    hmeas (fun k hk ↦ (hB_int_and_bd k hk).1) hbound
  refine ⟨hcd, fun k hk hk1 u hu ↦ ?_⟩
  rw [heq_int k hk u hu]
  exact (norm_integral_le_of_norm_le (hB_int_and_bd k hk).1
    ((hbound k hk).mono fun y hy ↦ hy u hu)).trans ((hB_int_and_bd k hk).2 hk1)

/-- Near/far Yukawa resolvent decomposition of `ψ' (z + particleEmbed i u)` on
`ball 0 (r₀ / 2048)`. -/
theorem coulomb_near_far_decomp {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) {E κ M₀ : ℝ} (hκ : 0 ≤ κ) (hM₀ : 0 ≤ M₀)
    {ψ' : Config N → ℂ} (hcont : Continuous ψ')
    (hdec : ∀ y, ‖ψ' y‖ ≤ M₀ * Real.exp (-κ * ‖y‖))
    (hres : ∀ lam > 0, ∀ x : Config N,
      ψ' x =
        yukawaConv lam (fun y ↦ ((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y) x)
    {z : Config N} {r₀ lam : ℝ} (hr₀ : 0 < r₀) (hlam : 0 < lam)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ ball 0 (r₀ / 2048)) :
    let δ := r₀ / 128
    let g_far : Config N → ℂ := fun y ↦
      ((lam ^ 2 + E : ℝ) : ℂ) * ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
        ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
    let g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
    let g_Vi : Config N → ℂ := fun y ↦
      radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
    ψ' (z + particleEmbed i u) = ((lam ^ 2)⁻¹ : ℝ) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z) +
      (∫ y, farYukawaKernel lam (4 * δ) (z + particleEmbed i u - y) • g_far y) +
      ((lam ^ 2 + E : ℝ) : ℂ) *
        (∫ w, yukawaKernel lam w • g_lin (z - w + particleEmbed i u)) -
      (∫ w, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u)) -
      (∫ w, nearYukawaKernel lam (4 * δ) w •
        (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
          ψ' (z - w + particleEmbed i u))) := by
  have : (volume : Measure (Config N)).IsNegInvariant := isNegInvariant_volume_config' N
  set δ := r₀ / 128; set x := z + particleEmbed i u
  set g_far : Config N → ℂ := fun y ↦
    ((lam ^ 2 + E : ℝ) : ℂ) * ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)) -
      ((coulombPotential R Z y : ℝ) : ℂ) * ψ' y
  set g_lin : Config N → ℂ := fun y ↦ radialCutoff (16 * δ) (z - y) • (ψ' y - ψ' z)
  set g_Vi : Config N → ℂ := fun y ↦
    radialCutoff (16 * δ) (z - y) • (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y)
  have hδ : 0 < δ := by positivity
  have hψ_bd : ∀ y, ‖ψ' y‖ ≤ M₀ := fun y ↦ (hdec y).trans
    (mul_le_of_le_one_right hM₀ (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg y])))
  have hKy_int : Integrable (fun y : Config N ↦ yukawaKernel lam (x - y)) volume :=
    (integrable_yukawaKernel (E := Config N) hlam).comp_sub_left x
  have hKy_meas := hKy_int.aestronglyMeasurable
  have hC_int : Integrable (fun y : Config N ↦
      yukawaKernel lam (x - y) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z)) volume :=
    hKy_int.smul_const _
  have hC_val :
      (∫ y : Config N, yukawaKernel lam (x - y) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z)) =
        ((lam ^ 2)⁻¹ : ℝ) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z) := by
    rw [integral_smul_const, integral_sub_left_eq_self (yukawaKernel lam),
      integral_yukawaKernel hlam]
  have hnear_meas :
      AEStronglyMeasurable (fun y : Config N ↦ nearYukawaKernel lam (4 * δ) (x - y)) volume := by
    simp_rw [nearYukawaKernel_def]
    exact ((contDiff_radialCutoff (4 * δ)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hKy_meas
  have hfar_meas : AEStronglyMeasurable (fun y : Config N ↦ farYukawaKernel lam (4 * δ) (x - y))
      volume := by
    simp_rw [farYukawaKernel_def]
    exact ((continuous_const.sub ((contDiff_radialCutoff (4 * δ)).continuous.comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable).mul hKy_meas
  have hnear_bd : ∀ y, 0 ≤ nearYukawaKernel lam (4 * δ) (x - y) ∧
      nearYukawaKernel lam (4 * δ) (x - y) ≤ yukawaKernel lam (x - y) := fun y ↦
    ⟨nearYukawaKernel_nonneg _ _ _, nearYukawaKernel_le_yukawaKernel _ _ _⟩
  have hfar_bd : ∀ y, 0 ≤ farYukawaKernel lam (4 * δ) (x - y) ∧
      farYukawaKernel lam (4 * δ) (x - y) ≤ yukawaKernel lam (x - y) := fun y ↦ by
    refine ⟨?_, ?_⟩
    · rw [farYukawaKernel_def]
      exact mul_nonneg (sub_nonneg.mpr (radialCutoff_le_one _ _)) (yukawaKernel_nonneg _ _)
    · linarith [yukawaKernel_eq_near_add_far lam (4 * δ) (x - y),
        nearYukawaKernel_nonneg lam (4 * δ) (x - y)]
  have hbd_int : ∀ (w : Config N → ℝ) (f : Config N → ℂ) (B : ℝ),
      AEStronglyMeasurable w volume → (∀ y, 0 ≤ w y ∧ w y ≤ yukawaKernel lam (x - y)) →
      AEStronglyMeasurable f volume → (∀ y, ‖f y‖ ≤ B) →
      Integrable (fun y ↦ w y • f y) volume := fun w f B hw hwb hf hfb ↦
    (hKy_int.mul_const (max B 0)).mono' (hw.smul hf) (ae_of_all _ fun y ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hwb y).1]
      exact mul_le_mul (hwb y).2 ((hfb y).trans (le_max_left B 0)) (norm_nonneg _)
        (yukawaKernel_nonneg _ _))
  have hcut_eq : ∀ y, nearYukawaKernel lam (4 * δ) (x - y) =
      nearYukawaKernel lam (4 * δ) (x - y) * radialCutoff (16 * δ) (z - y) := fun y ↦ by
    by_cases hy : ‖x - y‖ ≥ 4 * δ
    · simp [nearYukawaKernel_eq_zero_of_norm_ge (by positivity : 0 < 4 * δ) hy]
    · push Not at hy
      have hu_n : ‖particleEmbed i u‖ < r₀ / 2048 := by
        rw [norm_particleEmbed]; exact mem_ball_zero_iff.mp hu
      have hzy : ‖z - y‖ ≤ (16 * δ) / 2 := by
        have htri : ‖z - y‖ ≤ ‖x - y‖ + ‖x - z‖ := by
          calc ‖z - y‖ = ‖(x - y) - (x - z)‖ := by congr 1; abel
            _ ≤ ‖x - y‖ + ‖x - z‖ := norm_sub_le _ _
        have hxz : ‖x - z‖ = ‖particleEmbed i u‖ := by simp [x]
        dsimp [δ] at hy htri ⊢; linarith
      rw [radialCutoff_eq_one_of_norm_le (by positivity) hzy, mul_one]
  have hI_V_w : ∀ {V w : Config N → ℝ}, Measurable V →
      Integrable (fun y ↦ yukawaKernel lam (x - y) * |V y|) volume →
      AEStronglyMeasurable w volume → (∀ y, 0 ≤ w y ∧ w y ≤ yukawaKernel lam (x - y)) →
      Integrable (fun y ↦ w y • (((V y : ℝ) : ℂ) * ψ' y)) volume :=
    fun {V w} hVm hVi hwm hwb ↦
      (hVi.const_mul (max M₀ 0)).mono' (hwm.smul ((Complex.continuous_ofReal.measurable.comp
        hVm).aestronglyMeasurable.mul hcont.aestronglyMeasurable)) (ae_of_all _ fun y ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hwb y).1, norm_mul, Complex.norm_real,
            Real.norm_eq_abs]
          calc w y * (|V y| * ‖ψ' y‖) ≤ yukawaKernel lam (x - y) * (|V y| * max M₀ 0) :=
                mul_le_mul (hwb y).2 (mul_le_mul_of_nonneg_left ((hψ_bd y).trans (le_max_left _ _))
                  (abs_nonneg _)) (by positivity) (yukawaKernel_nonneg _ _)
            _ = max M₀ 0 * (yukawaKernel lam (x - y) * |V y|) := by ring)
  have hIV_int := (integral_yukawaKernel_mul_abs_coulombPotential_le R Z hlam x).1
  have hIVhat_int := (integral_yukawaKernel_mul_abs_coulombPotentialWithout_le R Z i hlam x).1
  have hKy_bd : ∀ y,
      0 ≤ yukawaKernel lam (x - y) ∧ yukawaKernel lam (x - y) ≤ yukawaKernel lam (x - y) :=
    fun y ↦ ⟨yukawaKernel_nonneg _ _, le_rfl⟩
  have hI_V := hI_V_w (coulombPotential_measurable R Z) hIV_int hKy_meas hKy_bd
  have hI_V_near := hI_V_w (coulombPotential_measurable R Z) hIV_int hnear_meas hnear_bd
  have hI_Vhat_near :=
    hI_V_w (coulombPotentialWithout_measurable R Z i) hIVhat_int hnear_meas hnear_bd
  have hI_V_far := hI_V_w (coulombPotential_measurable R Z) hIV_int hfar_meas hfar_bd
  have hI_Vi_near :
      Integrable (fun y : Config N ↦ nearYukawaKernel lam (4 * δ) (x - y) • g_Vi y) volume := by
    have heq : (fun y : Config N ↦ nearYukawaKernel lam (4 * δ) (x - y) • g_Vi y) =
        fun y ↦
          nearYukawaKernel lam (4 * δ) (x - y) •
            (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y) -
          nearYukawaKernel lam (4 * δ) (x - y) •
            (((coulombPotentialWithout R Z i y : ℝ) : ℂ) * ψ' y) := by
      ext y; dsimp only [g_Vi]; rw [coulombPotential_eq_without_add_particle R Z i y]
      simp only [Complex.real_smul]; push_cast
      linear_combination (((particlePotential R Z i y : ℝ) : ℂ) * ψ' y) *
        (by exact_mod_cast (hcut_eq y).symm :
          ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) *
            ((radialCutoff (16 * δ) (z - y) : ℝ) : ℂ) =
          ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ))
    rw [heq]; exact hI_V_near.sub hI_Vhat_near
  have hdiff_meas : AEStronglyMeasurable (fun y : Config N ↦ ψ' y - ψ' z) volume :=
    (hcont.sub continuous_const).aestronglyMeasurable
  have hI_lin_y : Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) • g_lin y) volume :=
    hbd_int _ g_lin (2 * M₀) hKy_meas hKy_bd (((contDiff_radialCutoff (16 * δ)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.smul hdiff_meas) fun y ↦ by
        dsimp only [g_lin]; rw [norm_smul, Real.norm_of_nonneg (radialCutoff_nonneg _ _)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one _ _)).trans
          ((norm_sub_le _ _).trans (by linarith [hψ_bd y, hψ_bd z]))
  have hI_lin_far : Integrable (fun y : Config N ↦ farYukawaKernel lam (4 * δ) (x - y) •
      ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z))) volume :=
    hbd_int _ _ (2 * M₀) hfar_meas hfar_bd
      ((continuous_const.sub ((contDiff_radialCutoff (16 * δ)).continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable.smul hdiff_meas) fun y ↦ by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one _ _))]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (by linarith [radialCutoff_nonneg (16 * δ) (z - y)])).trans
          ((norm_sub_le _ _).trans (by linarith [hψ_bd y, hψ_bd z]))
  have hI_lin_diff : Integrable (fun y : Config N ↦ yukawaKernel lam (x - y) •
      (((lam ^ 2 + E : ℝ) : ℂ) * (ψ' y - ψ' z))) volume :=
    ((hbd_int _ _ (2 * M₀) hKy_meas hKy_bd hdiff_meas
      fun y ↦ (norm_sub_le _ _).trans (by linarith [hψ_bd y, hψ_bd z])).const_mul
        (((lam ^ 2 + E : ℝ) : ℂ))).congr
      (ae_of_all _ fun y ↦ by simp only [Complex.real_smul]; ring)
  rw [hres lam hlam x, yukawaConv_def]
  have hsplit_res : (∫ y : Config N, yukawaKernel lam (x - y) •
        (((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y)) =
      ((lam ^ 2)⁻¹ : ℝ) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z) +
      (∫ y : Config N, yukawaKernel lam (x - y) •
        (((lam ^ 2 + E : ℝ) : ℂ) * (ψ' y - ψ' z))) -
      (∫ y : Config N, yukawaKernel lam (x - y) •
        (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y)) := by
    have hpt : (fun y : Config N ↦ yukawaKernel lam (x - y) •
          (((lam ^ 2 + E - coulombPotential R Z y : ℝ) : ℂ) * ψ' y)) =
        fun y ↦ (yukawaKernel lam (x - y) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z) +
          yukawaKernel lam (x - y) • (((lam ^ 2 + E : ℝ) : ℂ) * (ψ' y - ψ' z))) -
          yukawaKernel lam (x - y) • (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y) := by
      ext y; simp only [Complex.real_smul]; push_cast; ring
    have hadd : Integrable (fun y : Config N ↦
        yukawaKernel lam (x - y) • (((lam ^ 2 + E : ℝ) : ℂ) * ψ' z) +
          yukawaKernel lam (x - y) • (((lam ^ 2 + E : ℝ) : ℂ) * (ψ' y - ψ' z))) volume :=
      hC_int.add hI_lin_diff
    rw [hpt, integral_sub hadd hI_V, integral_add hC_int hI_lin_diff, hC_val]
  have hlin_split : (∫ y : Config N, yukawaKernel lam (x - y) •
        (((lam ^ 2 + E : ℝ) : ℂ) * (ψ' y - ψ' z))) =
      (∫ y : Config N, farYukawaKernel lam (4 * δ) (x - y) •
        (((lam ^ 2 + E : ℝ) : ℂ) *
          ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)))) +
      ((lam ^ 2 + E : ℝ) : ℂ) * (∫ y : Config N, yukawaKernel lam (x - y) • g_lin y) := by
    have hpt : (fun y : Config N ↦ yukawaKernel lam (x - y) •
          (((lam ^ 2 + E : ℝ) : ℂ) * (ψ' y - ψ' z))) =
        fun y ↦ farYukawaKernel lam (4 * δ) (x - y) •
          (((lam ^ 2 + E : ℝ) : ℂ) *
            ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z))) +
        ((lam ^ 2 + E : ℝ) : ℂ) * (yukawaKernel lam (x - y) • g_lin y) := by
      ext y
      have h1 : ((yukawaKernel lam (x - y) : ℝ) : ℂ) =
          ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) +
            ((farYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) := by
        exact_mod_cast yukawaKernel_eq_near_add_far lam (4 * δ) (x - y)
      have h2 : ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) =
          ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) *
            ((radialCutoff (16 * δ) (z - y) : ℝ) : ℂ) := by exact_mod_cast hcut_eq y
      have hcast : ((lam ^ 2 + E : ℝ) : ℂ) = (lam : ℂ) ^ 2 + (E : ℂ) := by push_cast; ring
      have hcast2 : ((1 - radialCutoff (16 * δ) (z - y) : ℝ) : ℂ) =
          1 - ((radialCutoff (16 * δ) (z - y) : ℝ) : ℂ) := by push_cast; ring
      dsimp only [g_lin]; simp only [Complex.real_smul, hcast, hcast2]
      rw [h1]
      linear_combination ((lam : ℂ) ^ 2 + (E : ℂ)) * (ψ' y - ψ' z) * h2
    rw [hpt, integral_add (hI_lin_far.const_mul (((lam ^ 2 + E : ℝ) : ℂ)) |>.congr
        (ae_of_all _ fun y ↦ by simp only [Complex.real_smul]; ring)) (hI_lin_y.const_mul _),
      integral_const_mul]
  have hpot_split : (∫ y : Config N, yukawaKernel lam (x - y) •
        (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y)) =
      (∫ y : Config N, farYukawaKernel lam (4 * δ) (x - y) •
        (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y)) +
      (∫ y : Config N, nearYukawaKernel lam (4 * δ) (x - y) • g_Vi y) +
      (∫ y : Config N, nearYukawaKernel lam (4 * δ) (x - y) •
        (((coulombPotentialWithout R Z i y : ℝ) : ℂ) * ψ' y)) := by
    have hpt : (fun y : Config N ↦ yukawaKernel lam (x - y) •
          (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y)) =
        fun y ↦ (farYukawaKernel lam (4 * δ) (x - y) •
            (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y) +
          nearYukawaKernel lam (4 * δ) (x - y) • g_Vi y) +
          nearYukawaKernel lam (4 * δ) (x - y) •
            (((coulombPotentialWithout R Z i y : ℝ) : ℂ) * ψ' y) := by
      ext y; dsimp only [g_Vi]; simp only [Complex.real_smul]
      have h1 : ((yukawaKernel lam (x - y) : ℝ) : ℂ) =
          ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) +
            ((farYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) := by
        exact_mod_cast yukawaKernel_eq_near_add_far lam (4 * δ) (x - y)
      have h2 : ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) =
          ((nearYukawaKernel lam (4 * δ) (x - y) : ℝ) : ℂ) *
            ((radialCutoff (16 * δ) (z - y) : ℝ) : ℂ) := by exact_mod_cast hcut_eq y
      have hV' : (coulombPotential R Z y : ℂ) =
          (coulombPotentialWithout R Z i y : ℂ) + (particlePotential R Z i y : ℂ) := by
        exact_mod_cast coulombPotential_eq_without_add_particle R Z i y
      rw [h1, hV']; linear_combination ((particlePotential R Z i y : ℂ) * ψ' y) * h2
    have hadd_pot : Integrable (fun y : Config N ↦
        farYukawaKernel lam (4 * δ) (x - y) • (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y) +
          nearYukawaKernel lam (4 * δ) (x - y) • g_Vi y) volume :=
      hI_V_far.add hI_Vi_near
    rw [hpt, integral_add hadd_pot hI_Vhat_near, integral_add hI_V_far hI_Vi_near]
  have hfar_comb : (∫ y : Config N, farYukawaKernel lam (4 * δ) (x - y) • g_far y) =
      (∫ y : Config N, farYukawaKernel lam (4 * δ) (x - y) •
        (((lam ^ 2 + E : ℝ) : ℂ) *
          ((1 - radialCutoff (16 * δ) (z - y)) • (ψ' y - ψ' z)))) -
      (∫ y : Config N, farYukawaKernel lam (4 * δ) (x - y) •
        (((coulombPotential R Z y : ℝ) : ℂ) * ψ' y)) := by
    rw [← integral_sub (hI_lin_far.const_mul (((lam ^ 2 + E : ℝ) : ℂ)) |>.congr
      (ae_of_all _ fun y ↦ by simp only [Complex.real_smul]; ring)) hI_V_far]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [g_far]; rw [smul_sub])
  have hsub_lin : (∫ y : Config N, yukawaKernel lam (x - y) • g_lin y) =
      ∫ w : Config N, yukawaKernel lam w • g_lin (z - w + particleEmbed i u) := by
    rw [← integral_sub_left_eq_self
      (fun w ↦ yukawaKernel lam w • g_lin (z - w + particleEmbed i u)) volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [show z - (x - y) + particleEmbed i u = y by dsimp only [x]; abel])
  have hsub_Vi : (∫ y : Config N, nearYukawaKernel lam (4 * δ) (x - y) • g_Vi y) =
      ∫ w : Config N, nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u) := by
    rw [← integral_sub_left_eq_self (fun w ↦
      nearYukawaKernel lam (4 * δ) w • g_Vi (z - w + particleEmbed i u)) volume x]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by
      dsimp only; rw [show z - (x - y) + particleEmbed i u = y by dsimp only [x]; abel])
  have hsub_Vhat : (∫ y : Config N, nearYukawaKernel lam (4 * δ) (x - y) •
        (((coulombPotentialWithout R Z i y : ℝ) : ℂ) * ψ' y)) =
      ∫ w : Config N, nearYukawaKernel lam (4 * δ) w •
        (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
          ψ' (z - w + particleEmbed i u)) := by
    rw [← integral_sub_left_eq_self (fun w ↦ nearYukawaKernel lam (4 * δ) w •
      (((coulombPotentialWithout R Z i (z - w) : ℝ) : ℂ) *
        ψ' (z - w + particleEmbed i u))) volume x]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hzw : z - (x - y) + particleEmbed i u = y := by dsimp only [x]; abel
    have hVw : coulombPotentialWithout R Z i (z - (x - y)) = coulombPotentialWithout R Z i y := by
      have h1 : y = updateParticle (z - (x - y)) i ((z - (x - y)) i + u) := by
        rw [← add_particleEmbed_eq_updateParticle]; exact hzw.symm
      conv_rhs => rw [h1, coulombPotentialWithout_updateParticle]
    dsimp only; rw [hzw, hVw]
  dsimp only
  rw [hsplit_res, hlin_split, hpot_split, hfar_comb, hsub_lin, hsub_Vi, hsub_Vhat]; ring

end NearFarSplit

end CoulombEigenfunction
