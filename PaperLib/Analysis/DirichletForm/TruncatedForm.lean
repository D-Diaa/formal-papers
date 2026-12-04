/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.DirichletForm.Domination
public import PaperLib.Analysis.DirichletForm.AlgebraProperty

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Truncated Pre-Forms and Resolvent Approximations of a Dirichlet Form

Truncated pre-domains $D_{\mathrm{pre}}(Q_\varphi) = \{f \in L^2(\mu) \cap L^\infty(\mu) :
\varphi f \in D(Q)\}$ (`prePartDomain`), truncated pre-forms
$\mathcal{E}_{\mathrm{pre},\varphi}(f, g) = \mathcal{E}_Q(\varphi f, \varphi g) -
\mathcal{E}_Q(\varphi fg, \varphi)$ (`prePartForm`), resolvent approximations
$B_{\beta,\varphi}(f, g)$ (`approxPartForm`), normal contraction and product estimates,
bounded-product `Lp` helpers, and strong form convergence along energy-bounded `L²` limits.

## Main declarations

* `Analysis.memLp_top_of_nonneg_le_one`, `Analysis.memLp_top_mul_of_memLp_top`,
  `Analysis.mulLpOfMemLpTop_comm`, `Analysis.mulLpOfMemLpTop_add_left`,
  `Analysis.mulLpOfMemLpTop_smul_left`: bounded-product helpers in `Lp ℝ 2 μ`.
* `Analysis.lipLp`, `Analysis.lipLp_coeFn`, `Analysis.norm_lipLp_sub_le`,
  `Analysis.tendsto_lipLp`, `Analysis.clampReal`, `Analysis.clampReal_zero`,
  `Analysis.clampReal_lip`, `Analysis.clampReal_abs_le`, `Analysis.clampLp`,
  `Analysis.clampLp_coeFn`, `Analysis.memLp_top_clampLp`, `Analysis.clampLp_eq_self`,
  `Analysis.tendsto_clampLp`: normal contraction and symmetric clamping on `Lp ℝ 2 μ`.
* `Analysis.DirichletForm.tendsto_form_of_bounded_tendsto_Lp`,
  `Analysis.DirichletForm.tendsto_form_sub_of_le`,
  `Analysis.DirichletForm.tendsto_form_bilin_of_le`,
  `Analysis.DirichletForm.mem_domain_and_form_le_of_tendsto_Lp`: strong form convergence and
  lower semicontinuity along `L²`-convergent energy-bounded sequences.
* `Analysis.DirichletForm.prePartDomain`, `Analysis.DirichletForm.mem_prePartDomain_iff`,
  `Analysis.DirichletForm.memLp_top_of_mem_prePartDomain`,
  `Analysis.DirichletForm.sq_mem_prePartDomain`, `Analysis.DirichletForm.mul_mem_prePartDomain`,
  `Analysis.DirichletForm.prePartForm`, `Analysis.DirichletForm.prePartForm_def`,
  `Analysis.DirichletForm.prePartForm_apply`, `Analysis.DirichletForm.prePartForm_symm`:
  truncated pre-domain, algebra stability, and truncated pre-form.
* `Analysis.DirichletForm.approxPartForm`, `Analysis.DirichletForm.approxPartForm_def`,
  `Analysis.DirichletForm.approxPartForm_apply`, `Analysis.DirichletForm.approxPartForm_symm`,
  `Analysis.DirichletForm.approxPartForm_nonneg`,
  `Analysis.DirichletForm.approxPartForm_mono_cutoff`,
  `Analysis.DirichletForm.approxPartForm_le_approxForm_of_dominates`,
  `Analysis.DirichletForm.approxPartForm_unitCutoff_le`,
  `Analysis.DirichletForm.tendsto_approxPartForm`,
  `Analysis.DirichletForm.mem_prePartDomain_iff_bddAbove_approxPartForm`,
  `Analysis.DirichletForm.prePartForm_nonneg`,
  `Analysis.DirichletForm.prePartForm_contraction_le`,
  `Analysis.DirichletForm.prePartForm_sq_le`, `Analysis.DirichletForm.form_mul_le_prePartForm`:
  resolvent approximations of `prePartForm` and contraction/energy bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Analysis

section BoundedProductHelpers

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Any function `f : Lp ℝ 2 μ` satisfying `0 ≤ f` and `f ≤ᵐ[μ] 1` belongs to `L^∞(μ)`. -/
theorem memLp_top_of_nonneg_le_one {f : Lp ℝ 2 μ} (hf0 : 0 ≤ f)
    (hf1 : f ≤ᵐ[μ] (1 : X → ℝ)) : MemLp (f : X → ℝ) ⊤ μ := by
  refine memLp_top_of_bound (Lp.aestronglyMeasurable f) 1 ?_
  filter_upwards [(Lp.coeFn_nonneg f).mpr hf0, hf1] with x hx0 hx1
  rw [Pi.zero_apply] at hx0; rw [Pi.one_apply] at hx1
  rwa [Real.norm_eq_abs, abs_of_nonneg hx0]

private lemma ae_abs_le_eLpNorm_top {f : X → ℝ} (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  rw [Real.eNorm_eq_ofReal_abs, ← eLpNorm_exponent_top hf.aestronglyMeasurable] at hx
  simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.toReal_mono hf.eLpNorm_ne_top hx

private lemma ae_abs_le_one_of_nonneg_le_one {u : Lp ℝ 2 μ} (hu0 : 0 ≤ u)
    (hu1 : u ≤ᵐ[μ] (1 : X → ℝ)) : ∀ᵐ x ∂μ, |(u : X → ℝ) x| ≤ 1 :=
  ((Lp.coeFn_nonneg u).mpr hu0 |>.and hu1).mono fun _ ⟨hx0, hx1⟩ ↦ by
    rw [Pi.zero_apply] at hx0; rw [Pi.one_apply] at hx1; rwa [abs_of_nonneg hx0]

theorem memLp_top_mul_of_memLp_top {f g : Lp ℝ 2 μ} (hf : MemLp (f : X → ℝ) ⊤ μ)
    (hg : MemLp (g : X → ℝ) ⊤ μ) : MemLp ((mulLpOfMemLpTop f g hg : Lp ℝ 2 μ) : X → ℝ) ⊤ μ :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _)
    ((eLpNorm (f : X → ℝ) ⊤ μ).toReal * (eLpNorm (g : X → ℝ) ⊤ μ).toReal) <| by
    filter_upwards [mulLpOfMemLpTop_coeFn f g hg, ae_abs_le_eLpNorm_top hf,
      ae_abs_le_eLpNorm_top hg] with x hfg hfx hgx
    rw [Real.norm_eq_abs, hfg, abs_mul]
    exact mul_le_mul hfx hgx (abs_nonneg _) ENNReal.toReal_nonneg

theorem mulLpOfMemLpTop_comm {f g : Lp ℝ 2 μ} (hf : MemLp (f : X → ℝ) ⊤ μ)
    (hg : MemLp (g : X → ℝ) ⊤ μ) : mulLpOfMemLpTop f g hg = mulLpOfMemLpTop g f hf :=
  Lp.ext <| by
    filter_upwards [mulLpOfMemLpTop_coeFn f g hg, mulLpOfMemLpTop_coeFn g f hf] with _ h1 h2
    rw [h1, h2, mul_comm]

theorem mulLpOfMemLpTop_add_left (f₁ f₂ g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) :
    mulLpOfMemLpTop (f₁ + f₂) g hg = mulLpOfMemLpTop f₁ g hg + mulLpOfMemLpTop f₂ g hg :=
  Lp.ext <| by
    filter_upwards [mulLpOfMemLpTop_coeFn (f₁ + f₂) g hg, Lp.coeFn_add f₁ f₂,
      Lp.coeFn_add (mulLpOfMemLpTop f₁ g hg) (mulLpOfMemLpTop f₂ g hg),
      mulLpOfMemLpTop_coeFn f₁ g hg, mulLpOfMemLpTop_coeFn f₂ g hg] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, add_mul, h3, Pi.add_apply, h4, h5]

theorem mulLpOfMemLpTop_smul_left (c : ℝ) (f g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) :
    mulLpOfMemLpTop (c • f) g hg = c • mulLpOfMemLpTop f g hg := Lp.ext <| by
  filter_upwards [mulLpOfMemLpTop_coeFn (c • f) g hg, Lp.coeFn_smul c f,
    Lp.coeFn_smul c (mulLpOfMemLpTop f g hg), mulLpOfMemLpTop_coeFn f g hg] with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.smul_apply, smul_eq_mul, h4, mul_assoc]

private lemma mulLpOfMemLpTop_add_right (f g₁ g₂ : Lp ℝ 2 μ) (hf : MemLp (f : X → ℝ) ⊤ μ)
    (hg₁ : MemLp (g₁ : X → ℝ) ⊤ μ) (hg₂ : MemLp (g₂ : X → ℝ) ⊤ μ)
    (hg₁₂ : MemLp ((g₁ + g₂ : Lp ℝ 2 μ) : X → ℝ) ⊤ μ) :
    mulLpOfMemLpTop f (g₁ + g₂) hg₁₂ = mulLpOfMemLpTop f g₁ hg₁ + mulLpOfMemLpTop f g₂ hg₂ := by
  rw [mulLpOfMemLpTop_comm hf hg₁₂, mulLpOfMemLpTop_add_left,
    mulLpOfMemLpTop_comm hg₁ hf, mulLpOfMemLpTop_comm hg₂ hf]

private lemma mulLpOfMemLpTop_smul_right (c : ℝ) (f g : Lp ℝ 2 μ) (hf : MemLp (f : X → ℝ) ⊤ μ)
    (hg : MemLp (g : X → ℝ) ⊤ μ) (hcg : MemLp ((c • g : Lp ℝ 2 μ) : X → ℝ) ⊤ μ) :
    mulLpOfMemLpTop f (c • g) hcg = c • mulLpOfMemLpTop f g hg := by
  rw [mulLpOfMemLpTop_comm hf hcg, mulLpOfMemLpTop_smul_left, mulLpOfMemLpTop_comm hg hf]

private lemma mulLpOfMemLpTop_zero_left (g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) :
    mulLpOfMemLpTop 0 g hg = 0 := Lp.ext <| by
  filter_upwards [mulLpOfMemLpTop_coeFn 0 g hg, Lp.coeFn_zero ℝ 2 μ] with x h1 hz
  rw [h1, hz, Pi.zero_apply, zero_mul]

private lemma norm_mulLpOfMemLpTop_le_of_bound (f g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ)
    {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ᵐ x ∂μ, |(g : X → ℝ) x| ≤ B) :
    ‖mulLpOfMemLpTop f g hg‖ ≤ B * ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  have heLp : eLpNorm ((mulLpOfMemLpTop f g hg : Lp ℝ 2 μ) : X → ℝ) 2 μ ≤
      ENNReal.ofReal B * eLpNorm (f : X → ℝ) 2 μ := by
    rw [← Real.eNorm_of_nonneg hB, ← eLpNorm_const_smul]
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [mulLpOfMemLpTop_coeFn f g hg, hgB] with x h1 h2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, h1, abs_mul, Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg hB, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) heLp

private def mulLpCLM (g : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mulLpOfMemLpTop f g hg
      map_add' := fun f₁ f₂ ↦ mulLpOfMemLpTop_add_left f₁ f₂ g hg
      map_smul' := fun c f ↦ mulLpOfMemLpTop_smul_left c f g hg }
    ((eLpNorm (g : X → ℝ) ⊤ μ).toReal) fun f ↦
      norm_mulLpOfMemLpTop_le_of_bound f g hg ENNReal.toReal_nonneg (ae_abs_le_eLpNorm_top hg)

private lemma inner_mulLp_mul_right (f g φ ψ : Lp ℝ 2 μ) (hg : MemLp (g : X → ℝ) ⊤ μ)
    (hφ : MemLp (φ : X → ℝ) ⊤ μ) (hψ : MemLp (ψ : X → ℝ) ⊤ μ) :
    inner ℝ (mulLpOfMemLpTop f φ hφ) (mulLpOfMemLpTop g ψ hψ) =
      inner ℝ (mulLpOfMemLpTop (mulLpOfMemLpTop f g hg) φ hφ) ψ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [mulLpOfMemLpTop_coeFn f φ hφ, mulLpOfMemLpTop_coeFn g ψ hψ,
    mulLpOfMemLpTop_coeFn (mulLpOfMemLpTop f g hg) φ hφ,
    mulLpOfMemLpTop_coeFn f g hg] with x h1 h2 h3 h4
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, h1, h2, h3, h4]; ring

private lemma tendsto_mulLpOfMemLpTop_joint {f : ℕ → Lp ℝ 2 μ} {f₀ : Lp ℝ 2 μ}
    {g : ℕ → Lp ℝ 2 μ} {g₀ : Lp ℝ 2 μ} (hf_lim : Tendsto f atTop (𝓝 f₀))
    (hg_lim : Tendsto g atTop (𝓝 g₀)) (hf₀ : MemLp (f₀ : X → ℝ) ⊤ μ)
    (hg : ∀ n, MemLp ((g n : Lp ℝ 2 μ) : X → ℝ) ⊤ μ) (hg₀ : MemLp (g₀ : X → ℝ) ⊤ μ)
    {Mf Mg : ℝ} (hMf : 0 ≤ Mf) (hMg : 0 ≤ Mg)
    (hf₀B : ∀ᵐ x ∂μ, |(f₀ : X → ℝ) x| ≤ Mf) (hgB : ∀ n, ∀ᵐ x ∂μ, |(g n : X → ℝ) x| ≤ Mg) :
    Tendsto (fun n ↦ mulLpOfMemLpTop (f n) (g n) (hg n)) atTop
      (𝓝 (mulLpOfMemLpTop f₀ g₀ hg₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
    simpa only [mul_zero, add_zero] using
      ((tendsto_const_nhds (x := Mg)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hf_lim)).add
        ((tendsto_const_nhds (x := Mf)).mul (tendsto_iff_norm_sub_tendsto_zero.mp hg_lim)))
  have hsplit : mulLpOfMemLpTop (f n) (g n) (hg n) - mulLpOfMemLpTop f₀ g₀ hg₀ =
      mulLpOfMemLpTop (f n - f₀) (g n) (hg n) + mulLpOfMemLpTop (g n - g₀) f₀ hf₀ := Lp.ext <| by
    filter_upwards [Lp.coeFn_sub (mulLpOfMemLpTop (f n) (g n) (hg n)) (mulLpOfMemLpTop f₀ g₀ hg₀),
      mulLpOfMemLpTop_coeFn (f n) (g n) (hg n), mulLpOfMemLpTop_coeFn f₀ g₀ hg₀,
      Lp.coeFn_add (mulLpOfMemLpTop (f n - f₀) (g n) (hg n)) (mulLpOfMemLpTop (g n - g₀) f₀ hf₀),
      mulLpOfMemLpTop_coeFn (f n - f₀) (g n) (hg n), mulLpOfMemLpTop_coeFn (g n - g₀) f₀ hf₀,
      Lp.coeFn_sub (f n) f₀, Lp.coeFn_sub (g n) g₀] with x h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1, Pi.sub_apply, h2, h3, h4, Pi.add_apply, h5, h6, h7, h8, Pi.sub_apply, Pi.sub_apply]
    ring
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add
    (norm_mulLpOfMemLpTop_le_of_bound (f n - f₀) (g n) (hg n) hMg (hgB n))
    (norm_mulLpOfMemLpTop_le_of_bound (g n - g₀) f₀ hf₀ hMf hf₀B))

end BoundedProductHelpers

section TruncationAndStrongConvergence

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private lemma memLp_of_lip_contraction (Φ : ℝ → ℝ) (h0 : Φ 0 = 0)
    (hlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|) (hmeas : Continuous Φ) (u : Lp ℝ 2 μ) :
    MemLp (fun x ↦ Φ (u x)) 2 μ :=
  MemLp.of_le_mul (c := 1) (Lp.memLp u)
    (hmeas.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]; simpa [h0] using hlip (u x) 0)

/-- Apply a continuous normal contraction `Φ` pointwise on `Lp ℝ 2 μ`. -/
def lipLp (Φ : ℝ → ℝ) (h0 : Φ 0 = 0) (hlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|)
    (hmeas : Continuous Φ) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  (memLp_of_lip_contraction Φ h0 hlip hmeas u).toLp (fun x ↦ Φ (u x))

theorem lipLp_coeFn (Φ : ℝ → ℝ) (h0 : Φ 0 = 0) (hlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|)
    (hmeas : Continuous Φ) (u : Lp ℝ 2 μ) :
    (lipLp Φ h0 hlip hmeas u : X → ℝ) =ᵐ[μ] fun x ↦ Φ (u x) :=
  (memLp_of_lip_contraction Φ h0 hlip hmeas u).coeFn_toLp

theorem norm_lipLp_sub_le (Φ : ℝ → ℝ) (h0 : Φ 0 = 0)
    (hlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|) (hmeas : Continuous Φ) (u v : Lp ℝ 2 μ) :
    ‖lipLp Φ h0 hlip hmeas u - lipLp Φ h0 hlip hmeas v‖ ≤ ‖u - v‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_)
  filter_upwards [Lp.coeFn_sub (lipLp Φ h0 hlip hmeas u) (lipLp Φ h0 hlip hmeas v),
    lipLp_coeFn Φ h0 hlip hmeas u, lipLp_coeFn Φ h0 hlip hmeas v, Lp.coeFn_sub u v]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, h4, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  exact hlip (u x) (v x)

theorem tendsto_lipLp (Φ : ℕ → ℝ → ℝ) (h0 : ∀ n : ℕ, Φ n 0 = 0)
    (hlip : ∀ (n : ℕ) (x y : ℝ), |Φ n x - Φ n y| ≤ |x - y|) (hmeas : ∀ n : ℕ, Continuous (Φ n))
    (u : Lp ℝ 2 μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ Φ n (u x)) atTop (𝓝 (u x))) :
    Tendsto (fun n ↦ lipLp (Φ n) (h0 n) (hlip n) (hmeas n) u) atTop (𝓝 u) := by
  let f : ℕ → Lp ℝ 2 μ := fun n ↦ lipLp (Φ n) (h0 n) (hlip n) (hmeas n) u
  have hae (n : ℕ) : ∀ᵐ x ∂μ, ((f n - u : Lp ℝ 2 μ) : X → ℝ) x = Φ n (u x) - u x :=
    ((Lp.coeFn_sub (f n) u).and (lipLp_coeFn (Φ n) (h0 n) (hlip n) (hmeas n) u)).mono fun x
      ⟨h1, h2⟩ ↦ by rw [h1, Pi.sub_apply, h2]
  have hsq : Tendsto (fun n ↦ ∫ x, (f n - u) x ^ 2 ∂μ) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (x : X) ↦ ((f n - u : Lp ℝ 2 μ) x) ^ 2) (fun x ↦ (2 * |u x|) ^ 2)
      (fun n ↦ (Lp.aestronglyMeasurable _).pow 2) ((Lp.memLp u).abs.const_mul 2).integrable_sq
      (fun n ↦ (hae n).mono fun x hx ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), hx, ← sq_abs]
        have h1 : |Φ n (u x)| ≤ |u x| := by simpa [h0 n] using hlip n (u x) 0
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2)
      (((ae_all_iff.mpr hae).and hlim).mono fun x ⟨hx, hux⟩ ↦ by
        have h1 : Tendsto (fun n ↦ Φ n (u x) - u x) atTop (𝓝 0) := by
          simpa only [sub_self] using hux.sub (tendsto_const_nhds (x := u x))
        simpa only [zero_pow two_ne_zero] using (h1.congr fun n ↦ (hx n).symm).pow 2)
    simpa only [integral_zero] using hdom
  rw [Metric.tendsto_atTop] at hsq ⊢; intro ε hε
  obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε); refine ⟨N, fun n hn ↦ ?_⟩
  have hnorm : ‖f n - u‖ ^ 2 = ∫ x, (f n - u) x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq])
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← hnorm] at hlt
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le hlt

private lemma abs_max_sub_max_le (a b c d : ℝ) : |max a b - max c d| ≤ |a - c| + |b - d| := by
  have h1 (p q r s : ℝ) : max p q - max r s ≤ |p - r| + |q - s| :=
    sub_le_iff_le_add'.mpr (max_le
      (by linarith [le_max_left r s, sub_le_iff_le_add'.mp (le_abs_self (p - r)),
        abs_nonneg (q - s)])
      (by linarith [le_max_right r s, sub_le_iff_le_add'.mp (le_abs_self (q - s)),
        abs_nonneg (p - r)]))
  exact abs_sub_le_iff.mpr ⟨h1 a b c d, by simpa [abs_sub_comm] using h1 c d a b⟩

/-- Symmetric clamping of `x : ℝ` onto `[-K, K]`. -/
@[expose] def clampReal (K x : ℝ) : ℝ := max (-K) (min x K)

lemma clampReal_zero {K : ℝ} (hK : 0 ≤ K) : clampReal K 0 = 0 := by
  dsimp only [clampReal]; rw [min_eq_left hK, max_eq_right (by linarith)]

lemma clampReal_lip (K x y : ℝ) : |clampReal K x - clampReal K y| ≤ |x - y| := by
  have hmin : |min x K - min y K| ≤ |x - y| := by
    rcases le_total x K with hx | hx <;> rcases le_total y K with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · simp [min_eq_right hx, min_eq_right hy]
  have h := abs_max_sub_max_le (-K) (min x K) (-K) (min y K)
  rw [sub_self, abs_zero, zero_add] at h; exact h.trans hmin

lemma clampReal_abs_le {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : |clampReal K x| ≤ K :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

/-- Symmetric clamping onto `[-K, K]` lifted to `Lp ℝ 2 μ`. -/
@[expose] def clampLp (K : ℝ) (hK : 0 ≤ K) (u : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  lipLp (clampReal K) (clampReal_zero hK) (clampReal_lip K)
    (continuous_const.max (continuous_id.min continuous_const)) u

lemma clampLp_coeFn {K : ℝ} (hK : 0 ≤ K) (u : Lp ℝ 2 μ) :
    (clampLp K hK u : X → ℝ) =ᵐ[μ] fun x ↦ clampReal K (u x) := lipLp_coeFn _ _ _ _ u

theorem memLp_top_clampLp {K : ℝ} (hK : 0 ≤ K) (u : Lp ℝ 2 μ) :
    MemLp ((clampLp K hK u : Lp ℝ 2 μ) : X → ℝ) ⊤ μ :=
  memLp_top_of_bound (Lp.aestronglyMeasurable _) K
    ((clampLp_coeFn hK u).mono fun _ hx ↦ by rw [Real.norm_eq_abs, hx]; exact clampReal_abs_le hK _)

theorem clampLp_eq_self {K : ℝ} (hK : 0 ≤ K) {u : Lp ℝ 2 μ}
    (hu : ∀ᵐ x ∂μ, |(u : X → ℝ) x| ≤ K) : clampLp K hK u = u := Lp.ext <| by
  filter_upwards [clampLp_coeFn hK u, hu] with x h1 h2
  obtain ⟨hl, hr⟩ := abs_le.mp h2; dsimp only [clampReal] at h1
  rw [h1, min_eq_left hr, max_eq_right hl]

theorem tendsto_clampLp (u : Lp ℝ 2 μ) :
    Tendsto (fun n : ℕ ↦ clampLp (n : ℝ) (Nat.cast_nonneg n) u) atTop (𝓝 u) := by
  refine tendsto_lipLp (fun n ↦ clampReal (n : ℝ)) (fun n ↦ clampReal_zero (Nat.cast_nonneg n))
    (fun n ↦ clampReal_lip (n : ℝ))
    (fun _ ↦ continuous_const.max (continuous_id.min continuous_const)) u
    (ae_of_all _ fun x ↦ tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |u x|) fun n hn ↦ ?_)
  obtain ⟨hl, hr⟩ := abs_le.mp ((Nat.le_ceil |u x|).trans (Nat.cast_le.mpr hn))
  dsimp only [clampReal]; rw [min_eq_left hr, max_eq_right hl]

end TruncationAndStrongConvergence

namespace DirichletForm

section PrePartAndApprox

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Convergence of `Q.form (s n) v` for an `L²`-convergent energy-bounded sequence `s n`. -/
theorem tendsto_form_of_bounded_tendsto_Lp (Q : DirichletForm μ) {s : ℕ → Q.domain}
    {u : Q.domain} (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 u.1))
    {R : ℝ} (hs_bd : ∀ n : ℕ, Q.form (s n) (s n) ≤ R) (v : Q.domain) :
    Tendsto (fun n ↦ Q.form (s n) v) atTop (𝓝 (Q.form u v)) := by
  let H := ClosedMarkovForm.FormHilbert Q.toClosedMarkovForm
  let L : Lp ℝ 2 μ →ₗ[ℝ] H :=
    { toFun := fun g ↦ ⟨⟨Q.resolvent one_pos g, Q.resolvent_mem_domain one_pos g⟩⟩
      map_add' := fun _ _ ↦ ClosedMarkovForm.FormHilbert.ext (Subtype.ext (map_add _ _ _))
      map_smul' := fun _ _ ↦ ClosedMarkovForm.FormHilbert.ext (Subtype.ext (map_smul _ _ _)) }
  have hR1_dense : Dense (LinearMap.range L : Set H) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]; intro ψ hψ
    have h0 : inner ℝ (ψ.val : Lp ℝ 2 μ) (ψ.val : Lp ℝ 2 μ) = 0 := by
      have horth := hψ (L ψ.val) ⟨ψ.val, rfl⟩; rw [ClosedMarkovForm.FormHilbert.inner_def] at horth
      have hv := Q.form_resolvent_add_smul_inner one_pos ψ.val ψ.val
      rw [one_mul] at hv; exact hv.symm.trans horth
    exact ClosedMarkovForm.FormHilbert.ext (Subtype.ext (inner_self_eq_zero.mp h0))
  obtain ⟨B, hB⟩ := (hs_lim.cauchySeq.isBounded_range).subset_closedBall 0
  let C : ℝ := Real.sqrt (max R 0 + B ^ 2)
  have hC (n : ℕ) : ‖(⟨s n⟩ : H)‖ ≤ C := by
    rw [ClosedMarkovForm.FormHilbert.norm_eq_formNorm, ClosedMarkovForm.formNorm_def,
      ClosedMarkovForm.formNormSq_def]
    exact Real.sqrt_le_sqrt (add_le_add ((hs_bd n).trans (le_max_left R 0))
      (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_zero_right] using hB (Set.mem_range_self n)) 2))
  have hinner_v : Tendsto (fun n ↦ inner ℝ (⟨s n⟩ : H) (⟨v⟩ : H)) atTop
      (𝓝 (inner ℝ (⟨u⟩ : H) (⟨v⟩ : H))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let M : ℝ := C + ‖(⟨u⟩ : H)‖ + 1; have hM : 0 < M := by positivity
    obtain ⟨_, ⟨g, rfl⟩, hφv⟩ := Metric.mem_closure_iff.mp (hR1_dense (⟨v⟩ : H))
      (ε / (2 * M)) (by positivity)
    have heq (z : H) : inner ℝ z (L g) = inner ℝ (z.val : Lp ℝ 2 μ) g := by
      rw [ClosedMarkovForm.FormHilbert.inner_def]
      have hv := Q.form_resolvent_add_smul_inner one_pos g z.val
      rw [Q.symm ⟨Q.resolvent one_pos g, Q.resolvent_mem_domain one_pos g⟩ z.val, one_mul,
        real_inner_comm (z.val : Lp ℝ 2 μ) _, real_inner_comm (z.val : Lp ℝ 2 μ) _] at hv
      exact hv
    have hlim_g : Tendsto (fun n ↦ inner ℝ (⟨s n⟩ : H) (L g)) atTop
        (𝓝 (inner ℝ (⟨u⟩ : H) (L g))) := by
      simpa only [heq] using hs_lim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := g))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_g (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm] at hφv
    have hd12 : |inner ℝ ((⟨s n⟩ : H) - ⟨u⟩) ((⟨v⟩ : H) - L g)| < ε / 2 :=
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans (by linarith [hC n])) (norm_nonneg _))).trans_lt
          ((mul_lt_mul_of_pos_left hφv hM).trans_eq (by field_simp [hM.ne']))
    have hd3 : |inner ℝ (⟨s n⟩ : H) (L g) - inner ℝ (⟨u⟩ : H) (L g)| < ε / 2 := by
      simpa [Real.dist_eq] using hN n hn
    rw [Real.dist_eq, show inner ℝ (⟨s n⟩ : H) (⟨v⟩ : H) - inner ℝ (⟨u⟩ : H) (⟨v⟩ : H) =
      inner ℝ ((⟨s n⟩ : H) - ⟨u⟩) ((⟨v⟩ : H) - L g) +
        (inner ℝ (⟨s n⟩ : H) (L g) - inner ℝ (⟨u⟩ : H) (L g)) by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring]
    exact ((abs_add_le _ _).trans_lt (add_lt_add hd12 hd3)).trans_eq (add_halves ε)
  have hsplit (a b : Q.domain) : Q.form a b =
      inner ℝ (⟨a⟩ : H) ⟨b⟩ - inner ℝ (a : Lp ℝ 2 μ) (b : Lp ℝ 2 μ) := by
    rw [ClosedMarkovForm.FormHilbert.inner_def]; ring
  simp_rw [hsplit]; exact hinner_v.sub (hs_lim.inner tendsto_const_nhds)

/-- Strong form-norm convergence `Q.form (s n - u) (s n - u) → 0` when `s n → u` in `L²` and
`Q.form (s n) (s n) ≤ Q.form u u`. -/
theorem tendsto_form_sub_of_le (Q : DirichletForm μ) {s : ℕ → Q.domain} {u : Q.domain}
    (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 u.1))
    (hs_le : ∀ n : ℕ, Q.form (s n) (s n) ≤ Q.form u u) :
    Tendsto (fun n ↦ Q.form (s n - u) (s n - u)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ Q.nonneg _) (fun n ↦ ?_) (by
    simpa using ((tendsto_const_nhds (x := Q.form u u)).sub
      (tendsto_form_of_bounded_tendsto_Lp Q hs_lim hs_le u)).const_mul 2)
  have hexp : Q.form (s n - u) (s n - u) =
      Q.form (s n) (s n) - 2 * Q.form (s n) u + Q.form u u := by
    simp only [map_sub, LinearMap.sub_apply, Q.symm u (s n)]; ring
  linarith [hs_le n]

/-- Bilinear form convergence `Q.form (s n) (t n) → Q.form u v` under `L²` convergence and
energy upper bounds. -/
theorem tendsto_form_bilin_of_le (Q : DirichletForm μ) {s t : ℕ → Q.domain}
    {u v : Q.domain} (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 u.1))
    (ht_lim : Tendsto (fun n ↦ (t n : Lp ℝ 2 μ)) atTop (𝓝 v.1))
    (hs_le : ∀ n : ℕ, Q.form (s n) (s n) ≤ Q.form u u)
    (ht_le : ∀ n : ℕ, Q.form (t n) (t n) ≤ Q.form v v) :
    Tendsto (fun n ↦ Q.form (s n) (t n)) atTop (𝓝 (Q.form u v)) := by
  have hs0 := tendsto_form_sub_of_le Q hs_lim hs_le
  have ht0 := tendsto_form_sub_of_le Q ht_lim ht_le
  have hbd : Tendsto (fun n ↦ Real.sqrt (Q.form (s n - u) (s n - u)) * Real.sqrt (Q.form v v) +
      Real.sqrt (Q.form u u) * Real.sqrt (Q.form (t n - v) (t n - v))) atTop (𝓝 0) := by
    simpa using (hs0.sqrt.mul tendsto_const_nhds).add (tendsto_const_nhds.mul ht0.sqrt)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hbd
  rw [Real.norm_eq_abs, show Q.form (s n) (t n) - Q.form u v =
    Q.form (s n - u) (t n) + Q.form u (t n - v) by simp only [map_sub, LinearMap.sub_apply]; ring]
  exact (abs_add_le _ _).trans (add_le_add ((Q.abs_le_sqrt_mul_sqrt (s n - u) (t n)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (ht_le n)) (Real.sqrt_nonneg _)))
    (Q.abs_le_sqrt_mul_sqrt u (t n - v)))

/-- Lower semicontinuity and domain membership for `P.form` along `L²`-convergent bounded-energy
sequences. -/
theorem mem_domain_and_form_le_of_tendsto_Lp (P : DirichletForm μ) {s : ℕ → P.domain}
    {u : Lp ℝ 2 μ} (hs_lim : Tendsto (fun n ↦ (s n : Lp ℝ 2 μ)) atTop (𝓝 u)) {R : ℝ}
    (hs_bd : ∀ n : ℕ, P.form (s n) (s n) ≤ R) :
    ∃ hu : u ∈ P.domain, P.form ⟨u, hu⟩ ⟨u, hu⟩ ≤ R := by
  have happrox (t : {β : ℝ // 0 < β}) : P.approxForm t.2 u u ≤ R := by
    have hcont : Continuous fun w : Lp ℝ 2 μ ↦ P.approxForm t.2 w w := by
      simp only [approxForm_apply]
      exact continuous_const.mul ((continuous_id.sub (t.1 • P.resolvent t.2).continuous).inner
        continuous_id)
    exact le_of_tendsto (hcont.continuousAt.tendsto.comp hs_lim)
      (Eventually.of_forall fun n ↦ (P.approxForm_le_form t.2 (s n)).trans (hs_bd n))
  have hu : u ∈ P.domain := (P.mem_domain_iff_bddAbove_approxForm u).mpr
    ⟨R, by rintro _ ⟨t, rfl⟩; exact happrox t⟩
  refine ⟨hu, ?_⟩; rw [P.form_eq_iSup_approxForm ⟨u, hu⟩]
  have : Nonempty {β : ℝ // 0 < β} := ⟨⟨1, one_pos⟩⟩; exact ciSup_le happrox

/-- The pre-domain of bounded functions `f ∈ L^∞(μ) ∩ L²(μ)` whose product `φ * f` lies in
`Q.domain`. -/
def prePartDomain (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {f : Lp ℝ 2 μ | MemLp (f : X → ℝ) ⊤ μ ∧
    mulLpOfMemLpTop f φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1) ∈ Q.domain}
  zero_mem' := ⟨MemLp.zero.ae_eq (Lp.coeFn_zero ℝ 2 μ).symm, by
    rw [mulLpOfMemLpTop_zero_left]; exact Q.domain.zero_mem⟩
  add_mem' {a b} ha hb := ⟨(ha.1.add hb.1).ae_eq (Lp.coeFn_add a b).symm, by
    rw [mulLpOfMemLpTop_add_left]; exact Q.domain.add_mem ha.2 hb.2⟩
  smul_mem' c {a} ha := ⟨(ha.1.const_smul c).ae_eq (Lp.coeFn_smul c a).symm, by
    rw [mulLpOfMemLpTop_smul_left]; exact Q.domain.smul_mem c ha.2⟩

@[simp, grind =]
theorem mem_prePartDomain_iff {Q : DirichletForm μ} {φ : Q.domain}
    {hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)} {hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)} {f : Lp ℝ 2 μ} :
    f ∈ Q.prePartDomain φ hφ0 hφ1 ↔ MemLp (f : X → ℝ) ⊤ μ ∧
      mulLpOfMemLpTop f φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1) ∈ Q.domain := Iff.rfl

theorem memLp_top_of_mem_prePartDomain {Q : DirichletForm μ} {φ : Q.domain}
    {hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)} {hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)}
    {f : Lp ℝ 2 μ} (hf : f ∈ Q.prePartDomain φ hφ0 hφ1) : MemLp (f : X → ℝ) ⊤ μ :=
  (mem_prePartDomain_iff.mp hf).1

private def approxPartRaw (Q : DirichletForm μ) (φ : Lp ℝ 2 μ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ)) {β : ℝ} (hβ : 0 < β) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
  let Mφ := mulLpCLM φ (memLp_top_of_nonneg_le_one hφ0 hφ1)
  let hT := Q.resolvent_subMarkov hβ hφ0 hφ1
  let MTφ := mulLpCLM (β • Q.resolvent hβ φ) (memLp_top_of_nonneg_le_one hT.1 hT.2)
  LinearMap.mk₂ ℝ
    (fun f g ↦ β * (inner ℝ (Mφ f) (MTφ g) - β * inner ℝ (Q.resolvent hβ (Mφ f)) (Mφ g)))
    (fun _ _ _ ↦ by simp only [map_add, inner_add_left]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_left, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [map_add, inner_add_right]; ring)
    (fun _ _ _ ↦ by simp only [map_smul, real_inner_smul_right, smul_eq_mul]; ring)

private lemma approxPartRaw_apply (Q : DirichletForm μ) (φ : Lp ℝ 2 μ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ)) {β : ℝ} (hβ : 0 < β) (f g : Lp ℝ 2 μ) :
    approxPartRaw Q φ hφ0 hφ1 hβ f g =
      β * (inner ℝ (mulLpOfMemLpTop f φ (memLp_top_of_nonneg_le_one hφ0 hφ1))
          (mulLpOfMemLpTop g (β • Q.resolvent hβ φ)
            (memLp_top_of_nonneg_le_one (Q.resolvent_subMarkov hβ hφ0 hφ1).1
              (Q.resolvent_subMarkov hβ hφ0 hφ1).2)) -
        β * inner ℝ (Q.resolvent hβ (mulLpOfMemLpTop f φ (memLp_top_of_nonneg_le_one hφ0 hφ1)))
          (mulLpOfMemLpTop g φ (memLp_top_of_nonneg_le_one hφ0 hφ1))) := rfl

private lemma approxPartRaw_eq_sub_approxForm (Q : DirichletForm μ) (φ : Lp ℝ 2 μ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ)) {β : ℝ} (hβ : 0 < β) {f g : Lp ℝ 2 μ}
    (hg_top : MemLp (g : X → ℝ) ⊤ μ) :
    approxPartRaw Q φ hφ0 hφ1 hβ f g =
      Q.approxForm hβ (mulLpOfMemLpTop f φ (memLp_top_of_nonneg_le_one hφ0 hφ1))
          (mulLpOfMemLpTop g φ (memLp_top_of_nonneg_le_one hφ0 hφ1)) -
        Q.approxForm hβ (mulLpOfMemLpTop (mulLpOfMemLpTop f g hg_top) φ
          (memLp_top_of_nonneg_le_one hφ0 hφ1)) φ := by
  have hφ_top := memLp_top_of_nonneg_le_one hφ0 hφ1
  have hTφ := Q.resolvent_subMarkov hβ hφ0 hφ1
  have hTφ_top := memLp_top_of_nonneg_le_one hTφ.1 hTφ.2
  rw [approxPartRaw_apply, approxForm_apply, approxForm_apply,
    inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  have h1 := inner_mulLp_mul_right f g φ φ hg_top hφ_top hφ_top
  have h2 : inner ℝ (mulLpOfMemLpTop f φ hφ_top)
        (mulLpOfMemLpTop g (β • Q.resolvent hβ φ) hTφ_top) =
      inner ℝ (Q.resolvent hβ (mulLpOfMemLpTop (mulLpOfMemLpTop f g hg_top) φ hφ_top))
        (β • φ) := by
    rw [inner_mulLp_mul_right f g φ (β • Q.resolvent hβ φ) hg_top hφ_top hTφ_top,
      real_inner_smul_right, ← Q.inner_resolvent_comm hβ, real_inner_smul_right]
  rw [real_inner_smul_right] at h2; rw [h1, h2]; ring

private lemma tendsto_approxPartRaw_joint (Q : DirichletForm μ) {β : ℝ} (hβ : 0 < β)
    {f : ℕ → Lp ℝ 2 μ} {f₀ : Lp ℝ 2 μ} {φ : ℕ → Lp ℝ 2 μ} {φ₀ : Lp ℝ 2 μ}
    (hf_lim : Tendsto f atTop (𝓝 f₀)) (hφ_lim : Tendsto φ atTop (𝓝 φ₀))
    (hf₀ : MemLp (f₀ : X → ℝ) ⊤ μ) {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hf₀B : ∀ᵐ x ∂μ, |(f₀ : X → ℝ) x| ≤ Mf)
    (hφ0 : ∀ n, 0 ≤ φ n) (hφ1 : ∀ n, φ n ≤ᵐ[μ] (1 : X → ℝ))
    (hφ₀0 : 0 ≤ φ₀) (hφ₀1 : φ₀ ≤ᵐ[μ] (1 : X → ℝ)) :
    Tendsto (fun n ↦ approxPartRaw Q (φ n) (hφ0 n) (hφ1 n) hβ (f n) (f n)) atTop
      (𝓝 (approxPartRaw Q φ₀ hφ₀0 hφ₀1 hβ f₀ f₀)) := by
  have hm_fφ := tendsto_mulLpOfMemLpTop_joint hf_lim hφ_lim hf₀
    (fun n ↦ memLp_top_of_nonneg_le_one (hφ0 n) (hφ1 n)) (memLp_top_of_nonneg_le_one hφ₀0 hφ₀1)
    hMf zero_le_one hf₀B (fun n ↦ ae_abs_le_one_of_nonneg_le_one (hφ0 n) (hφ1 n))
  have hm_fT := tendsto_mulLpOfMemLpTop_joint hf_lim
    (((β • Q.resolvent hβ).continuous.continuousAt.tendsto).comp hφ_lim) hf₀
    (fun n ↦ memLp_top_of_nonneg_le_one (Q.resolvent_subMarkov hβ (hφ0 n) (hφ1 n)).1
      (Q.resolvent_subMarkov hβ (hφ0 n) (hφ1 n)).2)
    (memLp_top_of_nonneg_le_one (Q.resolvent_subMarkov hβ hφ₀0 hφ₀1).1
      (Q.resolvent_subMarkov hβ hφ₀0 hφ₀1).2) hMf zero_le_one hf₀B
    (fun n ↦ ae_abs_le_one_of_nonneg_le_one (Q.resolvent_subMarkov hβ (hφ0 n) (hφ1 n)).1
      (Q.resolvent_subMarkov hβ (hφ0 n) (hφ1 n)).2)
  simp only [approxPartRaw_apply]
  exact tendsto_const_nhds.mul ((hm_fφ.inner hm_fT).sub (tendsto_const_nhds.mul
    ((((Q.resolvent hβ).continuous.continuousAt.tendsto).comp hm_fφ).inner hm_fφ)))

private lemma simpleApprox_map_of_lip (g : Lp ℝ 2 μ) (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0)
    (hΦlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|) (hΦfix : ∀ᵐ x ∂μ, Φ (g x) = g x) :
    let s₀ := fun n ↦ SimpleFunc.approxOn (g : X → ℝ) (Lp.stronglyMeasurable g).measurable
      (Set.range (g : X → ℝ) ∪ {0}) 0 (Or.inr rfl) n
    let s := fun n ↦ (s₀ n).map Φ
    ∃ hs : ∀ n, MemLp (s n) 2 μ, Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 g) := by
  let s₀ (n : ℕ) := SimpleFunc.approxOn (g : X → ℝ) (Lp.stronglyMeasurable g).measurable
    (Set.range (g : X → ℝ) ∪ {0}) 0 (Or.inr rfl) n
  let s (n : ℕ) : SimpleFunc X ℝ := (s₀ n).map Φ
  have hs₀ (n : ℕ) := SimpleFunc.memLp_approxOn_range (Lp.stronglyMeasurable g).measurable
    (Lp.memLp g) n
  have hs (n : ℕ) : MemLp (s n) 2 μ := MemLp.of_le_mul (c := 1) (hs₀ n) (s n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa only [s, SimpleFunc.map_apply, hΦ0, sub_zero] using hΦlip (s₀ n x) 0)
  refine ⟨hs, ?_⟩
  have ht0 := SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (Lp.stronglyMeasurable g).measurable (Lp.memLp g)
  rw [Lp.toLp_coeFn] at ht0; rw [Metric.tendsto_atTop] at ht0 ⊢
  intro ε hε; obtain ⟨N, hN⟩ := ht0 ε hε; refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn; rw [dist_eq_norm, Lp.norm_def] at h1 ⊢
  refine (ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
    ?_)).trans_lt h1
  filter_upwards [Lp.coeFn_sub ((hs n).toLp (s n)) g, (hs n).coeFn_toLp,
    Lp.coeFn_sub ((hs₀ n).toLp (s₀ n)) g, (hs₀ n).coeFn_toLp, hΦfix] with x h1' h2' h3' h4' hfix
  rw [h1', Pi.sub_apply, h2', h3', Pi.sub_apply, h4', Real.norm_eq_abs, Real.norm_eq_abs]
  change |Φ (s₀ n x) - g x| ≤ |s₀ n x - g x|; conv_lhs => rw [← hfix]
  exact hΦlip _ _

private lemma exists_monotone_unitCutoff_simpleApprox {φ ψ : Lp ℝ 2 μ} (hφ0 : 0 ≤ φ)
    (hφψ : φ ≤ ψ) (hψ1 : ψ ≤ᵐ[μ] (1 : X → ℝ)) :
    ∃ (σ τ : ℕ → SimpleFunc X ℝ) (hσ : ∀ n, MemLp (σ n) 2 μ) (hτ : ∀ n, MemLp (τ n) 2 μ),
      (∀ n x, 0 ≤ σ n x ∧ σ n x ≤ τ n x ∧ τ n x ≤ 1) ∧
      Tendsto (fun n ↦ (hσ n).toLp (σ n)) atTop (𝓝 φ) ∧
      Tendsto (fun n ↦ (hτ n).toLp (τ n)) atTop (𝓝 ψ) := by
  have ex_uc (g : Lp ℝ 2 μ) (hg0 : 0 ≤ g) (hg1 : g ≤ᵐ[μ] (1 : X → ℝ)) :
      ∃ (s : ℕ → SimpleFunc X ℝ) (hs : ∀ n, MemLp (s n) 2 μ),
        (∀ n x, 0 ≤ s n x ∧ s n x ≤ 1) ∧ Tendsto (fun n ↦ (hs n).toLp (s n)) atTop (𝓝 g) :=
    let ⟨hs, hlim⟩ := simpleApprox_map_of_lip g unitCutoff unitCutoff_zero abs_unitCutoff_sub_le
      (((Lp.coeFn_nonneg g).mpr hg0 |>.and hg1).mono fun _ ⟨h0, h1⟩ ↦ by
        rw [Pi.zero_apply] at h0; rw [Pi.one_apply] at h1; exact unitCutoff_of_mem_Icc ⟨h0, h1⟩)
    ⟨_, hs, fun n x ↦ ⟨unitCutoff_nonneg _, unitCutoff_le_one _⟩, hlim⟩
  obtain ⟨σ, hσ_mem, hσ_bd, hσ_lim⟩ := ex_uc φ hφ0 ((Lp.coeFn_le φ ψ).mpr hφψ |>.trans hψ1)
  obtain ⟨τ₀, hτ₀_mem, hτ₀_bd, hτ₀_lim⟩ := ex_uc ψ (hφ0.trans hφψ) hψ1
  let τ (n : ℕ) : SimpleFunc X ℝ := ((σ n).pair (τ₀ n)).map (fun p ↦ max p.1 p.2)
  have hτ_mem (n : ℕ) : MemLp (τ n) 2 μ := MemLp.of_le_mul (c := 1)
    ((hσ_mem n).abs.add (hτ₀_mem n).abs) (τ n).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Pi.add_apply, Pi.abs_apply, Pi.abs_apply]
      dsimp only [τ, SimpleFunc.map_apply, SimpleFunc.pair_apply]
      rw [abs_of_nonneg (le_max_of_le_left (hσ_bd n x).1),
        abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact max_le ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
        ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
  have hnorm_abs (a : Lp ℝ 2 μ) : ‖|a|‖ ≤ ‖a‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top a) (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
      ((Lp.coeFn_abs a).mono fun _ hx ↦ by rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]))
  have hτ_lim : Tendsto (fun n ↦ (hτ_mem n).toLp (τ n)) atTop (𝓝 ψ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      simpa only [add_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hσ_lim).add
        (tendsto_iff_norm_sub_tendsto_zero.mp hτ₀_lim))
    let a := (hσ_mem n).toLp (σ n) - φ; let b := (hτ₀_mem n).toLp (τ₀ n) - ψ
    have heLp : eLpNorm (((hτ_mem n).toLp (τ n) - ψ : Lp ℝ 2 μ) : X → ℝ) 2 μ ≤
        eLpNorm ((|a| + |b| : Lp ℝ 2 μ) : X → ℝ) 2 μ := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [Lp.coeFn_sub ((hτ_mem n).toLp (τ n)) ψ, (hτ_mem n).coeFn_toLp,
        Lp.coeFn_sub ((hσ_mem n).toLp (σ n)) φ, (hσ_mem n).coeFn_toLp,
        Lp.coeFn_sub ((hτ₀_mem n).toLp (τ₀ n)) ψ, (hτ₀_mem n).coeFn_toLp,
        Lp.coeFn_add |a| |b|, Lp.coeFn_abs a, Lp.coeFn_abs b,
        (Lp.coeFn_le φ ψ).mpr hφψ] with x h1 h2 h3 h4 h5 h6 hadd ha hb hφψx
      rw [h1, Pi.sub_apply, h2, hadd, Pi.add_apply, ha, hb, Real.norm_eq_abs,
        Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)), h3, Pi.sub_apply, h4,
        h5, Pi.sub_apply, h6]
      change |max (σ n x) (τ₀ n x) - ψ x| ≤ |σ n x - φ x| + |τ₀ n x - ψ x|
      conv_lhs => rw [← max_eq_right hφψx]
      exact abs_max_sub_max_le _ _ _ _
    exact (by rw [Lp.norm_def, Lp.norm_def]; exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) heLp :
      ‖(hτ_mem n).toLp (τ n) - ψ‖ ≤ ‖|a| + |b|‖).trans
        ((norm_add_le _ _).trans (add_le_add (hnorm_abs a) (hnorm_abs b)))
  exact ⟨σ, τ, hσ_mem, hτ_mem, fun n x ↦ ⟨(hσ_bd n x).1, le_max_left _ _,
    max_le (hσ_bd n x).2 (hτ₀_bd n x).2⟩, hσ_lim, hτ_lim⟩

private lemma finset_sum_Lp_coeFn' {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    (∑ i ∈ s, f i : Lp ℝ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : X → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 μ
  | @insert a s' ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s', f i), ih] with x hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]

private lemma sq_le_sq_of_abs_le {u M : ℝ} (hu : |u| ≤ M) : u ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2

private lemma pt_prod_bound_left {x y u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    x * y * (u - v) ^ 2 ≤ 2 * (u * x - v * y) ^ 2 + 2 * M ^ 2 * (x - y) ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_right (sq_le_sq_of_abs_le hv) (sq_nonneg (x - y))
  have h2 := mul_le_mul_of_nonneg_right (sq_le_sq_of_abs_le hu) (sq_nonneg (x - y))
  linarith [sq_nonneg ((u * x - v * y) + v * (x - y)), sq_nonneg ((u * x - v * y) + u * (x - y)),
    mul_nonneg (sq_nonneg (x - y)) (sq_nonneg (u - v)),
    show x ^ 2 * (u - v) ^ 2 + ((u * x - v * y) + v * (x - y)) ^ 2 =
      2 * (u * x - v * y) ^ 2 + 2 * (v ^ 2 * (x - y) ^ 2) by ring,
    show y ^ 2 * (u - v) ^ 2 + ((u * x - v * y) + u * (x - y)) ^ 2 =
      2 * (u * x - v * y) ^ 2 + 2 * (u ^ 2 * (x - y) ^ 2) by ring,
    show 2 * (x * y * (u - v) ^ 2) + (x - y) ^ 2 * (u - v) ^ 2 =
      x ^ 2 * (u - v) ^ 2 + y ^ 2 * (u - v) ^ 2 by ring]

private lemma pt_prod_bound_right {x y u v M : ℝ} (hu : |u| ≤ M) (hv : |v| ≤ M) :
    (u * x - v * y) ^ 2 ≤ 2 * (x * y * (u - v) ^ 2) + 4 * M ^ 2 * (x - y) ^ 2 := by
  have hdiff : (u - v) ^ 2 ≤ 4 * M ^ 2 := by
    have hs := sq_le_sq_of_abs_le (M := 2 * M) ((abs_sub u v).trans (by linarith)); linarith
  have havg : ((u + v) / 2) ^ 2 ≤ M ^ 2 := sq_le_sq_of_abs_le <| by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ two_pos]
    exact (abs_add_le u v).trans (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2 * ((x - y) / 2) ^ 2 by positivity)
  have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 * ((u + v) / 2) ^ 2 ≤ 2 * M ^ 2)
    (sq_nonneg (x - y))
  linarith [sq_nonneg (((x + y) / 2) * (u - v) - ((u + v) / 2) * (x - y)),
    show (u * x - v * y) ^ 2 + (((x + y) / 2) * (u - v) - ((u + v) / 2) * (x - y)) ^ 2 =
      2 * (x * y * (u - v) ^ 2) + 2 * ((x - y) / 2) ^ 2 * (u - v) ^ 2 +
        2 * ((u + v) / 2) ^ 2 * (x - y) ^ 2 by ring,
    show 2 * ((x - y) / 2) ^ 2 * (4 * M ^ 2) + 2 * M ^ 2 * (x - y) ^ 2 =
      4 * M ^ 2 * (x - y) ^ 2 by ring]

private lemma simpleQuad_kernel (Q Q' : DirichletForm μ) (hdom : Q.Dominates Q')
    {β : ℝ} (hβ : 0 < β) (s σ τ : SimpleFunc X ℝ)
    (hs : MemLp s 2 μ) (hσ : MemLp σ 2 μ) (hτ : MemLp τ 2 μ)
    (hσ0 : 0 ≤ (hσ.toLp σ : Lp ℝ 2 μ)) (hσ1 : (hσ.toLp σ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (hτ0 : 0 ≤ (hτ.toLp τ : Lp ℝ 2 μ)) (hτ1 : (hτ.toLp τ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (hσ_bd : ∀ x, 0 ≤ σ x ∧ σ x ≤ 1) (hτ_bd : ∀ x, 0 ≤ τ x ∧ τ x ≤ 1)
    (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0) (hΦlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|)
    (hsΦ : MemLp (s.map Φ) 2 μ) (hs2 : MemLp (fun x ↦ s x ^ 2) 2 μ)
    {Ms : ℝ} (hs_bd : ∀ x, |s x| ≤ Ms) :
    let sLp : Lp ℝ 2 μ := hs.toLp s; let σLp : Lp ℝ 2 μ := hσ.toLp σ
    let τLp : Lp ℝ 2 μ := hτ.toLp τ; let sΦLp : Lp ℝ 2 μ := hsΦ.toLp (s.map Φ)
    let s2Lp : Lp ℝ 2 μ := hs2.toLp (fun x ↦ s x ^ 2)
    (0 ≤ approxPartRaw Q σLp hσ0 hσ1 hβ sLp sLp) ∧
    (approxPartRaw Q σLp hσ0 hσ1 hβ sΦLp sΦLp ≤ approxPartRaw Q σLp hσ0 hσ1 hβ sLp sLp) ∧
    ((∀ x, σ x ≤ τ x) →
      approxPartRaw Q σLp hσ0 hσ1 hβ sLp sLp ≤ approxPartRaw Q τLp hτ0 hτ1 hβ sLp sLp) ∧
    (approxPartRaw Q σLp hσ0 hσ1 hβ sLp sLp ≤ Q'.approxForm hβ sLp sLp) ∧
    (approxPartRaw Q σLp hσ0 hσ1 hβ sLp sLp ≤
      2 * Q.approxForm hβ (mulLpOfMemLpTop sLp σLp (memLp_top_of_nonneg_le_one hσ0 hσ1))
          (mulLpOfMemLpTop sLp σLp (memLp_top_of_nonneg_le_one hσ0 hσ1)) +
        2 * Ms ^ 2 * Q.approxForm hβ σLp σLp) ∧
    (Q.approxForm hβ (mulLpOfMemLpTop sLp σLp (memLp_top_of_nonneg_le_one hσ0 hσ1))
        (mulLpOfMemLpTop sLp σLp (memLp_top_of_nonneg_le_one hσ0 hσ1)) ≤
      2 * approxPartRaw Q σLp hσ0 hσ1 hβ sLp sLp + 4 * Ms ^ 2 * Q.approxForm hβ σLp σLp) ∧
    (approxPartRaw Q σLp hσ0 hσ1 hβ s2Lp s2Lp ≤
      4 * Ms ^ 2 * approxPartRaw Q σLp hσ0 hσ1 hβ sLp sLp) := by
  classical
  dsimp only; set p := s.pair (σ.pair τ); set S : Finset (ℝ × ℝ × ℝ) := p.range.erase (0, 0, 0)
  let E : S → Set X := fun z ↦ p ⁻¹' {z.1}
  have hEm (z : S) : MeasurableSet (E z) := p.measurableSet_preimage {z.1}
  have hEf (z : S) : μ (E z) < ⊤ := by
    have hne : z.1 ≠ (0, 0, 0) := (Finset.mem_erase.mp z.2).1
    rcases ne_or_eq z.1.1 0 with h1 | h1
    · exact (measure_mono fun _ hx ↦ congrArg (·.1) hx).trans_lt
        (s.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) hs _ h1)
    rcases ne_or_eq z.1.2.1 0 with h2 | h2
    · exact (measure_mono fun _ hx ↦ congrArg (·.2.1) hx).trans_lt
        (σ.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) hσ _ h2)
    have h3 : z.1.2.2 ≠ 0 := fun h3 ↦ hne (Prod.ext h1 (Prod.ext h2 h3))
    exact (measure_mono fun _ hx ↦ congrArg (·.2.2) hx).trans_lt
      (τ.measure_preimage_lt_top_of_memLp (by norm_num) (by norm_num) hτ _ h3)
  have hEdisj : Pairwise fun i j ↦ Disjoint (E i) (E j) := fun _ _ hij ↦
    Set.disjoint_left.mpr fun _ hi hj ↦ hij (Subtype.ext (hi.symm.trans hj))
  let χ : S → Lp ℝ 2 μ := fun z ↦ indicatorConstLp 2 (hEm z) (hEf z).ne (1 : ℝ)
  have hχ_ae (z : S) : (χ z : X → ℝ) =ᵐ[μ] (E z).indicator (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hχ_nonneg (z : S) : 0 ≤ χ z := (Lp.coeFn_nonneg _).mp <|
    (hχ_ae z).mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact Set.indicator_nonneg (by simp) _
  have hsum_χ_le : (∑ z : S, χ z : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ) := by
    filter_upwards [finset_sum_Lp_coeFn' Finset.univ χ, ae_all_iff.mpr hχ_ae] with x hx hz
    rw [hx, Pi.one_apply]; simp_rw [hz]
    by_cases hmem : ∃ z₀ : S, x ∈ E z₀
    · obtain ⟨z₀, hz₀⟩ := hmem
      rw [Finset.sum_eq_single z₀ (fun z _ hzne ↦ by
        simp [show x ∉ E z from fun h ↦ Set.disjoint_left.mp (hEdisj hzne) h hz₀])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [hz₀]
    · push Not at hmem; simp [hmem]
  have hsmul_χ (c : S → ℝ) : (∑ z : S, c z • χ z : Lp ℝ 2 μ) =ᵐ[μ]
      fun x ↦ ∑ z : S, c z * (E z).indicator (fun _ ↦ (1 : ℝ)) x := by
    have hall : ∀ᵐ x ∂μ, ∀ z : S,
        ((c z • χ z : Lp ℝ 2 μ) : X → ℝ) x = c z * (E z).indicator (fun _ ↦ (1 : ℝ)) x :=
      ae_all_iff.mpr fun z ↦ ((Lp.coeFn_smul (c z) (χ z)).and (hχ_ae z)).mono fun _ ⟨h1, h2⟩ ↦ by
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [finset_sum_Lp_coeFn' Finset.univ (fun z ↦ c z • χ z), hall] with x h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun z _ ↦ h2 z
  have hsum_eval (c : S → ℝ) (x : X) :
      ∑ z : S, c z * (E z).indicator (fun _ ↦ (1 : ℝ)) x =
        if hpx : p x = (0, 0, 0) then 0
        else c ⟨p x, Finset.mem_erase.mpr ⟨hpx, p.mem_range_self x⟩⟩ := by
    split_ifs with hpx
    · exact Finset.sum_eq_zero fun z _ ↦ by
        simp [show x ∉ E z from fun hx ↦ (Finset.mem_erase.mp z.2).1 (hx.symm.trans hpx)]
    · rw [Finset.sum_eq_single ⟨p x, Finset.mem_erase.mpr ⟨hpx, p.mem_range_self x⟩⟩
        (fun z _ hzne ↦ by simp [show x ∉ E z from fun hx ↦ hzne (Subtype.ext hx.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [E]
  have htoLp_eq (f : X → ℝ) (hf : MemLp f 2 μ) (c : S → ℝ)
      (h0 : ∀ x, p x = (0, 0, 0) → f x = 0)
      (h1 : ∀ x (hpx : p x ≠ (0, 0, 0)),
        f x = c ⟨p x, Finset.mem_erase.mpr ⟨hpx, p.mem_range_self x⟩⟩) :
      hf.toLp f = ∑ z : S, c z • χ z := Lp.ext <| by
    filter_upwards [hf.coeFn_toLp, hsmul_χ c] with x hx1 hx2
    rw [hx1, hx2, hsum_eval]; split_ifs with hpx; exacts [h0 x hpx, h1 x hpx]
  have hsLp := htoLp_eq s hs (·.1.1) (fun _ hx ↦ congrArg (·.1) hx) fun _ _ ↦ rfl
  have hσLp := htoLp_eq σ hσ (·.1.2.1) (fun _ hx ↦ congrArg (·.2.1) hx) fun _ _ ↦ rfl
  have hτLp := htoLp_eq τ hτ (·.1.2.2) (fun _ hx ↦ congrArg (·.2.2) hx) fun _ _ ↦ rfl
  have hsΦLp := htoLp_eq _ hsΦ (fun z ↦ Φ z.1.1) (fun x hx ↦ by
    change Φ (s x) = 0; rw [show s x = 0 from congrArg (·.1) hx, hΦ0]) fun _ _ ↦ rfl
  have hs2Lp := htoLp_eq _ hs2 (·.1.1 ^ 2) (fun x hx ↦ by
    rw [show s x = 0 from congrArg (·.1) hx]; norm_num) fun _ _ ↦ rfl
  have hmul_eq {a b : Lp ℝ 2 μ} {ca cb : S → ℝ} (ha : a = ∑ z : S, ca z • χ z)
      (hb : b = ∑ z : S, cb z • χ z) (hb_top : MemLp (b : X → ℝ) ⊤ μ) :
      mulLpOfMemLpTop a b hb_top = ∑ z : S, (ca z * cb z) • χ z := Lp.ext <| by
    filter_upwards [mulLpOfMemLpTop_coeFn a b hb_top, ha.symm ▸ hsmul_χ ca, hb.symm ▸ hsmul_χ cb,
      hsmul_χ (fun z ↦ ca z * cb z)] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, hsum_eval, hsum_eval, hsum_eval]; split_ifs <;> simp
  let b (A : DirichletForm μ) (i j : S) : ℝ := inner ℝ ((β • A.resolvent hβ) (χ i)) (χ j)
  let m (i : S) : ℝ := inner ℝ (χ i) (χ i)
  let r (A : DirichletForm μ) (i : S) : ℝ := β * (m i - ∑ j : S, b A i j)
  have hb_symm (A : DirichletForm μ) (i j : S) : b A i j = b A j i := by
    dsimp only [b]; rw [smul_apply, real_inner_smul_left,
      A.inner_resolvent_comm hβ, real_inner_comm, ← real_inner_smul_left]; rfl
  have hb_nn (A : DirichletForm μ) (i j : S) : 0 ≤ b A i j := by
    dsimp only [b]; rw [L2.inner_def]; refine integral_nonneg_of_ae ?_
    have hTi := (A.resolvent_subMarkov (M := 1) hβ (hχ_nonneg i) ((hχ_ae i).mono fun _ hx ↦ by
      change (χ i : X → ℝ) _ ≤ 1; rw [hx, Set.indicator_apply]; split_ifs <;> norm_num)).1
    filter_upwards [(Lp.coeFn_nonneg _).mpr hTi, (Lp.coeFn_nonneg _).mpr (hχ_nonneg j)]
      with _ h1 h2
    rw [Pi.zero_apply] at h1 h2; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact mul_nonneg h2 h1
  have hb_le (i j : S) : b Q i j ≤ b Q' i j := by
    dsimp only [b]; simp only [smul_apply, real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ hβ.le
    rw [← sub_nonneg, ← inner_sub_left, L2.inner_def]; refine integral_nonneg_of_ae ?_
    filter_upwards [(Lp.coeFn_le _ _).mpr (hdom.resolvent_le hβ (hχ_nonneg i)),
      Lp.coeFn_sub (Q'.resolvent hβ (χ i)) (Q.resolvent hβ (χ i)),
      (Lp.coeFn_nonneg _).mpr (hχ_nonneg j)] with x hR hsub hχx
    rw [Pi.zero_apply] at hχx; rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hsub,
      Pi.sub_apply]
    exact mul_nonneg hχx (sub_nonneg.mpr hR)
  have hr_nn (A : DirichletForm μ) (i : S) : 0 ≤ r A i := by
    refine mul_nonneg hβ.le (sub_nonneg.mpr ?_)
    change ∑ j : S, b A i j ≤ m i; simp_rw [hb_symm A i]; dsimp only [b, m]
    have hmap : ∑ j : S, (β • A.resolvent hβ) (χ j) = (β • A.resolvent hβ) (∑ j : S, χ j) :=
      (map_sum (β • A.resolvent hβ) χ Finset.univ).symm
    rw [← sum_inner, hmap, L2.inner_def, L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    have hTsum := (A.resolvent_subMarkov hβ (Finset.sum_nonneg fun z _ ↦ hχ_nonneg z) hsum_χ_le).2
    filter_upwards [hχ_ae i, hTsum] with x hχi h2
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, hχi]
    by_cases hxE : x ∈ E i
    · rw [Set.indicator_of_mem hxE, one_mul, one_mul]; exact h2
    · simp [hxE]
  have horth (i j : S) (hij : i ≠ j) : inner ℝ (χ i) (χ j) = 0 := by
    rw [L2.inner_def]; refine integral_eq_zero_of_ae ?_
    filter_upwards [hχ_ae i, hχ_ae j] with x hi hj; rw [RCLike.inner_apply, hi, hj]
    by_cases hxi : x ∈ E i
    · simp [show x ∉ E j from fun h ↦ Set.disjoint_left.mp (hEdisj hij) hxi h]
    · simp [hxi]
  have happroxForm_bilin_sum (A : DirichletForm μ) (c d : S → ℝ) :
      A.approxForm hβ (∑ i : S, c i • χ i) (∑ i : S, d i • χ i) =
        (1 / 2) * ∑ i : S, ∑ j : S, (β * b A i j) * (c i - c j) * (d i - d j) +
          ∑ i : S, r A i * c i * d i := by
    rw [approxForm_apply, inner_sub_left, ← smul_apply]
    have h1 : inner ℝ (∑ i : S, c i • χ i) (∑ j : S, d j • χ j) = ∑ i : S, m i * c i * d i := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [inner_smul_left, inner_smul_right, horth i j hji.symm, mul_zero, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]; dsimp only [m]; ring
    have h2 : inner ℝ ((β • A.resolvent hβ) (∑ i : S, c i • χ i)) (∑ j : S, d j • χ j) =
        ∑ i : S, ∑ j : S, b A i j * c i * d j := by
      rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; dsimp only [b]; ring
    have hcomm (u v : S → ℝ) : ∑ i : S, ∑ j : S, b A i j * u j * v i =
        ∑ i : S, ∑ j : S, b A i j * u i * v j :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hb_symm A j i])
    have hcomm_jj : ∑ i : S, ∑ j : S, b A i j * c j * d j =
        ∑ i : S, ∑ j : S, b A i j * c i * d i :=
      Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hb_symm A j i])
    have h3 : ∑ i : S, ∑ j : S, b A i j * (c i - c j) * (d i - d j) =
        2 * ∑ i : S, (∑ j : S, b A i j) * c i * d i -
          2 * ∑ i : S, ∑ j : S, b A i j * c i * d j := by
      simp_rw [show ∀ i j, b A i j * (c i - c j) * (d i - d j) =
        (b A i j * c i * d i + b A i j * c j * d j) - (b A i j * c i * d j + b A i j * c j * d i)
        from fun _ _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, hcomm c d,
        hcomm_jj]
      rw [show ∑ i : S, ∑ j : S, b A i j * c i * d i =
        ∑ i : S, (∑ j : S, b A i j) * c i * d i from
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, ← Finset.sum_mul]]; ring
    have hr_sum : ∑ i : S, r A i * c i * d i =
        β * ∑ i : S, m i * c i * d i - β * ∑ i : S, (∑ j : S, b A i j) * c i * d i := by
      simp_rw [show ∀ i, r A i * c i * d i =
        β * (m i * c i * d i) - β * ((∑ j : S, b A i j) * c i * d i) from fun i ↦ by
        dsimp only [r]; ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hmul : ∑ i : S, ∑ j : S, (β * b A i j) * (c i - c j) * (d i - d j) =
        β * ∑ i : S, ∑ j : S, b A i j * (c i - c j) * (d i - d j) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, hr_sum, hmul, h3]; ring
  have happroxForm_sum (A : DirichletForm μ) (c : S → ℝ) :
      A.approxForm hβ (∑ i : S, c i • χ i) (∑ i : S, c i • χ i) =
        (1 / 2) * ∑ i : S, ∑ j : S, (β * b A i j) * (c i - c j) ^ 2 + ∑ i : S, r A i * c i ^ 2 := by
    rw [happroxForm_bilin_sum A c c]
    exact congrArg₂ (· + ·) (congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring)) (Finset.sum_congr rfl fun i _ ↦ by ring)
  have happroxPart_sum (f φ : Lp ℝ 2 μ) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ))
      (c d : S → ℝ) (hf_eq : f = ∑ z : S, c z • χ z) (hφ_eq : φ = ∑ z : S, d z • χ z) :
      approxPartRaw Q φ hφ0 hφ1 hβ f f =
        (1 / 2) * ∑ i : S, ∑ j : S, (β * b Q i j) * d i * d j * (c i - c j) ^ 2 := by
    have hc_top : MemLp (f : X → ℝ) ⊤ μ := by
      rw [hf_eq]; refine memLp_top_of_bound (Lp.aestronglyMeasurable _) (∑ z : S, |c z|) ?_
      filter_upwards [hsmul_χ c] with x hx; rw [Real.norm_eq_abs, hx, hsum_eval]; split_ifs
      · simpa using Finset.sum_nonneg fun z _ ↦ abs_nonneg (c z)
      · simpa using Finset.single_le_sum (fun z _ ↦ abs_nonneg (c z)) (Finset.mem_univ _)
    let hd_top := memLp_top_of_nonneg_le_one hφ0 hφ1
    rw [approxPartRaw_eq_sub_approxForm Q φ hφ0 hφ1 hβ hc_top, hmul_eq hf_eq hφ_eq hd_top,
      hmul_eq (hmul_eq hf_eq hf_eq hc_top) hφ_eq hd_top, hφ_eq,
      happroxForm_bilin_sum Q (fun z ↦ c z * d z) (fun z ↦ c z * d z),
      happroxForm_bilin_sum Q (fun z ↦ c z * c z * d z) d]
    have hkill : ∑ i : S, r Q i * (c i * d i) * (c i * d i) =
        ∑ i : S, r Q i * (c i * c i * d i) * d i := Finset.sum_congr rfl fun i _ ↦ by ring
    have hjump : (1 / 2) * ∑ i : S, ∑ j : S, (β * b Q i j) * (c i * d i - c j * d j) *
          (c i * d i - c j * d j) - (1 / 2) * ∑ i : S, ∑ j : S, (β * b Q i j) *
          (c i * c i * d i - c j * c j * d j) * (d i - d j) =
        (1 / 2) * ∑ i : S, ∑ j : S, (β * b Q i j) * d i * d j * (c i - c j) ^ 2 := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hz_mem (z : S) : ∃ x : X, p x = z.1 :=
    SimpleFunc.mem_range.mp (Finset.mem_erase.mp z.2).2
  have hz_s (z : S) : |z.1.1| ≤ Ms := let ⟨x, hx⟩ := hz_mem z; congrArg (·.1) hx ▸ hs_bd x
  have hz_σ (z : S) : 0 ≤ z.1.2.1 ∧ z.1.2.1 ≤ 1 :=
    let ⟨x, hx⟩ := hz_mem z; congrArg (·.2.1) hx ▸ hσ_bd x
  have hz_τ (z : S) : 0 ≤ z.1.2.2 ∧ z.1.2.2 ≤ 1 :=
    let ⟨x, hx⟩ := hz_mem z; congrArg (·.2.2) hx ▸ hτ_bd x
  have ha_nn (i j : S) : 0 ≤ β * b Q i j := mul_nonneg hβ.le (hb_nn Q i j)
  have hS1 := happroxPart_sum _ _ hσ0 hσ1 (·.1.1) (·.1.2.1) hsLp hσLp
  have hSτ := happroxPart_sum _ _ hτ0 hτ1 (·.1.1) (·.1.2.2) hsLp hτLp
  have hSΦ := happroxPart_sum _ _ hσ0 hσ1 (fun z ↦ Φ z.1.1) (·.1.2.1) hsΦLp hσLp
  have hS2 := happroxPart_sum _ _ hσ0 hσ1 (·.1.1 ^ 2) (·.1.2.1) hs2Lp hσLp
  have hQ_s := hsLp ▸ happroxForm_sum Q' (·.1.1)
  have hQ_σ := hσLp ▸ happroxForm_sum Q (·.1.2.1)
  have hQ_sσ := (hmul_eq hsLp hσLp (memLp_top_of_nonneg_le_one hσ0 hσ1)) ▸
    happroxForm_sum Q (fun z ↦ z.1.1 * z.1.2.1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS1]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg
      fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (ha_nn i j) (hz_σ i).1) (hz_σ j).1)
        (sq_nonneg _))
  · rw [hSΦ, hS1]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg (ha_nn i j) (hz_σ i).1) (hz_σ j).1)) (by norm_num)
    rw [← sq_abs (Φ i.1.1 - Φ j.1.1), ← sq_abs (i.1.1 - j.1.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hΦlip _ _) 2
  · intro hle; have hz_le (z : S) : z.1.2.1 ≤ z.1.2.2 :=
      let ⟨x, hx⟩ := hz_mem z; congrArg (·.2.1) hx ▸ congrArg (·.2.2) hx ▸ hle x
    rw [hS1, hSτ]; refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul (hz_le i) (hz_le j) (hz_σ j).1 (hz_τ i).1) (ha_nn i j)
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (i.1.1 - j.1.1))]
  · rw [hS1, hQ_s]
    refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr_nn Q' i) (sq_nonneg _))
    have hmul1 : i.1.2.1 * j.1.2.1 ≤ 1 :=
      (mul_le_of_le_one_left (hz_σ j).1 (hz_σ i).2).trans (hz_σ j).2
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hb_le i j) hβ.le) hmul1
      (mul_nonneg (hz_σ i).1 (hz_σ j).1) (mul_nonneg hβ.le (hb_nn Q' i j))
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (i.1.1 - j.1.1))]
  · rw [hS1, hQ_sσ, hQ_σ]
    have hkill : 0 ≤ 2 * ∑ i : S, r Q i * (i.1.1 * i.1.2.1) ^ 2 +
        2 * Ms ^ 2 * ∑ i : S, r Q i * i.1.2.1 ^ 2 := add_nonneg
      (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr_nn Q i) (sq_nonneg _)))
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr_nn Q i) (sq_nonneg _)))
    have htot : (∑ i : S, ∑ j : S, β * b Q i j * i.1.2.1 * j.1.2.1 * (i.1.1 - j.1.1) ^ 2) ≤
        ∑ i : S, ∑ j : S, (2 * (β * b Q i j * (i.1.1 * i.1.2.1 - j.1.1 * j.1.2.1) ^ 2) +
          2 * Ms ^ 2 * (β * b Q i j * (i.1.2.1 - j.1.2.1) ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        have hpt := mul_le_mul_of_nonneg_left
          (pt_prod_bound_left (x := i.1.2.1) (y := j.1.2.1) (hz_s i) (hz_s j)) (ha_nn i j)
        linarith
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot; linarith
  · rw [hQ_sσ, hS1, hQ_σ]
    have hkill : ∑ i : S, r Q i * (i.1.1 * i.1.2.1) ^ 2 ≤
        4 * Ms ^ 2 * ∑ i : S, r Q i * i.1.2.1 ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq : (i.1.1 * i.1.2.1) ^ 2 ≤ 4 * Ms ^ 2 * i.1.2.1 ^ 2 := by
        rw [mul_pow]; nlinarith [sq_le_sq_of_abs_le (hz_s i), sq_nonneg i.1.2.1, sq_nonneg Ms]
      nlinarith [mul_le_mul_of_nonneg_left hsq (hr_nn Q i)]
    have htot : (∑ i : S, ∑ j : S, β * b Q i j * (i.1.1 * i.1.2.1 - j.1.1 * j.1.2.1) ^ 2) ≤
        ∑ i : S, ∑ j : S, (2 * (β * b Q i j * i.1.2.1 * j.1.2.1 * (i.1.1 - j.1.1) ^ 2) +
          4 * Ms ^ 2 * (β * b Q i j * (i.1.2.1 - j.1.2.1) ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        have hpt := mul_le_mul_of_nonneg_left
          (pt_prod_bound_right (x := i.1.2.1) (y := j.1.2.1) (hz_s i) (hz_s j)) (ha_nn i j)
        linarith
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htot; linarith
  · rw [hS2, hS1]
    have htot : ∑ i : S, ∑ j : S, β * b Q i j * i.1.2.1 * j.1.2.1 * (i.1.1 ^ 2 - j.1.1 ^ 2) ^ 2 ≤
        ∑ i : S, ∑ j : S,
          4 * Ms ^ 2 * (β * b Q i j * i.1.2.1 * j.1.2.1 * (i.1.1 - j.1.1) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      have hab := sq_le_sq_of_abs_le (M := 2 * Ms)
        ((abs_add_le i.1.1 j.1.1).trans (by linarith [hz_s i, hz_s j]))
      have hsq : (i.1.1 ^ 2 - j.1.1 ^ 2) ^ 2 ≤ 4 * Ms ^ 2 * (i.1.1 - j.1.1) ^ 2 := by
        rw [show i.1.1 ^ 2 - j.1.1 ^ 2 = (i.1.1 + j.1.1) * (i.1.1 - j.1.1) by ring, mul_pow]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left hsq
        (mul_nonneg (mul_nonneg (ha_nn i j) (hz_σ i).1) (hz_σ j).1)]
    simp_rw [← Finset.mul_sum] at htot; linarith

private lemma approxPartRaw_bounded_props {Q Q' : DirichletForm μ} (hdom : Q.Dominates Q')
    {φ ψ : Lp ℝ 2 μ} (hφ0 : 0 ≤ φ) (hφψ : φ ≤ ψ) (hψ1 : ψ ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0)
    (hΦlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|) (hΦcont : Continuous Φ)
    {f : Lp ℝ 2 μ} (hf : MemLp (f : X → ℝ) ⊤ μ) {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hfM : ∀ᵐ x ∂μ, |(f : X → ℝ) x| ≤ Mf) :
    let hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ) := (Lp.coeFn_le φ ψ).mpr hφψ |>.trans hψ1
    let hψ0 : 0 ≤ ψ := hφ0.trans hφψ
    let fΦ := lipLp Φ hΦ0 hΦlip hΦcont f
    let fφ := mulLpOfMemLpTop f φ (memLp_top_of_nonneg_le_one hφ0 hφ1)
    let f2 := mulLpOfMemLpTop f f hf
    (0 ≤ approxPartRaw Q φ hφ0 hφ1 hβ f f) ∧
    (approxPartRaw Q φ hφ0 hφ1 hβ fΦ fΦ ≤ approxPartRaw Q φ hφ0 hφ1 hβ f f) ∧
    (approxPartRaw Q φ hφ0 hφ1 hβ f f ≤ approxPartRaw Q ψ hψ0 hψ1 hβ f f) ∧
    (approxPartRaw Q φ hφ0 hφ1 hβ f f ≤ Q'.approxForm hβ f f) ∧
    (approxPartRaw Q φ hφ0 hφ1 hβ f f ≤
      2 * Q.approxForm hβ fφ fφ + 2 * Mf ^ 2 * Q.approxForm hβ φ φ) ∧
    (Q.approxForm hβ fφ fφ ≤
      2 * approxPartRaw Q φ hφ0 hφ1 hβ f f + 4 * Mf ^ 2 * Q.approxForm hβ φ φ) ∧
    (approxPartRaw Q φ hφ0 hφ1 hβ f2 f2 ≤ 4 * Mf ^ 2 * approxPartRaw Q φ hφ0 hφ1 hβ f f) := by
  dsimp only
  have hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ) := (Lp.coeFn_le φ ψ).mpr hφψ |>.trans hψ1
  have hψ0 : 0 ≤ ψ := hφ0.trans hφψ; have hφ_top := memLp_top_of_nonneg_le_one hφ0 hφ1
  obtain ⟨hs, hs_lim⟩ := simpleApprox_map_of_lip f (clampReal Mf) (clampReal_zero hMf)
    (clampReal_lip Mf) (hfM.mono fun _ hx ↦ by
      obtain ⟨hl, hr⟩ := abs_le.mp hx; dsimp only [clampReal]; rw [min_eq_left hr, max_eq_right hl])
  let s₀ (n : ℕ) := SimpleFunc.approxOn (f : X → ℝ) (Lp.stronglyMeasurable f).measurable
    (Set.range (f : X → ℝ) ∪ {0}) 0 (Or.inr rfl) n
  let s (n : ℕ) : SimpleFunc X ℝ := (s₀ n).map (clampReal Mf)
  have hs_bd (n : ℕ) (x : X) : |s n x| ≤ Mf := clampReal_abs_le hMf _
  obtain ⟨σ, τ, hσ, hτ, hbd, hσ_lim, hτ_lim⟩ :=
    exists_monotone_unitCutoff_simpleApprox hφ0 hφψ hψ1
  have hσ0 (n : ℕ) : 0 ≤ (hσ n).toLp (σ n) := (Lp.coeFn_nonneg _).mp
    ((hσ n).coeFn_toLp.mono fun _ hx ↦ by rw [Pi.zero_apply, hx]; exact (hbd n _).1)
  have hσ1 (n : ℕ) : ((hσ n).toLp (σ n) : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ) :=
    (hσ n).coeFn_toLp.mono fun _ hx ↦ by
      rw [Pi.one_apply, hx]; exact (hbd n _).2.1.trans (hbd n _).2.2
  have hτ0 (n : ℕ) : 0 ≤ (hτ n).toLp (τ n) := (Lp.coeFn_nonneg _).mp
    ((hτ n).coeFn_toLp.mono fun _ hx ↦ by
      rw [Pi.zero_apply, hx]; exact (hbd n _).1.trans (hbd n _).2.1)
  have hτ1 (n : ℕ) : ((hτ n).toLp (τ n) : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ) :=
    (hτ n).coeFn_toLp.mono fun _ hx ↦ by rw [Pi.one_apply, hx]; exact (hbd n _).2.2
  have hs_B (n : ℕ) : ∀ᵐ x ∂μ, |((hs n).toLp (s n) : Lp ℝ 2 μ) x| ≤ Mf :=
    (hs n).coeFn_toLp.mono fun x hx ↦ by rw [hx]; exact hs_bd n x
  have hsΦ_mem (n : ℕ) : MemLp ((s n).map Φ) 2 μ := MemLp.of_le_mul (c := 1) (hs n)
    ((s n).map Φ).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      dsimp only [s]; rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, SimpleFunc.map_apply]
      simpa only [hΦ0, sub_zero] using hΦlip _ 0)
  have hs2_mem (n : ℕ) : MemLp (fun x ↦ s n x ^ 2) 2 μ := by
    simpa only [sq] using (hs n).fun_mul (SimpleFunc.memLp_top (s n) μ)
  have hsΦ_eq (n : ℕ) : (hsΦ_mem n).toLp ((s n).map Φ) =
      lipLp Φ hΦ0 hΦlip hΦcont ((hs n).toLp (s n)) := Lp.ext <| by
    filter_upwards [(hsΦ_mem n).coeFn_toLp, lipLp_coeFn Φ hΦ0 hΦlip hΦcont ((hs n).toLp (s n)),
      (hs n).coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3]; rfl
  have hs2_eq (n : ℕ) : (hs2_mem n).toLp (fun x ↦ s n x ^ 2) =
      mulLpOfMemLpTop ((hs n).toLp (s n)) ((hs n).toLp (s n))
        ((SimpleFunc.memLp_top (s n) μ).ae_eq (hs n).coeFn_toLp.symm) := Lp.ext <| by
    filter_upwards [(hs2_mem n).coeFn_toLp, mulLpOfMemLpTop_coeFn _ _ _,
      (hs n).coeFn_toLp] with x h1 h2 h3; rw [h1, h2, h3, sq]
  have hsΦ_lim : Tendsto (fun n ↦ (hsΦ_mem n).toLp ((s n).map Φ)) atTop
      (𝓝 (lipLp Φ hΦ0 hΦlip hΦcont f)) := by
    simp_rw [hsΦ_eq]; rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_lipLp_sub_le Φ hΦ0 hΦlip hΦcont _ f)
      (tendsto_iff_norm_sub_tendsto_zero.mp hs_lim)
  have hs2_lim : Tendsto (fun n ↦ (hs2_mem n).toLp (fun x ↦ s n x ^ 2)) atTop
      (𝓝 (mulLpOfMemLpTop f f hf)) := by
    simp_rw [hs2_eq]; exact tendsto_mulLpOfMemLpTop_joint hs_lim hs_lim hf
      (fun n ↦ (SimpleFunc.memLp_top (s n) μ).ae_eq (hs n).coeFn_toLp.symm) hf hMf hMf hfM hs_B
  have hs2_B : ∀ᵐ x ∂μ, |(mulLpOfMemLpTop f f hf : Lp ℝ 2 μ) x| ≤ Mf ^ 2 :=
    ((mulLpOfMemLpTop_coeFn f f hf).and hfM).mono fun x ⟨h1, h2⟩ ↦ by
      rw [h1, abs_mul]; nlinarith [abs_nonneg (f x)]
  have hfφ_lim := tendsto_mulLpOfMemLpTop_joint hs_lim hσ_lim hf
    (fun n ↦ memLp_top_of_nonneg_le_one (hσ0 n) (hσ1 n)) hφ_top hMf zero_le_one hfM
    fun n ↦ (hσ n).coeFn_toLp.mono fun x hx ↦ by
      rw [hx, abs_of_nonneg (hbd n x).1]; exact (hbd n x).2.1.trans (hbd n x).2.2
  have hcontQ (A : DirichletForm μ) : Continuous fun u : Lp ℝ 2 μ ↦ A.approxForm hβ u u := by
    simp only [approxForm_apply]
    exact continuous_const.mul ((continuous_id.sub (β • A.resolvent hβ).continuous).inner
      continuous_id)
  have hfΦ_B : ∀ᵐ x ∂μ, |(lipLp Φ hΦ0 hΦlip hΦcont f : Lp ℝ 2 μ) x| ≤ Mf :=
    ((lipLp_coeFn Φ hΦ0 hΦlip hΦcont f).and hfM).mono fun x ⟨hx, hfx⟩ ↦ by
      rw [hx]; exact (by simpa only [hΦ0, sub_zero] using hΦlip (f x) 0 :
        |Φ (f x)| ≤ |f x|).trans hfx
  have hfΦ_top : MemLp ((lipLp Φ hΦ0 hΦlip hΦcont f : Lp ℝ 2 μ) : X → ℝ) ⊤ μ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable _) Mf
      (hfΦ_B.mono fun _ hx ↦ by rwa [Real.norm_eq_abs])
  have hcA := tendsto_approxPartRaw_joint Q hβ hs_lim hσ_lim hf hMf hfM hσ0 hσ1 hφ0 hφ1
  have hcAΦ := tendsto_approxPartRaw_joint Q hβ hsΦ_lim hσ_lim hfΦ_top hMf hfΦ_B hσ0 hσ1 hφ0 hφ1
  have hcAψ := tendsto_approxPartRaw_joint Q hβ hs_lim hτ_lim hf hMf hfM hτ0 hτ1 hψ0 hψ1
  have hcAs2 := tendsto_approxPartRaw_joint Q hβ hs2_lim hσ_lim (memLp_top_mul_of_memLp_top hf hf)
    (sq_nonneg Mf) hs2_B hσ0 hσ1 hφ0 hφ1
  have hcQ := (hcontQ Q).continuousAt.tendsto.comp hfφ_lim
  have hcQφ := (hcontQ Q).continuousAt.tendsto.comp hσ_lim
  have hcQ' := (hcontQ Q').continuousAt.tendsto.comp hs_lim
  have hn (n : ℕ) := simpleQuad_kernel Q Q' hdom hβ (s n) (σ n) (τ n) (hs n) (hσ n) (hτ n)
    (hσ0 n) (hσ1 n) (hτ0 n) (hτ1 n) (fun x ↦ ⟨(hbd n x).1, (hbd n x).2.1.trans (hbd n x).2.2⟩)
    (fun x ↦ ⟨(hbd n x).1.trans (hbd n x).2.1, (hbd n x).2.2⟩)
    Φ hΦ0 hΦlip (hsΦ_mem n) (hs2_mem n) (hs_bd n)
  refine ⟨ge_of_tendsto hcA (Eventually.of_forall fun n ↦ (hn n).1),
    le_of_tendsto_of_tendsto hcAΦ hcA (Eventually.of_forall fun n ↦ (hn n).2.1),
    le_of_tendsto_of_tendsto hcA hcAψ
      (Eventually.of_forall fun n ↦ (hn n).2.2.1 fun x ↦ (hbd n x).2.1),
    le_of_tendsto_of_tendsto hcA hcQ' (Eventually.of_forall fun n ↦ (hn n).2.2.2.1),
    le_of_tendsto_of_tendsto hcA ((tendsto_const_nhds.mul hcQ).add (tendsto_const_nhds.mul hcQφ))
      (Eventually.of_forall fun n ↦ (hn n).2.2.2.2.1),
    le_of_tendsto_of_tendsto hcQ ((tendsto_const_nhds.mul hcA).add (tendsto_const_nhds.mul hcQφ))
      (Eventually.of_forall fun n ↦ (hn n).2.2.2.2.2.1),
    le_of_tendsto_of_tendsto hcAs2 (tendsto_const_nhds.mul hcA)
      (Eventually.of_forall fun n ↦ (hn n).2.2.2.2.2.2)⟩

private lemma approxPartRaw_symm (Q : DirichletForm μ) (φ : Lp ℝ 2 μ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ)) {β : ℝ} (hβ : 0 < β) (f g : Lp ℝ 2 μ) :
    approxPartRaw Q φ hφ0 hφ1 hβ f g = approxPartRaw Q φ hφ0 hφ1 hβ g f := by
  have hTφ := Q.resolvent_subMarkov hβ hφ0 hφ1
  let Mφ := mulLpCLM φ (memLp_top_of_nonneg_le_one hφ0 hφ1)
  let MTφ := mulLpCLM (β • Q.resolvent hβ φ) (memLp_top_of_nonneg_le_one hTφ.1 hTφ.2)
  have hcontL (y : Lp ℝ 2 μ) : Continuous fun x : Lp ℝ 2 μ ↦ approxPartRaw Q φ hφ0 hφ1 hβ x y :=
    continuous_const.mul ((Mφ.continuous.inner continuous_const).sub
      (continuous_const.mul (((Q.resolvent hβ).continuous.comp Mφ.continuous).inner
        continuous_const)))
  have hcontR (x : Lp ℝ 2 μ) : Continuous fun y : Lp ℝ 2 μ ↦ approxPartRaw Q φ hφ0 hφ1 hβ x y :=
    continuous_const.mul ((continuous_const.inner MTφ.continuous).sub
      (continuous_const.mul (continuous_const.inner Mφ.continuous)))
  have hbdd {a b : Lp ℝ 2 μ} (ha : MemLp (a : X → ℝ) ⊤ μ) (hb : MemLp (b : X → ℝ) ⊤ μ) :
      approxPartRaw Q φ hφ0 hφ1 hβ a b = approxPartRaw Q φ hφ0 hφ1 hβ b a := by
    rw [approxPartRaw_eq_sub_approxForm Q φ hφ0 hφ1 hβ hb,
      approxPartRaw_eq_sub_approxForm Q φ hφ0 hφ1 hβ ha, Q.approxForm_symm hβ,
      mulLpOfMemLpTop_comm hb ha]
  have hleft (b : Lp ℝ 2 μ) (hb : MemLp (b : X → ℝ) ⊤ μ) :
      approxPartRaw Q φ hφ0 hφ1 hβ f b = approxPartRaw Q φ hφ0 hφ1 hβ b f :=
    tendsto_nhds_unique ((hcontL b).continuousAt.tendsto.comp (tendsto_clampLp f))
      (((hcontR b).continuousAt.tendsto.comp (tendsto_clampLp f)).congr fun n ↦
        (hbdd (memLp_top_clampLp (Nat.cast_nonneg n) f) hb).symm)
  exact tendsto_nhds_unique ((hcontR f).continuousAt.tendsto.comp (tendsto_clampLp g))
    (((hcontL f).continuousAt.tendsto.comp (tendsto_clampLp g)).congr fun n ↦
      (hleft _ (memLp_top_clampLp (Nat.cast_nonneg n) g)).symm)

private lemma approxPartRaw_diag_continuous (Q : DirichletForm μ) (φ : Lp ℝ 2 μ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ)) {β : ℝ} (hβ : 0 < β) :
    Continuous fun u : Lp ℝ 2 μ ↦ approxPartRaw Q φ hφ0 hφ1 hβ u u := by
  have hTφ := Q.resolvent_subMarkov hβ hφ0 hφ1
  let Mφ := mulLpCLM φ (memLp_top_of_nonneg_le_one hφ0 hφ1)
  let MTφ := mulLpCLM (β • Q.resolvent hβ φ) (memLp_top_of_nonneg_le_one hTφ.1 hTφ.2)
  exact continuous_const.mul ((Mφ.continuous.inner MTφ.continuous).sub
    (continuous_const.mul (((Q.resolvent hβ).continuous.comp Mφ.continuous).inner Mφ.continuous)))

private lemma approxPartRaw_contraction_le (Q : DirichletForm μ) (φ : Lp ℝ 2 μ) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ᵐ[μ] (1 : X → ℝ)) {β : ℝ} (hβ : 0 < β) (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0)
    (hΦlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|) (hΦcont : Continuous Φ) (f : Lp ℝ 2 μ) :
    approxPartRaw Q φ hφ0 hφ1 hβ (lipLp Φ hΦ0 hΦlip hΦcont f) (lipLp Φ hΦ0 hΦlip hΦcont f) ≤
      approxPartRaw Q φ hφ0 hφ1 hβ f f := by
  have hfΦ_lim : Tendsto (fun n : ℕ ↦ lipLp Φ hΦ0 hΦlip hΦcont (clampLp (n : ℝ)
      (Nat.cast_nonneg n) f)) atTop (𝓝 (lipLp Φ hΦ0 hΦlip hΦcont f)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_lipLp_sub_le Φ hΦ0 hΦlip hΦcont _ f)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_clampLp f))
  exact le_of_tendsto_of_tendsto
    ((approxPartRaw_diag_continuous Q φ hφ0 hφ1 hβ).continuousAt.tendsto.comp hfΦ_lim)
    ((approxPartRaw_diag_continuous Q φ hφ0 hφ1 hβ).continuousAt.tendsto.comp (tendsto_clampLp f))
    (Eventually.of_forall fun n ↦ (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1 hβ
      Φ hΦ0 hΦlip hΦcont (memLp_top_clampLp (Nat.cast_nonneg n) f) (Nat.cast_nonneg n)
      ((clampLp_coeFn (Nat.cast_nonneg n) f).mono fun _ hx ↦ by
        rw [hx]; exact clampReal_abs_le (Nat.cast_nonneg n) _)).2.1)

theorem sq_mem_prePartDomain {Q : DirichletForm μ} {φ : Q.domain}
    {hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)} {hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)}
    {f : Lp ℝ 2 μ} (hf : f ∈ Q.prePartDomain φ hφ0 hφ1) :
    mulLpOfMemLpTop f f (memLp_top_of_mem_prePartDomain hf) ∈ Q.prePartDomain φ hφ0 hφ1 := by
  obtain ⟨hf_top, hfφ_D⟩ := mem_prePartDomain_iff.mp hf
  have hf2_top := memLp_top_mul_of_memLp_top hf_top hf_top
  refine ⟨hf2_top, ?_⟩; rw [Q.mem_domain_iff_bddAbove_approxForm]
  set M := (eLpNorm (f : X → ℝ) ⊤ μ).toReal; have hfM := ae_abs_le_eLpNorm_top hf_top
  have hf2M : ∀ᵐ x ∂μ, |(mulLpOfMemLpTop f f hf_top : X → ℝ) x| ≤ M ^ 2 :=
    ((mulLpOfMemLpTop_coeFn f f hf_top).and hfM).mono fun x ⟨h1, h2⟩ ↦ by
      rw [h1, abs_mul]; nlinarith [abs_nonneg (f x)]
  refine ⟨16 * M ^ 2 * Q.form ⟨_, hfφ_D⟩ ⟨_, hfφ_D⟩ + 20 * M ^ 4 * Q.form φ φ, ?_⟩
  rintro _ ⟨⟨β, hβ⟩, rfl⟩
  have hM := ENNReal.toReal_nonneg (a := eLpNorm (f : X → ℝ) ⊤ μ)
  have b1 := (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1 hβ id rfl
    (fun _ _ ↦ le_rfl) continuous_id hf_top hM hfM).2.2.2.2.1
  have b2 := (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1 hβ id rfl
    (fun _ _ ↦ le_rfl) continuous_id hf2_top (sq_nonneg M) hf2M).2.2.2.2.2.1
  have b3 := (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1 hβ id rfl
    (fun _ _ ↦ le_rfl) continuous_id hf_top hM hfM).2.2.2.2.2.2
  have hq1 := Q.approxForm_le_form hβ ⟨_, hfφ_D⟩; have hq2 := Q.approxForm_le_form hβ φ
  nlinarith [sq_nonneg M]

theorem mul_mem_prePartDomain {Q : DirichletForm μ} {φ : Q.domain}
    {hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)} {hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)}
    {f g : Lp ℝ 2 μ} (hf : f ∈ Q.prePartDomain φ hφ0 hφ1)
    (hg : g ∈ Q.prePartDomain φ hφ0 hφ1) :
    mulLpOfMemLpTop f g (memLp_top_of_mem_prePartDomain hg) ∈ Q.prePartDomain φ hφ0 hφ1 := by
  have h1 := sq_mem_prePartDomain ((Q.prePartDomain φ hφ0 hφ1).add_mem hf hg)
  have h2 := sq_mem_prePartDomain ((Q.prePartDomain φ hφ0 hφ1).sub_mem hf hg)
  have hf_top := memLp_top_of_mem_prePartDomain hf; have hg_top := memLp_top_of_mem_prePartDomain hg
  have hadd_top : MemLp ((f + g : Lp ℝ 2 μ) : X → ℝ) ⊤ μ :=
    (hf_top.add hg_top).ae_eq (Lp.coeFn_add f g).symm
  have hsub_top : MemLp ((f - g : Lp ℝ 2 μ) : X → ℝ) ⊤ μ :=
    (hf_top.sub hg_top).ae_eq (Lp.coeFn_sub f g).symm
  have hpol : mulLpOfMemLpTop f g hg_top =
      (1 / 4 : ℝ) • (mulLpOfMemLpTop (f + g) (f + g) hadd_top -
        mulLpOfMemLpTop (f - g) (f - g) hsub_top) := Lp.ext <| by
    filter_upwards [mulLpOfMemLpTop_coeFn f g hg_top,
      Lp.coeFn_smul (1 / 4 : ℝ) (mulLpOfMemLpTop (f + g) (f + g) hadd_top -
        mulLpOfMemLpTop (f - g) (f - g) hsub_top),
      Lp.coeFn_sub (mulLpOfMemLpTop (f + g) (f + g) hadd_top)
        (mulLpOfMemLpTop (f - g) (f - g) hsub_top),
      mulLpOfMemLpTop_coeFn (f + g) (f + g) hadd_top,
      mulLpOfMemLpTop_coeFn (f - g) (f - g) hsub_top, Lp.coeFn_add f g, Lp.coeFn_sub f g]
      with x h1' h2' h3' h4' h5' h6' h7'
    rw [h1', h2', Pi.smul_apply, smul_eq_mul, h3', Pi.sub_apply, h4', h5', h6', Pi.add_apply,
      h7', Pi.sub_apply]; ring
  rw [hpol]
  exact (Q.prePartDomain φ hφ0 hφ1).smul_mem _ ((Q.prePartDomain φ hφ0 hφ1).sub_mem h1 h2)

/-- The localized pre-form on `Q.prePartDomain φ hφ0 hφ1`, given by
`Q(φ f, φ g) - Q(φ f g, φ)`. -/
def prePartForm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) :
    Q.prePartDomain φ hφ0 hφ1 →ₗ[ℝ] Q.prePartDomain φ hφ0 hφ1 →ₗ[ℝ] ℝ :=
  have hφ_top := memLp_top_of_nonneg_le_one hφ0 hφ1
  let a (u : Q.prePartDomain φ hφ0 hφ1) : Q.domain :=
    ⟨mulLpOfMemLpTop u.1 φ.1 hφ_top, (mem_prePartDomain_iff.mp u.2).2⟩
  let b (u v : Q.prePartDomain φ hφ0 hφ1) : Q.domain :=
    ⟨mulLpOfMemLpTop (mulLpOfMemLpTop u.1 v.1 (memLp_top_of_mem_prePartDomain v.2)) φ.1 hφ_top,
      (mem_prePartDomain_iff.mp (mul_mem_prePartDomain u.2 v.2)).2⟩
  LinearMap.mk₂ ℝ (fun f g ↦ Q.form (a f) (a g) - Q.form (b f g) φ)
    (fun f₁ f₂ g ↦ by
      have ha : a (f₁ + f₂) = a f₁ + a f₂ := Subtype.ext (mulLpOfMemLpTop_add_left _ _ _ hφ_top)
      have hb : b (f₁ + f₂) g = b f₁ g + b f₂ g := Subtype.ext <|
        (congrArg (mulLpOfMemLpTop · φ.1 hφ_top) (mulLpOfMemLpTop_add_left f₁.1 f₂.1 g.1 _)).trans
          (mulLpOfMemLpTop_add_left _ _ _ hφ_top)
      rw [ha, hb, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]; ring)
    (fun c f g ↦ by
      have ha : a (c • f) = c • a f := Subtype.ext (mulLpOfMemLpTop_smul_left _ _ _ hφ_top)
      have hb : b (c • f) g = c • b f g := Subtype.ext <|
        (congrArg (mulLpOfMemLpTop · φ.1 hφ_top) (mulLpOfMemLpTop_smul_left c f.1 g.1 _)).trans
          (mulLpOfMemLpTop_smul_left _ _ _ hφ_top)
      rw [ha, hb, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        smul_eq_mul]; ring)
    (fun f g₁ g₂ ↦ by
      have ha : a (g₁ + g₂) = a g₁ + a g₂ := Subtype.ext (mulLpOfMemLpTop_add_left _ _ _ hφ_top)
      have hb : b f (g₁ + g₂) = b f g₁ + b f g₂ := Subtype.ext <|
        (congrArg (mulLpOfMemLpTop · φ.1 hφ_top) (mulLpOfMemLpTop_add_right f.1 g₁.1 g₂.1
          (memLp_top_of_mem_prePartDomain f.2) _ _ _)).trans (mulLpOfMemLpTop_add_left _ _ _ hφ_top)
      rw [ha, hb, map_add, map_add, LinearMap.add_apply]; ring)
    (fun c f g ↦ by
      have ha : a (c • g) = c • a g := Subtype.ext (mulLpOfMemLpTop_smul_left _ _ _ hφ_top)
      have hb : b f (c • g) = c • b f g := Subtype.ext <|
        (congrArg (mulLpOfMemLpTop · φ.1 hφ_top) (mulLpOfMemLpTop_smul_right c f.1 g.1
          (memLp_top_of_mem_prePartDomain f.2) _ _)).trans (mulLpOfMemLpTop_smul_left _ _ _ hφ_top)
      rw [ha, hb, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring)

lemma prePartForm_def (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f g : Q.prePartDomain φ hφ0 hφ1) :
    Q.prePartForm φ hφ0 hφ1 f g =
      Q.form ⟨mulLpOfMemLpTop f.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
          (mem_prePartDomain_iff.mp f.2).2⟩
        ⟨mulLpOfMemLpTop g.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
          (mem_prePartDomain_iff.mp g.2).2⟩ -
      Q.form ⟨mulLpOfMemLpTop (mulLpOfMemLpTop f.1 g.1 (memLp_top_of_mem_prePartDomain g.2))
          φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
          (mem_prePartDomain_iff.mp (mul_mem_prePartDomain f.2 g.2)).2⟩ φ := by
  dsimp only [prePartForm]; rfl

@[simp, grind =]
lemma prePartForm_apply (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f g : Q.prePartDomain φ hφ0 hφ1) :
    Q.prePartForm φ hφ0 hφ1 f g =
      Q.form ⟨mulLpOfMemLpTop f.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
          (mem_prePartDomain_iff.mp f.2).2⟩
        ⟨mulLpOfMemLpTop g.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
          (mem_prePartDomain_iff.mp g.2).2⟩ -
      Q.form ⟨mulLpOfMemLpTop (mulLpOfMemLpTop f.1 g.1 (memLp_top_of_mem_prePartDomain g.2))
          φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
          (mem_prePartDomain_iff.mp (mul_mem_prePartDomain f.2 g.2)).2⟩ φ :=
  prePartForm_def Q φ hφ0 hφ1 f g

theorem prePartForm_symm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f g : Q.prePartDomain φ hφ0 hφ1) :
    Q.prePartForm φ hφ0 hφ1 f g = Q.prePartForm φ hφ0 hφ1 g f := by
  have hsub :
      (⟨mulLpOfMemLpTop (mulLpOfMemLpTop f.1 g.1 (memLp_top_of_mem_prePartDomain g.2)) φ.1
          (memLp_top_of_nonneg_le_one hφ0 hφ1),
        (mem_prePartDomain_iff.mp (mul_mem_prePartDomain f.2 g.2)).2⟩ : Q.domain) =
      ⟨mulLpOfMemLpTop (mulLpOfMemLpTop g.1 f.1 (memLp_top_of_mem_prePartDomain f.2)) φ.1
          (memLp_top_of_nonneg_le_one hφ0 hφ1),
        (mem_prePartDomain_iff.mp (mul_mem_prePartDomain g.2 f.2)).2⟩ :=
    Subtype.ext (congrArg (mulLpOfMemLpTop · φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1))
      (mulLpOfMemLpTop_comm (memLp_top_of_mem_prePartDomain g.2)
        (memLp_top_of_mem_prePartDomain f.2)).symm)
  simp only [prePartForm_apply, Q.symm, hsub]

/-- The resolvent-approximating localized bilinear form `B_{β, φ}(f, g)` for `β > 0`. -/
def approxPartForm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ →ₗ[ℝ] ℝ :=
  approxPartRaw Q φ.1 hφ0 hφ1 hβ

lemma approxPartForm_def (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) (f g : Lp ℝ 2 μ) :
    Q.approxPartForm φ hφ0 hφ1 hβ f g =
      β * (inner ℝ (mulLpOfMemLpTop f φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1))
          (mulLpOfMemLpTop g (β • Q.resolvent hβ φ.1)
            (memLp_top_of_nonneg_le_one (Q.resolvent_subMarkov hβ hφ0 hφ1).1
              (Q.resolvent_subMarkov hβ hφ0 hφ1).2)) -
        β * inner ℝ (Q.resolvent hβ (mulLpOfMemLpTop f φ.1
            (memLp_top_of_nonneg_le_one hφ0 hφ1)))
          (mulLpOfMemLpTop g φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1))) := by
  unfold approxPartForm; exact approxPartRaw_apply Q φ.1 hφ0 hφ1 hβ f g

@[simp, grind =]
lemma approxPartForm_apply (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) (f g : Lp ℝ 2 μ) :
    Q.approxPartForm φ hφ0 hφ1 hβ f g =
      β * (inner ℝ (mulLpOfMemLpTop f φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1))
          (mulLpOfMemLpTop g (β • Q.resolvent hβ φ.1)
            (memLp_top_of_nonneg_le_one (Q.resolvent_subMarkov hβ hφ0 hφ1).1
              (Q.resolvent_subMarkov hβ hφ0 hφ1).2)) -
        β * inner ℝ (Q.resolvent hβ (mulLpOfMemLpTop f φ.1
            (memLp_top_of_nonneg_le_one hφ0 hφ1)))
          (mulLpOfMemLpTop g φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1))) :=
  approxPartForm_def Q φ hφ0 hφ1 hβ f g

theorem approxPartForm_symm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) (f g : Lp ℝ 2 μ) :
    Q.approxPartForm φ hφ0 hφ1 hβ f g = Q.approxPartForm φ hφ0 hφ1 hβ g f :=
  approxPartRaw_symm Q φ.1 hφ0 hφ1 hβ f g

theorem approxPartForm_nonneg (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) : 0 ≤ Q.approxPartForm φ hφ0 hφ1 hβ f f :=
  ge_of_tendsto ((approxPartRaw_diag_continuous Q φ.1 hφ0 hφ1 hβ).continuousAt.tendsto.comp
      (tendsto_clampLp f))
    (Eventually.of_forall fun n ↦ (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1
      hβ id rfl (fun _ _ ↦ le_rfl) continuous_id (memLp_top_clampLp (Nat.cast_nonneg n) f)
      (Nat.cast_nonneg n) ((clampLp_coeFn (Nat.cast_nonneg n) f).mono fun _ hx ↦ by
        rw [hx]; exact clampReal_abs_le (Nat.cast_nonneg n) _)).1)

theorem approxPartForm_mono_cutoff (Q : DirichletForm μ) {φ ψ : Q.domain}
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφψ : (φ : Lp ℝ 2 μ) ≤ (ψ : Lp ℝ 2 μ))
    (hψ1 : (ψ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)) {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    Q.approxPartForm φ hφ0 ((Lp.coeFn_le φ.1 ψ.1).mpr hφψ |>.trans hψ1) hβ f f ≤
      Q.approxPartForm ψ (hφ0.trans hφψ) hψ1 hβ f f :=
  le_of_tendsto_of_tendsto
    ((approxPartRaw_diag_continuous Q φ.1 hφ0 _ hβ).continuousAt.tendsto.comp (tendsto_clampLp f))
    ((approxPartRaw_diag_continuous Q ψ.1 (hφ0.trans hφψ) hψ1 hβ).continuousAt.tendsto.comp
      (tendsto_clampLp f))
    (Eventually.of_forall fun n ↦ (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 hφψ hψ1 hβ
      id rfl (fun _ _ ↦ le_rfl) continuous_id (memLp_top_clampLp (Nat.cast_nonneg n) f)
      (Nat.cast_nonneg n) ((clampLp_coeFn (Nat.cast_nonneg n) f).mono fun _ hx ↦ by
        rw [hx]; exact clampReal_abs_le (Nat.cast_nonneg n) _)).2.2.1)

theorem approxPartForm_le_approxForm_of_dominates {Q Q' : DirichletForm μ}
    (hdom : Q.Dominates Q') (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    Q.approxPartForm φ hφ0 hφ1 hβ f f ≤ Q'.approxForm hβ f f := by
  have hcontQ' : Continuous fun u : Lp ℝ 2 μ ↦ Q'.approxForm hβ u u := by
    simp only [approxForm_apply]
    exact continuous_const.mul ((continuous_id.sub (β • Q'.resolvent hβ).continuous).inner
      continuous_id)
  exact le_of_tendsto_of_tendsto
    ((approxPartRaw_diag_continuous Q φ.1 hφ0 hφ1 hβ).continuousAt.tendsto.comp (tendsto_clampLp f))
    (hcontQ'.continuousAt.tendsto.comp (tendsto_clampLp f))
    (Eventually.of_forall fun n ↦ (approxPartRaw_bounded_props hdom hφ0 le_rfl hφ1 hβ
      id rfl (fun _ _ ↦ le_rfl) continuous_id (memLp_top_clampLp (Nat.cast_nonneg n) f)
      (Nat.cast_nonneg n) ((clampLp_coeFn (Nat.cast_nonneg n) f).mono fun _ hx ↦ by
        rw [hx]; exact clampReal_abs_le (Nat.cast_nonneg n) _)).2.2.2.1)

theorem approxPartForm_unitCutoff_le (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    {β : ℝ} (hβ : 0 < β) (f : Lp ℝ 2 μ) :
    Q.approxPartForm φ hφ0 hφ1 hβ (unitCutoffLp f) (unitCutoffLp f) ≤
      Q.approxPartForm φ hφ0 hφ1 hβ f f := by
  have heq : unitCutoffLp f =
      lipLp unitCutoff unitCutoff_zero abs_unitCutoff_sub_le continuous_unitCutoff f :=
    Lp.ext ((unitCutoffLp_coeFn f).trans (lipLp_coeFn _ _ _ _ f).symm)
  rw [heq]; exact approxPartRaw_contraction_le Q φ.1 hφ0 hφ1 hβ unitCutoff unitCutoff_zero
    abs_unitCutoff_sub_le continuous_unitCutoff f

theorem tendsto_approxPartForm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f g : Q.prePartDomain φ hφ0 hφ1) :
    Tendsto (fun t : {β : ℝ // 0 < β} ↦ Q.approxPartForm φ hφ0 hφ1 t.2 f.1 g.1) atTop
      (𝓝 (Q.prePartForm φ hφ0 hφ1 f g)) := by
  have heq (t : {β : ℝ // 0 < β}) : Q.approxPartForm φ hφ0 hφ1 t.2 f.1 g.1 =
      Q.approxForm t.2 (mulLpOfMemLpTop f.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1))
          (mulLpOfMemLpTop g.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1)) -
        Q.approxForm t.2 (mulLpOfMemLpTop (mulLpOfMemLpTop f.1 g.1
            (memLp_top_of_mem_prePartDomain g.2)) φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1)) φ.1 :=
    approxPartRaw_eq_sub_approxForm Q φ.1 hφ0 hφ1 t.2 (memLp_top_of_mem_prePartDomain g.2)
  simp_rw [heq, prePartForm_apply]
  exact (Q.tendsto_approxForm ⟨_, (mem_prePartDomain_iff.mp f.2).2⟩
      ⟨_, (mem_prePartDomain_iff.mp g.2).2⟩).sub
    (Q.tendsto_approxForm ⟨_, (mem_prePartDomain_iff.mp
      (mul_mem_prePartDomain f.2 g.2)).2⟩ φ)

theorem mem_prePartDomain_iff_bddAbove_approxPartForm {Q : DirichletForm μ} {φ : Q.domain}
    {hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)} {hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ)} {f : Lp ℝ 2 μ} :
    f ∈ Q.prePartDomain φ hφ0 hφ1 ↔ MemLp (f : X → ℝ) ⊤ μ ∧
      BddAbove (Set.range fun t : {β : ℝ // 0 < β} ↦ Q.approxPartForm φ hφ0 hφ1 t.2 f f) := by
  constructor
  · intro hf; refine ⟨memLp_top_of_mem_prePartDomain hf, ?_⟩
    set M := (eLpNorm (f : X → ℝ) ⊤ μ).toReal
    have hfM := ae_abs_le_eLpNorm_top (memLp_top_of_mem_prePartDomain hf)
    refine ⟨2 * Q.form ⟨_, (mem_prePartDomain_iff.mp hf).2⟩ ⟨_, (mem_prePartDomain_iff.mp hf).2⟩ +
      2 * M ^ 2 * Q.form φ φ, ?_⟩
    rintro _ ⟨⟨β, hβ⟩, rfl⟩
    have b1 := (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1 hβ id rfl
      (fun _ _ ↦ le_rfl) continuous_id (memLp_top_of_mem_prePartDomain hf)
      ENNReal.toReal_nonneg hfM).2.2.2.2.1
    have hq1 := Q.approxForm_le_form hβ ⟨_, (mem_prePartDomain_iff.mp hf).2⟩
    have hq2 := Q.approxForm_le_form hβ φ
    change approxPartRaw Q φ.1 hφ0 hφ1 hβ f f ≤ _; nlinarith [sq_nonneg M]
  · rintro ⟨hf_top, ⟨C, hC⟩⟩; refine ⟨hf_top, ?_⟩
    rw [Q.mem_domain_iff_bddAbove_approxForm]
    set M := (eLpNorm (f : X → ℝ) ⊤ μ).toReal; have hfM := ae_abs_le_eLpNorm_top hf_top
    refine ⟨2 * C + 4 * M ^ 2 * Q.form φ φ, ?_⟩
    rintro _ ⟨⟨β, hβ⟩, rfl⟩
    have b2 := (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1 hβ id rfl
      (fun _ _ ↦ le_rfl) continuous_id hf_top ENNReal.toReal_nonneg hfM).2.2.2.2.2.1
    have hleC : approxPartRaw Q φ.1 hφ0 hφ1 hβ f f ≤ C := hC ⟨⟨β, hβ⟩, rfl⟩
    have hq2 := Q.approxForm_le_form hβ φ; nlinarith [sq_nonneg M]

theorem prePartForm_nonneg (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f : Q.prePartDomain φ hφ0 hφ1) : 0 ≤ Q.prePartForm φ hφ0 hφ1 f f :=
  ge_of_tendsto (Q.tendsto_approxPartForm φ hφ0 hφ1 f f)
    (Eventually.of_forall fun t ↦ Q.approxPartForm_nonneg φ hφ0 hφ1 t.2 f.1)

/-- Normal contraction inequality for `Q.prePartForm`:
`Q.prePartForm φ (Φ ∘ f) ≤ Q.prePartForm φ f`. -/
theorem prePartForm_contraction_le (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f : Q.prePartDomain φ hφ0 hφ1) (Φ : ℝ → ℝ) (hΦ0 : Φ 0 = 0)
    (hΦlip : ∀ x y : ℝ, |Φ x - Φ y| ≤ |x - y|) (hΦcont : Continuous Φ)
    (hfΦ_top : MemLp ((lipLp Φ hΦ0 hΦlip hΦcont f.1 : Lp ℝ 2 μ) : X → ℝ) ⊤ μ) :
    ∃ hmem : lipLp Φ hΦ0 hΦlip hΦcont f.1 ∈ Q.prePartDomain φ hφ0 hφ1,
      Q.prePartForm φ hφ0 hφ1 ⟨_, hmem⟩ ⟨_, hmem⟩ ≤ Q.prePartForm φ hφ0 hφ1 f f := by
  let fΦ := lipLp Φ hΦ0 hΦlip hΦcont f.1
  have hle (t : {β : ℝ // 0 < β}) :
      Q.approxPartForm φ hφ0 hφ1 t.2 fΦ fΦ ≤ Q.approxPartForm φ hφ0 hφ1 t.2 f.1 f.1 :=
    approxPartRaw_contraction_le Q φ.1 hφ0 hφ1 t.2 Φ hΦ0 hΦlip hΦcont f.1
  obtain ⟨C, hC⟩ := ((Q.mem_prePartDomain_iff_bddAbove_approxPartForm).mp f.2).2
  have hfΦ_mem : fΦ ∈ Q.prePartDomain φ hφ0 hφ1 := by
    rw [Q.mem_prePartDomain_iff_bddAbove_approxPartForm]
    exact ⟨hfΦ_top, ⟨C, by rintro _ ⟨t, rfl⟩; exact (hle t).trans (hC ⟨t, rfl⟩)⟩⟩
  refine ⟨hfΦ_mem, le_of_tendsto_of_tendsto (Q.tendsto_approxPartForm φ hφ0 hφ1 ⟨fΦ, hfΦ_mem⟩
    ⟨fΦ, hfΦ_mem⟩) (Q.tendsto_approxPartForm φ hφ0 hφ1 f f) (Eventually.of_forall hle)⟩

/-- Quadratic bound on `f ^ 2` for `Q.prePartForm`. -/
theorem prePartForm_sq_le (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f : Q.prePartDomain φ hφ0 hφ1) {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hfM : ∀ᵐ x ∂μ, |(f.1 : X → ℝ) x| ≤ Mf) :
    Q.prePartForm φ hφ0 hφ1 ⟨_, sq_mem_prePartDomain f.2⟩ ⟨_, sq_mem_prePartDomain f.2⟩ ≤
      4 * Mf ^ 2 * Q.prePartForm φ hφ0 hφ1 f f :=
  le_of_tendsto_of_tendsto
    (Q.tendsto_approxPartForm φ hφ0 hφ1 ⟨_, sq_mem_prePartDomain f.2⟩
      ⟨_, sq_mem_prePartDomain f.2⟩)
    (tendsto_const_nhds.mul (Q.tendsto_approxPartForm φ hφ0 hφ1 f f))
    (Eventually.of_forall fun t ↦ (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1
      t.2 id rfl (fun _ _ ↦ le_rfl) continuous_id (memLp_top_of_mem_prePartDomain f.2)
      hMf hfM).2.2.2.2.2.2)

/-- Upper bound for `Q.form (φ f) (φ f)` in terms of `Q.prePartForm φ f f` and `Q.form φ φ`. -/
theorem form_mul_le_prePartForm (Q : DirichletForm μ) (φ : Q.domain)
    (hφ0 : 0 ≤ (φ : Lp ℝ 2 μ)) (hφ1 : (φ : Lp ℝ 2 μ) ≤ᵐ[μ] (1 : X → ℝ))
    (f : Q.prePartDomain φ hφ0 hφ1) {Mf : ℝ} (hMf : 0 ≤ Mf)
    (hfM : ∀ᵐ x ∂μ, |(f.1 : X → ℝ) x| ≤ Mf) :
    Q.form ⟨mulLpOfMemLpTop f.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
        (mem_prePartDomain_iff.mp f.2).2⟩
      ⟨mulLpOfMemLpTop f.1 φ.1 (memLp_top_of_nonneg_le_one hφ0 hφ1),
        (mem_prePartDomain_iff.mp f.2).2⟩ ≤
      2 * Q.prePartForm φ hφ0 hφ1 f f + 4 * Mf ^ 2 * Q.form φ φ :=
  le_of_tendsto_of_tendsto
    (Q.tendsto_approxForm ⟨_, (mem_prePartDomain_iff.mp f.2).2⟩
      ⟨_, (mem_prePartDomain_iff.mp f.2).2⟩)
    ((tendsto_const_nhds.mul (Q.tendsto_approxPartForm φ hφ0 hφ1 f f)).add
      (tendsto_const_nhds.mul (Q.tendsto_approxForm φ φ)))
    (Eventually.of_forall fun t ↦ (approxPartRaw_bounded_props (Dominates.refl Q) hφ0 le_rfl hφ1
      t.2 id rfl (fun _ _ ↦ le_rfl) continuous_id (memLp_top_of_mem_prePartDomain f.2)
      hMf hfM).2.2.2.2.2.1)

end PrePartAndApprox

end DirichletForm

end Analysis
