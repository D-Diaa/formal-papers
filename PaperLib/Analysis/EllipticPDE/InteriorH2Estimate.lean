/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.FiniteOrderLeibniz
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.PDE.Regularity.Interior

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.Caccioppoli.Basic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Ellipticity.Extension
import TauCeti.Analysis.PDE.Regularity.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Quantitative Interior Caccioppoli and `H²` Regularity Estimates

Establishes quantitative interior regularity estimates with constants independent of the forcing
and solution for second-order divergence-form elliptic equations
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` with lower-order drift `b ∈ L^∞` and mass `c ∈ L^∞`:

* Quantitative Caccioppoli inequality on compactly contained subdomains `W Subset Ω`.
* Quantitative interior `H²` regularity for uniformly elliptic, locally Lipschitz principal
  coefficients `a` and `L^∞` lower-order terms `b, c`.
* Quantitative interior `H²` regularity for `C¹` principal coefficients `a` requiring only an a.e.
  lower ellipticity bound `θ ‖ξ‖² ≤ ξᵀ a(x) ξ` (with no global upper bound on `a`).

## Main declarations

* `EllipticPDE.energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral`: restriction of a
  test-function weak equation to an open subdomain `W ≤ Ω`.
* `EllipticPDE.exists_caccioppoli_lowerOrder_bound`: quantitative Caccioppoli bound with `L^∞`
  drift and mass terms.
* `EllipticPDE.interior_h2_estimate_of_locallyLipschitzOn`: quantitative interior `H²` estimate
  for uniformly elliptic locally Lipschitz `a` and `L^∞` `b, c`.
* `EllipticPDE.interior_h2_estimate_of_contDiffOn`: quantitative interior `H²` estimate for `C¹`
  `a` with a.e. lower ellipticity and `L^∞` `b, c`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace EllipticPDE

open TauCeti TauCeti.PDE

section Helpers

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **Restriction of a test-function weak equation to an open subdomain.** If `u ∈ H¹(Ω)` solves
`a(u, φ) = ∫_Ω f φ` for every test function `φ ∈ C_c^∞(Ω)`, then on any open `W ≤ Ω`, its
restriction `u|_W` solves `a(u|_W, φ) = ∫_W f φ` for every `φ ∈ C_c^∞(W)`. -/
theorem energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c f : EuclideanSpace ℝ ι → ℝ} {W : Opens (EuclideanSpace ℝ ι)} (hW : W ≤ Omega)
    {u : W1p mu Omega 2}
    (hu : ∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
      ∫ x in Omega, f x * φ x ∂mu)
    (φ : 𝓓(W, ℝ)) :
    energyFormH1 a b c (W1p.restrictL hW u) (W1p.ofTestFunctionₗ mu W 2 φ) =
      ∫ x in W, f x * φ x ∂mu := by
  have hext : ((W1p0.extendByZeroL hW
      (⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ : W1p0 mu W 2) : W1p0 mu Omega 2) :
      W1p mu Omega 2) = W1p.ofTestFunctionₗ mu Omega 2 (TestFunction.monoCLM ℝ φ) := by
    apply Subtype.ext
    rw [W1p0.coe_extendByZeroL]
    exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ hW φ
  have hφ := energyFormH1_restrictL a b c hW u ⟨_, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  rw [hext, hu] at hφ
  rw [hφ]
  have hcoe : ((TestFunction.monoCLM ℝ φ : 𝓓(Omega, ℝ)) : EuclideanSpace ℝ ι → ℝ) = φ := by
    ext x; simp [TestFunction.monoCLM_apply, hW]
  have hsupp : ∀ x ∉ (W : Set (EuclideanSpace ℝ ι)), f x * φ x = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), mul_zero]
  rw [hcoe, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hsupp x fun h ↦ hx (hW h),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]

private theorem exists_ae_norm_le_of_memLp_top {X F : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] {f : X → F} (hf : MemLp f ⊤ ν) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ x ∂ν, ‖f x‖ ≤ M := by
  refine ⟨(eLpNormEssSup f ν).toReal, ENNReal.toReal_nonneg, ?_⟩
  have hne : eLpNormEssSup f ν ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]; exact hf.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := ν)] with x hx
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hne hx

private theorem aestronglyMeasurable_matrix_of_continuousOn
    {X κ : Type*} [Finite κ] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} {s : Set X} (hs : MeasurableSet s) {a : X → Matrix κ κ ℝ}
    (ha : ContinuousOn a s) :
    AEStronglyMeasurable a (ν.restrict s) :=
  ContinuousOn.aestronglyMeasurable (β := κ → κ → ℝ) ha hs

omit [mu.IsAddHaarMeasure] in
private theorem memLp_energyIntegrand_of_uniformlyEllipticOn [DecidableEq ι]
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega)) :
    MemLp (fun x ↦ energyIntegrand (a x) (b x) (c x)) ⊤ (mu.restrict Omega) := by
  obtain ⟨β, -, hβ⟩ := exists_ae_norm_le_of_memLp_top hb
  obtain ⟨γ, -, hγ⟩ := exists_ae_norm_le_of_memLp_top hc
  refine memLp_top_of_bound (aestronglyMeasurable_energyIntegrand ha_meas
    hb.aestronglyMeasurable hc.aestronglyMeasurable) (Lam + β + γ) ?_
  filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hβ, hγ] with x hx hbx hcx
  exact opNorm_energyIntegrand_le_of_bounds ha.upper_nonneg (ha.upper_bound hx) hbx hcx

private theorem norm_lp_le_three_of_ae_le {X E E₁ E₂ E₃ : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    (F : Lp E 2 ν) {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (g₁ : Lp E₁ 2 ν) (g₂ : Lp E₂ 2 ν) (g₃ : Lp E₃ 2 ν)
    (hle : ∀ᵐ x ∂ν, ‖F x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖ + c₃ * ‖g₃ x‖) :
    ‖F‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ + c₃ * ‖g₃‖ := by
  have h1 : eLpNorm (fun x ↦ c₁ * ‖g₁ x‖) 2 ν = ENNReal.ofReal c₁ * eLpNorm g₁ 2 ν := by
    rw [show (fun x ↦ c₁ * ‖g₁ x‖) = c₁ • (fun x ↦ ‖g₁ x‖) from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal hc₁, eLpNorm_norm]
    exact Lp.aestronglyMeasurable g₁
  have h2 : eLpNorm (fun x ↦ c₂ * ‖g₂ x‖) 2 ν = ENNReal.ofReal c₂ * eLpNorm g₂ 2 ν := by
    rw [show (fun x ↦ c₂ * ‖g₂ x‖) = c₂ • (fun x ↦ ‖g₂ x‖) from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal hc₂, eLpNorm_norm]
    exact Lp.aestronglyMeasurable g₂
  have h3 : eLpNorm (fun x ↦ c₃ * ‖g₃ x‖) 2 ν = ENNReal.ofReal c₃ * eLpNorm g₃ 2 ν := by
    rw [show (fun x ↦ c₃ * ‖g₃ x‖) = c₃ • (fun x ↦ ‖g₃ x‖) from rfl, eLpNorm_const_smul,
      Real.eNorm_eq_ofReal hc₃, eLpNorm_norm]
    exact Lp.aestronglyMeasurable g₃
  have hel : eLpNorm F 2 ν ≤ ENNReal.ofReal c₁ * eLpNorm g₁ 2 ν +
      ENNReal.ofReal c₂ * eLpNorm g₂ 2 ν + ENNReal.ofReal c₃ * eLpNorm g₃ 2 ν := by
    calc eLpNorm F 2 ν
        ≤ eLpNorm ((fun x ↦ c₁ * ‖g₁ x‖) + (fun x ↦ c₂ * ‖g₂ x‖) + (fun x ↦ c₃ * ‖g₃ x‖)) 2 ν :=
          eLpNorm_mono_ae_real (Lp.aestronglyMeasurable F) hle
      _ ≤ eLpNorm ((fun x ↦ c₁ * ‖g₁ x‖) + (fun x ↦ c₂ * ‖g₂ x‖)) 2 ν +
            eLpNorm (fun x ↦ c₃ * ‖g₃ x‖) 2 ν := eLpNorm_add_le one_le_two
      _ ≤ eLpNorm (fun x ↦ c₁ * ‖g₁ x‖) 2 ν + eLpNorm (fun x ↦ c₂ * ‖g₂ x‖) 2 ν +
            eLpNorm (fun x ↦ c₃ * ‖g₃ x‖) 2 ν :=
          add_le_add_left (eLpNorm_add_le one_le_two) _
      _ = _ := by rw [h1, h2, h3]
  have hne1 : ENNReal.ofReal c₁ * eLpNorm g₁ 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g₁)
  have hne2 : ENNReal.ofReal c₂ * eLpNorm g₂ 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g₂)
  have hne3 : ENNReal.ofReal c₃ * eLpNorm g₃ 2 ν ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g₃)
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, Lp.norm_def]
  calc (eLpNorm F 2 ν).toReal
      ≤ (ENNReal.ofReal c₁ * eLpNorm g₁ 2 ν + ENNReal.ofReal c₂ * eLpNorm g₂ 2 ν +
          ENNReal.ofReal c₃ * eLpNorm g₃ 2 ν).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hne1, hne2⟩, hne3⟩) hel
    _ = c₁ * (eLpNorm g₁ 2 ν).toReal + c₂ * (eLpNorm g₂ 2 ν).toReal +
          c₃ * (eLpNorm g₃ 2 ν).toReal := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hne1, hne2⟩) hne3,
          ENNReal.toReal_add hne1 hne2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hc₁, ENNReal.toReal_ofReal hc₂, ENNReal.toReal_ofReal hc₃]

private theorem norm_lp_top_le_three_of_indicator_ae_le {X E E₁ E₂ E₃ : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {W : Opens X} (F : Lp E 2 (ν.restrict ((⊤ : Opens X) : Set X)))
    {H : X → E} (hF : ∀ᵐ x ∂ν, F x = (W : Set X).indicator H x)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (g₁ : Lp E₁ 2 (ν.restrict W)) (g₂ : Lp E₂ 2 (ν.restrict W)) (g₃ : Lp E₃ 2 (ν.restrict W))
    (hle : ∀ᵐ x ∂ν.restrict W, ‖H x‖ ≤ c₁ * ‖g₁ x‖ + c₂ * ‖g₂ x‖ + c₃ * ‖g₃ x‖) :
    ‖F‖ ≤ c₁ * ‖g₁‖ + c₂ * ‖g₂‖ + c₃ * ‖g₃‖ := by
  have hFW : MemLp F 2 (ν.restrict W) := (Lp.memLp F).mono_measure <| by
    rw [Opens.coe_top, Measure.restrict_univ]; exact Measure.restrict_le_self
  have hH_ae : (hFW.toLp F : X → E) =ᵐ[ν.restrict W] H := by
    filter_upwards [hFW.coeFn_toLp, ae_restrict_of_ae hF,
      ae_restrict_mem W.isOpen.measurableSet] with x hx hFx hxW
    rw [hx, hFx, indicator_of_mem hxW]
  have hnorm_eq : ‖F‖ = ‖hFW.toLp F‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    calc eLpNorm (F : X → E) 2 (ν.restrict ((⊤ : Opens X) : Set X))
        = eLpNorm (F : X → E) 2 ν := by congr 1; rw [Opens.coe_top, Measure.restrict_univ]
      _ = eLpNorm ((W : Set X).indicator H) 2 ν := eLpNorm_congr_ae hF
      _ = eLpNorm H 2 (ν.restrict W) :=
          eLpNorm_indicator_eq_eLpNorm_restrict W.isOpen.measurableSet.nullMeasurableSet
      _ = eLpNorm (hFW.toLp F : X → E) 2 (ν.restrict W) := eLpNorm_congr_ae hH_ae.symm
  rw [hnorm_eq]
  exact norm_lp_le_three_of_ae_le (hFW.toLp F) hc₁ hc₂ hc₃ g₁ g₂ g₃
    (by filter_upwards [hH_ae, hle] with x hx h; rwa [hx])

end Helpers

/-! ### Section 1: Quantitative Caccioppoli inequality with lower-order terms -/

section Caccioppoli

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

/-- **Quantitative interior Caccioppoli inequality with lower-order terms.** Let `a` be measurable
and uniformly elliptic on `Ω`, let `b, c ∈ L^∞(Ω)`, and let `W` be open with compact closure in
`Ω`. Then there exists a constant `C ≥ 0` (independent of `f` and `u`) such that every weak
solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` against test functions satisfies
`‖∇(u|_W)‖_{L²(W)} ≤ C (‖f‖_{L²(Ω)} + ‖u‖_{L²(Ω)})`. -/
theorem exists_caccioppoli_lowerOrder_bound
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha_meas : AEStronglyMeasurable a (mu.restrict Omega))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {W : Opens (EuclideanSpace ℝ ι)}
    (hW : IsCompact (closure (W : Set (EuclideanSpace ℝ ι))))
    (hWΩ : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2),
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, f x * φ x ∂mu) →
      ‖W1p.gradient (W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)) u)‖ ≤
        C * (‖f‖ + ‖W1p.value u‖) := by
  have hlam : 0 < lam := ha.pos
  have hcoeff := memLp_energyIntegrand_of_uniformlyEllipticOn ha ha_meas hb hc
  have hcoeff0 : MemLp (fun x ↦ energyIntegrand (a x) 0 0) ⊤ (mu.restrict Omega) :=
    memLp_energyIntegrand_of_uniformlyEllipticOn ha ha_meas MemLp.zero MemLp.zero
  obtain ⟨β, hβ0, hβ⟩ := exists_ae_norm_le_of_memLp_top hb
  obtain ⟨γ, hγ0, hγ⟩ := exists_ae_norm_le_of_memLp_top hc
  obtain ⟨ψ, M, hψ, hψ_range, hψ_one, hψ_cpt, hψ_ts, hM0, -, hgradM⟩ :=
    hW.exists_contDiff_cutoff_with_bounds Omega.isOpen hWΩ
  have hψ_mem : ∀ x, ψ x ∈ Icc (0 : ℝ) 1 := fun x ↦ hψ_range (mem_range_self x)
  have hψ2_le : ∀ x, ψ x ^ 2 ≤ 1 := fun x ↦ pow_le_one₀ (hψ_mem x).1 (hψ_mem x).2
  let K : ℝ := 2 * ((2 * Lam / lam) ^ 2 * M ^ 2 + 2 * β ^ 2 / lam ^ 2 + 2 * γ / lam + 1 / lam) +
    2 / lam
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, Real.sqrt_nonneg K, fun f u hu ↦ ?_⟩
  have hu0 : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu :=
    (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff f u).2 hu
  obtain ⟨v, hv_val, -, hcacc⟩ :=
    ha.exists_setIntegral_sq_mul_norm_gradient_sq_le_energyFormH1 ha_meas u hψ hψ_cpt hψ_ts
  -- Express `a₀(u, v)` from `a(u, v) = ∫ f v` by moving the drift and mass terms to the RHS.
  have hv_lp := Lp.memLp (W1p.value (v : W1p mu Omega 2))
  have hB_lp : MemLp (fun x ↦ ⟪b x, W1p.gradient u x⟫_ℝ) 2 (mu.restrict Omega) :=
    MemLp.of_bilin (inner ℝ) 1 hb (Lp.memLp _) continuous_inner
      (.of_forall fun x ↦ by simpa using nnNorm_inner_le_nnNorm (b x) (W1p.gradient u x))
  have hC_lp : MemLp (fun x ↦ c x * W1p.value u x) 2 (mu.restrict Omega) := hc.fun_mul (Lp.memLp _)
  have hint_f : Integrable (fun x ↦ f x * W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) :=
    (Lp.memLp f).integrable_mul hv_lp
  have hint_b : Integrable (fun x ↦ ⟪b x, W1p.gradient u x⟫_ℝ *
      W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) := hB_lp.integrable_mul hv_lp
  have hint_c : Integrable (fun x ↦ c x * W1p.value u x *
      W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) := hC_lp.integrable_mul hv_lp
  have ha0_eq : energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
      ∫ x in Omega, (ψ x ^ 2 * f x * W1p.value u x -
        ψ x ^ 2 * ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value u x -
        ψ x ^ 2 * c x * W1p.value u x ^ 2) ∂mu := by
    have hsplit : energyFormH1 a b c u (v : W1p mu Omega 2) =
        energyFormH1 a 0 0 u (v : W1p mu Omega 2) +
        (∫ x in Omega, ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x ∂mu) +
        ∫ x in Omega, c x * W1p.value u x * W1p.value (v : W1p mu Omega 2) x ∂mu := by
      have hpr := integrable_energyIntegrand_jetField hcoeff0 u (v : W1p mu Omega 2)
      have hpr' : Integrable (fun x ↦ matrixBilinearForm (a x)
          (W1p.gradient (v : W1p mu Omega 2) x) (W1p.gradient u x)) (mu.restrict Omega) := by
        simpa [energyIntegrand_apply, jetField_apply] using hpr
      have hpr_b : Integrable (fun x ↦ matrixBilinearForm (a x)
          (W1p.gradient (v : W1p mu Omega 2) x) (W1p.gradient u x) +
          ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) :=
        hpr'.add hint_b
      rw [energyFormH1_def, energyFormH1_zero_zero_eq_setIntegral]
      simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply]
      rw [integral_add hpr_b hint_c, integral_add hpr' hint_b]
    have hsub : energyFormH1 a 0 0 u (v : W1p mu Omega 2) =
        ∫ x in Omega, (f x * W1p.value (v : W1p mu Omega 2) x -
          ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x -
          c x * W1p.value u x * W1p.value (v : W1p mu Omega 2) x) ∂mu := by
      have hfb : Integrable (fun x ↦ f x * W1p.value (v : W1p mu Omega 2) x -
          ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value (v : W1p mu Omega 2) x) (mu.restrict Omega) :=
        hint_f.sub hint_b
      rw [integral_sub hfb hint_c, integral_sub hint_f hint_b]
      linarith [hu0 v]
    rw [hsub]
    refine integral_congr_ae (hv_val.mono fun x hx ↦ by dsimp only; rw [hx]; ring)
  -- Integrability of the quadratic terms on `Ω`.
  have hψ2_aesm : AEStronglyMeasurable (fun x ↦ ψ x ^ 2) (mu.restrict Omega) :=
    (hψ.continuous.pow 2).aestronglyMeasurable
  have hI_grad : Integrable (fun x ↦ ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.gradient u)).norm.integrable_sq.bdd_mul hψ2_aesm (c := 1)
      (.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hψ2_le x)
  have hI_u : Integrable (fun x ↦ W1p.value u x ^ 2) (mu.restrict Omega) :=
    (Lp.memLp (W1p.value u)).integrable_sq
  have hI_f : Integrable (fun x ↦ f x ^ 2) (mu.restrict Omega) := (Lp.memLp f).integrable_sq
  have hI_gψ : Integrable (fun x ↦ ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2) (mu.restrict Omega) :=
    hI_u.bdd_mul ((ContDiff.continuous_gradient hψ (by simp)).norm.pow 2).aestronglyMeasurable
      (c := M ^ 2) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgradM x) 2)
  have hI_rhs : Integrable (fun x ↦ ψ x ^ 2 * f x * W1p.value u x -
      ψ x ^ 2 * ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value u x -
      ψ x ^ 2 * c x * W1p.value u x ^ 2) (mu.restrict Omega) :=
    ((hint_f.sub hint_b).sub hint_c).congr (hv_val.mono fun x hx ↦ by
      simp only [Pi.sub_apply]; rw [hx]; ring)
  -- Pointwise Young bound absorbing `b` into `(1/2) ψ² ‖∇u‖²`.
  have hpt : ∀ᵐ x ∂mu.restrict Omega,
      2 / lam * (ψ x ^ 2 * f x * W1p.value u x -
        ψ x ^ 2 * ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value u x -
        ψ x ^ 2 * c x * W1p.value u x ^ 2) ≤
      (1 / 2) * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) +
      (2 * β ^ 2 / lam ^ 2 + 2 * γ / lam + 1 / lam) * W1p.value u x ^ 2 +
      (1 / lam) * f x ^ 2 := by
    filter_upwards [hβ, hγ] with x hbx hcx
    have hb_in : -⟪b x, W1p.gradient u x⟫_ℝ * W1p.value u x ≤
        β * ‖W1p.gradient u x‖ * |W1p.value u x| := by
      have h1 : |⟪b x, W1p.gradient u x⟫_ℝ| ≤ β * ‖W1p.gradient u x‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
      have h2 := neg_le_abs (⟪b x, W1p.gradient u x⟫_ℝ * W1p.value u x)
      rw [abs_mul] at h2
      linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (W1p.value u x))]
    have hyoung_b : 2 / lam * (β * ‖W1p.gradient u x‖ * |W1p.value u x|) ≤
        (1 / 2) * ‖W1p.gradient u x‖ ^ 2 + (2 * β ^ 2 / lam ^ 2) * W1p.value u x ^ 2 := by
      have hsq : 0 ≤ (‖W1p.gradient u x‖ - 2 * β / lam * |W1p.value u x|) ^ 2 := sq_nonneg _
      have habs : |W1p.value u x| ^ 2 = W1p.value u x ^ 2 := sq_abs _
      have halg : (1 / 2) * (‖W1p.gradient u x‖ - 2 * β / lam * |W1p.value u x|) ^ 2 =
          (1 / 2) * ‖W1p.gradient u x‖ ^ 2 + (2 * β ^ 2 / lam ^ 2) * |W1p.value u x| ^ 2 -
          2 / lam * (β * ‖W1p.gradient u x‖ * |W1p.value u x|) := by ring
      rw [habs] at halg
      linarith
    have hterm_b : 2 / lam * (-(ψ x ^ 2 * ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value u x)) ≤
        (1 / 2) * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) +
        (2 * β ^ 2 / lam ^ 2) * W1p.value u x ^ 2 := by
      have h1 : 2 / lam * (-(ψ x ^ 2 * ⟪b x, W1p.gradient u x⟫_ℝ * W1p.value u x)) ≤
          ψ x ^ 2 * (2 / lam * (β * ‖W1p.gradient u x‖ * |W1p.value u x|)) := by
        have := mul_le_mul_of_nonneg_left hb_in (by positivity : 0 ≤ 2 / lam * ψ x ^ 2)
        linarith
      have h2 := mul_le_mul_of_nonneg_left hyoung_b (sq_nonneg (ψ x))
      have h3 : ψ x ^ 2 * ((2 * β ^ 2 / lam ^ 2) * W1p.value u x ^ 2) ≤
          (2 * β ^ 2 / lam ^ 2) * W1p.value u x ^ 2 :=
        mul_le_of_le_one_left (by positivity) (hψ2_le x)
      linarith
    have hterm_f : 2 / lam * (ψ x ^ 2 * f x * W1p.value u x) ≤
        (1 / lam) * f x ^ 2 + (1 / lam) * W1p.value u x ^ 2 := by
      have hsq : 0 ≤ (f x - W1p.value u x) ^ 2 := sq_nonneg _
      have hfu : ψ x ^ 2 * (2 * f x * W1p.value u x) ≤ f x ^ 2 + W1p.value u x ^ 2 :=
        (mul_le_mul_of_nonneg_left (by nlinarith : 2 * f x * W1p.value u x ≤
          f x ^ 2 + W1p.value u x ^ 2) (sq_nonneg _)).trans
          (mul_le_of_le_one_left (by positivity) (hψ2_le x))
      have h1 := mul_le_mul_of_nonneg_left hfu (by positivity : 0 ≤ 1 / lam)
      have halg : 2 / lam * (ψ x ^ 2 * f x * W1p.value u x) =
          (1 / lam) * (ψ x ^ 2 * (2 * f x * W1p.value u x)) := by ring
      linarith
    have hterm_c : 2 / lam * (-(ψ x ^ 2 * c x * W1p.value u x ^ 2)) ≤
        (2 * γ / lam) * W1p.value u x ^ 2 := by
      have h1 : -c x ≤ γ := (neg_le_abs (c x)).trans (by simpa [Real.norm_eq_abs] using hcx)
      have h2 : ψ x ^ 2 * (-c x) ≤ γ :=
        (mul_le_mul_of_nonneg_left h1 (sq_nonneg (ψ x))).trans
          (mul_le_of_le_one_left hγ0 (hψ2_le x))
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2 / lam * W1p.value u x ^ 2)
      have halg1 : 2 / lam * (-(ψ x ^ 2 * c x * W1p.value u x ^ 2)) =
          ψ x ^ 2 * (-c x) * (2 / lam * W1p.value u x ^ 2) := by ring
      have halg2 : γ * (2 / lam * W1p.value u x ^ 2) = (2 * γ / lam) * W1p.value u x ^ 2 := by ring
      linarith
    linarith
  have hint_gψ : ∫ x in Omega, ‖∇ ψ x‖ ^ 2 * W1p.value u x ^ 2 ∂mu ≤
      M ^ 2 * ∫ x in Omega, W1p.value u x ^ 2 ∂mu := by
    rw [← integral_const_mul]
    exact integral_mono hI_gψ (hI_u.const_mul (M ^ 2)) fun x ↦
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hgradM x) 2) (sq_nonneg _)
  have hI_r1 : Integrable (fun x ↦ (1 / 2) * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2))
      (mu.restrict Omega) := hI_grad.const_mul (1 / 2)
  have hI_r2 : Integrable (fun x ↦ (2 * β ^ 2 / lam ^ 2 + 2 * γ / lam + 1 / lam) *
      W1p.value u x ^ 2) (mu.restrict Omega) := hI_u.const_mul _
  have hI_r3 : Integrable (fun x ↦ (1 / lam) * f x ^ 2) (mu.restrict Omega) :=
    hI_f.const_mul (1 / lam)
  have hI_r12 : Integrable (fun x ↦ (1 / 2) * (ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2) +
      (2 * β ^ 2 / lam ^ 2 + 2 * γ / lam + 1 / lam) * W1p.value u x ^ 2)
      (mu.restrict Omega) := hI_r1.add hI_r2
  have hint_rhs := integral_mono_ae (hI_rhs.const_mul (2 / lam)) (hI_r12.add hI_r3) hpt
  simp only [Pi.add_apply] at hint_rhs
  rw [integral_const_mul, integral_add hI_r12 hI_r3, integral_add hI_r1 hI_r2,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_rhs
  rw [ha0_eq] at hcacc
  have hI_u_eq : ∫ x in Omega, W1p.value u x ^ 2 ∂mu = ‖W1p.value u‖ ^ 2 :=
    W1p.integral_value_sq_eq_norm_value_sq u
  have hI_f_eq : ∫ x in Omega, f x ^ 2 ∂mu = ‖f‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [RCLike.inner_apply, conj_trivial, sq])
  have hW_sub : (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega := subset_closure.trans hWΩ
  have hgradW : ‖W1p.gradient (W1p.restrictL (SetLike.coe_subset_coe.mp hW_sub) u)‖ ^ 2 ≤
      ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hcongr : ∫ x in W,
        ‖W1p.gradient (W1p.restrictL (SetLike.coe_subset_coe.mp hW_sub) u) x‖ ^ 2 ∂mu =
        ∫ x in W, ‖W1p.gradient u x‖ ^ 2 ∂mu :=
      integral_congr_ae ((W1p.gradient_restrictL_ae (SetLike.coe_subset_coe.mp hW_sub) u).mono
        fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr]
    exact MeasureTheory.setIntegral_le_setIntegral_sq_mul_of_ae_sq_eq_one
      (Lp.memLp (W1p.gradient u)).norm.integrable_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
      hψ2_aesm (ae_of_all _ fun x ↦ abs_le.2 ⟨by linarith [(hψ_mem x).1], (hψ_mem x).2⟩)
      (ae_restrict_of_forall_mem W.isOpen.measurableSet fun x hx ↦ by
        rw [interior_subset (hψ_one (subset_closure hx)), one_pow]) hW_sub
  have hsq_le : ‖W1p.gradient (W1p.restrictL (SetLike.coe_subset_coe.mp hW_sub) u)‖ ^ 2 ≤
      K * (‖f‖ + ‖W1p.value u‖) ^ 2 := by
    have h1 : ∫ x in Omega, ψ x ^ 2 * ‖W1p.gradient u x‖ ^ 2 ∂mu ≤
        2 * ((2 * Lam / lam) ^ 2 * M ^ 2 + 2 * β ^ 2 / lam ^ 2 + 2 * γ / lam + 1 / lam) *
          ‖W1p.value u‖ ^ 2 + (2 / lam) * ‖f‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hint_gψ (sq_nonneg (2 * Lam / lam))
      rw [hI_u_eq] at hmul
      rw [hI_u_eq, hI_f_eq] at hint_rhs
      have hring : 2 * ((2 * Lam / lam) ^ 2 * M ^ 2 + 2 * β ^ 2 / lam ^ 2 + 2 * γ / lam +
            1 / lam) * ‖W1p.value u‖ ^ 2 + 2 / lam * ‖f‖ ^ 2 =
          2 * ((2 * Lam / lam) ^ 2 * (M ^ 2 * ‖W1p.value u‖ ^ 2)) +
            2 * ((2 * β ^ 2 / lam ^ 2 + 2 * γ / lam + 1 / lam) * ‖W1p.value u‖ ^ 2) +
            2 * (1 / lam * ‖f‖ ^ 2) := by ring
      rw [hring]
      linarith only [hcacc, hmul, hint_rhs]
    have h2 : 2 * ((2 * Lam / lam) ^ 2 * M ^ 2 + 2 * β ^ 2 / lam ^ 2 + 2 * γ / lam + 1 / lam) *
          ‖W1p.value u‖ ^ 2 + (2 / lam) * ‖f‖ ^ 2 ≤
        K * (‖f‖ ^ 2 + ‖W1p.value u‖ ^ 2) := by
      have hu2 : 0 ≤ ‖W1p.value u‖ ^ 2 := sq_nonneg _
      have hf2 : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
      have ha_nn : 0 ≤ 2 * ((2 * Lam / lam) ^ 2 * M ^ 2 + 2 * β ^ 2 / lam ^ 2 +
        2 * γ / lam + 1 / lam) := by positivity
      have hb_nn : 0 ≤ 2 / lam := by positivity
      dsimp only [K]
      nlinarith only [hu2, hf2, ha_nn, hb_nn]
    have h3 : ‖f‖ ^ 2 + ‖W1p.value u‖ ^ 2 ≤ (‖f‖ + ‖W1p.value u‖) ^ 2 := by
      have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
      have hu0 : 0 ≤ ‖W1p.value u‖ := norm_nonneg (W1p.value u)
      nlinarith only [hf0, hu0]
    exact hgradW.trans (h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hK0)))
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (add_nonneg (norm_nonneg f) (norm_nonneg _)),
    ← Real.sqrt_mul hK0]
  exact Real.sqrt_le_sqrt hsq_le

end Caccioppoli

/-! ### Section 2: Quantitative interior `H²` regularity -/

section InteriorH2

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

omit [DecidableEq ι] in
private theorem norm_localizedForcing_le {W : Opens (EuclideanSpace ℝ ι)}
    {a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι → ℝ} {Lam N D : ℝ}
    (hLam0 : 0 ≤ Lam) (hMa' : ∀ x, ‖matrixBilinearForm (a' x)‖ ≤ Lam)
    (hψN : ∀ x, |ψ x| ≤ N) (hgradN : ∀ x, ‖∇ ψ x‖ ≤ N)
    (hD : ∀ x, ‖divMatrixGradient a' ψ x‖ ≤ D)
    (gW : Lp ℝ 2 (mu.restrict W)) (uW : W1p mu W 2) (x : EuclideanSpace ℝ ι) :
    ‖localizedForcing a' ψ gW uW x‖ ≤
      N * ‖gW x‖ + (2 * Lam * N) * ‖W1p.gradient uW x‖ + D * ‖W1p.value uW x‖ := by
  rw [localizedForcing_def]
  have htri : ‖ψ x * gW x - matrixBilinearForm (a' x) (W1p.gradient uW x) (∇ ψ x) -
      matrixBilinearForm (a' x) (∇ ψ x) (W1p.gradient uW x) -
      W1p.value uW x * divMatrixGradient a' ψ x‖ ≤
      ‖ψ x * gW x‖ + ‖matrixBilinearForm (a' x) (W1p.gradient uW x) (∇ ψ x)‖ +
      ‖matrixBilinearForm (a' x) (∇ ψ x) (W1p.gradient uW x)‖ +
      ‖W1p.value uW x * divMatrixGradient a' ψ x‖ := by
    calc _ ≤ ‖ψ x * gW x - matrixBilinearForm (a' x) (W1p.gradient uW x) (∇ ψ x) -
            matrixBilinearForm (a' x) (∇ ψ x) (W1p.gradient uW x)‖ +
            ‖W1p.value uW x * divMatrixGradient a' ψ x‖ := norm_sub_le _ _
      _ ≤ ‖ψ x * gW x - matrixBilinearForm (a' x) (W1p.gradient uW x) (∇ ψ x)‖ +
            ‖matrixBilinearForm (a' x) (∇ ψ x) (W1p.gradient uW x)‖ +
            ‖W1p.value uW x * divMatrixGradient a' ψ x‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  have hp1 : ‖ψ x * gW x‖ ≤ N * ‖gW x‖ := by
    rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψN x) (norm_nonneg _)
  have hp2 : ‖matrixBilinearForm (a' x) (W1p.gradient uW x) (∇ ψ x)‖ ≤
      Lam * N * ‖W1p.gradient uW x‖ := by
    calc _ ≤ ‖matrixBilinearForm (a' x)‖ * ‖W1p.gradient uW x‖ * ‖∇ ψ x‖ :=
          (matrixBilinearForm (a' x)).le_opNorm₂ _ _
      _ ≤ Lam * ‖W1p.gradient uW x‖ * N :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hMa' x) (norm_nonneg _)) (hgradN x)
            (norm_nonneg _) (mul_nonneg hLam0 (norm_nonneg _))
      _ = Lam * N * ‖W1p.gradient uW x‖ := by ring
  have hp3 : ‖matrixBilinearForm (a' x) (∇ ψ x) (W1p.gradient uW x)‖ ≤
      Lam * N * ‖W1p.gradient uW x‖ := by
    calc _ ≤ ‖matrixBilinearForm (a' x)‖ * ‖∇ ψ x‖ * ‖W1p.gradient uW x‖ :=
          (matrixBilinearForm (a' x)).le_opNorm₂ _ _
      _ ≤ Lam * N * ‖W1p.gradient uW x‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hMa' x) (hgradN x) (norm_nonneg _) hLam0) (norm_nonneg _)
  have hp4 : ‖W1p.value uW x * divMatrixGradient a' ψ x‖ ≤ D * ‖W1p.value uW x‖ := by
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _)
  linarith only [htri, hp1, hp2, hp3, hp4]

private theorem exists_localized_wholeSpace_sol
    {a a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ} {K' : ℝ≥0}
    {W : Opens (EuclideanSpace ℝ ι)} (hWΩ' : W ≤ Omega)
    (ha' : UniformlyEllipticOn (univ : Set (EuclideanSpace ℝ ι)) a' lam Lam)
    (hK' : LipschitzWith K' fun x ↦ matrixBilinearForm (a' x))
    (haa' : EqOn a' a (W : Set (EuclideanSpace ℝ ι)))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {ψ : EuclideanSpace ℝ ι → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_ts : tsupport ψ ⊆ W) {C_cacc : ℝ} (hC_cacc : 0 ≤ C_cacc)
    (hcacc : ∀ (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2),
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, f x * φ x ∂mu) →
      ‖W1p.gradient (W1p.restrictL hWΩ' u)‖ ≤ C_cacc * (‖f‖ + ‖W1p.value u‖)) :
    ∃ C_w C_f' : ℝ, 0 ≤ C_w ∧ 0 ≤ C_f' ∧
      ∀ (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2),
        (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
          ∫ x in Omega, f x * φ x ∂mu) →
        ∃ (w : W1p0 mu ⊤ 2) (f' : Lp ℝ 2 (mu.restrict (⊤ : Opens (EuclideanSpace ℝ ι)))),
          IsWeakSolutionDirichlet a' 0 0 f' w ∧
          ‖W1p.gradient (w : W1p mu ⊤ 2)‖ ≤ C_w * (‖f‖ + ‖W1p.value u‖) ∧
          ‖f'‖ ≤ C_f' * (‖f‖ + ‖W1p.value u‖) ∧
          (∀ᵐ x ∂mu, W1p.gradient (w : W1p mu ⊤ 2) x =
            (W : Set (EuclideanSpace ℝ ι)).indicator
              (fun y ↦ ψ y • W1p.gradient (W1p.restrictL hWΩ' u) y +
                W1p.value (W1p.restrictL hWΩ' u) y • ∇ ψ y) x) := by
  obtain ⟨N, hN0, hψN, hgradN⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψ_cpt
  have hMa' : ∀ x, ‖matrixBilinearForm (a' x)‖ ≤ Lam :=
    fun x ↦ ha'.opNorm_matrixBilinearForm_le (mem_univ x)
  obtain ⟨D₀, hD₀⟩ := exists_norm_divMatrixGradient_le hK' hψ hψ_cpt
  let D : ℝ := max 0 D₀
  have hD0 : 0 ≤ D := le_max_left 0 D₀
  have hD : ∀ x, ‖divMatrixGradient a' ψ x‖ ≤ D := fun x ↦ (hD₀ x).trans (le_max_right 0 D₀)
  obtain ⟨β, hβ0, hβ⟩ := exists_ae_norm_le_of_memLp_top hb
  obtain ⟨γ, hγ0, hγ⟩ := exists_ae_norm_le_of_memLp_top hc
  have hLam0 : 0 ≤ Lam := ha'.upper_nonneg
  let C_g : ℝ := 1 + β * C_cacc + γ
  let C_w : ℝ := N * (C_cacc + 1)
  let C_f' : ℝ := N * C_g + 2 * Lam * N * C_cacc + D
  refine ⟨C_w, C_f', by positivity, by positivity, fun f u hu ↦ ?_⟩
  have hμW : mu.restrict (W : Set (EuclideanSpace ℝ ι)) ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hWΩ') le_rfl
  let uW : W1p mu W 2 := W1p.restrictL hWΩ' u
  have hgradW : ‖W1p.gradient uW‖ ≤ C_cacc * (‖f‖ + ‖W1p.value u‖) := hcacc f u hu
  have huW_val : ‖W1p.value uW‖ ≤ ‖W1p.value u‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.value_restrictL_ae hWΩ' u)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμW)
  have hfW_mem : MemLp f 2 (mu.restrict W) := (Lp.memLp f).mono_measure hμW
  let fW : Lp ℝ 2 (mu.restrict W) := hfW_mem.toLp f
  have hfW_le : ‖fW‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfW_mem.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμW)
  have hB_mem : MemLp (fun x ↦ ⟪b x, W1p.gradient uW x⟫_ℝ) 2 (mu.restrict W) :=
    MemLp.of_bilin (inner ℝ) 1 (hb.mono_measure hμW) (Lp.memLp _) continuous_inner
      (.of_forall fun x ↦ by simpa using nnNorm_inner_le_nnNorm (b x) (W1p.gradient uW x))
  have hC_mem : MemLp (fun x ↦ c x * W1p.value uW x) 2 (mu.restrict W) :=
    (hc.mono_measure hμW).fun_mul (Lp.memLp _)
  have hgW_mem : MemLp (fun x ↦ fW x - ⟪b x, W1p.gradient uW x⟫_ℝ - c x * W1p.value uW x) 2
      (mu.restrict W) := ((Lp.memLp fW).sub hB_mem).sub hC_mem
  let gW : Lp ℝ 2 (mu.restrict W) := hgW_mem.toLp _
  have hgW_norm : ‖gW‖ ≤ C_g * (‖f‖ + ‖W1p.value u‖) := by
    have h1 : ‖gW‖ ≤ 1 * ‖fW‖ + β * ‖W1p.gradient uW‖ + γ * ‖W1p.value uW‖ :=
      norm_lp_le_three_of_ae_le gW zero_le_one hβ0 hγ0 fW (W1p.gradient uW) (W1p.value uW) <| by
        filter_upwards [hgW_mem.coeFn_toLp, ae_mono hμW hβ, ae_mono hμW hγ] with x hx hbx hcx
        rw [hx]
        have htri : ‖fW x - ⟪b x, W1p.gradient uW x⟫_ℝ - c x * W1p.value uW x‖ ≤
            ‖fW x‖ + ‖⟪b x, W1p.gradient uW x⟫_ℝ‖ + ‖c x * W1p.value uW x‖ := by
          linarith [norm_sub_le (fW x - ⟪b x, W1p.gradient uW x⟫_ℝ) (c x * W1p.value uW x),
            norm_sub_le (fW x) ⟪b x, W1p.gradient uW x⟫_ℝ]
        have h1b : ‖⟪b x, W1p.gradient uW x⟫_ℝ‖ ≤ β * ‖W1p.gradient uW x‖ := by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg _))
        have h1c : ‖c x * W1p.value uW x‖ ≤ γ * ‖W1p.value uW x‖ := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right hcx (norm_nonneg _)
        linarith
    have h2 : 1 * ‖fW‖ + β * ‖W1p.gradient uW‖ + γ * ‖W1p.value uW‖ ≤
        C_g * (‖f‖ + ‖W1p.value u‖) := by
      have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
      have hu0 : 0 ≤ ‖W1p.value u‖ := norm_nonneg _
      have hβg := mul_le_mul_of_nonneg_left hgradW hβ0
      have hγu := mul_le_mul_of_nonneg_left huW_val hγ0
      dsimp only [C_g]
      nlinarith only [hfW_le, hβg, hγu, hf0, hu0, hγ0]
    exact h1.trans h2
  have huW_eq : ∀ v : W1p0 mu W 2, energyFormH1 a' 0 0 uW (v : W1p mu W 2) =
      ∫ x in W, gW x * W1p.value (v : W1p mu W 2) x ∂mu := by
    have hcoeffW := memLp_energyIntegrand_of_uniformlyEllipticOn (ha'.mono_set (subset_univ _))
      (aestronglyMeasurable_matrix_of_continuousOn W.isOpen.measurableSet
        (continuous_of_continuous_matrixBilinearForm hK'.continuous).continuousOn)
      (hb.mono_measure hμW) (hc.mono_measure hμW)
    have hcoeffW0 := memLp_energyIntegrand_of_continuous (mu := mu) hMa' hK'.continuous W
    have huW_abc : ∀ v : W1p0 mu W 2, energyFormH1 a' b c uW (v : W1p mu W 2) =
        ∫ x in W, fW x * W1p.value (v : W1p mu W 2) x ∂mu :=
      (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeffW fW uW).2 fun φ ↦ by
        have h1 := energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral hWΩ' hu φ
        rw [energyFormH1_def] at h1 ⊢
        rw [setIntegral_congr_fun W.isOpen.measurableSet fun x hx ↦ by rw [haa' hx], h1]
        exact integral_congr_ae (hfW_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    intro v
    have hv_lp := Lp.memLp (W1p.value (v : W1p mu W 2))
    have hpr := integrable_energyIntegrand_jetField hcoeffW0 uW (v : W1p mu W 2)
    have hint_f : Integrable (fun x ↦ fW x * W1p.value (v : W1p mu W 2) x) (mu.restrict W) :=
      (Lp.memLp fW).integrable_mul hv_lp
    have hint_b : Integrable (fun x ↦ ⟪b x, W1p.gradient uW x⟫_ℝ *
        W1p.value (v : W1p mu W 2) x) (mu.restrict W) := hB_mem.integrable_mul hv_lp
    have hint_c : Integrable (fun x ↦ c x * W1p.value uW x *
        W1p.value (v : W1p mu W 2) x) (mu.restrict W) := hC_mem.integrable_mul hv_lp
    have hpr' : Integrable (fun x ↦ matrixBilinearForm (a' x)
        (W1p.gradient (v : W1p mu W 2) x) (W1p.gradient uW x)) (mu.restrict W) := by
      simpa [energyIntegrand_apply, jetField_apply] using hpr
    have hpr_b : Integrable (fun x ↦ matrixBilinearForm (a' x)
        (W1p.gradient (v : W1p mu W 2) x) (W1p.gradient uW x) +
        ⟪b x, W1p.gradient uW x⟫_ℝ * W1p.value (v : W1p mu W 2) x) (mu.restrict W) :=
      hpr'.add hint_b
    have hmain := huW_abc v
    rw [energyFormH1_def] at hmain
    simp only [energyIntegrand_apply, jetField_apply, driftForm_apply, massForm_apply] at hmain
    rw [integral_add hpr_b hint_c, integral_add hpr' hint_b] at hmain
    have hsub : energyFormH1 a' 0 0 uW (v : W1p mu W 2) =
        ∫ x in W, (fW x - ⟪b x, W1p.gradient uW x⟫_ℝ - c x * W1p.value uW x) *
          W1p.value (v : W1p mu W 2) x ∂mu := by
      have hfb : Integrable (fun x ↦ fW x * W1p.value (v : W1p mu W 2) x -
          ⟪b x, W1p.gradient uW x⟫_ℝ * W1p.value (v : W1p mu W 2) x) (mu.restrict W) :=
        hint_f.sub hint_b
      simp only [sub_mul]
      rw [energyFormH1_zero_zero_eq_setIntegral, integral_sub hfb hint_c,
        integral_sub hint_f hint_b]
      linarith
    rw [hsub]
    exact integral_congr_ae (hgW_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  obtain ⟨w, f', hw, hf'_ae, -, hwg_ae⟩ :=
    exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul hMa' hK' huW_eq hψ hψ_cpt hψ_ts
  have hwg_norm : ‖W1p.gradient (w : W1p mu ⊤ 2)‖ ≤ C_w * (‖f‖ + ‖W1p.value u‖) := by
    have h1 := norm_lp_top_le_three_of_indicator_ae_le (W := W) (W1p.gradient (w : W1p mu ⊤ 2))
      hwg_ae hN0 hN0 le_rfl (W1p.gradient uW) (W1p.value uW) (W1p.value uW) <| by
        filter_upwards with x
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, zero_mul, add_zero]
        have h1a := mul_le_mul_of_nonneg_right (hψN x) (norm_nonneg (W1p.gradient uW x))
        have h1b := mul_le_mul_of_nonneg_left (hgradN x) (norm_nonneg (W1p.value uW x))
        linarith only [h1a, h1b]
    have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
    have hNg := mul_le_mul_of_nonneg_left hgradW hN0
    have hNu := mul_le_mul_of_nonneg_left (huW_val.trans (le_add_of_nonneg_left hf0)) hN0
    dsimp only [C_w]
    linarith only [h1, hNg, hNu]
  have hf'_norm : ‖f'‖ ≤ C_f' * (‖f‖ + ‖W1p.value u‖) := by
    have h1 := norm_lp_top_le_three_of_indicator_ae_le (W := W) f' hf'_ae hN0
      (by positivity : 0 ≤ 2 * Lam * N) hD0 gW (W1p.gradient uW) (W1p.value uW)
      (ae_of_all _ fun x ↦ norm_localizedForcing_le hLam0 hMa' hψN hgradN hD gW uW x)
    have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
    have hLN : 0 ≤ 2 * Lam * N := by positivity
    have h2 : N * ‖gW‖ ≤ N * C_g * (‖f‖ + ‖W1p.value u‖) := by
      have := mul_le_mul_of_nonneg_left hgW_norm hN0; linarith only [this]
    have h3 : 2 * Lam * N * ‖W1p.gradient uW‖ ≤ 2 * Lam * N * C_cacc * (‖f‖ + ‖W1p.value u‖) := by
      have := mul_le_mul_of_nonneg_left hgradW hLN; linarith only [this]
    have h4 : D * ‖W1p.value uW‖ ≤ D * (‖f‖ + ‖W1p.value u‖) :=
      mul_le_mul_of_nonneg_left (huW_val.trans (le_add_of_nonneg_left hf0)) hD0
    dsimp only [C_f']; linarith only [h1, h2, h3, h4]
  exact ⟨w, f', hw, hwg_norm, hf'_norm, hwg_ae⟩

/-- **Quantitative interior `H²` regularity for locally Lipschitz principal coefficients.** Let `a`
be uniformly elliptic on `Ω` with locally Lipschitz bilinear forms `x ↦ a(x)`, let `b, c ∈ L^∞(Ω)`,
and let `V` be open with compact closure contained in `Ω`. Then there exists `C ≥ 0` (independent
of `f` and `u`) such that every weak solution `u ∈ H¹(Ω)` of `-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f`
against test functions restricts on `V` to an element `U ∈ W^{2,2}(V)` with
`‖U‖_{W^{2,2}(V)} ≤ C (‖f‖_{L²(Ω)} + ‖u‖_{L²(Ω)})`. -/
theorem interior_h2_estimate_of_locallyLipschitzOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {lam Lam : ℝ}
    (ha : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (hK : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ ι))
      fun x ↦ matrixBilinearForm (a x))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {V : Opens (EuclideanSpace ℝ ι)}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2),
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, f x * φ x ∂mu) →
      ∃ U : Wkp mu V 2 2,
        Wkp.lowerOrder 1 U =
          W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u ∧
        ‖U‖ ≤ C * (‖f‖ + ‖W1p.value u‖) := by
  have hlam : 0 < lam := ha.pos
  have ha_meas : AEStronglyMeasurable a (mu.restrict Omega) :=
    aestronglyMeasurable_matrix_of_continuousOn Omega.isOpen.measurableSet
      (continuousOn_of_continuousOn_matrixBilinearForm hK.continuousOn)
  obtain ⟨a', K', U₀, hVU₀, hU₀Ω, ha', hK', haa'⟩ := ha.exists_lipschitzWith_eqOn hK hV hVΩ
  obtain ⟨W_set, hW_open, hVW, hWU₀, hW_cpt⟩ :=
    exists_open_between_and_isCompact_closure hV U₀.isOpen hVU₀
  let W : Opens (EuclideanSpace ℝ ι) := ⟨W_set, hW_open⟩
  have hWΩ : closure (W : Set (EuclideanSpace ℝ ι)) ⊆ Omega :=
    hWU₀.trans (SetLike.coe_subset_coe.mpr hU₀Ω)
  have hWΩ' : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
  have hVW' : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW)
  have hVΩ' : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  obtain ⟨C_cacc, hC_cacc, hcacc⟩ :=
    exists_caccioppoli_lowerOrder_bound ha ha_meas hb hc hW_cpt hWΩ
  obtain ⟨ψ, hψ, -, hψ_one, hψ_cpt, hψ_ts⟩ :=
    hV.exists_contDiff_cutoff_eventuallyEq_one W.isOpen hVW
  obtain ⟨C_w, C_f', hC_w, hC_f', hloc⟩ := exists_localized_wholeSpace_sol hWΩ' ha' hK'
    (haa'.mono (subset_closure.trans hWU₀)) hb hc hψ hψ_cpt hψ_ts hC_cacc hcacc
  let C_d2 : ℝ := (C_f' + (K' : ℝ) * C_w) / lam
  let C : ℝ := 1 + C_cacc + (Fintype.card ι : ℝ) ^ 2 * C_d2
  have hC_d2 : 0 ≤ C_d2 := div_nonneg (by positivity) hlam.le
  refine ⟨C, by positivity, fun f u hu ↦ ?_⟩
  obtain ⟨w, f', hw, hwg_norm, hf'_norm, hwg_ae⟩ := hloc f u hu
  set B := EuclideanSpace.basisFun ι ℝ
  choose G_top hG_top_n hG_top_d using fun i j ↦
    ha'.exists_norm_le_hasWeakLineDerivOn_gradient_of_lipschitzWith hK' hw (B j) (B i)
  have hVtop : V ≤ (⊤ : Opens (EuclideanSpace ℝ ι)) := le_top
  have hμV : mu.restrict (V : Set (EuclideanSpace ℝ ι)) ≤
      mu.restrict ((⊤ : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) :=
    Measure.restrict_mono (subset_univ _) le_rfl
  let gV : ι → ι → Lp ℝ 2 (mu.restrict V) := fun i j ↦
    ((Lp.memLp (G_top i j)).mono_measure hμV).toLp (G_top i j)
  have hgradV : ∀ᵐ x ∂mu.restrict V, W1p.gradient (w : W1p mu ⊤ 2) x =
      W1p.gradient (W1p.restrictL hVΩ' u) x := by
    filter_upwards [W1p.gradient_restrictL_ae hVΩ' u,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hVW')
        (W1p.gradient_restrictL_ae hWΩ' u),
      ae_restrict_of_ae hwg_ae, ae_restrict_mem V.isOpen.measurableSet] with x h1 h2 h3 hxV
    have hev : ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := hψ_one x (subset_closure hxV)
    have hψ1 : ψ x = 1 := hev.eq_of_nhds
    have hψg : ∇ ψ x = 0 := hev.gradient_eq.trans (gradient_fun_const x 1)
    rw [h1, h3, indicator_of_mem (hVW' hxV), h2, hψ1, hψg, one_smul, smul_zero, add_zero]
  have hgV_d : ∀ i j, HasWeakLineDerivOn mu V
      (fun x ↦ ⟪W1p.gradient (W1p.restrictL hVΩ' u) x, B j⟫_ℝ) (gV i j) (B i) := by
    intro i j
    have hd1 : HasWeakLineDerivOn mu V (fun x ↦ ⟪W1p.gradient (w : W1p mu ⊤ 2) x, B j⟫_ℝ)
        (G_top i j) (B i) := (hG_top_d i j).mono hVtop
    have hd2 : HasWeakLineDerivOn mu V
        (fun x ↦ ⟪W1p.gradient (W1p.restrictL hVΩ' u) x, B j⟫_ℝ) (G_top i j) (B i) :=
      hd1.congr_ae (hgradV.mono fun x hx ↦ by dsimp only; rw [hx])
    exact hd2.congr_ae_deriv (((Lp.memLp (G_top i j)).mono_measure hμV).coeFn_toLp.symm)
  obtain ⟨U, hU_lo, hU_n⟩ :=
    W1p.exists_lowerOrder_eq_and_norm_le_of_forall_hasWeakLineDerivOn (W1p.restrictL hVΩ' u) B gV
      hgV_d
  refine ⟨U, hU_lo, hU_n.trans ?_⟩
  have hμVW : mu.restrict (V : Set (EuclideanSpace ℝ ι)) ≤ mu.restrict W :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hVW') le_rfl
  have huV_n : ‖W1p.restrictL hVΩ' u‖ ≤ (1 + C_cacc) * (‖f‖ + ‖W1p.value u‖) := by
    have h1 := W1p.norm_le_norm_value_add_norm_gradient (W1p.restrictL hVΩ' u)
    have hv_le : ‖W1p.value (W1p.restrictL hVΩ' u)‖ ≤ ‖W1p.value u‖ := by
      rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.value_restrictL_ae hVΩ' u)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
        (eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr hVΩ') le_rfl))
    have hg_le : ‖W1p.gradient (W1p.restrictL hVΩ' u)‖ ≤ ‖W1p.gradient (W1p.restrictL hWΩ' u)‖ := by
      rw [← W1p.restrictL_restrictL hWΩ' hVW' u, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (W1p.gradient_restrictL_ae hVW' (W1p.restrictL hWΩ' u))]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμVW)
    have hgradW := hcacc f u hu
    have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
    have hu0 : 0 ≤ ‖W1p.value u‖ := norm_nonneg _
    nlinarith
  have hgV_le : ∀ i j, ‖gV i j‖ ≤ C_d2 * (‖f‖ + ‖W1p.value u‖) := fun i j ↦ by
    have hres : ‖gV i j‖ ≤ ‖G_top i j‖ := by
      rw [Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.memLp (G_top i j)).mono_measure hμV).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμV)
    have htop := hG_top_n i j
    rw [B.orthonormal.1 j, B.orthonormal.1 i, one_mul, one_mul] at htop
    refine hres.trans (htop.trans ?_)
    have hnum : ‖f'‖ + (K' : ℝ) * ‖W1p.gradient (w : W1p mu ⊤ 2)‖ ≤
        (C_f' + (K' : ℝ) * C_w) * (‖f‖ + ‖W1p.value u‖) := by
      have hKw := mul_le_mul_of_nonneg_left hwg_norm (NNReal.coe_nonneg K')
      linarith only [hf'_norm, hKw]
    exact (div_le_div_of_nonneg_right hnum hlam.le).trans_eq (by dsimp only [C_d2]; ring)
  have hsum_le : ∑ i : ι, ∑ j : ι, ‖gV i j‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * C_d2 * (‖f‖ + ‖W1p.value u‖) := by
    calc ∑ i : ι, ∑ j : ι, ‖gV i j‖
        ≤ ∑ _i : ι, ∑ _j : ι, C_d2 * (‖f‖ + ‖W1p.value u‖) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hgV_le i j
      _ = (Fintype.card ι : ℝ) ^ 2 * C_d2 * (‖f‖ + ‖W1p.value u‖) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  dsimp only [C]; linarith only [huV_n, hsum_le]

/-- **Quantitative interior `H²` regularity for `C¹` principal coefficients.** Let `a^{ij} ∈ C¹(Ω)`
satisfy the a.e. lower ellipticity bound `θ ‖ξ‖² ≤ ξᵀ a(x) ξ` with `θ > 0` (no global upper bound
on `a` is required), let `b, c ∈ L^∞(Ω)`, and let `V` be open with compact closure in `Ω`. Then
there exists `C ≥ 0` (independent of `f` and `u`) such that every weak solution `u ∈ H¹(Ω)` of
`-∂ᵢ(aⁱʲ ∂ⱼu) + ⟨b, ∇u⟩ + c u = f` against test functions restricts on `V` to `U ∈ W^{2,2}(V)`
with `‖U‖_{W^{2,2}(V)} ≤ C (‖f‖_{L²(Ω)} + ‖u‖_{L²(Ω)})`. -/
theorem interior_h2_estimate_of_contDiffOn
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : EuclideanSpace ℝ ι → ℝ} {θ : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega)
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    (hθ : 0 < θ)
    (hell : ∀ᵐ x ∂mu.restrict Omega, ∀ ξ : EuclideanSpace ℝ ι,
      θ * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    {V : Opens (EuclideanSpace ℝ ι)}
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ Omega) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Lp ℝ 2 (mu.restrict Omega)) (u : W1p mu Omega 2),
      (∀ φ : 𝓓(Omega, ℝ), energyFormH1 a b c u (W1p.ofTestFunctionₗ mu Omega 2 φ) =
        ∫ x in Omega, f x * φ x ∂mu) →
      ∃ U : Wkp mu V 2 2,
        Wkp.lowerOrder 1 U =
          W1p.restrictL (SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)) u ∧
        ‖U‖ ≤ C * (‖f‖ + ‖W1p.value u‖) := by
  have ha_cont : ContinuousOn a Omega :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha i j).continuousOn
  -- Upgrade a.e. lower ellipticity to every point of `Ω` via continuity and Haar positivity.
  have hell_pt : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)),
      ∀ ξ : EuclideanSpace ℝ ι, θ * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := by
    intro x hx ξ
    by_contra hlt
    push Not at hlt
    have hq_cont : ContinuousOn (fun y ↦ (a y).toQuadraticForm' ξ) Omega := by
      have h1 := ((continuous_matrixBilinearForm.comp_continuousOn ha_cont).clm_apply
        (continuousOn_const (c := ξ))).clm_apply (continuousOn_const (c := ξ))
      exact h1.congr fun y _ ↦ (matrixBilinearForm_self (a y) ξ).symm
    set S : Set (EuclideanSpace ℝ ι) :=
      (Omega : Set (EuclideanSpace ℝ ι)) ∩ (fun y ↦ (a y).toQuadraticForm' ξ) ⁻¹' Iio (θ * ‖ξ‖ ^ 2)
    have hS_open : IsOpen S := hq_cont.isOpen_inter_preimage Omega.isOpen isOpen_Iio
    have hS_pos : 0 < (mu.restrict Omega) S := by
      rw [Measure.restrict_apply hS_open.measurableSet, inter_eq_left.2 inter_subset_left]
      exact hS_open.measure_pos mu ⟨x, hx, hlt⟩
    have hS_null : (mu.restrict Omega) S = 0 :=
      measure_mono_null
        (t := {y | ¬ ∀ η : EuclideanSpace ℝ ι, θ * ‖η‖ ^ 2 ≤ (a y).toQuadraticForm' η})
        (fun y hy hge ↦ not_lt.mpr (hge ξ) hy.2) hell
    exact hS_pos.ne' hS_null
  -- Pass to an intermediate open `W` with `closure V ⊆ W` and `closure W ⊆ Ω` compact.
  obtain ⟨W_set, hW_open, hVW, hWΩ, hW_cpt⟩ :=
    exists_open_between_and_isCompact_closure hV Omega.isOpen hVΩ
  let W : Opens (EuclideanSpace ℝ ι) := ⟨W_set, hW_open⟩
  have hWΩ' : W ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hWΩ)
  have hVW' : V ≤ W := SetLike.coe_subset_coe.mp (subset_closure.trans hVW)
  have hVΩ' : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  obtain ⟨M₀, hM₀⟩ := (hW_cpt.image_of_continuousOn
    ((continuous_norm.comp continuous_matrixBilinearForm).comp_continuousOn
      (ha_cont.mono hWΩ))).bddAbove
  let Lam : ℝ := max θ M₀
  have haW : UniformlyEllipticOn (W : Set (EuclideanSpace ℝ ι)) a θ Lam :=
    uniformlyEllipticOn_iff.2 ⟨hθ, le_max_left θ M₀, fun {x} hx ↦ ⟨hell_pt x (hWΩ' hx), fun η ξ ↦ by
      have hnb : ‖matrixBilinearForm (a x)‖ ≤ Lam :=
        (hM₀ ⟨x, subset_closure hx, rfl⟩).trans (le_max_right θ M₀)
      simpa only [matrixBilinearForm_apply, Real.norm_eq_abs] using
        ((matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnb (norm_nonneg η))
            (norm_nonneg ξ))⟩⟩
  have hKW : LocallyLipschitzOn (W : Set (EuclideanSpace ℝ ι))
      fun x ↦ matrixBilinearForm (a x) :=
    locallyLipschitzOn_matrixBilinearForm_of_contDiffOn W.isOpen fun i j ↦ (ha i j).mono hWΩ'
  have hμW : mu.restrict (W : Set (EuclideanSpace ℝ ι)) ≤ mu.restrict Omega :=
    Measure.restrict_mono (SetLike.coe_subset_coe.mpr hWΩ') le_rfl
  obtain ⟨C, hC0, hEst⟩ := interior_h2_estimate_of_locallyLipschitzOn haW hKW
    (hb.mono_measure hμW) (hc.mono_measure hμW) hV hVW
  refine ⟨C, hC0, fun f u hu ↦ ?_⟩
  have hfW_mem : MemLp f 2 (mu.restrict W) := (Lp.memLp f).mono_measure hμW
  let fW : Lp ℝ 2 (mu.restrict W) := hfW_mem.toLp f
  have huW : ∀ φ : 𝓓(W, ℝ), energyFormH1 a b c (W1p.restrictL hWΩ' u)
      (W1p.ofTestFunctionₗ mu W 2 φ) = ∫ x in W, fW x * φ x ∂mu := fun φ ↦
    (energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral hWΩ' hu φ).trans
      (integral_congr_ae (hfW_mem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx]))
  obtain ⟨U, hU_lo, hU_n⟩ := hEst fW (W1p.restrictL hWΩ' u) huW
  refine ⟨U, hU_lo.trans (W1p.restrictL_restrictL hWΩ' hVW' u), hU_n.trans ?_⟩
  have hfW_le : ‖fW‖ ≤ ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hfW_mem.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμW)
  have huW_le : ‖W1p.value (W1p.restrictL hWΩ' u)‖ ≤ ‖W1p.value u‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (W1p.value_restrictL_ae hWΩ' u)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ hμW)
  exact mul_le_mul_of_nonneg_left (add_le_add hfW_le huW_le) hC0

end InteriorH2

end EllipticPDE
