/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Renyi.Salicru
public import PaperLib.InformationTheory.Divergence.TsallisDivergence.DeformedLogExp

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tsallis Relative Entropy, Escort Densities, Chain Rules, and $L^1$-Lipschitz Continuity

Measure-theoretic calculus of Tsallis relative entropy (density divergence) $D_r(p \Vert q)$ on
general measure spaces, geometry of the $L^1$ probability-density simplex $\mathcal{D}(\mu)$,
power-integral representations and normalized escort densities $\tilde{p}_r$, Gibbs nonnegativity
and almost-everywhere faithfulness, the escort conditional chain rule and product-density
pseudo-additivity on $\sigma$-finite product spaces, envelope-bounded $L^1$-Lipschitz continuity
for $r > 1$, and explicit discrete and Lebesgue benchmark evaluations.

## Main definitions

- `PaperLib.InformationTheory.probDensitySimplex`: the $L^1(\mu)$ probability-density simplex
  $\mathcal{D}(\mu)$.
- `PaperLib.InformationTheory.IsDensityAC`: density-level absolute continuity $p \ll_\mu q$.
- `PaperLib.InformationTheory.densityTsallisDiv`: Tsallis relative entropy $D_r(p \Vert q)$ of
  order $r \in \mathbb{R}$.
- `PaperLib.InformationTheory.condDensityTsallisDiv`: total conditional Tsallis divergence
  $D_r^{\mathrm{cond}}(p(\cdot \mid \cdot) \Vert q_V \mid p_Z)$.
- `PaperLib.InformationTheory.escortDensity`: normalized escort density $\tilde{p}_r$ of order
  $r \in \mathbb{R}$.

## Main results

- `PaperLib.InformationTheory.IsProbDensity.of_integrable`,
  `PaperLib.InformationTheory.isProbDensity_iff_integrable`,
  `PaperLib.InformationTheory.IsProbDensity.aestronglyMeasurable`,
  `PaperLib.InformationTheory.IsProbDensity.convex_combo`,
  `PaperLib.InformationTheory.IsProbDensity.integral_abs_eq_one`.
- `PaperLib.InformationTheory.probDensitySimplex_def`,
  `PaperLib.InformationTheory.mem_probDensitySimplex_iff`,
  `PaperLib.InformationTheory.IsProbDensity.memLp_one`,
  `PaperLib.InformationTheory.IsProbDensity.toLp_mem_probDensitySimplex`,
  `PaperLib.InformationTheory.isProbDensity_of_mem_probDensitySimplex`,
  `PaperLib.InformationTheory.convex_probDensitySimplex`,
  `PaperLib.InformationTheory.isClosed_probDensitySimplex`,
  `PaperLib.InformationTheory.norm_eq_one_of_mem_probDensitySimplex`,
  `PaperLib.InformationTheory.dist_le_two_of_mem_probDensitySimplex`,
  `PaperLib.InformationTheory.integral_abs_sub_le_two`.
- `PaperLib.InformationTheory.isDensityAC_def`, `PaperLib.InformationTheory.isDensityAC_iff`,
  `PaperLib.InformationTheory.IsDensityAC.refl`, `PaperLib.InformationTheory.IsDensityAC.trans`,
  `PaperLib.InformationTheory.IsDensityAC.congr_ae`,
  `PaperLib.InformationTheory.isDensityAC_of_ae_le_mul`.
- `PaperLib.InformationTheory.densityTsallisDiv_def`,
  `PaperLib.InformationTheory.densityTsallisDiv_self`,
  `PaperLib.InformationTheory.densityTsallisDiv_one`,
  `PaperLib.InformationTheory.densityTsallisDiv_one_eq_densityRelEntropy`,
  `PaperLib.InformationTheory.densityTsallisDiv_congr_ae`,
  `PaperLib.InformationTheory.condDensityTsallisDiv_def`,
  `PaperLib.InformationTheory.condDensityTsallisDiv_self`,
  `PaperLib.InformationTheory.escortDensity_def`,
  `PaperLib.InformationTheory.escortDensity_one`, `PaperLib.InformationTheory.escortDensity_self`.
- `PaperLib.InformationTheory.integrable_mul_tsallisLog_iff_integrable_mul_rpow`,
  `PaperLib.InformationTheory.densityTsallisDiv_eq_integral_mul_rpow_sub_one_div`,
  `PaperLib.InformationTheory.densityTsallisDiv_eq_integral_div_rpow_sub_one_div`,
  `PaperLib.InformationTheory.one_add_sub_one_mul_densityTsallisDiv_eq_integral`,
  `PaperLib.InformationTheory.one_add_sub_one_mul_densityTsallisDiv_pos`,
  `PaperLib.InformationTheory.isProbDensity_escortDensity`,
  `PaperLib.InformationTheory.isDensityAC_escortDensity`,
  `PaperLib.InformationTheory.densityTsallisDiv_eq_integral_tsallisGen_sub`,
  `PaperLib.InformationTheory.densityTsallisDiv_nonneg`,
  `PaperLib.InformationTheory.densityTsallisDiv_eq_zero_iff`.
- `PaperLib.InformationTheory.isProbDensity_prod_cond`,
  `PaperLib.InformationTheory.isDensityAC_prod_cond`,
  `PaperLib.InformationTheory.integrable_prod_cond_mul_tsallisLog`,
  `PaperLib.InformationTheory.densityTsallisDiv_prod_cond_eq_add_integral`,
  `PaperLib.InformationTheory.densityTsallisDiv_prod_cond_eq_escort`,
  `PaperLib.InformationTheory.densityTsallisDiv_prod_channel_eq_escort`,
  `PaperLib.InformationTheory.densityTsallisDiv_prod_channel_of_ae_eq`,
  `PaperLib.InformationTheory.densityTsallisDiv_one_prod_cond_eq`,
  `PaperLib.InformationTheory.isProbDensity_prod_mul`,
  `PaperLib.InformationTheory.isDensityAC_prod_mul`,
  `PaperLib.InformationTheory.integrable_prod_mul_tsallisLog`,
  `PaperLib.InformationTheory.densityTsallisDiv_prod_mul`.
- `PaperLib.InformationTheory.one_le_of_isProbDensity_of_ae_le_mul`,
  `PaperLib.InformationTheory.integrable_mul_tsallisLog_of_ae_le_mul`,
  `PaperLib.InformationTheory.densityTsallisDiv_le_of_ae_le_mul`,
  `PaperLib.InformationTheory.abs_densityTsallisDiv_sub_le_mul_integral_abs_sub`,
  `PaperLib.InformationTheory.continuousOn_densityTsallisDiv_probDensitySimplex_le`,
  `PaperLib.InformationTheory.densityTsallisDiv_two_bool_count_benchmark`,
  `PaperLib.InformationTheory.densityTsallisDiv_two_volume_indicator_benchmark`.

## References

- Constantino Tsallis, "Possible generalization of Boltzmann-Gibbs statistics",
  *Journal of Statistical Physics* **52** (1988), 479–487, `doi:10.1007/bf01016429`.
- Shigeru Furuichi, Kenjiro Yanagi, and Ken Kuriyama, "Fundamental properties of Tsallis
  relative entropy", *Journal of Mathematical Physics* **45** (2004), 4868–4877,
  `doi:10.1063/1.1805729`.
- Shun-ichi Amari, *Information Geometry and Its Applications*, Springer, Tokyo, 2016,
  `doi:10.1007/978-4-431-55978-8`.
- Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN `978-3-030-61871-1`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Probability densities, $L^1$ simplex, Tsallis relative entropy, and escort density -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Constructs `InformationTheory.IsProbDensity` directly from `μ`-integrability, almost-everywhere
nonnegativity, and unit integral. -/
theorem IsProbDensity.of_integrable {p : Ω → ℝ} (hp_int : Integrable p μ)
    (hp_nn : ∀ᵐ x ∂μ, 0 ≤ p x) (hp_one : ∫ x, p x ∂μ = 1) : IsProbDensity μ p :=
  isProbDensity_iff.mpr ⟨hp_int.aemeasurable, hp_nn, hp_int, hp_one⟩

/-- Characterization of `InformationTheory.IsProbDensity` via `Integrable`, almost-everywhere
nonnegativity, and unit integral. -/
theorem isProbDensity_iff_integrable {p : Ω → ℝ} :
    IsProbDensity μ p ↔ Integrable p μ ∧ (∀ᵐ x ∂μ, 0 ≤ p x) ∧ ∫ x, p x ∂μ = 1 :=
  ⟨fun hp ↦ ⟨hp.integrable, hp.ae_nonneg, hp.integral_eq_one⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ IsProbDensity.of_integrable h₁ h₂ h₃⟩

/-- Every `μ`-probability density is almost-everywhere strongly measurable. -/
theorem IsProbDensity.aestronglyMeasurable {p : Ω → ℝ} (hp : IsProbDensity μ p) :
    AEStronglyMeasurable p μ := hp.integrable.aestronglyMeasurable

/-- Convex combinations of `μ`-probability densities are `μ`-probability densities. -/
theorem IsProbDensity.convex_combo {p q : Ω → ℝ} {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) :
    IsProbDensity μ (fun x ↦ θ * p x + (1 - θ) * q x) := by
  refine IsProbDensity.of_integrable
    ((hp.integrable.const_mul θ).add (hq.integrable.const_mul (1 - θ))) ?_ ?_
  · filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
    exact add_nonneg (mul_nonneg hθ₀ hpx) (mul_nonneg (sub_nonneg.mpr hθ₁) hqx)
  · rw [integral_add (hp.integrable.const_mul θ) (hq.integrable.const_mul (1 - θ)),
      integral_const_mul, integral_const_mul, hp.integral_eq_one, hq.integral_eq_one]; ring

/-- The $L^1(\mu)$ integral of $|p|$ equals $1$ for any `μ`-probability density $p$. -/
theorem IsProbDensity.integral_abs_eq_one {p : Ω → ℝ} (hp : IsProbDensity μ p) :
    ∫ x, |p x| ∂μ = 1 := by
  rw [integral_congr_ae (hp.ae_nonneg.mono fun _ hx ↦ abs_of_nonneg hx), hp.integral_eq_one]

/-- The $L^1(\mu)$ probability-density simplex $\mathcal{D}(\mu)$ consisting of almost-everywhere
nonnegative elements of `Lp ℝ 1 μ` with unit integral. -/
@[expose] def probDensitySimplex (μ : Measure Ω) : Set (MeasureTheory.Lp ℝ 1 μ) :=
  {f | (∀ᵐ x ∂μ, 0 ≤ f x) ∧ ∫ x, (f x : ℝ) ∂μ = 1}

/-- Definitional unfolding of `PaperLib.InformationTheory.probDensitySimplex`. -/
theorem probDensitySimplex_def (μ : Measure Ω) :
    probDensitySimplex μ = {f | (∀ᵐ x ∂μ, 0 ≤ f x) ∧ ∫ x, (f x : ℝ) ∂μ = 1} := rfl

@[grind =] theorem mem_probDensitySimplex_iff {f : MeasureTheory.Lp ℝ 1 μ} :
    f ∈ probDensitySimplex μ ↔ (∀ᵐ x ∂μ, 0 ≤ f x) ∧ ∫ x, (f x : ℝ) ∂μ = 1 := Iff.rfl

/-- Every `μ`-probability density belongs to `MemLp p 1 μ`. -/
theorem IsProbDensity.memLp_one {p : Ω → ℝ} (hp : IsProbDensity μ p) : MemLp p 1 μ :=
  memLp_one_iff_integrable.mpr hp.integrable

/-- Projection of a `μ`-probability density into `Lp ℝ 1 μ` lies in `probDensitySimplex μ`. -/
theorem IsProbDensity.toLp_mem_probDensitySimplex {p : Ω → ℝ} (hp : IsProbDensity μ p) :
    (IsProbDensity.memLp_one hp).toLp p ∈ probDensitySimplex μ := by
  have hcoe := (IsProbDensity.memLp_one hp).coeFn_toLp
  exact ⟨hp.ae_nonneg.mp (hcoe.mono fun _ hcx hpx ↦ hcx.symm ▸ hpx),
    (integral_congr_ae hcoe).trans hp.integral_eq_one⟩

/-- Any representative of an element of `probDensitySimplex μ` is a `μ`-probability density. -/
theorem isProbDensity_of_mem_probDensitySimplex {f : MeasureTheory.Lp ℝ 1 μ}
    (hf : f ∈ probDensitySimplex μ) : IsProbDensity μ f :=
  IsProbDensity.of_integrable (L1.integrable_coeFn f) hf.1 hf.2

/-- Density-level absolute continuity $p \ll_\mu q$: for $\mu$-almost every $x$, $q(x) = 0$ implies
$p(x) = 0$. -/
@[expose] def IsDensityAC (μ : Measure Ω) (p q : Ω → ℝ) : Prop := ∀ᵐ x ∂μ, q x = 0 → p x = 0

/-- Definitional unfolding of `PaperLib.InformationTheory.IsDensityAC`. -/
theorem isDensityAC_def (μ : Measure Ω) (p q : Ω → ℝ) :
    IsDensityAC μ p q ↔ ∀ᵐ x ∂μ, q x = 0 → p x = 0 := Iff.rfl

@[grind =] theorem isDensityAC_iff {p q : Ω → ℝ} :
    IsDensityAC μ p q ↔ ∀ᵐ x ∂μ, q x = 0 → p x = 0 := Iff.rfl

/-- Density-level absolute continuity is reflexive. -/
@[refl] theorem IsDensityAC.refl (μ : Measure Ω) (p : Ω → ℝ) : IsDensityAC μ p p :=
  ae_of_all μ fun _ h ↦ h

/-- Density-level absolute continuity is transitive. -/
theorem IsDensityAC.trans {p q w : Ω → ℝ} (hpq : IsDensityAC μ p q) (hqw : IsDensityAC μ q w) :
    IsDensityAC μ p w := by filter_upwards [hpq, hqw] with _ h₁ h₂ hw₀ using h₁ (h₂ hw₀)

/-- Density-level absolute continuity respects `μ`-almost-everywhere equality in both arguments. -/
theorem IsDensityAC.congr_ae {p₁ p₂ q₁ q₂ : Ω → ℝ} (h : IsDensityAC μ p₁ q₁)
    (hp : p₁ =ᵐ[μ] p₂) (hq : q₁ =ᵐ[μ] q₂) : IsDensityAC μ p₂ q₂ := by
  filter_upwards [h, hp, hq] with _ hx hpx hqx hq₂ using hpx ▸ hx (hqx.trans hq₂)

/-- Envelope domination $0 \le p \le M q$ ($\mu$-a.e.) implies $p \ll_\mu q$. -/
theorem isDensityAC_of_ae_le_mul {p q : Ω → ℝ} {M : ℝ} (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hdom : ∀ᵐ x ∂μ, p x ≤ M * q x) : IsDensityAC μ p q := by
  filter_upwards [hp, hdom] with x hpx hle hqx using le_antisymm (by simpa [hqx] using hle) hpx

/-- The Tsallis relative entropy (density divergence) $D_r(p \Vert q) =
\int p(x) \ln_r(p(x) / q(x))\,\mathrm{d}\mu(x)$ of real order $r \in \mathbb{R}$. -/
def densityTsallisDiv (μ : Measure Ω) (r : ℝ) (p q : Ω → ℝ) : ℝ :=
  ∫ x, p x * tsallisLog r (p x / q x) ∂μ

/-- Definitional unfolding of `PaperLib.InformationTheory.densityTsallisDiv`. -/
theorem densityTsallisDiv_def (μ : Measure Ω) (r : ℝ) (p q : Ω → ℝ) :
    densityTsallisDiv μ r p q = ∫ x, p x * tsallisLog r (p x / q x) ∂μ := by rfl

@[simp, grind =] theorem densityTsallisDiv_self (μ : Measure Ω) (r : ℝ) (p : Ω → ℝ) :
    densityTsallisDiv μ r p p = 0 := by
  rw [densityTsallisDiv_def]
  have hzero : (fun x ↦ p x * tsallisLog r (p x / p x)) = fun _ ↦ (0 : ℝ) := by
    ext x; by_cases hp : p x = 0 <;> simp [hp]
  rw [hzero, integral_zero]

@[simp, grind =] theorem densityTsallisDiv_one (μ : Measure Ω) (p q : Ω → ℝ) :
    densityTsallisDiv μ 1 p q = ∫ x, p x * Real.log (p x / q x) ∂μ := by
  simp [densityTsallisDiv_def]

/-- At $r = 1$, `densityTsallisDiv` agrees with `InformationTheory.densityRelEntropy`. -/
theorem densityTsallisDiv_one_eq_densityRelEntropy (μ : Measure Ω) (p q : Ω → ℝ) :
    densityTsallisDiv μ 1 p q = densityRelEntropy μ p q := by
  rw [densityTsallisDiv_one, densityRelEntropy_def]

/-- `densityTsallisDiv` respects `μ`-almost-everywhere equality of densities. -/
theorem densityTsallisDiv_congr_ae {r : ℝ} {p₁ p₂ q₁ q₂ : Ω → ℝ}
    (hp : p₁ =ᵐ[μ] p₂) (hq : q₁ =ᵐ[μ] q₂) :
    densityTsallisDiv μ r p₁ q₁ = densityTsallisDiv μ r p₂ q₂ := by
  rw [densityTsallisDiv_def, densityTsallisDiv_def]
  exact integral_congr_ae (by filter_upwards [hp, hq] with _ hpx hqx; rw [hpx, hqx])

/-- Total conditional Tsallis divergence
$D_r^{\mathrm{cond}}(p(\cdot \mid \cdot) \Vert q_V \mid p_Z) =
\int p_Z(z) D_r(p(\cdot \mid z) \Vert q_V)\,\mathrm{d}\mu_2(z)$. -/
def condDensityTsallisDiv {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (r : ℝ)
    (pCond : Ω₁ → Ω₂ → ℝ) (qV : Ω₁ → ℝ) (pZ : Ω₂ → ℝ) : ℝ :=
  ∫ z, pZ z * densityTsallisDiv μ₁ r (fun v ↦ pCond v z) qV ∂μ₂

/-- Definitional unfolding of `PaperLib.InformationTheory.condDensityTsallisDiv`. -/
theorem condDensityTsallisDiv_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (r : ℝ)
    (pCond : Ω₁ → Ω₂ → ℝ) (qV : Ω₁ → ℝ) (pZ : Ω₂ → ℝ) :
    condDensityTsallisDiv μ₁ μ₂ r pCond qV pZ =
      ∫ z, pZ z * densityTsallisDiv μ₁ r (fun v ↦ pCond v z) qV ∂μ₂ := by rfl

@[simp, grind =] theorem condDensityTsallisDiv_self {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (r : ℝ) (qV : Ω₁ → ℝ) (pZ : Ω₂ → ℝ) :
    condDensityTsallisDiv μ₁ μ₂ r (fun v _ ↦ qV v) qV pZ = 0 := by simp [condDensityTsallisDiv_def]

/-- Normalized escort density $\tilde{p}_r(x) =
p(x)(p(x)/q(x))^{r - 1} / (1 + (r - 1) D_r(p \Vert q))$ of order $r \in \mathbb{R}$. -/
def escortDensity (μ : Measure Ω) (r : ℝ) (p q : Ω → ℝ) (x : Ω) : ℝ :=
  p x * (p x / q x) ^ (r - 1) / (1 + (r - 1) * densityTsallisDiv μ r p q)

/-- Definitional unfolding of `PaperLib.InformationTheory.escortDensity`. -/
theorem escortDensity_def (μ : Measure Ω) (r : ℝ) (p q : Ω → ℝ) (x : Ω) :
    escortDensity μ r p q x =
      p x * (p x / q x) ^ (r - 1) / (1 + (r - 1) * densityTsallisDiv μ r p q) := by rfl

@[simp, grind =] theorem escortDensity_one (μ : Measure Ω) (p q : Ω → ℝ) (x : Ω) :
    escortDensity μ 1 p q x = p x := by simp [escortDensity_def]

@[simp, grind =] theorem escortDensity_self (μ : Measure Ω) (r : ℝ) (p : Ω → ℝ) (x : Ω) :
    escortDensity μ r p p x = p x := by
  rw [escortDensity_def, densityTsallisDiv_self, mul_zero, add_zero, div_one]
  by_cases hp : p x = 0 <;> simp [hp]

end Definitions

/-! ### 2. Simplex geometry, power-integral formulas, escort normalization, and Gibbs inequality -/

section SimplexAndGibbs

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The $L^1(\mu)$ probability-density simplex `probDensitySimplex μ` is convex over `ℝ`. -/
theorem convex_probDensitySimplex (μ : Measure Ω) : Convex ℝ (probDensitySimplex μ) := by
  intro f hf g hg a b ha hb hab
  rw [mem_probDensitySimplex_iff] at hf hg ⊢
  have hlin : ((a • f + b • g : MeasureTheory.Lp ℝ 1 μ) : Ω → ℝ) =ᵐ[μ]
      fun x ↦ a * f x + b * g x := by
    filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g] with
      x hx hxf hxg
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hxf hxg
    rw [hx, hxf, hxg]
  refine ⟨?_, ?_⟩
  · filter_upwards [hlin, hf.1, hg.1] with x hx hfx hgx
    rw [hx]; exact add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hgx)
  · rw [integral_congr_ae hlin,
      integral_add ((L1.integrable_coeFn f).const_mul a) ((L1.integrable_coeFn g).const_mul b),
      integral_const_mul, integral_const_mul, hf.2, hg.2, mul_one, mul_one, hab]

/-- The $L^1(\mu)$ probability-density simplex `probDensitySimplex μ` is closed in `Lp ℝ 1 μ`. -/
theorem isClosed_probDensitySimplex (μ : Measure Ω) : IsClosed (probDensitySimplex μ) := by
  have heq : probDensitySimplex μ =
      Set.Ici (0 : MeasureTheory.Lp ℝ 1 μ) ∩ {f | ∫ x, (f x : ℝ) ∂μ = 1} := by
    ext f
    simp only [mem_probDensitySimplex_iff, Set.mem_inter_iff, Set.mem_Ici, Set.mem_ofPred_eq,
      ← Lp.coeFn_nonneg]
    rfl
  rw [heq]
  exact isClosed_Ici.inter (isClosed_eq MeasureTheory.continuous_integral continuous_const)

/-- Every element of `probDensitySimplex μ` has unit $L^1(\mu)$ norm. -/
theorem norm_eq_one_of_mem_probDensitySimplex {f : MeasureTheory.Lp ℝ 1 μ}
    (hf : f ∈ probDensitySimplex μ) : ‖f‖ = 1 := by
  rw [L1.norm_eq_integral_norm,
    integral_congr_ae (hf.1.mono fun _ hx ↦ Real.norm_of_nonneg hx), hf.2]

/-- Any two elements of `probDensitySimplex μ` lie at $L^1(\mu)$ distance at most $2$. -/
theorem dist_le_two_of_mem_probDensitySimplex {f g : MeasureTheory.Lp ℝ 1 μ}
    (hf : f ∈ probDensitySimplex μ) (hg : g ∈ probDensitySimplex μ) : dist f g ≤ 2 := by
  rw [dist_eq_norm]
  calc ‖f - g‖ ≤ ‖f‖ + ‖g‖ := norm_sub_le f g
    _ = 1 + 1 := by
      rw [norm_eq_one_of_mem_probDensitySimplex hf, norm_eq_one_of_mem_probDensitySimplex hg]
    _ = 2 := by norm_num

/-- Total-variation diameter bound $\int |f - g|\,\mathrm{d}\mu \le 2$ for `μ`-probability
densities. -/
theorem integral_abs_sub_le_two {f g : Ω → ℝ} (hf : IsProbDensity μ f)
    (hg : IsProbDensity μ g) : ∫ x, |f x - g x| ∂μ ≤ 2 := by
  calc ∫ x, |f x - g x| ∂μ
      ≤ ∫ x, (|f x| + |g x|) ∂μ :=
        integral_mono (hf.integrable.sub hg.integrable).abs
          (hf.integrable.abs.add hg.integrable.abs) fun x ↦ abs_sub (f x) (g x)
    _ = (∫ x, |f x| ∂μ) + ∫ x, |g x| ∂μ := integral_add hf.integrable.abs hg.integrable.abs
    _ = 1 + 1 := by
      rw [IsProbDensity.integral_abs_eq_one hf, IsProbDensity.integral_abs_eq_one hg]
    _ = 2 := by norm_num

private lemma mul_tsallisLog_eq_sub_div {r : ℝ} (hr : r ≠ 1) (a b : ℝ) :
    a * tsallisLog r (a / b) = (a * (a / b) ^ (r - 1) - a) / (r - 1) := by
  rw [tsallisLog_of_ne_one hr]; ring

/-- For $r \ne 1$ and an integrable function $p$, $x \mapsto p(x)\ln_r(p(x)/q(x))$ is
$\mu$-integrable if and only if $x \mapsto p(x)(p(x)/q(x))^{r - 1}$ is $\mu$-integrable. -/
theorem integrable_mul_tsallisLog_iff_integrable_mul_rpow {r : ℝ} (hr : r ≠ 1) {p q : Ω → ℝ}
    (hp : Integrable p μ) :
    Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ ↔
      Integrable (fun x ↦ p x * (p x / q x) ^ (r - 1)) μ := by
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlin : (fun x ↦ p x * (p x / q x) ^ (r - 1)) =
        fun x ↦ (r - 1) * (p x * tsallisLog r (p x / q x)) + p x := by
      ext x; rw [mul_tsallisLog_eq_sub_div hr, mul_div_cancel₀ _ hne, sub_add_cancel]
    rw [hlin]; exact (h.const_mul (r - 1)).add hp
  · rw [show (fun x ↦ p x * tsallisLog r (p x / q x)) =
        fun x ↦ (p x * (p x / q x) ^ (r - 1) - p x) / (r - 1) from
        funext fun x ↦ mul_tsallisLog_eq_sub_div hr (p x) (q x)]
    exact (h.sub hp).div_const (r - 1)

/-- Power-integral representation $D_r(p \Vert q) = (\int p (p / q)^{r - 1}\,\mathrm{d}\mu - 1) /
(r - 1)$ for $r \ne 1$ and $p \in \mathcal{D}(\mu)$ when $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem densityTsallisDiv_eq_integral_mul_rpow_sub_one_div {r : ℝ} (hr : r ≠ 1) {p q : Ω → ℝ}
    (hp : IsProbDensity μ p) (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    densityTsallisDiv μ r p q =
      ((∫ x, p x * (p x / q x) ^ (r - 1) ∂μ) - 1) / (r - 1) := by
  have hrpow := (integrable_mul_tsallisLog_iff_integrable_mul_rpow hr hp.integrable).mp hint
  rw [densityTsallisDiv_def, show (fun x ↦ p x * tsallisLog r (p x / q x)) =
      fun x ↦ (p x * (p x / q x) ^ (r - 1) - p x) / (r - 1) from
      funext fun x ↦ mul_tsallisLog_eq_sub_div hr (p x) (q x),
    integral_div, integral_sub hrpow hp.integrable, hp.integral_eq_one]

private lemma mul_rpow_sub_one_ae_eq_div_rpow_mul {r : ℝ} (hr₀ : 0 < r) {p q : Ω → ℝ}
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hac : IsDensityAC μ p q) :
    (fun x ↦ p x * (p x / q x) ^ (r - 1)) =ᵐ[μ] fun x ↦ (p x / q x) ^ r * q x := by
  filter_upwards [hp, hq, hac] with x hpx hqx hacx
  rcases eq_or_lt_of_le hqx with hq0 | hq_pos
  · rw [← hq0, hacx hq0.symm, zero_mul, mul_zero]
  · rcases eq_or_lt_of_le hpx with hp0 | hp_pos
    · rw [← hp0, zero_div, zero_mul, Real.zero_rpow hr₀.ne', zero_mul]
    · have ht : 0 < p x / q x := div_pos hp_pos hq_pos
      calc p x * (p x / q x) ^ (r - 1)
          = ((p x / q x) * q x) * (p x / q x) ^ (r - 1) := by
            rw [div_mul_cancel₀ (p x) hq_pos.ne']
        _ = ((p x / q x) ^ (r - 1) * (p x / q x)) * q x := by ring
        _ = (p x / q x) ^ r * q x := by rw [← Real.rpow_add_one ht.ne', sub_add_cancel]

/-- Likelihood-ratio power representation $D_r(p \Vert q) =
(\int (p / q)^r q\,\mathrm{d}\mu - 1) / (r - 1)$ for $r > 0$ with $r \ne 1$, $p, q \in
\mathcal{D}(\mu)$, $p \ll_\mu q$, and $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem densityTsallisDiv_eq_integral_div_rpow_sub_one_div {r : ℝ} (hr₀ : 0 < r) (hr : r ≠ 1)
    {p q : Ω → ℝ} (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    densityTsallisDiv μ r p q = ((∫ x, (p x / q x) ^ r * q x ∂μ) - 1) / (r - 1) := by
  rw [densityTsallisDiv_eq_integral_mul_rpow_sub_one_div hr hp hint,
    integral_congr_ae (mul_rpow_sub_one_ae_eq_div_rpow_mul hr₀ hp.ae_nonneg hq.ae_nonneg hac)]

/-- Escort partition identity $1 + (r - 1) D_r(p \Vert q) = \int p (p / q)^{r - 1}\,\mathrm{d}\mu$
for every $r \in \mathbb{R}$ when $p \in \mathcal{D}(\mu)$ and $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem one_add_sub_one_mul_densityTsallisDiv_eq_integral {r : ℝ} {p q : Ω → ℝ}
    (hp : IsProbDensity μ p) (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    1 + (r - 1) * densityTsallisDiv μ r p q = ∫ x, p x * (p x / q x) ^ (r - 1) ∂μ := by
  rcases eq_or_ne r 1 with rfl | hr
  · simp [hp.integral_eq_one]
  · rw [densityTsallisDiv_eq_integral_mul_rpow_sub_one_div hr hp hint,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hr)]
    ring

private lemma integrable_mul_rpow_of_integrable_mul_tsallisLog {r : ℝ} {p q : Ω → ℝ}
    (hp : Integrable p μ) (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    Integrable (fun x ↦ p x * (p x / q x) ^ (r - 1)) μ := by
  rcases eq_or_ne r 1 with rfl | hr
  · simpa using hp
  · exact (integrable_mul_tsallisLog_iff_integrable_mul_rpow hr hp).mp hint

/-- Unconditional strict positivity $1 + (r - 1) D_r(p \Vert q) > 0$ for any $r \in \mathbb{R}$
(including $0 < r < 1$, $r = 1$, and $r > 1$) whenever $p, q \in \mathcal{D}(\mu)$, $p \ll_\mu q$,
and $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem one_add_sub_one_mul_densityTsallisDiv_pos {r : ℝ} {p q : Ω → ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    0 < 1 + (r - 1) * densityTsallisDiv μ r p q := by
  rw [one_add_sub_one_mul_densityTsallisDiv_eq_integral hp hint]
  have hrpow := integrable_mul_rpow_of_integrable_mul_tsallisLog hp.integrable hint
  have hnn : ∀ᵐ x ∂μ, 0 ≤ p x * (p x / q x) ^ (r - 1) := by
    filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
    exact mul_nonneg hpx (Real.rpow_nonneg (div_nonneg hpx hqx) _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun h0 ↦ ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnn hrpow).mp h0.symm
  have hp0 : p =ᵐ[μ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hae0, hp.ae_nonneg, hq.ae_nonneg, hac] with x hx hpx hqx hacx
    by_contra hp_ne
    have hp_pos : 0 < p x := lt_of_le_of_ne hpx (Ne.symm hp_ne)
    have hq_pos : 0 < q x := lt_of_le_of_ne hqx fun hq0 ↦ hp_ne (hacx hq0.symm)
    exact (mul_pos hp_pos (Real.rpow_pos_of_pos (div_pos hp_pos hq_pos) _)).ne' hx
  have h1 := hp.integral_eq_one
  rw [integral_congr_ae hp0, integral_zero] at h1
  exact zero_ne_one h1

/-- The normalized escort density $\tilde{p}_r$ is a `μ`-probability density whenever
$p, q \in \mathcal{D}(\mu)$, $p \ll_\mu q$, and $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem isProbDensity_escortDensity {r : ℝ} {p q : Ω → ℝ} (hp : IsProbDensity μ p)
    (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    IsProbDensity μ (escortDensity μ r p q) := by
  have hpos := one_add_sub_one_mul_densityTsallisDiv_pos hp hq hac hint
  have hrpow := integrable_mul_rpow_of_integrable_mul_tsallisLog hp.integrable hint
  have heq : escortDensity μ r p q =
      fun x ↦ p x * (p x / q x) ^ (r - 1) / (1 + (r - 1) * densityTsallisDiv μ r p q) :=
    funext (escortDensity_def μ r p q)
  refine IsProbDensity.of_integrable (heq ▸ hrpow.div_const _) ?_ ?_
  · filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
    rw [escortDensity_def]
    exact div_nonneg (mul_nonneg hpx (Real.rpow_nonneg (div_nonneg hpx hqx) _)) hpos.le
  · rw [heq, integral_div, ← one_add_sub_one_mul_densityTsallisDiv_eq_integral hp hint,
      div_self hpos.ne']

/-- Whenever $p \ll_\mu q$, the escort density satisfies $\tilde{p}_r \ll_\mu q$. -/
theorem isDensityAC_escortDensity {r : ℝ} {p q : Ω → ℝ} (hac : IsDensityAC μ p q) :
    IsDensityAC μ (escortDensity μ r p q) q := by
  filter_upwards [hac] with x hacx hqx
  rw [escortDensity_def, hacx hqx, zero_mul, zero_div]

private lemma tsallisGen_sub_mul_ae_eq {r : ℝ} {p q : Ω → ℝ} (hac : IsDensityAC μ p q) :
    (fun x ↦ (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x) =ᵐ[μ]
      fun x ↦ p x * tsallisLog r (p x / q x) - p x + q x := by
  filter_upwards [hac] with x hacx
  by_cases hq0 : q x = 0
  · simp [hq0, hacx hq0]
  · rw [tsallisGen_def, sub_mul, sub_mul, one_mul, mul_right_comm (p x / q x),
      div_mul_cancel₀ (p x) hq0]
    ring

/-- Bregman supporting-line representation
$D_r(p \Vert q) = \int [g_r(p / q) - (p / q - 1)] q\,\mathrm{d}\mu$ for $p, q \in
\mathcal{D}(\mu)$ with $p \ll_\mu q$ and $p \ln_r(p / q) \in L^1(\mu)$. -/
theorem densityTsallisDiv_eq_integral_tsallisGen_sub {r : ℝ} {p q : Ω → ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    densityTsallisDiv μ r p q =
      ∫ x, (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x ∂μ := by
  have hsub : Integrable (fun x ↦ p x * tsallisLog r (p x / q x) - p x) μ := hint.sub hp.integrable
  rw [integral_congr_ae (tsallisGen_sub_mul_ae_eq hac), integral_add hsub hq.integrable,
    integral_sub hint hp.integrable, hp.integral_eq_one, hq.integral_eq_one,
    ← densityTsallisDiv_def]
  ring

/-- **Gibbs nonnegativity of Tsallis relative entropy**: for $r > 0$ and $p, q \in
\mathcal{D}(\mu)$ with $p \ll_\mu q$ and $p \ln_r(p / q) \in L^1(\mu)$, $D_r(p \Vert q) \ge 0$. -/
theorem densityTsallisDiv_nonneg {r : ℝ} (hr : 0 < r) {p q : Ω → ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    0 ≤ densityTsallisDiv μ r p q := by
  rw [densityTsallisDiv_eq_integral_tsallisGen_sub hp hq hac hint]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
  exact mul_nonneg (tsallisGen_sub_sub_one_nonneg hr (div_nonneg hpx hqx)) hqx

/-- **Faithfulness of Tsallis relative entropy**: for $r > 0$ and $p, q \in \mathcal{D}(\mu)$
with $p \ll_\mu q$ and $p \ln_r(p / q) \in L^1(\mu)$, $D_r(p \Vert q) = 0$ holds if and only if
$p = q$ $\mu$-almost everywhere. -/
theorem densityTsallisDiv_eq_zero_iff {r : ℝ} (hr : 0 < r) {p q : Ω → ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hac : IsDensityAC μ p q)
    (hint : Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ) :
    densityTsallisDiv μ r p q = 0 ↔ p =ᵐ[μ] q := by
  refine ⟨fun hzero ↦ ?_, fun hae ↦ ?_⟩
  · rw [densityTsallisDiv_eq_integral_tsallisGen_sub hp hq hac hint] at hzero
    have hsub : Integrable (fun x ↦ p x * tsallisLog r (p x / q x) - p x) μ :=
      hint.sub hp.integrable
    have hg_int : Integrable (fun x ↦ (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x) μ :=
      (hsub.add hq.integrable).congr (tsallisGen_sub_mul_ae_eq hac).symm
    have hg_nn : ∀ᵐ x ∂μ, 0 ≤ (tsallisGen r (p x / q x) - (p x / q x - 1)) * q x := by
      filter_upwards [hp.ae_nonneg, hq.ae_nonneg] with x hpx hqx
      exact mul_nonneg (tsallisGen_sub_sub_one_nonneg hr (div_nonneg hpx hqx)) hqx
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hzero
    filter_upwards [hae0, hp.ae_nonneg, hq.ae_nonneg, hac] with x hx hpx hqx hacx
    by_cases hq0 : q x = 0
    · rw [hq0, hacx hq0]
    · exact (div_eq_one_iff_eq hq0).mp
        ((tsallisGen_sub_sub_one_eq_zero_iff hr (div_nonneg hpx hqx)).mp
          ((mul_eq_zero.mp hx).resolve_right hq0))
  · rw [densityTsallisDiv_congr_ae hae .rfl, densityTsallisDiv_self]

end SimplexAndGibbs

/-! ### 3. Escort conditional chain rule and product-density pseudo-additivity -/

section ChainRule

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
  {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SigmaFinite μ₁] [SigmaFinite μ₂]

private lemma ae_ae_symm_of_ae_prod {P : Ω₁ × Ω₂ → Prop} (h : ∀ᵐ x ∂(μ₁.prod μ₂), P x) :
    ∀ᵐ z ∂μ₂, ∀ᵐ v ∂μ₁, P (v, z) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)

private lemma ae_prod_of_ae_ae_symm {P : Ω₁ → Ω₂ → Prop}
    (hP : MeasurableSet {x : Ω₁ × Ω₂ | P x.1 x.2}) (h : ∀ᵐ z ∂μ₂, ∀ᵐ v ∂μ₁, P v z) :
    ∀ᵐ x ∂(μ₁.prod μ₂), P x.1 x.2 :=
  (Measure.ae_prod_iff_ae_ae hP).mpr ((Measure.ae_ae_comm hP).mpr h)

private lemma ae_prod_mem_of_ae_ae_symm {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {f : Ω₁ × Ω₂ → E} (hf : AEStronglyMeasurable f (μ₁.prod μ₂)) {S : Set E}
    (hS : MeasurableSet S) (h : ∀ᵐ z ∂μ₂, ∀ᵐ v ∂μ₁, f (v, z) ∈ S) :
    ∀ᵐ x ∂(μ₁.prod μ₂), f x ∈ S := by
  have hm_mem : ∀ᵐ z ∂μ₂, ∀ᵐ v ∂μ₁, hf.mk f (v, z) ∈ S := by
    filter_upwards [h, ae_ae_symm_of_ae_prod hf.ae_eq_mk] with z hz hmz
    filter_upwards [hz, hmz] with v hv hmv
    rwa [← hmv]
  filter_upwards [hf.ae_eq_mk,
    ae_prod_of_ae_ae_symm (hf.stronglyMeasurable_mk.measurable hS) hm_mem] with x hx hmx
  rwa [hx]

private lemma integrable_cond_mul_marginal {pCond : Ω₁ → Ω₂ → ℝ} {gZ : Ω₂ → ℝ}
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z)) (hgZ : Integrable gZ μ₂) :
    Integrable (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * gZ x.2) (μ₁.prod μ₂) := by
  have hmeas : AEStronglyMeasurable (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * gZ x.2) (μ₁.prod μ₂) :=
    hpCond_meas.mul hgZ.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff' hmeas]
  refine ⟨hpCond.mono fun z hz ↦ hz.integrable.mul_const (gZ z), hgZ.norm.congr ?_⟩
  filter_upwards [hpCond] with z hz
  have hnorm : (fun v ↦ ‖pCond v z * gZ z‖) = fun v ↦ |pCond v z| * ‖gZ z‖ := by
    ext v; rw [norm_mul, Real.norm_eq_abs]
  rw [hnorm, integral_mul_const, IsProbDensity.integral_abs_eq_one hz, one_mul]

/-- Joint density $p(v, z) = p(v \mid z) p_Z(z)$ is a $(\mu_1 \otimes \mu_2)$-probability density
whenever $p_Z \in \mathcal{D}(\mu_2)$ and $p(\cdot \mid z) \in \mathcal{D}(\mu_1)$ for
$\mu_2$-almost every $z$. -/
theorem isProbDensity_prod_cond {pCond : Ω₁ → Ω₂ → ℝ} {pZ : Ω₂ → ℝ} (hpZ : IsProbDensity μ₂ pZ)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z)) :
    IsProbDensity (μ₁.prod μ₂) (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * pZ x.2) := by
  have hint := integrable_cond_mul_marginal hpCond_meas hpCond hpZ.integrable
  have hnn_cond : ∀ᵐ x ∂(μ₁.prod μ₂), 0 ≤ pCond x.1 x.2 :=
    ae_prod_mem_of_ae_ae_symm hpCond_meas isClosed_Ici.measurableSet
      (hpCond.mono fun _ hz ↦ hz.ae_nonneg)
  refine IsProbDensity.of_integrable hint ?_ ?_
  · filter_upwards [hnn_cond, Measure.quasiMeasurePreserving_snd.ae hpZ.ae_nonneg] with x h₁ h₂
    exact mul_nonneg h₁ h₂
  · rw [integral_prod_symm _ hint]
    have hae : (fun z ↦ ∫ v, pCond v z * pZ z ∂μ₁) =ᵐ[μ₂] pZ := by
      filter_upwards [hpCond] with z hz; rw [integral_mul_const, hz.integral_eq_one, one_mul]
    rw [integral_congr_ae hae, hpZ.integral_eq_one]

/-- Joint absolute continuity $p \ll_{\mu_1 \otimes \mu_2} q$ for $p(v, z) = p(v \mid z) p_Z(z)$
and $q(v, z) = q(v \mid z) q_Z(z)$ under $p_Z \ll_{\mu_2} q_Z$ and fiberwise absolute continuity
on $\{p_Z > 0\}$. -/
theorem isDensityAC_prod_cond {pCond qCond : Ω₁ → Ω₂ → ℝ} {pZ qZ : Ω₂ → ℝ}
    (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ) (hacZ : IsDensityAC μ₂ pZ qZ)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hqCond_meas : AEStronglyMeasurable (Function.uncurry qCond) (μ₁.prod μ₂))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) (fun v ↦ qCond v z)) :
    IsDensityAC (μ₁.prod μ₂) (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * pZ x.2)
      (fun x : Ω₁ × Ω₂ ↦ qCond x.1 x.2 * qZ x.2) := by
  let pair : Ω₁ × Ω₂ → ℝ × ℝ := fun x ↦ (pCond x.1 x.2 * pZ x.2, qCond x.1 x.2 * qZ x.2)
  have hpair_meas : AEStronglyMeasurable pair (μ₁.prod μ₂) :=
    (hpCond_meas.mul (IsProbDensity.aestronglyMeasurable hpZ).comp_snd).prodMk
      (hqCond_meas.mul (IsProbDensity.aestronglyMeasurable hqZ).comp_snd)
  let S : Set (ℝ × ℝ) := {w | w.2 ≠ 0} ∪ {w | w.1 = 0}
  have hS : MeasurableSet S :=
    (isClosed_singleton.preimage continuous_snd).isOpen_compl.measurableSet.union
      (isClosed_singleton.preimage continuous_fst).measurableSet
  have hslice : ∀ᵐ z ∂μ₂, ∀ᵐ v ∂μ₁, pair (v, z) ∈ S := by
    filter_upwards [hpZ.ae_nonneg, hacZ, hacCond] with z hpz hacz hacc
    rcases eq_or_lt_of_le hpz with hpz0 | hpz_pos
    · exact ae_of_all μ₁ fun v ↦ Or.inr (by simp [pair, ← hpz0])
    · have hqz_ne : qZ z ≠ 0 := fun h0 ↦ hpz_pos.ne' (hacz h0)
      filter_upwards [hacc hpz_pos] with v hv
      by_cases hqv : qCond v z * qZ z = 0
      · exact Or.inr (by simp [pair, hv ((mul_eq_zero.mp hqv).resolve_right hqz_ne)])
      · exact Or.inl hqv
  filter_upwards [ae_prod_mem_of_ae_ae_symm hpair_meas hS hslice] with x hx hq0
  exact hx.elim (fun hne ↦ absurd hq0 hne) id

private lemma tsallisLog_mul_eq_add_rpow_mul (r : ℝ) {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    tsallisLog r (u * w) = tsallisLog r w + w ^ (r - 1) * tsallisLog r u := by
  have h1 : 1 + (r - 1) * tsallisLog r w = w ^ (r - 1) := by
    rcases eq_or_ne r 1 with rfl | hr
    · simp
    · exact one_add_sub_one_mul_tsallisLog hr
  calc tsallisLog r (u * w)
      = tsallisLog r w + (1 + (r - 1) * tsallisLog r w) * tsallisLog r u := by
        rw [tsallisLog_mul hu hw]; ring
    _ = tsallisLog r w + w ^ (r - 1) * tsallisLog r u := by rw [h1]

private lemma prod_cond_mul_tsallisLog_ae_eq {r : ℝ} {pCond qCond : Ω₁ → Ω₂ → ℝ}
    {pZ qZ : Ω₂ → ℝ} (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ)
    (hacZ : IsDensityAC μ₂ pZ qZ)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hqCond_meas : AEStronglyMeasurable (Function.uncurry qCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z))
    (hqCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ qCond v z))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) (fun v ↦ qCond v z)) :
    (fun x : Ω₁ × Ω₂ ↦ (pCond x.1 x.2 * pZ x.2) *
        tsallisLog r ((pCond x.1 x.2 * pZ x.2) / (qCond x.1 x.2 * qZ x.2))) =ᵐ[μ₁.prod μ₂]
      fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * (pZ x.2 * tsallisLog r (pZ x.2 / qZ x.2)) +
        pZ x.2 * (pZ x.2 / qZ x.2) ^ (r - 1) *
          (pCond x.1 x.2 * tsallisLog r (pCond x.1 x.2 / qCond x.1 x.2)) := by
  have hp_nn := ae_prod_mem_of_ae_ae_symm hpCond_meas isClosed_Ici.measurableSet
    (hpCond.mono fun _ hz ↦ hz.ae_nonneg)
  have hq_nn := ae_prod_mem_of_ae_ae_symm hqCond_meas isClosed_Ici.measurableSet
    (hqCond.mono fun _ hz ↦ hz.ae_nonneg)
  have hac := isDensityAC_prod_cond hpZ hqZ hacZ hpCond_meas hqCond_meas hacCond
  filter_upwards [hp_nn, hq_nn, Measure.quasiMeasurePreserving_snd.ae hpZ.ae_nonneg,
    Measure.quasiMeasurePreserving_snd.ae hqZ.ae_nonneg, hac] with x hpc hqc hpz hqz hacx
  by_cases hp0 : pCond x.1 x.2 * pZ x.2 = 0
  · rcases mul_eq_zero.mp hp0 with hpc0 | hpz0
    · simp [hpc0]
    · simp [hpz0]
  · have hq0 : qCond x.1 x.2 * qZ x.2 ≠ 0 := fun h ↦ hp0 (hacx h)
    have hpc_pos : 0 < pCond x.1 x.2 := lt_of_le_of_ne hpc (Ne.symm fun h ↦ hp0 (by simp [h]))
    have hpz_pos : 0 < pZ x.2 := lt_of_le_of_ne hpz (Ne.symm fun h ↦ hp0 (by simp [h]))
    have hqc_pos : 0 < qCond x.1 x.2 := lt_of_le_of_ne hqc (Ne.symm fun h ↦ hq0 (by simp [h]))
    have hqz_pos : 0 < qZ x.2 := lt_of_le_of_ne hqz (Ne.symm fun h ↦ hq0 (by simp [h]))
    rw [mul_div_mul_comm,
      tsallisLog_mul_eq_add_rpow_mul r (div_pos hpc_pos hqc_pos) (div_pos hpz_pos hqz_pos)]
    ring

/-- Joint $(\mu_1 \otimes \mu_2)$-integrability of $p \ln_r(p / q)$ under marginal and
escort-weighted conditional integrability. -/
theorem integrable_prod_cond_mul_tsallisLog {r : ℝ} {pCond qCond : Ω₁ → Ω₂ → ℝ} {pZ qZ : Ω₂ → ℝ}
    (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ) (hacZ : IsDensityAC μ₂ pZ qZ)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hqCond_meas : AEStronglyMeasurable (Function.uncurry qCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z))
    (hqCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ qCond v z))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) (fun v ↦ qCond v z))
    (hintZ : Integrable (fun z ↦ pZ z * tsallisLog r (pZ z / qZ z)) μ₂)
    (hintCond : Integrable (fun x : Ω₁ × Ω₂ ↦ pZ x.2 * (pZ x.2 / qZ x.2) ^ (r - 1) *
      (pCond x.1 x.2 * tsallisLog r (pCond x.1 x.2 / qCond x.1 x.2))) (μ₁.prod μ₂)) :
    Integrable (fun x : Ω₁ × Ω₂ ↦ (pCond x.1 x.2 * pZ x.2) *
      tsallisLog r ((pCond x.1 x.2 * pZ x.2) / (qCond x.1 x.2 * qZ x.2))) (μ₁.prod μ₂) :=
  ((integrable_cond_mul_marginal hpCond_meas hpCond hintZ).add hintCond).congr
    (prod_cond_mul_tsallisLog_ae_eq hpZ hqZ hacZ hpCond_meas hqCond_meas hpCond hqCond hacCond).symm

/-- **Power-weighted conditional chain rule for Tsallis relative entropy**:
$D_r(p \Vert q) = D_r(p_Z \Vert q_Z) + \int p_Z(z)(p_Z(z)/q_Z(z))^{r - 1}
D_r(p(\cdot \mid z) \Vert q(\cdot \mid z))\,\mathrm{d}\mu_2(z)$. -/
theorem densityTsallisDiv_prod_cond_eq_add_integral {r : ℝ} {pCond qCond : Ω₁ → Ω₂ → ℝ}
    {pZ qZ : Ω₂ → ℝ} (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ)
    (hacZ : IsDensityAC μ₂ pZ qZ)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hqCond_meas : AEStronglyMeasurable (Function.uncurry qCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z))
    (hqCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ qCond v z))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) (fun v ↦ qCond v z))
    (hintZ : Integrable (fun z ↦ pZ z * tsallisLog r (pZ z / qZ z)) μ₂)
    (hintCond : Integrable (fun x : Ω₁ × Ω₂ ↦ pZ x.2 * (pZ x.2 / qZ x.2) ^ (r - 1) *
      (pCond x.1 x.2 * tsallisLog r (pCond x.1 x.2 / qCond x.1 x.2))) (μ₁.prod μ₂)) :
    densityTsallisDiv (μ₁.prod μ₂) r (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * pZ x.2)
        (fun x : Ω₁ × Ω₂ ↦ qCond x.1 x.2 * qZ x.2) =
      densityTsallisDiv μ₂ r pZ qZ + ∫ z, pZ z * (pZ z / qZ z) ^ (r - 1) *
        densityTsallisDiv μ₁ r (fun v ↦ pCond v z) (fun v ↦ qCond v z) ∂μ₂ := by
  have hF₁ := integrable_cond_mul_marginal hpCond_meas hpCond hintZ
  rw [densityTsallisDiv_def, integral_congr_ae
      (prod_cond_mul_tsallisLog_ae_eq hpZ hqZ hacZ hpCond_meas hqCond_meas hpCond hqCond hacCond),
    integral_add hF₁ hintCond, integral_prod_symm _ hF₁, integral_prod_symm _ hintCond]
  have h₁ : ∫ z, ∫ v, pCond v z * (pZ z * tsallisLog r (pZ z / qZ z)) ∂μ₁ ∂μ₂ =
      densityTsallisDiv μ₂ r pZ qZ := by
    rw [densityTsallisDiv_def]; refine integral_congr_ae ?_
    filter_upwards [hpCond] with z hz; rw [integral_mul_const, hz.integral_eq_one, one_mul]
  have h₂ : ∫ z, ∫ v, pZ z * (pZ z / qZ z) ^ (r - 1) *
        (pCond v z * tsallisLog r (pCond v z / qCond v z)) ∂μ₁ ∂μ₂ =
      ∫ z, pZ z * (pZ z / qZ z) ^ (r - 1) *
        densityTsallisDiv μ₁ r (fun v ↦ pCond v z) (fun v ↦ qCond v z) ∂μ₂ :=
    integral_congr_ae (ae_of_all μ₂ fun _ ↦ by
      dsimp only; rw [integral_const_mul, densityTsallisDiv_def])
  rw [h₁, h₂]

/-- **Escort expectation conditional chain rule for Tsallis relative entropy**:
$D_r(p \Vert q) = \mathbb{E}_{\tilde{p}_{Z,r}}[D_r(p(\cdot \mid Z) \Vert q(\cdot \mid Z))] +
D_r(p_Z \Vert q_Z) + (r - 1) \mathbb{E}_{\tilde{p}_{Z,r}}[D_r(p(\cdot \mid Z) \Vert
q(\cdot \mid Z))] D_r(p_Z \Vert q_Z)$. -/
theorem densityTsallisDiv_prod_cond_eq_escort {r : ℝ} {pCond qCond : Ω₁ → Ω₂ → ℝ} {pZ qZ : Ω₂ → ℝ}
    (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ) (hacZ : IsDensityAC μ₂ pZ qZ)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hqCond_meas : AEStronglyMeasurable (Function.uncurry qCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z))
    (hqCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ qCond v z))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) (fun v ↦ qCond v z))
    (hintZ : Integrable (fun z ↦ pZ z * tsallisLog r (pZ z / qZ z)) μ₂)
    (hintCond : Integrable (fun x : Ω₁ × Ω₂ ↦ pZ x.2 * (pZ x.2 / qZ x.2) ^ (r - 1) *
      (pCond x.1 x.2 * tsallisLog r (pCond x.1 x.2 / qCond x.1 x.2))) (μ₁.prod μ₂)) :
    let E := ∫ z, escortDensity μ₂ r pZ qZ z *
      densityTsallisDiv μ₁ r (fun v ↦ pCond v z) (fun v ↦ qCond v z) ∂μ₂
    densityTsallisDiv (μ₁.prod μ₂) r (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * pZ x.2)
        (fun x : Ω₁ × Ω₂ ↦ qCond x.1 x.2 * qZ x.2) =
      E + densityTsallisDiv μ₂ r pZ qZ + (r - 1) * E * densityTsallisDiv μ₂ r pZ qZ := by
  intro E
  have hpos := one_add_sub_one_mul_densityTsallisDiv_pos hpZ hqZ hacZ hintZ
  rw [densityTsallisDiv_prod_cond_eq_add_integral hpZ hqZ hacZ hpCond_meas hqCond_meas hpCond
    hqCond hacCond hintZ hintCond]
  have hfactor : (fun z ↦ pZ z * (pZ z / qZ z) ^ (r - 1) *
        densityTsallisDiv μ₁ r (fun v ↦ pCond v z) (fun v ↦ qCond v z)) =
      fun z ↦ (1 + (r - 1) * densityTsallisDiv μ₂ r pZ qZ) *
        (escortDensity μ₂ r pZ qZ z *
          densityTsallisDiv μ₁ r (fun v ↦ pCond v z) (fun v ↦ qCond v z)) := by
    ext z; rw [escortDensity_def, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  rw [hfactor, integral_const_mul]
  change densityTsallisDiv μ₂ r pZ qZ + (1 + (r - 1) * densityTsallisDiv μ₂ r pZ qZ) * E =
    E + densityTsallisDiv μ₂ r pZ qZ + (r - 1) * E * densityTsallisDiv μ₂ r pZ qZ
  ring

/-- **Channel-reference specialization** ($q(v, z) = q_V(v) q_Z(z)$):
$D_r(p \Vert q_V \otimes q_Z) = D_r(p_Z \Vert q_Z) + (1 + (r - 1) D_r(p_Z \Vert q_Z))
\int \tilde{p}_{Z,r}(z) D_r(p(\cdot \mid z) \Vert q_V)\,\mathrm{d}\mu_2(z)$. -/
theorem densityTsallisDiv_prod_channel_eq_escort {r : ℝ} {pCond : Ω₁ → Ω₂ → ℝ} {qV : Ω₁ → ℝ}
    {pZ qZ : Ω₂ → ℝ} (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ)
    (hacZ : IsDensityAC μ₂ pZ qZ) (hqV : IsProbDensity μ₁ qV)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) qV)
    (hintZ : Integrable (fun z ↦ pZ z * tsallisLog r (pZ z / qZ z)) μ₂)
    (hintCond : Integrable (fun x : Ω₁ × Ω₂ ↦ pZ x.2 * (pZ x.2 / qZ x.2) ^ (r - 1) *
      (pCond x.1 x.2 * tsallisLog r (pCond x.1 x.2 / qV x.1))) (μ₁.prod μ₂)) :
    densityTsallisDiv (μ₁.prod μ₂) r (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * pZ x.2)
        (fun x : Ω₁ × Ω₂ ↦ qV x.1 * qZ x.2) =
      densityTsallisDiv μ₂ r pZ qZ + (1 + (r - 1) * densityTsallisDiv μ₂ r pZ qZ) *
        ∫ z, escortDensity μ₂ r pZ qZ z *
          densityTsallisDiv μ₁ r (fun v ↦ pCond v z) qV ∂μ₂ := by
  have h := densityTsallisDiv_prod_cond_eq_escort (qCond := fun v _ ↦ qV v) hpZ hqZ hacZ
    hpCond_meas (IsProbDensity.aestronglyMeasurable hqV).comp_fst hpCond
    (ae_of_all μ₂ fun _ ↦ hqV) hacCond hintZ hintCond
  dsimp only at h; rw [h]; ring

/-- When $p_Z = q_Z$ $\mu_2$-almost everywhere, $D_r(p \Vert q_V \otimes q_Z)$ reduces directly to
`condDensityTsallisDiv μ₁ μ₂ r pCond qV pZ`. -/
theorem densityTsallisDiv_prod_channel_of_ae_eq {r : ℝ} {pCond : Ω₁ → Ω₂ → ℝ} {qV : Ω₁ → ℝ}
    {pZ qZ : Ω₂ → ℝ} (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ)
    (hpqZ : pZ =ᵐ[μ₂] qZ) (hqV : IsProbDensity μ₁ qV)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) qV)
    (hintCond : Integrable (fun x : Ω₁ × Ω₂ ↦
      pZ x.2 * (pCond x.1 x.2 * tsallisLog r (pCond x.1 x.2 / qV x.1))) (μ₁.prod μ₂)) :
    densityTsallisDiv (μ₁.prod μ₂) r (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * pZ x.2)
        (fun x : Ω₁ × Ω₂ ↦ qV x.1 * qZ x.2) =
      condDensityTsallisDiv μ₁ μ₂ r pCond qV pZ := by
  have hacZ : IsDensityAC μ₂ pZ qZ := (IsDensityAC.refl μ₂ pZ).congr_ae .rfl hpqZ
  have hintZ : Integrable (fun z ↦ pZ z * tsallisLog r (pZ z / qZ z)) μ₂ := by
    refine (integrable_zero Ω₂ ℝ μ₂).congr ?_
    filter_upwards [hpqZ] with z hz; rw [← hz]; by_cases hp0 : pZ z = 0 <;> simp [hp0]
  have hintCond' : Integrable (fun x : Ω₁ × Ω₂ ↦ pZ x.2 * (pZ x.2 / qZ x.2) ^ (r - 1) *
      (pCond x.1 x.2 * tsallisLog r (pCond x.1 x.2 / qV x.1))) (μ₁.prod μ₂) := by
    refine hintCond.congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hpqZ] with x hx
    rw [← hx]; by_cases hp0 : pZ x.2 = 0 <;> simp [hp0]
  have hdivZ : densityTsallisDiv μ₂ r pZ qZ = 0 := by
    rw [densityTsallisDiv_congr_ae .rfl hpqZ.symm, densityTsallisDiv_self]
  rw [densityTsallisDiv_prod_channel_eq_escort hpZ hqZ hacZ hqV hpCond_meas hpCond hacCond
    hintZ hintCond', hdivZ, mul_zero, add_zero, one_mul, zero_add, condDensityTsallisDiv_def]
  refine integral_congr_ae ?_
  filter_upwards [hpqZ] with z hz
  rw [escortDensity_def, hdivZ, mul_zero, add_zero, div_one, ← hz]
  by_cases hp0 : pZ z = 0 <;> simp [hp0]

/-- Classical $r = 1$ Kullback–Leibler conditional chain rule recovered as a special case of
`densityTsallisDiv_prod_cond_eq_add_integral`. -/
theorem densityTsallisDiv_one_prod_cond_eq {pCond qCond : Ω₁ → Ω₂ → ℝ} {pZ qZ : Ω₂ → ℝ}
    (hpZ : IsProbDensity μ₂ pZ) (hqZ : IsProbDensity μ₂ qZ) (hacZ : IsDensityAC μ₂ pZ qZ)
    (hpCond_meas : AEStronglyMeasurable (Function.uncurry pCond) (μ₁.prod μ₂))
    (hqCond_meas : AEStronglyMeasurable (Function.uncurry qCond) (μ₁.prod μ₂))
    (hpCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ pCond v z))
    (hqCond : ∀ᵐ z ∂μ₂, IsProbDensity μ₁ (fun v ↦ qCond v z))
    (hacCond : ∀ᵐ z ∂μ₂, 0 < pZ z → IsDensityAC μ₁ (fun v ↦ pCond v z) (fun v ↦ qCond v z))
    (hintZ : Integrable (fun z ↦ pZ z * Real.log (pZ z / qZ z)) μ₂)
    (hintCond : Integrable (fun x : Ω₁ × Ω₂ ↦
      pZ x.2 * (pCond x.1 x.2 * Real.log (pCond x.1 x.2 / qCond x.1 x.2))) (μ₁.prod μ₂)) :
    densityTsallisDiv (μ₁.prod μ₂) 1 (fun x : Ω₁ × Ω₂ ↦ pCond x.1 x.2 * pZ x.2)
        (fun x : Ω₁ × Ω₂ ↦ qCond x.1 x.2 * qZ x.2) =
      densityTsallisDiv μ₂ 1 pZ qZ +
        ∫ z, pZ z * densityTsallisDiv μ₁ 1 (fun v ↦ pCond v z) (fun v ↦ qCond v z) ∂μ₂ := by
  have hintZ' : Integrable (fun z ↦ pZ z * tsallisLog 1 (pZ z / qZ z)) μ₂ := by simpa using hintZ
  have hintCond' : Integrable (fun x : Ω₁ × Ω₂ ↦ pZ x.2 * (pZ x.2 / qZ x.2) ^ ((1 : ℝ) - 1) *
      (pCond x.1 x.2 * tsallisLog 1 (pCond x.1 x.2 / qCond x.1 x.2))) (μ₁.prod μ₂) := by
    simpa using hintCond
  simpa using densityTsallisDiv_prod_cond_eq_add_integral hpZ hqZ hacZ hpCond_meas hqCond_meas
    hpCond hqCond hacCond hintZ' hintCond'

/-- Product density $(p_1 \otimes p_2)(v, z) = p_1(v) p_2(z)$ belongs to
$\mathcal{D}(\mu_1 \otimes \mu_2)$ whenever $p_1 \in \mathcal{D}(\mu_1)$ and
$p_2 \in \mathcal{D}(\mu_2)$. -/
theorem isProbDensity_prod_mul {p₁ : Ω₁ → ℝ} {p₂ : Ω₂ → ℝ} (hp₁ : IsProbDensity μ₁ p₁)
    (hp₂ : IsProbDensity μ₂ p₂) :
    IsProbDensity (μ₁.prod μ₂) (fun x : Ω₁ × Ω₂ ↦ p₁ x.1 * p₂ x.2) :=
  isProbDensity_prod_cond (pCond := fun v _ ↦ p₁ v) hp₂
    (IsProbDensity.aestronglyMeasurable hp₁).comp_fst (ae_of_all μ₂ fun _ ↦ hp₁)

/-- Product absolute continuity $p_1 \otimes p_2 \ll_{\mu_1 \otimes \mu_2} q_1 \otimes q_2$
whenever $p_1 \ll_{\mu_1} q_1$ and $p_2 \ll_{\mu_2} q_2$. -/
theorem isDensityAC_prod_mul {p₁ q₁ : Ω₁ → ℝ} {p₂ q₂ : Ω₂ → ℝ}
    (hp₁ : IsProbDensity μ₁ p₁) (hq₁ : IsProbDensity μ₁ q₁) (hac₁ : IsDensityAC μ₁ p₁ q₁)
    (hp₂ : IsProbDensity μ₂ p₂) (hq₂ : IsProbDensity μ₂ q₂) (hac₂ : IsDensityAC μ₂ p₂ q₂) :
    IsDensityAC (μ₁.prod μ₂) (fun x : Ω₁ × Ω₂ ↦ p₁ x.1 * p₂ x.2)
      (fun x : Ω₁ × Ω₂ ↦ q₁ x.1 * q₂ x.2) :=
  isDensityAC_prod_cond (pCond := fun v _ ↦ p₁ v) (qCond := fun v _ ↦ q₁ v) hp₂ hq₂ hac₂
    (IsProbDensity.aestronglyMeasurable hp₁).comp_fst
    (IsProbDensity.aestronglyMeasurable hq₁).comp_fst (ae_of_all μ₂ fun _ _ ↦ hac₁)

omit [SigmaFinite μ₁] [SigmaFinite μ₂] in
private lemma integrable_rpow_mul_prod_tsallisLog {r : ℝ} {p₁ q₁ : Ω₁ → ℝ} {p₂ q₂ : Ω₂ → ℝ}
    (hp₂ : Integrable p₂ μ₂) (hint₁ : Integrable (fun v ↦ p₁ v * tsallisLog r (p₁ v / q₁ v)) μ₁)
    (hint₂ : Integrable (fun z ↦ p₂ z * tsallisLog r (p₂ z / q₂ z)) μ₂) :
    Integrable (fun x : Ω₁ × Ω₂ ↦
      p₂ x.2 * (p₂ x.2 / q₂ x.2) ^ (r - 1) * (p₁ x.1 * tsallisLog r (p₁ x.1 / q₁ x.1)))
      (μ₁.prod μ₂) :=
  (hint₁.mul_prod (integrable_mul_rpow_of_integrable_mul_tsallisLog hp₂ hint₂)).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Product integrability $(p_1 \otimes p_2) \ln_r((p_1 \otimes p_2) / (q_1 \otimes q_2)) \in
L^1(\mu_1 \otimes \mu_2)$. -/
theorem integrable_prod_mul_tsallisLog {r : ℝ} {p₁ q₁ : Ω₁ → ℝ} {p₂ q₂ : Ω₂ → ℝ}
    (hp₁ : IsProbDensity μ₁ p₁) (hq₁ : IsProbDensity μ₁ q₁) (hac₁ : IsDensityAC μ₁ p₁ q₁)
    (hp₂ : IsProbDensity μ₂ p₂) (hq₂ : IsProbDensity μ₂ q₂) (hac₂ : IsDensityAC μ₂ p₂ q₂)
    (hint₁ : Integrable (fun v ↦ p₁ v * tsallisLog r (p₁ v / q₁ v)) μ₁)
    (hint₂ : Integrable (fun z ↦ p₂ z * tsallisLog r (p₂ z / q₂ z)) μ₂) :
    Integrable (fun x : Ω₁ × Ω₂ ↦
      (p₁ x.1 * p₂ x.2) * tsallisLog r ((p₁ x.1 * p₂ x.2) / (q₁ x.1 * q₂ x.2))) (μ₁.prod μ₂) :=
  integrable_prod_cond_mul_tsallisLog (pCond := fun v _ ↦ p₁ v) (qCond := fun v _ ↦ q₁ v)
    hp₂ hq₂ hac₂ (IsProbDensity.aestronglyMeasurable hp₁).comp_fst
    (IsProbDensity.aestronglyMeasurable hq₁).comp_fst
    (ae_of_all μ₂ fun _ ↦ hp₁) (ae_of_all μ₂ fun _ ↦ hq₁) (ae_of_all μ₂ fun _ _ ↦ hac₁) hint₂
    (integrable_rpow_mul_prod_tsallisLog hp₂.integrable hint₁ hint₂)

/-- **Product-density pseudo-additivity of Tsallis relative entropy**:
$D_r(p_1 \otimes p_2 \Vert q_1 \otimes q_2) =
D_r(p_1 \Vert q_1) + D_r(p_2 \Vert q_2) + (r - 1) D_r(p_1 \Vert q_1) D_r(p_2 \Vert q_2)$. -/
theorem densityTsallisDiv_prod_mul {r : ℝ} {p₁ q₁ : Ω₁ → ℝ} {p₂ q₂ : Ω₂ → ℝ}
    (hp₁ : IsProbDensity μ₁ p₁) (hq₁ : IsProbDensity μ₁ q₁) (hac₁ : IsDensityAC μ₁ p₁ q₁)
    (hp₂ : IsProbDensity μ₂ p₂) (hq₂ : IsProbDensity μ₂ q₂) (hac₂ : IsDensityAC μ₂ p₂ q₂)
    (hint₁ : Integrable (fun v ↦ p₁ v * tsallisLog r (p₁ v / q₁ v)) μ₁)
    (hint₂ : Integrable (fun z ↦ p₂ z * tsallisLog r (p₂ z / q₂ z)) μ₂) :
    densityTsallisDiv (μ₁.prod μ₂) r (fun x : Ω₁ × Ω₂ ↦ p₁ x.1 * p₂ x.2)
        (fun x : Ω₁ × Ω₂ ↦ q₁ x.1 * q₂ x.2) =
      densityTsallisDiv μ₁ r p₁ q₁ + densityTsallisDiv μ₂ r p₂ q₂ +
        (r - 1) * densityTsallisDiv μ₁ r p₁ q₁ * densityTsallisDiv μ₂ r p₂ q₂ := by
  have hesc := isProbDensity_escortDensity hp₂ hq₂ hac₂ hint₂
  have h := densityTsallisDiv_prod_cond_eq_escort
    (pCond := fun v _ ↦ p₁ v) (qCond := fun v _ ↦ q₁ v) hp₂ hq₂ hac₂
    (IsProbDensity.aestronglyMeasurable hp₁).comp_fst
    (IsProbDensity.aestronglyMeasurable hq₁).comp_fst
    (ae_of_all μ₂ fun _ ↦ hp₁) (ae_of_all μ₂ fun _ ↦ hq₁) (ae_of_all μ₂ fun _ _ ↦ hac₁) hint₂
    (integrable_rpow_mul_prod_tsallisLog hp₂.integrable hint₁ hint₂)
  dsimp only at h; rw [integral_mul_const, hesc.integral_eq_one, one_mul] at h; exact h

end ChainRule

/-! ### 4. Envelope-bounded $L^1$-Lipschitz continuity for $r > 1$ -/

section Lipschitz

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Any envelope constant $M$ satisfying $p \le M q$ $\mu$-a.e. for $p, q \in \mathcal{D}(\mu)$
satisfies $1 \le M$. -/
theorem one_le_of_isProbDensity_of_ae_le_mul {p q : Ω → ℝ} {M : ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hdom : ∀ᵐ x ∂μ, p x ≤ M * q x) :
    1 ≤ M := by
  have hle := integral_mono_ae hp.integrable (hq.integrable.const_mul M) hdom
  rw [hp.integral_eq_one, integral_const_mul, hq.integral_eq_one, mul_one] at hle
  exact hle

private lemma mul_rpow_le_rpow_mul_of_ae_le_mul {r : ℝ} (hr : 1 < r) {p q : Ω → ℝ} {M : ℝ}
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hdom : ∀ᵐ x ∂μ, p x ≤ M * q x) :
    ∀ᵐ x ∂μ, p x * (p x / q x) ^ (r - 1) ≤ M ^ (r - 1) * p x := by
  have hr1 : 0 ≤ r - 1 := (sub_pos.mpr hr).le
  filter_upwards [hp, hq, hdom] with x hpx hqx hle
  rcases eq_or_lt_of_le hqx with hq0 | hq_pos
  · simp [le_antisymm (by simpa [← hq0] using hle) hpx]
  · calc p x * (p x / q x) ^ (r - 1)
        ≤ p x * M ^ (r - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (div_nonneg hpx hq_pos.le) ((div_le_iff₀ hq_pos).mpr hle) hr1) hpx
      _ = M ^ (r - 1) * p x := mul_comm _ _

/-- Under $r > 1$ and envelope domination $p \le M q$ ($\mu$-a.e.) for $p, q \in
\mathcal{D}(\mu)$, the Tsallis integrand $p \ln_r(p / q)$ belongs to $L^1(\mu)$. -/
theorem integrable_mul_tsallisLog_of_ae_le_mul {r : ℝ} (hr : 1 < r) {p q : Ω → ℝ} {M : ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hdom : ∀ᵐ x ∂μ, p x ≤ M * q x) :
    Integrable (fun x ↦ p x * tsallisLog r (p x / q x)) μ := by
  rw [integrable_mul_tsallisLog_iff_integrable_mul_rpow hr.ne' hp.integrable]
  have hmeas : AEStronglyMeasurable (fun x ↦ p x * (p x / q x) ^ (r - 1)) μ :=
    (hp.aemeasurable.mul ((hp.aemeasurable.div hq.aemeasurable).pow_const (r - 1))
      ).aestronglyMeasurable
  refine (hp.integrable.const_mul (M ^ (r - 1))).mono' hmeas ?_
  filter_upwards [hp.ae_nonneg, hq.ae_nonneg,
    mul_rpow_le_rpow_mul_of_ae_le_mul hr hp.ae_nonneg hq.ae_nonneg hdom] with x hpx hqx hle
  rwa [Real.norm_of_nonneg (mul_nonneg hpx (Real.rpow_nonneg (div_nonneg hpx hqx) _))]

/-- Envelope upper bound $D_r(p \Vert q) \le (M^{r - 1} - 1) / (r - 1)$ for $r > 1$ and
$p \le M q$ ($\mu$-a.e.). -/
theorem densityTsallisDiv_le_of_ae_le_mul {r : ℝ} (hr : 1 < r) {p q : Ω → ℝ} {M : ℝ}
    (hp : IsProbDensity μ p) (hq : IsProbDensity μ q) (hdom : ∀ᵐ x ∂μ, p x ≤ M * q x) :
    densityTsallisDiv μ r p q ≤ (M ^ (r - 1) - 1) / (r - 1) := by
  have hint := integrable_mul_tsallisLog_of_ae_le_mul hr hp hq hdom
  have hrpow := (integrable_mul_tsallisLog_iff_integrable_mul_rpow hr.ne' hp.integrable).mp hint
  rw [densityTsallisDiv_eq_integral_mul_rpow_sub_one_div hr.ne' hp hint]
  have hint_le : ∫ x, p x * (p x / q x) ^ (r - 1) ∂μ ≤ M ^ (r - 1) := by
    calc ∫ x, p x * (p x / q x) ^ (r - 1) ∂μ
        ≤ ∫ x, M ^ (r - 1) * p x ∂μ :=
          integral_mono_ae hrpow (hp.integrable.const_mul _)
            (mul_rpow_le_rpow_mul_of_ae_le_mul hr hp.ae_nonneg hq.ae_nonneg hdom)
      _ = M ^ (r - 1) := by rw [integral_const_mul, hp.integral_eq_one, mul_one]
  exact div_le_div_of_nonneg_right (sub_le_sub_right hint_le 1) (sub_pos.mpr hr).le

private lemma abs_rpow_sub_rpow_le_of_le {r M t₁ t₂ : ℝ} (hr : 1 < r)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ M) :
    |t₁ ^ r - t₂ ^ r| ≤ r * M ^ (r - 1) * |t₁ - t₂| := by
  have hr₀ : 0 < r := lt_trans zero_lt_one hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun u : ℝ ↦ u ^ r) (Set.Icc t₁ t₂) :=
      (continuous_id.rpow_const fun _ ↦ Or.inr hr₀.le).continuousOn
    have hdiff : ∀ u ∈ Set.Ioo t₁ t₂, HasDerivAt (fun x : ℝ ↦ x ^ r) (r * u ^ (r - 1)) u :=
      fun u hu ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ht₁ hu.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ r) _ hlt hcont hdiff
    have hderiv_le : r * c ^ (r - 1) ≤ r * M ^ (r - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (lt_of_le_of_lt ht₁ hc.1).le (hc.2.le.trans ht₂) hr1.le) hr₀.le
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have heq : t₂ ^ r - t₁ ^ r = r * c ^ (r - 1) * (t₂ - t₁) :=
      (eq_div_iff hsub_pos.ne').mp hslope |>.symm
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht₁ ht₁₂ hr₀.le)),
      abs_sub_comm t₁ t₂, abs_of_pos hsub_pos, heq]
    exact mul_le_mul_of_nonneg_right hderiv_le hsub_pos.le

private lemma abs_rpow_sub_rpow_le {r M t₁ t₂ : ℝ} (hr : 1 < r)
    (ht₁ : 0 ≤ t₁) (ht₁M : t₁ ≤ M) (ht₂ : 0 ≤ t₂) (ht₂M : t₂ ≤ M) :
    |t₁ ^ r - t₂ ^ r| ≤ r * M ^ (r - 1) * |t₁ - t₂| := by
  rcases le_total t₁ t₂ with h | h
  · exact abs_rpow_sub_rpow_le_of_le hr ht₁ h ht₂M
  · rw [abs_sub_comm (t₁ ^ r), abs_sub_comm t₁]
    exact abs_rpow_sub_rpow_le_of_le hr ht₂ h ht₁M

/-- **Envelope-bounded $L^1$-Lipschitz continuity of Tsallis relative entropy**: for $r > 1$,
$q \in \mathcal{D}(\mu)$, and $p_1, p_2 \in \mathcal{D}(\mu)$ satisfying $p_1 \le M q$ and
$p_2 \le M q$ ($\mu$-a.e.),
$|D_r(p_1 \Vert q) - D_r(p_2 \Vert q)| \le
\frac{r M^{r - 1}}{r - 1} \int |p_1 - p_2|\,\mathrm{d}\mu$. -/
theorem abs_densityTsallisDiv_sub_le_mul_integral_abs_sub {r : ℝ} (hr : 1 < r)
    {p₁ p₂ q : Ω → ℝ} {M : ℝ} (hp₁ : IsProbDensity μ p₁) (hp₂ : IsProbDensity μ p₂)
    (hq : IsProbDensity μ q) (hdom₁ : ∀ᵐ x ∂μ, p₁ x ≤ M * q x)
    (hdom₂ : ∀ᵐ x ∂μ, p₂ x ≤ M * q x) :
    |densityTsallisDiv μ r p₁ q - densityTsallisDiv μ r p₂ q| ≤
      r * M ^ (r - 1) / (r - 1) * ∫ x, |p₁ x - p₂ x| ∂μ := by
  have hr₀ : 0 < r := lt_trans zero_lt_one hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hM : 0 ≤ M := le_trans zero_le_one (one_le_of_isProbDensity_of_ae_le_mul hp₁ hq hdom₁)
  have hac₁ := isDensityAC_of_ae_le_mul hp₁.ae_nonneg hdom₁
  have hac₂ := isDensityAC_of_ae_le_mul hp₂.ae_nonneg hdom₂
  have hint₁ := integrable_mul_tsallisLog_of_ae_le_mul hr hp₁ hq hdom₁
  have hint₂ := integrable_mul_tsallisLog_of_ae_le_mul hr hp₂ hq hdom₂
  have hg₁ : Integrable (fun x ↦ (p₁ x / q x) ^ r * q x) μ :=
    ((integrable_mul_tsallisLog_iff_integrable_mul_rpow hr.ne' hp₁.integrable).mp hint₁).congr
      (mul_rpow_sub_one_ae_eq_div_rpow_mul hr₀ hp₁.ae_nonneg hq.ae_nonneg hac₁)
  have hg₂ : Integrable (fun x ↦ (p₂ x / q x) ^ r * q x) μ :=
    ((integrable_mul_tsallisLog_iff_integrable_mul_rpow hr.ne' hp₂.integrable).mp hint₂).congr
      (mul_rpow_sub_one_ae_eq_div_rpow_mul hr₀ hp₂.ae_nonneg hq.ae_nonneg hac₂)
  rw [densityTsallisDiv_eq_integral_div_rpow_sub_one_div hr₀ hr.ne' hp₁ hq hac₁ hint₁,
    densityTsallisDiv_eq_integral_div_rpow_sub_one_div hr₀ hr.ne' hp₂ hq hac₂ hint₂]
  have hdiff : ((∫ x, (p₁ x / q x) ^ r * q x ∂μ) - 1) / (r - 1) -
        ((∫ x, (p₂ x / q x) ^ r * q x ∂μ) - 1) / (r - 1) =
      (∫ x, ((p₁ x / q x) ^ r * q x - (p₂ x / q x) ^ r * q x) ∂μ) / (r - 1) := by
    rw [integral_sub hg₁ hg₂]; ring
  rw [hdiff, abs_div, abs_of_pos hr1]
  have hpt : ∀ᵐ x ∂μ,
      |(p₁ x / q x) ^ r * q x - (p₂ x / q x) ^ r * q x| ≤ r * M ^ (r - 1) * |p₁ x - p₂ x| := by
    filter_upwards [hp₁.ae_nonneg, hp₂.ae_nonneg, hq.ae_nonneg, hdom₁, hdom₂] with
      x hp₁x hp₂x hqx hle₁ hle₂
    rcases eq_or_lt_of_le hqx with hq0 | hq_pos
    · rw [← hq0, mul_zero, mul_zero, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hr₀.le (Real.rpow_nonneg hM _)) (abs_nonneg _)
    · rw [← sub_mul, abs_mul, abs_of_pos hq_pos]
      have hb := abs_rpow_sub_rpow_le hr (div_nonneg hp₁x hq_pos.le)
        ((div_le_iff₀ hq_pos).mpr hle₁) (div_nonneg hp₂x hq_pos.le) ((div_le_iff₀ hq_pos).mpr hle₂)
      calc |(p₁ x / q x) ^ r - (p₂ x / q x) ^ r| * q x
          ≤ r * M ^ (r - 1) * |p₁ x / q x - p₂ x / q x| * q x :=
            mul_le_mul_of_nonneg_right hb hq_pos.le
        _ = r * M ^ (r - 1) * |p₁ x - p₂ x| := by
          rw [← sub_div, abs_div, abs_of_pos hq_pos, mul_assoc, div_mul_cancel₀ _ hq_pos.ne']
  calc |∫ x, ((p₁ x / q x) ^ r * q x - (p₂ x / q x) ^ r * q x) ∂μ| / (r - 1)
      ≤ (∫ x, |(p₁ x / q x) ^ r * q x - (p₂ x / q x) ^ r * q x| ∂μ) / (r - 1) :=
        div_le_div_of_nonneg_right abs_integral_le_integral_abs hr1.le
    _ ≤ (∫ x, r * M ^ (r - 1) * |p₁ x - p₂ x| ∂μ) / (r - 1) :=
        div_le_div_of_nonneg_right
          (integral_mono_ae (hg₁.sub hg₂).abs ((hp₁.integrable.sub hp₂.integrable).abs.const_mul _)
            hpt) hr1.le
    _ = r * M ^ (r - 1) / (r - 1) * ∫ x, |p₁ x - p₂ x| ∂μ := by
      rw [integral_const_mul, mul_div_right_comm]

/-- Continuity of $f \mapsto D_r(f \Vert q)$ on the envelope-bounded $L^1(\mu)$ simplex subset
$\{f \in \mathcal{D}(\mu) \mid f \le M q\text{ }\mu\text{-a.e.}\}$ for $r > 1$ and
$q \in \mathcal{D}(\mu)$. -/
theorem continuousOn_densityTsallisDiv_probDensitySimplex_le {r : ℝ} (hr : 1 < r)
    {q : Ω → ℝ} (hq : IsProbDensity μ q) (M : ℝ) :
    ContinuousOn (fun f : MeasureTheory.Lp ℝ 1 μ ↦ densityTsallisDiv μ r f q)
      {f ∈ probDensitySimplex μ | ∀ᵐ x ∂μ, (f x : ℝ) ≤ M * q x} := by
  rw [Metric.continuousOn_iff]
  intro f hf ε hε
  have hf_prob : IsProbDensity μ f := isProbDensity_of_mem_probDensitySimplex hf.1
  have hM_pos : 0 < M :=
    lt_of_lt_of_le zero_lt_one (one_le_of_isProbDensity_of_ae_le_mul hf_prob hq hf.2)
  set L : ℝ := r * M ^ (r - 1) / (r - 1)
  have hL_pos : 0 < L :=
    div_pos (mul_pos (lt_trans zero_lt_one hr) (Real.rpow_pos_of_pos hM_pos _)) (sub_pos.mpr hr)
  refine ⟨ε / L, div_pos hε hL_pos, fun g hg hdist ↦ ?_⟩
  have hg_prob : IsProbDensity μ g := isProbDensity_of_mem_probDensitySimplex hg.1
  have hint_eq : ∫ x, |(g x : ℝ) - f x| ∂μ = dist g f := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g f] with x hx
    simp only [Pi.sub_apply] at hx; rw [hx, Real.norm_eq_abs]
  rw [Real.dist_eq]
  calc |densityTsallisDiv μ r g q - densityTsallisDiv μ r f q|
      ≤ L * ∫ x, |(g x : ℝ) - f x| ∂μ :=
        abs_densityTsallisDiv_sub_le_mul_integral_abs_sub hr hg_prob hf_prob hq hg.2 hf.2
    _ = L * dist g f := by rw [hint_eq]
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

end Lipschitz

/-! ### 5. Concrete discrete and Lebesgue benchmarks at $r = 2$ -/

section Benchmarks

/-- **Discrete two-point benchmark at $r = 2$**: on `Bool` with counting measure, for
$p = (3/4, 1/4)$ and $q = (1/2, 1/2)$, one has $D_2(p \Vert q) = 1/4$, escort density
$\tilde{p}_2 = (9/10, 1/10)$, and product divergence $D_2(p \otimes p \Vert q \otimes q) = 9/16$
(strictly exceeding $2 D_2(p \Vert q) = 1/2$). -/
theorem densityTsallisDiv_two_bool_count_benchmark :
    let p : Bool → ℝ := fun b ↦ if b then 3 / 4 else 1 / 4
    let q : Bool → ℝ := fun _ ↦ 1 / 2
    IsProbDensity Measure.count p ∧ IsProbDensity Measure.count q ∧
      densityTsallisDiv Measure.count 2 p q = 1 / 4 ∧
      escortDensity Measure.count 2 p q true = 9 / 10 ∧
      escortDensity Measure.count 2 p q false = 1 / 10 ∧
      densityTsallisDiv (Measure.count.prod Measure.count) 2
        (fun x : Bool × Bool ↦ p x.1 * p x.2)
        (fun x : Bool × Bool ↦ q x.1 * q x.2) = 9 / 16 := by
  intro p q
  have hp : IsProbDensity Measure.count p := by
    refine IsProbDensity.of_integrable Integrable.of_finite
      (ae_of_all _ fun b ↦ by cases b <;> norm_num [p]) ?_
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, p]; norm_num
  have hq : IsProbDensity Measure.count q := by
    refine IsProbDensity.of_integrable Integrable.of_finite
      (ae_of_all _ fun _ ↦ by norm_num [q]) ?_
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, q]; norm_num
  have hdiv : densityTsallisDiv Measure.count 2 p q = 1 / 4 := by
    rw [densityTsallisDiv_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul, p, q,
      tsallisLog_two]
    norm_num
  have hac : IsDensityAC Measure.count p q :=
    ae_of_all _ fun _ h0 ↦ absurd h0 (by norm_num [q])
  refine ⟨hp, hq, hdiv, ?_, ?_, ?_⟩
  · rw [escortDensity_def, hdiv]; norm_num [p, q]
  · rw [escortDensity_def, hdiv]; norm_num [p, q]
  · rw [densityTsallisDiv_prod_mul hp hq hac hp hq hac Integrable.of_finite Integrable.of_finite,
      hdiv]
    norm_num

/-- **Continuous Lebesgue indicator benchmark at $r = 2$**: on $(\mathbb{R}, \mathrm{volume})$ with
$p = 2 \cdot \mathbf{1}_{[0, 1/2]}$ and $q = \mathbf{1}_{[0, 1]}$, one has $p, q \in
\mathcal{D}(\mathrm{volume})$, $p \ll_{\mathrm{volume}} q$, $p \le 2 q$ everywhere, exact
divergence $D_2(p \Vert q) = 1$ attaining the upper bound $(M^{r - 1} - 1) / (r - 1) = 1$ at
$M = 2$, and self-invariant escort density $\tilde{p}_2 = p$. -/
theorem densityTsallisDiv_two_volume_indicator_benchmark :
    let p : ℝ → ℝ := Set.indicator (Set.Icc 0 (1 / 2)) (fun _ ↦ (2 : ℝ))
    let q : ℝ → ℝ := Set.indicator (Set.Icc 0 1) (fun _ ↦ (1 : ℝ))
    IsProbDensity volume p ∧ IsProbDensity volume q ∧ IsDensityAC volume p q ∧
      (∀ x, p x ≤ 2 * q x) ∧ densityTsallisDiv volume 2 p q = 1 ∧
      escortDensity volume 2 p q = p := by
  intro p q
  have hmeas_half : MeasurableSet (Set.Icc (0 : ℝ) (1 / 2)) := measurableSet_Icc
  have hmeas_one : MeasurableSet (Set.Icc (0 : ℝ) 1) := measurableSet_Icc
  have hvol_half : volume (Set.Icc (0 : ℝ) (1 / 2)) < ∞ := by simp [Real.volume_Icc]
  have hvol_one : volume (Set.Icc (0 : ℝ) 1) < ∞ := by simp [Real.volume_Icc]
  have hp_int : Integrable p volume :=
    (integrableOn_const hvol_half.ne).integrable_indicator hmeas_half
  have hq_int : Integrable q volume :=
    (integrableOn_const hvol_one.ne).integrable_indicator hmeas_one
  have hp : IsProbDensity volume p := by
    refine IsProbDensity.of_integrable hp_int
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x) ?_
    rw [integral_indicator hmeas_half, setIntegral_const, Measure.real_def, Real.volume_Icc]
    norm_num
  have hq : IsProbDensity volume q := by
    refine IsProbDensity.of_integrable hq_int
      (ae_of_all _ fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x) ?_
    rw [integral_indicator hmeas_one, setIntegral_const, Measure.real_def, Real.volume_Icc]
    norm_num
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_right (by norm_num)
  have hdom : ∀ x, p x ≤ 2 * q x := by
    intro x; dsimp only [p, q]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]; norm_num
    · rw [Set.indicator_of_notMem hx]
      by_cases hx1 : x ∈ Set.Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem hx1]; norm_num
      · rw [Set.indicator_of_notMem hx1]; norm_num
  have hac : IsDensityAC volume p q := isDensityAC_of_ae_le_mul hp.ae_nonneg (ae_of_all _ hdom)
  have hdiv : densityTsallisDiv volume 2 p q = 1 := by
    rw [densityTsallisDiv_def]
    have heq : (fun x ↦ p x * tsallisLog 2 (p x / q x)) = p := by
      ext x; dsimp only [p, q]
      by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx), tsallisLog_two]; norm_num
      · rw [Set.indicator_of_notMem hx, zero_mul]
    rw [heq, hp.integral_eq_one]
  refine ⟨hp, hq, hac, hdom, hdiv, ?_⟩
  ext x; rw [escortDensity_def, hdiv]; dsimp only [p, q]
  by_cases hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]; norm_num
  · rw [Set.indicator_of_notMem hx, zero_mul, zero_div]

end Benchmarks

end PaperLib.InformationTheory
