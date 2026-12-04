/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.RegularityFoundation.BedfordTaylorCapacity
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejGPT

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejABP
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejIntegrability
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejStability
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejYau
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Complex Monge–Ampère Capacity Domination, Aubin Energy, and Unconditional Bounds

This module assembles the foundational global estimates for the complex Monge–Ampère equation on
compact Kähler manifolds $(M, \sigma)$, unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **$L^p$-to-capacity domination**: Hölder's inequality paired with Kähler Monge–Ampère capacity
   domination bounds $\int_S f\,d\mu_\sigma$ by $\|f\|_{L^p}\,\mathrm{cap}_\sigma(S)^{1 - 1/p}$,
   and combining this with the Guedj–Zeriahi sublevel capacity estimate yields explicit sublevel
   integral decay.
2. **Aubin $I$-functional and Błocki $L^2$ stability**: defines the symmetric nonnegative Aubin
   $I$-functional $I(\varphi_1, \varphi_2) = \int (\varphi_1 - \varphi_2)\,(d\mu_{\varphi_2} -
   d\mu_{\varphi_1})$, proves its shift invariance and nonnegativity, and formulates Błocki's
   $L^2$ stability estimate directly in terms of $I(\varphi_1, \varphi_2)$.
3. **Unconditional Kołodziej–Guo–Phong–Tong estimates and smooth Yau existence**: discharges the
   smooth Yau existence hypothesis inside the Guo–Phong–Tong $L^p$–$L^\infty$ oscillation and
   $L^p \to C^0$ stability theorems, exports Błocki's ABP $L^\infty \to C^0$ estimate, and derives
   uniform sublevel capacity decay for all supremum-normalized smooth Kähler potentials.
4. **Witnesses**: verifies non-degeneracy on the Gaussian complex torus and proves sharp total-mass
   obstruction for constant Monge–Ampère ratios $c \neq 1$.

## Main definitions

- `PaperLib.MongeAmpere.Regularity.aubinIFunctional`: Aubin's $I$-functional for pairs of smooth
  Kähler potentials.

## Main results

- `PaperLib.MongeAmpere.Regularity.setLIntegral_le_mul_kahlerMongeAmpereCap_rpow`: $L^p$-to-capacity
  domination for measurable nonnegative densities on Kähler manifolds.
- `PaperLib.MongeAmpere.Regularity.setLIntegral_sublevel_le_rpow_of_lp`: sublevel integral decay
  from $L^p$ density bounds and Guedj–Zeriahi sublevel capacity decay.
- Aubin $I$-functional API (`aubinIFunctional_def`, `aubinIFunctional_self`,
  `aubinIFunctional_symm`, `aubinIFunctional_add_const_left`, `aubinIFunctional_add_const_right`,
  `aubinIFunctional_nonneg`) and `PaperLib.MongeAmpere.Regularity.blocki_l2_stability_aubinI`.
- `PaperLib.MongeAmpere.Regularity.kolodziej_smooth_existence`: unconditional smooth Yau existence
  theorem.
- `PaperLib.MongeAmpere.Regularity.kolodziej_lp_linfty_osc_bound`: unconditional $L^p$–$L^\infty$
  oscillation estimate for smooth Kähler potentials.
- `PaperLib.MongeAmpere.Regularity.kolodziej_lp_c0_stability`: unconditional $L^p \to C^0$
  stability theorem for normalized smooth Kähler potentials.
- `PaperLib.MongeAmpere.Regularity.kolodziej_linfty_c0_bound_abp`: Błocki's ABP $L^\infty \to C^0$
  bound.
- `PaperLib.MongeAmpere.Regularity.kolodziej_sublevel_capacity_uniform_decay`: uniform $O(t^{-1})$
  sublevel capacity decay for supremum-normalized smooth Kähler potentials.
- `PaperLib.MongeAmpere.Regularity.integral_maRatio_perturbedForm`: cohomological total-mass
  identity for the Monge–Ampère ratio of a smooth Kähler potential.

## References

- S.-T. Yau, *On the Ricci curvature of a compact Kähler manifold and the complex Monge–Ampère
  equation, I*, Comm. Pure Appl. Math. 31 (1978), 339–411.
- S. Kołodziej, *The complex Monge–Ampère equation*, Acta Math. 180 (1998), 69–117.
- Z. Błocki, *Uniqueness and stability for the complex Monge–Ampère equation on compact Kähler
  manifolds*, Indiana Univ. Math. J. 52 (2003), 1697–1701.
- Z. Błocki, *On uniform estimate in Calabi–Yau theorem*, Sci. China Ser. A 48 (2005), 244–247.
- V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639, Proposition 2.6.
- B. Guo, D. H. Phong, and F. Tong, *On $L^\infty$ estimates for complex Monge–Ampère equations*,
  Ann. of Math. (2) 198 (2023), 393–418.
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace PaperLib.MongeAmpere.Regularity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-! ### $L^p$-to-capacity domination -/

section LpCapacityDomination

private lemma holderConjugate_toReal_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
  have hp_gt1 : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  rw [Real.holderConjugate_iff]
  refine ⟨hp_gt1, ?_⟩
  have hsub : p.toReal - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
  have hp0 : p.toReal ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
  field_simp [hsub, hp0]
  ring

/-- **$L^p$-to-capacity domination**: on a Lindelöf Kähler manifold `(M, σ)`, for `1 < p < ∞`,
every measurable nonnegative density `f : M → ℝ` with `‖f‖_{L^p(μ_σ)} ≤ B`, and every
measurable subset `S ⊆ M`,
`∫⁻ x in S, ofReal (f x) ∂μ_σ ≤ B * (cap_σ S) ^ (1 - 1 / p.toReal)`. -/
theorem setLIntegral_le_mul_kahlerMongeAmpereCap_rpow [LindelofSpace M]
    (hσ : σ.IsKahler E) {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {f : M → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {B : ℝ≥0∞} (hf_lp : eLpNorm f p hσ.kahlerVolMeasure ≤ B)
    {S : Set M} (hS : MeasurableSet S) :
    ∫⁻ x in S, ENNReal.ofReal (f x) ∂hσ.kahlerVolMeasure ≤
      B * (kahlerMongeAmpereCap hσ S) ^ (1 - 1 / p.toReal) := by
  set μ := hσ.kahlerVolMeasure
  set pr : ℝ := p.toReal
  set q : ℝ := pr / (pr - 1)
  have hpq : pr.HolderConjugate q := holderConjugate_toReal_of_one_lt hp1 hptop
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq_pos : 0 < q := hpq.symm.pos
  have hq_inv : 1 / q = 1 - 1 / pr := by
    have := hpq.inv_add_inv_eq_one
    simp only [one_div]
    linarith
  have hset_eq : ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ =
      ∫⁻ x, (fun y ↦ ENNReal.ofReal (f y) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) x ∂μ := by
    rw [← lintegral_indicator hS]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ S <;> simp [hx]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS).aemeasurable
  have hfirst : (∫⁻ x, ENNReal.ofReal (f x) ^ pr ∂μ) ^ (1 / pr) = eLpNorm f p μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_meas.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    congr 1
    rw [Real.eNorm_eq_ofReal (hf_nn x)]
  have hsecond : (∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q ∂μ) ^ (1 / q) =
      (μ S) ^ (1 - 1 / pr) := by
    rw [hq_inv]
    congr 1
    have hind : ∀ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q =
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ S
      · simp [hx]
      · simp [hx, ENNReal.zero_rpow_of_pos hq_pos]
    simp_rw [hind]
    exact lintegral_indicator_one hS
  have hcap : (μ S) ^ (1 - 1 / pr) ≤ (kahlerMongeAmpereCap hσ S) ^ (1 - 1 / pr) := by
    refine ENNReal.rpow_le_rpow (kahlerVolMeasure_le_kahlerMongeAmpereCap hσ S) ?_
    rw [← hq_inv]
    positivity
  calc ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ
      = ∫⁻ x, (fun y ↦ ENNReal.ofReal (f y) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) y) x ∂μ :=
        hset_eq
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ^ pr ∂μ) ^ (1 / pr) *
          (∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q ∂μ) ^ (1 / q) := hholder
    _ = eLpNorm f p μ * (μ S) ^ (1 - 1 / pr) := by rw [hfirst, hsecond]
    _ ≤ B * (kahlerMongeAmpereCap hσ S) ^ (1 - 1 / pr) := mul_le_mul' hf_lp hcap

/-- **Sublevel integral decay from $L^p$ density and Guedj–Zeriahi capacity decay**: on a compact
Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for `1 < p < ∞`, any measurable
nonnegative density `f` with `‖f‖_{L^p(μ_σ)} ≤ B`, any nonpositive smooth Kähler potential
`φ ∈ ℋ(M, σ)`, and any `t > 0`,
`∫⁻ x in {x | φ x < -t}, ofReal (f x) ∂μ_σ ≤ B * ((n Vol(M, σ) + ∫ (-φ) dμ_σ) / t)^(1 - 1/p)`. -/
theorem setLIntegral_sublevel_le_rpow_of_lp [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {f : M → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {B : ℝ≥0∞} (hf_lp : eLpNorm f p hσ.kahlerVolMeasure ≤ B)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hφ_le : ∀ x, φ x ≤ 0) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x in {x | φ x < -t}, ENNReal.ofReal (f x) ∂hσ.kahlerVolMeasure ≤
      B * (ENNReal.ofReal
        (((n : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal +
          ∫ x, (-φ x) ∂hσ.kahlerVolMeasure) / t)) ^ (1 - 1 / p.toReal) := by
  have hS : MeasurableSet {x : M | φ x < -t} :=
    (isOpen_lt φ.contMDiff.continuous continuous_const).measurableSet
  have hbase := setLIntegral_le_mul_kahlerMongeAmpereCap_rpow hσ hp1 hptop hf_meas hf_nn hf_lp hS
  have hsub : {x : M | φ x < -t} ⊆ {x : M | φ x ≤ -t} := fun _ hx ↦
    Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hx))
  have hcap : kahlerMongeAmpereCap hσ {x | φ x < -t} ≤
      ENNReal.ofReal
        (((n : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal +
          ∫ x, (-φ x) ∂hσ.kahlerVolMeasure) / t) := by
    calc kahlerMongeAmpereCap hσ {x | φ x < -t}
        ≤ kahlerMongeAmpereCap hσ {x | φ x ≤ -t} := kahlerMongeAmpereCap_mono hσ hsub
      _ ≤ ENNReal.ofReal
            ((∫ x, (-φ x) ∂hσ.kahlerVolMeasure +
              (n : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal) / t) :=
          kahlerMongeAmpereCap_sublevel_le hσ hn hn0 hφ hφ_le ht
      _ = ENNReal.ofReal
            (((n : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal +
              ∫ x, (-φ x) ∂hσ.kahlerVolMeasure) / t) := by rw [add_comm]
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    have hp_gt1 : 1 < p.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
    have hdiv : 1 / p.toReal ≤ 1 := (div_le_one (zero_lt_one.trans hp_gt1)).mpr hp_gt1.le
    linarith
  exact hbase.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hcap hexp_nn) B)

end LpCapacityDomination

/-! ### Aubin $I$-functional and Błocki $L^2$ stability -/

section AubinEnergy

/-- **Aubin's $I$-functional** for a pair of smooth Kähler potentials `φ₁, φ₂ ∈ ℋ(M, σ)`:
`I(φ₁, φ₂) = ∫ (φ₁ - φ₂) dμ_{φ₂} - ∫ (φ₁ - φ₂) dμ_{φ₁}`. -/
def aubinIFunctional [LindelofSpace M] (hσ : σ.IsKahler E)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials) : ℝ :=
  ∫ x, (φ₁ x - φ₂ x) ∂(hσ.isKahler_perturbedForm_of_mem hφ₂).kahlerVolMeasure -
    ∫ x, (φ₁ x - φ₂ x) ∂(hσ.isKahler_perturbedForm_of_mem hφ₁).kahlerVolMeasure

/-- Definitional formula for `aubinIFunctional`. -/
theorem aubinIFunctional_def [LindelofSpace M] (hσ : σ.IsKahler E)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials) :
    aubinIFunctional hσ hφ₁ hφ₂ =
      ∫ x, (φ₁ x - φ₂ x) ∂(hσ.isKahler_perturbedForm_of_mem hφ₂).kahlerVolMeasure -
        ∫ x, (φ₁ x - φ₂ x) ∂(hσ.isKahler_perturbedForm_of_mem hφ₁).kahlerVolMeasure := by
  rw [aubinIFunctional]

/-- Aubin's $I$-functional vanishes on identical potentials. -/
@[simp, grind =]
theorem aubinIFunctional_self [LindelofSpace M] (hσ : σ.IsKahler E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    aubinIFunctional hσ hφ hφ = 0 := by
  rw [aubinIFunctional_def, sub_self]

/-- Symmetry of Aubin's $I$-functional: `I(φ₁, φ₂) = I(φ₂, φ₁)`. -/
theorem aubinIFunctional_symm [LindelofSpace M] (hσ : σ.IsKahler E)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials) :
    aubinIFunctional hσ hφ₁ hφ₂ = aubinIFunctional hσ hφ₂ hφ₁ := by
  rw [aubinIFunctional_def, aubinIFunctional_def]
  have hneg : ∀ μ : Measure M,
      ∫ x, (φ₂ x - φ₁ x) ∂μ = -(∫ x, (φ₁ x - φ₂ x) ∂μ) := fun μ ↦ by
    rw [← integral_neg]
    congr 1
    ext x
    ring
  rw [hneg, hneg]
  ring

/-- Left additive-constant invariance of `aubinIFunctional` on compact Hausdorff Kähler manifolds
of positive complex dimension. -/
theorem aubinIFunctional_add_const_left [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials) (c : ℝ) :
    aubinIFunctional hσ ((σ.add_const_mem_kahlerPotentials_iff c).mpr hφ₁) hφ₂ =
      aubinIFunctional hσ hφ₁ hφ₂ := by
  rw [aubinIFunctional_def, aubinIFunctional_def]
  set μ₁ := (hσ.isKahler_perturbedForm_of_mem hφ₁).kahlerVolMeasure
  set μ₂ := (hσ.isKahler_perturbedForm_of_mem hφ₂).kahlerVolMeasure
  have hμ₁_eq :
      (hσ.isKahler_perturbedForm_of_mem
        ((σ.add_const_mem_kahlerPotentials_iff c).mpr hφ₁)).kahlerVolMeasure = μ₁ :=
    SmoothTwoForm.IsKahler.kahlerVolMeasure_congr (σ.perturbedForm_add_const φ₁ c) _ _
  rw [hμ₁_eq]
  have hcont : Continuous (fun x : M ↦ φ₁ x - φ₂ x) :=
    φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous
  have hInt₁ : Integrable (fun x : M ↦ φ₁ x - φ₂ x) μ₁ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt₂ : Integrable (fun x : M ↦ φ₁ x - φ₂ x) μ₂ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfun :
      (fun x : M ↦ (φ₁ + (ContMDiffMap.const c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)) x - φ₂ x) =
        fun x : M ↦ (φ₁ x - φ₂ x) + c := by
    ext x
    change (φ₁ x + c) - φ₂ x = (φ₁ x - φ₂ x) + c
    ring
  rw [hfun, integral_add hInt₂ (integrable_const c), integral_add hInt₁ (integrable_const c),
    integral_const, integral_const, smul_eq_mul, smul_eq_mul]
  have hmass : μ₂.real Set.univ = μ₁.real Set.univ := by
    simp only [Measure.real]
    congr 1
    exact (hσ.kahlerVolMeasure_perturbed_univ rfl hn0 hφ₂).trans
      (hσ.kahlerVolMeasure_perturbed_univ rfl hn0 hφ₁).symm
  rw [hmass]
  ring

/-- Right additive-constant invariance of `aubinIFunctional` on compact Hausdorff Kähler manifolds
of positive complex dimension. -/
theorem aubinIFunctional_add_const_right [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials) (c : ℝ) :
    aubinIFunctional hσ hφ₁ ((σ.add_const_mem_kahlerPotentials_iff c).mpr hφ₂) =
      aubinIFunctional hσ hφ₁ hφ₂ := by
  rw [aubinIFunctional_symm, aubinIFunctional_add_const_left hσ hn0 hφ₂ hφ₁ c,
    aubinIFunctional_symm]

/-- **Nonnegativity of Aubin's $I$-functional**: on a compact preconnected Hausdorff Kähler
manifold of positive complex dimension, `0 ≤ aubinIFunctional hσ hφ₁ hφ₂` for all smooth Kähler
potentials `φ₁, φ₂ ∈ ℋ(M, σ)`. -/
theorem aubinIFunctional_nonneg [BorelSpace M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials) :
    0 ≤ aubinIFunctional hσ hφ₁ hφ₂ := by
  obtain ⟨C₁, hC₁⟩ :=
    isCompact_univ.exists_bound_of_continuousOn φ₁.contMDiff.continuous.continuousOn
  obtain ⟨C₂, hC₂⟩ :=
    isCompact_univ.exists_bound_of_continuousOn φ₂.contMDiff.continuous.continuousOn
  set M₀ : ℝ := max 0 (max C₁ C₂)
  have hM₀ : 0 ≤ M₀ := le_max_left _ _
  have hbd₁ : ∀ x, |φ₁ x| ≤ M₀ := fun x ↦
    (hC₁ x (mem_univ x)).trans ((le_max_left C₁ C₂).trans (le_max_right 0 _))
  have hbd₂ : ∀ x, |φ₂ x| ≤ M₀ := fun x ↦
    (hC₂ x (mem_univ x)).trans ((le_max_right C₁ C₂).trans (le_max_right 0 _))
  obtain ⟨_, _, hbl⟩ := hσ.blocki_l2_stability rfl hn0 hM₀
  simpa only [aubinIFunctional_def] using (hbl φ₁ φ₂ hφ₁ hφ₂ hbd₁ hbd₂).1

/-- **Błocki's $L^2$ stability inequality in terms of Aubin's $I$-functional**: on a compact
preconnected Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for every uniform
bound `M₀ ≥ 0`, there is a constant `C ≥ 0` such that all smooth Kähler potentials `φ₁, φ₂` with
`|φ₁|, |φ₂| ≤ M₀` satisfy `0 ≤ I(φ₁, φ₂)` and
`∫ ((φ₁ - φ₂) - ⨍ (φ₁ - φ₂))^2 dμ_σ ≤ C * max I(φ₁, φ₂) (I(φ₁, φ₂) ^ (1 / 2^(n - 1)))`. -/
theorem blocki_l2_stability_aubinI [BorelSpace M] [CompactSpace M] [T2Space M]
    [PreconnectedSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
        (hφ₁ : φ₁ ∈ σ.kahlerPotentials) (hφ₂ : φ₂ ∈ σ.kahlerPotentials),
        (∀ x, |φ₁ x| ≤ M₀) → (∀ x, |φ₂ x| ≤ M₀) →
        0 ≤ aubinIFunctional hσ hφ₁ hφ₂ ∧
          ∫ x, ((φ₁ x - φ₂ x) -
            ⨍ y, (φ₁ y - φ₂ y) ∂hσ.kahlerVolMeasure) ^ 2 ∂hσ.kahlerVolMeasure ≤
            C * max (aubinIFunctional hσ hφ₁ hφ₂)
              ((aubinIFunctional hσ hφ₁ hφ₂) ^ (1 / (2 : ℝ) ^ (n - 1))) := by
  obtain ⟨C, hC, hbl⟩ := hσ.blocki_l2_stability hn hn0 hM₀
  refine ⟨C, hC, fun φ₁ φ₂ hφ₁ hφ₂ hbd₁ hbd₂ ↦ ?_⟩
  simpa only [aubinIFunctional_def] using hbl φ₁ φ₂ hφ₁ hφ₂ hbd₁ hbd₂

end AubinEnergy

/-! ### Unconditional Kołodziej–Guo–Phong–Tong bounds and smooth Yau existence -/

section UnconditionalBounds

/-- **Unconditional Yau Smooth Complex Monge–Ampère Existence Theorem**: on a compact connected
Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, every smooth strictly positive
density `f` with `∫ f dμ_σ = Vol(M, σ)` admits a supremum-normalized smooth Kähler potential
`φ ∈ ℋ(M, σ)` solving `(σ + dd^c φ)^n / σ^n = f`. -/
theorem kolodziej_smooth_existence [BorelSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hf_pos : ∀ x, 0 < f x)
    (hf_int : ∫ x, f x ∂hσ.kahlerVolMeasure = (hσ.kahlerVolMeasure Set.univ).toReal) :
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      φ ∈ σ.kahlerPotentials ∧ sSup (Set.range φ) = 0 ∧
      ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = f x :=
  hσ.smoothYau_exists hn hn0 f hf_pos hf_int

/-- **Unconditional Kołodziej–Guo–Phong–Tong $L^p$–$L^\infty$ oscillation bound**: on a compact
connected Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for every `p ∈ (1, ∞)`
and finite `B < ∞`, there exists `C ≥ 0` such that every supremum-normalized smooth Kähler
potential `φ ∈ ℋ(M, σ)` with `‖(σ_φ)^n / σ^n‖_{L^p(μ_σ)} ≤ B` obeys `-C ≤ φ x ≤ 0` for all `x`. -/
theorem kolodziej_lp_linfty_osc_bound [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    [T2Space M] (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        φ ∈ σ.kahlerPotentials → sSup (Set.range φ) = 0 →
        eLpNorm (hσ.maRatio (σ.perturbedForm φ) hn) p hσ.kahlerVolMeasure ≤ B →
        ∀ x : M, -C ≤ φ x ∧ φ x ≤ 0 :=
  hσ.exists_gpt_osc_bound_of_smooth_yau hn hn0 (hσ.smoothYau_exists hn hn0) hp1 hptop hB

/-- **Unconditional Kołodziej–Guo–Phong–Tong $L^p \to C^0$ stability theorem**: on a compact
connected Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for every `p ∈ (1, ∞)`,
finite `B < ∞`, and `ε > 0`, there exists `δ > 0` such that any two supremum-normalized smooth
Kähler potentials `φ₁, φ₂ ∈ ℋ(M, σ)` whose Monge–Ampère ratios have `L^p`-norm at most `B` and
`L^p`-distance at most `δ` satisfy `|φ₁ x - φ₂ x| ≤ ε` everywhere on `M`. -/
theorem kolodziej_lp_c0_stability [BorelSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ₁ ∈ σ.kahlerPotentials → φ₂ ∈ σ.kahlerPotentials →
        sSup (Set.range φ₁) = 0 → sSup (Set.range φ₂) = 0 →
        eLpNorm (hσ.maRatio (σ.perturbedForm φ₁) hn) p hσ.kahlerVolMeasure ≤ B →
        eLpNorm (hσ.maRatio (σ.perturbedForm φ₂) hn) p hσ.kahlerVolMeasure ≤ B →
        eLpNorm (fun x ↦ hσ.maRatio (σ.perturbedForm φ₁) hn x -
            hσ.maRatio (σ.perturbedForm φ₂) hn x) p hσ.kahlerVolMeasure ≤ ENNReal.ofReal δ →
        ∀ x : M, |φ₁ x - φ₂ x| ≤ ε :=
  hσ.exists_gpt_stability_of_smooth_yau hn hn0 (hσ.smoothYau_exists hn hn0) hp1 hptop hB hε

/-- **Błocki's Aleksandrov–Bakelman–Pucci $L^\infty \to C^0$ bound**: on a compact connected
Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for every pointwise upper bound `B` on the
Monge–Ampère ratio, there exists `C ≥ 0` such that every supremum-normalized smooth Kähler
potential `φ ∈ ℋ(M, σ)` with `(σ_φ)^n / σ^n ≤ B` everywhere obeys `-C ≤ φ x ≤ 0`. -/
theorem kolodziej_linfty_c0_bound_abp [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ∈ σ.kahlerPotentials, sSup (Set.range φ) = 0 →
        (∀ x, hσ.maRatio (σ.perturbedForm φ) hn x ≤ B) →
        ∀ x, -C ≤ φ x ∧ φ x ≤ 0 :=
  hσ.exists_c0_bound_of_maRatio_le hn hn0 B

/-- **Uniform sublevel capacity decay for normalized Kähler potentials**: on a compact connected
Hausdorff Kähler manifold `(M, σ)` of positive complex dimension, there exists a uniform constant
`C ≥ 0` such that every supremum-normalized smooth Kähler potential `φ ∈ ℋ(M, σ)` and every `t > 0`
satisfy `cap_σ({x | φ x < -t}) ≤ ENNReal.ofReal (C / t)`. -/
theorem kolodziej_sublevel_capacity_uniform_decay [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M]
    (hσ : σ.IsKahler E) (hn0 : 0 < Module.finrank ℂ E) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ∈ σ.kahlerPotentials, sSup (Set.range φ) = 0 →
        ∀ {t : ℝ}, 0 < t →
          kahlerMongeAmpereCap hσ {x | φ x < -t} ≤ ENNReal.ofReal (C / t) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨L, hL_nn, hL⟩ :=
    hσ.exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup (Q := 1) le_rfl
  set C : ℝ := L + (Module.finrank ℂ E : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun φ hφ hsup t ht ↦ ?_⟩
  have hbdd : BddAbove (Set.range φ) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image φ.contMDiff.continuous).bddAbove
  have hφ_le : ∀ x, φ x ≤ 0 := fun x ↦ hsup ▸ le_csSup hbdd ⟨x, rfl⟩
  have hInt_le : ∫ x, (-φ x) ∂hσ.kahlerVolMeasure ≤ L := by
    have h1 : ∫ x, (-φ x) ^ (1 : ℝ) ∂hσ.kahlerVolMeasure ≤ L := hL φ hφ hsup
    simpa only [Real.rpow_one] using h1
  have hsub : {x : M | φ x < -t} ⊆ {x : M | φ x ≤ -t} := fun _ hx ↦
    Set.mem_ofPred.mpr (le_of_lt (Set.mem_ofPred.mp hx))
  calc kahlerMongeAmpereCap hσ {x | φ x < -t}
      ≤ kahlerMongeAmpereCap hσ {x | φ x ≤ -t} := kahlerMongeAmpereCap_mono hσ hsub
    _ ≤ ENNReal.ofReal
          ((∫ x, (-φ x) ∂hσ.kahlerVolMeasure +
            (Module.finrank ℂ E : ℝ) * (hσ.kahlerVolMeasure Set.univ).toReal) / t) :=
        kahlerMongeAmpereCap_sublevel_le hσ rfl hn0 hφ hφ_le ht
    _ ≤ ENNReal.ofReal (C / t) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by dsimp only [C]; linarith) ht.le)

/-- **Total-mass conservation of the Monge–Ampère ratio**: on a compact Hausdorff Kähler manifold
`(M, σ)` of complex dimension `n ≥ 1`, every smooth Kähler potential `φ ∈ ℋ(M, σ)` satisfies
`∫ maRatio (σ_φ) dμ_σ = Vol(M, σ)`. -/
theorem integral_maRatio_perturbedForm [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials) :
    ∫ x, hσ.maRatio (σ.perturbedForm φ) hn x ∂hσ.kahlerVolMeasure =
      (hσ.kahlerVolMeasure Set.univ).toReal := by
  have hτ : (σ.perturbedForm φ).IsKahler E := hσ.isKahler_perturbedForm_of_mem hφ
  set f : M → ℝ := hσ.maRatio (σ.perturbedForm φ) hn
  have hf_cont : Continuous f := (hσ.contMDiff_maRatio (σ.perturbedForm φ) hn).continuous
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ (hσ.maRatio_pos hτ hn x).le
  have hf_int : Integrable f hσ.kahlerVolMeasure :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂hσ.kahlerVolMeasure = hσ.kahlerVolMeasure Set.univ := by
    calc ∫⁻ x, ENNReal.ofReal (f x) ∂hσ.kahlerVolMeasure
        = (hσ.kahlerVolMeasure.withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ := by
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ = hτ.kahlerVolMeasure Set.univ := by
          rw [hσ.kahlerVolMeasure_eq_withDensity_maRatio hτ hn]
      _ = hσ.kahlerVolMeasure Set.univ := hσ.kahlerVolMeasure_perturbed_univ hn hn0 hφ
  have hofReal : ENNReal.ofReal (∫ x, f x ∂hσ.kahlerVolMeasure) =
      ENNReal.ofReal (hσ.kahlerVolMeasure Set.univ).toReal := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hlint,
      ENNReal.ofReal_toReal (measure_ne_top hσ.kahlerVolMeasure Set.univ)]
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn) ENNReal.toReal_nonneg).mp hofReal

end UnconditionalBounds

/-! ### Non-degenerate and sharpness witnesses -/

section Witnesses

/-- **Non-degenerate witness on the Gaussian complex torus `ℂ / (ℤ + ℤ i)`**: the torus has
strictly positive finite Kähler volume, `aubinIFunctional` vanishes on the zero potential, and the
unconditional Kołodziej–Guo–Phong–Tong $L^2$–$L^\infty$ oscillation bound is non-vacuously
inhabited by the zero potential. -/
private theorem complexMongeAmpereBounds_gaussianTorus_witness :
    let _ : MeasurableSpace PaperLib.Geometry.Complex.GaussianComplexTorus :=
      borel PaperLib.Geometry.Complex.GaussianComplexTorus
    let hσ := PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm
    let h0 := hσ.zero_mem_kahlerPotentials
    let B : ℝ≥0∞ := (hσ.kahlerVolMeasure Set.univ) ^ ((1 : ℝ) / 2)
    0 < hσ.kahlerVolMeasure Set.univ ∧
      aubinIFunctional hσ h0 h0 = 0 ∧
      eLpNorm (hσ.maRatio (PaperLib.Geometry.Complex.gaussianTorusKahlerForm.perturbedForm 0)
        (Module.finrank_self ℂ)) 2 hσ.kahlerVolMeasure ≤ B ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ φ : C^∞⟮𝓘(ℝ, ℂ), PaperLib.Geometry.Complex.GaussianComplexTorus; 𝓘(ℝ, ℝ), ℝ⟯,
          φ ∈ PaperLib.Geometry.Complex.gaussianTorusKahlerForm.kahlerPotentials →
          sSup (Set.range φ) = 0 →
          eLpNorm (hσ.maRatio (PaperLib.Geometry.Complex.gaussianTorusKahlerForm.perturbedForm φ)
            (Module.finrank_self ℂ)) 2 hσ.kahlerVolMeasure ≤ B →
          ∀ x : PaperLib.Geometry.Complex.GaussianComplexTorus, -C ≤ φ x ∧ φ x ≤ 0 := by
  let _ : MeasurableSpace PaperLib.Geometry.Complex.GaussianComplexTorus :=
    borel PaperLib.Geometry.Complex.GaussianComplexTorus
  have _ : BorelSpace PaperLib.Geometry.Complex.GaussianComplexTorus := ⟨rfl⟩
  have _ : Nonempty PaperLib.Geometry.Complex.GaussianComplexTorus := ⟨Quotient.mk _ 0⟩
  set hσ := PaperLib.Geometry.Complex.isKahler_gaussianTorusKahlerForm
  set hn : Module.finrank ℂ ℂ = 1 := Module.finrank_self ℂ
  have hn0 : 0 < 1 := zero_lt_one
  set B : ℝ≥0∞ := (hσ.kahlerVolMeasure Set.univ) ^ ((1 : ℝ) / 2)
  have hB : B ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top hσ.kahlerVolMeasure Set.univ)
  refine ⟨hσ.kahlerVolMeasure_univ_pos, aubinIFunctional_self hσ hσ.zero_mem_kahlerPotentials, ?_,
    kolodziej_lp_linfty_osc_bound hσ hn hn0 (p := 2) (by norm_num) (by norm_num) hB⟩
  have hma0 : hσ.maRatio
      (PaperLib.Geometry.Complex.gaussianTorusKahlerForm.perturbedForm 0) hn = fun _ ↦ (1 : ℝ) := by
    ext x
    rw [PaperLib.Geometry.Complex.gaussianTorusKahlerForm.perturbedForm_zero, hσ.maRatio_self hn x]
  rw [hma0, eLpNorm_const' (c := (1 : ℝ)) (by norm_num) (by norm_num)]
  simp

/-- **Total-mass sharpness witness**: on any nonempty compact Hausdorff Kähler manifold `(M, σ)` of
complex dimension `n ≥ 1`, no smooth Kähler potential `φ ∈ ℋ(M, σ)` can have constant Monge–Ampère
ratio `c ≠ 1`, because cohomological volume invariance forces `∫ maRatio (σ_φ) dμ_σ = Vol(M, σ)`. -/
private theorem complexMongeAmpereBounds_mass_sharpness_witness [BorelSpace M] [CompactSpace M]
    [T2Space M] [Nonempty M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {c : ℝ} (hc : c ≠ 1) :
    ¬ ∃ φ ∈ σ.kahlerPotentials, ∀ x, hσ.maRatio (σ.perturbedForm φ) hn x = c := by
  rintro ⟨φ, hφ, hconst⟩
  have hint := integral_maRatio_perturbedForm hσ hn hn0 hφ
  simp_rw [hconst] at hint
  rw [integral_const, Measure.real, smul_eq_mul] at hint
  have hV_pos : 0 < (hσ.kahlerVolMeasure Set.univ).toReal :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne'
      (measure_ne_top hσ.kahlerVolMeasure Set.univ)
  have hc1 : c = 1 := by
    have hmul : (hσ.kahlerVolMeasure Set.univ).toReal * c =
        (hσ.kahlerVolMeasure Set.univ).toReal * 1 := by linarith
    exact mul_left_cancel₀ hV_pos.ne' hmul
  exact hc hc1

end Witnesses

end PaperLib.MongeAmpere.Regularity
