/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.CompactResistanceDirichlet
public import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.HuntResolventBridge

import PaperLib.Analysis.Semigroups.Ergodic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips

/-!
# Feller Semigroups on Compact Resistance Spaces via Hille–Yosida Generation

Constructs the conservative, `μ`-symmetric `C₀`-Feller semigroup on a compact Kigami resistance
metric space `(K, d, μ)` unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without invoking any Hunt-process or scaling-limit axioms:

1. **Continuous resolvents `PaperLib.Analysis.kigamiResolventMap` and
   `PaperLib.Analysis.kigamiResolventCLM`**:
   extracts the unique continuous variational resolvent from
   `PaperLib.Analysis.exists_continuous_resolvent_kigamiDirichletForm` as
   `kigamiResolventMap μ hd hα` on `C(K, ℝ)` and lifts it to `kigamiResolventCLM μ hd hα` on
   `C₀(K, ℝ)`, establishing positivity, the sub-Markovian bound `0 ≤ α * R_α g ≤ 1` for
   `0 ≤ g ≤ 1`, `‖α • R_α‖ ≤ 1`, the resolvent identity, injectivity, and `L²(μ)` symmetry.
2. **Uniform strong resolvent continuity
   (`PaperLib.Analysis.tendsto_smul_kigamiResolventMap_atTop`)**:
   proves `α • R_α f → f` uniformly in `C(K, ℝ)` (and `C₀(K, ℝ)`) as `α → ∞`, first for
   finite-energy functions via Euler–Lagrange energy stability `ℰ(α R_α f) ≤ ℰ(f)`, `L²(μ)`
   convergence `α R_α f → f`, and a uniform covering-ball oscillation-to-`L²` estimate, and then
   for all continuous functions by Stone–Weierstrass density and contraction.
3. **Feller generator and Hille–Yosida semigroup**:
   defines `PaperLib.Analysis.kigamiFellerGenerator` and obtains
   `PaperLib.Analysis.kigamiFellerSemigroup μ hd` via
   `ProbabilityTheory.FellerSemigroup.ofHilleYosida_of_surjective`, identifies its resolvents,
   proves `L²(μ)` symmetry via Yosida exponentials, proves conservativity (`T_t 1 = 1`), and
   constructs the unique regular Riesz–Markov transition probability measures
   (`PaperLib.Analysis.isProbabilityMeasure_of_integral_kigamiFellerSemigroup_eq`,
   `PaperLib.Analysis.existsUnique_regular_kigamiFellerSemigroup_measure`).
-/

public section

noncomputable section

open Analysis Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal InnerProductSpace NNReal
open scoped Topology ZeroAtInfty

namespace PaperLib.Analysis

/-! ### 1. Continuous Variational Resolvents on `C(K, ℝ)` and `C₀(K, ℝ)` -/

section ContinuousResolventOperators

private lemma kigamiPolarizedEnergy_const_left {K : Type*} {R : K → K → ℝ}
    (hR : IsKigamiResistanceMetric R) (c : ℝ) {v : K → ℝ}
    (hv : kigamiResistanceENNReal R v < ⊤) :
    kigamiPolarizedEnergy R (fun _ ↦ c) v = 0 := by
  have hc_fin : kigamiResistanceENNReal R (fun _ ↦ c) < ⊤ := by
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top
  have hsq := abs_kigamiPolarizedEnergy_le hR hc_fin hv
  rw [kigamiResistanceENNReal_const, ENNReal.toReal_zero, zero_mul] at hsq
  exact abs_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma continuous_nonneg_of_ae_nonneg {K : Type*} [TopologicalSpace K]
    [MeasurableSpace K] {μ : Measure K} [μ.IsOpenPosMeasure] {f : K → ℝ}
    (hf : Continuous f) (hae : (0 : K → ℝ) ≤ᵐ[μ] f) : ∀ x : K, 0 ≤ f x := by
  have hmin : (fun x ↦ min (f x) 0) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
    hae.mono fun x hx ↦ min_eq_right hx
  have heq := μ.eq_of_ae_eq hmin (hf.min continuous_const) continuous_const
  intro x
  exact min_eq_right_iff.mp (congrFun heq x)

private lemma continuous_le_one_of_ae_le_one {K : Type*} [TopologicalSpace K]
    [MeasurableSpace K] {μ : Measure K} [μ.IsOpenPosMeasure] {f : K → ℝ}
    (hf : Continuous f) (hae : f ≤ᵐ[μ] (1 : K → ℝ)) : ∀ x : K, f x ≤ 1 := by
  have hmax : (fun x ↦ max (f x) 1) =ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
    hae.mono fun x hx ↦ max_eq_right hx
  have heq := μ.eq_of_ae_eq hmax (hf.max continuous_const) continuous_const
  intro x
  exact max_eq_right_iff.mp (congrFun heq x)

private lemma continuous_integrable_compact {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {f : K → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))

/-- Canonical continuous variational `α`-resolvent map `R_α : C(K, ℝ) → C(K, ℝ)` associated
with `kigamiDirichletForm μ hd` for `α > 0`. -/
def kigamiResolventMap {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) : C(K, ℝ) :=
  ⟨Classical.choose (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g),
    (Classical.choose_spec (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g)).1⟩

/-- Definitional unfolding of `PaperLib.Analysis.kigamiResolventMap`. -/
theorem kigamiResolventMap_def {α : ℝ} (hα : 0 < α) :
    kigamiResolventMap μ hd hα = fun g ↦
      ⟨Classical.choose (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g),
        (Classical.choose_spec (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g)).1⟩ := by
  ext g x
  rw [kigamiResolventMap]

/-- Every `kigamiResolventMap μ hd hα g` has finite Kigami resistance energy. -/
theorem kigamiResolventMap_energy_lt_top {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    kigamiResistanceENNReal (dist : K → K → ℝ) (kigamiResolventMap μ hd hα g) < ⊤ :=
  (Classical.choose_spec (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g)).2.1

/-- `kigamiResolventMap μ hd hα g` agrees `μ`-almost everywhere with the `L²(μ)` Dirichlet
resolvent of `g`. -/
theorem kigamiResolventMap_ae_eq_dirichletResolvent {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    ((kigamiResolventMap μ hd hα g : C(K, ℝ)) : K → ℝ) =ᵐ[μ]
      (((kigamiDirichletForm μ hd).resolvent hα
        (ContinuousMap.toLp 2 μ ℝ g) : (kigamiDirichletForm μ hd).domain) : Lp ℝ 2 μ) :=
  (Classical.choose_spec (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g)).2.2.1

/-- Identification of the `L²(μ)` class of `kigamiResolventMap μ hd hα g` with
`(kigamiDirichletForm μ hd).resolvent hα (toLp g)`. -/
theorem kigamiResolventMap_toLp_eq {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    ContinuousMap.toLp 2 μ ℝ (kigamiResolventMap μ hd hα g) =
      (((kigamiDirichletForm μ hd).resolvent hα
        (ContinuousMap.toLp 2 μ ℝ g) : (kigamiDirichletForm μ hd).domain) : Lp ℝ 2 μ) :=
  Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ _).trans
    (kigamiResolventMap_ae_eq_dirichletResolvent μ hd hα g))

/-- Euler–Lagrange variational identity satisfied by `kigamiResolventMap μ hd hα g`. -/
theorem kigamiResolventMap_eulerLagrange {α : ℝ} (hα : 0 < α) (g : C(K, ℝ))
    {v : C(K, ℝ)} (hv : kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤) :
    kigamiPolarizedEnergy (dist : K → K → ℝ) (kigamiResolventMap μ hd hα g) v +
        α * ∫ x, kigamiResolventMap μ hd hα g x * v x ∂μ =
      ∫ x, g x * v x ∂μ :=
  ((Classical.choose_spec (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g)).2.2.2.1
    v hv).1

/-- Quadratic coercivity inequality satisfied by `kigamiResolventMap μ hd hα g`. -/
theorem kigamiResolventMap_coercive {α : ℝ} (hα : 0 < α) (g : C(K, ℝ))
    {v : C(K, ℝ)} (hv : kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤) :
    (kigamiResistanceENNReal (dist : K → K → ℝ) (kigamiResolventMap μ hd hα g)).toReal +
        α * ∫ x, (kigamiResolventMap μ hd hα g x) ^ 2 ∂μ -
        2 * ∫ x, g x * kigamiResolventMap μ hd hα g x ∂μ +
        α * ∫ x, (v x - kigamiResolventMap μ hd hα g x) ^ 2 ∂μ ≤
      (kigamiResistanceENNReal (dist : K → K → ℝ) v).toReal +
        α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, g x * v x ∂μ :=
  ((Classical.choose_spec (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g)).2.2.2.1
    v hv).2

/-- Uniqueness of `kigamiResolventMap μ hd hα g` among continuous finite-energy solutions of the
Euler–Lagrange equation. -/
theorem eq_kigamiResolventMap_of_eulerLagrange {α : ℝ} (hα : 0 < α) {g u : C(K, ℝ)}
    (hu_fin : kigamiResistanceENNReal (dist : K → K → ℝ) u < ⊤)
    (hu_el : ∀ v : C(K, ℝ), kigamiResistanceENNReal (dist : K → K → ℝ) v < ⊤ →
      kigamiPolarizedEnergy (dist : K → K → ℝ) u v + α * ∫ x, u x * v x ∂μ =
        ∫ x, g x * v x ∂μ) :
    u = kigamiResolventMap μ hd hα g := by
  have huniq := (Classical.choose_spec
    (exists_continuous_resolvent_kigamiDirichletForm μ hd hα g)).2.2.2.2 u u.continuous hu_fin
    (Or.inl hu_el)
  exact DFunLike.ext' huniq

/-- Additivity of `PaperLib.Analysis.kigamiResolventMap`. -/
theorem kigamiResolventMap_add {α : ℝ} (hα : 0 < α) (g₁ g₂ : C(K, ℝ)) :
    kigamiResolventMap μ hd hα (g₁ + g₂) =
      kigamiResolventMap μ hd hα g₁ + kigamiResolventMap μ hd hα g₂ := by
  have hlp : ContinuousMap.toLp 2 μ ℝ (kigamiResolventMap μ hd hα (g₁ + g₂)) =
      ContinuousMap.toLp 2 μ ℝ
        (kigamiResolventMap μ hd hα g₁ + kigamiResolventMap μ hd hα g₂) := by
    rw [kigamiResolventMap_toLp_eq, map_add, map_add, Submodule.coe_add, map_add,
      ← kigamiResolventMap_toLp_eq, ← kigamiResolventMap_toLp_eq]
  have hae : ((kigamiResolventMap μ hd hα (g₁ + g₂) : C(K, ℝ)) : K → ℝ) =ᵐ[μ]
      ((kigamiResolventMap μ hd hα g₁ + kigamiResolventMap μ hd hα g₂ : C(K, ℝ)) : K → ℝ) := by
    filter_upwards
      [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (kigamiResolventMap μ hd hα (g₁ + g₂)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
        (kigamiResolventMap μ hd hα g₁ + kigamiResolventMap μ hd hα g₂)] with x h1 h2
    rw [← h1, hlp, h2]
  exact DFunLike.ext' (μ.eq_of_ae_eq hae (map_continuous _) (map_continuous _))

/-- Scalar homogeneity of `PaperLib.Analysis.kigamiResolventMap`. -/
theorem kigamiResolventMap_smul {α : ℝ} (hα : 0 < α) (c : ℝ) (g : C(K, ℝ)) :
    kigamiResolventMap μ hd hα (c • g) = c • kigamiResolventMap μ hd hα g := by
  have hlp : ContinuousMap.toLp 2 μ ℝ (kigamiResolventMap μ hd hα (c • g)) =
      ContinuousMap.toLp 2 μ ℝ (c • kigamiResolventMap μ hd hα g) := by
    rw [kigamiResolventMap_toLp_eq, map_smul, map_smul, Submodule.coe_smul, map_smul,
      ← kigamiResolventMap_toLp_eq]
  have hae : ((kigamiResolventMap μ hd hα (c • g) : C(K, ℝ)) : K → ℝ) =ᵐ[μ]
      ((c • kigamiResolventMap μ hd hα g : C(K, ℝ)) : K → ℝ) := by
    filter_upwards
      [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (kigamiResolventMap μ hd hα (c • g)),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ
        (c • kigamiResolventMap μ hd hα g)] with x h1 h2
    rw [← h1, hlp, h2]
  exact DFunLike.ext' (μ.eq_of_ae_eq hae (map_continuous _) (map_continuous _))

/-- `kigamiResolventMap` preserves `0`. -/
@[simp, grind =]
theorem kigamiResolventMap_zero {α : ℝ} (hα : 0 < α) :
    kigamiResolventMap μ hd hα 0 = 0 := by
  simpa only [zero_smul] using kigamiResolventMap_smul μ hd hα (0 : ℝ) 0

/-- Subtractivity of `PaperLib.Analysis.kigamiResolventMap`. -/
theorem kigamiResolventMap_sub {α : ℝ} (hα : 0 < α) (g₁ g₂ : C(K, ℝ)) :
    kigamiResolventMap μ hd hα (g₁ - g₂) =
      kigamiResolventMap μ hd hα g₁ - kigamiResolventMap μ hd hα g₂ := by
  rw [sub_eq_add_neg, kigamiResolventMap_add,
    show -g₂ = (-1 : ℝ) • g₂ from (neg_one_smul ℝ g₂).symm, kigamiResolventMap_smul,
    neg_one_smul, ← sub_eq_add_neg]

/-- Action of `kigamiResolventMap` on constant functions: `R_α c = α⁻¹ * c`. -/
theorem kigamiResolventMap_const {α : ℝ} (hα : 0 < α) (c : ℝ) :
    kigamiResolventMap μ hd hα (ContinuousMap.const K c) = ContinuousMap.const K (α⁻¹ * c) := by
  refine (eq_kigamiResolventMap_of_eulerLagrange μ hd hα ?_ fun v hv ↦ ?_).symm
  · change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ α⁻¹ * c) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top
  · have hpol : kigamiPolarizedEnergy (dist : K → K → ℝ) (ContinuousMap.const K (α⁻¹ * c)) v =
        0 := kigamiPolarizedEnergy_const_left hd (α⁻¹ * c) hv
    rw [hpol, zero_add, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    simp only [ContinuousMap.const_apply]
    field_simp [hα.ne']

/-- Action of `kigamiResolventMap` on the constant function `1`: `R_α 1 = α⁻¹ • 1`. -/
theorem kigamiResolventMap_one {α : ℝ} (hα : 0 < α) :
    kigamiResolventMap μ hd hα (1 : C(K, ℝ)) = α⁻¹ • (1 : C(K, ℝ)) := by
  have h := kigamiResolventMap_const μ hd hα (1 : ℝ)
  rw [show ContinuousMap.const K (1 : ℝ) = (1 : C(K, ℝ)) from by ext; rfl] at h
  rw [h]
  ext x
  simp

/-- Pointwise nonnegativity preservation for `PaperLib.Analysis.kigamiResolventMap`:
if `0 ≤ g` everywhere, then `0 ≤ R_α g` everywhere. -/
theorem kigamiResolventMap_nonneg {α : ℝ} (hα : 0 < α)
    {g : C(K, ℝ)} (hg : ∀ x : K, 0 ≤ g x) (x : K) :
    0 ≤ kigamiResolventMap μ hd hα g x := by
  have hg_ae : (0 : K → ℝ) ≤ᵐ[μ] (ContinuousMap.toLp 2 μ ℝ g : K → ℝ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with y hy
    rw [hy]
    exact hg y
  have hres_ae :=
    PaperLib.ProbabilityTheory.SymmetricDirichletForm.resolvent_nonneg_of_nonneg
      (kigamiDirichletForm μ hd) hα hg_ae
  have hu_ae : (0 : K → ℝ) ≤ᵐ[μ] (kigamiResolventMap μ hd hα g : K → ℝ) := by
    filter_upwards [hres_ae, kigamiResolventMap_ae_eq_dirichletResolvent μ hd hα g] with y hy1 hy2
    exact hy1.trans_eq hy2.symm
  exact continuous_nonneg_of_ae_nonneg (kigamiResolventMap μ hd hα g).continuous hu_ae x

/-- Pointwise order preservation for `PaperLib.Analysis.kigamiResolventMap`. -/
theorem kigamiResolventMap_mono {α : ℝ} (hα : 0 < α)
    {g₁ g₂ : C(K, ℝ)} (hgg : ∀ x : K, g₁ x ≤ g₂ x) (x : K) :
    kigamiResolventMap μ hd hα g₁ x ≤ kigamiResolventMap μ hd hα g₂ x := by
  have hdiff := kigamiResolventMap_nonneg μ hd hα (g := g₂ - g₁)
    (fun y ↦ sub_nonneg.mpr (hgg y)) x
  rw [kigamiResolventMap_sub, ContinuousMap.sub_apply, sub_nonneg] at hdiff
  exact hdiff

/-- Sub-Markovian bound for `PaperLib.Analysis.kigamiResolventMap`: if `0 ≤ g ≤ 1` everywhere, then
`0 ≤ α * R_α g ≤ 1` everywhere. -/
theorem smul_kigamiResolventMap_le_one {α : ℝ} (hα : 0 < α)
    {g : C(K, ℝ)} (hg : ∀ x : K, 0 ≤ g x ∧ g x ≤ 1) (x : K) :
    0 ≤ α * kigamiResolventMap μ hd hα g x ∧ α * kigamiResolventMap μ hd hα g x ≤ 1 := by
  have hg0 : (0 : K → ℝ) ≤ᵐ[μ] (ContinuousMap.toLp 2 μ ℝ g : K → ℝ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with y hy
    rw [hy]
    exact (hg y).1
  have hg1 : (ContinuousMap.toLp 2 μ ℝ g : K → ℝ) ≤ᵐ[μ] (1 : K → ℝ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with y hy
    rw [hy]
    exact (hg y).2
  have hmark := (kigamiDirichletForm μ hd).resolvent_isMarkovian hα hg0 hg1
  have hae0 : (0 : K → ℝ) ≤ᵐ[μ] fun y ↦ α * kigamiResolventMap μ hd hα g y := by
    filter_upwards [hmark.1,
      Lp.coeFn_smul α (((kigamiDirichletForm μ hd).resolvent hα
        (ContinuousMap.toLp 2 μ ℝ g) : (kigamiDirichletForm μ hd).domain) : Lp ℝ 2 μ),
      kigamiResolventMap_ae_eq_dirichletResolvent μ hd hα g] with y hy1 hsm hy2
    rw [hsm, Pi.smul_apply, smul_eq_mul, ← hy2] at hy1
    exact hy1
  have hae1 : (fun y ↦ α * kigamiResolventMap μ hd hα g y) ≤ᵐ[μ] (1 : K → ℝ) := by
    filter_upwards [hmark.2,
      Lp.coeFn_smul α (((kigamiDirichletForm μ hd).resolvent hα
        (ContinuousMap.toLp 2 μ ℝ g) : (kigamiDirichletForm μ hd).domain) : Lp ℝ 2 μ),
      kigamiResolventMap_ae_eq_dirichletResolvent μ hd hα g] with y hy1 hsm hy2
    rw [hsm, Pi.smul_apply, smul_eq_mul, ← hy2] at hy1
    exact hy1
  have hcont : Continuous (fun y ↦ α * kigamiResolventMap μ hd hα g y) :=
    continuous_const.mul (kigamiResolventMap μ hd hα g).continuous
  exact ⟨continuous_nonneg_of_ae_nonneg hcont hae0 x,
    continuous_le_one_of_ae_le_one hcont hae1 x⟩

/-- Norm bound `‖kigamiResolventMap μ hd hα g‖ ≤ α⁻¹ * ‖g‖`. -/
theorem norm_kigamiResolventMap_le {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    ‖kigamiResolventMap μ hd hα g‖ ≤ α⁻¹ * ‖g‖ := by
  refine (ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg g))).mpr
    fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have h1 : ∀ y : K, g y ≤ (ContinuousMap.const K ‖g‖) y := fun y ↦ by
    simpa [Real.norm_eq_abs] using (le_abs_self (g y)).trans (g.norm_coe_le_norm y)
  have h2 : ∀ y : K, (ContinuousMap.const K (-‖g‖)) y ≤ g y := fun y ↦ by
    simpa [Real.norm_eq_abs] using neg_le_of_abs_le
      (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y)
  have hupper := kigamiResolventMap_mono μ hd hα h1 x
  rw [kigamiResolventMap_const, ContinuousMap.const_apply] at hupper
  have hlower := kigamiResolventMap_mono μ hd hα h2 x
  rw [kigamiResolventMap_const, ContinuousMap.const_apply] at hlower
  exact ⟨by linarith, hupper⟩

/-- Normalized resolvent contraction bound `‖α • kigamiResolventMap μ hd hα g‖ ≤ ‖g‖`. -/
theorem norm_smul_kigamiResolventMap_le {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    ‖α • kigamiResolventMap μ hd hα g‖ ≤ ‖g‖ := by
  rw [norm_smul, Real.norm_of_nonneg hα.le]
  calc α * ‖kigamiResolventMap μ hd hα g‖ ≤ α * (α⁻¹ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (norm_kigamiResolventMap_le μ hd hα g) hα.le
    _ = ‖g‖ := by rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]

/-- Continuous linear `α`-resolvent `kigamiResolventCLM μ hd hα : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ)`
obtained by lifting `kigamiResolventMap μ hd hα` along
`ContinuousMap.liftZeroAtInftyLinearIsometryEquiv`. -/
def kigamiResolventCLM {α : ℝ} (hα : 0 < α) : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) :=
  let e := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ
  LinearMap.mkContinuous
    { toFun := fun f ↦ e (kigamiResolventMap μ hd hα (e.symm f))
      map_add' := fun f₁ f₂ ↦ by simp [kigamiResolventMap_add]
      map_smul' := fun c f ↦ by simp [kigamiResolventMap_smul] }
    α⁻¹ fun f ↦ by
      change ‖e (kigamiResolventMap μ hd hα (e.symm f))‖ ≤ α⁻¹ * ‖f‖
      rw [e.norm_map, ← e.symm.norm_map f]
      exact norm_kigamiResolventMap_le μ hd hα (e.symm f)

/-- Definitional unfolding of `PaperLib.Analysis.kigamiResolventCLM`. -/
theorem kigamiResolventCLM_def {α : ℝ} (hα : 0 < α) (f : C₀(K, ℝ)) :
    kigamiResolventCLM μ hd hα f =
      ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ
        (kigamiResolventMap μ hd hα
          ((ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ).symm f)) := by
  rw [kigamiResolventCLM]; rfl

/-- Pointwise evaluation formula for `PaperLib.Analysis.kigamiResolventCLM`. -/
@[simp, grind =]
theorem kigamiResolventCLM_apply {α : ℝ} (hα : 0 < α) (f : C₀(K, ℝ)) (x : K) :
    kigamiResolventCLM μ hd hα f x = kigamiResolventMap μ hd hα f.toContinuousMap x := by
  rw [kigamiResolventCLM]; rfl

/-- Positivity preservation for `PaperLib.Analysis.kigamiResolventCLM`. -/
theorem kigamiResolventCLM_nonneg {α : ℝ} (hα : 0 < α)
    {f : C₀(K, ℝ)} (hf : ∀ x : K, 0 ≤ f x) (x : K) :
    0 ≤ kigamiResolventCLM μ hd hα f x :=
  kigamiResolventMap_nonneg μ hd hα hf x

/-- Sub-Markovian bound for `PaperLib.Analysis.kigamiResolventCLM`. -/
theorem smul_kigamiResolventCLM_le_one {α : ℝ} (hα : 0 < α)
    {f : C₀(K, ℝ)} (hf : ∀ x : K, 0 ≤ f x ∧ f x ≤ 1) (x : K) :
    0 ≤ α * kigamiResolventCLM μ hd hα f x ∧ α * kigamiResolventCLM μ hd hα f x ≤ 1 :=
  smul_kigamiResolventMap_le_one μ hd hα hf x

/-- Operator norm bound `‖kigamiResolventCLM μ hd hα‖ ≤ α⁻¹`. -/
theorem norm_kigamiResolventCLM_le {α : ℝ} (hα : 0 < α) :
    ‖kigamiResolventCLM μ hd hα‖ ≤ α⁻¹ := by
  rw [kigamiResolventCLM]
  exact LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hα.le) _

/-- Normalized resolvent contraction bound `‖α • kigamiResolventCLM μ hd hα‖ ≤ 1`. -/
theorem norm_smul_kigamiResolventCLM_le {α : ℝ} (hα : 0 < α) :
    ‖α • kigamiResolventCLM μ hd hα‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg hα.le]
  calc α * ‖kigamiResolventCLM μ hd hα‖ ≤ α * α⁻¹ :=
        mul_le_mul_of_nonneg_left (norm_kigamiResolventCLM_le μ hd hα) hα.le
    _ = 1 := mul_inv_cancel₀ hα.ne'

/-- **Resolvent identity** for `PaperLib.Analysis.kigamiResolventCLM`:
`R_α - R_β = (β - α) • (R_α ∘L R_β)` for all `α, β > 0`. -/
theorem kigamiResolventCLM_identity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    kigamiResolventCLM μ hd hα - kigamiResolventCLM μ hd hβ =
      (β - α) • (kigamiResolventCLM μ hd hα ∘L kigamiResolventCLM μ hd hβ) := by
  ext f x
  let g := f.toContinuousMap
  let lhs := kigamiResolventMap μ hd hα g - kigamiResolventMap μ hd hβ g
  let rhs := (β - α) • kigamiResolventMap μ hd hα (kigamiResolventMap μ hd hβ g)
  have hlp : ContinuousMap.toLp 2 μ ℝ lhs = ContinuousMap.toLp 2 μ ℝ rhs := by
    have hid := (kigamiDirichletForm μ hd).resolvent_identity hα hβ (ContinuousMap.toLp 2 μ ℝ g)
    have hcoe := congrArg (fun v : (kigamiDirichletForm μ hd).domain ↦ (v : Lp ℝ 2 μ)) hid
    rw [Submodule.coe_sub, Submodule.coe_smul] at hcoe
    dsimp only [lhs, rhs]
    rw [map_sub, map_smul, kigamiResolventMap_toLp_eq, kigamiResolventMap_toLp_eq,
      kigamiResolventMap_toLp_eq, kigamiResolventMap_toLp_eq]
    exact hcoe
  have hae : (lhs : K → ℝ) =ᵐ[μ] (rhs : K → ℝ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ lhs,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ rhs] with y h1 h2
    rw [← h1, hlp, h2]
  have heq := μ.eq_of_ae_eq hae lhs.continuous rhs.continuous
  exact congrFun heq x

/-- Commutativity of `PaperLib.Analysis.kigamiResolventCLM` across positive spectral parameters. -/
theorem kigamiResolventCLM_comm {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    kigamiResolventCLM μ hd hα ∘L kigamiResolventCLM μ hd hβ =
      kigamiResolventCLM μ hd hβ ∘L kigamiResolventCLM μ hd hα := by
  by_cases hab : α = β
  · subst hab; rfl
  · have h1 := kigamiResolventCLM_identity μ hd hα hβ
    have h2 := kigamiResolventCLM_identity μ hd hβ hα
    have hcomb : (β - α) • (kigamiResolventCLM μ hd hα ∘L kigamiResolventCLM μ hd hβ) =
        (β - α) • (kigamiResolventCLM μ hd hβ ∘L kigamiResolventCLM μ hd hα) := by
      rw [← h1]
      calc kigamiResolventCLM μ hd hα - kigamiResolventCLM μ hd hβ
          = -(kigamiResolventCLM μ hd hβ - kigamiResolventCLM μ hd hα) := (neg_sub _ _).symm
        _ = -((α - β) • (kigamiResolventCLM μ hd hβ ∘L kigamiResolventCLM μ hd hα)) := by rw [h2]
        _ = (β - α) • (kigamiResolventCLM μ hd hβ ∘L kigamiResolventCLM μ hd hα) := by
            rw [← neg_smul, neg_sub]
    exact smul_right_injective (C₀(K, ℝ) →L[ℝ] C₀(K, ℝ)) (sub_ne_zero.mpr (Ne.symm hab)) hcomb

/-- Injectivity of `PaperLib.Analysis.kigamiResolventCLM μ hd hα` for every `α > 0`. -/
theorem kigamiResolventCLM_injective {α : ℝ} (hα : 0 < α) :
    Function.Injective (kigamiResolventCLM μ hd hα) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  let g := f.toContinuousMap
  let ℰ := kigamiDirichletForm μ hd
  have hres0 : ((ℰ.resolvent hα (ContinuousMap.toLp 2 μ ℝ g) : ℰ.domain) : Lp ℝ 2 μ) = 0 := by
    rw [← kigamiResolventMap_toLp_eq μ hd hα g]
    have hmap0 : kigamiResolventMap μ hd hα g = 0 := by
      ext x
      have hx := congrArg (fun h : C₀(K, ℝ) ↦ h x) hf
      simpa [g] using hx
    rw [hmap0, map_zero]
  have hsub0 : ℰ.resolvent hα (ContinuousMap.toLp 2 μ ℝ g) = 0 := Subtype.ext hres0
  have horth : ∀ v : ℰ.domain, ⟪ContinuousMap.toLp 2 μ ℝ g, (v : Lp ℝ 2 μ)⟫_ℝ = 0 := fun v ↦ by
    have hel := ℰ.resolvent_inner_eq hα (ContinuousMap.toLp 2 μ ℝ g) v
    rw [hsub0, map_zero, LinearMap.zero_apply, Submodule.coe_zero, inner_zero_left, mul_zero,
      add_zero] at hel
    exact hel.symm
  have hdense : Dense (ℰ.domain : Set (Lp ℝ 2 μ)) := ℰ.isBeurlingDeny.dense
  have hclosed : IsClosed {y : Lp ℝ 2 μ | ⟪ContinuousMap.toLp 2 μ ℝ g, y⟫_ℝ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hmem : ContinuousMap.toLp 2 μ ℝ g ∈
      {y : Lp ℝ 2 μ | ⟪ContinuousMap.toLp 2 μ ℝ g, y⟫_ℝ = 0} :=
    (hclosed.closure_subset_iff.mpr fun y hy ↦ horth ⟨y, hy⟩)
      (hdense.closure_eq ▸ Set.mem_univ _)
  have hlp0 : ContinuousMap.toLp 2 μ ℝ g = 0 := inner_self_eq_zero.mp hmem
  have hae0 : (g : K → ℝ) =ᵐ[μ] (0 : K → ℝ) := by
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g, Lp.coeFn_zero ℝ 2 μ]
      with x hxg hx0
    rw [← hxg, hlp0, hx0]
  have hg0 := μ.eq_of_ae_eq hae0 g.continuous continuous_const
  ext x
  exact congrFun hg0 x

/-- `L²(μ)` symmetry of `PaperLib.Analysis.kigamiResolventCLM`:
`∫ x, f x * kigamiResolventCLM μ hd hα g x ∂μ = ∫ x, kigamiResolventCLM μ hd hα f x * g x ∂μ`. -/
theorem kigamiResolventCLM_symm {α : ℝ} (hα : 0 < α) (f g : C₀(K, ℝ)) :
    ∫ x, f x * kigamiResolventCLM μ hd hα g x ∂μ =
      ∫ x, kigamiResolventCLM μ hd hα f x * g x ∂μ := by
  let fLp := ContinuousMap.toLp 2 μ ℝ f.toContinuousMap
  let gLp := ContinuousMap.toLp 2 μ ℝ g.toContinuousMap
  have hsymm :=
    PaperLib.ProbabilityTheory.SymmetricDirichletForm.integral_resolvent_mul_eq
      (kigamiDirichletForm μ hd) hα fLp gLp
  have hL : ∫ x, kigamiResolventCLM μ hd hα f x * g x ∂μ =
      ∫ x, ((kigamiDirichletForm μ hd).resolvent hα fLp : Lp ℝ 2 μ) x * gLp x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [kigamiResolventMap_ae_eq_dirichletResolvent μ hd hα f.toContinuousMap,
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g.toContinuousMap] with x hfx hgx
    rw [kigamiResolventCLM_apply, hfx, hgx]
    rfl
  have hR : ∫ x, f x * kigamiResolventCLM μ hd hα g x ∂μ =
      ∫ x, fLp x * ((kigamiDirichletForm μ hd).resolvent hα gLp : Lp ℝ 2 μ) x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f.toContinuousMap,
      kigamiResolventMap_ae_eq_dirichletResolvent μ hd hα g.toContinuousMap] with x hfx hgx
    rw [kigamiResolventCLM_apply, hfx, hgx]
    rfl
  rw [hR, hL, hsymm]

end

end ContinuousResolventOperators

/-! ### 2. Strong Resolvent Continuity `α • R_α f → f` in `C(K, ℝ)` and `C₀(K, ℝ)` -/

section StrongResolventContinuity

private lemma smul_kigamiResolventMap_energy_and_l2
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) {α : ℝ} (hα : 0 < α)
    {f : C(K, ℝ)} (hf : kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤) :
    (kigamiResistanceENNReal (dist : K → K → ℝ)
        ((α • kigamiResolventMap μ hd hα f : C(K, ℝ)) : K → ℝ)).toReal +
        2 * α * ∫ x, ((α • kigamiResolventMap μ hd hα f) x - f x) ^ 2 ∂μ ≤
      (kigamiResistanceENNReal (dist : K → K → ℝ) f).toReal := by
  let u := kigamiResolventMap μ hd hα f
  let w : C(K, ℝ) := α • u
  let d : C(K, ℝ) := w - f
  have hu_fin : kigamiResistanceENNReal (dist : K → K → ℝ) u < ⊤ :=
    kigamiResolventMap_energy_lt_top μ hd hα f
  have hw_fin : kigamiResistanceENNReal (dist : K → K → ℝ) w < ⊤ := by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (α • (u : K → ℝ)) < ⊤
    rw [kigamiResistanceENNReal_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_fin
  have hd_fin : kigamiResistanceENNReal (dist : K → K → ℝ) d < ⊤ := by
    have hadd := kigamiResistanceENNReal_add_le (dist : K → K → ℝ) w (-f)
    have hneg : kigamiResistanceENNReal (dist : K → K → ℝ) (-f) =
        kigamiResistanceENNReal (dist : K → K → ℝ) f := by
      have hsm := kigamiResistanceENNReal_smul (dist : K → K → ℝ) (-1) f
      rw [show (-1 : ℝ) • (f : K → ℝ) = -f by ext x; simp, show (-1 : ℝ) ^ 2 = 1 by norm_num,
        ENNReal.ofReal_one, one_mul] at hsm
      exact hsm
    change kigamiResistanceENNReal (dist : K → K → ℝ) ((w : K → ℝ) - f) < ⊤
    rw [sub_eq_add_neg]
    exact hadd.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hw_fin,
      ENNReal.mul_lt_top (by norm_num) (hneg ▸ hf)⟩)
  have hel := kigamiResolventMap_eulerLagrange μ hd hα f hd_fin
  have hα_el := congrArg (α * ·) hel
  have hpol_w : α * kigamiPolarizedEnergy (dist : K → K → ℝ) u d =
      kigamiPolarizedEnergy (dist : K → K → ℝ) w d := by
    rw [← kigamiPolarizedEnergy_smul_left hd α hu_fin hd_fin]
    rfl
  have hint_diff : α * (α * ∫ x, u x * d x ∂μ) - α * ∫ x, f x * d x ∂μ =
      α * ∫ x, (w x - f x) ^ 2 ∂μ := by
    have h1 : α * ∫ x, u x * d x ∂μ = ∫ x, w x * d x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
      simp only [w, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [h1, ← mul_sub, ← integral_sub (continuous_integrable_compact (by fun_prop))
      (continuous_integrable_compact (by fun_prop))]
    congr 1
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    simp only [d, ContinuousMap.sub_apply]
    ring
  have hzero : kigamiPolarizedEnergy (dist : K → K → ℝ) w d +
      α * ∫ x, (w x - f x) ^ 2 ∂μ = 0 := by
    linarith [hα_el, hpol_w, hint_diff]
  have hpol_expand : kigamiPolarizedEnergy (dist : K → K → ℝ) w d =
      (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal -
        kigamiPolarizedEnergy (dist : K → K → ℝ) w f := by
    have hd_eq : (d : K → ℝ) = (w : K → ℝ) + (-1 : ℝ) • (f : K → ℝ) := by
      ext x; simp [d, sub_eq_add_neg]
    have hnf : kigamiResistanceENNReal (dist : K → K → ℝ) ((-1 : ℝ) • (f : K → ℝ)) < ⊤ := by
      rw [kigamiResistanceENNReal_smul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
    rw [kigamiPolarizedEnergy_symm, hd_eq,
      kigamiPolarizedEnergy_add_left hd hw_fin hnf hw_fin,
      kigamiPolarizedEnergy_smul_left hd (-1) hf hw_fin,
      kigamiPolarizedEnergy_self, kigamiPolarizedEnergy_symm (dist : K → K → ℝ) f w]
    ring
  have hcs : 2 * kigamiPolarizedEnergy (dist : K → K → ℝ) w f ≤
      (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal +
        (kigamiResistanceENNReal (dist : K → K → ℝ) f).toReal := by
    set a := (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal
    set b := (kigamiResistanceENNReal (dist : K → K → ℝ) f).toReal
    set c := kigamiPolarizedEnergy (dist : K → K → ℝ) w f
    have ha : 0 ≤ a := ENNReal.toReal_nonneg
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    have hsq := abs_kigamiPolarizedEnergy_le hd hw_fin hf
    rw [sq_abs] at hsq
    have h2sq : (2 * c) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rcases le_total c 0 with hc | hc
    · linarith
    · exact (sq_le_sq₀ (by linarith) (by linarith)).mp h2sq
  change (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal +
      2 * α * ∫ x, (w x - f x) ^ 2 ∂μ ≤
    (kigamiResistanceENNReal (dist : K → K → ℝ) f).toReal
  linarith

private lemma uniform_norm_lt_of_energy_le_of_l2
    {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : C(K, ℝ),
      kigamiResistanceENNReal (dist : K → K → ℝ) d < ⊤ →
      (kigamiResistanceENNReal (dist : K → K → ℝ) d).toReal ≤ C →
      (∫ x, (d x) ^ 2 ∂μ) < δ →
      ‖d‖ < ε := by
  let r : ℝ := ε ^ 2 / (8 * (C + 1))
  have hr : 0 < r := div_pos (sq_pos_of_pos hε) (by positivity)
  obtain ⟨t, hcov⟩ := isCompact_univ.elim_finite_subcover
    (fun z : K ↦ Metric.ball z (r / 2)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos hr)⟩)
  have ht : t.Nonempty := by
    by_contra hmt
    rw [Finset.not_nonempty_iff_eq_empty] at hmt
    have hx := hcov (Set.mem_univ (Classical.arbitrary K))
    simp [hmt] at hx
  let m₀ : ℝ := t.inf' ht fun z ↦ μ.real (Metric.ball z (r / 2))
  have hm₀ : 0 < m₀ := by
    rw [Finset.lt_inf'_iff]
    intro z _
    have hpos : 0 < μ (Metric.ball z (r / 2)) :=
      Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (half_pos hr))
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top μ _)
  refine ⟨m₀ * ε ^ 2 / 8, by positivity, fun d hd_fin hd_le hl2 ↦ ?_⟩
  rw [ContinuousMap.norm_lt_iff _ hε]
  intro x
  obtain ⟨z, hz_mem, hxz⟩ := by
    have := hcov (Set.mem_univ x)
    simpa only [Set.mem_iUnion, exists_prop] using this
  have hsub : Metric.ball z (r / 2) ⊆ Metric.ball x r := fun y hy ↦ by
    rw [Metric.mem_ball] at hy hxz ⊢
    exact (dist_triangle y z x).trans_lt (by linarith [dist_comm x z])
  have hball_ge : m₀ ≤ μ.real (Metric.ball x r) :=
    (Finset.inf'_le (fun z ↦ μ.real (Metric.ball z (r / 2))) hz_mem).trans
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))
  have hball_pos : 0 < μ.real (Metric.ball x r) := hm₀.trans_le hball_ge
  have hpt : ∀ y ∈ Metric.ball x r,
      (d x) ^ 2 ≤ ε ^ 2 / 4 + 2 * (d y) ^ 2 := fun y hy ↦ by
    rw [Metric.mem_ball] at hy
    have hosc := (IsKigamiResistanceMetric.sq_sub_le_mul_resistance hd hd_fin x y).trans
      (mul_le_mul_of_nonneg_left hd_le dist_nonneg)
    have hmul : dist x y * C < r * (C + 1) := by
      have h1 : dist x y * C ≤ r * C := mul_le_mul_of_nonneg_right (dist_comm x y ▸ hy.le) hC
      have h2 : r * C < r * (C + 1) := mul_lt_mul_of_pos_left (by linarith) hr
      exact h1.trans_lt h2
    have hrC : r * (C + 1) = ε ^ 2 / 8 := by
      dsimp only [r]
      field_simp [show C + 1 ≠ 0 by linarith]
    have hsq_dx : (d x) ^ 2 ≤ 2 * (d x - d y) ^ 2 + 2 * (d y) ^ 2 := by
      nlinarith [sq_nonneg ((d x - d y) - d y)]
    linarith [hosc.trans_lt (hmul.trans_eq hrC)]
  have hint_const : ∫ _ in Metric.ball x r, (d x) ^ 2 ∂μ =
      μ.real (Metric.ball x r) * (d x) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
  have hint_rhs : ∫ y in Metric.ball x r, (ε ^ 2 / 4 + 2 * (d y) ^ 2) ∂μ =
      μ.real (Metric.ball x r) * (ε ^ 2 / 4) + 2 * ∫ y in Metric.ball x r, (d y) ^ 2 ∂μ := by
    rw [integral_add (integrable_const _)
      (continuous_integrable_compact (by fun_prop)).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul]
  have hint_mono : ∫ y in Metric.ball x r, (d x) ^ 2 ∂μ ≤
      ∫ y in Metric.ball x r, (ε ^ 2 / 4 + 2 * (d y) ^ 2) ∂μ :=
    setIntegral_mono_on (integrable_const _).integrableOn
      (continuous_integrable_compact (by fun_prop)).integrableOn
      Metric.isOpen_ball.measurableSet hpt
  have hint_full : ∫ y in Metric.ball x r, (d y) ^ 2 ∂μ ≤ ∫ y, (d y) ^ 2 ∂μ :=
    setIntegral_le_integral (continuous_integrable_compact (by fun_prop))
      (ae_of_all μ fun _ ↦ sq_nonneg _)
  have hmul_mono : μ.real (Metric.ball x r) * (d x) ^ 2 ≤
      μ.real (Metric.ball x r) * (ε ^ 2 / 4) + 2 * ∫ y, (d y) ^ 2 ∂μ := by
    linarith [hint_const, hint_rhs, hint_mono, hint_full]
  have hdiv : (d x) ^ 2 ≤ ε ^ 2 / 4 + 2 / μ.real (Metric.ball x r) * ∫ y, (d y) ^ 2 ∂μ := by
    have h1 := mul_le_mul_of_nonneg_left hmul_mono (inv_nonneg.mpr hball_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ hball_pos.ne', one_mul, mul_add,
      ← mul_assoc _ (μ.real (Metric.ball x r)) _, inv_mul_cancel₀ hball_pos.ne', one_mul] at h1
    linarith [show (μ.real (Metric.ball x r))⁻¹ * (2 * ∫ y, (d y) ^ 2 ∂μ) =
      2 / μ.real (Metric.ball x r) * ∫ y, (d y) ^ 2 ∂μ by ring]
  have hinv_le : 2 / μ.real (Metric.ball x r) ≤ 2 / m₀ :=
    div_le_div_of_nonneg_left (by norm_num) hm₀ hball_ge
  have hl2_nn : 0 ≤ ∫ y, (d y) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have htail : 2 / m₀ * ∫ y, (d y) ^ 2 ∂μ < ε ^ 2 / 4 := by
    calc 2 / m₀ * ∫ y, (d y) ^ 2 ∂μ < 2 / m₀ * (m₀ * ε ^ 2 / 8) :=
          mul_lt_mul_of_pos_left hl2 (by positivity)
      _ = ε ^ 2 / 4 := by field_simp [hm₀.ne']; ring
  have hdx_sq : (d x) ^ 2 < ε ^ 2 := by
    have hmul_le := mul_le_mul_of_nonneg_right hinv_le hl2_nn
    linarith [sq_pos_of_pos hε]
  rw [Real.norm_eq_abs]
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by rwa [sq_abs])

private def crfFiniteEnergySubalgebra (K : Type*) [MetricSpace K] [CompactSpace K] :
    Subalgebra ℝ C(K, ℝ) where
  carrier := {f : C(K, ℝ) | kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤}
  mul_mem' {f g} hf hg := by
    obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
    obtain ⟨Mg, hMg⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    have hmul := kigamiResistanceENNReal_mul_le (dist : K → K → ℝ)
      (fun x ↦ Real.norm_eq_abs _ ▸ hMf x (mem_univ x))
      (fun x ↦ Real.norm_eq_abs _ ▸ hMg x (mem_univ x))
    exact hmul.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf⟩)
  one_mem' := by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ (1 : ℝ)) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg :=
    (kigamiResistanceENNReal_add_le (dist : K → K → ℝ) f g).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hf,
        ENNReal.mul_lt_top (by norm_num) hg⟩)
  zero_mem' := by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ (0 : ℝ)) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top
  algebraMap_mem' r := by
    change kigamiResistanceENNReal (dist : K → K → ℝ) (fun _ ↦ r) < ⊤
    rw [kigamiResistanceENNReal_const]; exact ENNReal.zero_lt_top

private lemma dense_crfFiniteEnergySubalgebra {K : Type*} [MetricSpace K] [CompactSpace K]
    (hd : IsKigamiResistanceMetric (dist : K → K → ℝ)) :
    Dense ((crfFiniteEnergySubalgebra K : Set C(K, ℝ))) := by
  have hsep : (crfFiniteEnergySubalgebra K).SeparatesPoints := fun x y hxy ↦
    ⟨kigamiResistanceHarmonicBridge (dist : K → K → ℝ) x y,
      ⟨⟨kigamiResistanceHarmonicBridge (dist : K → K → ℝ) x y,
        continuous_kigamiResistanceHarmonicBridge x y⟩,
        kigamiResistanceENNReal_harmonicBridge_lt_top hd x y, rfl⟩,
      by rw [kigamiResistanceHarmonicBridge_left hd x y,
          kigamiResistanceHarmonicBridge_right hd hxy]
         exact zero_ne_one⟩
  have htop : (crfFiniteEnergySubalgebra K).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      (crfFiniteEnergySubalgebra K) hsep
  intro f
  have hf : f ∈ ((crfFiniteEnergySubalgebra K).topologicalClosure : Set C(K, ℝ)) := by
    rw [htop]; trivial
  exact hf

section
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))

private lemma tendsto_smul_kigamiResolventMap_atTop_of_finiteEnergy
    {f : C(K, ℝ)} (hf : kigamiResistanceENNReal (dist : K → K → ℝ) f < ⊤) :
    Tendsto (fun α : ℝ ↦ if hα : 0 < α then α • kigamiResolventMap μ hd hα f else 0)
      atTop (𝓝 f) := by
  rcases isEmpty_or_nonempty K with hE | hNE
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ ?_)
    dsimp only
    rw [dite_eq_left hα]
    ext x
    exact hE.elim x
  · rw [Metric.tendsto_atTop]
    intro ε hε
    let E0 := (kigamiResistanceENNReal (dist : K → K → ℝ) f).toReal
    have hE0 : 0 ≤ E0 := ENNReal.toReal_nonneg
    obtain ⟨δ, hδ, hnorm_lt⟩ := uniform_norm_lt_of_energy_le_of_l2 μ hd (C := 4 * E0)
      (by positivity) hε
    let A : ℝ := E0 / (2 * δ) + 1
    refine ⟨max A 1, fun α hα ↦ ?_⟩
    have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hα)
    have hαA : A ≤ α := (le_max_left _ _).trans hα
    rw [dite_eq_left hα_pos, dist_eq_norm]
    let w : C(K, ℝ) := α • kigamiResolventMap μ hd hα_pos f
    let d : C(K, ℝ) := w - f
    have hbound : (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal +
        2 * α * ∫ x, (d x) ^ 2 ∂μ ≤ E0 :=
      smul_kigamiResolventMap_energy_and_l2 μ hd hα_pos hf
    have hw_fin : kigamiResistanceENNReal (dist : K → K → ℝ) w < ⊤ := by
      change kigamiResistanceENNReal (dist : K → K → ℝ)
        (α • (kigamiResolventMap μ hd hα_pos f : K → ℝ)) < ⊤
      rw [kigamiResistanceENNReal_smul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (kigamiResolventMap_energy_lt_top μ hd hα_pos f)
    have hneg_f : kigamiResistanceENNReal (dist : K → K → ℝ) (-f) =
        kigamiResistanceENNReal (dist : K → K → ℝ) f := by
      have hsm := kigamiResistanceENNReal_smul (dist : K → K → ℝ) (-1) f
      rw [show (-1 : ℝ) • (f : K → ℝ) = -f by ext x; simp, show (-1 : ℝ) ^ 2 = 1 by norm_num,
        ENNReal.ofReal_one, one_mul] at hsm
      exact hsm
    have hd_enn : kigamiResistanceENNReal (dist : K → K → ℝ) d ≤
        2 * kigamiResistanceENNReal (dist : K → K → ℝ) w +
          2 * kigamiResistanceENNReal (dist : K → K → ℝ) f := by
      change kigamiResistanceENNReal (dist : K → K → ℝ) ((w : K → ℝ) - f) ≤ _
      rw [sub_eq_add_neg]
      exact (kigamiResistanceENNReal_add_le (dist : K → K → ℝ) w (-f)).trans_eq (by rw [hneg_f])
    have hd_fin : kigamiResistanceENNReal (dist : K → K → ℝ) d < ⊤ :=
      hd_enn.trans_lt (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) hw_fin, ENNReal.mul_lt_top (by norm_num) hf⟩)
    have hd_real : (kigamiResistanceENNReal (dist : K → K → ℝ) d).toReal ≤ 4 * E0 := by
      have hw_le : (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal ≤ E0 := by
        have hl2_nn : 0 ≤ ∫ x, (d x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        linarith [mul_nonneg (by positivity : 0 ≤ 2 * α) hl2_nn]
      have hto : (kigamiResistanceENNReal (dist : K → K → ℝ) d).toReal ≤
          (2 * kigamiResistanceENNReal (dist : K → K → ℝ) w +
            2 * kigamiResistanceENNReal (dist : K → K → ℝ) f).toReal :=
        ENNReal.toReal_mono (ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top (by norm_num) hw_fin, ENNReal.mul_lt_top (by norm_num) hf⟩).ne
          hd_enn
      rw [ENNReal.toReal_add (ENNReal.mul_lt_top (by norm_num) hw_fin).ne
          (ENNReal.mul_lt_top (by norm_num) hf).ne,
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hto
      linarith
    have hl2_lt : ∫ x, (d x) ^ 2 ∂μ < δ := by
      have h2α : 2 * α * ∫ x, (d x) ^ 2 ∂μ ≤ E0 := by
        have hwnn : 0 ≤ (kigamiResistanceENNReal (dist : K → K → ℝ) w).toReal :=
          ENNReal.toReal_nonneg
        linarith
      have h1 : ∫ x, (d x) ^ 2 ∂μ ≤ E0 / (2 * α) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : E0 / (2 * α) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have hltA : E0 / (2 * δ) < α := by linarith
        have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * δ)).mp hltA
        linarith
      exact h1.trans_lt h2
    exact hnorm_lt d hd_fin hd_real hl2_lt

/-- **Uniform strong resolvent continuity on `C(K, ℝ)`**:
`α • kigamiResolventMap μ hd hα f → f` in `C(K, ℝ)` as `α → ∞`. -/
theorem tendsto_smul_kigamiResolventMap_atTop (f : C(K, ℝ)) :
    Tendsto (fun α : ℝ ↦ if hα : 0 < α then α • kigamiResolventMap μ hd hα f else 0)
      atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg_dist, hg_mem⟩ := Metric.dense_iff.mp (dense_crfFiniteEnergySubalgebra hd) f
    (ε / 3) (by positivity)
  have hg_fin : kigamiResistanceENNReal (dist : K → K → ℝ) g < ⊤ := hg_mem
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp
    (tendsto_smul_kigamiResolventMap_atTop_of_finiteEnergy μ hd hg_fin) (ε / 3) (by positivity)
  refine ⟨max B 1, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hα)
  have hB' := hB α ((le_max_left _ _).trans hα)
  rw [dite_eq_left hα_pos] at hB' ⊢
  rw [Metric.mem_ball, dist_eq_norm] at hg_dist
  rw [dist_eq_norm] at hB' ⊢
  have h1 : ‖α • kigamiResolventMap μ hd hα_pos f - α • kigamiResolventMap μ hd hα_pos g‖ ≤
      ‖f - g‖ := by
    rw [← smul_sub, ← kigamiResolventMap_sub]
    exact norm_smul_kigamiResolventMap_le μ hd hα_pos (f - g)
  rw [norm_sub_rev f g] at h1
  calc ‖α • kigamiResolventMap μ hd hα_pos f - f‖
      ≤ ‖α • kigamiResolventMap μ hd hα_pos f - α • kigamiResolventMap μ hd hα_pos g‖ +
          ‖α • kigamiResolventMap μ hd hα_pos g - g‖ + ‖g - f‖ := by
        linarith [norm_sub_le_norm_sub_add_norm_sub (α • kigamiResolventMap μ hd hα_pos f)
            (α • kigamiResolventMap μ hd hα_pos g) f,
          norm_sub_le_norm_sub_add_norm_sub (α • kigamiResolventMap μ hd hα_pos g) g f]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Uniform strong resolvent continuity on `C₀(K, ℝ)`**:
`α • kigamiResolventCLM μ hd hα f → f` in `C₀(K, ℝ)` as `α → ∞`. -/
theorem tendsto_smul_kigamiResolventCLM_atTop (f : C₀(K, ℝ)) :
    Tendsto (fun α : ℝ ↦ if hα : 0 < α then α • kigamiResolventCLM μ hd hα f else 0)
      atTop (𝓝 f) := by
  let e := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ
  have hlim := (e.continuous.tendsto (e.symm f)).comp
    (tendsto_smul_kigamiResolventMap_atTop μ hd (e.symm f))
  rw [e.apply_symm_apply] at hlim
  refine hlim.congr fun α ↦ ?_
  by_cases hα : 0 < α
  · rw [Function.comp_apply, dite_eq_left hα, dite_eq_left hα, map_smul]; rfl
  · rw [Function.comp_apply, dite_eq_right hα, dite_eq_right hα, map_zero]

end

end StrongResolventContinuity

/-! ### 3. Feller Generator, Positive Maximum Principle, and Hille–Yosida Semigroup -/

section FellerGeneratorAndSemigroup

section
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))

/-- Domain of the Feller generator on `C₀(K, ℝ)`, defined as the range of the `1`-resolvent
`kigamiResolventCLM μ hd one_pos`. -/
def kigamiFellerGeneratorDomain : Submodule ℝ C₀(K, ℝ) :=
  LinearMap.range (kigamiResolventCLM μ hd one_pos).toLinearMap

/-- Definitional unfolding of `PaperLib.Analysis.kigamiFellerGeneratorDomain`. -/
theorem kigamiFellerGeneratorDomain_def :
    kigamiFellerGeneratorDomain μ hd =
      LinearMap.range (kigamiResolventCLM μ hd one_pos).toLinearMap := by
  rw [kigamiFellerGeneratorDomain]

/-- Membership characterization for `PaperLib.Analysis.kigamiFellerGeneratorDomain`. -/
theorem mem_kigamiFellerGeneratorDomain_iff {u : C₀(K, ℝ)} :
    u ∈ kigamiFellerGeneratorDomain μ hd ↔
      ∃ g : C₀(K, ℝ), kigamiResolventCLM μ hd one_pos g = u := by
  rw [kigamiFellerGeneratorDomain]; rfl

/-- Every `α`-resolvent image `kigamiResolventCLM μ hd hα g` (`α > 0`) lies in
`kigamiFellerGeneratorDomain μ hd`. -/
theorem kigamiResolventCLM_mem_kigamiFellerGeneratorDomain {α : ℝ} (hα : 0 < α) (g : C₀(K, ℝ)) :
    kigamiResolventCLM μ hd hα g ∈ kigamiFellerGeneratorDomain μ hd := by
  rw [mem_kigamiFellerGeneratorDomain_iff]
  refine ⟨g - (α - 1) • kigamiResolventCLM μ hd hα g, ?_⟩
  have hid := congrArg (fun op : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) ↦ op g)
    (kigamiResolventCLM_identity μ hd one_pos hα)
  rw [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
  rw [map_sub, map_smul, ← hid]
  abel

/-- Density of `kigamiFellerGeneratorDomain μ hd` in `C₀(K, ℝ)`. -/
theorem dense_kigamiFellerGeneratorDomain :
    Dense (kigamiFellerGeneratorDomain μ hd : Set C₀(K, ℝ)) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp (tendsto_smul_kigamiResolventCLM_atTop μ hd f) ε hε
  let α := max B 1
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB' := hB α (le_max_left _ _)
  rw [dite_eq_left hα] at hB'
  exact ⟨α • kigamiResolventCLM μ hd hα f, Metric.mem_ball.mpr hB',
    (kigamiFellerGeneratorDomain μ hd).smul_mem α
      (kigamiResolventCLM_mem_kigamiFellerGeneratorDomain μ hd hα f)⟩

private noncomputable def kigamiGeneratorPreimage
    (u : kigamiFellerGeneratorDomain μ hd) : C₀(K, ℝ) :=
  Classical.choose ((mem_kigamiFellerGeneratorDomain_iff μ hd).mp u.2)

private lemma kigamiResolventCLM_kigamiGeneratorPreimage
    (u : kigamiFellerGeneratorDomain μ hd) :
    kigamiResolventCLM μ hd one_pos (kigamiGeneratorPreimage μ hd u) = (u : C₀(K, ℝ)) :=
  Classical.choose_spec ((mem_kigamiFellerGeneratorDomain_iff μ hd).mp u.2)

private lemma kigamiGeneratorPreimage_add (u v : kigamiFellerGeneratorDomain μ hd) :
    kigamiGeneratorPreimage μ hd (u + v) =
      kigamiGeneratorPreimage μ hd u + kigamiGeneratorPreimage μ hd v := by
  apply kigamiResolventCLM_injective μ hd one_pos
  rw [map_add, kigamiResolventCLM_kigamiGeneratorPreimage,
    kigamiResolventCLM_kigamiGeneratorPreimage, kigamiResolventCLM_kigamiGeneratorPreimage,
    Submodule.coe_add]

private lemma kigamiGeneratorPreimage_smul (c : ℝ) (u : kigamiFellerGeneratorDomain μ hd) :
    kigamiGeneratorPreimage μ hd (c • u) = c • kigamiGeneratorPreimage μ hd u := by
  apply kigamiResolventCLM_injective μ hd one_pos
  rw [map_smul, kigamiResolventCLM_kigamiGeneratorPreimage,
    kigamiResolventCLM_kigamiGeneratorPreimage, Submodule.coe_smul]

/-- Infinitesimal generator `A : D →ₗ[ℝ] C₀(K, ℝ)` on `kigamiFellerGeneratorDomain μ hd`,
sending `R_1 g` to `R_1 g - g`. -/
def kigamiFellerGenerator : kigamiFellerGeneratorDomain μ hd →ₗ[ℝ] C₀(K, ℝ) where
  toFun u := (u : C₀(K, ℝ)) - kigamiGeneratorPreimage μ hd u
  map_add' u v := by rw [Submodule.coe_add, kigamiGeneratorPreimage_add]; abel
  map_smul' c u := by
    rw [Submodule.coe_smul, kigamiGeneratorPreimage_smul, RingHom.id_apply, smul_sub]

/-- Evaluation of `kigamiFellerGenerator μ hd` on any `u = R_1 g`. -/
theorem kigamiFellerGenerator_apply_eq {u : kigamiFellerGeneratorDomain μ hd}
    {g : C₀(K, ℝ)} (hg : kigamiResolventCLM μ hd one_pos g = (u : C₀(K, ℝ))) :
    kigamiFellerGenerator μ hd u = (u : C₀(K, ℝ)) - g := by
  have hpre : kigamiGeneratorPreimage μ hd u = g :=
    kigamiResolventCLM_injective μ hd one_pos
      ((kigamiResolventCLM_kigamiGeneratorPreimage μ hd u).trans hg.symm)
  rw [kigamiFellerGenerator]
  change (u : C₀(K, ℝ)) - kigamiGeneratorPreimage μ hd u = (u : C₀(K, ℝ)) - g
  rw [hpre]

/-- Definitional characterization of `PaperLib.Analysis.kigamiFellerGenerator`: for every
`u ∈ D` and `g : C₀(K, ℝ)` with `R_1 g = u`, `A u = u - g`. -/
theorem kigamiFellerGenerator_def (g : C₀(K, ℝ)) :
    kigamiFellerGenerator μ hd
        ⟨kigamiResolventCLM μ hd one_pos g,
          (mem_kigamiFellerGeneratorDomain_iff μ hd).mpr ⟨g, rfl⟩⟩ =
      kigamiResolventCLM μ hd one_pos g - g :=
  kigamiFellerGenerator_apply_eq μ hd rfl

/-- Evaluation of `kigamiFellerGenerator μ hd` on `R_1 g` gives `R_1 g - g`. -/
theorem kigamiFellerGenerator_apply_resolvent (g : C₀(K, ℝ)) :
    kigamiFellerGenerator μ hd
        ⟨kigamiResolventCLM μ hd one_pos g,
          (mem_kigamiFellerGeneratorDomain_iff μ hd).mpr ⟨g, rfl⟩⟩ =
      kigamiResolventCLM μ hd one_pos g - g :=
  kigamiFellerGenerator_def μ hd g

/-- Surjectivity of `I - A : D → C₀(K, ℝ)` for `kigamiFellerGenerator μ hd`. -/
theorem surjective_one_smul_sub_kigamiFellerGenerator :
    Function.Surjective fun u : kigamiFellerGeneratorDomain μ hd ↦
      (1 : ℝ) • (u : C₀(K, ℝ)) - kigamiFellerGenerator μ hd u := by
  intro g
  refine ⟨⟨kigamiResolventCLM μ hd one_pos g,
    (mem_kigamiFellerGeneratorDomain_iff μ hd).mpr ⟨g, rfl⟩⟩, ?_⟩
  dsimp only
  rw [one_smul, kigamiFellerGenerator_apply_resolvent]
  abel

/-- **Positive maximum principle** for `kigamiFellerGenerator μ hd` on `C₀(K, ℝ)`. -/
theorem kigamiFellerGenerator_isPositiveMaxPrinciple :
    ProbabilityTheory.IsPositiveMaxPrinciple
      (kigamiFellerGeneratorDomain μ hd) (kigamiFellerGenerator μ hd) := by
  rw [ProbabilityTheory.isPositiveMaxPrinciple_iff]
  intro u x₀ _ hmax
  obtain ⟨g, hg⟩ := (mem_kigamiFellerGeneratorDomain_iff μ hd).mp u.2
  have hAu : kigamiFellerGenerator μ hd u = (u : C₀(K, ℝ)) - g :=
    kigamiFellerGenerator_apply_eq μ hd hg
  have hlim : Tendsto
      (fun α : ℝ ↦ if hα : 0 < α then
        (α • kigamiResolventCLM μ hd hα (kigamiFellerGenerator μ hd u)) x₀ else 0)
      atTop (𝓝 (kigamiFellerGenerator μ hd u x₀)) := by
    have hev := (ZeroAtInftyContinuousMap.evalCLM ℝ x₀).continuous.tendsto
      (kigamiFellerGenerator μ hd u) |>.comp
      (tendsto_smul_kigamiResolventCLM_atTop μ hd (kigamiFellerGenerator μ hd u))
    rw [ZeroAtInftyContinuousMap.evalCLM_apply] at hev
    refine hev.congr fun α ↦ ?_
    by_cases hα : 0 < α
    · simp only [Function.comp_def, dite_eq_left hα, ZeroAtInftyContinuousMap.evalCLM_apply]
    · simp only [Function.comp_def, dite_eq_right hα, ZeroAtInftyContinuousMap.evalCLM_apply]
      rfl
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  rw [dite_eq_left hα]
  have hid1 : kigamiResolventCLM μ hd hα (kigamiFellerGenerator μ hd u) =
      α • kigamiResolventCLM μ hd hα (u : C₀(K, ℝ)) - (u : C₀(K, ℝ)) := by
    have hcomm := congrArg (fun op : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) ↦ op g)
      (kigamiResolventCLM_comm μ hd one_pos hα)
    have hid := congrArg (fun op : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) ↦ op g)
      (kigamiResolventCLM_identity μ hd one_pos hα)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hg] at hcomm
    rw [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hg, hcomm] at hid
    rw [hAu, map_sub]
    have h_eq : kigamiResolventCLM μ hd hα g =
        (u : C₀(K, ℝ)) - (α - 1) • kigamiResolventCLM μ hd hα (u : C₀(K, ℝ)) := by
      rw [← hid]; abel
    rw [h_eq]
    ext y
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hle_max : kigamiResolventCLM μ hd hα (u : C₀(K, ℝ)) x₀ ≤
      α⁻¹ * (u : C₀(K, ℝ)) x₀ := by
    let M : C(K, ℝ) := ContinuousMap.const K ((u : C₀(K, ℝ)) x₀)
    have hdiff : ∀ y : K, 0 ≤ (M - (u : C₀(K, ℝ)).toContinuousMap) y := fun y ↦
      sub_nonneg.mpr (hmax y)
    have hnonneg := kigamiResolventMap_nonneg μ hd hα hdiff x₀
    rw [kigamiResolventMap_sub, ContinuousMap.sub_apply,
      kigamiResolventMap_const, ContinuousMap.const_apply] at hnonneg
    change 0 ≤ α⁻¹ * (u : C₀(K, ℝ)) x₀ - kigamiResolventCLM μ hd hα (u : C₀(K, ℝ)) x₀ at hnonneg
    linarith
  have hsub_nonpos : (α • kigamiResolventCLM μ hd hα (u : C₀(K, ℝ)) - (u : C₀(K, ℝ))) x₀ ≤ 0 := by
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hle_max hα.le
    rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul
    linarith
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hid1]
  exact mul_nonpos_of_nonneg_of_nonpos hα.le hsub_nonpos

/-- **Conservative `μ`-symmetric Feller semigroup on `(K, d, μ)`**: generated via the
Feller–Hille–Yosida theorem from `kigamiFellerGenerator μ hd`. -/
def kigamiFellerSemigroup : ProbabilityTheory.FellerSemigroup K :=
  Classical.choose (ProbabilityTheory.FellerSemigroup.ofHilleYosida_of_surjective
    (kigamiFellerGeneratorDomain μ hd) (kigamiFellerGenerator μ hd)
    (dense_kigamiFellerGeneratorDomain μ hd)
    (kigamiFellerGenerator_isPositiveMaxPrinciple μ hd)
    ⟨1, one_pos, surjective_one_smul_sub_kigamiFellerGenerator μ hd⟩).exists

/-- Definitional unfolding of `PaperLib.Analysis.kigamiFellerSemigroup`. -/
theorem kigamiFellerSemigroup_def :
    kigamiFellerSemigroup μ hd =
      Classical.choose (ProbabilityTheory.FellerSemigroup.ofHilleYosida_of_surjective
        (kigamiFellerGeneratorDomain μ hd) (kigamiFellerGenerator μ hd)
        (dense_kigamiFellerGeneratorDomain μ hd)
        (kigamiFellerGenerator_isPositiveMaxPrinciple μ hd)
        ⟨1, one_pos, surjective_one_smul_sub_kigamiFellerGenerator μ hd⟩).exists := by
  rw [kigamiFellerSemigroup]

/-- `kigamiFellerSemigroup μ hd` has generator `(kigamiFellerGeneratorDomain μ hd,
kigamiFellerGenerator μ hd)`. -/
theorem kigamiFellerSemigroup_matchesGenerator :
    (kigamiFellerSemigroup μ hd).MatchesGenerator
      (kigamiFellerGeneratorDomain μ hd) (kigamiFellerGenerator μ hd) := by
  rw [kigamiFellerSemigroup_def]
  exact Classical.choose_spec (ProbabilityTheory.FellerSemigroup.ofHilleYosida_of_surjective
    (kigamiFellerGeneratorDomain μ hd) (kigamiFellerGenerator μ hd)
    (dense_kigamiFellerGeneratorDomain μ hd)
    (kigamiFellerGenerator_isPositiveMaxPrinciple μ hd)
    ⟨1, one_pos, surjective_one_smul_sub_kigamiFellerGenerator μ hd⟩).exists

/-- Uniqueness of `PaperLib.Analysis.kigamiFellerSemigroup` among Feller semigroups matching
`kigamiFellerGenerator μ hd`. -/
theorem eq_kigamiFellerSemigroup_of_matchesGenerator {T : ProbabilityTheory.FellerSemigroup K}
    (hT : T.MatchesGenerator (kigamiFellerGeneratorDomain μ hd) (kigamiFellerGenerator μ hd)) :
    T = kigamiFellerSemigroup μ hd := by
  have huniq := ProbabilityTheory.FellerSemigroup.ofHilleYosida_of_surjective
    (kigamiFellerGeneratorDomain μ hd) (kigamiFellerGenerator μ hd)
    (dense_kigamiFellerGeneratorDomain μ hd)
    (kigamiFellerGenerator_isPositiveMaxPrinciple μ hd)
    ⟨1, one_pos, surjective_one_smul_sub_kigamiFellerGenerator μ hd⟩
  exact huniq.unique hT (kigamiFellerSemigroup_matchesGenerator μ hd)

/-- Identification of `(kigamiFellerSemigroup μ hd).resolvent α` with
`kigamiResolventCLM μ hd hα` for every `α > 0`. -/
theorem kigamiFellerSemigroup_resolvent_eq {α : ℝ} (hα : 0 < α) :
    (kigamiFellerSemigroup μ hd).resolvent α = kigamiResolventCLM μ hd hα := by
  rw [ProbabilityTheory.FellerSemigroup.resolvent_def,
    (ProbabilityTheory.FellerSemigroup.matchesGenerator_iff.mp
      (kigamiFellerSemigroup_matchesGenerator μ hd))]
  refine LinearPMap.resolvent_eq_of_isResolventAt ?_
  refine ⟨fun y ↦ kigamiResolventCLM_mem_kigamiFellerGeneratorDomain μ hd hα y, fun y ↦ ?_,
    fun u ↦ ?_⟩
  · have hid := congrArg (fun op : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) ↦ op y)
      (kigamiResolventCLM_identity μ hd one_pos hα)
    rw [sub_apply, smul_apply, ContinuousLinearMap.comp_apply] at hid
    have hpre : kigamiResolventCLM μ hd one_pos
        (y - (α - 1) • kigamiResolventCLM μ hd hα y) = kigamiResolventCLM μ hd hα y := by
      rw [map_sub, map_smul, ← hid]
      abel
    have hA := kigamiFellerGenerator_apply_eq μ hd (u := ⟨kigamiResolventCLM μ hd hα y,
      kigamiResolventCLM_mem_kigamiFellerGeneratorDomain μ hd hα y⟩) hpre
    change α • kigamiResolventCLM μ hd hα y - kigamiFellerGenerator μ hd _ = y
    rw [hA]
    ext z
    simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · obtain ⟨g, hg⟩ := (mem_kigamiFellerGeneratorDomain_iff μ hd).mp u.2
    have hA := kigamiFellerGenerator_apply_eq μ hd hg
    change kigamiResolventCLM μ hd hα (α • (u : C₀(K, ℝ)) - kigamiFellerGenerator μ hd u) =
      (u : C₀(K, ℝ))
    rw [hA]
    have hlin : α • (u : C₀(K, ℝ)) - ((u : C₀(K, ℝ)) - g) = (α - 1) • (u : C₀(K, ℝ)) + g := by
      ext z
      simp only [FunLike.coe_sub, FunLike.coe_add, FunLike.coe_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin, map_add, map_smul]
    have hcomm := congrArg (fun op : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) ↦ op g)
      (kigamiResolventCLM_comm μ hd one_pos hα)
    have hid := congrArg (fun op : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ) ↦ op g)
      (kigamiResolventCLM_identity μ hd one_pos hα)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hg] at hcomm
    rw [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, hg, hcomm] at hid
    rw [← hid]
    abel

end

private def crfIntegralLeftCLM
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (f : C₀(K, ℝ)) : C₀(K, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ∫ x, f x * h x ∂μ
      map_add' := fun h₁ h₂ ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, mul_add]
        exact integral_add (continuous_integrable_compact (by fun_prop))
          (continuous_integrable_compact (by fun_prop))
      map_smul' := fun c h ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (f _),
          RingHom.id_apply]
        exact integral_const_mul c _ }
    (μ.real Set.univ * ‖f‖) fun h ↦ by
      change |∫ x, f x * h x ∂μ| ≤ μ.real Set.univ * ‖f‖ * ‖h‖
      calc |∫ x, f x * h x ∂μ|
          = ‖∫ x, f x * h x ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖f x * h x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : K, ‖f‖ * ‖h‖ ∂μ := by
            refine integral_mono (continuous_integrable_compact (by fun_prop))
              (integrable_const _) fun x ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
              (by simpa [Real.norm_eq_abs] using h.norm_coe_le_norm x) (abs_nonneg _)
              (norm_nonneg _)
        _ = μ.real Set.univ * ‖f‖ * ‖h‖ := by rw [integral_const, smul_eq_mul, mul_assoc]

private def crfOpEvalLeftCLM
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (f g : C₀(K, ℝ)) :
    (C₀(K, ℝ) →L[ℝ] C₀(K, ℝ)) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun op ↦ crfIntegralLeftCLM μ f (op g)
      map_add' := fun op₁ op₂ ↦ by
        simp only [add_apply]
        exact (crfIntegralLeftCLM μ f).map_add (op₁ g) (op₂ g)
      map_smul' := fun c op ↦ by
        simp only [smul_apply, RingHom.id_apply]
        exact (crfIntegralLeftCLM μ f).map_smul c (op g) }
    (μ.real Set.univ * ‖f‖ * ‖g‖) fun op ↦ by
      change |crfIntegralLeftCLM μ f (op g)| ≤ μ.real Set.univ * ‖f‖ * ‖g‖ * ‖op‖
      calc |crfIntegralLeftCLM μ f (op g)|
          = ‖crfIntegralLeftCLM μ f (op g)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖crfIntegralLeftCLM μ f‖ * ‖op g‖ := (crfIntegralLeftCLM μ f).le_opNorm _
        _ ≤ (μ.real Set.univ * ‖f‖) * (‖op‖ * ‖g‖) :=
            mul_le_mul (LinearMap.mkContinuous_norm_le _ (by positivity) _)
              (op.le_opNorm g) (norm_nonneg _) (by positivity)
        _ = μ.real Set.univ * ‖f‖ * ‖g‖ * ‖op‖ := by ring

private lemma clm_symm_pow
    {K : Type*} [TopologicalSpace K] [MeasurableSpace K]
    (μ : Measure K) {B : C₀(K, ℝ) →L[ℝ] C₀(K, ℝ)}
    (hB : ∀ f g : C₀(K, ℝ), ∫ x, f x * B g x ∂μ = ∫ x, B f x * g x ∂μ) (n : ℕ)
    (f g : C₀(K, ℝ)) :
    ∫ x, f x * (B ^ n) g x ∂μ = ∫ x, (B ^ n) f x * g x ∂μ := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [pow_succ', mul_apply_eq_comp]
    rw [hB f ((B ^ n) g), ih (B f) g]
    conv_rhs => rw [pow_succ, mul_apply_eq_comp]

section
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (hd : IsKigamiResistanceMetric (dist : K → K → ℝ))

/-- **`L²(μ)` symmetry of `PaperLib.Analysis.kigamiFellerSemigroup`**:
`∫ x, f x * (kigamiFellerSemigroup μ hd).apply t g x ∂μ =
  ∫ x, (kigamiFellerSemigroup μ hd).apply t f x * g x ∂μ`. -/
theorem kigamiFellerSemigroup_apply_symm (t : ℝ≥0) (f g : C₀(K, ℝ)) :
    ∫ x, f x * (kigamiFellerSemigroup μ hd).apply t g x ∂μ =
      ∫ x, (kigamiFellerSemigroup μ hd).apply t f x * g x ∂μ := by
  let T := kigamiFellerSemigroup μ hd
  let A := T.toStronglyContinuousSemigroup.generator
  have hA_md : TauCeti.Semigroups.IsMDissipative A := by
    simpa only [A, T.toStronglyContinuousSemigroup_def] using
      TauCeti.Semigroups.ContractionSemigroup.isMDissipative_generator T.toSemigroup
  have hA_dense : Dense (A.domain : Set C₀(K, ℝ)) := by
    rw [T.toStronglyContinuousSemigroup.generator_domain]
    exact T.toStronglyContinuousSemigroup.dense_domain
  have hT_eq : T.toSemigroup = hA_md.yosidaLimitSemigroup hA_dense :=
    TauCeti.Semigroups.ContractionSemigroup.eq_of_generator_eq (by
      simpa only [A, T.toStronglyContinuousSemigroup_def] using
        (hA_md.yosidaLimitSemigroup_generator hA_dense).symm)
  have htend_f : Tendsto (fun α : ℝ ↦
      NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A α) f) atTop
      (𝓝 (T.apply t f)) := by
    simpa only [ProbabilityTheory.FellerSemigroup.apply_eq, hT_eq] using
      hA_md.tendsto_yosidaLimitSemigroup hA_dense t f
  have htend_g : Tendsto (fun α : ℝ ↦
      NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A α) g) atTop
      (𝓝 (T.apply t g)) := by
    simpa only [ProbabilityTheory.FellerSemigroup.apply_eq, hT_eq] using
      hA_md.tendsto_yosidaLimitSemigroup hA_dense t g
  have hlim_L : Tendsto (fun α : ℝ ↦
      ∫ x, f x * NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A α) g x ∂μ)
      atTop (𝓝 (∫ x, f x * T.apply t g x ∂μ)) :=
    ((crfIntegralLeftCLM μ f).continuous.tendsto (T.apply t g)).comp htend_g
  have hlim_R : Tendsto (fun α : ℝ ↦
      ∫ x, g x * NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A α) f x ∂μ)
      atTop (𝓝 (∫ x, g x * T.apply t f x ∂μ)) :=
    ((crfIntegralLeftCLM μ g).continuous.tendsto (T.apply t f)).comp htend_f
  have heq_yosida : ∀ᶠ α in atTop,
      ∫ x, f x * NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A α) g x ∂μ =
        ∫ x, g x * NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A α) f x ∂μ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    let B := (t : ℝ) • LinearPMap.yosidaApproximation A α
    have hB_symm : ∀ u v : C₀(K, ℝ), ∫ x, u x * B v x ∂μ = ∫ x, B u x * v x ∂μ := by
      intro u v
      have hres : LinearPMap.resolvent A α = kigamiResolventCLM μ hd hα := by
        simpa [A, ProbabilityTheory.FellerSemigroup.resolvent_def] using
          kigamiFellerSemigroup_resolvent_eq μ hd hα
      have hB_eq : B = (t : ℝ) • (α ^ 2 • kigamiResolventCLM μ hd hα - α • 1) := by
        dsimp only [B]
        rw [LinearPMap.yosidaApproximation_def, hres]
      have h1 : (fun x ↦ u x * B v x) = fun x ↦
          ((t : ℝ) * α ^ 2) * (u x * kigamiResolventCLM μ hd hα v x) -
            ((t : ℝ) * α) * (u x * v x) := by
        ext x; rw [hB_eq]
        simp only [smul_apply, sub_apply, one_apply_eq_self, smul_eq_mul]; ring
      have h2 : (fun x ↦ B u x * v x) = fun x ↦
          ((t : ℝ) * α ^ 2) * (kigamiResolventCLM μ hd hα u x * v x) -
            ((t : ℝ) * α) * (u x * v x) := by
        ext x; rw [hB_eq]
        simp only [smul_apply, sub_apply, one_apply_eq_self, smul_eq_mul]; ring
      rw [h1, h2, integral_sub (continuous_integrable_compact (by fun_prop))
          (continuous_integrable_compact (by fun_prop)),
        integral_sub (continuous_integrable_compact (by fun_prop))
          (continuous_integrable_compact (by fun_prop))]
      simp_rw [integral_const_mul]
      rw [kigamiResolventCLM_symm μ hd hα u v]
    let Φ_L := crfOpEvalLeftCLM μ f g
    let Φ_R := crfOpEvalLeftCLM μ g f
    have hsL := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL Φ_L
    have hsR := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL Φ_R
    have hterm : ∀ n : ℕ,
        Φ_L ((Nat.factorial n : ℝ)⁻¹ • B ^ n) = Φ_R ((Nat.factorial n : ℝ)⁻¹ • B ^ n) :=
      fun n ↦ by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        congr 1
        change ∫ x, f x * (B ^ n) g x ∂μ = ∫ x, g x * (B ^ n) f x ∂μ
        rw [clm_symm_pow μ hB_symm n f g]
        exact integral_congr_ae (ae_of_all μ fun x ↦ mul_comm _ _)
    simp_rw [hterm] at hsL
    exact hsL.unique hsR
  have hcomm_R : ∫ x, g x * T.apply t f x ∂μ = ∫ x, T.apply t f x * g x ∂μ :=
    integral_congr_ae (ae_of_all μ fun x ↦ mul_comm _ _)
  exact (tendsto_nhds_unique (hlim_L.congr' heq_yosida) hlim_R).trans hcomm_R

/-- **Conservativity of `PaperLib.Analysis.kigamiFellerSemigroup`**:
`T_t 1 = 1` for all `t ≥ 0`. -/
theorem kigamiFellerSemigroup_apply_one (t : ℝ≥0) :
    (kigamiFellerSemigroup μ hd).apply t
        (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ 1) =
      ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ 1 := by
  let oneC0 : C₀(K, ℝ) := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ 1
  have hR1_one : kigamiResolventCLM μ hd one_pos oneC0 = oneC0 := by
    ext x
    rw [kigamiResolventCLM_apply]
    have h1 : oneC0.toContinuousMap = (1 : C(K, ℝ)) := rfl
    rw [h1, kigamiResolventMap_one μ hd one_pos]
    simp [oneC0]
  have hone_ker : oneC0 ∈
      LinearPMap.ker (kigamiFellerSemigroup μ hd).toStronglyContinuousSemigroup.generator := by
    rw [(ProbabilityTheory.FellerSemigroup.matchesGenerator_iff.mp
      (kigamiFellerSemigroup_matchesGenerator μ hd)), LinearPMap.mem_ker_iff]
    refine ⟨⟨oneC0, (mem_kigamiFellerGeneratorDomain_iff μ hd).mpr ⟨oneC0, hR1_one⟩⟩, rfl, ?_⟩
    have hA := kigamiFellerGenerator_apply_eq μ hd (u := ⟨oneC0,
      (mem_kigamiFellerGeneratorDomain_iff μ hd).mpr ⟨oneC0, hR1_one⟩⟩) hR1_one
    change kigamiFellerGenerator μ hd _ = 0
    rw [hA, sub_self]
  have hone_fix :
      oneC0 ∈ (kigamiFellerSemigroup μ hd).toStronglyContinuousSemigroup.fixedSubmodule := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.fixedSubmodule_eq_ker_generator]
    exact hone_ker
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff] at hone_fix
  rw [ProbabilityTheory.FellerSemigroup.apply_eq,
    ← TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
    ← ProbabilityTheory.FellerSemigroup.toStronglyContinuousSemigroup_def]
  exact hone_fix t

/-- **Conservativity as a probability measure**: any regular Borel measure `ν` representing
`(kigamiFellerSemigroup μ hd).apply t (·) x` on `C_c(K, ℝ)` is a probability measure. -/
theorem isProbabilityMeasure_of_integral_kigamiFellerSemigroup_eq
    (t : ℝ≥0) (x : K) {ν : Measure K} [ν.Regular]
    (hν : ∀ φ : C_c(K, ℝ),
      ∫ y, φ y ∂ν = (kigamiFellerSemigroup μ hd).apply t (φ : C₀(K, ℝ)) x) :
    IsProbabilityMeasure ν := by
  have hfin : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  let φ₁ : C_c(K, ℝ) := ⟨1, HasCompactSupport.of_compactSpace _⟩
  have hcoe : (φ₁ : C₀(K, ℝ)) =
      ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ 1 := by
    ext y; rfl
  have h1 := hν φ₁
  rw [hcoe, kigamiFellerSemigroup_apply_one] at h1
  have hL : ∫ y, φ₁ y ∂ν = ν.real Set.univ := by
    change ∫ _ : K, (1 : ℝ) ∂ν = ν.real Set.univ
    rw [integral_const, smul_eq_mul, mul_one]
  have hR : (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv K ℝ ℝ 1) x = 1 := rfl
  rw [hL, hR] at h1
  refine ⟨?_⟩
  have hne : ν Set.univ ≠ ⊤ := measure_ne_top ν Set.univ
  have heq : ν Set.univ = ENNReal.ofReal (ν.real Set.univ) := (ENNReal.ofReal_toReal hne).symm
  rw [heq, h1, ENNReal.ofReal_one]

/-- **Riesz–Markov transition probability measure** for `PaperLib.Analysis.kigamiFellerSemigroup`:
at every `(t, x)`, there exists a unique regular Borel probability measure `ν` representing
`φ ↦ (kigamiFellerSemigroup μ hd).apply t (φ : C₀(K, ℝ)) x` on `C_c(K, ℝ)`. -/
theorem existsUnique_regular_kigamiFellerSemigroup_measure (t : ℝ≥0) (x : K) :
    ∃! ν : Measure K, ν.Regular ∧ IsProbabilityMeasure ν ∧
      ∀ φ : C_c(K, ℝ),
        ∫ y, φ y ∂ν = (kigamiFellerSemigroup μ hd).apply t (φ : C₀(K, ℝ)) x := by
  let T := kigamiFellerSemigroup μ hd
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun φ ↦ T.apply t (φ : C₀(K, ℝ)) x
      map_add' := fun φ ψ ↦ by
        have h : ((φ + ψ : C_c(K, ℝ)) : C₀(K, ℝ)) = (φ : C₀(K, ℝ)) + (ψ : C₀(K, ℝ)) := by
          ext; rfl
        rw [T.apply_eq, h, map_add, add_apply, T.apply_eq, T.apply_eq]
      map_smul' := fun c φ ↦ by
        have h : ((c • φ : C_c(K, ℝ)) : C₀(K, ℝ)) = c • (φ : C₀(K, ℝ)) := by ext; rfl
        rw [T.apply_eq, h, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul,
          T.apply_eq]
      monotone' := fun φ ψ hle ↦ by
        have h : ((ψ - φ : C_c(K, ℝ)) : C₀(K, ℝ)) = (ψ : C₀(K, ℝ)) - (φ : C₀(K, ℝ)) := by
          ext; rfl
        have hs : 0 ≤ T.apply t ((ψ - φ : C_c(K, ℝ)) : C₀(K, ℝ)) x :=
          T.apply_nonneg t (fun y ↦ sub_nonneg.mpr (hle y)) x
        rwa [T.apply_eq, h, map_sub, sub_apply, sub_nonneg, ← T.apply_eq, ← T.apply_eq] at hs }
  let ν₀ : Measure K := RealRMK.rieszMeasure Λ
  have hreg₀ : ν₀.Regular := RealRMK.regular_rieszMeasure Λ
  have hint₀ : ∀ φ : C_c(K, ℝ), ∫ y, φ y ∂ν₀ = T.apply t (φ : C₀(K, ℝ)) x :=
    fun φ ↦ RealRMK.integral_rieszMeasure Λ φ
  have hprob₀ : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_of_integral_kigamiFellerSemigroup_eq μ hd t x hint₀
  refine ⟨ν₀, ⟨hreg₀, hprob₀, hint₀⟩, ?_⟩
  rintro ν ⟨hreg, _, hint⟩
  exact Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ (hint φ).trans (hint₀ φ).symm

end

end FellerGeneratorAndSemigroup

/-! ### 4. Non-Degenerate Two-Point Witness -/

section Witness

/-- Non-degenerate 2-point witness on `(Fin 2, Measure.count)` verifying existence of the
Feller semigroup `kigamiFellerSemigroup`, conservativity (`T_t 1 = 1`), nontrivial action on
nonconstant functions (`∃ t, T_t f₀ ≠ f₀`), `L²(Measure.count)` symmetry, and unique regular
Riesz–Markov transition probability measures. -/
private theorem witness_compactResistanceFeller :
    let R : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let hR : IsKigamiResistanceMetric R := isKigamiResistanceMetric_twoPoint zero_lt_one
    let m₀ : MetricSpace (Fin 2) := IsKigamiResistanceMetric.toMetricSpace hR
    let htop : (inferInstance : TopologicalSpace (Fin 2)) =
        m₀.toUniformSpace.toTopologicalSpace := TopologicalSpace.ext_iff.mpr fun S ↦
      ⟨fun _ ↦ @Metric.isOpen_iff (Fin 2) m₀.toPseudoMetricSpace S |>.mpr fun x hx ↦
        ⟨1 / 2, by norm_num, fun y hy ↦ by
          by_contra hne
          have hyx : y ≠ x := fun h ↦ hne (h ▸ hx)
          simp only [Metric.mem_ball, m₀, IsKigamiResistanceMetric.toMetricSpace_dist, R,
            ite_eq_right_iff.mpr fun h ↦ absurd h hyx] at hy
          norm_num at hy⟩,
      fun _ ↦ isOpen_discrete S⟩
    let _ : MetricSpace (Fin 2) := m₀.replaceTopology htop
    let hd : IsKigamiResistanceMetric (dist : Fin 2 → Fin 2 → ℝ) := hR
    let T := kigamiFellerSemigroup (Measure.count : Measure (Fin 2)) hd
    let f₀ : C₀(Fin 2, ℝ) := ContinuousMap.liftZeroAtInftyLinearIsometryEquiv (Fin 2) ℝ ℝ
      ⟨fun i : Fin 2 ↦ (i : ℝ), continuous_of_discreteTopology⟩
    (∀ t : ℝ≥0, T.apply t (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv (Fin 2) ℝ ℝ 1) =
        ContinuousMap.liftZeroAtInftyLinearIsometryEquiv (Fin 2) ℝ ℝ 1) ∧
      (∃ t : ℝ≥0, T.apply t f₀ ≠ f₀) ∧
      (∀ (t : ℝ≥0) (f g : C₀(Fin 2, ℝ)),
        ∫ x, f x * T.apply t g x ∂Measure.count = ∫ x, T.apply t f x * g x ∂Measure.count) ∧
      (∀ (t : ℝ≥0) (x : Fin 2),
        ∃! ν : Measure (Fin 2), ν.Regular ∧ IsProbabilityMeasure ν ∧
          ∀ φ : C_c(Fin 2, ℝ), ∫ y, φ y ∂ν = T.apply t (φ : C₀(Fin 2, ℝ)) x) := by
  intro R hR m₀ htop _ hd T f₀
  let _ : MetricSpace (Fin 2) := m₀.replaceTopology htop
  refine ⟨fun t ↦ kigamiFellerSemigroup_apply_one Measure.count hd t, ?_,
    fun t f g ↦ kigamiFellerSemigroup_apply_symm Measure.count hd t f g,
    fun t x ↦ existsUnique_regular_kigamiFellerSemigroup_measure Measure.count hd t x⟩
  by_contra hnone
  push Not at hnone
  have hfix : f₀ ∈ T.toStronglyContinuousSemigroup.fixedSubmodule := by
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.mem_fixedSubmodule_iff]
    intro t
    rw [ProbabilityTheory.FellerSemigroup.toStronglyContinuousSemigroup_def,
      TauCeti.Semigroups.ContractionSemigroup.toStronglyContinuousSemigroup_apply,
      ← ProbabilityTheory.FellerSemigroup.apply_eq]
    exact hnone t
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.fixedSubmodule_eq_ker_generator,
    ProbabilityTheory.FellerSemigroup.matchesGenerator_iff.mp
      (kigamiFellerSemigroup_matchesGenerator Measure.count hd),
    LinearPMap.mem_ker_iff] at hfix
  obtain ⟨u, hu_coe, hu_gen⟩ := hfix
  obtain ⟨g, hg⟩ := (mem_kigamiFellerGeneratorDomain_iff Measure.count hd).mp u.2
  have hA := kigamiFellerGenerator_apply_eq Measure.count hd hg
  change kigamiFellerGenerator Measure.count hd u = 0 at hu_gen
  rw [hu_gen] at hA
  have hg_eq : g = f₀ := by
    have hu_eq : (u : C₀(Fin 2, ℝ)) = g := sub_eq_zero.mp hA.symm
    exact hu_eq.symm.trans hu_coe.symm
  have hR1 : kigamiResolventCLM Measure.count hd one_pos f₀ = f₀ := by
    conv_lhs => rw [← hg_eq, hg]
    exact hu_coe.symm
  have hmap : kigamiResolventMap Measure.count hd one_pos f₀.toContinuousMap =
      f₀.toContinuousMap := by
    ext x
    exact congrArg (fun h : C₀(Fin 2, ℝ) ↦ h x) hR1
  have hbridge : (f₀.toContinuousMap : Fin 2 → ℝ) =
      kigamiResistanceHarmonicBridge (dist : Fin 2 → Fin 2 → ℝ) 0 1 := by
    ext i; fin_cases i
    · simpa [f₀] using (kigamiResistanceHarmonicBridge_left hd 0 1).symm
    · simpa [f₀] using
        (kigamiResistanceHarmonicBridge_right hd (by decide : (0 : Fin 2) ≠ 1)).symm
  have hf₀_fin : kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) f₀.toContinuousMap < ⊤ :=
    hbridge ▸ kigamiResistanceENNReal_harmonicBridge_lt_top hd 0 1
  have hel := kigamiResolventMap_eulerLagrange Measure.count hd one_pos f₀.toContinuousMap hf₀_fin
  rw [hmap, kigamiPolarizedEnergy_self, one_mul] at hel
  have hzero : (kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ)
      f₀.toContinuousMap).toReal = 0 := by linarith
  have henn0 : kigamiResistanceENNReal (dist : Fin 2 → Fin 2 → ℝ) f₀.toContinuousMap = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hf₀_fin.ne
  obtain ⟨c, hc⟩ := (IsKigamiResistanceMetric.resistance_eq_zero_iff_const hd _).mp henn0
  have h0c := congrFun hc 0
  have h1c := congrFun hc 1
  simp [f₀] at h0c h1c
  linarith

end Witness

end PaperLib.Analysis

end
