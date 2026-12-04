/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.AverageAreaRatio
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import TauCeti.Geometry.Manifold.Degree.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Conformal
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Minimal Surface Entropy and Hyperbolic Volume--Entropy Conjectures

General definitions and comparison laws for minimal surface entropy, metric-level Riemannian volume
and volume entropy, two-plane pullback area Jacobians, and the three canonical open conjectures in
hyperbolic $3$-manifold scalar-curvature geometry ((under standard Lean axioms) `Prop` predicates,
never `megatheorem`
or `axiom`):

1. **Minimal surface entropy** $E(g)$ (`\label{def:minimal-surface-entropy}`): extended-cardinality
   counting `surfaceCountE`, finite counting `surfaceCount`, extended-real entropy ratios
   `entropyRatio`, $\varepsilon$-entropy `epsilonEntropy`, and `minimalSurfaceEntropy`, together
   with monotonicity, exact rescaling $E(c\,\mathrm{area}) = c^{-1} E(\mathrm{area})$, asymptotic
   area comparison, and cover-counting lower bounds.
2. **Metric-level Riemannian invariants**: `metricTotalVolume`, `AreIsometricMetrics`,
   `loopClassLength`, `volumeEntropy`, and `twoPlanePullbackJacobian` (with the diagonal identity
   `twoPlanePullbackJacobian_id_self`).
3. **Canonical open conjectures**:
   - `TauCeti.AgolStormThurstonConjecture`: Agol--Storm--Thurston volume-entropy conjecture.
   - `TauCeti.EssentialQuasicircleSurfaceSystem` and `TauCeti.CalegariMarquesNevesConjecture`:
     Calegari--Marques--Neves minimal surface entropy conjecture.
   - `TauCeti.IsNormalizedGrassmannianMeasure` and `TauCeti.GromovAverageAreaRatioConjecture`:
     Gromov's average area ratio conjecture on the unit $2$-plane Grassmannian.
4. **Under standard Lean axioms, conditional corollaries and nontrivial witnesses**: conditional
   extraction lemmas,
   unconditional self-bounds (including `eaverageAreaRatio_twoPlanePullbackJacobian_id_self`),
   degenerate-system and zero-measure non-satisfaction witnesses, and the concrete `WitnessSurface`
   family with exact minimal surface entropy `2`.

## Main declarations

- `TauCeti.enatToEReal`, `TauCeti.surfaceCountE`, `TauCeti.surfaceCount`, `TauCeti.entropyRatio`,
  `TauCeti.epsilonEntropy`, `TauCeti.minimalSurfaceEntropy`
- `TauCeti.epsilonEntropy_const_mul`, `TauCeti.minimalSurfaceEntropy_const_mul`,
  `TauCeti.minimalSurfaceEntropy_le_of_eventually_area_le`,
  `TauCeti.mul_minimalSurfaceEntropy_ge_two_of_cover_count`
- `TauCeti.metricTotalVolume`, `TauCeti.AreIsometricMetrics`, `TauCeti.loopClassLength`,
  `TauCeti.volumeEntropy`, `TauCeti.twoPlanePullbackJacobian`,
  `TauCeti.twoPlanePullbackJacobian_id_self`
- `TauCeti.AgolStormThurstonConjecture`, `TauCeti.IsEssentialQuasicircleFamily`,
  `TauCeti.EssentialQuasicircleSurfaceSystem`, `TauCeti.CalegariMarquesNevesConjecture`,
  `TauCeti.IsNormalizedGrassmannianMeasure`, `TauCeti.GromovAverageAreaRatioConjecture`
- `TauCeti.WitnessSurface`, `TauCeti.witnessSurfaceArea`,
  `TauCeti.minimalSurfaceEntropy_witnessSurfaceArea_eq_two`
-/

@[expose] public section

open Bundle Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace TauCeti

/-! ### 1. Minimal Surface Entropy and Counting Comparison Laws -/

section EntropyDefinitions

/-- Embed `ℕ∞` into `EReal`, sending `⊤` to `⊤` and `n : ℕ` to `(n : EReal)`. -/
def enatToEReal : ℕ∞ → EReal
  | ⊤ => ⊤
  | (n : ℕ) => (n : EReal)

@[simp]
theorem enatToEReal_top : enatToEReal ⊤ = ⊤ := rfl

@[simp]
theorem enatToEReal_coe (n : ℕ) : enatToEReal (n : ℕ∞) = (n : EReal) := rfl

theorem enatToEReal_mono : Monotone enatToEReal := by
  intro a b hab
  cases a with
  | top => have hb : b = ⊤ := top_unique hab; subst hb; rfl
  | coe m =>
    cases b with
    | top => exact le_top
    | coe n =>
      simp only [enatToEReal_coe, Nat.cast_le]; exact ENat.natCast_le_natCast.mp hab

/-- Extended-cardinality count `# {c ∈ S_ε | area c ≤ 4π(L - 1)}` in `ℕ∞`. -/
def surfaceCountE {C : Type*} (S_ε : Set C) (area : C → ℝ) (L : ℝ) : ℕ∞ :=
  Set.encard {c ∈ S_ε | area c ≤ 4 * Real.pi * (L - 1)}

theorem surfaceCountE_def {C : Type*} (S_ε : Set C) (area : C → ℝ) (L : ℝ) :
    surfaceCountE S_ε area L = Set.encard {c ∈ S_ε | area c ≤ 4 * Real.pi * (L - 1)} := rfl

/-- Finite-cardinality count `# {c ∈ S_ε | area c ≤ 4π(L - 1)}` in `ℕ`. -/
def surfaceCount {C : Type*} (S_ε : Set C) (area : C → ℝ) (L : ℝ) : ℕ :=
  Set.ncard {c ∈ S_ε | area c ≤ 4 * Real.pi * (L - 1)}

theorem surfaceCount_def {C : Type*} (S_ε : Set C) (area : C → ℝ) (L : ℝ) :
    surfaceCount S_ε area L = Set.ncard {c ∈ S_ε | area c ≤ 4 * Real.pi * (L - 1)} := rfl

/-- Extended-real entropy ratio $\frac{\ln \#\{c \in S_\varepsilon \mid \mathrm{area}(c) \le
4\pi(L - 1)\}}{L \ln L}$ for $L > 1$ (and `0` for $L \le 1$, `⊤` when the count is infinite). -/
def entropyRatio {C : Type*} (S_ε : Set C) (area : C → ℝ) (L : ℝ) : EReal :=
  if L ≤ 1 then 0
  else match surfaceCountE S_ε area L with
    | ⊤ => ⊤
    | (n : ℕ) => ((Real.log (n : ℝ) / (L * Real.log L) : ℝ) : EReal)

theorem entropyRatio_def {C : Type*} (S_ε : Set C) (area : C → ℝ) (L : ℝ) :
    entropyRatio S_ε area L =
      if L ≤ 1 then 0
      else match surfaceCountE S_ε area L with
        | ⊤ => ⊤
        | (n : ℕ) => ((Real.log (n : ℝ) / (L * Real.log L) : ℝ) : EReal) := rfl

private theorem real_log_natCast_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  rcases n with _ | n
  · simp
  · exact Real.log_nonneg (by norm_cast; omega)

private theorem real_log_natCast_mono : Monotone (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  intro m n hmn; rcases m with _ | m
  · simpa using real_log_natCast_nonneg n
  · exact Real.log_le_log (by norm_cast; omega) (by exact_mod_cast hmn)

theorem entropyRatio_nonneg {C : Type*} (S_ε : Set C) (area : C → ℝ) (L : ℝ) :
    0 ≤ entropyRatio S_ε area L := by
  rw [entropyRatio_def]
  split_ifs with hL
  · rfl
  · have hL1 : 1 < L := lt_of_not_ge hL
    have hdenom : 0 ≤ L * Real.log L :=
      mul_nonneg (zero_lt_one.trans hL1).le (Real.log_pos hL1).le
    cases surfaceCountE S_ε area L with
    | top => exact le_top
    | coe n => exact EReal.coe_nonneg.mpr (div_nonneg (real_log_natCast_nonneg n) hdenom)

/-- The $\varepsilon$-level minimal surface entropy
$E_\varepsilon(g) := \limsup_{L \to \infty} \frac{\ln \#\{c \in S_\varepsilon \mid
\mathrm{area}(c) \le 4\pi(L - 1)\}}{L \ln L}$. -/
def epsilonEntropy {C : Type*} (S_ε : Set C) (area : C → ℝ) : EReal :=
  Filter.limsup (entropyRatio S_ε area) Filter.atTop

theorem epsilonEntropy_def {C : Type*} (S_ε : Set C) (area : C → ℝ) :
    epsilonEntropy S_ε area = Filter.limsup (entropyRatio S_ε area) Filter.atTop := rfl

theorem epsilonEntropy_nonneg {C : Type*} (S_ε : Set C) (area : C → ℝ) :
    0 ≤ epsilonEntropy S_ε area := by
  rw [epsilonEntropy_def]
  exact Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall (entropyRatio_nonneg S_ε area)).frequently

/-- The **minimal surface entropy** $E(g) := \inf_{\varepsilon > 0} E_\varepsilon(g)$, coinciding
with $\lim_{\varepsilon \to 0^+} E_\varepsilon(g)$ whenever $S_\varepsilon$ is monotone in
$\varepsilon > 0$. -/
def minimalSurfaceEntropy {C : Type*} (S : ℝ → Set C) (area : C → ℝ) : EReal :=
  ⨅ ε : Set.Ioi (0 : ℝ), epsilonEntropy (S ε.1) area

theorem minimalSurfaceEntropy_def {C : Type*} (S : ℝ → Set C) (area : C → ℝ) :
    minimalSurfaceEntropy S area = ⨅ ε : Set.Ioi (0 : ℝ), epsilonEntropy (S ε.1) area := rfl

theorem minimalSurfaceEntropy_nonneg {C : Type*} (S : ℝ → Set C) (area : C → ℝ) :
    0 ≤ minimalSurfaceEntropy S area := by
  rw [minimalSurfaceEntropy_def]; exact le_iInf fun ε ↦ epsilonEntropy_nonneg (S ε.1) area

end EntropyDefinitions

/-! ### 2. Monotonicity, Rescaling, Comparison, and Cover-Counting Laws -/

section EntropyLaws

variable {C : Type*}

/-- Monotonicity of `surfaceCountE` under subset inclusion. -/
theorem surfaceCountE_mono_set {S₁ S₂ : Set C} (hS : S₁ ⊆ S₂) (area : C → ℝ)
    (L : ℝ) :
    surfaceCountE S₁ area L ≤ surfaceCountE S₂ area L :=
  Set.encard_le_encard fun _ hc ↦ ⟨hS hc.1, hc.2⟩

/-- Monotonicity of `surfaceCountE` in $\varepsilon$ for a monotone family `S`. -/
theorem surfaceCountE_mono_eps {S : ℝ → Set C}
    (hS : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (area : C → ℝ) (L : ℝ) :
    surfaceCountE (S ε₁) area L ≤ surfaceCountE (S ε₂) area L :=
  surfaceCountE_mono_set (hS hε₁ hε) area L

/-- Monotonicity of `surfaceCount` in $\varepsilon$ when the larger sublevel set is finite. -/
theorem surfaceCount_mono_eps {S : ℝ → Set C}
    (hS : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) (area : C → ℝ) (L : ℝ)
    (hfin : {c ∈ S ε₂ | area c ≤ 4 * Real.pi * (L - 1)}.Finite) :
    surfaceCount (S ε₁) area L ≤ surfaceCount (S ε₂) area L :=
  Set.ncard_le_ncard (fun _ hc ↦ ⟨hS hε₁ hε hc.1, hc.2⟩) hfin

/-- Counting comparison under an area inequality $c \cdot \mathrm{area}_1 \le \mathrm{area}_2$
($c > 0$). -/
theorem surfaceCountE_mono_area {S_ε : Set C} {area₁ area₂ : C → ℝ} {c : ℝ} (hc : 0 < c)
    (harea : ∀ x ∈ S_ε, c * area₁ x ≤ area₂ x) (L : ℝ) :
    surfaceCountE S_ε area₂ L ≤ surfaceCountE S_ε area₁ (1 + (L - 1) / c) := by
  refine Set.encard_le_encard fun x hx ↦ ⟨hx.1, ?_⟩
  have h1 : c * area₁ x ≤ 4 * Real.pi * (L - 1) := (harea x hx.1).trans hx.2
  have h2 : area₁ x ≤ 4 * Real.pi * ((L - 1) / c) := by
    rw [← mul_div_assoc]; exact (le_div_iff₀ hc).mpr (by linarith)
  simpa [add_sub_cancel_left] using h2

/-- Finite-cardinality counting comparison under $c \cdot \mathrm{area}_1 \le \mathrm{area}_2$
($c > 0$). -/
theorem surfaceCount_mono_area {S_ε : Set C} {area₁ area₂ : C → ℝ} {c : ℝ} (hc : 0 < c)
    (harea : ∀ x ∈ S_ε, c * area₁ x ≤ area₂ x) (L : ℝ)
    (hfin : {x ∈ S_ε | area₁ x ≤ 4 * Real.pi * ((L - 1) / c)}.Finite) :
    surfaceCount S_ε area₂ L ≤ surfaceCount S_ε area₁ (1 + (L - 1) / c) := by
  refine Set.ncard_le_ncard (fun x hx ↦ ⟨hx.1, ?_⟩) ?_
  · have h1 : c * area₁ x ≤ 4 * Real.pi * (L - 1) := (harea x hx.1).trans hx.2
    have h2 : area₁ x ≤ 4 * Real.pi * ((L - 1) / c) := by
      rw [← mul_div_assoc]; exact (le_div_iff₀ hc).mpr (by linarith)
    simpa [add_sub_cancel_left] using h2
  · simpa [add_sub_cancel_left] using hfin

theorem entropyRatio_mono_of_encard_le {S₁ S₂ : Set C} {area₁ area₂ : C → ℝ} {L : ℝ}
    (hc : surfaceCountE S₁ area₁ L ≤ surfaceCountE S₂ area₂ L) :
    entropyRatio S₁ area₁ L ≤ entropyRatio S₂ area₂ L := by
  rw [entropyRatio_def, entropyRatio_def]
  split_ifs with hL
  · rfl
  · have hL1 : 1 < L := lt_of_not_ge hL
    have hdenom : 0 < L * Real.log L := mul_pos (zero_lt_one.trans hL1) (Real.log_pos hL1)
    cases hc1 : surfaceCountE S₁ area₁ L with
    | top =>
      rw [hc1] at hc; have hc2 : surfaceCountE S₂ area₂ L = ⊤ := top_unique hc; rw [hc2]
    | coe m =>
      cases hc2 : surfaceCountE S₂ area₂ L with
      | top => exact le_top
      | coe n =>
        rw [hc1, hc2, ENat.natCast_le_natCast] at hc
        exact EReal.coe_le_coe_iff.mpr
          (div_le_div_of_nonneg_right (real_log_natCast_mono hc) hdenom.le)

theorem entropyRatio_mono_set {S₁ S₂ : Set C} (hS : S₁ ⊆ S₂) (area : C → ℝ)
    (L : ℝ) :
    entropyRatio S₁ area L ≤ entropyRatio S₂ area L :=
  entropyRatio_mono_of_encard_le (surfaceCountE_mono_set hS area L)

theorem epsilonEntropy_mono_set {S₁ S₂ : Set C} (hS : S₁ ⊆ S₂) (area : C → ℝ) :
    epsilonEntropy S₁ area ≤ epsilonEntropy S₂ area :=
  Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L ↦ entropyRatio_mono_set hS area L)

/-- For a monotone family `S` on `(0, ∞)`, $E_\varepsilon$ converges to `minimalSurfaceEntropy S`
as $\varepsilon \to 0^+$. -/
theorem tendsto_epsilonEntropy_nhdsWithin {S : ℝ → Set C}
    (hS : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂)
    (area : C → ℝ) :
    Filter.Tendsto (fun ε ↦ epsilonEntropy (S ε) area) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (minimalSurfaceEntropy S area)) := by
  rw [minimalSurfaceEntropy_def, tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ha.trans_le
      (iInf_le (fun δ : Set.Ioi (0 : ℝ) ↦ epsilonEntropy (S δ.1) area) ⟨ε, hε⟩)
  · obtain ⟨⟨ε₀, hε₀⟩, hlt⟩ :
        ∃ ε₀ : Set.Ioi (0 : ℝ), epsilonEntropy (S ε₀.1) area < b := by
      by_contra hall; push Not at hall; exact hb.not_ge (le_iInf hall)
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact (epsilonEntropy_mono_set (hS hε.1 hε.2.le) area).trans_lt hlt

/-- Asymptotic logarithmic ratio $\lim_{L \to \infty} \frac{\ln(a L + b)}{\ln L} = 1$ for $a > 0$.
-/
theorem tendsto_log_linear_div_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Filter.Tendsto (fun L : ℝ ↦ Real.log (a * L + b) / Real.log L) Filter.atTop (nhds 1) := by
  have hb0 : Filter.Tendsto (fun L : ℝ ↦ b / L) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hdiv : Filter.Tendsto (fun L : ℝ ↦ a + b / L) Filter.atTop (nhds a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hb0
  have hlog_shift :
      Filter.Tendsto (fun L : ℝ ↦ Real.log (a + b / L) / Real.log L) Filter.atTop (nhds 0) :=
    ((Real.continuousAt_log ha.ne').tendsto.comp hdiv).div_atTop Real.tendsto_log_atTop
  have h1 : Filter.Tendsto (fun L : ℝ ↦ 1 + Real.log (a + b / L) / Real.log L)
      Filter.atTop (nhds 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hlog_shift
  refine h1.congr' ?_
  have hpos : ∀ᶠ L : ℝ in Filter.atTop, 0 < a + b / L := hdiv.eventually (lt_mem_nhds ha)
  filter_upwards [Filter.eventually_gt_atTop 1, hpos] with L hL1 hLa
  have hL0 : 0 < L := zero_lt_one.trans hL1
  have hlogL : Real.log L ≠ 0 := (Real.log_pos hL1).ne'
  have hlin : a * L + b = L * (a + b / L) := by field_simp [hL0.ne']
  rw [hlin, Real.log_mul hL0.ne' hLa.ne', add_div, div_self hlogL]

/-- Key rescaling denominator limit for minimal surface entropy:
$\lim_{L \to \infty} \frac{(1 + (L - 1)/c)\ln(1 + (L - 1)/c)}{L \ln L} = c^{-1}$ for $c > 0$. -/
theorem tendsto_rescaled_entropy_denom {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto
      (fun L : ℝ ↦ ((1 + (L - 1) / c) * Real.log (1 + (L - 1) / c)) / (L * Real.log L))
      Filter.atTop (nhds c⁻¹) := by
  have hlin : Filter.Tendsto (fun L : ℝ ↦ (1 + (L - 1) / c) / L) Filter.atTop
      (nhds c⁻¹) := by
    have hdiv0 : Filter.Tendsto (fun L : ℝ ↦ (1 - c⁻¹) / L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h0 : Filter.Tendsto (fun L : ℝ ↦ c⁻¹ + (1 - c⁻¹) / L) Filter.atTop
        (nhds c⁻¹) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := c⁻¹)).add hdiv0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with L hL; field_simp [hc.ne', hL.ne']; ring
  have hlog : Filter.Tendsto (fun L : ℝ ↦ Real.log (1 + (L - 1) / c) / Real.log L)
      Filter.atTop (nhds 1) := by
    refine (tendsto_log_linear_div_log (inv_pos.mpr hc) (1 - c⁻¹)).congr fun L ↦ ?_
    congr 2; field_simp [hc.ne']; ring
  have hprod := hlin.mul hlog; rw [mul_one] at hprod; exact hprod.congr fun L ↦ by ring

private theorem surfaceCountE_const_mul (S_ε : Set C) (area : C → ℝ) {c : ℝ} (hc : 0 < c)
    (L : ℝ) :
    surfaceCountE S_ε (fun x ↦ c * area x) L = surfaceCountE S_ε area (1 + (L - 1) / c) := by
  refine congrArg Set.encard (Set.ext fun x ↦ ?_)
  simp only [Set.mem_ofPred_eq, add_sub_cancel_left]
  refine and_congr_right fun _ ↦ ?_; rw [mul_div_assoc', le_div_iff₀ hc, mul_comm c (area x)]

private theorem map_linear_rescaling_atTop {c : ℝ} (hc : 0 < c) :
    Filter.map (fun L : ℝ ↦ 1 + (L - 1) / c) Filter.atTop = Filter.atTop := by
  let φ : ℝ → ℝ := fun L ↦ 1 + (L - 1) / c
  let ψ : ℝ → ℝ := fun L ↦ 1 + c * (L - 1)
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop (ψ B)] with L hL
    have h1 : B - 1 ≤ (L - 1) / c := (le_div_iff₀ hc).mpr (by dsimp only [ψ] at hL; linarith)
    dsimp only [φ]; linarith
  have hψ_top : Filter.Tendsto ψ Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun B ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop (φ B)] with L hL
    have h1 : (B - 1) / c ≤ L - 1 := by dsimp only [φ] at hL; linarith
    have h2 : B - 1 ≤ c * (L - 1) := by have := (div_le_iff₀' hc).mp h1; linarith
    dsimp only [ψ]; linarith
  refine le_antisymm hφ_top fun s hs ↦ ?_
  rw [Filter.mem_map] at hs
  have hpre : ψ ⁻¹' (φ ⁻¹' s) = s := by
    ext L; simp only [Set.mem_preimage, φ, ψ, add_sub_cancel_left,
      mul_div_cancel_left₀ _ hc.ne', add_sub_cancel]
  rw [← hpre]; exact hψ_top hs

private theorem ereal_iInf_const_mul {ι : Type*} {a : ℝ} (ha : 0 < a) (f : ι → EReal) :
    (a : EReal) * (⨅ i, f i) = ⨅ i, (a : EReal) * f i := by
  refine le_antisymm (le_iInf fun i ↦
    mul_le_mul_of_nonneg_left (iInf_le f i) (EReal.coe_nonneg.mpr ha.le)) ?_
  have hinv : ((a⁻¹ : ℝ) : EReal) * (⨅ i, (a : EReal) * f i) ≤ ⨅ i, f i := by
    refine le_iInf fun i ↦ (mul_le_mul_of_nonneg_left (iInf_le (fun j ↦ (a : EReal) * f j) i)
      (EReal.coe_nonneg.mpr (inv_pos.mpr ha).le)).trans_eq ?_
    rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ ha.ne', EReal.coe_one, one_mul]
  have h2 := mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr ha.le)
  rw [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ ha.ne', EReal.coe_one, one_mul] at h2
  exact h2

/-- **Exact rescaling law at level $\varepsilon$**: for any $c > 0$,
$E_\varepsilon(c \cdot \mathrm{area}) = c^{-1} E_\varepsilon(\mathrm{area})$. -/
theorem epsilonEntropy_const_mul (S_ε : Set C) (area : C → ℝ) {c : ℝ} (hc : 0 < c) :
    epsilonEntropy S_ε (fun x ↦ c * area x) =
      ((c⁻¹ : ℝ) : EReal) * epsilonEntropy S_ε area := by
  let φ : ℝ → ℝ := fun L ↦ 1 + (L - 1) / c
  let r : ℝ → ℝ := fun L ↦ (φ L * Real.log (φ L)) / (L * Real.log L)
  have hφ_top : Filter.Tendsto φ Filter.atTop Filter.atTop := (map_linear_rescaling_atTop hc).le
  have hr : Filter.Tendsto (fun L ↦ (r L : EReal)) Filter.atTop (nhds ((c⁻¹ : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_rescaled_entropy_denom hc)
  have hev : ∀ᶠ L in Filter.atTop,
      entropyRatio S_ε (fun x ↦ c * area x) L =
        entropyRatio S_ε area (φ L) * (r L : EReal) := by
    filter_upwards [Filter.eventually_gt_atTop 1, hφ_top.eventually_gt_atTop 1] with L hL hφL
    have hr_pos : 0 < r L := div_pos
      (mul_pos (zero_lt_one.trans hφL) (Real.log_pos hφL))
      (mul_pos (zero_lt_one.trans hL) (Real.log_pos hL))
    rw [entropyRatio_def, entropyRatio_def]
    simp only [not_le.mpr hL, not_le.mpr hφL, ↓reduceIte, surfaceCountE_const_mul S_ε area hc L]
    cases surfaceCountE S_ε area (φ L) with
    | top => exact (EReal.top_mul_coe_of_pos hr_pos).symm
    | coe n =>
      rw [← EReal.coe_mul]
      have hφlog : φ L * Real.log (φ L) ≠ 0 :=
        (mul_pos (zero_lt_one.trans hφL) (Real.log_pos hφL)).ne'
      exact congrArg (fun x : ℝ ↦ (x : EReal)) (div_mul_div_cancel₀ hφlog).symm
  have hcomp : Filter.limsup (fun L ↦ entropyRatio S_ε area (φ L)) Filter.atTop =
      epsilonEntropy S_ε area := by
    change Filter.limsup (entropyRatio S_ε area ∘ φ) Filter.atTop = epsilonEntropy S_ε area
    rw [Filter.limsup_comp, map_linear_rescaling_atTop hc, epsilonEntropy_def]
  have hlim_r_sup : Filter.limsup (fun L ↦ (r L : EReal)) Filter.atTop =
      ((c⁻¹ : ℝ) : EReal) := hr.limsup_eq
  have hlim_r_inf : Filter.liminf (fun L ↦ (r L : EReal)) Filter.atTop =
      ((c⁻¹ : ℝ) : EReal) := hr.liminf_eq
  have hr_nonneg : 0 ≤ᶠ[Filter.atTop] fun L ↦ (r L : EReal) := by
    filter_upwards [Filter.eventually_gt_atTop 1, hφ_top.eventually_gt_atTop 1] with L hL hφL
    exact EReal.coe_nonneg.mpr (div_nonneg
      (mul_nonneg (zero_lt_one.trans hφL).le (Real.log_pos hφL).le)
      (mul_nonneg (zero_lt_one.trans hL).le (Real.log_pos hL).le))
  have hu_freq : ∃ᶠ L in Filter.atTop, 0 ≤ entropyRatio S_ε area (φ L) :=
    (Filter.Eventually.of_forall fun L ↦ entropyRatio_nonneg S_ε area (φ L)).frequently
  have hc_ne_zero : ((c⁻¹ : ℝ) : EReal) ≠ 0 := EReal.coe_ne_zero.mpr (inv_pos.mpr hc).ne'
  have hc_ne_top : ((c⁻¹ : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  rw [epsilonEntropy_def, Filter.limsup_congr hev]
  refine le_antisymm ?_ ?_
  · calc Filter.limsup (fun L ↦ entropyRatio S_ε area (φ L) * (r L : EReal)) Filter.atTop
        ≤ Filter.limsup (fun L ↦ entropyRatio S_ε area (φ L)) Filter.atTop *
            Filter.limsup (fun L ↦ (r L : EReal)) Filter.atTop :=
          EReal.limsup_mul_le hu_freq hr_nonneg (Or.inr (hlim_r_sup ▸ hc_ne_top))
            (Or.inr (hlim_r_sup ▸ hc_ne_zero))
      _ = ((c⁻¹ : ℝ) : EReal) * epsilonEntropy S_ε area := by
          rw [hcomp, hlim_r_sup, EReal.mul_comm]
  · calc ((c⁻¹ : ℝ) : EReal) * epsilonEntropy S_ε area
        = Filter.limsup (fun L ↦ entropyRatio S_ε area (φ L)) Filter.atTop *
            Filter.liminf (fun L ↦ (r L : EReal)) Filter.atTop := by
          rw [hcomp, hlim_r_inf, EReal.mul_comm]
      _ ≤ Filter.limsup (fun L ↦ entropyRatio S_ε area (φ L) * (r L : EReal)) Filter.atTop :=
          EReal.le_limsup_mul hu_freq hr_nonneg

/-- **Exact rescaling law**: for any $c > 0$,
$E(c \cdot \mathrm{area}) = c^{-1} E(\mathrm{area})$. -/
theorem minimalSurfaceEntropy_const_mul (S : ℝ → Set C) (area : C → ℝ) {c : ℝ}
    (hc : 0 < c) :
    minimalSurfaceEntropy S (fun x ↦ c * area x) =
      ((c⁻¹ : ℝ) : EReal) * minimalSurfaceEntropy S area := by
  rw [minimalSurfaceEntropy_def, minimalSurfaceEntropy_def,
    ereal_iInf_const_mul (inv_pos.mpr hc)]
  exact iInf_congr fun ε ↦ epsilonEntropy_const_mul (S ε.1) area hc

theorem epsilonEntropy_mono_of_le (S_ε : Set C) {area₁ area₂ : C → ℝ}
    (harea : ∀ x ∈ S_ε, area₁ x ≤ area₂ x) :
    epsilonEntropy S_ε area₂ ≤ epsilonEntropy S_ε area₁ := by
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun L ↦ ?_)
  refine entropyRatio_mono_of_encard_le (Set.encard_le_encard fun x hx ↦ ⟨hx.1, ?_⟩)
  exact (harea x hx.1).trans hx.2

/-- **Entropy comparison from asymptotic area comparison**: if there exist
$\varepsilon_0 > 0$ and $\alpha > 0$ such that $\mathrm{area}_0(x) \le \alpha\,\mathrm{area}(x)$
for all $x \in S_{\varepsilon_0}$, then $E(\mathrm{area}) \le \alpha\, E(\mathrm{area}_0)$. -/
theorem minimalSurfaceEntropy_le_of_eventually_area_le {S : ℝ → Set C}
    (hS : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂)
    {area area₀ : C → ℝ} {ε₀ α : ℝ} (hε₀ : 0 < ε₀) (hα : 0 < α)
    (harea : ∀ x ∈ S ε₀, area₀ x ≤ α * area x) :
    minimalSurfaceEntropy S area ≤ (α : EReal) * minimalSurfaceEntropy S area₀ := by
  rw [minimalSurfaceEntropy_def, minimalSurfaceEntropy_def, ereal_iInf_const_mul hα]
  refine le_iInf fun ε ↦ ?_
  let ε' : ℝ := min ε.1 ε₀
  have hε' : 0 < ε' := lt_min ε.2 hε₀
  have harea' : ∀ x ∈ S ε', α⁻¹ * area₀ x ≤ area x := fun x hx ↦ by
    have hx₀ : x ∈ S ε₀ := hS hε' (min_le_right _ _) hx
    calc α⁻¹ * area₀ x ≤ α⁻¹ * (α * area x) :=
          mul_le_mul_of_nonneg_left (harea x hx₀) (inv_pos.mpr hα).le
      _ = area x := by rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]
  calc ⨅ δ : Set.Ioi (0 : ℝ), epsilonEntropy (S δ.1) area
      ≤ epsilonEntropy (S ε') area :=
        iInf_le (fun δ : Set.Ioi (0 : ℝ) ↦ epsilonEntropy (S δ.1) area) ⟨ε', hε'⟩
    _ ≤ epsilonEntropy (S ε') (fun x ↦ α⁻¹ * area₀ x) :=
        epsilonEntropy_mono_of_le (S ε') harea'
    _ = (α : EReal) * epsilonEntropy (S ε') area₀ := by
        rw [epsilonEntropy_const_mul (S ε') area₀ (inv_pos.mpr hα), inv_inv]
    _ ≤ (α : EReal) * epsilonEntropy (S ε.1) area₀ := by
        refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr hα.le)
        exact epsilonEntropy_mono_set (hS hε' (min_le_left _ _)) area₀

/-- If for every $\delta > 0$ there is $\varepsilon_0 > 0$ with
$\mathrm{area}_0(x) \le (1 + \delta)\,\mathrm{area}(x)$ on $S_{\varepsilon_0}$, then
$E(\mathrm{area}) \le E(\mathrm{area}_0)$. -/
theorem minimalSurfaceEntropy_le_of_forall_eventually_area_le {S : ℝ → Set C}
    (hS : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂)
    {area area₀ : C → ℝ}
    (h : ∀ δ : ℝ, 0 < δ →
      ∃ ε₀ > 0, ∀ x ∈ S ε₀, area₀ x ≤ (1 + δ) * area x) :
    minimalSurfaceEntropy S area ≤ minimalSurfaceEntropy S area₀ := by
  have hbound : ∀ δ : ℝ, 0 < δ →
      minimalSurfaceEntropy S area ≤
        ((1 + δ : ℝ) : EReal) * minimalSurfaceEntropy S area₀ := by
    intro δ hδ; obtain ⟨ε₀, hε₀, harea⟩ := h δ hδ
    exact minimalSurfaceEntropy_le_of_eventually_area_le hS hε₀ (by linarith) harea
  cases hE₀ : minimalSurfaceEntropy S area₀ with
  | top => exact le_top
  | bot =>
    exfalso; have hnn := minimalSurfaceEntropy_nonneg S area₀; rw [hE₀] at hnn
    exact absurd hnn (by decide)
  | coe e₀ =>
    have he₀ : 0 ≤ e₀ := by
      have hnn := minimalSurfaceEntropy_nonneg S area₀; rw [hE₀] at hnn
      exact EReal.coe_nonneg.mp hnn
    rcases eq_or_lt_of_le he₀ with rfl | he₀_pos
    · have h1 := hbound 1 zero_lt_one; rw [hE₀, EReal.coe_zero, mul_zero] at h1; exact h1
    · cases hE : minimalSurfaceEntropy S area with
      | bot => exact bot_le
      | top =>
        exfalso; have h1 := hbound 1 zero_lt_one; rw [hE, hE₀, ← EReal.coe_mul] at h1
        exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
      | coe e =>
        refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        have h1 := hbound (ε / e₀) (div_pos hε he₀_pos)
        rw [hE, hE₀, ← EReal.coe_mul, EReal.coe_le_coe_iff, add_mul, one_mul,
          div_mul_cancel₀ _ he₀_pos.ne'] at h1
        exact h1

/-- Asymptotic limit for the cover-counting lower bound:
$\lim_{k \to \infty} \frac{2 l_k \ln(c l_k)}{L_k \ln L_k} = \frac{2}{a}$ when
$L_k = 1 + a(l_k - 1)$, $a > 0$, $c > 0$, and $l_k \to \infty$. -/
theorem tendsto_cover_entropy_lower {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {l : ℕ → ℝ}
    (hl : Filter.Tendsto l Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun k ↦ (2 * l k * Real.log (c * l k)) /
        ((1 + a * (l k - 1)) * Real.log (1 + a * (l k - 1))))
      Filter.atTop (nhds (2 / a)) := by
  have hratio : Filter.Tendsto (fun k ↦ l k / (1 + a * (l k - 1)))
      Filter.atTop (nhds a⁻¹) := by
    have hdiv0 : Filter.Tendsto (fun k ↦ (1 - a) / l k) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hl
    have hden : Filter.Tendsto (fun k ↦ a + (1 - a) / l k) Filter.atTop (nhds a) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hdiv0
    refine hden.inv₀ ha.ne' |>.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with k hk; field_simp [hk.ne']; ring
  have hlog1 : Filter.Tendsto (fun k ↦ Real.log (c * l k) / Real.log (l k))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, add_zero] using (tendsto_log_linear_div_log hc 0).comp hl
  have hlog2 : Filter.Tendsto (fun k ↦ Real.log (1 + a * (l k - 1)) / Real.log (l k))
      Filter.atTop (nhds 1) := by
    refine (tendsto_log_linear_div_log ha (1 - a)).comp hl |>.congr fun k ↦ ?_
    dsimp only [Function.comp_def]; rw [show 1 + a * (l k - 1) = a * l k + (1 - a) by ring]
  have hdiv : Filter.Tendsto
      (fun k ↦ (Real.log (c * l k) / Real.log (l k)) /
        (Real.log (1 + a * (l k - 1)) / Real.log (l k)))
      Filter.atTop (nhds 1) := by
    have h0 := hlog1.div hlog2 one_ne_zero; rw [div_one] at h0; exact h0
  have hcomb : Filter.Tendsto
      (fun k ↦ 2 * (l k / (1 + a * (l k - 1))) *
        ((Real.log (c * l k) / Real.log (l k)) /
          (Real.log (1 + a * (l k - 1)) / Real.log (l k))))
      Filter.atTop (nhds (2 / a)) := by
    simpa only [mul_one, ← div_eq_mul_inv] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hratio).mul hdiv
  refine hcomb.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 1] with k hk
  have hlogl : Real.log (l k) ≠ 0 := (Real.log_pos hk).ne'
  have hden1 : 1 < 1 + a * (l k - 1) := by nlinarith
  have hlogden : Real.log (1 + a * (l k - 1)) ≠ 0 := (Real.log_pos hden1).ne'
  field_simp [hlogl, (zero_lt_one.trans hden1).ne', hlogden]

/-- **Entropy lower bound from cover-counting sequences**: if for all
sufficiently large $m$ there exist $c_m > 0$ and $l_m^k \to \infty$ with
$\#\{x \in S_{1/m} \mid \mathrm{area}(x) \le 4\pi(L_m^k - 1)\} \ge (c_m l_m^k)^{2 l_m^k}$
for $L_m^k = 1 + (\alpha + \delta)(l_m^k - 1)$ ($\alpha + \delta > 0$), then
$(( \alpha + \delta ) : \mathrm{EReal}) \cdot E(\mathrm{area}) \ge 2$. -/
theorem mul_minimalSurfaceEntropy_ge_two_of_cover_count {S : ℝ → Set C}
    (hS : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂)
    (area : C → ℝ) {α δ : ℝ} (had : 0 < α + δ)
    (hcov : ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ (c : ℝ) (l : ℕ → ℝ), 0 < c ∧
      Filter.Tendsto l Filter.atTop Filter.atTop ∧
      ∀ k : ℕ, ((Real.rpow (c * l k) (2 * l k) : ℝ) : EReal) ≤
        enatToEReal (surfaceCountE (S (1 / (m : ℝ))) area (1 + (α + δ) * (l k - 1)))) :
    (2 : EReal) ≤ ((α + δ : ℝ) : EReal) * minimalSurfaceEntropy S area := by
  have hdiv : ((2 / (α + δ) : ℝ) : EReal) ≤ minimalSurfaceEntropy S area := by
    rw [minimalSurfaceEntropy_def]; refine le_iInf fun ε ↦ ?_
    obtain ⟨M, hM⟩ := hcov
    let m : ℕ := max M (Nat.floor ε.1⁻¹ + 1)
    have hm_M : M ≤ m := le_max_left _ _
    have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
    have hm_inv : 1 / (m : ℝ) ≤ ε.1 := by
      have hm_gt : ε.1⁻¹ < (m : ℝ) := by
        have h1 : ε.1⁻¹ < (Nat.floor ε.1⁻¹ + 1 : ℕ) := by
          push_cast; exact Nat.lt_floor_add_one ε.1⁻¹
        exact h1.trans_le (by exact_mod_cast le_max_right M (Nat.floor ε.1⁻¹ + 1))
      rw [one_div, inv_le_comm₀ (by exact_mod_cast hm_pos) ε.2]; exact hm_gt.le
    obtain ⟨c, l, hc, hl, hcount⟩ := hM m hm_M
    let L : ℕ → ℝ := fun k ↦ 1 + (α + δ) * (l k - 1)
    have hL_top : Filter.Tendsto L Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun k ↦ (α + δ) * (l k - 1)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop had (hl.atTop_add tendsto_const_nhds)
      simpa only [add_comm _ (1 : ℝ)] using h1.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have hev_le : ∀ᶠ k in Filter.atTop,
        (((2 * l k * Real.log (c * l k)) / (L k * Real.log (L k)) : ℝ) : EReal) ≤
          entropyRatio (S ε.1) area (L k) := by
      filter_upwards [hl.eventually_gt_atTop 1, hL_top.eventually_gt_atTop 1] with k hlk hLk
      have hcl_pos : 0 < c * l k := mul_pos hc (zero_lt_one.trans hlk)
      have hsub : S (1 / (m : ℝ)) ⊆ S ε.1 :=
        hS (div_pos one_pos (by exact_mod_cast hm_pos)) hm_inv
      have hcnt : ((Real.rpow (c * l k) (2 * l k) : ℝ) : EReal) ≤
          enatToEReal (surfaceCountE (S ε.1) area (L k)) :=
        (hcount k).trans (enatToEReal_mono (surfaceCountE_mono_set hsub area (L k)))
      rw [entropyRatio_def]; simp only [not_le.mpr hLk, ↓reduceIte]
      cases hsc : surfaceCountE (S ε.1) area (L k) with
      | top => exact le_top
      | coe n =>
        rw [hsc, enatToEReal_coe] at hcnt
        have hnr : Real.rpow (c * l k) (2 * l k) ≤ (n : ℝ) := EReal.coe_le_coe_iff.mp hcnt
        have hpow_pos : 0 < Real.rpow (c * l k) (2 * l k) := Real.rpow_pos_of_pos hcl_pos _
        have hlog_le : 2 * l k * Real.log (c * l k) ≤ Real.log (n : ℝ) := by
          calc 2 * l k * Real.log (c * l k)
              = Real.log (Real.rpow (c * l k) (2 * l k)) := (Real.log_rpow hcl_pos _).symm
            _ ≤ Real.log (n : ℝ) := Real.log_le_log hpow_pos hnr
        have hdenom_pos : 0 < L k * Real.log (L k) :=
          mul_pos (zero_lt_one.trans hLk) (Real.log_pos hLk)
        exact EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right hlog_le hdenom_pos.le)
    have hlim : Filter.Tendsto
        (fun k ↦ (((2 * l k * Real.log (c * l k)) / (L k * Real.log (L k)) : ℝ) : EReal))
        Filter.atTop (nhds ((2 / (α + δ) : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr (tendsto_cover_entropy_lower had hc hl)
    calc ((2 / (α + δ) : ℝ) : EReal)
        = Filter.limsup
            (fun k ↦ (((2 * l k * Real.log (c * l k)) / (L k * Real.log (L k)) : ℝ) : EReal))
            Filter.atTop := hlim.limsup_eq.symm
      _ ≤ Filter.limsup (fun k ↦ entropyRatio (S ε.1) area (L k)) Filter.atTop :=
          Filter.limsup_le_limsup hev_le
      _ ≤ epsilonEntropy (S ε.1) area := by
          change Filter.limsup (entropyRatio (S ε.1) area ∘ L) Filter.atTop ≤
            epsilonEntropy (S ε.1) area
          rw [Filter.limsup_comp, epsilonEntropy_def]
          exact Filter.limsup_le_limsup_of_le hL_top
  have hmul := mul_le_mul_of_nonneg_left hdiv (EReal.coe_nonneg.mpr had.le)
  rw [← EReal.coe_mul, mul_div_cancel₀ _ had.ne'] at hmul
  exact hmul

end EntropyLaws

/-! ### 3. Metric-Level Riemannian Helpers -/

section MetricHelpers

section TotalVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- Total Riemannian volume of a compact Riemannian manifold `(M, g)` via
`TauCeti.riemannianTotalVolume`. -/
def metricTotalVolume
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) : ℝ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  TauCeti.riemannianTotalVolume I M

theorem metricTotalVolume_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    metricTotalVolume I M g =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
        IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x);
      TauCeti.riemannianTotalVolume I M) := rfl

theorem metricTotalVolume_nonneg
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    0 ≤ metricTotalVolume I M g :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  TauCeti.riemannianTotalVolume_nonneg

end TotalVolume

section IsometryAndEntropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Two smooth Riemannian metrics `g₁, g₂` on `M` are **isometric** when there exists a smooth
diffeomorphism `Φ : Diffeomorph I I M M ∞` pulling `g₂` back to `g₁`. -/
def AreIsometricMetrics
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    Prop :=
  ∃ Φ : Diffeomorph I I M M ∞, ∀ (x : M) (v w : TangentSpace I x),
    g₂.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g₁.inner x v w

theorem areIsometricMetrics_def
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    AreIsometricMetrics I M g₁ g₂ ↔
      ∃ Φ : Diffeomorph I I M M ∞, ∀ (x : M) (v w : TangentSpace I x),
        g₂.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g₁.inner x v w := Iff.rfl

theorem areIsometricMetrics_refl
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    AreIsometricMetrics I M g g :=
  ⟨Diffeomorph.refl I M ∞, fun x v w ↦ by rw [Diffeomorph.coe_refl, mfderiv_id]; rfl⟩

theorem areIsometricMetrics_symm
    {g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (h : AreIsometricMetrics I M g₁ g₂) : AreIsometricMetrics I M g₂ g₁ := by
  obtain ⟨Φ, hΦ⟩ := h
  refine ⟨Φ.symm, fun y v w ↦ ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x : M, Φ x = y := ⟨Φ.symm y, Φ.apply_symm_apply y⟩
  have h1 := hΦ x (mfderiv I I Φ.symm (Φ x) v) (mfderiv I I Φ.symm (Φ x) w)
  rw [Diffeomorph.mfderiv_apply_mfderiv_symm_apply Φ (by simp) x v,
    Diffeomorph.mfderiv_apply_mfderiv_symm_apply Φ (by simp) x w] at h1
  rw [Φ.symm_apply_apply]; exact h1.symm

theorem areIsometricMetrics_trans
    {g₁ g₂ g₃ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    (h₁₂ : AreIsometricMetrics I M g₁ g₂) (h₂₃ : AreIsometricMetrics I M g₂ g₃) :
    AreIsometricMetrics I M g₁ g₃ := by
  obtain ⟨Φ, hΦ⟩ := h₁₂; obtain ⟨Ψ, hΨ⟩ := h₂₃
  refine ⟨Φ.trans Ψ, fun x v w ↦ ?_⟩
  have hv := mfderiv_comp_apply x (Ψ.mdifferentiable (by simp) (Φ x))
    (Φ.mdifferentiable (by simp) x) v
  have hw := mfderiv_comp_apply x (Ψ.mdifferentiable (by simp) (Φ x))
    (Φ.mdifferentiable (by simp) x) w
  rw [Diffeomorph.coe_trans, hv, hw]
  exact (hΨ (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w)).trans (hΦ x v w)

end IsometryAndEntropy

section LoopEntropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Infimal $g$-length of $C^1$ loops based at `x₀` representing a homotopy class
`α : FundamentalGroup M x₀`, matching $d_{\tilde g}(\tilde x_0, \alpha \cdot \tilde x_0)$ in the
universal cover. -/
def loopClassLength
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} (α : FundamentalGroup M x₀) : ℝ≥0∞ :=
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  ⨅ (γ : Path x₀ x₀) (_ : FundamentalGroup.fromPath ⟦γ⟧ = α)
    (f : ℝ → M) (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = γ.extend t)
    (_ : CMDiff[Set.Icc 0 1] 1 f), Manifold.pathELength I f 0 1

theorem loopClassLength_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {x₀ : M} (α : FundamentalGroup M x₀) :
    loopClassLength I g α =
      (let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      ⨅ (γ : Path x₀ x₀) (_ : FundamentalGroup.fromPath ⟦γ⟧ = α)
        (f : ℝ → M) (_ : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t = γ.extend t)
        (_ : CMDiff[Set.Icc 0 1] 1 f), Manifold.pathELength I f 0 1) := rfl

/-- **Volume entropy** $E_{\mathrm{vol}}(g)$ of a Riemannian manifold `(M, g)` at basepoint `x₀`,
defined as the exponential growth rate
$\limsup_{L \to \infty} \frac{\ln \#\{\alpha \in \pi_1(M, x_0) \mid \ell_g(\alpha) \le L\}}{L}$.
-/
def volumeEntropy
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (x₀ : M) : EReal :=
  Filter.limsup
    (fun L : ℝ ↦ if L ≤ 0 then 0 else match Set.encard {α : FundamentalGroup M x₀ |
        loopClassLength I g α ≤ ENNReal.ofReal L} with
      | ⊤ => ⊤ | (n : ℕ) => ((Real.log (n : ℝ) / L : ℝ) : EReal)) Filter.atTop

theorem volumeEntropy_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x₀ : M) :
    volumeEntropy I g x₀ = Filter.limsup
      (fun L : ℝ ↦ if L ≤ 0 then 0 else match Set.encard {α : FundamentalGroup M x₀ |
          loopClassLength I g α ≤ ENNReal.ofReal L} with
        | ⊤ => ⊤ | (n : ℕ) => ((Real.log (n : ℝ) / L : ℝ) : EReal)) Filter.atTop := rfl

end LoopEntropy

section TwoPlaneJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ F H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Pointwise pullback $2$-plane area Jacobian $|\wedge^2 T^{-1}|_g(x, P)$ at `(x, P)` (`x : N`,
`P ≤ T_x N`), summing the `h₀`-orthonormal two-plane area Jacobian of `g` pulled back along
`(dT_p)⁻¹` over all preimages `p ∈ T⁻¹' {x}` where `dT_p` is bijective. -/
def twoPlanePullbackJacobian
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun p : M ↦ TangentSpace I p))
    (h₀ : Bundle.ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (T : M → N) (x : N) (P : Submodule ℝ (TangentSpace J x)) : ℝ :=
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨h₀.toRiemannianMetric⟩
  ∑ᶠ p ∈ T ⁻¹' {x}, @dite ℝ (T p = x) (Classical.propDecidable _)
    (fun hp ↦ @dite ℝ (Function.Bijective (mfderiv I J T p)) (Classical.propDecidable _)
      (fun hinv ↦
        let L : TangentSpace J (T p) →ₗ[ℝ] TangentSpace I p :=
          (LinearEquiv.ofBijective
            (mfderiv I J T p : TangentSpace I p →ₗ[ℝ] TangentSpace J (T p))
            hinv).symm.toLinearMap
        let gPull : TangentSpace J (T p) →ₗ[ℝ] TangentSpace J (T p) →ₗ[ℝ] ℝ :=
          { toFun := fun u ↦
              { toFun := fun v ↦ g.inner p (L u) (L v)
                map_add' := fun _ _ ↦ by simp
                map_smul' := fun _ _ ↦ by simp }
            map_add' := fun _ _ ↦ by ext v; simp
            map_smul' := fun _ _ ↦ by ext v; simp }
        TauCeti.subspaceBilinTwoPlaneJacobian gPull (hp ▸ P))
      (fun _ ↦ 0))
    (fun _ ↦ 0)

theorem twoPlanePullbackJacobian_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun p : M ↦ TangentSpace I p))
    (h₀ : Bundle.ContMDiffRiemannianMetric J ∞ F (fun y : N ↦ TangentSpace J y))
    (T : M → N) (x : N) (P : Submodule ℝ (TangentSpace J x)) :
    twoPlanePullbackJacobian I J g h₀ T x P =
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨h₀.toRiemannianMetric⟩;
      ∑ᶠ p ∈ T ⁻¹' {x}, @dite ℝ (T p = x) (Classical.propDecidable _)
        (fun hp ↦ @dite ℝ (Function.Bijective (mfderiv I J T p)) (Classical.propDecidable _)
          (fun hinv ↦
            let L : TangentSpace J (T p) →ₗ[ℝ] TangentSpace I p :=
              (LinearEquiv.ofBijective
                (mfderiv I J T p : TangentSpace I p →ₗ[ℝ] TangentSpace J (T p))
                hinv).symm.toLinearMap
            let gPull : TangentSpace J (T p) →ₗ[ℝ] TangentSpace J (T p) →ₗ[ℝ] ℝ :=
              { toFun := fun u ↦
                  { toFun := fun v ↦ g.inner p (L u) (L v)
                    map_add' := fun _ _ ↦ by simp
                    map_smul' := fun _ _ ↦ by simp }
                map_add' := fun _ _ ↦ by ext v; simp
                map_smul' := fun _ _ ↦ by ext v; simp }
            TauCeti.subspaceBilinTwoPlaneJacobian gPull (hp ▸ P))
          (fun _ ↦ 0))
        (fun _ ↦ 0)) := rfl

end TwoPlaneJacobian

/-- For the identity map on a hyperbolic manifold `(M, h)` and any two-dimensional tangent plane
`P ≤ T_x M`, the pullback two-plane Jacobian
`twoPlanePullbackJacobian I I h.metric h.metric id x P` equals `1`. -/
theorem twoPlanePullbackJacobian_id_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [T3Space M] [PreconnectedSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (h : TauCeti.HyperbolicMetric (I := I) (M := M))
    (x : M) (P : Submodule ℝ (TangentSpace I x)) [FiniteDimensional ℝ P]
    (hP : Module.finrank ℝ P = 2) :
    twoPlanePullbackJacobian I I h.metric h.metric id x P = 1 := by
  classical
  rw [twoPlanePullbackJacobian_def, Set.preimage_id, finsum_mem_singleton]
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨h.metric.toRiemannianMetric⟩
  have hbij : Function.Bijective (mfderiv I I id x) := by
    rw [mfderiv_id]; exact Function.bijective_id
  let hid : id x = x := rfl
  rw [dite_eq_left hid, dite_eq_left hbij]
  let b : OrthonormalBasis (Fin 2) ℝ P := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  rw [TauCeti.subspaceBilinTwoPlaneJacobian_eq_of_orthonormalBasis
      (fun u v ↦ h.metric.symm x _ _) b,
    TauCeti.bilinTwoPlaneJacobian_def, TauCeti.bilinGramDet2_def]
  have hid_symm : ∀ u : TangentSpace I x,
      (LinearEquiv.ofBijective
        (mfderiv I I id x : TangentSpace I x →ₗ[ℝ] TangentSpace I (id x)) hbij).symm u =
      u := by
    intro u; rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
    change u = (mfderiv I I id x) u; rw [mfderiv_id]; rfl
  have hii (i : Fin 2) :
      h.metric.inner x (b i : TangentSpace I x) (b i : TangentSpace I x) = 1 := by
    change inner ℝ (b i : TangentSpace I x) (b i : TangentSpace I x) = 1
    rw [real_inner_self_eq_norm_sq, show ‖(b i : TangentSpace I x)‖ = 1 by
      simpa only [Submodule.norm_coe] using b.orthonormal.1 i, one_pow]
  have h01 : h.metric.inner x (b 0 : TangentSpace I x) (b 1 : TangentSpace I x) = 0 := by
    change inner ℝ (b 0 : TangentSpace I x) (b 1 : TangentSpace I x) = 0
    have hne : (0 : Fin 2) ≠ 1 := by decide
    simpa only [Submodule.coe_inner] using b.orthonormal.2 hne
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap, hid_symm, hii 0,
    hii 1, h01]
  norm_num

end MetricHelpers

/-! ### 4. Canonical Open Conjectures -/

section OpenConjectures

/-! #### 4a. Agol--Storm--Thurston Volume-Entropy Conjecture -/

section AgolStormThurston

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Agol--Storm--Thurston volume-entropy conjecture**: on a closed connected hyperbolic
$3$-manifold $(M, g_0)$, every smooth Riemannian metric $g$ with scalar curvature $R(g) \ge -6$
satisfies $E_{\mathrm{vol}}(g) \le E_{\mathrm{vol}}(g_0)$. -/
def AgolStormThurstonConjecture [ConnectedSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) (x₀ : M) : Prop :=
  ∀ [CompactSpace M] [BoundarylessManifold I M],
    Module.finrank ℝ E = 3 →
      ∀ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
        (∀ x : M, -6 ≤ g.scalarCurvature x) →
        volumeEntropy I g x₀ ≤ volumeEntropy I g₀.metric x₀

theorem agolStormThurstonConjecture_def [ConnectedSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) (x₀ : M) :
    AgolStormThurstonConjecture g₀ x₀ ↔
      (∀ [CompactSpace M] [BoundarylessManifold I M],
        Module.finrank ℝ E = 3 →
          ∀ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
            (∀ x : M, -6 ≤ g.scalarCurvature x) →
            volumeEntropy I g x₀ ≤ volumeEntropy I g₀.metric x₀) := Iff.rfl

/-- Under standard Lean axioms, conditional consequence of `AgolStormThurstonConjecture`. -/
theorem volumeEntropy_le_of_agolStormThurstonConjecture [CompactSpace M]
    [BoundarylessManifold I M] [ConnectedSpace M]
    {g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)} {x₀ : M}
    (hconj : AgolStormThurstonConjecture g₀ x₀) (hdim : Module.finrank ℝ E = 3)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hscal : ∀ x : M, -6 ≤ g.scalarCurvature x) :
    volumeEntropy I g x₀ ≤ volumeEntropy I g₀.metric x₀ := hconj hdim g hscal

/-- Unconditional self-case of `AgolStormThurstonConjecture`: on a hyperbolic $3$-manifold
$(M, g_0)$, the scalar curvature of $g_0$ is identically $-6$ and
$E_{\mathrm{vol}}(g_0) \le E_{\mathrm{vol}}(g_0)$. -/
theorem volumeEntropy_self_le [ConnectedSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) (x₀ : M)
    (hdim : Module.finrank ℝ E = 3) :
    (∀ x : M, -6 ≤ g₀.metric.scalarCurvature x) ∧
      volumeEntropy I g₀.metric x₀ ≤ volumeEntropy I g₀.metric x₀ := by
  refine ⟨fun x ↦ ?_, le_rfl⟩
  rw [g₀.scalarCurvature_metric, hdim]; norm_num

end AgolStormThurston

/-! #### 4b. Calegari--Marques--Neves Minimal Surface Entropy Conjecture -/

section CalegariMarquesNeves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Predicate characterizing an essential $(1 + \varepsilon)$-quasicircle surface system `(S, area,
genus)` on a closed connected hyperbolic manifold `(M, g₀)`. -/
def IsEssentialQuasicircleFamily [ConnectedSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) {C : Type*} (S : ℝ → Set C)
    (area : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → C → ℝ)
    (genus : C → ℕ) : Prop :=
  (∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂) ∧
  (∀ c : C, 2 ≤ genus c) ∧ (∀ g c, 0 ≤ area g c) ∧
  (∀ g₁ g₂, AreIsometricMetrics I M g₁ g₂ →
    minimalSurfaceEntropy S (area g₁) = minimalSurfaceEntropy S (area g₂)) ∧
  (∀ g (c : ℝ) (hc : 0 < c) γ,
    area (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) γ = c * area g γ) ∧
  (∀ p : ℕ → C, (∀ m : ℕ, p m ∈ S (1 / ((m : ℝ) + 1))) →
    Filter.Tendsto
      (fun m ↦ area g₀.metric (p m) / (4 * Real.pi * ((genus (p m) : ℝ) - 1)))
      Filter.atTop (nhds 1)) ∧
  minimalSurfaceEntropy S (area g₀.metric) = 2

theorem isEssentialQuasicircleFamily_def [ConnectedSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M))
    {C : Type*} (S : ℝ → Set C)
    (area : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → C → ℝ)
    (genus : C → ℕ) :
    IsEssentialQuasicircleFamily g₀ S area genus ↔
      ((∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂) ∧
      (∀ c : C, 2 ≤ genus c) ∧ (∀ g c, 0 ≤ area g c) ∧
      (∀ g₁ g₂, AreIsometricMetrics I M g₁ g₂ →
        minimalSurfaceEntropy S (area g₁) = minimalSurfaceEntropy S (area g₂)) ∧
      (∀ g (c : ℝ) (hc : 0 < c) γ,
        area (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) γ = c * area g γ) ∧
      (∀ p : ℕ → C, (∀ m : ℕ, p m ∈ S (1 / ((m : ℝ) + 1))) →
        Filter.Tendsto
          (fun m ↦ area g₀.metric (p m) / (4 * Real.pi * ((genus (p m) : ℝ) - 1)))
          Filter.atTop (nhds 1)) ∧
      minimalSurfaceEntropy S (area g₀.metric) = 2) := Iff.rfl

/-- Bundled essential $(1 + \varepsilon)$-quasicircle surface system `(S, area, genus)` on a
closed connected hyperbolic manifold `(M, g₀)` (modeled as a `Subtype` over
`IsEssentialQuasicircleFamily` to avoid `Prop`-valued structure fields). -/
def EssentialQuasicircleSurfaceSystem [ConnectedSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) (C : Type*) : Type _ :=
  { x : (ℝ → Set C) ×
      (Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → C → ℝ) ×
      (C → ℕ) // IsEssentialQuasicircleFamily g₀ x.1 x.2.1 x.2.2 }

namespace EssentialQuasicircleSurfaceSystem

section Projections

variable [ConnectedSpace M]
  {g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)} {C : Type*}

/-- Construct an `EssentialQuasicircleSurfaceSystem` from `(S, area, genus)` and proofs of the
quasicircle surface axioms. -/
def mk (S : ℝ → Set C)
    (area : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → C → ℝ)
    (genus : C → ℕ)
    (mono_eps : ∀ ⦃ε₁ ε₂ : ℝ⦄, 0 < ε₁ → ε₁ ≤ ε₂ → S ε₁ ⊆ S ε₂)
    (two_le_genus : ∀ c : C, 2 ≤ genus c) (area_nonneg : ∀ g c, 0 ≤ area g c)
    (isometry_invariant : ∀ g₁ g₂, AreIsometricMetrics I M g₁ g₂ →
      minimalSurfaceEntropy S (area g₁) = minimalSurfaceEntropy S (area g₂))
    (conformal_rescale : ∀ g (c : ℝ) (hc : 0 < c) γ,
      area (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) γ = c * area g γ)
    (seppi_asymptotic : ∀ p : ℕ → C, (∀ m : ℕ, p m ∈ S (1 / ((m : ℝ) + 1))) →
      Filter.Tendsto
        (fun m ↦ area g₀.metric (p m) / (4 * Real.pi * ((genus (p m) : ℝ) - 1)))
        Filter.atTop (nhds 1))
    (entropy_hyperbolic_eq_two : minimalSurfaceEntropy S (area g₀.metric) = 2) :
    EssentialQuasicircleSurfaceSystem g₀ C :=
  ⟨⟨S, area, genus⟩, mono_eps, two_le_genus, area_nonneg, isometry_invariant,
    conformal_rescale, seppi_asymptotic, entropy_hyperbolic_eq_two⟩

/-- The $(1 + \varepsilon)$-quasicircle surface subclasses $S_\varepsilon$. -/
def S (sys : EssentialQuasicircleSurfaceSystem g₀ C) : ℝ → Set C := sys.1.1

/-- The minimal-area functional on `C` with respect to a smooth Riemannian metric `g`. -/
def area (sys : EssentialQuasicircleSurfaceSystem g₀ C) :
    Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → C → ℝ :=
  sys.1.2.1

/-- The topological genus of a surface class in `C`. -/
def genus (sys : EssentialQuasicircleSurfaceSystem g₀ C) : C → ℕ := sys.1.2.2

section MkSimp
variable (S : ℝ → Set C)
  (area : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → C → ℝ)
  (genus : C → ℕ) (h : IsEssentialQuasicircleFamily g₀ S area genus)
@[simp] theorem S_mk : (mk S area genus h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  h.2.2.2.2.2.1 h.2.2.2.2.2.2).S = S := rfl
@[simp] theorem area_mk : (mk S area genus h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  h.2.2.2.2.2.1 h.2.2.2.2.2.2).area = area := rfl
@[simp] theorem genus_mk : (mk S area genus h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
  h.2.2.2.2.2.1 h.2.2.2.2.2.2).genus = genus := rfl
end MkSimp

@[ext]
theorem ext {sys₁ sys₂ : EssentialQuasicircleSurfaceSystem g₀ C}
    (hS : sys₁.S = sys₂.S) (harea : sys₁.area = sys₂.area)
    (hgenus : sys₁.genus = sys₂.genus) : sys₁ = sys₂ := by
  apply Subtype.ext; ext <;> simp_all only [S, area, genus]

theorem mono_eps (sys : EssentialQuasicircleSurfaceSystem g₀ C) ⦃ε₁ ε₂ : ℝ⦄
    (h₁ : 0 < ε₁) (h₂ : ε₁ ≤ ε₂) : sys.S ε₁ ⊆ sys.S ε₂ := sys.2.1 h₁ h₂
theorem two_le_genus (sys : EssentialQuasicircleSurfaceSystem g₀ C) (c : C) :
    2 ≤ sys.genus c := sys.2.2.1 c
theorem area_nonneg (sys : EssentialQuasicircleSurfaceSystem g₀ C)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (c : C) :
    0 ≤ sys.area g c := sys.2.2.2.1 g c
theorem isometry_invariant (sys : EssentialQuasicircleSurfaceSystem g₀ C)
    (g₁ g₂ : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h : AreIsometricMetrics I M g₁ g₂) :
    minimalSurfaceEntropy sys.S (sys.area g₁) = minimalSurfaceEntropy sys.S (sys.area g₂) :=
  sys.2.2.2.2.1 g₁ g₂ h
theorem conformal_rescale (sys : EssentialQuasicircleSurfaceSystem g₀ C)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (c : ℝ) (hc : 0 < c) (γ : C) :
    sys.area (g.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)) γ = c * sys.area g γ :=
  sys.2.2.2.2.2.1 g c hc γ
theorem seppi_asymptotic (sys : EssentialQuasicircleSurfaceSystem g₀ C)
    (p : ℕ → C) (hp : ∀ m : ℕ, p m ∈ sys.S (1 / ((m : ℝ) + 1))) :
    Filter.Tendsto
      (fun m ↦ sys.area g₀.metric (p m) / (4 * Real.pi * ((sys.genus (p m) : ℝ) - 1)))
      Filter.atTop (nhds 1) := sys.2.2.2.2.2.2.1 p hp
theorem entropy_hyperbolic_eq_two (sys : EssentialQuasicircleSurfaceSystem g₀ C) :
    minimalSurfaceEntropy sys.S (sys.area g₀.metric) = 2 := sys.2.2.2.2.2.2.2
end Projections
end EssentialQuasicircleSurfaceSystem

/-- **Calegari--Marques--Neves minimal surface entropy conjecture**: on a closed connected
hyperbolic $3$-manifold $(M, g_0)$ equipped with an essential $(1 + \varepsilon)$-quasicircle
surface system `sys`, every smooth Riemannian metric $g$ satisfies
$\mathrm{vol}_g(M)^{2/3} E(g) \ge 2\,\mathrm{vol}_{g_0}(M)^{2/3}$, with equality if and only if
$g$ is homothetic to $g_0$ (isometric to a constant positive rescaling $c\,g_0$). -/
def CalegariMarquesNevesConjecture [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) {C : Type*}
    (sys : EssentialQuasicircleSurfaceSystem g₀ C) : Prop :=
  ∀ [BoundarylessManifold I M], Module.finrank ℝ E = 3 →
    ∀ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
      (2 : EReal) * ((metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) : ℝ) : EReal) ≤
        ((metricTotalVolume I M g ^ ((2 : ℝ) / 3) : ℝ) : EReal) *
          minimalSurfaceEntropy sys.S (sys.area g) ∧
      (((metricTotalVolume I M g ^ ((2 : ℝ) / 3) : ℝ) : EReal) *
          minimalSurfaceEntropy sys.S (sys.area g) =
        (2 : EReal) * ((metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) : ℝ) : EReal) ↔
        ∃ (c : ℝ) (hc : 0 < c), AreIsometricMetrics I M g
          (g₀.metric.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)))

theorem calegariMarquesNevesConjecture_def [CompactSpace M]
    [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) {C : Type*}
    (sys : EssentialQuasicircleSurfaceSystem g₀ C) :
    CalegariMarquesNevesConjecture g₀ sys ↔
      (∀ [BoundarylessManifold I M], Module.finrank ℝ E = 3 →
        ∀ g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x),
          (2 : EReal) * ((metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) : ℝ) : EReal) ≤
            ((metricTotalVolume I M g ^ ((2 : ℝ) / 3) : ℝ) : EReal) *
              minimalSurfaceEntropy sys.S (sys.area g) ∧
          (((metricTotalVolume I M g ^ ((2 : ℝ) / 3) : ℝ) : EReal) *
              minimalSurfaceEntropy sys.S (sys.area g) =
            (2 : EReal) * ((metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) : ℝ) : EReal) ↔
            ∃ (c : ℝ) (hc : 0 < c), AreIsometricMetrics I M g
              (g₀.metric.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)))) := Iff.rfl

/-- Under standard Lean axioms, conditional consequence of `CalegariMarquesNevesConjecture`. -/
theorem volume_twoThirds_mul_minimalSurfaceEntropy_ge_of_calegariMarquesNevesConjecture
    [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M] {g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)} {C : Type*}
    {sys : EssentialQuasicircleSurfaceSystem g₀ C}
    (hconj : CalegariMarquesNevesConjecture g₀ sys) (hdim : Module.finrank ℝ E = 3)
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
    (2 : EReal) * ((metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) : ℝ) : EReal) ≤
      ((metricTotalVolume I M g ^ ((2 : ℝ) / 3) : ℝ) : EReal) *
        minimalSurfaceEntropy sys.S (sys.area g) := (hconj hdim g).1

/-- Unconditional homothety equality witness for `CalegariMarquesNevesConjecture`: in dimension `3`,
for any `c > 0`, the constant rescaling `g := c • g₀.metric` satisfies
`vol_g(M)^(2/3) * E(g) = 2 * vol_{g₀}(M)^(2/3)`. -/
theorem volume_twoThirds_mul_minimalSurfaceEntropy_rescale_eq
    [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    (hdim : Module.finrank ℝ E = 3)
    (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) {C : Type*}
    (sys : EssentialQuasicircleSurfaceSystem g₀ C) {c : ℝ} (hc : 0 < c) :
    let g := g₀.metric.rescale (fun _ ↦ c) contMDiff_const (fun _ ↦ hc)
    ((metricTotalVolume I M g ^ ((2 : ℝ) / 3) : ℝ) : EReal) *
        minimalSurfaceEntropy sys.S (sys.area g) =
      (2 : EReal) * ((metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) : ℝ) : EReal) := by
  intro g
  have hEnt : minimalSurfaceEntropy sys.S (sys.area g) = ((c⁻¹ * 2 : ℝ) : EReal) := by
    have harea : sys.area g = fun γ ↦ c * sys.area g₀.metric γ :=
      funext fun γ ↦ sys.conformal_rescale g₀.metric c hc γ
    rw [harea, minimalSurfaceEntropy_const_mul sys.S (sys.area g₀.metric) hc,
      sys.entropy_hyperbolic_eq_two, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul]
  have hVol_eq (g' : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) :
      metricTotalVolume I M g' = TauCeti.riemannianTotalVolume I (TauCeti.WithMetric g') := by
    let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g'.toRiemannianMetric⟩
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    rw [metricTotalVolume_def, TauCeti.riemannianTotalVolume_def, TauCeti.riemannianTotalVolume_def]
    have h := TauCeti.WithMetric.integral_comp_ofWithMetric g' (fun _ : M ↦ (1 : ℝ))
    simp only [integral_const, smul_eq_mul, mul_one] at h; exact h.symm
  have hVol : metricTotalVolume I M g = c ^ ((3 : ℝ) / 2) * metricTotalVolume I M g₀.metric := by
    rw [hVol_eq g, hVol_eq g₀.metric, TauCeti.WithMetric.riemannianTotalVolume_rescale,
      integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def, hdim, mul_comm]; norm_num
  have hVol_pow : metricTotalVolume I M g ^ ((2 : ℝ) / 3) =
      c * metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) := by
    rw [hVol, Real.mul_rpow (by positivity) (metricTotalVolume_nonneg I M g₀.metric),
      ← Real.rpow_mul hc.le]; norm_num
  rw [hVol_pow, hEnt, ← EReal.coe_mul]
  have hmul : c * metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) * (c⁻¹ * 2) =
      2 * metricTotalVolume I M g₀.metric ^ ((2 : ℝ) / 3) := by field_simp [hc.ne']
  rw [hmul, EReal.coe_mul]; rfl

/-- Degenerate empty-set family `S := fun _ ↦ ∅` cannot satisfy `IsEssentialQuasicircleFamily`,
since its minimal surface entropy is `0 ≠ 2`. -/
theorem not_isEssentialQuasicircleFamily_empty
    [ConnectedSpace M] (g₀ : TauCeti.HyperbolicMetric (I := I) (M := M)) {C : Type*}
    (area : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x) → C → ℝ)
    (genus : C → ℕ) :
    ¬ IsEssentialQuasicircleFamily g₀ (Function.const ℝ (∅ : Set C)) area genus := by
  intro hfam; have h2 := hfam.2.2.2.2.2.2
  have h0 : minimalSurfaceEntropy (Function.const ℝ (∅ : Set C)) (area g₀.metric) = 0 := by
    have hrat (L : ℝ) : entropyRatio (∅ : Set C) (area g₀.metric) L = 0 := by
      rw [entropyRatio_def]; split_ifs
      · rfl
      · rw [show surfaceCountE (∅ : Set C) (area g₀.metric) L = ((0 : ℕ) : ℕ∞) by
          rw [surfaceCountE_def]; simp]; simp
    have heps : epsilonEntropy (∅ : Set C) (area g₀.metric) = 0 := by
      rw [epsilonEntropy_def, show entropyRatio (∅ : Set C) (area g₀.metric) = fun _ ↦ 0 from
        funext hrat]
      exact tendsto_const_nhds.limsup_eq
    rw [minimalSurfaceEntropy_def]; simp only [Function.const_apply, heps, iInf_const]
  rw [h0] at h2; norm_num at h2
end CalegariMarquesNeves

/-! #### 4c. Gromov's Average Area Ratio Conjecture -/
section GrassmannianMeasure
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [T3Space N] [CompactSpace N] [PreconnectedSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]

/-- Normalized $O(3)$-invariant probability measure `μ` on the $2$-plane Grassmannian bundle
$Gr_2(N) \to N$ of a closed hyperbolic manifold `(N, h₀)`: `μ` is a probability measure
supported on $2$-dimensional planes whose base marginal is the normalized Riemannian volume of
`(N, h₀)` and which is invariant under every measurable fibrewise linear-isometry family. -/
def IsNormalizedGrassmannianMeasure (h₀ : TauCeti.HyperbolicMetric (I := J) (M := N))
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    (μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))) : Prop :=
  IsProbabilityMeasure μ ∧
  (∀ᵐ τ ∂μ, Module.finrank ℝ τ.2 = 2) ∧
  (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
      ⟨h₀.metric.toRiemannianMetric⟩
   let _ : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
     IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
       (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
   Measure.map Sigma.fst μ =
     (TauCeti.riemannianVolume J N Set.univ)⁻¹ • TauCeti.riemannianVolume J N) ∧
  (∀ L : (x : N) →
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) :=
         ⟨h₀.metric.toRiemannianMetric⟩
       TangentSpace J x ≃ₗᵢ[ℝ] TangentSpace J x),
    let φ : ((x : N) × Submodule ℝ (TangentSpace J x)) →
        ((x : N) × Submodule ℝ (TangentSpace J x)) :=
      fun τ ↦ ⟨τ.1, Submodule.map (L τ.1).toLinearMap τ.2⟩
    Measurable φ → Measure.map φ μ = μ)

theorem isNormalizedGrassmannianMeasure_def
    (h₀ : TauCeti.HyperbolicMetric (I := J) (M := N))
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    (μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))) :
    IsNormalizedGrassmannianMeasure h₀ μ ↔
      (IsProbabilityMeasure μ ∧ (∀ᵐ τ ∂μ, Module.finrank ℝ τ.2 = 2) ∧
      (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨h₀.metric.toRiemannianMetric⟩
       let _ : IsContinuousRiemannianBundle F (fun y : N ↦ TangentSpace J y) :=
         IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
           (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y)
       Measure.map Sigma.fst μ =
         (TauCeti.riemannianVolume J N Set.univ)⁻¹ • TauCeti.riemannianVolume J N) ∧
      (∀ L : (x : N) →
          (let _ : RiemannianBundle (fun y : N ↦ TangentSpace J y) := ⟨h₀.metric.toRiemannianMetric⟩
           TangentSpace J x ≃ₗᵢ[ℝ] TangentSpace J x),
        let φ : ((x : N) × Submodule ℝ (TangentSpace J x)) →
            ((x : N) × Submodule ℝ (TangentSpace J x)) :=
          fun τ ↦ ⟨τ.1, Submodule.map (L τ.1).toLinearMap τ.2⟩
        Measurable φ → Measure.map φ μ = μ)) := Iff.rfl

theorem IsNormalizedGrassmannianMeasure.isProbabilityMeasure
    {h₀ : TauCeti.HyperbolicMetric (I := J) (M := N)}
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    {μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))}
    (hμ : IsNormalizedGrassmannianMeasure h₀ μ) : IsProbabilityMeasure μ := hμ.1

theorem IsNormalizedGrassmannianMeasure.ae_finrank_eq_two
    {h₀ : TauCeti.HyperbolicMetric (I := J) (M := N)}
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    {μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))}
    (hμ : IsNormalizedGrassmannianMeasure h₀ μ) : ∀ᵐ τ ∂μ, Module.finrank ℝ τ.2 = 2 := hμ.2.1

/-- Negative witness: the zero measure cannot be a normalized Grassmannian measure. -/
theorem not_isNormalizedGrassmannianMeasure_zero (h₀ : TauCeti.HyperbolicMetric (I := J) (M := N))
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))] :
    ¬ IsNormalizedGrassmannianMeasure h₀ (0 : Measure ((x : N) × Submodule ℝ (TangentSpace J x))) :=
  fun h ↦ by have h1 := h.isProbabilityMeasure.measure_univ; simp at h1

/-- Unconditional diagonal theorem for `GromovAverageAreaRatioConjecture`: for `T = id`
and `g = h₀.metric`, the extended average area ratio equals `1` and `1 ≤ 1` holds. -/
theorem eaverageAreaRatio_twoPlanePullbackJacobian_id_self
    (h₀ : TauCeti.HyperbolicMetric (I := J) (M := N)) (o : Manifold.Orientation J N (Fin 3)) (y : N)
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    {μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))}
    (hμ : IsNormalizedGrassmannianMeasure h₀ μ) :
    TauCeti.eaverageAreaRatio μ (fun ⟨x, P⟩ ↦
        ENNReal.ofReal (twoPlanePullbackJacobian J J h₀.metric h₀.metric id x P)) = 1 ∧
      ((Int.natAbs (TauCeti.degreeAtRegularValue o o id y) : ℕ) : ℝ≥0∞) = 1 ∧
      ((Int.natAbs (TauCeti.degreeAtRegularValue o o id y) : ℕ) : ℝ≥0∞) ≤
        TauCeti.eaverageAreaRatio μ (fun ⟨x, P⟩ ↦
          ENNReal.ofReal (twoPlanePullbackJacobian J J h₀.metric h₀.metric id x P)) := by
  have hae : (fun τ : (x : N) × Submodule ℝ (TangentSpace J x) ↦ ENNReal.ofReal
      (twoPlanePullbackJacobian J J h₀.metric h₀.metric id τ.1 τ.2)) =ᵐ[μ] (fun _ ↦ 1) := by
    filter_upwards [hμ.ae_finrank_eq_two] with τ hτ
    rw [twoPlanePullbackJacobian_id_self J h₀ τ.1 τ.2 hτ, ENNReal.ofReal_one]
  have havg : TauCeti.eaverageAreaRatio μ (fun ⟨x, P⟩ ↦
      ENNReal.ofReal (twoPlanePullbackJacobian J J h₀.metric h₀.metric id x P)) = 1 := by
    rw [TauCeti.eaverageAreaRatio_def, lintegral_congr_ae hae, ← TauCeti.eaverageAreaRatio_def]
    exact TauCeti.eaverageAreaRatio_one (by simp [hμ.isProbabilityMeasure.measure_univ])
      (by simp [hμ.isProbabilityMeasure.measure_univ])
  have hdeg : ((Int.natAbs (TauCeti.degreeAtRegularValue o o id y) : ℕ) : ℝ≥0∞) = 1 := by
    rw [TauCeti.degreeAtRegularValue_id]; simp
  exact ⟨havg, hdeg, by rw [havg, hdeg]⟩

end GrassmannianMeasure

section GromovConjecture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T3Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [T3Space N] [CompactSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]

/-- **Gromov's average area ratio conjecture**: for a smooth map $T : (M, g) \to (N, h_0)$
between closed connected oriented $3$-manifolds with $R(g) \ge -6$ and $(N, h_0)$ hyperbolic,
at any regular value $y \in N$ and for any normalized Grassmannian probability measure `μ` on
$Gr_2(N)$, the extended average area ratio satisfies
$\mathrm{Area}_T(g / h_0) \ge |\deg(T)|$. -/
def GromovAverageAreaRatioConjecture [ConnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h₀ : TauCeti.HyperbolicMetric (I := J) (M := N)) (T : M → N)
    (o : Manifold.Orientation I M (Fin 3)) (o' : Manifold.Orientation J N (Fin 3)) (y : N)
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    (μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))) : Prop :=
  ∀ [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M] [BoundarylessManifold J N],
    Module.finrank ℝ E = 3 → Module.finrank ℝ F = 3 → (∀ x : M, -6 ≤ g.scalarCurvature x) →
      ContMDiff I J ∞ T → TauCeti.IsRegularValue I J T y →
      IsNormalizedGrassmannianMeasure h₀ μ →
      ((Int.natAbs (TauCeti.degreeAtRegularValue o o' T y) : ℕ) : ℝ≥0∞) ≤
        TauCeti.eaverageAreaRatio μ
          (fun ⟨x, P⟩ ↦ ENNReal.ofReal (twoPlanePullbackJacobian I J g h₀.metric T x P))

theorem gromovAverageAreaRatioConjecture_def [ConnectedSpace N]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (h₀ : TauCeti.HyperbolicMetric (I := J) (M := N)) (T : M → N)
    (o : Manifold.Orientation I M (Fin 3)) (o' : Manifold.Orientation J N (Fin 3)) (y : N)
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    (μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))) :
    GromovAverageAreaRatioConjecture g h₀ T o o' y μ ↔
      (∀ [CompactSpace M] [BoundarylessManifold I M] [ConnectedSpace M]
          [BoundarylessManifold J N], Module.finrank ℝ E = 3 → Module.finrank ℝ F = 3 →
        (∀ x : M, -6 ≤ g.scalarCurvature x) → ContMDiff I J ∞ T →
        TauCeti.IsRegularValue I J T y → IsNormalizedGrassmannianMeasure h₀ μ →
        ((Int.natAbs (TauCeti.degreeAtRegularValue o o' T y) : ℕ) : ℝ≥0∞) ≤
          TauCeti.eaverageAreaRatio μ
            (fun ⟨x, P⟩ ↦ ENNReal.ofReal (twoPlanePullbackJacobian I J g h₀.metric T x P))) :=
  Iff.rfl

/-- Under standard Lean axioms, conditional consequence of `GromovAverageAreaRatioConjecture`. -/
theorem eaverageAreaRatio_ge_degree_of_gromovConjecture [CompactSpace M]
    [BoundarylessManifold I M] [ConnectedSpace M] [BoundarylessManifold J N] [ConnectedSpace N]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h₀ : TauCeti.HyperbolicMetric (I := J) (M := N)} {T : M → N}
    {o : Manifold.Orientation I M (Fin 3)} {o' : Manifold.Orientation J N (Fin 3)} {y : N}
    [MeasurableSpace ((x : N) × Submodule ℝ (TangentSpace J x))]
    {μ : Measure ((x : N) × Submodule ℝ (TangentSpace J x))}
    (hconj : GromovAverageAreaRatioConjecture g h₀ T o o' y μ)
    (hE : Module.finrank ℝ E = 3) (hF : Module.finrank ℝ F = 3)
    (hscal : ∀ x : M, -6 ≤ g.scalarCurvature x) (hT : ContMDiff I J ∞ T)
    (hreg : TauCeti.IsRegularValue I J T y) (hμ : IsNormalizedGrassmannianMeasure h₀ μ) :
    ((Int.natAbs (TauCeti.degreeAtRegularValue o o' T y) : ℕ) : ℝ≥0∞) ≤
      TauCeti.eaverageAreaRatio μ (fun ⟨x, P⟩ ↦
        ENNReal.ofReal (twoPlanePullbackJacobian I J g h₀.metric T x P)) :=
  hconj hE hF hscal hT hreg hμ
end GromovConjecture
end OpenConjectures

/-! ### 5. Concrete Nontrivial Counting Witness -/

section Witnesses

/-- Concrete counting family with `(k + 1) ^ (2 * (k + 1))` surfaces at area level `4πk`. -/
abbrev WitnessSurface : Type := (k : ℕ) × Fin ((k + 1) ^ (2 * (k + 1)))

/-- Area functional on `WitnessSurface`, assigning `4πk` to elements of level `k`. -/
def witnessSurfaceArea (c : WitnessSurface) : ℝ := 4 * Real.pi * (c.1 : ℝ)

instance : Nontrivial WitnessSurface :=
  ⟨⟨⟨0, ⟨0, by norm_num⟩⟩, ⟨1, ⟨0, by norm_num⟩⟩, by decide⟩⟩

private theorem witnessSurfaceCountE_eq (L : ℝ) (hL : 2 ≤ L) :
    surfaceCountE (Set.univ : Set WitnessSurface) witnessSurfaceArea L =
      ((∑ k ∈ Finset.range (Nat.floor (L - 1) + 1), (k + 1) ^ (2 * (k + 1)) : ℕ) : ℕ∞) := by
  let K : ℕ := Nat.floor (L - 1)
  have hmem (c : WitnessSurface) : c ∈ {c : WitnessSurface |
      c ∈ (Set.univ : Set WitnessSurface) ∧ witnessSurfaceArea c ≤ 4 * Real.pi * (L - 1)} ↔
      c.1 < K + 1 := by
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, witnessSurfaceArea]
    rw [mul_le_mul_iff_right₀ (mul_pos (by norm_num) Real.pi_pos), Nat.lt_succ_iff,
      Nat.le_floor_iff (by linarith)]
  rw [surfaceCountE_def, show {c : WitnessSurface | c ∈ (Set.univ : Set WitnessSurface) ∧
      witnessSurfaceArea c ≤ 4 * Real.pi * (L - 1)} = {c : WitnessSurface | c.1 < K + 1} from
    Set.ext hmem]
  let e : {c : WitnessSurface // c.1 < K + 1} ≃
      (k : Fin (K + 1)) × Fin ((k.1 + 1) ^ (2 * (k.1 + 1))) :=
    ⟨fun ⟨⟨k, i⟩, hk⟩ ↦ ⟨⟨k, hk⟩, i⟩, fun ⟨⟨k, hk⟩, i⟩ ↦ ⟨⟨k, i⟩, hk⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  let _ : Fintype {c : WitnessSurface // c.1 < K + 1} := Fintype.ofEquiv _ e.symm
  have hcard : Nat.card {c : WitnessSurface // c.1 < K + 1} =
      ∑ k ∈ Finset.range (K + 1), (k + 1) ^ (2 * (k + 1)) := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ (k + 1) ^ (2 * (k + 1))) (K + 1)
  have hset : Subtype.val '' (Set.univ : Set {c : WitnessSurface // c.1 < K + 1}) =
      {c : WitnessSurface | c.1 < K + 1} := by ext c; simp
  rw [← hset, Subtype.val_injective.encard_image _, Set.encard_univ,
    ENat.card_eq_coe_natCard, hcard]

private lemma floor_add_one_div_tendsto : Filter.Tendsto
    (fun L : ℝ ↦ ((Nat.floor (L - 1) + 1 : ℕ) : ℝ) / L) Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun L : ℝ ↦ (1 : ℝ) / L) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Filter.Tendsto (fun L : ℝ ↦ (L - 1) / L) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun L : ℝ ↦ (1 : ℝ) - 1 / L) Filter.atTop (nhds 1) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      rwa [sub_zero] at hsub
    refine h0.congr' ?_; filter_upwards [Filter.eventually_gt_atTop 0] with L hL
    rw [sub_div, div_self hL.ne']
  have hhi : Filter.Tendsto (fun L : ℝ ↦ L / L) Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [Filter.eventually_gt_atTop 0] with L hL
                                  exact (div_self hL.ne').symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    refine div_le_div_of_nonneg_right ?_ (zero_lt_one.trans_le hL).le
    have h1 := (Nat.lt_floor_add_one (L - 1)).le; push_cast at h1 ⊢; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    refine div_le_div_of_nonneg_right ?_ (zero_lt_one.trans_le hL).le
    have h1 := Nat.floor_le (by linarith : 0 ≤ L - 1); push_cast; linarith

private lemma log_floor_add_one_div_tendsto : Filter.Tendsto
    (fun L : ℝ ↦ Real.log ((Nat.floor (L - 1) + 1 : ℕ) : ℝ) / Real.log L)
    Filter.atTop (nhds 1) := by
  have hnum : Filter.Tendsto (fun L : ℝ ↦ Real.log (((Nat.floor (L - 1) + 1 : ℕ) : ℝ) / L))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp floor_add_one_div_tendsto
  have h0 : Filter.Tendsto (fun L : ℝ ↦
      (1 : ℝ) + Real.log (((Nat.floor (L - 1) + 1 : ℕ) : ℝ) / L) / Real.log L)
      Filter.atTop (nhds 1) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (hnum.div_atTop Real.tendsto_log_atTop)
  refine h0.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 2] with L hL
  have hK_pos : 0 < ((Nat.floor (L - 1) + 1 : ℕ) : ℝ) := by positivity
  rw [Real.log_div hK_pos.ne' (by linarith : (0 : ℝ) < L).ne', sub_div,
    div_self (Real.log_pos (by linarith : 1 < L)).ne']; ring

/-- Concrete nontrivial witness for `minimalSurfaceEntropy`: the counting family `WitnessSurface`
with `(k + 1) ^ (2 * (k + 1))` surfaces at area level `4πk` has exact minimal surface entropy
`2`. -/
theorem minimalSurfaceEntropy_witnessSurfaceArea_eq_two :
    minimalSurfaceEntropy (Function.const ℝ (Set.univ : Set WitnessSurface))
      witnessSurfaceArea = 2 := by
  have hlo : Filter.Tendsto (fun L : ℝ ↦ (2 * ((Nat.floor (L - 1) + 1 : ℕ) : ℝ) *
      Real.log ((Nat.floor (L - 1) + 1 : ℕ) : ℝ)) / (L * Real.log L)) Filter.atTop (nhds 2) := by
    have h1 := ((tendsto_const_nhds (x := (2 : ℝ))).mul floor_add_one_div_tendsto).mul
      log_floor_add_one_div_tendsto
    rw [mul_one, mul_one] at h1; exact h1.congr fun L ↦ by ring
  have hhi : Filter.Tendsto (fun L : ℝ ↦ ((2 * ((Nat.floor (L - 1) + 1 : ℕ) : ℝ) + 1) *
      Real.log ((Nat.floor (L - 1) + 1 : ℕ) : ℝ)) / (L * Real.log L)) Filter.atTop (nhds 2) := by
    have hdiv : Filter.Tendsto (fun L : ℝ ↦ (1 : ℝ) / L) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hcoef : Filter.Tendsto (fun L : ℝ ↦
        2 * (((Nat.floor (L - 1) + 1 : ℕ) : ℝ) / L) + 1 / L) Filter.atTop (nhds 2) := by
      have hadd := ((tendsto_const_nhds (x := (2 : ℝ))).mul floor_add_one_div_tendsto).add hdiv
      rwa [mul_one, add_zero] at hadd
    have h1 := hcoef.mul log_floor_add_one_div_tendsto
    rw [mul_one] at h1; refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    field_simp [(by linarith : (0 : ℝ) < L).ne', (Real.log_pos (by linarith : 1 < L)).ne']
  have hev_lo : ∀ᶠ L : ℝ in Filter.atTop, (((2 * ((Nat.floor (L - 1) + 1 : ℕ) : ℝ) *
      Real.log ((Nat.floor (L - 1) + 1 : ℕ) : ℝ)) / (L * Real.log L) : ℝ) : EReal) ≤
      entropyRatio (Set.univ : Set WitnessSurface) witnessSurfaceArea L := by
    filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    have hdenom : 0 < L * Real.log L := mul_pos (by linarith) (Real.log_pos (by linarith))
    rw [entropyRatio_def]
    simp only [not_le.mpr (by linarith : 1 < L), ↓reduceIte, witnessSurfaceCountE_eq L hL]
    refine EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right ?_ hdenom.le)
    let K : ℕ := Nat.floor (L - 1)
    have hsum_ge : (((K + 1) ^ (2 * (K + 1)) : ℕ) : ℝ) ≤
        ((∑ k ∈ Finset.range (K + 1), (k + 1) ^ (2 * (k + 1)) : ℕ) : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun k ↦ (k + 1) ^ (2 * (k + 1)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self K))
    refine le_trans ?_ (Real.log_le_log (by positivity) hsum_ge)
    rw [Nat.cast_pow, Real.log_pow]; push_cast; simp only [K, mul_assoc]; rfl
  have hev_hi : ∀ᶠ L : ℝ in Filter.atTop,
      entropyRatio (Set.univ : Set WitnessSurface) witnessSurfaceArea L ≤
        ((((2 * ((Nat.floor (L - 1) + 1 : ℕ) : ℝ) + 1) *
          Real.log ((Nat.floor (L - 1) + 1 : ℕ) : ℝ)) / (L * Real.log L) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with L hL
    have hdenom : 0 < L * Real.log L := mul_pos (by linarith) (Real.log_pos (by linarith))
    rw [entropyRatio_def]
    simp only [not_le.mpr (by linarith : 1 < L), ↓reduceIte, witnessSurfaceCountE_eq L hL]
    refine EReal.coe_le_coe_iff.mpr (div_le_div_of_nonneg_right ?_ hdenom.le)
    let K : ℕ := Nat.floor (L - 1)
    have hsum_le : ((∑ k ∈ Finset.range (K + 1), (k + 1) ^ (2 * (k + 1)) : ℕ) : ℝ) ≤
        (((K + 1) ^ (2 * (K + 1) + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.sum_le_sum fun k hk ↦ (Nat.pow_le_pow_left (Nat.succ_le_succ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) _).trans (Nat.pow_le_pow_right
        (Nat.succ_pos K) (Nat.mul_le_mul_left 2 (Nat.succ_le_succ
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, pow_succ'])
    have hsum_pos : 0 < ((∑ k ∈ Finset.range (K + 1), (k + 1) ^ (2 * (k + 1)) : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (pow_pos (Nat.succ_pos K) _) (Finset.single_le_sum
        (f := fun k ↦ (k + 1) ^ (2 * (k + 1))) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self K)))
    refine (Real.log_le_log hsum_pos hsum_le).trans_eq
      (by push_cast; rw [Real.log_pow]; push_cast; ring)
  have htend : Filter.Tendsto (entropyRatio (Set.univ : Set WitnessSurface) witnessSurfaceArea)
      Filter.atTop (nhds (2 : EReal)) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (EReal.tendsto_coe.mpr hlo) (EReal.tendsto_coe.mpr hhi) hev_lo hev_hi
  rw [minimalSurfaceEntropy_def]
  simp only [Function.const_apply, epsilonEntropy_def, htend.limsup_eq, iInf_const]
end Witnesses
end TauCeti
