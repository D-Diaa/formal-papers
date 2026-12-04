module

public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Normed.Module.Dual.KreinSmulian
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Restriction

/-!
# Continuity from Below, the Fatou Property, and Föllmer–Schied Duality on $L^\infty$

This module develops the order-topological continuity properties and robust dual representation of
convex risk measures on $L^\infty(\Omega, \mathcal{F}, \mu)$ in the loss convention. We prove
that continuity from below implies the Fatou property on $L^\infty(\mu)$, establish the
Föllmer–Schied representation theorem for Fatou convex risk measures via the Krein–Šmulian
separation theorem in the weak-star dual $L^\infty(\mu) \cong (L^1(\mu))^*$, and construct both a
non-vacuous continuous-from-below convex risk measure (`essSupRisk`) and a sharpness witness on
$(\mathbb{N}, \sum_n 2^{-(n+1)}\delta_n)$ (`essLimsup`) showing that continuity from below cannot
be omitted.

## Main declarations

* `ProbabilityTheory.IsContinuousFromBelowLp`, `ProbabilityTheory.IsFatouLp`: continuity from
  below and the Fatou property on `Lp ℝ ∞ μ`.
* `ProbabilityTheory.IsMonetaryRiskMeasure.abs_sub_le_norm`: uniform $L^\infty$-Lipschitz bound
  `|ρ f - ρ g| ≤ ‖f - g‖`.
* `ProbabilityTheory.IsMonetaryRiskMeasure.isFatouLp_of_isContinuousFromBelowLp`: continuity from
  below implies the Fatou property.
* `ProbabilityTheory.convexConjugateProb`: minimal penalty function on measures `ν`.
* `ProbabilityTheory.IsConvexRiskMeasure.eq_sSup_integral_sub_convexConjugateProb_of_isFatouLp`,
  `ProbabilityTheory.IsConvexRiskMeasure.eq_sSup_integral_sub_convexConjugateProb`: Föllmer–Schied
  robust dual representation of Fatou and continuous-from-below convex risk measures on `L^∞(μ)`.
* `ProbabilityTheory.essSupRisk`, `ProbabilityTheory.natGeomMeasure`,
  `ProbabilityTheory.essLimsup`: non-vacuity and sharpness witnesses.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Continuity from below and the Fatou property on `L^∞(μ)` -/

section ContinuityAndFatou

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A functional `ρ : Lp ℝ ∞ μ → ℝ` is continuous from below if `ρ (f n) → ρ g` whenever
`f : ℕ → Lp ℝ ∞ μ` is monotone nondecreasing and converges `μ`-almost everywhere to `g`. -/
def IsContinuousFromBelowLp (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) : Prop :=
  ∀ (f : ℕ → Lp ℝ ∞ μ) (g : Lp ℝ ∞ μ), Monotone f →
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) →
    Tendsto (fun n ↦ ρ (f n)) atTop (𝓝 (ρ g))

/-- Definitional equality for `ProbabilityTheory.IsContinuousFromBelowLp`. -/
lemma isContinuousFromBelowLp_def (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) :
    IsContinuousFromBelowLp μ ρ =
      (∀ (f : ℕ → Lp ℝ ∞ μ) (g : Lp ℝ ∞ μ), Monotone f →
        (∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) →
        Tendsto (fun n ↦ ρ (f n)) atTop (𝓝 (ρ g))) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsContinuousFromBelowLp`. -/
lemma isContinuousFromBelowLp_iff {μ : Measure Ω} {ρ : Lp ℝ ∞ μ → ℝ} :
    IsContinuousFromBelowLp μ ρ ↔
      ∀ (f : ℕ → Lp ℝ ∞ μ) (g : Lp ℝ ∞ μ), Monotone f →
        (∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) →
        Tendsto (fun n ↦ ρ (f n)) atTop (𝓝 (ρ g)) := by
  rfl

/-- A functional `ρ : Lp ℝ ∞ μ → ℝ` has the Fatou property if its sublevel sets `{ρ ≤ b}` are
closed under `μ`-almost-everywhere convergence of `L^∞`-norm-bounded sequences. -/
def IsFatouLp (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) : Prop :=
  ∀ (f : ℕ → Lp ℝ ∞ μ) (g : Lp ℝ ∞ μ) (C : ℝ), (∀ n, ‖f n‖ ≤ C) →
    (∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) →
    ∀ b : ℝ, (∀ n, ρ (f n) ≤ b) → ρ g ≤ b

/-- Definitional equality for `ProbabilityTheory.IsFatouLp`. -/
lemma isFatouLp_def (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) :
    IsFatouLp μ ρ =
      (∀ (f : ℕ → Lp ℝ ∞ μ) (g : Lp ℝ ∞ μ) (C : ℝ), (∀ n, ‖f n‖ ≤ C) →
        (∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) →
        ∀ b : ℝ, (∀ n, ρ (f n) ≤ b) → ρ g ≤ b) := by
  rfl

/-- Equivalence characterization of `ProbabilityTheory.IsFatouLp`. -/
lemma isFatouLp_iff {μ : Measure Ω} {ρ : Lp ℝ ∞ μ → ℝ} :
    IsFatouLp μ ρ ↔
      ∀ (f : ℕ → Lp ℝ ∞ μ) (g : Lp ℝ ∞ μ) (C : ℝ), (∀ n, ‖f n‖ ≤ C) →
        (∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) →
        ∀ b : ℝ, (∀ n, ρ (f n) ≤ b) → ρ g ≤ b := by
  rfl

/-- Extended-real sequential lower semicontinuity form of `ProbabilityTheory.IsFatouLp`. -/
theorem IsFatouLp.coe_le_liminf_ereal {μ : Measure Ω} {ρ : Lp ℝ ∞ μ → ℝ}
    (hρ : IsFatouLp μ ρ) {f : ℕ → Lp ℝ ∞ μ} {g : Lp ℝ ∞ μ} {C : ℝ}
    (hbdd : ∀ n, ‖f n‖ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    ((ρ g : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ ((ρ (f n) : ℝ) : EReal)) atTop := by
  by_contra! hlt
  obtain ⟨b, hlim_b, hb_g⟩ := EReal.exists_between_coe_real hlt
  have hfreq : ∃ᶠ n in atTop, ((ρ (f n) : ℝ) : EReal) < (b : EReal) :=
    frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_b
  obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hfreq
  have hlimφ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (φ k) ω) atTop (𝓝 (g ω)) :=
    hlim.mono fun ω hω ↦ hω.comp hφ_mono.tendsto_atTop
  have hle : ρ g ≤ b := hρ (fun k ↦ f (φ k)) g C (fun k ↦ hbdd (φ k)) hlimφ b
    (fun k ↦ (EReal.coe_lt_coe_iff.mp (hφ k)).le)
  exact hb_g.not_ge (EReal.coe_le_coe_iff.mpr hle)

/-- Real `Filter.liminf` lower semicontinuity form of `ProbabilityTheory.IsFatouLp` when
`n ↦ ρ (f n)` is bounded above. -/
theorem IsFatouLp.le_liminf {μ : Measure Ω} {ρ : Lp ℝ ∞ μ → ℝ}
    (hρ : IsFatouLp μ ρ) {f : ℕ → Lp ℝ ∞ μ} {g : Lp ℝ ∞ μ} {C : ℝ}
    (hbdd : ∀ n, ‖f n‖ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hup : BddAbove (Set.range fun n ↦ ρ (f n))) :
    ρ g ≤ Filter.liminf (fun n ↦ ρ (f n)) atTop := by
  by_contra! hlt
  obtain ⟨b, hlim_b, hb_g⟩ := exists_between hlt
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) (fun n ↦ ρ (f n)) :=
    hup.isBoundedUnder_of_range.isCoboundedUnder_ge
  have hfreq : ∃ᶠ n in atTop, ρ (f n) < b := frequently_lt_of_liminf_lt hcob hlim_b
  obtain ⟨φ, hφ_mono, hφ⟩ := extraction_of_frequently_atTop hfreq
  have hlimφ : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (φ k) ω) atTop (𝓝 (g ω)) :=
    hlim.mono fun ω hω ↦ hω.comp hφ_mono.tendsto_atTop
  have hle : ρ g ≤ b := hρ (fun k ↦ f (φ k)) g C (fun k ↦ hbdd (φ k)) hlimφ b
    (fun k ↦ (hφ k).le)
  exact hb_g.not_ge hle

/-- Uniform Lipschitz bound on `Lp ℝ ∞ μ`: every monetary risk measure satisfies
`|ρ f - ρ g| ≤ ‖f - g‖`. -/
theorem IsMonetaryRiskMeasure.abs_sub_le_norm {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Lp ℝ ∞ μ → ℝ} (hρ : IsMonetaryRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ)
    (f g : Lp ℝ ∞ μ) : |ρ f - ρ g| ≤ ‖f - g‖ := by
  have hbd : ∀ᵐ ω ∂μ, |(f - g) ω| ≤ ‖f - g‖ := by
    filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp (f - g))] with ω hω
    simpa only [Real.norm_eq_abs, toReal_eLpNorm, Lp.norm_def] using hω
  have hfg : f - g ≤ ‖f - g‖ • Lp.const ∞ μ (1 : ℝ) := by
    rw [← Lp.coeFn_le]
    filter_upwards [hbd, Lp.coeFn_smul ‖f - g‖ (Lp.const ∞ μ (1 : ℝ)),
      Lp.coeFn_const ∞ μ (1 : ℝ)] with ω hω hsmul hconst
    rw [hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul, mul_one]
    exact le_trans (le_abs_self _) hω
  have hgf : g - f ≤ ‖f - g‖ • Lp.const ∞ μ (1 : ℝ) := by
    rw [← Lp.coeFn_le]
    filter_upwards [hbd, Lp.coeFn_sub g f, Lp.coeFn_sub f g,
      Lp.coeFn_smul ‖f - g‖ (Lp.const ∞ μ (1 : ℝ)),
      Lp.coeFn_const ∞ μ (1 : ℝ)] with ω hω hgf_ω hfg_ω hsmul hconst
    rw [hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul, mul_one]
    have hneg : (g - f) ω = -((f - g) ω) := by
      rw [hgf_ω, hfg_ω, Pi.sub_apply, Pi.sub_apply, neg_sub]
    rw [hneg]
    exact (neg_le_abs _).trans hω
  exact hρ.abs_sub_le_of_sub_le hfg hgf

/-- For any monotone functional on `Lp ℝ ∞ μ`, continuity from below implies the Fatou
property. -/
theorem IsFatouLp.of_monotone_of_isContinuousFromBelowLp {μ : Measure Ω} {ρ : Lp ℝ ∞ μ → ℝ}
    (hmono : Monotone ρ) (hcont : IsContinuousFromBelowLp μ ρ) : IsFatouLp μ ρ := by
  intro f g C hbdd hlim b hb
  have hbd_all : ∀ᵐ ω ∂μ, ∀ n, |f n ω| ≤ C := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp (f n))] with ω hω
    have hnorm : ‖f n‖ = lpNorm (f n) ∞ μ := by rw [Lp.norm_def, toReal_eLpNorm]
    exact (hω.trans_eq hnorm.symm).trans (hbdd n)
  let hfun : ℕ → Ω → ℝ := fun m ω ↦ ⨅ k : ℕ, f (m + k) ω
  have hmem : ∀ m : ℕ, MemLp (hfun m) ∞ μ := by
    intro m
    have hmeas : Measurable (hfun m) :=
      Measurable.iInf fun k ↦ (Lp.stronglyMeasurable (f (m + k))).measurable
    refine memLp_top_of_bound hmeas.aestronglyMeasurable C ?_
    filter_upwards [hbd_all] with ω hω
    have hbdd_below : BddBelow (Set.range fun k ↦ f (m + k) ω) :=
      ⟨-C, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hω (m + k))).1⟩
    have h1 : -C ≤ hfun m ω := le_ciInf fun k ↦ (abs_le.mp (hω (m + k))).1
    have h2 : hfun m ω ≤ C := (ciInf_le hbdd_below 0).trans (abs_le.mp (hω (m + 0))).2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h1, h2⟩
  let h : ℕ → Lp ℝ ∞ μ := fun m ↦ (hmem m).toLp (hfun m)
  have hh_coe : ∀ᵐ ω ∂μ, ∀ m : ℕ, h m ω = hfun m ω := by
    rw [ae_all_iff]
    exact fun m ↦ (hmem m).coeFn_toLp
  have h_mono : Monotone h := by
    intro m₁ m₂ hm
    rw [← Lp.coeFn_le]
    filter_upwards [hbd_all, (hmem m₁).coeFn_toLp, (hmem m₂).coeFn_toLp] with ω hω hm₁ hm₂
    rw [hm₁, hm₂]
    have hbdd_below : BddBelow (Set.range fun k ↦ f (m₁ + k) ω) :=
      ⟨-C, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hω (m₁ + k))).1⟩
    refine le_ciInf fun k ↦ ?_
    have hk : m₁ + (m₂ - m₁ + k) = m₂ + k := by omega
    simpa only [hk] using ciInf_le hbdd_below (m₂ - m₁ + k)
  have h_lim : ∀ᵐ ω ∂μ, Tendsto (fun m ↦ h m ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hbd_all, hh_coe, hlim] with ω hω hcoe hω_lim
    rw [Metric.tendsto_atTop] at hω_lim ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hω_lim (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    rw [hcoe m, Real.dist_eq, abs_lt]
    have hbdd_below : BddBelow (Set.range fun k ↦ f (m + k) ω) :=
      ⟨-C, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hω (m + k))).1⟩
    have hlo : g ω - ε / 2 ≤ hfun m ω := by
      refine le_ciInf fun k ↦ ?_
      have hk := abs_lt.mp
        (by simpa only [Real.dist_eq] using hN (m + k) (hm.trans (Nat.le_add_right m k)))
      linarith
    have hhi : hfun m ω ≤ g ω + ε / 2 := by
      have h0 := abs_lt.mp (by simpa only [Real.dist_eq] using hN m hm)
      refine (ciInf_le hbdd_below 0).trans ?_
      rw [add_zero]
      linarith
    constructor <;> linarith
  have h_le_f : ∀ m : ℕ, h m ≤ f m := by
    intro m
    rw [← Lp.coeFn_le]
    filter_upwards [hbd_all, (hmem m).coeFn_toLp] with ω hω hm
    rw [hm]
    have hbdd_below : BddBelow (Set.range fun k ↦ f (m + k) ω) :=
      ⟨-C, by rintro _ ⟨k, rfl⟩; exact (abs_le.mp (hω (m + k))).1⟩
    simpa only [add_zero] using ciInf_le hbdd_below 0
  have h_tendsto : Tendsto (fun m ↦ ρ (h m)) atTop (𝓝 (ρ g)) := hcont h g h_mono h_lim
  exact le_of_tendsto h_tendsto (Eventually.of_forall fun m ↦ (hmono (h_le_f m)).trans (hb m))

/-- For any monetary risk measure on `Lp ℝ ∞ μ`, continuity from below implies the Fatou
property. -/
theorem IsMonetaryRiskMeasure.isFatouLp_of_isContinuousFromBelowLp {μ : Measure Ω}
    [IsFiniteMeasure μ] {ρ : Lp ℝ ∞ μ → ℝ}
    (hρ : IsMonetaryRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ)
    (hcont : IsContinuousFromBelowLp μ ρ) : IsFatouLp μ ρ :=
  IsFatouLp.of_monotone_of_isContinuousFromBelowLp hρ.monotone hcont

/-- For a monetary risk measure with the Fatou property, `ρ g ≤ Filter.liminf (ρ ∘ f) atTop`
holds automatically for every norm-bounded a.e.-convergent sequence without extra boundedness
hypotheses. -/
theorem IsMonetaryRiskMeasure.le_liminf_of_isFatouLp {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Lp ℝ ∞ μ → ℝ} (hρ : IsMonetaryRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ)
    (hfatou : IsFatouLp μ ρ) {f : ℕ → Lp ℝ ∞ μ} {g : Lp ℝ ∞ μ} {C : ℝ}
    (hbdd : ∀ n, ‖f n‖ ≤ C)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    ρ g ≤ Filter.liminf (fun n ↦ ρ (f n)) atTop := by
  refine hfatou.le_liminf hbdd hlim ⟨ρ 0 + C, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hlip := hρ.abs_sub_le_norm (f n) 0
  rw [sub_zero] at hlip
  linarith [(abs_le.mp (hlip.trans (hbdd n))).2]

end ContinuityAndFatou

/-! ### Convex conjugate on `L^∞(μ)` and Föllmer–Schied dual representation -/

section ConvexConjugateAndDuality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma coe_le_of_forall_lt_ereal {x : ℝ} {s : EReal}
    (h : ∀ r : ℝ, r < x → (r : EReal) ≤ s) : (x : EReal) ≤ s := by
  by_contra! hlt
  obtain ⟨r, hsr, hrx⟩ := EReal.exists_between_coe_real hlt
  exact hsr.not_ge (h r (EReal.coe_lt_coe_iff.mp hrx))

private lemma eq_top_of_forall_coe_le_ereal {s : EReal}
    (h : ∀ B : ℝ, (B : EReal) ≤ s) : s = ⊤ := by
  induction s using EReal.rec with
  | bot =>
    have h0 := h 0
    simp at h0
  | coe a =>
    have ha := h (a + 1)
    rw [EReal.coe_le_coe_iff] at ha
    linarith
  | top => rfl

private lemma integrable_coeFn_of_ac {μ ν : Measure Ω} [IsFiniteMeasure ν] (hν : ν ≪ μ)
    (f : Lp ℝ ∞ μ) : Integrable (f : Ω → ℝ) ν :=
  Integrable.of_bound (Lp.stronglyMeasurable f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hν) (by
      filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with ω hω
      simpa only [toReal_eLpNorm, Lp.norm_def] using hω))

/-- Minimal penalty (Fenchel–Legendre conjugate) of a risk functional `ρ : Lp ℝ ∞ μ → ℝ` evaluated
at a measure `ν`: `α(ν) = sup_{f ∈ L^∞(μ)} (∫ f dν - ρ f)`. When `ν ≪ μ`, `μ`-almost-everywhere
equal representatives of `f : Lp ℝ ∞ μ` are also `ν`-almost-everywhere equal, so the integral
`∫ ω, f ω ∂ν` is independent of the chosen representative. -/
noncomputable def convexConjugateProb (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) (ν : Measure Ω) :
    EReal :=
  sSup {((∫ ω, f ω ∂ν : ℝ) : EReal) - ((ρ f : ℝ) : EReal) | f : Lp ℝ ∞ μ}

/-- Definitional equality for `ProbabilityTheory.convexConjugateProb`. -/
lemma convexConjugateProb_def (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) :
    convexConjugateProb μ ρ = fun ν ↦
      sSup {((∫ ω, f ω ∂ν : ℝ) : EReal) - ((ρ f : ℝ) : EReal) | f : Lp ℝ ∞ μ} := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.convexConjugateProb`. -/
lemma convexConjugateProb_apply (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) (ν : Measure Ω) :
    convexConjugateProb μ ρ ν =
      sSup {((∫ ω, f ω ∂ν : ℝ) : EReal) - ((ρ f : ℝ) : EReal) | f : Lp ℝ ∞ μ} := by
  rfl

/-- Definition-level Fenchel–Young upper bound: `∫ f dν - ρ f ≤ convexConjugateProb μ ρ ν`. -/
theorem integral_sub_le_convexConjugateProb (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) (ν : Measure Ω)
    (f : Lp ℝ ∞ μ) :
    ((∫ ω, f ω ∂ν : ℝ) : EReal) - ((ρ f : ℝ) : EReal) ≤ convexConjugateProb μ ρ ν :=
  le_sSup ⟨f, rfl⟩

/-- Fenchel–Young inequality in additive form:
`∫ f dν ≤ ρ f + convexConjugateProb μ ρ ν`. -/
theorem integral_le_add_convexConjugateProb (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) (ν : Measure Ω)
    (f : Lp ℝ ∞ μ) :
    ((∫ ω, f ω ∂ν : ℝ) : EReal) ≤ ((ρ f : ℝ) : EReal) + convexConjugateProb μ ρ ν := by
  rw [add_comm]
  exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
    (Or.inl (EReal.coe_ne_top _))).mp (integral_sub_le_convexConjugateProb μ ρ ν f)

/-- Weak duality inequality: `∫ f dν - convexConjugateProb μ ρ ν ≤ ρ f`. -/
theorem integral_sub_convexConjugateProb_le (μ : Measure Ω) (ρ : Lp ℝ ∞ μ → ℝ) (ν : Measure Ω)
    (f : Lp ℝ ∞ μ) :
    ((∫ ω, f ω ∂ν : ℝ) : EReal) - convexConjugateProb μ ρ ν ≤ ((ρ f : ℝ) : EReal) :=
  (EReal.sub_le_iff_le_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr
    (integral_le_add_convexConjugateProb μ ρ ν f)

/-- If `ρ 0 = 0` and `ν ≪ μ`, then `0 ≤ convexConjugateProb μ ρ ν`. -/
theorem nonneg_convexConjugateProb_of_map_zero {μ : Measure Ω} {ρ : Lp ℝ ∞ μ → ℝ}
    {ν : Measure Ω} (hν : ν ≪ μ) (h0 : ρ 0 = 0) :
    0 ≤ convexConjugateProb μ ρ ν := by
  have hzero : ∫ ω, (0 : Lp ℝ ∞ μ) ω ∂ν = 0 := by
    rw [integral_congr_ae (hν.ae_eq (Lp.coeFn_zero ℝ ∞ μ))]
    simp
  have hle := integral_sub_le_convexConjugateProb μ ρ ν 0
  rwa [hzero, h0, EReal.coe_zero, sub_zero] at hle

/-- For any monetary risk measure on `Lp ℝ ∞ μ` and any probability measure `ν ≪ μ`, the minimal
penalty `convexConjugateProb μ ρ ν` equals the supremum of `∫ f dν` over the acceptance set
`{f | ρ f ≤ 0}`. -/
theorem convexConjugateProb_eq_sSup_acceptanceSet {μ : Measure Ω} [IsFiniteMeasure μ]
    {ρ : Lp ℝ ∞ μ → ℝ} (hρ : IsMonetaryRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ)
    {ν : Measure Ω} [IsProbabilityMeasure ν] (hν : ν ≪ μ) :
    convexConjugateProb μ ρ ν =
      sSup {((∫ ω, f ω ∂ν : ℝ) : EReal) | (f : Lp ℝ ∞ μ) (_ : ρ f ≤ 0)} := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨f, rfl⟩
    let f' : Lp ℝ ∞ μ := f + (-ρ f) • Lp.const ∞ μ (1 : ℝ)
    have hf' : ρ f' ≤ 0 := by
      rw [hρ.map_add_smul, add_neg_cancel]
    have hae : (f' : Ω → ℝ) =ᵐ[ν] fun ω ↦ f ω - ρ f := by
      refine hν.ae_eq ?_
      filter_upwards [Lp.coeFn_add f ((-ρ f) • Lp.const ∞ μ (1 : ℝ)),
        Lp.coeFn_smul (-ρ f) (Lp.const ∞ μ (1 : ℝ)), Lp.coeFn_const ∞ μ (1 : ℝ)] with
          ω hadd hsmul hconst
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul,
        mul_one, sub_eq_add_neg]
    have hint : ∫ ω, f' ω ∂ν = ∫ ω, f ω ∂ν - ρ f := by
      rw [integral_congr_ae hae, integral_sub (integrable_coeFn_of_ac hν f) (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [← EReal.coe_sub, ← hint]
    exact le_sSup ⟨f', hf', rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    have hsub : ((∫ ω, f ω ∂ν : ℝ) : EReal) ≤
        ((∫ ω, f ω ∂ν : ℝ) : EReal) - ((ρ f : ℝ) : EReal) := by
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    exact hsub.trans (integral_sub_le_convexConjugateProb μ ρ ν f)

private lemma isClosed_l1_image_sublevel_ball {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Lp ℝ ∞ μ → ℝ} (hfatou : IsFatouLp μ ρ) (f₀ : Lp ℝ ∞ μ) (r R : ℝ) :
    IsClosed (Lp.ofExponentLEL (ν := μ) ℝ ℝ (le_top : (1 : ℝ≥0∞) ≤ ∞) ''
      {d : Lp ℝ ∞ μ | ∃ f : Lp ℝ ∞ μ, ρ f ≤ r ∧ ‖f₀ - f‖ ≤ R ∧ d = f₀ - f}) := by
  let ι : Lp ℝ ∞ μ →L[ℝ] Lp ℝ 1 μ := Lp.ofExponentLEL (ν := μ) ℝ ℝ le_top
  refine IsSeqClosed.isClosed fun u u₀ hu hlim ↦ ?_
  choose d hd hu_eq using hu
  choose f hfρ hfR hd_eq using hd
  have hR_nonneg : 0 ≤ R := (norm_nonneg (f₀ - f 0)).trans (hfR 0)
  obtain ⟨φ, hφ_mono, hφ⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hu_ae : ∀ᵐ ω ∂μ, ∀ k, u (φ k) ω = f₀ ω - f (φ k) ω := by
    rw [ae_all_iff]
    intro k
    filter_upwards [Lp.coeFn_sub f₀ (f (φ k))] with ω h2
    rw [← hu_eq (φ k), Lp.coeFn_ofExponentLEL, hd_eq (φ k), h2, Pi.sub_apply]
  have hbd_ae : ∀ᵐ ω ∂μ, ∀ k, |f₀ ω - f (φ k) ω| ≤ R := by
    rw [ae_all_iff]
    intro k
    filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp (f₀ - f (φ k))),
      Lp.coeFn_sub f₀ (f (φ k))] with ω h1 h2
    have hnorm : ‖f₀ - f (φ k)‖ = lpNorm (f₀ - f (φ k)) ∞ μ := by
      rw [Lp.norm_def, toReal_eLpNorm]
    rw [← Pi.sub_apply, ← h2]
    exact (h1.trans_eq hnorm.symm).trans (hfR (φ k))
  have hu₀_bd : ∀ᵐ ω ∂μ, ‖u₀ ω‖ ≤ R := by
    filter_upwards [hu_ae, hbd_ae, hφ] with ω huω hbdω hlimω
    have hlim_abs : Tendsto (fun k ↦ |u (φ k) ω|) atTop (𝓝 |u₀ ω|) :=
      continuous_abs.continuousAt.tendsto.comp hlimω
    rw [Real.norm_eq_abs]
    refine le_of_tendsto hlim_abs (Eventually.of_forall fun k ↦ ?_)
    rw [huω k]
    exact hbdω k
  have hu₀_mem : MemLp (u₀ : Ω → ℝ) ∞ μ :=
    memLp_top_of_bound (Lp.stronglyMeasurable u₀).aestronglyMeasurable R hu₀_bd
  let d₀ : Lp ℝ ∞ μ := hu₀_mem.toLp (u₀ : Ω → ℝ)
  have hd₀_norm : ‖d₀‖ ≤ R := by
    rw [Lp.norm_toLp, eLpNorm_exponent_top (Lp.stronglyMeasurable u₀).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound hu₀_bd)).trans_eq (ENNReal.toReal_ofReal hR_nonneg)
  have hιd₀ : ι d₀ = u₀ := by
    ext1
    exact (EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL le_top d₀)).trans hu₀_mem.coeFn_toLp
  let g : Lp ℝ ∞ μ := f₀ - d₀
  have hg_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ f (φ k) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hu_ae, hφ, Lp.coeFn_sub f₀ d₀, hu₀_mem.coeFn_toLp] with
      ω huω hlimω hsubω hd₀ω
    have hlim_sub : Tendsto (fun k ↦ f₀ ω - u (φ k) ω) atTop (𝓝 (f₀ ω - u₀ ω)) :=
      tendsto_const_nhds.sub hlimω
    have hfun_eq : (fun k ↦ f₀ ω - u (φ k) ω) = fun k ↦ f (φ k) ω := by
      ext k
      rw [huω k]
      ring
    have hlim_eq : f₀ ω - u₀ ω = g ω := by
      dsimp only [g, d₀]
      rw [hsubω, Pi.sub_apply, hd₀ω]
    rw [hfun_eq, hlim_eq] at hlim_sub
    exact hlim_sub
  have hf_bdd : ∀ k, ‖f (φ k)‖ ≤ ‖f₀‖ + R := by
    intro k
    have heq : f (φ k) = f₀ - (f₀ - f (φ k)) := by abel
    rw [heq]
    exact (norm_sub_le f₀ (f₀ - f (φ k))).trans (add_le_add le_rfl (hfR (φ k)))
  have hgρ : ρ g ≤ r := hfatou (fun k ↦ f (φ k)) g (‖f₀‖ + R) hf_bdd hg_lim r
    (fun k ↦ hfρ (φ k))
  refine ⟨d₀, ⟨g, hgρ, ?_, ?_⟩, hιd₀⟩
  · have hfg : f₀ - g = d₀ := by simp [g]
    rwa [hfg]
  · simp [g]

private lemma isClosed_weakDual_slice {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Lp ℝ ∞ μ → ℝ} (hconv : ConvexOn ℝ Set.univ ρ) (hfatou : IsFatouLp μ ρ)
    (f₀ : Lp ℝ ∞ μ) (r R : ℝ) :
    IsClosed ((((fun f ↦ StrongDual.toWeakDual (Lp.dualOneEquiv ℝ μ (f₀ - f))) ''
      {f : Lp ℝ ∞ μ | ρ f ≤ r})) ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) := by
  let Φ : Lp ℝ ∞ μ → WeakDual ℝ (Lp ℝ 1 μ) := fun d ↦
    StrongDual.toWeakDual (Lp.dualOneEquiv ℝ μ d)
  let K : Set (Lp ℝ ∞ μ) :=
    {d : Lp ℝ ∞ μ | ∃ f : Lp ℝ ∞ μ, ρ f ≤ r ∧ ‖f₀ - f‖ ≤ R ∧ d = f₀ - f}
  have himage : (((fun f ↦ Φ (f₀ - f)) '' {f : Lp ℝ ∞ μ | ρ f ≤ r}) ∩
      WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) = Φ '' K := by
    ext φ
    constructor
    · rintro ⟨⟨f, hf, rfl⟩, hR⟩
      refine ⟨f₀ - f, ⟨f, hf, ?_, rfl⟩, rfl⟩
      simpa only [Φ, mem_preimage, Metric.mem_closedBall, dist_zero_right,
        StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hR
    · rintro ⟨d, ⟨f, hf, hR, rfl⟩, rfl⟩
      refine ⟨⟨f, hf, rfl⟩, ?_⟩
      simpa only [Φ, mem_preimage, Metric.mem_closedBall, dist_zero_right,
        StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map] using hR
  rw [himage]
  let ι : Lp ℝ ∞ μ →L[ℝ] Lp ℝ 1 μ := Lp.ofExponentLEL (ν := μ) ℝ ℝ le_top
  have hK_conv : Convex ℝ K := by
    rintro d₁ ⟨f₁, hf₁, hR₁, rfl⟩ d₂ ⟨f₂, hf₂, hR₂, rfl⟩ a b ha hb hab
    refine ⟨a • f₁ + b • f₂, ?_, ?_, ?_⟩
    · have hcv := hconv.2 (mem_univ f₁) (mem_univ f₂) ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hcv
      calc ρ (a • f₁ + b • f₂)
          ≤ a * ρ f₁ + b * ρ f₂ := hcv
        _ ≤ a * r + b * r := by gcongr
        _ = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]
    · have hsub : f₀ - (a • f₁ + b • f₂) = a • (f₀ - f₁) + b • (f₀ - f₂) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hsub]
      calc ‖a • (f₀ - f₁) + b • (f₀ - f₂)‖
          ≤ ‖a • (f₀ - f₁)‖ + ‖b • (f₀ - f₂)‖ := norm_add_le _ _
        _ = |a| * ‖f₀ - f₁‖ + |b| * ‖f₀ - f₂‖ := by simp only [norm_smul, Real.norm_eq_abs]
        _ = a * ‖f₀ - f₁‖ + b * ‖f₀ - f₂‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * R + b * R := by gcongr
        _ = R := by rw [← add_mul, hab, one_mul]
    · rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
  have hιK_conv : Convex ℝ (ι '' K) := hK_conv.linear_image ι.toLinearMap
  have hιK_closed : IsClosed (ι '' K) := isClosed_l1_image_sublevel_ball hfatou f₀ r R
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro φ₀ hφ₀
  let d₀ : Lp ℝ ∞ μ := (Lp.dualOneEquiv ℝ μ).symm (WeakDual.toStrongDual φ₀)
  have hΦd₀ : Φ d₀ = φ₀ := by
    simp [Φ, d₀]
  have hd₀ : d₀ ∉ K := fun h ↦ hφ₀ ⟨d₀, h, hΦd₀⟩
  have hι_inj : Function.Injective ι := Lp.ofExponentLEL_injective le_top
  have hιd₀ : ι d₀ ∉ ι '' K := fun ⟨d, hd, hdeq⟩ ↦ hd₀ (hι_inj hdeq ▸ hd)
  obtain ⟨Λ, u, hΛ₀, hΛK⟩ := geometric_hahn_banach_point_closed hιK_conv hιK_closed hιd₀
  let h : Lp ℝ ∞ μ := (Lp.dualOneEquiv ℝ μ).symm Λ
  let w : Lp ℝ 1 μ := ι h
  have hpair : ∀ d : Lp ℝ ∞ μ, Λ (ι d) = (Φ d) w := by
    intro d
    have hΛeq : Λ = Lp.dualOneEquiv ℝ μ h := by simp [h]
    rw [hΛeq, Lp.coe_dualOneEquiv, Lp.toDual_apply]
    have hΦeq : (Φ d) w = ∫ ω, d ω * w ω ∂μ := by
      change (Lp.dualOneEquiv ℝ μ d) w = _
      rw [Lp.coe_dualOneEquiv, Lp.toDual_apply]
    rw [hΦeq]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp only [w, ι, Lp.coeFn_ofExponentLEL, mul_comm]
  refine ⟨{φ : WeakDual ℝ (Lp ℝ 1 μ) | φ w < u}, ?_, ?_, ?_⟩
  · rintro φ hφ ⟨d, hd, rfl⟩
    have hlt := hΛK (ι d) ⟨d, hd, rfl⟩
    rw [hpair d] at hlt
    exact hlt.not_ge (le_of_lt hφ)
  · exact isOpen_lt (WeakDual.eval_continuous w) continuous_const
  · change φ₀ w < u
    rw [← hΦd₀, ← hpair d₀]
    exact hΛ₀

private lemma exists_nonneg_l1_separating {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ρ : Lp ℝ ∞ μ → ℝ} (hρ : IsConvexRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ)
    (hfatou : IsFatouLp μ ρ) {f₀ : Lp ℝ ∞ μ} {r : ℝ} (hr : r < ρ f₀) :
    ∃ z : Lp ℝ 1 μ, 0 ≤ᵐ[μ] z ∧ 0 < ∫ ω, z ω ∂μ ∧
      ∀ f : Lp ℝ ∞ μ, ρ f ≤ r → 1 ≤ ∫ ω, (f₀ - f) ω * z ω ∂μ := by
  let Φ : Lp ℝ ∞ μ → WeakDual ℝ (Lp ℝ 1 μ) := fun d ↦
    StrongDual.toWeakDual (Lp.dualOneEquiv ℝ μ d)
  let C : Set (WeakDual ℝ (Lp ℝ 1 μ)) :=
    (fun f ↦ Φ (f₀ - f)) '' {f : Lp ℝ ∞ μ | ρ f ≤ r}
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ a b ha hb hab
    refine ⟨a • f₁ + b • f₂, ?_, ?_⟩
    · change ρ f₁ ≤ r at hf₁
      change ρ f₂ ≤ r at hf₂
      change ρ (a • f₁ + b • f₂) ≤ r
      have hcv := hρ.convexOn.2 (mem_univ f₁) (mem_univ f₂) ha hb hab
      rw [smul_eq_mul, smul_eq_mul] at hcv
      calc ρ (a • f₁ + b • f₂)
          ≤ a * ρ f₁ + b * ρ f₂ := hcv
        _ ≤ a * r + b * r := by gcongr
        _ = (a + b) * r := by ring
        _ = r := by rw [hab, one_mul]
    · dsimp only
      have hsub : f₀ - (a • f₁ + b • f₂) = a • (f₀ - f₁) + b • (f₀ - f₂) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      rw [hsub]
      simp only [Φ, map_add, map_smul]
  have hC_closed : ∀ R : ℝ, IsClosed (C ∩ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) :=
    fun R ↦ isClosed_weakDual_slice hρ.convexOn hfatou f₀ r R
  let δ : ℝ := (ρ f₀ - r) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hr)
  have hC_norm : ∀ φ ∈ C, δ < ‖WeakDual.toStrongDual φ‖ := by
    rintro _ ⟨f, hf, rfl⟩
    rw [StrongDual.toStrongDual_toWeakDual, LinearIsometryEquiv.norm_map]
    have hlip := hρ.isMonetaryRiskMeasure.abs_sub_le_norm f₀ f
    have hdiff : ρ f₀ - r ≤ |ρ f₀ - ρ f| :=
      (sub_le_sub_left hf (ρ f₀)).trans (le_abs_self _)
    dsimp only [δ]
    linarith [hdiff.trans hlip]
  obtain ⟨z, hz⟩ := hC_conv.exists_forall_one_le_re_apply hC_closed hδ hC_norm
  have hz_int : ∀ f : Lp ℝ ∞ μ, ρ f ≤ r → 1 ≤ ∫ ω, (f₀ - f) ω * z ω ∂μ := by
    intro f hf
    have hφ := hz (Φ (f₀ - f)) ⟨f, hf, rfl⟩
    change 1 ≤ (Lp.dualOneEquiv ℝ μ (f₀ - f)) z at hφ
    rwa [Lp.coe_dualOneEquiv, Lp.toDual_apply] at hφ
  let A : Set Ω := {ω : Ω | z ω < 0}
  have hA : MeasurableSet A :=
    measurableSet_lt (Lp.stronglyMeasurable z).measurable measurable_const
  have hz_nonneg : 0 ≤ᵐ[μ] z := by
    rw [Filter.EventuallyLE, ae_iff]
    by_contra hA_ne
    have hA_pos : 0 < μ A := pos_iff_ne_zero.mpr (by simpa [A, not_le] using hA_ne)
    have hneg_pos : 0 < ∫ ω in A, (-z ω) ∂μ := by
      have hint_res : Integrable (fun ω ↦ -z ω) (μ.restrict A) :=
        (L1.integrable_coeFn z).neg.integrableOn
      have hae_res : 0 ≤ᵐ[μ.restrict A] fun ω ↦ -z ω := by
        filter_upwards [ae_restrict_mem hA] with ω hω
        exact neg_nonneg.mpr (le_of_lt hω)
      rw [integral_pos_iff_support_of_nonneg_ae hae_res hint_res]
      refine hA_pos.trans_le ?_
      rw [Measure.restrict_apply₀ (MeasurableSet.nullMeasurableSet ?_)]
      · refine measure_mono fun ω hω ↦ ⟨?_, hω⟩
        simp only [Function.mem_support, ne_eq, neg_eq_zero]
        exact ne_of_lt hω
      · exact (measurableSet_singleton 0).compl.preimage (Lp.stronglyMeasurable z).measurable.neg
    have hIA : ∫ ω in A, z ω ∂μ < 0 := by
      have hneg_eq : ∫ ω in A, (-z ω) ∂μ = -∫ ω in A, z ω ∂μ := integral_neg _
      linarith
    have hIA_neg_pos : 0 < -∫ ω in A, z ω ∂μ := neg_pos.mpr hIA
    let c₀ : ℝ := r - ρ 0
    let M : ℝ := ∫ ω, f₀ ω * z ω ∂μ - c₀ * ∫ ω, z ω ∂μ
    let k : ℝ := max 0 (M / (-∫ ω in A, z ω ∂μ) + 1)
    have hk_nonneg : 0 ≤ k := le_max_left _ _
    let fk : Lp ℝ ∞ μ :=
      c₀ • Lp.const ∞ μ (1 : ℝ) - k • indicatorConstLp ∞ hA (measure_ne_top μ A) (1 : ℝ)
    have hfk_le : fk ≤ c₀ • Lp.const ∞ μ (1 : ℝ) := by
      rw [← Lp.coeFn_le]
      filter_upwards [Lp.coeFn_sub (c₀ • Lp.const ∞ μ (1 : ℝ))
          (k • indicatorConstLp ∞ hA (measure_ne_top μ A) (1 : ℝ)),
        Lp.coeFn_smul k (indicatorConstLp ∞ hA (measure_ne_top μ A) (1 : ℝ)),
        indicatorConstLp_coeFn (p := ∞) (hs := hA) (hμs := measure_ne_top μ A) (c := (1 : ℝ))]
        with ω hsub hsmul hind
      rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hind, smul_eq_mul]
      refine sub_le_self _ (mul_nonneg hk_nonneg ?_)
      by_cases hω : ω ∈ A <;> simp [hω]
    have hfk_ρ : ρ fk ≤ r := by
      refine (hρ.monotone hfk_le).trans_eq ?_
      rw [hρ.isMonetaryRiskMeasure.map_smul_unit, add_sub_cancel]
    have h1 : 1 ≤ ∫ ω, (f₀ - fk) ω * z ω ∂μ := hz_int fk hfk_ρ
    have h_split : ∫ ω, (f₀ - fk) ω * z ω ∂μ =
        ∫ ω, f₀ ω * z ω ∂μ - (c₀ * ∫ ω, z ω ∂μ - k * ∫ ω in A, z ω ∂μ) := by
      have hint_f₀z : Integrable (fun ω ↦ f₀ ω * z ω) μ :=
        (L1.integrable_coeFn z).bdd_mul (Lp.stronglyMeasurable f₀).aestronglyMeasurable
          (by
            filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f₀)] with ω hω
            simpa only [toReal_eLpNorm, Lp.norm_def] using hω)
      have hint_fkz : Integrable (fun ω ↦ fk ω * z ω) μ :=
        (L1.integrable_coeFn z).bdd_mul (Lp.stronglyMeasurable fk).aestronglyMeasurable
          (by
            filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp fk)] with ω hω
            simpa only [toReal_eLpNorm, Lp.norm_def] using hω)
      have hae_sub : (fun ω ↦ (f₀ - fk) ω * z ω) =ᵐ[μ] fun ω ↦ f₀ ω * z ω - fk ω * z ω := by
        filter_upwards [Lp.coeFn_sub f₀ fk] with ω hω
        rw [hω, Pi.sub_apply, sub_mul]
      have hae_fkz : (fun ω ↦ fk ω * z ω) =ᵐ[μ]
          fun ω ↦ c₀ * z ω - k * A.indicator z ω := by
        filter_upwards [Lp.coeFn_sub (c₀ • Lp.const ∞ μ (1 : ℝ))
            (k • indicatorConstLp ∞ hA (measure_ne_top μ A) (1 : ℝ)),
          Lp.coeFn_smul c₀ (Lp.const ∞ μ (1 : ℝ)), Lp.coeFn_const ∞ μ (1 : ℝ),
          Lp.coeFn_smul k (indicatorConstLp ∞ hA (measure_ne_top μ A) (1 : ℝ)),
          indicatorConstLp_coeFn (p := ∞) (hs := hA) (hμs := measure_ne_top μ A)
            (c := (1 : ℝ))] with ω hsub hsc hc hsk hind
        rw [hsub, Pi.sub_apply, hsc, Pi.smul_apply, hc, Function.const_apply, smul_eq_mul,
          mul_one, hsk, Pi.smul_apply, hind, smul_eq_mul]
        by_cases hω : ω ∈ A <;> simp [hω]; ring
      rw [integral_congr_ae hae_sub, integral_sub hint_f₀z hint_fkz, integral_congr_ae hae_fkz,
        integral_sub ((L1.integrable_coeFn z).const_mul c₀)
          ((L1.integrable_coeFn z).indicator hA |>.const_mul k),
        integral_const_mul, integral_const_mul, integral_indicator hA]
    have hk_gt : M < k * (-∫ ω in A, z ω ∂μ) := by
      have hk1 : M / (-∫ ω in A, z ω ∂μ) + 1 ≤ k := le_max_right _ _
      have hmul := mul_le_mul_of_nonneg_right hk1 hIA_neg_pos.le
      rw [add_mul, div_mul_cancel₀ _ hIA_neg_pos.ne', one_mul] at hmul
      linarith
    rw [h_split] at h1
    linarith
  have hz_int_pos : 0 < ∫ ω, z ω ∂μ := by
    have hnonneg : 0 ≤ ∫ ω, z ω ∂μ := integral_nonneg_of_ae hz_nonneg
    refine lt_of_le_of_ne hnonneg fun heq ↦ ?_
    have hz_zero : (z : Ω → ℝ) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hz_nonneg (L1.integrable_coeFn z)).mp heq.symm
    let f₁ : Lp ℝ ∞ μ := (r - ρ 0) • Lp.const ∞ μ (1 : ℝ)
    have hf₁ : ρ f₁ ≤ r := by
      rw [hρ.isMonetaryRiskMeasure.map_smul_unit, add_sub_cancel]
    have h1 := hz_int f₁ hf₁
    have hae0 : (fun ω ↦ (f₀ - f₁) ω * z ω) =ᵐ[μ] 0 := by
      filter_upwards [hz_zero] with ω hω
      simp [hω]
    rw [integral_congr_ae hae0] at h1
    simp only [Pi.zero_apply, integral_zero] at h1
    linarith
  exact ⟨z, hz_nonneg, hz_int_pos, hz_int⟩

/-- **Föllmer–Schied robust dual representation theorem (Fatou form)**: every convex risk
measure on `Lp ℝ ∞ μ` with the Fatou property satisfies
`ρ f₀ = sup_{ν ≪ μ} (∫ f₀ dν - convexConjugateProb μ ρ ν)`. -/
theorem IsConvexRiskMeasure.eq_sSup_integral_sub_convexConjugateProb_of_isFatouLp
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Lp ℝ ∞ μ → ℝ}
    (hρ : IsConvexRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ) (hfatou : IsFatouLp μ ρ)
    (f₀ : Lp ℝ ∞ μ) :
    ((ρ f₀ : ℝ) : EReal) =
      sSup {((∫ ω, f₀ ω ∂ν : ℝ) : EReal) - convexConjugateProb μ ρ ν |
        (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)} := by
  refine le_antisymm ?_ (sSup_le ?_)
  · refine coe_le_of_forall_lt_ereal fun r hr ↦ ?_
    obtain ⟨z, hz_nonneg, hz_pos, hz_sep⟩ := exists_nonneg_l1_separating hρ hfatou hr
    let I : ℝ := ∫ ω, z ω ∂μ
    let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (I⁻¹ * z ω)
    have hw_meas : Measurable w :=
      ((Lp.stronglyMeasurable z).measurable.const_mul I⁻¹).ennreal_ofReal
    let ν : Measure Ω := μ.withDensity w
    have hν_ac : ν ≪ μ := withDensity_absolutelyContinuous μ w
    have hIz_nonneg : 0 ≤ᵐ[μ] fun ω ↦ I⁻¹ * z ω :=
      hz_nonneg.mono fun ω hω ↦ mul_nonneg (inv_nonneg.mpr hz_pos.le) hω
    have hIz_int : Integrable (fun ω ↦ I⁻¹ * z ω) μ :=
      (L1.integrable_coeFn z).const_mul I⁻¹
    have hν_prob : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [withDensity_apply w MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal hIz_int hIz_nonneg, integral_const_mul,
        inv_mul_cancel₀ hz_pos.ne', ENNReal.ofReal_one]
    have hν_formula : ∀ g : Lp ℝ ∞ μ, ∫ ω, g ω ∂ν = I⁻¹ * ∫ ω, g ω * z ω ∂μ := by
      intro g
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hIz_nonneg] with ω hω
      rw [smul_eq_mul, ENNReal.toReal_ofReal hω]
      ring
    have hα_le : convexConjugateProb μ ρ ν ≤
        (((∫ ω, f₀ ω ∂ν) - r - I⁻¹ : ℝ) : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨g, rfl⟩
      let f : Lp ℝ ∞ μ := g + (r - ρ g) • Lp.const ∞ μ (1 : ℝ)
      have hf_ρ : ρ f ≤ r := by
        rw [hρ.map_add_smul, add_sub_cancel]
      have hsep := hz_sep f hf_ρ
      have hf_int : ∫ ω, f ω ∂ν = ∫ ω, g ω ∂ν + (r - ρ g) := by
        have hae : (f : Ω → ℝ) =ᵐ[ν] fun ω ↦ g ω + (r - ρ g) := by
          refine hν_ac.ae_eq ?_
          filter_upwards [Lp.coeFn_add g ((r - ρ g) • Lp.const ∞ μ (1 : ℝ)),
            Lp.coeFn_smul (r - ρ g) (Lp.const ∞ μ (1 : ℝ)),
            Lp.coeFn_const ∞ μ (1 : ℝ)] with ω hadd hsmul hconst
          rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply,
            smul_eq_mul, mul_one]
        rw [integral_congr_ae hae, integral_add (integrable_coeFn_of_ac hν_ac g)
          (integrable_const _), integral_const, probReal_univ, one_smul]
      have hν_diff : I⁻¹ ≤ ∫ ω, f₀ ω ∂ν - ∫ ω, f ω ∂ν := by
        have hmul := mul_le_mul_of_nonneg_left hsep (inv_nonneg.mpr hz_pos.le)
        rw [mul_one] at hmul
        have hsub_int : ∫ ω, (f₀ - f) ω * z ω ∂μ =
            ∫ ω, f₀ ω * z ω ∂μ - ∫ ω, f ω * z ω ∂μ := by
          have hae : (fun ω ↦ (f₀ - f) ω * z ω) =ᵐ[μ] fun ω ↦ f₀ ω * z ω - f ω * z ω := by
            filter_upwards [Lp.coeFn_sub f₀ f] with ω hω
            rw [hω, Pi.sub_apply, sub_mul]
          have hint1 : Integrable (fun ω ↦ f₀ ω * z ω) μ :=
            (L1.integrable_coeFn z).bdd_mul (Lp.stronglyMeasurable f₀).aestronglyMeasurable
              (by
                filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f₀)] with ω hω
                simpa only [toReal_eLpNorm, Lp.norm_def] using hω)
          have hint2 : Integrable (fun ω ↦ f ω * z ω) μ :=
            (L1.integrable_coeFn z).bdd_mul (Lp.stronglyMeasurable f).aestronglyMeasurable
              (by
                filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with ω hω
                simpa only [toReal_eLpNorm, Lp.norm_def] using hω)
          rw [integral_congr_ae hae, integral_sub hint1 hint2]
        rw [hν_formula f₀, hν_formula f, ← mul_sub, ← hsub_int]
        exact hmul
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
    have hsub_ge : ((r : ℝ) : EReal) ≤
        ((∫ ω, f₀ ω ∂ν : ℝ) : EReal) - convexConjugateProb μ ρ ν := by
      have h1 : ((r + I⁻¹ : ℝ) : EReal) =
          ((∫ ω, f₀ ω ∂ν : ℝ) : EReal) - (((∫ ω, f₀ ω ∂ν) - r - I⁻¹ : ℝ) : EReal) := by
        rw [← EReal.coe_sub]
        congr 1
        ring
      have h2 : ((r : ℝ) : EReal) ≤ ((r + I⁻¹ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        linarith [inv_pos.mpr hz_pos]
      exact h2.trans (h1 ▸ EReal.sub_le_sub le_rfl hα_le)
    exact hsub_ge.trans (le_sSup ⟨ν, hν_prob, hν_ac, rfl⟩)
  · rintro _ ⟨ν, hν_prob, hν_ac, rfl⟩
    exact integral_sub_convexConjugateProb_le μ ρ ν f₀

/-- **Föllmer–Schied robust dual representation theorem (continuity-from-below form)**: every
convex risk measure on `Lp ℝ ∞ μ` that is continuous from below satisfies
`ρ f₀ = sup_{ν ≪ μ} (∫ f₀ dν - convexConjugateProb μ ρ ν)`. -/
theorem IsConvexRiskMeasure.eq_sSup_integral_sub_convexConjugateProb
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ρ : Lp ℝ ∞ μ → ℝ}
    (hρ : IsConvexRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ)
    (hcont : IsContinuousFromBelowLp μ ρ) (f₀ : Lp ℝ ∞ μ) :
    ((ρ f₀ : ℝ) : EReal) =
      sSup {((∫ ω, f₀ ω ∂ν : ℝ) : EReal) - convexConjugateProb μ ρ ν |
        (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (_ : ν ≪ μ)} :=
  hρ.eq_sSup_integral_sub_convexConjugateProb_of_isFatouLp
    (hρ.isMonetaryRiskMeasure.isFatouLp_of_isContinuousFromBelowLp hcont) f₀

end ConvexConjugateAndDuality

/-! ### Non-vacuity and sharpness witnesses -/

section NonVacuityAndSharpness

section EssSupWitness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Worst-case (essential supremum) risk functional on `Lp ℝ ∞ μ`. -/
noncomputable def essSupRisk (μ : Measure Ω) (f : Lp ℝ ∞ μ) : ℝ :=
  essSup (f : Ω → ℝ) μ

/-- Definitional equality for `ProbabilityTheory.essSupRisk`. -/
lemma essSupRisk_def (μ : Measure Ω) :
    essSupRisk μ = fun f : Lp ℝ ∞ μ ↦ essSup (f : Ω → ℝ) μ := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.essSupRisk`. -/
@[simp] lemma essSupRisk_apply (μ : Measure Ω) (f : Lp ℝ ∞ μ) :
    essSupRisk μ f = essSup (f : Ω → ℝ) μ := by
  rfl

private lemma ae_coeFn_le_norm {μ : Measure Ω} (f : Lp ℝ ∞ μ) : ∀ᵐ ω ∂μ, f ω ≤ ‖f‖ := by
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with ω hω
  have hnorm : ‖f‖ = lpNorm (f : Ω → ℝ) ∞ μ := by rw [Lp.norm_def, toReal_eLpNorm]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hω).trans_eq hnorm.symm)

private lemma ae_neg_norm_le_coeFn {μ : Measure Ω} (f : Lp ℝ ∞ μ) : ∀ᵐ ω ∂μ, -‖f‖ ≤ f ω := by
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with ω hω
  have hnorm : ‖f‖ = lpNorm (f : Ω → ℝ) ∞ μ := by rw [Lp.norm_def, toReal_eLpNorm]
  have habs : |f ω| ≤ ‖f‖ := (Real.norm_eq_abs _ ▸ hω).trans_eq hnorm.symm
  exact (abs_le.mp habs).1

private lemma coeFn_bddUnder_le {μ : Measure Ω} (f : Lp ℝ ∞ μ) :
    Filter.IsBoundedUnder (· ≤ ·) (ae μ) (f : Ω → ℝ) :=
  ⟨‖f‖, ae_coeFn_le_norm f⟩

private lemma coeFn_bddUnder_ge {μ : Measure Ω} (f : Lp ℝ ∞ μ) :
    Filter.IsBoundedUnder (· ≥ ·) (ae μ) (f : Ω → ℝ) :=
  ⟨-‖f‖, ae_neg_norm_le_coeFn f⟩

/-- `essSupRisk μ` is a convex risk measure on `Lp ℝ ∞ μ` whenever `μ` is finite and nonzero. -/
theorem isConvexRiskMeasure_essSupRisk {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ] :
    IsConvexRiskMeasure (Lp.const ∞ μ (1 : ℝ)) (essSupRisk μ) := by
  rw [isConvexRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  · exact essSup_mono_ae ((Lp.coeFn_le f g).mpr hfg)
      (coeFn_bddUnder_ge f).isCoboundedUnder_le (coeFn_bddUnder_le g)
  · have hae : (⇑(f + c • Lp.const ∞ μ (1 : ℝ)) : Ω → ℝ) =ᵐ[μ] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const ∞ μ (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const ∞ μ (1 : ℝ)), Lp.coeFn_const ∞ μ (1 : ℝ)] with
          ω hadd hsmul hconst
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [essSupRisk_apply, essSupRisk_apply, essSup_congr_ae hae]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_ ?_
      · filter_upwards [ae_le_essSup (coeFn_bddUnder_le f)] with ω hω
        exact add_le_add hω le_rfl
      · refine Filter.IsBoundedUnder.isCoboundedUnder_le ⟨-‖f‖ + c, ?_⟩
        rw [Filter.eventually_map]
        filter_upwards [ae_neg_norm_le_coeFn f] with ω hω
        exact add_le_add hω le_rfl
    · have hle : essSup (f : Ω → ℝ) μ ≤ essSup (fun ω ↦ f ω + c) μ - c := by
        refine essSup_le_of_ae_le _ ?_ (coeFn_bddUnder_ge f).isCoboundedUnder_le
        have hbd_fc : Filter.IsBoundedUnder (· ≤ ·) (ae μ) (fun ω ↦ f ω + c) := by
          refine ⟨‖f‖ + c, ?_⟩
          rw [Filter.eventually_map]
          filter_upwards [ae_coeFn_le_norm f] with ω hω
          exact add_le_add hω le_rfl
        filter_upwards [ae_le_essSup hbd_fc] with ω hω
        linarith
      linarith
  · have hae : (⇑(a • f + b • g) : Ω → ℝ) =ᵐ[μ] fun ω ↦ a * f ω + b * g ω := by
      filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f, Lp.coeFn_smul b g] with
        ω hadd hsf hsg
      rw [hadd, Pi.add_apply, hsf, hsg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [essSupRisk_apply, essSupRisk_apply, essSupRisk_apply, essSup_congr_ae hae, smul_eq_mul,
      smul_eq_mul]
    refine essSup_le_of_ae_le _ ?_ ?_
    · filter_upwards [ae_le_essSup (coeFn_bddUnder_le f),
        ae_le_essSup (coeFn_bddUnder_le g)] with ω hωf hωg
      exact add_le_add (mul_le_mul_of_nonneg_left hωf ha) (mul_le_mul_of_nonneg_left hωg hb)
    · refine Filter.IsBoundedUnder.isCoboundedUnder_le ⟨a * (-‖f‖) + b * (-‖g‖), ?_⟩
      rw [Filter.eventually_map]
      filter_upwards [ae_neg_norm_le_coeFn f, ae_neg_norm_le_coeFn g] with ω hωf hωg
      exact add_le_add (mul_le_mul_of_nonneg_left hωf ha) (mul_le_mul_of_nonneg_left hωg hb)

/-- `essSupRisk μ` is continuous from below on `Lp ℝ ∞ μ`. -/
theorem isContinuousFromBelowLp_essSupRisk {μ : Measure Ω} [IsFiniteMeasure μ] [NeZero μ] :
    IsContinuousFromBelowLp μ (essSupRisk μ) := by
  intro f g hmono hlim
  have hle_g : ∀ n : ℕ, f n ≤ g := by
    intro n
    rw [← Lp.coeFn_le]
    have hae_mono : ∀ᵐ ω ∂μ, ∀ m : ℕ, n ≤ m → f n ω ≤ f m ω := by
      rw [ae_all_iff]
      intro m
      by_cases hnm : n ≤ m
      · filter_upwards [(Lp.coeFn_le (f n) (f m)).mpr (hmono hnm)] with ω hω _
        exact hω
      · exact ae_of_all _ fun _ h ↦ absurd h hnm
    filter_upwards [hae_mono, hlim] with ω hω hω_lim
    exact ge_of_tendsto hω_lim (eventually_atTop.mpr ⟨n, fun m hm ↦ hω m hm⟩)
  have hmono_ess : Monotone (fun n ↦ essSupRisk μ (f n)) :=
    fun n m hnm ↦ (isConvexRiskMeasure_essSupRisk (μ := μ)).monotone (hmono hnm)
  have hbdd_ess : BddAbove (Set.range fun n ↦ essSupRisk μ (f n)) :=
    ⟨essSupRisk μ g, by
      rintro _ ⟨n, rfl⟩
      exact (isConvexRiskMeasure_essSupRisk (μ := μ)).monotone (hle_g n)⟩
  let S : ℝ := ⨆ n : ℕ, essSupRisk μ (f n)
  have hS_le : S ≤ essSupRisk μ g :=
    ciSup_le fun n ↦ (isConvexRiskMeasure_essSupRisk (μ := μ)).monotone (hle_g n)
  have h_ae_le_S : ∀ᵐ ω ∂μ, ∀ n : ℕ, f n ω ≤ S := by
    rw [ae_all_iff]
    intro n
    filter_upwards [ae_le_essSup (coeFn_bddUnder_le (f n))] with ω hω
    exact hω.trans (le_ciSup hbdd_ess n)
  have hg_le_S : essSupRisk μ g ≤ S := by
    refine essSup_le_of_ae_le S ?_ (coeFn_bddUnder_ge g).isCoboundedUnder_le
    filter_upwards [h_ae_le_S, hlim] with ω hω hω_lim
    exact le_of_tendsto hω_lim (Eventually.of_forall hω)
  have hS_eq : S = essSupRisk μ g := le_antisymm hS_le hg_le_S
  rw [← hS_eq]
  exact tendsto_atTop_ciSup hmono_ess hbdd_ess

/-- On `[IsProbabilityMeasure ν]` with `ν ≪ μ`, the convex conjugate of `essSupRisk μ` is `0`. -/
theorem convexConjugateProb_essSupRisk {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω} [IsProbabilityMeasure ν] (hν : ν ≪ μ) :
    convexConjugateProb μ (essSupRisk μ) ν = 0 := by
  have h0 : essSupRisk μ 0 = 0 := by
    rw [essSupRisk_apply, essSup_congr_ae (Lp.coeFn_zero ℝ ∞ μ)]
    exact essSup_const' (0 : ℝ)
  refine le_antisymm (sSup_le ?_) (nonneg_convexConjugateProb_of_map_zero hν h0)
  rintro _ ⟨f, rfl⟩
  have hle : ∫ ω, f ω ∂ν ≤ essSupRisk μ f := by
    have hae : (f : Ω → ℝ) ≤ᵐ[ν] fun _ ↦ essSupRisk μ f :=
      Filter.Eventually.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr hν)
        (ae_le_essSup (coeFn_bddUnder_le f))
    simpa [integral_const] using
      integral_mono_ae (integrable_coeFn_of_ac hν f) (integrable_const _) hae
  rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  linarith

/-- Non-vacuity witness on `([0, 1], volume.restrict (Set.Icc 0 1))`: `essSupRisk` satisfies
both `IsConvexRiskMeasure` and `IsContinuousFromBelowLp` (hence the Föllmer–Schied theorem). -/
theorem exists_isConvexRiskMeasure_isContinuousFromBelowLp_Icc :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ (_ : IsProbabilityMeasure μ) (ρ : Lp ℝ ∞ μ → ℝ),
      IsConvexRiskMeasure (Lp.const ∞ μ (1 : ℝ)) ρ ∧ IsContinuousFromBelowLp μ ρ := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  exact ⟨hprob, essSupRisk μ, isConvexRiskMeasure_essSupRisk, isContinuousFromBelowLp_essSupRisk⟩

end EssSupWitness

section GeometricSharpnessWitness

/-- Geometric probability measure on `ℕ` assigning weight `2 ^ (-(n + 1))` to each `n : ℕ`. -/
noncomputable def natGeomMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n

/-- Definitional equality for `ProbabilityTheory.natGeomMeasure`. -/
lemma natGeomMeasure_def :
    natGeomMeasure = Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n := by
  rfl

/-- `ProbabilityTheory.natGeomMeasure` is a probability measure on `ℕ`. -/
theorem isProbabilityMeasure_natGeomMeasure : IsProbabilityMeasure natGeomMeasure := by
  refine ⟨?_⟩
  rw [natGeomMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.tsum_geometric_add_one,
    ENNReal.one_sub_inv_two]
  exact ENNReal.mul_inv_cancel (by simp) (by simp)

/-- Every singleton `{n}` has strictly positive `natGeomMeasure`-mass. -/
theorem natGeomMeasure_singleton_ne_zero (n : ℕ) : natGeomMeasure {n} ≠ 0 := by
  rw [natGeomMeasure_def, Measure.sum_apply _ (measurableSet_singleton n)]
  have hge : (2 : ℝ≥0∞)⁻¹ ^ (n + 1) ≤
      ∑' k : ℕ, (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac k) {n} := by
    have hterm : (((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac n) {n} = (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
      simp
    exact hterm ▸ le_tsum
      (fun k : ℕ ↦ (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac k) {n}) n
  have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  exact (lt_of_lt_of_le hpos hge).ne'

private lemma ae_natGeomMeasure_eq_top : ae natGeomMeasure = ⊤ :=
  ae_eq_top.mpr natGeomMeasure_singleton_ne_zero

private lemma ae_natGeom_iff {p : ℕ → Prop} :
    (∀ᵐ n ∂natGeomMeasure, p n) ↔ ∀ n : ℕ, p n := by
  rw [ae_natGeomMeasure_eq_top, Filter.eventually_top]

private lemma ae_eq_natGeom_iff {f g : ℕ → ℝ} : f =ᵐ[natGeomMeasure] g ↔ f = g := by
  rw [Filter.EventuallyEq, ae_natGeom_iff, funext_iff]

private lemma ae_le_natGeom_iff {f g : ℕ → ℝ} :
    f ≤ᵐ[natGeomMeasure] g ↔ ∀ n : ℕ, f n ≤ g n := by
  rw [Filter.EventuallyLE, ae_natGeom_iff]

private lemma coeFn_bdd_natGeom (f : Lp ℝ ∞ natGeomMeasure) : ∀ n : ℕ, |f n| ≤ ‖f‖ := by
  have hae : ∀ᵐ n ∂natGeomMeasure, |f n| ≤ ‖f‖ := by
    filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp f)] with n hn
    have hnorm : ‖f‖ = lpNorm (f : ℕ → ℝ) ∞ natGeomMeasure := by
      rw [Lp.norm_def, toReal_eLpNorm]
    exact (Real.norm_eq_abs _ ▸ hn).trans_eq hnorm.symm
  exact ae_natGeom_iff.mp hae

/-- Asymptotic upper-tail functional `lim sup_{n → ∞} f(n)` on `Lp ℝ ∞ natGeomMeasure`. -/
noncomputable def essLimsup (f : Lp ℝ ∞ natGeomMeasure) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ f n) Filter.atTop

/-- Definitional equality for `ProbabilityTheory.essLimsup`. -/
lemma essLimsup_def :
    essLimsup = fun f : Lp ℝ ∞ natGeomMeasure ↦ Filter.limsup (fun n : ℕ ↦ f n) Filter.atTop := by
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.essLimsup`. -/
@[simp] lemma essLimsup_apply (f : Lp ℝ ∞ natGeomMeasure) :
    essLimsup f = Filter.limsup (fun n : ℕ ↦ f n) Filter.atTop := by
  rfl

/-- Tail-supremum representation `essLimsup f = ⨅ k, ⨆ m, f (k + m)`. -/
theorem essLimsup_eq_iInf_iSup (f : Lp ℝ ∞ natGeomMeasure) :
    essLimsup f = ⨅ k : ℕ, ⨆ m : ℕ, f (k + m) := by
  have hbdd_sup : ∀ k : ℕ, BddAbove (Set.range fun m : ℕ ↦ f (k + m)) := fun k ↦
    ⟨‖f‖, by rintro _ ⟨m, rfl⟩; exact (abs_le.mp (coeFn_bdd_natGeom f (k + m))).2⟩
  have hbdd_inf : BddBelow (Set.range fun k : ℕ ↦ ⨆ m : ℕ, f (k + m)) :=
    ⟨-‖f‖, by
      rintro _ ⟨k, rfl⟩
      exact (abs_le.mp (coeFn_bdd_natGeom f (k + 0))).1.trans (le_ciSup (hbdd_sup k) 0)⟩
  have hf_cob : atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ f n) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := -‖f‖) fun n ↦
      (abs_le.mp (coeFn_bdd_natGeom f n)).1
  have hf_bdd : atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ f n) :=
    Filter.isBoundedUnder_of ⟨‖f‖, fun n ↦ (abs_le.mp (coeFn_bdd_natGeom f n)).2⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun k ↦ limsup_le_of_le hf_cob ?_
    refine eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩
    have hnk : k + (n - k) = n := by omega
    simpa only [hnk] using le_ciSup (hbdd_sup k) (n - k)
  · refine le_limsup_of_le hf_bdd fun a ha ↦ ?_
    obtain ⟨k, hk⟩ := eventually_atTop.mp ha
    exact (ciInf_le hbdd_inf k).trans (ciSup_le fun m ↦ hk (k + m) (Nat.le_add_right k m))

/-- `essLimsup` is a convex risk measure on `Lp ℝ ∞ natGeomMeasure`. -/
theorem isConvexRiskMeasure_essLimsup :
    let _ := isProbabilityMeasure_natGeomMeasure
    IsConvexRiskMeasure (Lp.const ∞ natGeomMeasure (1 : ℝ)) essLimsup := by
  let _ := isProbabilityMeasure_natGeomMeasure
  have hb_above : ∀ f : Lp ℝ ∞ natGeomMeasure,
      atTop.IsBoundedUnder (· ≤ ·) (fun n : ℕ ↦ f n) :=
    fun f ↦ Filter.isBoundedUnder_of ⟨‖f‖, fun n ↦ (abs_le.mp (coeFn_bdd_natGeom f n)).2⟩
  have hb_below : ∀ f : Lp ℝ ∞ natGeomMeasure,
      atTop.IsCoboundedUnder (· ≤ ·) (fun n : ℕ ↦ f n) :=
    fun f ↦ Filter.isCoboundedUnder_le_of_le atTop (x := -‖f‖) fun n ↦
      (abs_le.mp (coeFn_bdd_natGeom f n)).1
  rw [isConvexRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ ?_, fun f c ↦ ?_⟩, convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  · have hae : ∀ n : ℕ, f n ≤ g n := ae_le_natGeom_iff.mp ((Lp.coeFn_le f g).mpr hfg)
    exact limsup_le_limsup (Eventually.of_forall hae) (hb_below f) (hb_above g)
  · have hae : (⇑(f + c • Lp.const ∞ natGeomMeasure (1 : ℝ)) : ℕ → ℝ) = fun n ↦ f n + c := by
      refine ae_eq_natGeom_iff.mp ?_
      filter_upwards [Lp.coeFn_add f (c • Lp.const ∞ natGeomMeasure (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const ∞ natGeomMeasure (1 : ℝ)),
        Lp.coeFn_const ∞ natGeomMeasure (1 : ℝ)] with n hadd hsmul hconst
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul,
        mul_one]
    rw [essLimsup_apply, essLimsup_apply, hae]
    exact ((OrderIso.addRight c).limsup_apply (hb_above f) (hb_below f)
      (Filter.isBoundedUnder_of ⟨‖f‖ + c, fun n ↦ by
        dsimp [OrderIso.addRight]
        exact add_le_add (abs_le.mp (coeFn_bdd_natGeom f n)).2 le_rfl⟩)
      (Filter.isCoboundedUnder_le_of_le atTop (x := -‖f‖ + c) fun n ↦ by
        dsimp [OrderIso.addRight]
        exact add_le_add (abs_le.mp (coeFn_bdd_natGeom f n)).1 le_rfl)).symm
  · have hae : (⇑(a • f + b • g) : ℕ → ℝ) = fun n ↦ a * f n + b * g n := by
      refine ae_eq_natGeom_iff.mp ?_
      filter_upwards [Lp.coeFn_add (a • f) (b • g), Lp.coeFn_smul a f,
        Lp.coeFn_smul b g] with n hadd hsf hsg
      rw [hadd, Pi.add_apply, hsf, hsg, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [essLimsup_apply, essLimsup_apply, essLimsup_apply, hae, smul_eq_mul, smul_eq_mul]
    have hsmul : ∀ (t : ℝ) (_ : 0 ≤ t) (h : Lp ℝ ∞ natGeomMeasure),
        Filter.limsup (fun n ↦ t * h n) atTop = t * Filter.limsup (fun n ↦ h n) atTop := by
      intro t ht h
      rcases ht.eq_or_lt with rfl | ht_pos
      · simp [limsup_const]
      · let iso : ℝ ≃o ℝ :=
          { toFun := fun x ↦ t * x
            invFun := fun x ↦ t⁻¹ * x
            left_inv := fun x ↦ by simp [ht_pos.ne']
            right_inv := fun x ↦ by simp [ht_pos.ne']
            map_rel_iff' := by
              intro x y
              exact mul_le_mul_iff_right₀ ht_pos }
        exact (iso.limsup_apply (hb_above h) (hb_below h)
          (Filter.isBoundedUnder_of ⟨t * ‖h‖, fun n ↦ by
            dsimp [iso]
            exact mul_le_mul_of_nonneg_left (abs_le.mp (coeFn_bdd_natGeom h n)).2 ht⟩)
          (Filter.isCoboundedUnder_le_of_le atTop (x := t * (-‖h‖)) fun n ↦ by
            dsimp [iso]
            exact mul_le_mul_of_nonneg_left (abs_le.mp (coeFn_bdd_natGeom h n)).1 ht)).symm
    have ha_ge : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ a * f n) :=
      Filter.isBoundedUnder_of ⟨a * (-‖f‖), fun n ↦
        mul_le_mul_of_nonneg_left (abs_le.mp (coeFn_bdd_natGeom f n)).1 ha⟩
    have ha_ab : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ a * f n) :=
      Filter.isBoundedUnder_of ⟨a * ‖f‖, fun n ↦
        mul_le_mul_of_nonneg_left (abs_le.mp (coeFn_bdd_natGeom f n)).2 ha⟩
    have hb_cob : atTop.IsCoboundedUnder (· ≤ ·) (fun n ↦ b * g n) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := b * (-‖g‖)) fun n ↦
        mul_le_mul_of_nonneg_left (abs_le.mp (coeFn_bdd_natGeom g n)).1 hb
    have hb_ab : atTop.IsBoundedUnder (· ≤ ·) (fun n ↦ b * g n) :=
      Filter.isBoundedUnder_of ⟨b * ‖g‖, fun n ↦
        mul_le_mul_of_nonneg_left (abs_le.mp (coeFn_bdd_natGeom g n)).2 hb⟩
    exact (limsup_add_le ha_ge ha_ab hb_cob hb_ab).trans_eq (by
      rw [hsmul a ha f, hsmul b hb g])

private noncomputable def truncIndicatorLp (k : ℕ) : Lp ℝ ∞ natGeomMeasure :=
  indicatorConstLp ∞ (measurableSet_Iio : MeasurableSet (Set.Iio k))
    (by
      let _ := isProbabilityMeasure_natGeomMeasure
      exact measure_ne_top _ _) (1 : ℝ)

private lemma truncIndicatorLp_apply (k n : ℕ) :
    truncIndicatorLp k n = if n < k then (1 : ℝ) else 0 := by
  have heq : (truncIndicatorLp k : ℕ → ℝ) = (Set.Iio k).indicator (1 : ℕ → ℝ) :=
    ae_eq_natGeom_iff.mp indicatorConstLp_coeFn
  rw [heq]
  by_cases hn : n < k <;> simp [hn]

/-- `essLimsup` fails continuity from below on `Lp ℝ ∞ natGeomMeasure`. -/
theorem not_isContinuousFromBelowLp_essLimsup :
    ¬ IsContinuousFromBelowLp natGeomMeasure essLimsup := by
  let _ := isProbabilityMeasure_natGeomMeasure
  intro hcont
  let f : ℕ → Lp ℝ ∞ natGeomMeasure := truncIndicatorLp
  let g : Lp ℝ ∞ natGeomMeasure := Lp.const ∞ natGeomMeasure (1 : ℝ)
  have hg_fn : (g : ℕ → ℝ) = fun _ ↦ 1 :=
    ae_eq_natGeom_iff.mp (Lp.coeFn_const ∞ natGeomMeasure (1 : ℝ))
  have hmono : Monotone f := by
    intro k₁ k₂ hk
    rw [← Lp.coeFn_le, ae_le_natGeom_iff]
    intro n
    change truncIndicatorLp k₁ n ≤ truncIndicatorLp k₂ n
    rw [truncIndicatorLp_apply, truncIndicatorLp_apply]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (lt_of_lt_of_le h1 hk) h2
    · exact zero_le_one
    · exact le_rfl
  have hlim : ∀ᵐ n ∂natGeomMeasure, Tendsto (fun k ↦ f k n) atTop (𝓝 (g n)) := by
    rw [ae_natGeom_iff]
    intro n
    rw [hg_fn]
    refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ ?_
    change truncIndicatorLp k n = 1
    rw [truncIndicatorLp_apply, ite_eq_left_iff.mpr (by omega)]
  have htend := hcont f g hmono hlim
  have hf0 : ∀ k : ℕ, essLimsup (f k) = 0 := by
    intro k
    rw [essLimsup_apply]
    have hev : ∀ᶠ n in atTop, f k n = 0 := eventually_atTop.mpr ⟨k, fun n hn ↦ by
      change truncIndicatorLp k n = 0
      rw [truncIndicatorLp_apply, ite_eq_right_iff.mpr (by omega)]⟩
    exact (limsup_congr hev).trans (limsup_const 0)
  have hg1 : essLimsup g = 1 := by
    rw [essLimsup_apply, hg_fn, limsup_const]
  have htend0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hf0, hg1] using htend
  exact zero_ne_one (tendsto_nhds_unique (tendsto_const_nhds (x := (0 : ℝ))) htend0)

/-- `essLimsup` also fails the Fatou property on `Lp ℝ ∞ natGeomMeasure`. -/
theorem not_isFatouLp_essLimsup : ¬ IsFatouLp natGeomMeasure essLimsup := by
  let _ := isProbabilityMeasure_natGeomMeasure
  intro hfatou
  let f : ℕ → Lp ℝ ∞ natGeomMeasure := truncIndicatorLp
  let g : Lp ℝ ∞ natGeomMeasure := Lp.const ∞ natGeomMeasure (1 : ℝ)
  have hg_fn : (g : ℕ → ℝ) = fun _ ↦ 1 :=
    ae_eq_natGeom_iff.mp (Lp.coeFn_const ∞ natGeomMeasure (1 : ℝ))
  have hbdd : ∀ k : ℕ, ‖f k‖ ≤ 1 := by
    intro k
    simpa [f, truncIndicatorLp] using norm_indicatorConstLp_le (p := ∞) (μ := natGeomMeasure)
      (hs := measurableSet_Iio) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
  have hlim : ∀ᵐ n ∂natGeomMeasure, Tendsto (fun k ↦ f k n) atTop (𝓝 (g n)) := by
    rw [ae_natGeom_iff]
    intro n
    rw [hg_fn]
    refine tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk ↦ ?_
    change truncIndicatorLp k n = 1
    rw [truncIndicatorLp_apply, ite_eq_left_iff.mpr (by omega)]
  have hf0 : ∀ k : ℕ, essLimsup (f k) ≤ 0 := by
    intro k
    rw [essLimsup_apply]
    have hev : ∀ᶠ n in atTop, f k n = 0 := eventually_atTop.mpr ⟨k, fun n hn ↦ by
      change truncIndicatorLp k n = 0
      rw [truncIndicatorLp_apply, ite_eq_right_iff.mpr (by omega)]⟩
    exact ((limsup_congr hev).trans (limsup_const 0)).le
  have hle := hfatou f g 1 hbdd hlim 0 hf0
  have hg1 : essLimsup g = 1 := by
    rw [essLimsup_apply, hg_fn, limsup_const]
  linarith

/-- For every measure `ν` on `ℕ` (in particular every `ν ≪ natGeomMeasure`), the convex conjugate
of `essLimsup` is `⊤`. -/
theorem convexConjugateProb_essLimsup_eq_top (ν : Measure ℕ) :
    convexConjugateProb natGeomMeasure essLimsup ν = ⊤ := by
  let _ := isProbabilityMeasure_natGeomMeasure
  refine eq_top_of_forall_coe_le_ereal fun B ↦ ?_
  by_cases hpos : ∃ n₀ : ℕ, 0 < ν {n₀} ∧ ν {n₀} < ⊤
  · obtain ⟨n₀, hν_pos, hν_top⟩ := hpos
    have hν_real_pos : 0 < ν.real {n₀} := ENNReal.toReal_pos hν_pos.ne' hν_top.ne
    obtain ⟨k, hk⟩ := exists_nat_gt (B / ν.real {n₀})
    let f : Lp ℝ ∞ natGeomMeasure :=
      (k : ℝ) • indicatorConstLp ∞ (measurableSet_singleton n₀) (measure_ne_top _ _) (1 : ℝ)
    have hf_ae : (f : ℕ → ℝ) = Set.indicator {n₀} (fun _ ↦ (k : ℝ)) := by
      refine ae_eq_natGeom_iff.mp ?_
      filter_upwards [Lp.coeFn_smul (k : ℝ)
          (indicatorConstLp ∞ (measurableSet_singleton n₀) (measure_ne_top _ _) (1 : ℝ)),
        indicatorConstLp_coeFn (p := ∞) (hs := measurableSet_singleton n₀)
          (hμs := measure_ne_top natGeomMeasure {n₀}) (c := (1 : ℝ))] with n hsmul hind
      rw [hsmul, Pi.smul_apply, hind, smul_eq_mul]
      by_cases hn : n = n₀ <;> simp [hn]
    have hint : ∫ n, f n ∂ν = (k : ℝ) * ν.real {n₀} := by
      rw [hf_ae, integral_indicator (measurableSet_singleton n₀), setIntegral_const, smul_eq_mul,
        mul_comm]
    have htail : essLimsup f = 0 := by
      rw [essLimsup_apply]
      have hev : ∀ᶠ n in atTop, f n = 0 := eventually_atTop.mpr ⟨n₀ + 1, fun n hn ↦ by
        rw [hf_ae, Set.indicator_of_notMem (by simp; omega)]⟩
      exact (limsup_congr hev).trans (limsup_const 0)
    have hgt : (B : EReal) < ((∫ n, f n ∂ν : ℝ) : EReal) - ((essLimsup f : ℝ) : EReal) := by
      rw [hint, htail, EReal.coe_zero, sub_zero, EReal.coe_lt_coe_iff]
      rwa [div_lt_iff₀ hν_real_pos] at hk
    exact hgt.le.trans (integral_sub_le_convexConjugateProb natGeomMeasure essLimsup ν f)
  · push Not at hpos
    obtain ⟨k, hk⟩ := exists_nat_gt (max B 0)
    have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt (le_max_right B 0) hk
    let f : Lp ℝ ∞ natGeomMeasure := (-(k : ℝ)) • Lp.const ∞ natGeomMeasure (1 : ℝ)
    have hf_ae : (f : ℕ → ℝ) = fun _ ↦ -(k : ℝ) := by
      refine ae_eq_natGeom_iff.mp ?_
      filter_upwards [Lp.coeFn_smul (-(k : ℝ)) (Lp.const ∞ natGeomMeasure (1 : ℝ)),
        Lp.coeFn_const ∞ natGeomMeasure (1 : ℝ)] with n hsmul hconst
      rw [hsmul, Pi.smul_apply, hconst, Function.const_apply, smul_eq_mul, mul_one]
    have hint : ∫ n, f n ∂ν = 0 := by
      by_cases hν0 : ν = 0
      · simp [hν0]
      · have hν_univ : ν Set.univ = ⊤ := by
          by_contra hlt
          let hfin : IsFiniteMeasure ν := ⟨Ne.lt_top hlt⟩
          have hsum : ∑' n : ℕ, ν {n} = ν Set.univ := by
            rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
              (fun n ↦ measurableSet_singleton n), Set.iUnion_of_singleton]
          have hzero : ∀ n : ℕ, ν {n} = 0 := fun n ↦ by
            by_contra hn0
            exact (hpos n (pos_iff_ne_zero.mpr hn0)).not_gt (measure_lt_top ν {n})
          simp_rw [hzero, tsum_zero] at hsum
          exact hν0 (Measure.measure_univ_eq_zero.mp hsum.symm)
        have hnotint : ¬ Integrable (f : ℕ → ℝ) ν := by
          intro hint_f
          have hcon : Integrable (fun _ : ℕ ↦ -(k : ℝ)) ν := by rwa [← hf_ae]
          rw [integrable_const_iff] at hcon
          rcases hcon with h | h
          · exact absurd h (neg_ne_zero.mpr hk_pos.ne')
          · exact absurd h.measure_univ_lt_top hν_univ.not_lt
        rw [integral_undef hnotint]
    have htail : essLimsup f = -(k : ℝ) := by
      rw [essLimsup_apply, hf_ae, limsup_const]
    have hgt : (B : EReal) < ((∫ n, f n ∂ν : ℝ) : EReal) - ((essLimsup f : ℝ) : EReal) := by
      rw [hint, htail, EReal.coe_zero, zero_sub, ← EReal.coe_neg, neg_neg, EReal.coe_lt_coe_iff]
      exact (le_max_left B 0).trans_lt hk
    exact hgt.le.trans (integral_sub_le_convexConjugateProb natGeomMeasure essLimsup ν f)

/-- Consequently, the Föllmer–Schied dual supremum for `essLimsup` collapses to `⊥` for every
`f₀ : Lp ℝ ∞ natGeomMeasure`, strictly below `essLimsup f₀`. -/
theorem sSup_duality_essLimsup_eq_bot (f₀ : Lp ℝ ∞ natGeomMeasure) :
    sSup {((∫ ω, f₀ ω ∂ν : ℝ) : EReal) - convexConjugateProb natGeomMeasure essLimsup ν |
      (ν : Measure ℕ) (_ : IsProbabilityMeasure ν) (_ : ν ≪ natGeomMeasure)} = ⊥ := by
  refine le_bot_iff.mp (sSup_le ?_)
  rintro _ ⟨ν, _, _, rfl⟩
  rw [convexConjugateProb_essLimsup_eq_top ν, EReal.sub_top]

end GeometricSharpnessWitness

end NonVacuityAndSharpness

end ProbabilityTheory
