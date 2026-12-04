module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.SelfImprovement
public import PaperLib.Analysis.HarmonicAnalysis.NonDoublingBMO
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation

import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.PowerWeights
import TauCeti.MeasureTheory.Integral.Average

/-!
# Weighted Bounded Mean Oscillation and Muckenhoupt–Wheeden Equivalence

This module develops the real-variable theory of weighted bounded mean oscillation (`BMO(w)`) for
Muckenhoupt weights $w \in A_\infty(\mathrm{d}x)$ (and $w \in A_p(\mathrm{d}x)$,
$1 \le p < \infty$) together with general oscillation equivalences and dyadic ball-average drift
bounds, under standard Lean axioms. Weighted `BMO` with density $w$ is represented directly on the
canonical carrier `TauCeti.MemBMO b (volume.withDensity w)` with seminorm
`TauCeti.bmoSeminorm b (volume.withDensity w)`.

We establish:

1. **Infimal-constant oscillation equivalence** on arbitrary pseudometric measure spaces:
   `infOscillationSeminorm` satisfies
   `infOscillationSeminorm f μ ≤ TauCeti.bmoSeminorm f μ ≤ 2 * infOscillationSeminorm f μ`;
2. **Concentric dyadic ball-average drift bounds** on finite-dimensional real normed spaces with
   additive Haar measure:
   `‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) - ⨍ y in ball c r, b y ∂μ‖ₑ ≤
   k * 2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ`;
3. **Open-ball John–Nirenberg exponential tail and $L^p$-oscillation equivalence** (`1 ≤ p < ∞`)
   on `(ι → ℝ)` for every locally finite hyperplane-null measure $\mu$ (in particular both
   Lebesgue measure and $w\,\mathrm{d}x$);
4. **Muckenhoupt–Wheeden weighted `BMO` equivalence** for $w \in A_\infty(\mathrm{d}x)$ on
   `(ι → ℝ)`: mutual absolute continuity and local finiteness of `volume.withDensity w`,
   two-sided equivalence `TauCeti.MemBMO b (volume.withDensity w) ↔ TauCeti.MemBMO b volume` and
   two-sided seminorm bounds, quantitative control of weighted-minus-unweighted ball averages
   `‖b_{B, w} - b_B‖ₑ ≤ C * TauCeti.bmoSeminorm b volume`, and higher weighted $L^q(w)$
   oscillation bounds;
5. **Nontrivial witnesses on `Fin 1 → ℝ`**: the unbounded function `x ↦ Real.log (1 + |x 0|)`
   belongs to weighted `BMO(w)` for the non-constant unbounded Muckenhoupt weight
   `x ↦ |x 0| ^ (-1 / 2)`, whereas the coordinate function `x ↦ x 0` belongs to `BMO(w)` for no
   $w \in A_\infty(\mathrm{d}x)$.

## Main declarations

* `MeasureTheory.infOscillationSeminorm`,
  `MeasureTheory.infOscillationSeminorm_le_bmoSeminorm`,
  `MeasureTheory.bmoSeminorm_le_two_mul_infOscillationSeminorm`,
  `MeasureTheory.memBMO_iff_infOscillationSeminorm_lt_top`: infimal-constant oscillation seminorm
  and its two-sided equivalence with `TauCeti.bmoSeminorm`.
* `MeasureTheory.enorm_setAverage_ball_two_pow_sub_setAverage_ball_le`,
  `MeasureTheory.norm_setAverage_ball_two_pow_sub_setAverage_ball_le`: concentric dyadic
  ball-average step bounds.
* `MeasureTheory.pBMOSeminorm`, `MeasureTheory.bmoSeminorm_le_pBMOSeminorm`,
  `MeasureTheory.measure_lt_norm_sub_setAverage_ball_le`,
  `MeasureTheory.exists_setLAverage_enorm_sub_setAverage_ball_rpow_le`,
  `MeasureTheory.exists_pBMOSeminorm_le_bmoSeminorm`,
  `MeasureTheory.memBMO_iff_pBMOSeminorm_lt_top`: open-ball John–Nirenberg exponential decay and
  $L^p$-oscillation equivalence.
* `MeasureTheory.IsMuckenhouptWeight.isLocallyFiniteMeasure_withDensity`,
  `MeasureTheory.IsMuckenhouptInfty.isLocallyFiniteMeasure_withDensity`,
  `MeasureTheory.IsMuckenhouptInfty.exists_enorm_setAverage_withDensity_sub_le`,
  `MeasureTheory.IsMuckenhouptInfty.exists_bmoSeminorm_withDensity_le`,
  `MeasureTheory.IsMuckenhouptInfty.exists_bmoSeminorm_le_withDensity`,
  `MeasureTheory.IsMuckenhouptInfty.exists_setLAverage_sub_withDensity_rpow_le`,
  `MeasureTheory.IsMuckenhouptInfty.memBMO_withDensity_iff`: Muckenhoupt–Wheeden weighted `BMO`
  equivalence and weighted oscillation bounds.
* `MeasureTheory.memBMO_log_one_add_abs_fin_one`,
  `MeasureTheory.IsMuckenhouptInfty.not_memBMO_coord_withDensity`,
  `MeasureTheory.exists_unbounded_memBMO_withDensity_fin_one`: nontrivial positive and negative
  weighted `BMO` witnesses.
-/

public section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Infimal-Constant Oscillation Seminorm on Pseudometric Measure Spaces -/

section InfOscillation

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]

/-- The **infimal-constant oscillation seminorm** of `f : X → F` with respect to `μ`: the supremum
over all open balls `ball c r` of `⨅ a : F, ⨍⁻ y in ball c r, ‖f y - a‖ₑ ∂μ`. -/
noncomputable def infOscillationSeminorm (f : X → F) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ), ⨅ a : F, ⨍⁻ y in ball c r, ‖f y - a‖ₑ ∂μ

theorem infOscillationSeminorm_def (f : X → F) (μ : Measure X) :
    infOscillationSeminorm f μ =
      ⨆ (c : X) (r : ℝ), ⨅ a : F, ⨍⁻ y in ball c r, ‖f y - a‖ₑ ∂μ := by
  rfl

@[simp, grind =]
theorem infOscillationSeminorm_le_iff {f : X → F} {μ : Measure X} {M : ℝ≥0∞} :
    infOscillationSeminorm f μ ≤ M ↔
      ∀ (c : X) (r : ℝ), (⨅ a : F, ⨍⁻ y in ball c r, ‖f y - a‖ₑ ∂μ) ≤ M :=
  iSup₂_le_iff

/-- On any open ball, the infimal mean oscillation is bounded by `infOscillationSeminorm f μ`. -/
theorem iInf_setLAverage_enorm_sub_le_infOscillationSeminorm (f : X → F) (μ : Measure X) (c : X)
    (r : ℝ) : (⨅ a : F, ⨍⁻ y in ball c r, ‖f y - a‖ₑ ∂μ) ≤ infOscillationSeminorm f μ :=
  le_iSup₂_of_le c r le_rfl

/-- Exhibiting a constant `a` with mean oscillation at most `M` on each open ball bounds
`infOscillationSeminorm f μ` by `M`. -/
theorem infOscillationSeminorm_le_of_forall {f : X → F} {μ : Measure X} {M : ℝ≥0∞}
    (h : ∀ (c : X) (r : ℝ), ∃ a : F, ⨍⁻ y in ball c r, ‖f y - a‖ₑ ∂μ ≤ M) :
    infOscillationSeminorm f μ ≤ M := by
  rw [infOscillationSeminorm_le_iff]
  intro c r
  obtain ⟨a, ha⟩ := h c r
  exact iInf_le_of_le a ha

@[simp]
theorem infOscillationSeminorm_const (b : F) (μ : Measure X) :
    infOscillationSeminorm (fun _ : X ↦ b) μ = 0 := by
  refine le_antisymm (infOscillationSeminorm_le_of_forall fun c r ↦ ⟨b, ?_⟩) zero_le
  simp

@[simp]
theorem infOscillationSeminorm_zero (μ : Measure X) :
    infOscillationSeminorm (0 : X → F) μ = 0 :=
  infOscillationSeminorm_const 0 μ

/-- Almost-everywhere equal functions have equal infimal-constant oscillation seminorm. -/
theorem infOscillationSeminorm_congr_ae {f g : X → F} {μ : Measure X} (h : f =ᵐ[μ] g) :
    infOscillationSeminorm f μ = infOscillationSeminorm g μ := by
  simp only [infOscillationSeminorm_def]
  refine iSup_congr fun c ↦ iSup_congr fun r ↦ iInf_congr fun a ↦ ?_
  rw [setLAverage_eq, setLAverage_eq]
  congr 1
  exact lintegral_congr_ae ((ae_restrict_of_ae h).mono fun x hx ↦ by dsimp only; rw [hx])

section NormedSpace

variable [NormedSpace ℝ F]

/-- `infOscillationSeminorm f μ` is bounded above by `TauCeti.bmoSeminorm f μ`, witnessed on each
ball by the ball average `⨍ z in ball c r, f z ∂μ`. -/
theorem infOscillationSeminorm_le_bmoSeminorm (f : X → F) (μ : Measure X) :
    infOscillationSeminorm f μ ≤ TauCeti.bmoSeminorm f μ :=
  infOscillationSeminorm_le_of_forall fun c r ↦
    ⟨⨍ z in ball c r, f z ∂μ, TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r⟩

variable [CompleteSpace F]

/-- **Two-sided oscillation equivalence**: for every `μ`-almost everywhere strongly measurable
`f : X → F` into a Banach space `F`,
`TauCeti.bmoSeminorm f μ ≤ 2 * infOscillationSeminorm f μ`. -/
theorem bmoSeminorm_le_two_mul_infOscillationSeminorm {f : X → F} {μ : Measure X}
    (hf : AEStronglyMeasurable f μ) :
    TauCeti.bmoSeminorm f μ ≤ 2 * infOscillationSeminorm f μ := by
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  let B := ball c r
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · simp [B, setLAverage_eq, htop]
  by_cases hfi : IntegrableOn f B μ
  · refine le_trans ?_
      (mul_le_mul_right (iInf_setLAverage_enorm_sub_le_infOscillationSeminorm f μ c r) 2)
    rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
    refine le_iInf fun a ↦ ?_
    rw [ENNReal.div_le_iff_le_mul (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), mul_comm]
    exact TauCeti.setLAverage_enorm_sub_setAverage_le hfi a
  · have htop_a : ∀ a : F, ⨍⁻ y in B, ‖f y - a‖ₑ ∂μ = ∞ :=
      TauCeti.setLAverage_enorm_sub_const_eq_top hf.restrict htop hfi
    have hiInf : (⨅ a : F, ⨍⁻ y in B, ‖f y - a‖ₑ ∂μ) = ∞ := by simp [htop_a]
    have hinf_top : infOscillationSeminorm f μ = ∞ :=
      top_unique (hiInf ▸ iInf_setLAverage_enorm_sub_le_infOscillationSeminorm f μ c r)
    rw [hinf_top, ENNReal.mul_top two_ne_zero]
    exact le_top

/-- Characterization of `TauCeti.MemBMO` via finiteness of `infOscillationSeminorm`. -/
theorem memBMO_iff_infOscillationSeminorm_lt_top [SecondCountableTopology X] {f : X → F}
    {μ : Measure X} :
    TauCeti.MemBMO f μ ↔ LocallyIntegrable f μ ∧ infOscillationSeminorm f μ < ∞ := by
  rw [TauCeti.memBMO_iff]
  refine ⟨fun ⟨hloc, hbmo⟩ ↦ ⟨hloc, (infOscillationSeminorm_le_bmoSeminorm f μ).trans_lt hbmo⟩,
    fun ⟨hloc, hinf⟩ ↦ ⟨hloc, ?_⟩⟩
  exact (bmoSeminorm_le_two_mul_infOscillationSeminorm hloc.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hinf)

end NormedSpace

end InfOscillation

/-! ### 2. Concentric Dyadic Ball-Average Drift Bound -/

section ConcentricBalls

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Concentric dyadic ball-average step bound.** On a finite-dimensional real normed space with
additive Haar measure `μ`, the averages of an almost-everywhere strongly measurable `b : E → F`
over `ball c (2 ^ k * r)` and `ball c r` differ in extended norm by at most
`k * 2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ`. -/
theorem enorm_setAverage_ball_two_pow_sub_setAverage_ball_le {b : E → F}
    (hb : AEStronglyMeasurable b μ) (c : E) (r : ℝ) (k : ℕ) :
    ‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) - ⨍ y in ball c r, b y ∂μ‖ₑ ≤
      (k : ℝ≥0∞) * 2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ := by
  rcases le_or_gt r 0 with hr | hr
  · have hkr : (2 : ℝ) ^ k * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hr
    simp [ball_eq_empty.2 hr, ball_eq_empty.2 hkr]
  have hstep : ∀ ρ : ℝ, 0 < ρ →
      ‖(⨍ y in ball c ρ, b y ∂μ) - ⨍ y in ball c (2 * ρ), b y ∂μ‖ₑ ≤
        2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ := fun ρ hρ ↦ by
    have h0 : μ (ball c ρ) ≠ 0 := (measure_ball_pos μ c hρ).ne'
    have htop : μ (ball c ρ) ≠ ∞ := measure_ball_lt_top.ne
    refine (TauCeti.enorm_setAverage_sub_le_of_subset
      (ball_subset_ball (by linarith : ρ ≤ 2 * ρ)) h0 measure_ball_lt_top.ne
      hb.restrict _).trans ?_
    rw [μ.addHaar_ball_mul_of_pos c two_pos, μ.addHaar_ball_center c,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ← μ.addHaar_ball_center c,
      ENNReal.mul_div_cancel_right h0 htop]
    gcongr
    exact TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b μ c (2 * ρ)
  induction k with
  | zero => simp
  | succ k ih =>
    have htri :
        ‖(⨍ y in ball c (2 ^ (k + 1) * r), b y ∂μ) - ⨍ y in ball c r, b y ∂μ‖ₑ ≤
          ‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) - ⨍ y in ball c (2 ^ (k + 1) * r), b y ∂μ‖ₑ +
            ‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) - ⨍ y in ball c r, b y ∂μ‖ₑ := by
      have hed := edist_triangle
        (⨍ y in ball c (2 ^ (k + 1) * r), b y ∂μ)
        (⨍ y in ball c (2 ^ k * r), b y ∂μ)
        (⨍ y in ball c r, b y ∂μ)
      simp only [eDist_eq_eNorm_sub] at hed
      rwa [eNorm_sub_rev (⨍ y in ball c (2 ^ k * r), b y ∂μ)]
    refine htri.trans ?_
    calc ‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) - ⨍ y in ball c (2 ^ (k + 1) * r), b y ∂μ‖ₑ +
            ‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) - ⨍ y in ball c r, b y ∂μ‖ₑ
        ≤ 2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ +
            (k : ℝ≥0∞) * 2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ := by
          gcongr
          rw [pow_succ, mul_comm _ (2 : ℝ), mul_assoc]
          exact hstep _ (by positivity)
      _ = ((k + 1 : ℕ) : ℝ≥0∞) * 2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ := by
          push_cast; ring

/-- Real-norm form of `enorm_setAverage_ball_two_pow_sub_setAverage_ball_le` for `b ∈ BMO(μ)`. -/
theorem norm_setAverage_ball_two_pow_sub_setAverage_ball_le {b : E → F}
    (hb : TauCeti.MemBMO b μ) (c : E) (r : ℝ) (k : ℕ) :
    ‖(⨍ y in ball c (2 ^ k * r), b y ∂μ) - ⨍ y in ball c r, b y ∂μ‖ ≤
      (k : ℝ) * 2 ^ finrank ℝ E * (TauCeti.bmoSeminorm b μ).toReal := by
  have hen := enorm_setAverage_ball_two_pow_sub_setAverage_ball_le
    hb.locallyIntegrable.aestronglyMeasurable c r k
  have hrhs_ne : (k : ℝ≥0∞) * 2 ^ finrank ℝ E * TauCeti.bmoSeminorm b μ ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top k)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) hb.bmoSeminorm_ne_top
  have hto := ENNReal.toReal_mono hrhs_ne hen
  simpa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_pow] using hto

end ConcentricBalls

/-! ### 3. Open-Ball John–Nirenberg Exponential Decay and $L^p$-Oscillation Equivalence -/

section LpOscillationGeneral

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The **$L^p$-oscillation (`BMO^p`) seminorm** of `f : X → F` with respect to `μ`: the supremum
over all open balls `ball c r` of `(⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ)`
raised to the power `1 / p`. -/
noncomputable def pBMOSeminorm (p : ℝ) (f : X → F) (μ : Measure X) : ℝ≥0∞ :=
  ⨆ (c : X) (r : ℝ), (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ (1 / p)

theorem pBMOSeminorm_def (p : ℝ) (f : X → F) (μ : Measure X) :
    pBMOSeminorm p f μ =
      ⨆ (c : X) (r : ℝ),
        (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rfl

@[simp, grind =]
theorem pBMOSeminorm_le_iff {p : ℝ} {f : X → F} {μ : Measure X} {M : ℝ≥0∞} :
    pBMOSeminorm p f μ ≤ M ↔
      ∀ (c : X) (r : ℝ),
        (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ (1 / p) ≤ M :=
  iSup₂_le_iff

/-- On any open ball, the normalized $L^p$-oscillation is at most `pBMOSeminorm p f μ`. -/
theorem rpow_setLAverage_enorm_sub_setAverage_le_pBMOSeminorm (p : ℝ) (f : X → F) (μ : Measure X)
    (c : X) (r : ℝ) :
    (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      pBMOSeminorm p f μ :=
  le_iSup₂_of_le c r le_rfl

@[simp]
theorem pBMOSeminorm_one (f : X → F) (μ : Measure X) :
    pBMOSeminorm 1 f μ = TauCeti.bmoSeminorm f μ := by
  simp only [pBMOSeminorm_def, div_one, ENNReal.rpow_one]
  exact le_antisymm (iSup₂_le fun c r ↦
    TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c r)
    (TauCeti.bmoSeminorm_le fun c r ↦ le_iSup₂_of_le c r le_rfl)

/-- **Jensen / Hölder lower bound (`1 ≤ p`)**: on any pseudometric measure space,
`TauCeti.bmoSeminorm f μ ≤ pBMOSeminorm p f μ`. -/
theorem bmoSeminorm_le_pBMOSeminorm {p : ℝ} (hp : 1 ≤ p) (f : X → F) (μ : Measure X) :
    TauCeti.bmoSeminorm f μ ≤ pBMOSeminorm p f μ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  refine TauCeti.bmoSeminorm_le fun c r ↦ ?_
  calc ⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ
      = ((⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ∂μ) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ (⨍⁻ y in ball c r, ‖f y - ⨍ z in ball c r, f z ∂μ‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (TauCeti.rpow_laverage_le_laverage_rpow hp) (by positivity)
    _ ≤ pBMOSeminorm p f μ :=
        rpow_setLAverage_enorm_sub_setAverage_le_pBMOSeminorm p f μ c r

end LpOscillationGeneral

section DiscreteLevelDecay

/-! #### Unified discrete geometric level-set summation -/

private lemma enorm_rpow_le_tsum_of_gt {F : Type*} [NormedAddCommGroup F]
    {p a β : ℝ} (hp : 0 < p) (ha : 0 < a) (hβ : 1 < β) (v : F) :
    ‖v‖ₑ ^ p ≤ ∑' k : ℕ, if a * (k : ℝ) < ‖v‖
      then ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k) else 0 := by
  by_cases hv0 : ‖v‖ = 0
  · simp [eNorm_eq_nnNorm, nnNorm_eq_zero.2 (norm_eq_zero.1 hv0), ENNReal.zero_rpow_of_pos hp]
  have hv : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  let N : ℕ := ⌈‖v‖ / a⌉₊
  have hN_pos : 0 < N := Nat.ceil_pos.2 (div_pos hv ha)
  let k₀ : ℕ := N - 1
  have hk₀_succ : k₀ + 1 = N := Nat.sub_add_cancel hN_pos
  have hk₀_lt : k₀ < N := by omega
  have hak₀ : a * (k₀ : ℝ) < ‖v‖ := (lt_div_iff₀' ha).1 (Nat.lt_ceil.1 hk₀_lt)
  have hv_le : ‖v‖ ≤ a * ((k₀ : ℝ) + 1) := by
    have hle : ‖v‖ / a ≤ (N : ℝ) := Nat.le_ceil (‖v‖ / a)
    have hN_eq : (N : ℝ) = (k₀ : ℝ) + 1 := by exact_mod_cast hk₀_succ.symm
    exact (div_le_iff₀' ha).1 (hN_eq ▸ hle)
  let u : ℝ := Real.log β / p * ((k₀ : ℝ) + 1)
  have hu_pos : 0 < u := by positivity
  have hu_exp : u ^ p ≤ β * β ^ k₀ := by
    have h1 : u ≤ Real.exp u :=
      (lt_add_one u).le.trans (Real.add_one_le_exp u)
    calc u ^ p ≤ (Real.exp u) ^ p := Real.rpow_le_rpow hu_pos.le h1 hp.le
      _ = Real.exp (u * p) := (Real.exp_mul u p).symm
      _ = Real.exp (((k₀ + 1 : ℕ) : ℝ) * Real.log β) := by
          congr 1; dsimp [u]; push_cast; field_simp [hp.ne']
      _ = β ^ (k₀ + 1) := by rw [Real.exp_nat_mul, Real.exp_log hβ_pos]
      _ = β * β ^ k₀ := by rw [pow_succ, mul_comm]
  have hvp_le : ‖v‖ ^ p ≤ (a * p / Real.log β) ^ p * β * β ^ k₀ := by
    have hv_rpow : ‖v‖ ^ p ≤ (a * ((k₀ : ℝ) + 1)) ^ p :=
      Real.rpow_le_rpow (norm_nonneg v) hv_le hp.le
    have hfact : a * ((k₀ : ℝ) + 1) = (a * p / Real.log β) * u := by
      dsimp [u]; field_simp [hp.ne', hlogβ.ne']
    rw [hfact, Real.mul_rpow (by positivity) hu_pos.le] at hv_rpow
    calc ‖v‖ ^ p ≤ (a * p / Real.log β) ^ p * u ^ p := hv_rpow
      _ ≤ (a * p / Real.log β) ^ p * (β * β ^ k₀) :=
          mul_le_mul_of_nonneg_left hu_exp (by positivity)
      _ = (a * p / Real.log β) ^ p * β * β ^ k₀ := by ring
  have henorm' : ‖v‖ₑ ^ p ≤ ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k₀) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg v) hp.le]
    exact ENNReal.ofReal_le_ofReal hvp_le
  refine henorm'.trans ?_
  have hterm : (if a * (k₀ : ℝ) < ‖v‖
      then ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k₀) else 0) =
      ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k₀) :=
    ite_eq_left_iff.2 fun h ↦ (h hak₀).elim
  exact hterm ▸ le_tsum
    (fun k : ℕ ↦ if a * (k : ℝ) < ‖v‖
      then ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k) else 0) k₀

private lemma exists_level_decay_const {p q : ℝ} (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (K : ℝ≥0) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {α : Type*} [MeasurableSpace α] {F : Type*} [NormedAddCommGroup F]
        {ν : Measure α} {B : Set α}, MeasurableSet B → ν B ≠ ∞ →
        ∀ {v : α → F}, AEStronglyMeasurable v (ν.restrict B) →
          ∀ {a : ℝ}, 0 < a →
            (∀ k : ℕ, ν {x ∈ B | a * (k : ℝ) < ‖v x‖} ≤
              (K : ℝ≥0∞) * ENNReal.ofReal (q ^ k) * ν B) →
            ⨍⁻ x in B, ‖v x‖ₑ ^ p ∂ν ≤ (C : ℝ≥0∞) ^ p * ENNReal.ofReal a ^ p := by
  let β : ℝ := (1 + q⁻¹) / 2
  have hq_inv : 1 < q⁻¹ := (one_lt_inv₀ hq₀).2 hq₁
  have hβ : 1 < β := by dsimp [β]; linarith
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  have hlogβ : 0 < Real.log β := Real.log_pos hβ
  have hβq_pos : 0 < β * q := mul_pos hβ_pos hq₀
  have hβq_lt : β * q < 1 := by
    have : β * q = (q + 1) / 2 := by dsimp [β]; field_simp [hq₀.ne']
    linarith
  let M_real : ℝ := (p / Real.log β) ^ p * β * (K : ℝ) / (1 - β * q) + 1
  have hM_pos : 0 < M_real := add_pos_of_nonneg_of_pos
    (div_nonneg (by positivity) (sub_nonneg.2 hβq_lt.le)) one_pos
  let M_nn : ℝ≥0 := ⟨M_real, hM_pos.le⟩
  have hM_nn_pos : 0 < M_nn := Subtype.mk_lt_mk.2 hM_pos
  let C : ℝ≥0 := M_nn ^ (1 / p)
  have hC_pos : 0 < C := NNReal.rpow_pos hM_nn_pos
  have hCp : (C : ℝ≥0∞) ^ p = ENNReal.ofReal M_real := by
    rw [ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    exact (ENNReal.ofReal_eq_coe_nnreal hM_pos.le).symm
  refine ⟨C, hC_pos, fun {α} _ {F} _ {ν} {B} hBm hB_top {v} hv {a} ha hdec ↦ ?_⟩
  rcases eq_or_ne (ν B) 0 with hB0 | hB0
  · simp [Measure.restrict_eq_zero.2 hB0]
  let g : ℕ → α → ℝ≥0∞ := fun k x ↦
    {y | a * (k : ℝ) < ‖v y‖}.indicator
      (fun _ ↦ ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k)) x
  have hg_meas : ∀ k : ℕ, AEMeasurable (g k) (ν.restrict B) := fun k ↦
    aemeasurable_const.indicator₀ (nullMeasurableSet_lt aemeasurable_const hv.norm.aemeasurable)
  have hpt : ∀ x, ‖v x‖ₑ ^ p ≤ ∑' k : ℕ, g k x := fun x ↦ by
    simpa [g, Set.indicator_apply] using enorm_rpow_le_tsum_of_gt hp ha hβ (v x)
  have hterm : ∀ k : ℕ, ∫⁻ x in B, g k x ∂ν ≤
      ENNReal.ofReal (a ^ p) *
        ENNReal.ofReal ((p / Real.log β) ^ p * β * (K : ℝ) * (β * q) ^ k) * ν B := fun k ↦ by
    have hnmeas : NullMeasurableSet {y | a * (k : ℝ) < ‖v y‖} (ν.restrict B) :=
      nullMeasurableSet_lt aemeasurable_const hv.norm.aemeasurable
    rw [lintegral_indicator₀ hnmeas, setLIntegral_const]
    have hres : (ν.restrict B) {y | a * (k : ℝ) < ‖v y‖} = ν {x ∈ B | a * (k : ℝ) < ‖v x‖} := by
      rw [Measure.restrict_apply₀' hBm.nullMeasurableSet, inter_comm]; rfl
    rw [hres]
    calc ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k) *
            ν {x ∈ B | a * (k : ℝ) < ‖v x‖}
        ≤ ENNReal.ofReal ((a * p / Real.log β) ^ p * β * β ^ k) *
            ((K : ℝ≥0∞) * ENNReal.ofReal (q ^ k) * ν B) :=
          mul_le_mul_right (hdec k) _
      _ = ENNReal.ofReal (a ^ p) *
            ENNReal.ofReal ((p / Real.log β) ^ p * β * (K : ℝ) * (β * q) ^ k) * ν B := by
          have hap : (a * p / Real.log β) ^ p = a ^ p * (p / Real.log β) ^ p := by
            rw [mul_div_assoc, Real.mul_rpow ha.le (by positivity)]
          have hK : (K : ℝ≥0∞) = ENNReal.ofReal (K : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
          rw [hap, hK, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [mul_pow]; ring
  have htsum_geom : ∑' k : ℕ, ENNReal.ofReal ((β * q) ^ k) =
      ENNReal.ofReal (1 / (1 - β * q)) := by
    have hpow : ∀ k : ℕ, ENNReal.ofReal ((β * q) ^ k) = (ENNReal.ofReal (β * q)) ^ k := fun k ↦
      ENNReal.ofReal_pow hβq_pos.le k
    simp_rw [hpow]
    rw [ENNReal.tsum_geometric, one_div, ENNReal.ofReal_inv_of_pos (sub_pos.2 hβq_lt),
      ENNReal.ofReal_sub 1 hβq_pos.le, ENNReal.ofReal_one]
  have hint : ∫⁻ x in B, ‖v x‖ₑ ^ p ∂ν ≤
      (C : ℝ≥0∞) ^ p * ENNReal.ofReal a ^ p * ν B := by
    calc ∫⁻ x in B, ‖v x‖ₑ ^ p ∂ν
        ≤ ∫⁻ x in B, ∑' k : ℕ, g k x ∂ν := lintegral_mono hpt
      _ = ∑' k : ℕ, ∫⁻ x in B, g k x ∂ν := lintegral_tsum hg_meas
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (a ^ p) *
            ENNReal.ofReal ((p / Real.log β) ^ p * β * (K : ℝ) * (β * q) ^ k) * ν B :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (a ^ p) *
            ENNReal.ofReal ((p / Real.log β) ^ p * β * (K : ℝ)) *
            (∑' k : ℕ, ENNReal.ofReal ((β * q) ^ k)) * ν B := by
          simp_rw [ENNReal.ofReal_mul (show 0 ≤ (p / Real.log β) ^ p * β * (K : ℝ) by positivity),
            ← mul_assoc]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal (a ^ p) *
            ENNReal.ofReal ((p / Real.log β) ^ p * β * (K : ℝ) / (1 - β * q)) * ν B := by
          rw [htsum_geom, mul_assoc (ENNReal.ofReal (a ^ p)),
            ← ENNReal.ofReal_mul (by positivity), mul_one_div]
      _ ≤ (C : ℝ≥0∞) ^ p * ENNReal.ofReal a ^ p * ν B := by
          rw [hCp, ENNReal.ofReal_rpow_of_pos ha, mul_comm (ENNReal.ofReal M_real)]
          gcongr
          exact le_add_of_nonneg_right zero_le_one
  rw [setLAverage_eq, ENNReal.div_le_iff_le_mul (.inl hB0) (.inl hB_top)]
  exact hint

end DiscreteLevelDecay

section OpenBallJohnNirenberg

variable {ι F : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- **Open-ball John–Nirenberg dyadic level-set decay** on `(ι → ℝ)` (`ℓ^∞` metric) for any
locally finite hyperplane-null measure `μ`: for every `k : ℕ`,
`μ {x ∈ ball c₀ r₀ | 2 * 15^n * M * k < ‖f x - f_{B}‖} ≤ (1 / 2)^k * μ (ball c₀ r₀)`. -/
theorem measure_lt_norm_sub_setAverage_ball_le_inv_two_pow
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    (c₀ : ι → ℝ) (r₀ : ℝ) {f : (ι → ℝ) → F} (hf : IntegrableOn f (ball c₀ r₀) μ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hbmo : TauCeti.bmoSeminorm f μ ≤ ENNReal.ofReal M) (k : ℕ) :
    μ {x ∈ ball c₀ r₀ | 2 * (15 ^ Fintype.card ι : ℝ) * M * k <
        ‖f x - ⨍ y in ball c₀ r₀, f y ∂μ‖} ≤
      (1 / 2 : ℝ≥0∞) ^ k * μ (ball c₀ r₀) := by
  rcases le_or_gt r₀ 0 with hr₀ | hr₀
  · simp [ball_eq_empty.2 hr₀]
  rcases eq_or_lt_of_le (zero_le (a := μ (ball c₀ r₀))) with h0 | hpos
  · exact (measure_mono (Set.sep_subset _ _)).trans (by simp [← h0])
  have hae := hμ.closedBall_ae_eq_ball c₀ r₀
  have hmeas_eq : μ (closedBall c₀ r₀) = μ (ball c₀ r₀) := hμ.measure_closedBall_eq_ball c₀ r₀
  have havg_eq : (⨍ y in closedBall c₀ r₀, f y ∂μ) = ⨍ y in ball c₀ r₀, f y ∂μ :=
    hμ.setAverage_closedBall_eq_ball f c₀ r₀
  have hsub :
      {x ∈ ball c₀ r₀ | 2 * (15 ^ Fintype.card ι : ℝ) * M * k <
          ‖f x - ⨍ y in ball c₀ r₀, f y ∂μ‖} ⊆
      {x ∈ closedBall c₀ r₀ | 2 * (15 ^ Fintype.card ι : ℝ) * M * k <
          ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨ball_subset_closedBall hx1, havg_eq.symm ▸ hx2⟩
  refine (measure_mono hsub).trans ?_
  rw [← hmeas_eq]
  exact measure_lt_norm_sub_setAverage_closedBall_le_inv_two_pow hμ hr₀ (hmeas_eq ▸ hpos)
    measure_closedBall_lt_top (hf.congr_set_ae hae) hM_nn
    (fun c s _ _ ↦
      (hμ.setLAverage_enorm_sub_setAverage_closedBall_le_of_bmoSeminorm f c s).trans hbmo) k

/-- **Open-ball John–Nirenberg exponential tail bound** on `(ι → ℝ)` for any locally finite
hyperplane-null measure `μ`. -/
theorem measure_lt_norm_sub_setAverage_ball_le
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    (c₀ : ι → ℝ) (r₀ : ℝ) {f : (ι → ℝ) → F} (hf : IntegrableOn f (ball c₀ r₀) μ)
    {M : ℝ} (hM_nn : 0 ≤ M) (hbmo : TauCeti.bmoSeminorm f μ ≤ ENNReal.ofReal M)
    {t : ℝ} (ht : 0 ≤ t) :
    μ {x ∈ ball c₀ r₀ | t < ‖f x - ⨍ y in ball c₀ r₀, f y ∂μ‖} ≤
      ENNReal.ofReal
          (2 * Real.exp (-(Real.log 2 * t / (2 * (15 ^ Fintype.card ι : ℝ) * M)))) *
        μ (ball c₀ r₀) := by
  rcases le_or_gt r₀ 0 with hr₀ | hr₀
  · simp [ball_eq_empty.2 hr₀]
  rcases eq_or_lt_of_le (zero_le (a := μ (ball c₀ r₀))) with h0 | hpos
  · exact (measure_mono (Set.sep_subset _ _)).trans (by simp [← h0])
  have hae := hμ.closedBall_ae_eq_ball c₀ r₀
  have hmeas_eq : μ (closedBall c₀ r₀) = μ (ball c₀ r₀) := hμ.measure_closedBall_eq_ball c₀ r₀
  have havg_eq : (⨍ y in closedBall c₀ r₀, f y ∂μ) = ⨍ y in ball c₀ r₀, f y ∂μ :=
    hμ.setAverage_closedBall_eq_ball f c₀ r₀
  have hsub :
      {x ∈ ball c₀ r₀ | t < ‖f x - ⨍ y in ball c₀ r₀, f y ∂μ‖} ⊆
      {x ∈ closedBall c₀ r₀ | t < ‖f x - ⨍ y in closedBall c₀ r₀, f y ∂μ‖} :=
    fun x ⟨hx1, hx2⟩ ↦ ⟨ball_subset_closedBall hx1, havg_eq.symm ▸ hx2⟩
  refine (measure_mono hsub).trans ?_
  rw [← hmeas_eq]
  exact measure_lt_norm_sub_setAverage_closedBall_le hμ hr₀ (hmeas_eq ▸ hpos)
    measure_closedBall_lt_top (hf.congr_set_ae hae) hM_nn
    (fun c s _ _ ↦
      (hμ.setLAverage_enorm_sub_setAverage_closedBall_le_of_bmoSeminorm f c s).trans hbmo) ht

/-- **John–Nirenberg $L^p$-oscillation bound** (`0 < p < ∞`) on open balls in `(ι → ℝ)` for every
locally finite hyperplane-null measure `μ`: there exists `C > 0` (depending only on `card ι` and
`p`) such that `(⨍⁻ y in ball c₀ r₀, ‖f y - f_B‖ₑ ^ p ∂μ) ^ (1 / p) ≤ C * bmoSeminorm f μ`. -/
theorem exists_setLAverage_enorm_sub_setAverage_ball_rpow_le {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ], HasHyperplaneNull μ →
        ∀ (c₀ : ι → ℝ) (r₀ : ℝ) {f : (ι → ℝ) → F}, IntegrableOn f (ball c₀ r₀) μ →
          (⨍⁻ y in ball c₀ r₀, ‖f y - ⨍ z in ball c₀ r₀, f z ∂μ‖ₑ ^ p ∂μ) ^ (1 / p) ≤
            (C : ℝ≥0∞) * TauCeti.bmoSeminorm f μ := by
  obtain ⟨C₀, hC₀_pos, hsum⟩ :=
    exists_level_decay_const hp (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 1
  let K_dim : ℝ≥0 := 2 * 15 ^ Fintype.card ι
  have hK_pos : 0 < K_dim := by positivity
  refine ⟨C₀ * K_dim, mul_pos hC₀_pos hK_pos,
    fun {μ} _ hμ c₀ r₀ {f} hf ↦ ?_⟩
  let B := ball c₀ r₀
  rcases eq_or_ne (TauCeti.bmoSeminorm f μ) ∞ with hbmo_top | hbmo_ne
  · rw [hbmo_top, ENNReal.mul_top (ENNReal.coe_pos.2 (mul_pos hC₀_pos hK_pos)).ne']
    exact le_top
  rcases eq_or_ne (TauCeti.bmoSeminorm f μ) 0 with hbmo0 | hbmo_pos
  · rw [hbmo0, mul_zero, nonpos_iff_eq_zero]
    have h0 : ⨍⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ∂μ = 0 :=
      le_antisymm (hbmo0 ▸ TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm f μ c₀ r₀)
        zero_le
    have hae := TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
      hf.aestronglyMeasurable measure_ball_lt_top.ne h0
    have hae_zero : ∀ᵐ y ∂μ.restrict B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ^ p = 0 := by
      filter_upwards [hae] with y hy
      dsimp only [B] at hy ⊢
      rw [hy, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hp]
    rw [setLAverage_eq, lintegral_congr_ae hae_zero, lintegral_zero, ENNReal.zero_div,
      ENNReal.zero_rpow_of_pos (by positivity)]
  let M : ℝ := (TauCeti.bmoSeminorm f μ).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hbmo_pos hbmo_ne
  have hM_eq : ENNReal.ofReal M = TauCeti.bmoSeminorm f μ := ENNReal.ofReal_toReal hbmo_ne
  let a : ℝ := (K_dim : ℝ) * M
  have ha_pos : 0 < a := mul_pos (NNReal.coe_pos.2 hK_pos) hM_pos
  have ha_eq : a = 2 * (15 ^ Fintype.card ι : ℝ) * M := by simp [a, K_dim]
  have hdec : ∀ k : ℕ, μ {x ∈ B | a * (k : ℝ) < ‖f x - ⨍ z in B, f z ∂μ‖} ≤
      ((1 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * μ B := fun k ↦ by
    have hpow : ENNReal.ofReal ((1 / 2 : ℝ) ^ k) = (1 / 2 : ℝ≥0∞) ^ k := by
      rw [ENNReal.ofReal_pow (by positivity), one_div, one_div,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    rw [ENNReal.coe_one, one_mul, hpow, ha_eq]
    exact measure_lt_norm_sub_setAverage_ball_le_inv_two_pow hμ c₀ r₀ hf hM_pos.le hM_eq.ge k
  have hbound := hsum measurableSet_ball measure_ball_lt_top.ne
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const) ha_pos hdec
  have ha_ofReal : ENNReal.ofReal a = (K_dim : ℝ≥0∞) * TauCeti.bmoSeminorm f μ :=
    (ENNReal.ofReal_mul (NNReal.coe_nonneg K_dim)).trans
      (by rw [ENNReal.ofReal_coe_nnreal, hM_eq])
  calc (⨍⁻ y in B, ‖f y - ⨍ z in B, f z ∂μ‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ ((C₀ : ℝ≥0∞) ^ p * ENNReal.ofReal a ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hbound (by positivity)
    _ = (C₀ : ℝ≥0∞) * ENNReal.ofReal a := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    _ = ((C₀ * K_dim : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm f μ := by
        rw [ha_ofReal]; dsimp only [K_dim]; push_cast; ring

/-- Global `pBMOSeminorm` upper bound (`0 < p < ∞`) on `(ι → ℝ)` for locally integrable functions
with respect to any locally finite hyperplane-null measure `μ`. -/
theorem exists_pBMOSeminorm_le_bmoSeminorm {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ], HasHyperplaneNull μ →
        ∀ {f : (ι → ℝ) → F}, LocallyIntegrable f μ →
          pBMOSeminorm p f μ ≤ (C : ℝ≥0∞) * TauCeti.bmoSeminorm f μ := by
  obtain ⟨C, hC_pos, hball⟩ :=
    exists_setLAverage_enorm_sub_setAverage_ball_rpow_le (ι := ι) (F := F) hp
  refine ⟨C, hC_pos, fun {μ} _ hμ {f} hf ↦ pBMOSeminorm_le_iff.2 fun c r ↦ ?_⟩
  exact hball hμ c r ((hf.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
    ball_subset_closedBall)

/-- **$L^p$-oscillation characterization of `BMO`** (`1 ≤ p < ∞`) on `(ι → ℝ)` for any locally
finite hyperplane-null measure `μ`. -/
theorem memBMO_iff_pBMOSeminorm_lt_top {p : ℝ} (hp : 1 ≤ p)
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ] (hμ : HasHyperplaneNull μ)
    {f : (ι → ℝ) → F} :
    TauCeti.MemBMO f μ ↔ LocallyIntegrable f μ ∧ pBMOSeminorm p f μ < ∞ := by
  rw [TauCeti.memBMO_iff]
  refine ⟨fun ⟨hloc, hbmo⟩ ↦ ⟨hloc, ?_⟩, fun ⟨hloc, hp_lt⟩ ↦
    ⟨hloc, (bmoSeminorm_le_pBMOSeminorm hp f μ).trans_lt hp_lt⟩⟩
  obtain ⟨C, _, hle⟩ := exists_pBMOSeminorm_le_bmoSeminorm (ι := ι) (F := F)
    (zero_lt_one.trans_le hp)
  exact (hle hμ hloc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hbmo)

end OpenBallJohnNirenberg

/-! ### 4. Muckenhoupt–Wheeden Weighted BMO Equivalence -/

section WeightedMeasurePreliminaries

/-- If `w` is `μ`-almost everywhere measurable and `0 < w` `μ`-almost everywhere, then `μ` is
absolutely continuous with respect to `μ.withDensity w`. -/
theorem absolutelyContinuous_withDensity_of_ae_pos {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) :
    μ ≪ μ.withDensity w := by
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  rw [withDensity_apply _ hs, lintegral_eq_zero_iff' hw_meas.restrict] at h0
  have hfalse : ∀ᵐ x ∂μ.restrict s, False := by
    filter_upwards [h0, ae_restrict_of_ae hw_pos] with x hx0 hxp
    exact hxp.ne' hx0
  have := ae_iff.1 hfalse
  simpa [Measure.restrict_apply_univ] using this

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- For `w ∈ A_p(μ)`, `μ` is absolutely continuous with respect to `μ.withDensity w`. -/
theorem IsMuckenhouptWeight.absolutelyContinuous_withDensity {μ : Measure X} {p : ℝ}
    {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w) : μ ≪ μ.withDensity w :=
  have hw' := isMuckenhouptWeight_iff.mp hw
  absolutelyContinuous_withDensity_of_ae_pos hw'.1 (hw'.2.1.mono fun _ h ↦ h.1)

/-- For `w ∈ A_∞(μ)`, `μ` is absolutely continuous with respect to `μ.withDensity w`. -/
theorem IsMuckenhouptInfty.absolutelyContinuous_withDensity {μ : Measure X} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptInfty μ w) : μ ≪ μ.withDensity w :=
  absolutelyContinuous_withDensity_of_ae_pos hw.aemeasurable (hw.ae_pos_lt_top.mono fun _ h ↦ h.1)

variable [OpensMeasurableSpace X]

/-- For `w ∈ A_p(μ)` (`1 < p`) on a locally finite pseudometric measure space,
`μ.withDensity w` is locally finite. -/
theorem IsMuckenhouptWeight.isLocallyFiniteMeasure_withDensity {μ : Measure X}
    [hloc : IsLocallyFiniteMeasure μ] {p : ℝ} {w : X → ℝ≥0∞} (hw : IsMuckenhouptWeight μ p w)
    (hp : 1 < p) : IsLocallyFiniteMeasure (μ.withDensity w) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU_nhds, hU_top⟩ := hloc.1 x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU_nhds
  exact ⟨ball x r, ball_mem_nhds x hr,
    hw.withDensity_ball_lt_top hp hr ((measure_mono hrU).trans_lt hU_top)⟩

/-- For `w ∈ A_∞(μ)` on a locally finite pseudometric measure space, `μ.withDensity w` is locally
finite. -/
theorem IsMuckenhouptInfty.isLocallyFiniteMeasure_withDensity {μ : Measure X}
    [IsLocallyFiniteMeasure μ] {w : X → ℝ≥0∞} (hw : IsMuckenhouptInfty μ w) :
    IsLocallyFiniteMeasure (μ.withDensity w) := by
  obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  exact hAp.isLocallyFiniteMeasure_withDensity hp

/-- Normalized reverse subset-comparison bound for `w ∈ A_p(μ)` (`1 < p`): for every open ball
`B = ball x r` (`0 < r`) with `0 < μ B < ∞` and measurable `S ⊆ B`,
`μ S / μ B ≤ muckenhouptConst μ p w ^ (1 / p) * ((μ.withDensity w) S / (μ.withDensity w) B) ^
(1 / p)`. -/
theorem IsMuckenhouptWeight.div_measure_ball_le {μ : Measure X} {p : ℝ} {w : X → ℝ≥0∞}
    (hw : IsMuckenhouptWeight μ p w) (hp : 1 < p) {x : X} {r : ℝ} (hr : 0 < r)
    (hB₀ : 0 < μ (ball x r)) (hB_top : μ (ball x r) < ∞) {S : Set X} (hSm : MeasurableSet S)
    (hSB : S ⊆ ball x r) :
    μ S / μ (ball x r) ≤
      muckenhouptConst μ p w ^ (1 / p) *
        ((μ.withDensity w) S / (μ.withDensity w) (ball x r)) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let B := ball x r
  let ν := μ.withDensity w
  have hν₀ : 0 < ν B := hw.withDensity_ball_pos hB₀
  have hν_top : ν B < ∞ := hw.withDensity_ball_lt_top hp hr hB_top
  have hconc := hw.rpow_div_measure_mul_withDensity_ball_le hp hr hB₀ hB_top.ne hSm hSB
  have hdiv : (μ S / μ B) ^ p ≤ muckenhouptConst μ p w * (ν S / ν B) := by
    rw [ENNReal.div_eq_inv_mul (a := ν S), ← mul_assoc, mul_comm _ (ν B)⁻¹, mul_assoc]
    calc (μ S / μ B) ^ p = (ν B)⁻¹ * ((μ S / μ B) ^ p * ν B) := by
          rw [mul_comm ((μ S / μ B) ^ p), ← mul_assoc,
            ENNReal.inv_mul_cancel hν₀.ne' hν_top.ne, one_mul]
      _ ≤ (ν B)⁻¹ * (muckenhouptConst μ p w * ν S) := mul_le_mul_right hconc _
  calc μ S / μ B = ((μ S / μ B) ^ p) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ ≤ (muckenhouptConst μ p w * (ν S / ν B)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hdiv (by positivity)
    _ = muckenhouptConst μ p w ^ (1 / p) * (ν S / ν B) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)

end WeightedMeasurePreliminaries

section MuckenhouptWheedenEquivalence

private lemma locallyIntegrable_of_bmoSeminorm_lt_top
    {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ]
    {b : (ι → ℝ) → F} (hb : AEStronglyMeasurable b μ) (hbmo : TauCeti.bmoSeminorm b μ < ∞) :
    LocallyIntegrable b μ := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  by_contra hnot
  have htop := TauCeti.setLAverage_enorm_sub_const_eq_top hb.restrict measure_ball_lt_top.ne hnot
    (⨍ z in ball x 1, b z ∂μ)
  have hle := TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b μ x 1
  rw [htop] at hle
  exact hbmo.ne (top_unique hle)

variable {ι F : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

private lemma exists_setLAverage_cross_sub_le
    {μ₁ μ₂ : Measure (ι → ℝ)} [IsLocallyFiniteMeasure μ₁] [IsLocallyFiniteMeasure μ₂]
    (hμ₁ : HasHyperplaneNull μ₁) (hac : μ₂ ≪ μ₁)
    (hpos₁ : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → 0 < μ₁ (ball c r))
    (hpos₂ : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → 0 < μ₂ (ball c r))
    {K_w : ℝ≥0} {δ : ℝ} (hδ : 0 < δ)
    (hsub : ∀ (c : ι → ℝ) {r : ℝ}, 0 < r → ∀ {S : Set (ι → ℝ)},
      MeasurableSet S → S ⊆ ball c r →
        μ₂ S / μ₂ (ball c r) ≤ (K_w : ℝ≥0∞) * (μ₁ S / μ₁ (ball c r)) ^ δ) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (c : ι → ℝ) (r : ℝ) {b : (ι → ℝ) → F}, LocallyIntegrable b μ₁ →
        ⨍⁻ y in ball c r, ‖b y - ⨍ z in ball c r, b z ∂μ₁‖ₑ ∂μ₂ ≤
          (C : ℝ≥0∞) * TauCeti.bmoSeminorm b μ₁ := by
  let q : ℝ := (1 / 2 : ℝ) ^ δ
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) δ
  have hq_lt : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  obtain ⟨C₀, hC₀_pos, hsum⟩ := exists_level_decay_const one_pos hq_pos hq_lt K_w
  let K_dim : ℝ≥0 := 2 * 15 ^ Fintype.card ι
  have hK_pos : 0 < K_dim := by positivity
  refine ⟨C₀ * K_dim, mul_pos hC₀_pos hK_pos, fun c r {b} hb ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  let B := ball c r
  have hb_meas : AEStronglyMeasurable b μ₁ := hb.aestronglyMeasurable
  let b' : (ι → ℝ) → F := hb_meas.mk b
  have hb'_sm : StronglyMeasurable b' := hb_meas.stronglyMeasurable_mk
  have hae₁ : b =ᵐ[μ₁] b' := hb_meas.ae_eq_mk
  have hae₂ : b =ᵐ[μ₂] b' := hac.ae_eq hae₁
  have havg_eq : (⨍ z in B, b z ∂μ₁) = ⨍ z in B, b' z ∂μ₁ :=
    setAverage_congr_fun measurableSet_ball (hae₁.mono fun _ hx _ ↦ hx)
  have hlhs_eq : (⨍⁻ y in B, ‖b y - ⨍ z in B, b z ∂μ₁‖ₑ ∂μ₂) =
      ⨍⁻ y in B, ‖b' y - ⨍ z in B, b' z ∂μ₁‖ₑ ∂μ₂ := by
    rw [havg_eq, setLAverage_eq, setLAverage_eq]
    congr 1
    exact lintegral_congr_ae ((ae_restrict_of_ae hae₂).mono fun y hy ↦ by dsimp only; rw [hy])
  rw [hlhs_eq, TauCeti.bmoSeminorm_congr_ae hae₁]
  have hb'_B : IntegrableOn b' B μ₁ :=
    ((hb.integrableOn_isCompact (isCompact_closedBall c r)).mono_set
      ball_subset_closedBall).congr_fun_ae (ae_restrict_of_ae hae₁)
  rcases eq_or_ne (TauCeti.bmoSeminorm b' μ₁) ∞ with hbmo_top | hbmo_ne
  · rw [hbmo_top, ENNReal.mul_top (ENNReal.coe_pos.2 (mul_pos hC₀_pos hK_pos)).ne']
    exact le_top
  rcases eq_or_ne (TauCeti.bmoSeminorm b' μ₁) 0 with hbmo0 | hbmo_pos
  · rw [hbmo0, mul_zero, nonpos_iff_eq_zero]
    have h0 : ⨍⁻ y in B, ‖b' y - ⨍ z in B, b' z ∂μ₁‖ₑ ∂μ₁ = 0 :=
      le_antisymm (hbmo0 ▸ TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm b' μ₁ c r)
        zero_le
    have hae0 := TauCeti.ae_restrict_eq_setAverage_of_setLAverage_enorm_sub_setAverage_eq_zero
      hb'_B.aestronglyMeasurable measure_ball_lt_top.ne h0
    have hres_ac : μ₂.restrict B ≪ μ₁.restrict B :=
      Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
        rw [Measure.restrict_apply hs] at hs0 ⊢; exact hac hs0
    have hae0_₂ : ∀ᵐ y ∂μ₂.restrict B, ‖b' y - ⨍ z in B, b' z ∂μ₁‖ₑ = 0 := by
      filter_upwards [hres_ac.ae_le hae0] with y hy
      dsimp only [B] at hy ⊢; rw [hy, sub_self, eNorm_zero]
    rw [setLAverage_eq, lintegral_congr_ae hae0_₂, lintegral_zero, ENNReal.zero_div]
  let M : ℝ := (TauCeti.bmoSeminorm b' μ₁).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos hbmo_pos hbmo_ne
  have hM_eq : ENNReal.ofReal M = TauCeti.bmoSeminorm b' μ₁ := ENNReal.ofReal_toReal hbmo_ne
  let a : ℝ := (K_dim : ℝ) * M
  have ha_pos : 0 < a := mul_pos (NNReal.coe_pos.2 hK_pos) hM_pos
  have hB₁₀ : 0 < μ₁ B := hpos₁ c hr
  have hB₁_top : μ₁ B < ∞ := measure_ball_lt_top
  have hB₂₀ : 0 < μ₂ B := hpos₂ c hr
  have hB₂_top : μ₂ B < ∞ := measure_ball_lt_top
  have hdec : ∀ k : ℕ, μ₂ {x ∈ B | a * (k : ℝ) < ‖b' x - ⨍ z in B, b' z ∂μ₁‖} ≤
      (K_w : ℝ≥0∞) * ENNReal.ofReal (q ^ k) * μ₂ B := fun k ↦ by
    let S : Set (ι → ℝ) := B ∩ {x | a * (k : ℝ) < ‖b' x - ⨍ z in B, b' z ∂μ₁‖}
    have hSm : MeasurableSet S := measurableSet_ball.inter
      (measurableSet_lt measurable_const (hb'_sm.sub stronglyMeasurable_const).norm.measurable)
    have h₁_k : μ₁ S ≤ (1 / 2 : ℝ≥0∞) ^ k * μ₁ B := by
      have hS_eq : S = {x ∈ ball c r |
          2 * (15 ^ Fintype.card ι : ℝ) * M * k < ‖b' x - ⨍ y in ball c r, b' y ∂μ₁‖} := by
        ext x; simp [S, B, a, K_dim, mul_assoc]
      rw [hS_eq]
      exact measure_lt_norm_sub_setAverage_ball_le_inv_two_pow hμ₁ c r hb'_B hM_pos.le hM_eq.ge k
    have hdiv₁ : μ₁ S / μ₁ B ≤ (1 / 2 : ℝ≥0∞) ^ k :=
      (ENNReal.div_le_iff_le_mul (.inl hB₁₀.ne') (.inl hB₁_top.ne)).2 h₁_k
    have hqk : ((1 / 2 : ℝ≥0∞) ^ k) ^ δ = ENNReal.ofReal (q ^ k) := by
      have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      rw [h12, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    have hdiv₂ : μ₂ S / μ₂ B ≤ (K_w : ℝ≥0∞) * ENNReal.ofReal (q ^ k) :=
      (hsub c hr hSm inter_subset_left).trans
        (mul_le_mul_right (hqk ▸ ENNReal.rpow_le_rpow hdiv₁ hδ.le) _)
    exact (ENNReal.div_le_iff_le_mul (.inl hB₂₀.ne') (.inl hB₂_top.ne)).1 hdiv₂
  have hbound := hsum measurableSet_ball hB₂_top.ne
    ((hb'_sm.sub stronglyMeasurable_const).aestronglyMeasurable) ha_pos hdec
  have ha_ofReal : ENNReal.ofReal a = (K_dim : ℝ≥0∞) * TauCeti.bmoSeminorm b' μ₁ :=
    (ENNReal.ofReal_mul (NNReal.coe_nonneg K_dim)).trans
      (by rw [ENNReal.ofReal_coe_nnreal, hM_eq])
  calc ⨍⁻ y in B, ‖b' y - ⨍ z in B, b' z ∂μ₁‖ₑ ∂μ₂
      = ⨍⁻ y in B, ‖b' y - ⨍ z in B, b' z ∂μ₁‖ₑ ^ (1 : ℝ) ∂μ₂ := by simp
    _ ≤ (C₀ : ℝ≥0∞) ^ (1 : ℝ) * ENNReal.ofReal a ^ (1 : ℝ) := hbound
    _ = ((C₀ * K_dim : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b' μ₁ := by
        rw [ENNReal.rpow_one, ENNReal.rpow_one, ha_ofReal]
        dsimp only [K_dim]; push_cast; ring

/-- **Weighted mean control of unweighted oscillation** for `w ∈ A_∞(volume)` on `(ι → ℝ)`: there
exists `C > 0` such that on every open ball `ball c r`,
`⨍⁻ y in ball c r, ‖b y - ⨍ z in ball c r, b z ∂volume‖ₑ ∂(volume.withDensity w) ≤
C * TauCeti.bmoSeminorm b volume`. -/
theorem IsMuckenhouptInfty.exists_setLAverage_withDensity_sub_le
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (c : ι → ℝ) (r : ℝ) {b : (ι → ℝ) → F}, LocallyIntegrable b volume →
        ⨍⁻ y in ball c r, ‖b y - ⨍ z in ball c r, b z ∂volume‖ₑ ∂(volume.withDensity w) ≤
          (C : ℝ≥0∞) * TauCeti.bmoSeminorm b volume := by
  have _ : IsLocallyFiniteMeasure (volume.withDensity w) := hw.isLocallyFiniteMeasure_withDensity
  obtain ⟨C_w, δ, _, hδ_pos, hsub_w⟩ := hw.exists_subset_bound
  exact exists_setLAverage_cross_sub_le hasHyperplaneNull_volume
    (withDensity_absolutelyContinuous volume w) (fun c _ hr ↦ measure_ball_pos volume c hr)
    (fun c _ hr ↦ withDensity_ball_pos hw.aemeasurable (hw.ae_pos_lt_top.mono fun _ h ↦ h.1)
      (measure_ball_pos volume c hr))
    hδ_pos hsub_w

/-- **Weighted-minus-unweighted ball average drift bound** for `w ∈ A_∞(volume)` on `(ι → ℝ)`:
`‖(⨍ y in ball c r, b y ∂(volume.withDensity w)) - ⨍ y in ball c r, b y ∂volume‖ₑ ≤
C * TauCeti.bmoSeminorm b volume`. -/
theorem IsMuckenhouptInfty.exists_enorm_setAverage_withDensity_sub_le
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (c : ι → ℝ) (r : ℝ) {b : (ι → ℝ) → F}, LocallyIntegrable b volume →
        ‖(⨍ y in ball c r, b y ∂(volume.withDensity w)) - ⨍ y in ball c r, b y ∂volume‖ₑ ≤
          (C : ℝ≥0∞) * TauCeti.bmoSeminorm b volume := by
  have _ : IsLocallyFiniteMeasure (volume.withDensity w) := hw.isLocallyFiniteMeasure_withDensity
  obtain ⟨C, hC_pos, havg⟩ := hw.exists_setLAverage_withDensity_sub_le (F := F)
  refine ⟨C, hC_pos, fun c r {b} hb ↦ ?_⟩
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  have hν₀ : (volume.withDensity w) (ball c r) ≠ 0 :=
    (withDensity_ball_pos hw.aemeasurable (hw.ae_pos_lt_top.mono fun _ h ↦ h.1)
      (measure_ball_pos volume c hr)).ne'
  have hb_ν : AEStronglyMeasurable b ((volume.withDensity w).restrict (ball c r)) :=
    (hb.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous volume w)).restrict
  exact (TauCeti.enorm_setAverage_sub_le_setLAverage hb_ν hν₀ measure_ball_lt_top.ne _).trans
    (havg c r hb)

/-- Real-norm form of `IsMuckenhouptInfty.exists_enorm_setAverage_withDensity_sub_le` for
`b ∈ BMO(volume)`. -/
theorem IsMuckenhouptInfty.exists_norm_setAverage_withDensity_sub_le
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (c : ι → ℝ) (r : ℝ) {b : (ι → ℝ) → F}, TauCeti.MemBMO b volume →
        ‖(⨍ y in ball c r, b y ∂(volume.withDensity w)) - ⨍ y in ball c r, b y ∂volume‖ ≤
          (C : ℝ) * (TauCeti.bmoSeminorm b volume).toReal := by
  obtain ⟨C, hC_pos, hen⟩ := hw.exists_enorm_setAverage_withDensity_sub_le (F := F)
  refine ⟨C, hC_pos, fun c r {b} hb ↦ ?_⟩
  have h := hen c r hb.locallyIntegrable
  have hrhs_ne : (C : ℝ≥0∞) * TauCeti.bmoSeminorm b volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hb.bmoSeminorm_ne_top
  simpa [toReal_eNorm, ENNReal.toReal_mul] using ENNReal.toReal_mono hrhs_ne h

/-- Every `b ∈ BMO(volume)` on `(ι → ℝ)` is locally integrable with respect to
`volume.withDensity w` for any `w ∈ A_∞(volume)`. -/
theorem IsMuckenhouptInfty.locallyIntegrable_withDensity_of_memBMO
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) {b : (ι → ℝ) → F}
    (hb : TauCeti.MemBMO b volume) : LocallyIntegrable b (volume.withDensity w) := by
  have _ : IsLocallyFiniteMeasure (volume.withDensity w) := hw.isLocallyFiniteMeasure_withDensity
  obtain ⟨C, _, havg⟩ := hw.exists_setLAverage_withDensity_sub_le (F := F)
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  let B := ball x 1
  let ν := volume.withDensity w
  let b₀ := ⨍ z in B, b z ∂volume
  have hν_top : ν B < ∞ := measure_ball_lt_top
  have hb_ν : AEStronglyMeasurable b (ν.restrict B) :=
    (hb.locallyIntegrable.aestronglyMeasurable.mono_ac
      (withDensity_absolutelyContinuous volume w)).restrict
  have hsub_int : IntegrableOn (fun y ↦ b y - b₀) B ν := by
    refine ⟨hb_ν.sub aestronglyMeasurable_const, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← measure_mul_setLAverage _ hν_top.ne]
    exact ENNReal.mul_lt_top hν_top ((havg x 1 hb.locallyIntegrable).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hb.bmoSeminorm_lt_top))
  exact (hsub_int.add (integrableOn_const hν_top.ne)).congr_fun
    (fun y _ ↦ sub_add_cancel (b y) b₀) measurableSet_ball

/-- **Forward Muckenhoupt–Wheeden seminorm bound**: for `w ∈ A_∞(volume)` on `(ι → ℝ)`, there
exists `C > 0` such that `bmoSeminorm b (volume.withDensity w) ≤ C * bmoSeminorm b volume` for
every almost-everywhere strongly measurable `b`. -/
theorem IsMuckenhouptInfty.exists_bmoSeminorm_withDensity_le
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {b : (ι → ℝ) → F}, AEStronglyMeasurable b volume →
        TauCeti.bmoSeminorm b (volume.withDensity w) ≤
          (C : ℝ≥0∞) * TauCeti.bmoSeminorm b volume := by
  obtain ⟨C₀, hC₀_pos, havg⟩ := hw.exists_setLAverage_withDensity_sub_le (F := F)
  refine ⟨2 * C₀, mul_pos two_pos hC₀_pos, fun {b} hb ↦ ?_⟩
  rcases eq_or_ne (TauCeti.bmoSeminorm b volume) ∞ with htop | hne
  · rw [htop, ENNReal.mul_top (ENNReal.coe_pos.2 (mul_pos two_pos hC₀_pos)).ne']
    exact le_top
  have hloc : LocallyIntegrable b volume :=
    locallyIntegrable_of_bmoSeminorm_lt_top hb hne.lt_top
  have hb_ν : AEStronglyMeasurable b (volume.withDensity w) :=
    hb.mono_ac (withDensity_absolutelyContinuous volume w)
  have hinf : infOscillationSeminorm b (volume.withDensity w) ≤
      (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume :=
    infOscillationSeminorm_le_of_forall fun c r ↦ ⟨⨍ z in ball c r, b z ∂volume, havg c r hloc⟩
  calc TauCeti.bmoSeminorm b (volume.withDensity w)
      ≤ 2 * infOscillationSeminorm b (volume.withDensity w) :=
        bmoSeminorm_le_two_mul_infOscillationSeminorm hb_ν
    _ ≤ 2 * ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume) := mul_le_mul_right hinf 2
    _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b volume := by
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]

/-- Forward Muckenhoupt–Wheeden membership: `b ∈ BMO(volume)` implies
`b ∈ BMO(volume.withDensity w)` for every `w ∈ A_∞(volume)` on `(ι → ℝ)`. -/
theorem IsMuckenhouptInfty.memBMO_withDensity
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) {b : (ι → ℝ) → F}
    (hb : TauCeti.MemBMO b volume) : TauCeti.MemBMO b (volume.withDensity w) := by
  obtain ⟨C, _, hle⟩ := hw.exists_bmoSeminorm_withDensity_le (F := F)
  exact TauCeti.memBMO_iff.2 ⟨hw.locallyIntegrable_withDensity_of_memBMO hb,
    (hle hb.locallyIntegrable.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hb.bmoSeminorm_lt_top)⟩

/-- **Higher weighted $L^q(w)$ oscillation bound** (`0 < q < ∞`) for `w ∈ A_∞(volume)` on
`(ι → ℝ)`: there exists `C > 0` such that on every open ball `ball c r`,
`⨍⁻ y in ball c r, ‖b y - b_{B, w}‖ₑ ^ q ∂(volume.withDensity w) ≤
C ^ q * TauCeti.bmoSeminorm b volume ^ q`. -/
theorem IsMuckenhouptInfty.exists_setLAverage_sub_withDensity_rpow_le
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) {q : ℝ} (hq : 0 < q) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (c : ι → ℝ) (r : ℝ) {b : (ι → ℝ) → F}, LocallyIntegrable b volume →
        ⨍⁻ y in ball c r,
            ‖b y - ⨍ z in ball c r, b z ∂(volume.withDensity w)‖ₑ ^ q
              ∂(volume.withDensity w) ≤
          (C : ℝ≥0∞) ^ q * TauCeti.bmoSeminorm b volume ^ q := by
  have _ : IsLocallyFiniteMeasure (volume.withDensity w) := hw.isLocallyFiniteMeasure_withDensity
  obtain ⟨C₁, hC₁_pos, hjn⟩ :=
    exists_setLAverage_enorm_sub_setAverage_ball_rpow_le (ι := ι) (F := F) hq
  obtain ⟨C₂, hC₂_pos, hbmo_w⟩ := hw.exists_bmoSeminorm_withDensity_le (F := F)
  refine ⟨C₁ * C₂, mul_pos hC₁_pos hC₂_pos, fun c r {b} hb ↦ ?_⟩
  rcases eq_or_ne (TauCeti.bmoSeminorm b volume) ∞ with htop | hne
  · have hC_pos : ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) ^ q ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.coe_pos.2 (mul_pos hC₁_pos hC₂_pos)) ENNReal.coe_ne_top).ne'
    rw [htop, ENNReal.top_rpow_of_pos hq, ENNReal.mul_top hC_pos]
    exact le_top
  have hmem : TauCeti.MemBMO b volume := TauCeti.memBMO_iff.2 ⟨hb, hne.lt_top⟩
  have hloc_w : LocallyIntegrable b (volume.withDensity w) :=
    hw.locallyIntegrable_withDensity_of_memBMO hmem
  have hint_w : IntegrableOn b (ball c r) (volume.withDensity w) :=
    (hloc_w.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have h1 := (hjn (hasHyperplaneNull_volume.withDensity w) c r hint_w).trans
    (mul_le_mul_right (hbmo_w hb.aestronglyMeasurable) _)
  rw [← mul_assoc, ← ENNReal.coe_mul] at h1
  calc ⨍⁻ y in ball c r,
          ‖b y - ⨍ z in ball c r, b z ∂(volume.withDensity w)‖ₑ ^ q ∂(volume.withDensity w)
      = ((⨍⁻ y in ball c r,
          ‖b y - ⨍ z in ball c r, b z ∂(volume.withDensity w)‖ₑ ^ q
            ∂(volume.withDensity w)) ^ (1 / q)) ^ q := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ (((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b volume) ^ q :=
        ENNReal.rpow_le_rpow h1 hq.le
    _ = ((C₁ * C₂ : ℝ≥0) : ℝ≥0∞) ^ q * TauCeti.bmoSeminorm b volume ^ q :=
        ENNReal.mul_rpow_of_nonneg _ _ hq.le

/-- **Unweighted mean control of weighted oscillation** for `w ∈ A_∞(volume)` on `(ι → ℝ)`: there
exists `C > 0` such that on every open ball `ball c r`,
`⨍⁻ y in ball c r, ‖b y - ⨍ z in ball c r, b z ∂(volume.withDensity w)‖ₑ ∂volume ≤
C * TauCeti.bmoSeminorm b (volume.withDensity w)`. -/
theorem IsMuckenhouptInfty.exists_setLAverage_sub_withDensity_le
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ (c : ι → ℝ) (r : ℝ) {b : (ι → ℝ) → F}, LocallyIntegrable b (volume.withDensity w) →
        ⨍⁻ y in ball c r, ‖b y - ⨍ z in ball c r, b z ∂(volume.withDensity w)‖ₑ ∂volume ≤
          (C : ℝ≥0∞) * TauCeti.bmoSeminorm b (volume.withDensity w) := by
  have _ : IsLocallyFiniteMeasure (volume.withDensity w) := hw.isLocallyFiniteMeasure_withDensity
  obtain ⟨p, hp, hAp⟩ := isMuckenhouptInfty_iff.mp hw
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let K_w : ℝ≥0 := (muckenhouptConst volume p w ^ (1 / p)).toNNReal + 1
  have hKw_ge : muckenhouptConst volume p w ^ (1 / p) ≤ (K_w : ℝ≥0∞) := by
    have hfin : muckenhouptConst volume p w ^ (1 / p) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) (isMuckenhouptWeight_iff.mp hAp).2.2.ne
    rw [ENNReal.coe_add, ENNReal.coe_toNNReal hfin]
    exact le_self_add
  exact exists_setLAverage_cross_sub_le (hasHyperplaneNull_volume.withDensity w)
    hw.absolutelyContinuous_withDensity
    (fun c _ hr ↦ hAp.withDensity_ball_pos (measure_ball_pos volume c hr))
    (fun c _ hr ↦ measure_ball_pos volume c hr) (one_div_pos.2 hp_pos)
    fun c _ hr _ hSm hSB ↦
      (hAp.div_measure_ball_le hp hr (measure_ball_pos volume c hr) measure_ball_lt_top hSm
        hSB).trans (mul_le_mul_left hKw_ge _)

/-- Every `b ∈ BMO(volume.withDensity w)` on `(ι → ℝ)` is locally integrable with respect to
Lebesgue measure `volume` whenever `w ∈ A_∞(volume)`. -/
theorem IsMuckenhouptInfty.locallyIntegrable_of_memBMO_withDensity
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) {b : (ι → ℝ) → F}
    (hb : TauCeti.MemBMO b (volume.withDensity w)) : LocallyIntegrable b volume := by
  obtain ⟨C, _, havg⟩ := hw.exists_setLAverage_sub_withDensity_le (F := F)
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  let B := ball x 1
  let b₀ := ⨍ z in B, b z ∂(volume.withDensity w)
  have hB_top : volume B < ∞ := measure_ball_lt_top
  have hb_vol : AEStronglyMeasurable b (volume.restrict B) :=
    (hb.locallyIntegrable.aestronglyMeasurable.mono_ac
      hw.absolutelyContinuous_withDensity).restrict
  have hsub_int : IntegrableOn (fun y ↦ b y - b₀) B volume := by
    refine ⟨hb_vol.sub aestronglyMeasurable_const, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← measure_mul_setLAverage _ hB_top.ne]
    exact ENNReal.mul_lt_top hB_top ((havg x 1 hb.locallyIntegrable).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hb.bmoSeminorm_lt_top))
  exact (hsub_int.add (integrableOn_const hB_top.ne)).congr_fun
    (fun y _ ↦ sub_add_cancel (b y) b₀) measurableSet_ball

/-- **Converse Muckenhoupt–Wheeden seminorm bound**: for `w ∈ A_∞(volume)` on `(ι → ℝ)`, there
exists `C > 0` such that `bmoSeminorm b volume ≤ C * bmoSeminorm b (volume.withDensity w)` for
every almost-everywhere strongly measurable `b`. -/
theorem IsMuckenhouptInfty.exists_bmoSeminorm_le_withDensity
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) :
    ∃ C : ℝ≥0, 0 < C ∧
      ∀ {b : (ι → ℝ) → F}, AEStronglyMeasurable b volume →
        TauCeti.bmoSeminorm b volume ≤
          (C : ℝ≥0∞) * TauCeti.bmoSeminorm b (volume.withDensity w) := by
  have _ : IsLocallyFiniteMeasure (volume.withDensity w) := hw.isLocallyFiniteMeasure_withDensity
  obtain ⟨C₀, hC₀_pos, havg⟩ := hw.exists_setLAverage_sub_withDensity_le (F := F)
  refine ⟨2 * C₀, mul_pos two_pos hC₀_pos, fun {b} hb ↦ ?_⟩
  rcases eq_or_ne (TauCeti.bmoSeminorm b (volume.withDensity w)) ∞ with htop | hne
  · rw [htop, ENNReal.mul_top (ENNReal.coe_pos.2 (mul_pos two_pos hC₀_pos)).ne']
    exact le_top
  have hb_ν : AEStronglyMeasurable b (volume.withDensity w) :=
    hb.mono_ac (withDensity_absolutelyContinuous volume w)
  have hloc : LocallyIntegrable b (volume.withDensity w) :=
    locallyIntegrable_of_bmoSeminorm_lt_top hb_ν hne.lt_top
  have hinf : infOscillationSeminorm b volume ≤
      (C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b (volume.withDensity w) :=
    infOscillationSeminorm_le_of_forall fun c r ↦
      ⟨⨍ z in ball c r, b z ∂(volume.withDensity w), havg c r hloc⟩
  calc TauCeti.bmoSeminorm b volume
      ≤ 2 * infOscillationSeminorm b volume := bmoSeminorm_le_two_mul_infOscillationSeminorm hb
    _ ≤ 2 * ((C₀ : ℝ≥0∞) * TauCeti.bmoSeminorm b (volume.withDensity w)) :=
        mul_le_mul_right hinf 2
    _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) * TauCeti.bmoSeminorm b (volume.withDensity w) := by
        rw [ENNReal.coe_mul, ENNReal.coe_ofNat, mul_assoc]

/-- Converse Muckenhoupt–Wheeden membership: `b ∈ BMO(volume.withDensity w)` implies
`b ∈ BMO(volume)` for every `w ∈ A_∞(volume)` on `(ι → ℝ)`. -/
theorem IsMuckenhouptInfty.memBMO_of_withDensity
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) {b : (ι → ℝ) → F}
    (hb : TauCeti.MemBMO b (volume.withDensity w)) : TauCeti.MemBMO b volume := by
  obtain ⟨C, _, hle⟩ := hw.exists_bmoSeminorm_le_withDensity (F := F)
  have hloc : LocallyIntegrable b volume := hw.locallyIntegrable_of_memBMO_withDensity hb
  exact TauCeti.memBMO_iff.2 ⟨hloc,
    (hle hloc.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hb.bmoSeminorm_lt_top)⟩

/-- **Muckenhoupt–Wheeden Weighted `BMO` Equivalence** (`w ∈ A_∞(volume)` on `(ι → ℝ)`): weighted
`BMO` with density `w` coincides with unweighted Euclidean `BMO`. -/
theorem IsMuckenhouptInfty.memBMO_withDensity_iff
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) {b : (ι → ℝ) → F} :
    TauCeti.MemBMO b (volume.withDensity w) ↔ TauCeti.MemBMO b volume :=
  ⟨hw.memBMO_of_withDensity, hw.memBMO_withDensity⟩

/-- Two-sided seminorm equivalence between `bmoSeminorm b (volume.withDensity w)` and
`bmoSeminorm b volume` for `w ∈ A_∞(volume)` on `(ι → ℝ)`. -/
theorem IsMuckenhouptInfty.exists_bmoSeminorm_withDensity_equiv
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptInfty volume w) :
    ∃ C₁ C₂ : ℝ≥0, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {b : (ι → ℝ) → F}, AEStronglyMeasurable b volume →
        TauCeti.bmoSeminorm b (volume.withDensity w) ≤
            (C₁ : ℝ≥0∞) * TauCeti.bmoSeminorm b volume ∧
          TauCeti.bmoSeminorm b volume ≤
            (C₂ : ℝ≥0∞) * TauCeti.bmoSeminorm b (volume.withDensity w) := by
  obtain ⟨C₁, hC₁, hle₁⟩ := hw.exists_bmoSeminorm_withDensity_le (F := F)
  obtain ⟨C₂, hC₂, hle₂⟩ := hw.exists_bmoSeminorm_le_withDensity (F := F)
  exact ⟨C₁, C₂, hC₁, hC₂, fun hb ↦ ⟨hle₁ hb, hle₂ hb⟩⟩

/-- Weighted `BMO` equivalence for `w ∈ A_p(volume)` (`1 < p < ∞`) on `(ι → ℝ)`. -/
theorem IsMuckenhouptWeight.memBMO_withDensity_iff {p : ℝ}
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptWeight volume p w) (hp : 1 < p) {b : (ι → ℝ) → F} :
    TauCeti.MemBMO b (volume.withDensity w) ↔ TauCeti.MemBMO b volume :=
  (hw.isMuckenhouptInfty hp).memBMO_withDensity_iff

/-- Weighted `BMO` equivalence for `w ∈ A_1(volume)` on `(ι → ℝ)`. -/
theorem IsMuckenhouptOne.memBMO_withDensity_iff
    {w : (ι → ℝ) → ℝ≥0∞} (hw : IsMuckenhouptOne volume w) {b : (ι → ℝ) → F} :
    TauCeti.MemBMO b (volume.withDensity w) ↔ TauCeti.MemBMO b volume :=
  hw.isMuckenhouptInfty.memBMO_withDensity_iff

end MuckenhouptWheedenEquivalence

/-! ### 5. Nontrivial Positive and Negative Witnesses on `Fin 1 → ℝ` -/

section Witnesses

private lemma dist_fin_one (x y : Fin 1 → ℝ) : dist x y = |x 0 - y 0| := by
  refine le_antisymm ?_ (Real.dist_eq (x 0) (y 0) ▸ dist_le_pi_dist x y 0)
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun i ↦ ?_
  fin_cases i
  exact (Real.dist_eq (x 0) (y 0)).le

private lemma preimage_funUnique_ball (c : Fin 1 → ℝ) (r : ℝ) :
    (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' ball (c 0) r = ball c r := by
  ext x
  simp [MeasurableEquiv.funUnique, Metric.mem_ball, dist_fin_one, Real.dist_eq]

private lemma volume_ball_fin_one (c : Fin 1 → ℝ) (r : ℝ) :
    (volume : Measure (Fin 1 → ℝ)) (ball c r) = ENNReal.ofReal (2 * r) := by
  have he_mp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  rw [← preimage_funUnique_ball c r]
  exact (he_mp.measure_preimage measurableSet_ball.nullMeasurableSet).trans
    (Real.volume_ball (c 0) r)

private lemma volume_Icc_fin_one (a b : ℝ) :
    (volume : Measure (Fin 1 → ℝ)) {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} =
      ENNReal.ofReal (b - a) := by
  have he_mp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have heq : {x : Fin 1 → ℝ | a ≤ x 0 ∧ x 0 ≤ b} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Icc a b := by
    ext x; simp [MeasurableEquiv.funUnique]
  rw [heq]
  exact (he_mp.measure_preimage measurableSet_Icc.nullMeasurableSet).trans Real.volume_Icc

/-- No coordinate projection `x ↦ x i` on `(ι → ℝ)` belongs to unweighted `BMO(volume)`; here we
record the concrete one-dimensional coordinate witness `x ↦ x 0` on `Fin 1 → ℝ`. -/
theorem not_memBMO_coord_volume :
    ¬ TauCeti.MemBMO (fun x : Fin 1 → ℝ ↦ x 0) volume := by
  intro hb
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, TauCeti.bmoSeminorm (fun x : Fin 1 → ℝ ↦ x 0) volume ≤ M :=
    ⟨(TauCeti.bmoSeminorm (fun x : Fin 1 → ℝ ↦ x 0) volume).toNNReal,
      (ENNReal.coe_toNNReal hb.bmoSeminorm_ne_top).ge⟩
  let r : ℝ := 32 * ((M : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  let B : Set (Fin 1 → ℝ) := ball 0 r
  let m : ℝ := ⨍ z in B, z 0 ∂(volume : Measure (Fin 1 → ℝ))
  have hsub_int : ∀ {a b : ℝ}, b - a = r / 4 →
      ({y : Fin 1 → ℝ | a ≤ y 0 ∧ y 0 ≤ b} ⊆ B) →
      (∀ y : Fin 1 → ℝ, a ≤ y 0 ∧ y 0 ≤ b → r / 2 ≤ |y 0 - m|) →
      ENNReal.ofReal (r / 16) ≤ ⨍⁻ y in B, ‖y 0 - m‖ₑ ∂(volume : Measure (Fin 1 → ℝ)) := by
    intro a b hlen hSB hpt
    let S : Set (Fin 1 → ℝ) := {y | a ≤ y 0 ∧ y 0 ≤ b}
    have hvolB : (volume : Measure (Fin 1 → ℝ)) B = ENNReal.ofReal (2 * r) :=
      volume_ball_fin_one 0 r
    have hvolS : (volume : Measure (Fin 1 → ℝ)) S = ENNReal.ofReal (r / 4) := by
      rw [volume_Icc_fin_one a b, hlen]
    have hint : ENNReal.ofReal (r / 2) * (volume : Measure (Fin 1 → ℝ)) S ≤
        ∫⁻ y in B, ‖y 0 - m‖ₑ ∂(volume : Measure (Fin 1 → ℝ)) := by
      calc ENNReal.ofReal (r / 2) * (volume : Measure (Fin 1 → ℝ)) S
          = ∫⁻ _ in S, ENNReal.ofReal (r / 2) ∂(volume : Measure (Fin 1 → ℝ)) :=
            (setLIntegral_const S _).symm
        _ ≤ ∫⁻ y in S, ‖y 0 - m‖ₑ ∂(volume : Measure (Fin 1 → ℝ)) :=
            setLIntegral_mono' (measurableSet_Icc.preimage (measurable_pi_apply 0)) fun y hy ↦ by
              rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hpt y hy)
        _ ≤ ∫⁻ y in B, ‖y 0 - m‖ₑ ∂(volume : Measure (Fin 1 → ℝ)) := lintegral_mono_set hSB
    rw [setLAverage_eq, hvolB,
      ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
        (.inl ENNReal.ofReal_ne_top)]
    refine le_trans ?_ hint
    rw [hvolS, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [show r / 16 * (2 * r) = r / 2 * (r / 4) by ring])
  have hlow : ENNReal.ofReal (r / 16) ≤
      ⨍⁻ y in B, ‖y 0 - m‖ₑ ∂(volume : Measure (Fin 1 → ℝ)) := by
    rcases le_or_gt m 0 with hm | hm
    · refine hsub_int (a := r / 2) (b := 3 * r / 4) (by ring)
        (fun y ⟨hy1, hy2⟩ ↦ ?_) (fun y ⟨hy1, _⟩ ↦ by linarith [le_abs_self (y 0 - m)])
      rw [Metric.mem_ball, dist_fin_one, Pi.zero_apply, sub_zero, abs_of_nonneg (by linarith)]
      linarith
    · refine hsub_int (a := -(3 * r / 4)) (b := -(r / 2)) (by ring)
        (fun y ⟨hy1, hy2⟩ ↦ ?_) (fun y ⟨_, hy2⟩ ↦ by linarith [neg_le_abs (y 0 - m)])
      rw [Metric.mem_ball, dist_fin_one, Pi.zero_apply, sub_zero, abs_of_nonpos (by linarith)]
      linarith
  have hle : ENNReal.ofReal (r / 16) ≤ (M : ℝ≥0∞) :=
    hlow.trans ((TauCeti.setLAverage_enorm_sub_setAverage_le_bmoSeminorm _ volume 0 r).trans hM)
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg M)] at hle
  dsimp [r] at hle
  linarith

/-- For every Muckenhoupt weight `w ∈ A_∞(volume)` on `Fin 1 → ℝ`, the coordinate function
`x ↦ x 0` does not belong to `BMO(volume.withDensity w)`. -/
theorem IsMuckenhouptInfty.not_memBMO_coord_withDensity {w : (Fin 1 → ℝ) → ℝ≥0∞}
    (hw : IsMuckenhouptInfty volume w) :
    ¬ TauCeti.MemBMO (fun x : Fin 1 → ℝ ↦ x 0) (volume.withDensity w) := by
  rw [hw.memBMO_withDensity_iff]
  exact not_memBMO_coord_volume

/-- The unbounded function `x ↦ Real.log (1 + |x 0|)` on `Fin 1 → ℝ` belongs to `BMO(volume)`. -/
theorem memBMO_log_one_add_abs_fin_one :
    TauCeti.MemBMO (fun x : Fin 1 → ℝ ↦ Real.log (1 + |x 0|)) volume := by
  let b : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.log (1 + |x 0|)
  have hb_cont : Continuous b :=
    Continuous.log (continuous_const.add (continuous_abs.comp (continuous_apply 0)))
      fun x ↦ by positivity
  rw [memBMO_iff_infOscillationSeminorm_lt_top]
  refine ⟨hb_cont.locallyIntegrable, ?_⟩
  obtain ⟨C₀, _, hsum⟩ :=
    exists_level_decay_const one_pos (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 3
  let K : ℝ≥0∞ := max (ENNReal.ofReal (Real.log 3))
    ((C₀ : ℝ≥0∞) ^ (1 : ℝ) * ENNReal.ofReal (Real.log 2) ^ (1 : ℝ))
  have hK_lt : K < ∞ := max_lt ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg zero_le_one ENNReal.coe_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg zero_le_one ENNReal.ofReal_ne_top))
  refine (infOscillationSeminorm_le_of_forall fun c r ↦ ?_).trans_lt hK_lt
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, by simp [ball_eq_empty.2 hr]⟩
  let M_B : ℝ := 1 + |c 0| + r
  have hMB_pos : 0 < M_B := by positivity
  refine ⟨Real.log M_B, ?_⟩
  by_cases hcase : 2 * r ≤ 1 + |c 0|
  · have hB₀ : (volume : Measure (Fin 1 → ℝ)) (ball c r) ≠ 0 :=
      (measure_ball_pos volume c hr).ne'
    have hB_top : (volume : Measure (Fin 1 → ℝ)) (ball c r) ≠ ∞ := measure_ball_lt_top.ne
    have hmono : ∫⁻ y in ball c r, ‖b y - Real.log M_B‖ₑ ∂volume ≤
        ∫⁻ _ in ball c r, ENNReal.ofReal (Real.log 3) ∂volume := by
      refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
      have hdist : |y 0 - c 0| < r := by simpa [Metric.mem_ball, dist_fin_one] using hy
      have hy_hi : 1 + |y 0| ≤ M_B := by
        dsimp [M_B]; linarith [abs_sub_abs_le_abs_sub (y 0) (c 0)]
      have hy_lo : (1 + |c 0|) / 2 ≤ 1 + |y 0| := by
        linarith [abs_sub_abs_le_abs_sub (c 0) (y 0), abs_sub_comm (c 0) (y 0)]
      have hratio_ge : 1 ≤ M_B / (1 + |y 0|) := (one_le_div (by positivity)).2 hy_hi
      have hratio_le : M_B / (1 + |y 0|) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        dsimp [M_B]; linarith
      have hdiff : b y - Real.log M_B = -Real.log (M_B / (1 + |y 0|)) := by
        dsimp [b]
        rw [Real.log_div hMB_pos.ne' (by positivity)]; ring
      rw [Real.eNorm_eq_ofReal_abs, hdiff, abs_neg,
        abs_of_nonneg (Real.log_nonneg hratio_ge)]
      exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by positivity) hratio_le)
    rw [setLAverage_eq]
    refine (ENNReal.div_le_div_right hmono _).trans ?_
    rw [setLIntegral_const, ENNReal.mul_div_cancel_right hB₀ hB_top]
    exact le_max_left _ _
  · push Not at hcase
    have hMB_le : M_B ≤ 3 * r := by dsimp [M_B]; linarith
    have hdec : ∀ k : ℕ,
        (volume : Measure (Fin 1 → ℝ))
            {y ∈ ball c r | Real.log 2 * (k : ℝ) < ‖b y - Real.log M_B‖} ≤
          ((3 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) *
            (volume : Measure (Fin 1 → ℝ)) (ball c r) := fun k ↦ by
      have hsub : {y ∈ ball c r | Real.log 2 * (k : ℝ) < ‖b y - Real.log M_B‖} ⊆
          ball 0 (3 * r * (1 / 2 : ℝ) ^ k) := by
        intro y ⟨hyB, hyk⟩
        have hdist : |y 0 - c 0| < r := by simpa [Metric.mem_ball, dist_fin_one] using hyB
        have hy_hi : 1 + |y 0| ≤ M_B := by
          dsimp [M_B]; linarith [abs_sub_abs_le_abs_sub (y 0) (c 0)]
        have hdiff : ‖b y - Real.log M_B‖ = Real.log (M_B / (1 + |y 0|)) := by
          change |Real.log (1 + |y 0|) - Real.log M_B| = Real.log (M_B / (1 + |y 0|))
          rw [← neg_sub, abs_neg, ← Real.log_div hMB_pos.ne' (by positivity),
            abs_of_nonneg (Real.log_nonneg ((one_le_div (by positivity)).2 hy_hi))]
        rw [hdiff] at hyk
        have hlog2k : Real.log 2 * (k : ℝ) = Real.log ((2 : ℝ) ^ k) := by
          rw [Real.log_pow, mul_comm]
        rw [hlog2k, Real.log_lt_log_iff (by positivity) (by positivity),
          lt_div_iff₀ (by positivity)] at hyk
        have hy0_lt : |y 0| < 3 * r * (1 / 2 : ℝ) ^ k := by
          have hpos2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
          have h1 : (2 : ℝ) ^ k * |y 0| < 3 * r := by
            linarith [show (2 : ℝ) ^ k * (1 + |y 0|) = (2 : ℝ) ^ k + (2 : ℝ) ^ k * |y 0| by ring]
          have h2 : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
          rw [h2, ← div_eq_mul_inv, lt_div_iff₀ hpos2k]
          linarith
        rw [Metric.mem_ball, dist_fin_one, Pi.zero_apply, sub_zero]
        exact hy0_lt
      calc (volume : Measure (Fin 1 → ℝ))
              {y ∈ ball c r | Real.log 2 * (k : ℝ) < ‖b y - Real.log M_B‖}
          ≤ (volume : Measure (Fin 1 → ℝ)) (ball 0 (3 * r * (1 / 2 : ℝ) ^ k)) :=
            measure_mono hsub
        _ = ENNReal.ofReal (2 * (3 * r * (1 / 2 : ℝ) ^ k)) :=
            volume_ball_fin_one 0 (3 * r * (1 / 2 : ℝ) ^ k)
        _ = ((3 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) *
              (volume : Measure (Fin 1 → ℝ)) (ball c r) := by
            rw [volume_ball_fin_one c r, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; push_cast; ring
    have hbound := hsum measurableSet_ball measure_ball_lt_top.ne
      (hb_cont.sub continuous_const).aestronglyMeasurable (Real.log_pos one_lt_two) hdec
    calc ⨍⁻ y in ball c r, ‖b y - Real.log M_B‖ₑ ∂volume
        = ⨍⁻ y in ball c r, ‖b y - Real.log M_B‖ₑ ^ (1 : ℝ) ∂volume := by simp
      _ ≤ (C₀ : ℝ≥0∞) ^ (1 : ℝ) * ENNReal.ofReal (Real.log 2) ^ (1 : ℝ) := hbound
      _ ≤ K := le_max_right _ _

/-- **Nontrivial weighted `BMO` witness on `Fin 1 → ℝ`**: there exist an unbounded non-constant
Muckenhoupt weight `w ∈ A_∞(volume)` (`w x = |x 0| ^ (-1 / 2)`) and an unbounded function
`b : (Fin 1 → ℝ) → ℝ` (`b x = Real.log (1 + |x 0|)`) such that
`TauCeti.MemBMO b (volume.withDensity w)` and
`0 < TauCeti.bmoSeminorm b (volume.withDensity w)`. -/
theorem exists_unbounded_memBMO_withDensity_fin_one :
    ∃ (w : (Fin 1 → ℝ) → ℝ≥0∞) (b : (Fin 1 → ℝ) → ℝ),
      IsMuckenhouptInfty volume w ∧
      (∀ M : ℝ≥0, ∃ x : Fin 1 → ℝ, (M : ℝ≥0∞) < w x ∧ w x < ∞) ∧
      (∀ M : ℝ, ∃ x : Fin 1 → ℝ, M < b x) ∧
      TauCeti.MemBMO b (volume.withDensity w) ∧
      0 < TauCeti.bmoSeminorm b (volume.withDensity w) := by
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he_mp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  let w : (Fin 1 → ℝ) → ℝ≥0∞ := fun x ↦ realPowerWeight (-1 / 2) (x 0)
  have hw_meas : Measurable w :=
    (measurable_realPowerWeight (-1 / 2)).comp (measurable_pi_apply 0)
  have hw_ae : ∀ᵐ x ∂(volume : Measure (Fin 1 → ℝ)), 0 < w x ∧ w x < ∞ :=
    he_mp.quasiMeasurePreserving.ae (ae_realPowerWeight_pos_lt_top (-1 / 2))
  have hw_A2 : IsMuckenhouptWeight volume 2 w := by
    have hreal : IsMuckenhouptWeight (volume : Measure ℝ) 2 (realPowerWeight (-1 / 2)) :=
      isMuckenhouptWeight_realPowerWeight one_lt_two (by norm_num) (by norm_num)
    rw [isMuckenhouptWeight_iff]
    refine ⟨hw_meas.aemeasurable, hw_ae, ?_⟩
    have hle : muckenhouptConst volume 2 w ≤
        muckenhouptConst (volume : Measure ℝ) 2 (realPowerWeight (-1 / 2)) := by
      rw [muckenhouptConst_le_iff]
      intro c r hr
      have hmap : (volume : Measure (Fin 1 → ℝ)).map e = (1 : ℝ≥0∞) • (volume : Measure ℝ) := by
        rw [one_smul]; exact he_mp.map_eq
      have h1 : (⨍⁻ y in ball c r, w y ∂volume) =
          ⨍⁻ t in ball (c 0) r, realPowerWeight (-1 / 2) t ∂volume := by
        rw [← preimage_funUnique_ball c r]
        exact TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top
          (realPowerWeight (-1 / 2)) (ball (c 0) r)
      have h2 : (⨍⁻ y in ball c r, w y ^ (-(1 / (2 - 1 : ℝ))) ∂volume) =
          ⨍⁻ t in ball (c 0) r,
            realPowerWeight (-1 / 2) t ^ (-(1 / (2 - 1 : ℝ))) ∂volume := by
        rw [← preimage_funUnique_ball c r]
        exact TauCeti.setLAverage_comp_preimage_of_map_eq_smul hmap one_ne_zero ENNReal.one_ne_top
          (fun t ↦ realPowerWeight (-1 / 2) t ^ (-(1 / (2 - 1 : ℝ)))) (ball (c 0) r)
      rw [h1, h2]
      exact mul_rpow_setLAverage_le_muckenhouptConst volume 2 (realPowerWeight (-1 / 2)) (c 0) hr
    exact hle.trans_lt (isMuckenhouptWeight_iff.mp hreal).2.2
  have hw_inf : IsMuckenhouptInfty volume w := hw_A2.isMuckenhouptInfty one_lt_two
  let b : (Fin 1 → ℝ) → ℝ := fun x ↦ Real.log (1 + |x 0|)
  have hb_vol : TauCeti.MemBMO b volume := memBMO_log_one_add_abs_fin_one
  have hb_w : TauCeti.MemBMO b (volume.withDensity w) := hw_inf.memBMO_withDensity hb_vol
  refine ⟨w, b, hw_inf, ?_, ?_, hb_w, ?_⟩
  · intro M
    let t : ℝ := ((M : ℝ) + 1) ^ (-2 : ℝ)
    have hbase : 0 ≤ (M : ℝ) + 1 := by positivity
    have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
    have hwt : w (fun _ ↦ t) = ENNReal.ofReal ((M : ℝ) + 1) := by
      change realPowerWeight (-1 / 2) t = ENNReal.ofReal ((M : ℝ) + 1)
      rw [realPowerWeight_apply, Real.eNorm_eq_ofReal ht_pos.le,
        ENNReal.ofReal_rpow_of_pos ht_pos]
      dsimp only [t]
      rw [← Real.rpow_mul hbase]
      norm_num
    refine ⟨fun _ ↦ t, ?_, hwt ▸ ENNReal.ofReal_lt_top⟩
    rw [hwt, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_one _)
  · intro M
    let s : ℝ := max M 0 + 1
    refine ⟨fun _ ↦ Real.exp s, ?_⟩
    dsimp [b]
    have hexp_pos : 0 < Real.exp s := Real.exp_pos s
    have hs_le : s ≤ Real.log (1 + |Real.exp s|) := by
      have h1 : Real.log (Real.exp s) ≤ Real.log (1 + |Real.exp s|) := by
        rw [abs_of_pos hexp_pos]
        exact Real.log_le_log hexp_pos (by linarith)
      rwa [Real.log_exp] at h1
    have hM_lt : M < s := (le_max_left M 0).trans_lt (lt_add_one _)
    exact hM_lt.trans_le hs_le
  · by_contra hle
    have h0 : TauCeti.bmoSeminorm b (volume.withDensity w) = 0 :=
      nonpos_iff_eq_zero.1 (not_lt.1 hle)
    obtain ⟨C₂, _, hle₂⟩ := hw_inf.exists_bmoSeminorm_le_withDensity (F := ℝ)
    have h0_vol : TauCeti.bmoSeminorm b volume = 0 :=
      nonpos_iff_eq_zero.1 ((hle₂ hb_vol.locallyIntegrable.aestronglyMeasurable).trans
        (by simp [h0]))
    obtain ⟨c₀, hc₀⟩ := (TauCeti.bmoSeminorm_eq_zero_iff hb_vol.locallyIntegrable).1 h0_vol
    have hb_cont : Continuous b :=
      Continuous.log (continuous_const.add (continuous_abs.comp (continuous_apply 0)))
        fun x ↦ by positivity
    have heq := (hb_cont.ae_eq_iff_eq volume continuous_const).1 hc₀
    have h_at_0 : b 0 = c₀ := congr_fun heq 0
    have h_at_1 : b (fun _ ↦ 1) = c₀ := congr_fun heq (fun _ ↦ 1)
    have hb0 : b 0 = 0 := by simp [b]
    have hb1 : 0 < b (fun _ ↦ 1) := by dsimp [b]; exact Real.log_pos (by norm_num)
    linarith

end Witnesses

end MeasureTheory

end
