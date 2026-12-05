module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Local Essential Oscillation and Keller's Space $H^{\alpha, 1}$: Definitions and Seminorm Structure

Local essential oscillation on metric-measure spaces, Keller's generalized bounded-variation space
$H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$ of $L^1$-averaged multi-scale oscillation, the real
`essSup - essInf` formula, universal lower semicontinuity and Borel measurability, vector-space and
seminorm calculus, and $\mu|_s$-almost-everywhere definiteness.

## Main declarations

- `MeasureTheory.localEssOsc`, `MeasureTheory.eIntegratedEssOsc`,
  `MeasureTheory.integratedEssOsc`, `MeasureTheory.eOscHolderSeminorm`,
  `MeasureTheory.oscHolderSeminorm`, `MeasureTheory.eOscHolderNorm`,
  `MeasureTheory.oscHolderNorm`, `MeasureTheory.MemOscHolder`: local essential oscillation,
  integrated $L^1$ oscillation, Keller's multi-scale seminorms and $L^1$-augmented norms, and
  membership in $H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$.
- `MeasureTheory.localEssOsc_eq_ofReal_essSup_sub_essInf`,
  `MeasureTheory.toReal_localEssOsc_eq_essSup_sub_essInf`,
  `MeasureTheory.MemLp.localEssOsc_eq_ofReal_essSup_sub_essInf`,
  `MeasureTheory.MemLp.toReal_localEssOsc_eq_essSup_sub_essInf`: real `essSup - essInf` formulas.
- `MeasureTheory.lowerSemicontinuous_localEssOsc`, `MeasureTheory.measurable_localEssOsc`,
  `MeasureTheory.integral_toReal_localEssOsc_eq_integratedEssOsc`: universal lower semicontinuity,
  Borel measurability, and Bochner-integral identification.
- `MeasureTheory.oscHolderSubmodule`, `MeasureTheory.oscHolderSeminorm_add_le`,
  `MeasureTheory.oscHolderNorm_add_le`, `MeasureTheory.oscHolderSeminorm_const_smul`,
  `MeasureTheory.oscHolderNorm_const_smul`,
  `MeasureTheory.MemOscHolder.ae_eq_zero_of_oscHolderNorm_eq_zero`: submodule/seminorm structure
  and $\mu|_s$-almost-everywhere definiteness.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Foundational definitions and structural API -/

section EMetricDefs
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace E]
/-- Local essential oscillation $\mathrm{osc}_\mu(f, s, \varepsilon, x) \in [0, \infty]$ of
`f : X → E` on `Metric.ball x ε ∩ s` with respect to the self-product measure
`(μ.restrict (Metric.ball x ε ∩ s)).prod (μ.restrict (Metric.ball x ε ∩ s))`. -/
noncomputable def localEssOsc (f : X → E) (s : Set X) (ε : ℝ) (x : X)
    (μ : Measure X := by volume_tac) : ℝ≥0∞ :=
  essSup (fun p : X × X ↦ edist (f p.1) (f p.2))
    ((μ.restrict (Metric.ball x ε ∩ s)).prod (μ.restrict (Metric.ball x ε ∩ s)))

/-- Explicit unfolding of `localEssOsc`. -/
theorem localEssOsc_def (f : X → E) (s : Set X) (ε : ℝ) (x : X) (μ : Measure X) :
    localEssOsc f s ε x μ = essSup (fun p : X × X ↦ edist (f p.1) (f p.2))
      ((μ.restrict (Metric.ball x ε ∩ s)).prod (μ.restrict (Metric.ball x ε ∩ s))) := by rfl

/-- Extended integrated $L^1$ oscillation $\int_s \mathrm{osc}_\mu(f, s, \varepsilon, x)\,d\mu(x)$
of `f : X → E` on `(s, μ)` at scale `ε`. -/
noncomputable def eIntegratedEssOsc (f : X → E) (s : Set X) (ε : ℝ)
    (μ : Measure X := by volume_tac) : ℝ≥0∞ :=
  ∫⁻ x in s, localEssOsc f s ε x μ ∂μ

/-- Explicit unfolding of `eIntegratedEssOsc`. -/
theorem eIntegratedEssOsc_def (f : X → E) (s : Set X) (ε : ℝ) (μ : Measure X) :
    eIntegratedEssOsc f s ε μ = ∫⁻ x in s, localEssOsc f s ε x μ ∂μ := by rfl

/-- Real-valued integrated $L^1$ oscillation `(eIntegratedEssOsc f s ε μ).toReal`. -/
noncomputable def integratedEssOsc (f : X → E) (s : Set X) (ε : ℝ)
    (μ : Measure X := by volume_tac) : ℝ :=
  (eIntegratedEssOsc f s ε μ).toReal

/-- Explicit unfolding of `integratedEssOsc`. -/
theorem integratedEssOsc_def (f : X → E) (s : Set X) (ε : ℝ) (μ : Measure X) :
    integratedEssOsc f s ε μ = (eIntegratedEssOsc f s ε μ).toReal := by rfl

/-- Extended Keller oscillation seminorm
$\sup_{0 < \varepsilon \le \varepsilon_0} \varepsilon^{-\alpha} \mathrm{Osc}_1^e(f, s,
\varepsilon; \mu) \in [0, \infty]$ of `f : X → E` on `(s, μ)`. -/
noncomputable def eOscHolderSeminorm (α ε₀ : ℝ) (f : X → E) (s : Set X)
    (μ : Measure X := by volume_tac) : ℝ≥0∞ :=
  ⨆ ε ∈ Ioc 0 ε₀, ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc f s ε μ

/-- Explicit unfolding of `eOscHolderSeminorm`. -/
theorem eOscHolderSeminorm_def (α ε₀ : ℝ) (f : X → E) (s : Set X) (μ : Measure X) :
    eOscHolderSeminorm α ε₀ f s μ =
      ⨆ ε ∈ Ioc 0 ε₀, ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc f s ε μ := by rfl

/-- Real-valued Keller oscillation seminorm `(eOscHolderSeminorm α ε₀ f s μ).toReal`. -/
noncomputable def oscHolderSeminorm (α ε₀ : ℝ) (f : X → E) (s : Set X)
    (μ : Measure X := by volume_tac) : ℝ :=
  (eOscHolderSeminorm α ε₀ f s μ).toReal

/-- Explicit unfolding of `oscHolderSeminorm`. -/
theorem oscHolderSeminorm_def (α ε₀ : ℝ) (f : X → E) (s : Set X) (μ : Measure X) :
    oscHolderSeminorm α ε₀ f s μ = (eOscHolderSeminorm α ε₀ f s μ).toReal := by rfl

/-- `integratedEssOsc` is nonnegative for all `f`, `s`, `ε`, and `μ`. -/
theorem integratedEssOsc_nonneg (f : X → E) (s : Set X) (ε : ℝ) (μ : Measure X) :
    0 ≤ integratedEssOsc f s ε μ := ENNReal.toReal_nonneg

/-- `oscHolderSeminorm` is nonnegative for all `α`, `ε₀`, `f`, `s`, and `μ`. -/
theorem oscHolderSeminorm_nonneg (α ε₀ : ℝ) (f : X → E) (s : Set X) (μ : Measure X) :
    0 ≤ oscHolderSeminorm α ε₀ f s μ := ENNReal.toReal_nonneg

/-- `localEssOsc` vanishes whenever `μ (Metric.ball x ε ∩ s) = 0`. -/
theorem localEssOsc_of_measure_eq_zero (f : X → E) {s : Set X} {ε : ℝ} {x : X} {μ : Measure X}
    (h0 : μ (Metric.ball x ε ∩ s) = 0) : localEssOsc f s ε x μ = 0 := by
  have hr : μ.restrict (Metric.ball x ε ∩ s) = 0 := Measure.restrict_eq_zero.mpr h0
  have hp : (0 : Measure X).prod (0 : Measure X) = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← univ_prod_univ, Measure.prod_prod]; simp
  simp [localEssOsc_def, hr, hp]

/-- For `ε ≤ 0`, `localEssOsc f s ε x μ = 0` because `Metric.ball x ε` is empty. -/
@[simp, grind =] theorem localEssOsc_of_nonpos (f : X → E) (s : Set X) {ε : ℝ} (hε : ε ≤ 0)
    (x : X) (μ : Measure X) : localEssOsc f s ε x μ = 0 :=
  localEssOsc_of_measure_eq_zero f (by simp [Metric.ball_eq_empty.mpr hε])

/-- `localEssOsc` on the empty set vanishes. -/
@[simp, grind =] theorem localEssOsc_empty (f : X → E) (ε : ℝ) (x : X) (μ : Measure X) :
    localEssOsc f ∅ ε x μ = 0 := localEssOsc_of_measure_eq_zero f (by simp)

@[simp, grind =] theorem localEssOsc_zero_measure (f : X → E) (s : Set X) (ε : ℝ) (x : X) :
    localEssOsc f s ε x 0 = 0 := localEssOsc_of_measure_eq_zero f (by simp)

/-- `localEssOsc` of a constant map vanishes. -/
@[simp] theorem localEssOsc_const (c : E) (s : Set X) (ε : ℝ) (x : X) (μ : Measure X) :
    localEssOsc (fun _ ↦ c) s ε x μ = 0 :=
  nonpos_iff_eq_zero.mp (essSup_le_of_ae_le 0 (Eventually.of_forall fun _ ↦ by simp))

@[simp, grind =] theorem eIntegratedEssOsc_empty (f : X → E) (ε : ℝ) (μ : Measure X) :
    eIntegratedEssOsc f ∅ ε μ = 0 := by simp [eIntegratedEssOsc_def]

@[simp, grind =] theorem integratedEssOsc_empty (f : X → E) (ε : ℝ) (μ : Measure X) :
    integratedEssOsc f ∅ ε μ = 0 := by simp [integratedEssOsc_def]

@[simp] theorem eIntegratedEssOsc_const (c : E) (s : Set X) (ε : ℝ) (μ : Measure X) :
    eIntegratedEssOsc (fun _ ↦ c) s ε μ = 0 := by simp [eIntegratedEssOsc_def]

@[simp] theorem integratedEssOsc_const (c : E) (s : Set X) (ε : ℝ) (μ : Measure X) :
    integratedEssOsc (fun _ ↦ c) s ε μ = 0 := by simp [integratedEssOsc_def]

/-- For `ε ≤ 0`, `eIntegratedEssOsc f s ε μ = 0`. -/
theorem eIntegratedEssOsc_of_nonpos (f : X → E) (s : Set X) {ε : ℝ} (hε : ε ≤ 0) (μ : Measure X) :
    eIntegratedEssOsc f s ε μ = 0 := by simp [eIntegratedEssOsc_def, localEssOsc_of_nonpos f s hε]

/-- For `ε ≤ 0`, `integratedEssOsc f s ε μ = 0`. -/
theorem integratedEssOsc_of_nonpos (f : X → E) (s : Set X) {ε : ℝ} (hε : ε ≤ 0) (μ : Measure X) :
    integratedEssOsc f s ε μ = 0 := by
  simp [integratedEssOsc_def, eIntegratedEssOsc_of_nonpos f s hε]

@[simp, grind =] theorem eOscHolderSeminorm_empty (α ε₀ : ℝ) (f : X → E) (μ : Measure X) :
    eOscHolderSeminorm α ε₀ f ∅ μ = 0 := by simp [eOscHolderSeminorm_def]

@[simp, grind =] theorem oscHolderSeminorm_empty (α ε₀ : ℝ) (f : X → E) (μ : Measure X) :
    oscHolderSeminorm α ε₀ f ∅ μ = 0 := by simp [oscHolderSeminorm_def]

/-- `eOscHolderSeminorm` of a constant map vanishes. -/
@[simp] theorem eOscHolderSeminorm_const (α ε₀ : ℝ) (c : E) (s : Set X) (μ : Measure X) :
    eOscHolderSeminorm α ε₀ (fun _ ↦ c) s μ = 0 := by simp [eOscHolderSeminorm_def]

/-- `oscHolderSeminorm` of a constant map vanishes. -/
@[simp] theorem oscHolderSeminorm_const (α ε₀ : ℝ) (c : E) (s : Set X) (μ : Measure X) :
    oscHolderSeminorm α ε₀ (fun _ ↦ c) s μ = 0 := by simp [oscHolderSeminorm_def]

/-- For nonpositive scale threshold `ε₀ ≤ 0`, `eOscHolderSeminorm α ε₀ f s μ = 0`. -/
theorem eOscHolderSeminorm_of_nonpos (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≤ 0) (f : X → E) (s : Set X)
    (μ : Measure X) : eOscHolderSeminorm α ε₀ f s μ = 0 := by
  simp [eOscHolderSeminorm_def, Ioc_eq_empty_of_le hε₀]

/-- For nonpositive scale threshold `ε₀ ≤ 0`, `oscHolderSeminorm α ε₀ f s μ = 0`. -/
theorem oscHolderSeminorm_of_nonpos (α : ℝ) {ε₀ : ℝ} (hε₀ : ε₀ ≤ 0) (f : X → E) (s : Set X)
    (μ : Measure X) : oscHolderSeminorm α ε₀ f s μ = 0 := by
  simp [oscHolderSeminorm_def, eOscHolderSeminorm_of_nonpos α hε₀]

/-- Scale monotonicity of `localEssOsc` (`ε₁ ≤ ε₂`) under an `s`-finite measure. -/
theorem localEssOsc_mono_scale (f : X → E) (s : Set X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : X)
    (μ : Measure X) [SFinite μ] : localEssOsc f s ε₁ x μ ≤ localEssOsc f s ε₂ x μ := by
  have hle : μ.restrict (Metric.ball x ε₁ ∩ s) ≤ μ.restrict (Metric.ball x ε₂ ∩ s) :=
    Measure.restrict_mono (inter_subset_inter_left s (Metric.ball_subset_ball hε)) le_rfl
  exact essSup_mono_measure' (Measure.prod_mono hle hle)

/-- Subset monotonicity of `localEssOsc` (`s ⊆ t`) under an `s`-finite measure. -/
theorem localEssOsc_mono_set (f : X → E) {s t : Set X} (hst : s ⊆ t) (ε : ℝ) (x : X)
    (μ : Measure X) [SFinite μ] : localEssOsc f s ε x μ ≤ localEssOsc f t ε x μ := by
  have hle : μ.restrict (Metric.ball x ε ∩ s) ≤ μ.restrict (Metric.ball x ε ∩ t) :=
    Measure.restrict_mono (inter_subset_inter_right _ hst) le_rfl
  exact essSup_mono_measure' (Measure.prod_mono hle hle)

/-- Scale monotonicity of `eIntegratedEssOsc` (`ε₁ ≤ ε₂`) under an `s`-finite measure. -/
theorem eIntegratedEssOsc_mono_scale (f : X → E) (s : Set X) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (μ : Measure X) [SFinite μ] : eIntegratedEssOsc f s ε₁ μ ≤ eIntegratedEssOsc f s ε₂ μ :=
  lintegral_mono fun x ↦ localEssOsc_mono_scale f s hε x μ

/-- Threshold monotonicity of `eOscHolderSeminorm` (`ε₁ ≤ ε₂`). -/
theorem eOscHolderSeminorm_mono_threshold (α : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (f : X → E)
    (s : Set X) (μ : Measure X) :
    eOscHolderSeminorm α ε₁ f s μ ≤ eOscHolderSeminorm α ε₂ f s μ :=
  biSup_mono (Ioc_subset_Ioc_right hε)

/-- Almost-everywhere invariance of `localEssOsc` on `(s, μ)`. -/
theorem localEssOsc_congr_ae {f g : X → E} {s : Set X} {μ : Measure X}
    (hfg : f =ᵐ[μ.restrict s] g) (ε : ℝ) (x : X) :
    localEssOsc f s ε x μ = localEssOsc g s ε x μ := by
  have hν : f =ᵐ[μ.restrict (Metric.ball x ε ∩ s)] g :=
    ae_mono (Measure.restrict_mono inter_subset_right le_rfl) hfg
  refine essSup_congr_ae (((Measure.quasiMeasurePreserving_fst.ae hν).and
    (Measure.quasiMeasurePreserving_snd.ae hν)).mono fun p hp ↦ ?_)
  dsimp only; rw [hp.1, hp.2]

/-- Almost-everywhere invariance of `eIntegratedEssOsc` on `(s, μ)`. -/
theorem eIntegratedEssOsc_congr_ae {f g : X → E} {s : Set X} {μ : Measure X}
    (hfg : f =ᵐ[μ.restrict s] g) (ε : ℝ) :
    eIntegratedEssOsc f s ε μ = eIntegratedEssOsc g s ε μ := by
  simp_rw [eIntegratedEssOsc_def, localEssOsc_congr_ae hfg ε]

/-- Almost-everywhere invariance of `eOscHolderSeminorm` on `(s, μ)`. -/
theorem eOscHolderSeminorm_congr_ae (α ε₀ : ℝ) {f g : X → E} {s : Set X} {μ : Measure X}
    (hfg : f =ᵐ[μ.restrict s] g) :
    eOscHolderSeminorm α ε₀ f s μ = eOscHolderSeminorm α ε₀ g s μ := by
  simp_rw [eOscHolderSeminorm_def, eIntegratedEssOsc_congr_ae hfg]

/-- Almost-everywhere invariance of `oscHolderSeminorm` on `(s, μ)`. -/
theorem oscHolderSeminorm_congr_ae (α ε₀ : ℝ) {f g : X → E} {s : Set X} {μ : Measure X}
    (hfg : f =ᵐ[μ.restrict s] g) :
    oscHolderSeminorm α ε₀ f s μ = oscHolderSeminorm α ε₀ g s μ := by
  rw [oscHolderSeminorm_def, oscHolderSeminorm_def, eOscHolderSeminorm_congr_ae α ε₀ hfg]
end EMetricDefs

section NormedDefs
variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
/-- Extended Keller oscillation norm
`eOscHolderSeminorm α ε₀ f s μ + eLpNorm f 1 (μ.restrict s)`. -/
noncomputable def eOscHolderNorm (α ε₀ : ℝ) (f : X → F) (s : Set X)
    (μ : Measure X := by volume_tac) : ℝ≥0∞ :=
  eOscHolderSeminorm α ε₀ f s μ + eLpNorm f 1 (μ.restrict s)

/-- Explicit unfolding of `eOscHolderNorm`. -/
theorem eOscHolderNorm_def (α ε₀ : ℝ) (f : X → F) (s : Set X) (μ : Measure X) :
    eOscHolderNorm α ε₀ f s μ = eOscHolderSeminorm α ε₀ f s μ + eLpNorm f 1 (μ.restrict s) := by
  rfl

/-- Real-valued Keller oscillation norm `oscHolderSeminorm α ε₀ f s μ + ∫ x in s, ‖f x‖ ∂μ`. -/
noncomputable def oscHolderNorm (α ε₀ : ℝ) (f : X → F) (s : Set X)
    (μ : Measure X := by volume_tac) : ℝ :=
  oscHolderSeminorm α ε₀ f s μ + ∫ x in s, ‖f x‖ ∂μ

/-- Explicit unfolding of `oscHolderNorm`. -/
theorem oscHolderNorm_def (α ε₀ : ℝ) (f : X → F) (s : Set X) (μ : Measure X) :
    oscHolderNorm α ε₀ f s μ = oscHolderSeminorm α ε₀ f s μ + ∫ x in s, ‖f x‖ ∂μ := by rfl

/-- Membership predicate for Keller's generalized bounded-variation space
$H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$: Bochner integrability on `(s, μ)` and finite
`eOscHolderSeminorm`. -/
def MemOscHolder (α ε₀ : ℝ) (f : X → F) (s : Set X) (μ : Measure X := by volume_tac) : Prop :=
  IntegrableOn f s μ ∧ eOscHolderSeminorm α ε₀ f s μ ≠ ⊤

/-- Defining equivalence for `MemOscHolder`. -/
@[simp, grind =] theorem memOscHolder_iff {α ε₀ : ℝ} {f : X → F} {s : Set X} {μ : Measure X} :
    MemOscHolder α ε₀ f s μ ↔ IntegrableOn f s μ ∧ eOscHolderSeminorm α ε₀ f s μ ≠ ⊤ := Iff.rfl

/-- Strict-inequality (`< ⊤`) characterization of `MemOscHolder`. -/
theorem memOscHolder_iff_lt_top {α ε₀ : ℝ} {f : X → F} {s : Set X} {μ : Measure X} :
    MemOscHolder α ε₀ f s μ ↔ IntegrableOn f s μ ∧ eOscHolderSeminorm α ε₀ f s μ < ⊤ := by
  rw [memOscHolder_iff, lt_top_iff_ne_top]

/-- Characterization of `MemOscHolder` via `AEStronglyMeasurable` and `eOscHolderNorm ≠ ⊤`. -/
theorem memOscHolder_iff_eOscHolderNorm_ne_top {α ε₀ : ℝ} {f : X → F} {s : Set X}
    {μ : Measure X} :
    MemOscHolder α ε₀ f s μ ↔
      AEStronglyMeasurable f (μ.restrict s) ∧ eOscHolderNorm α ε₀ f s μ ≠ ⊤ := by
  rw [memOscHolder_iff, IntegrableOn, Integrable, hasFiniteIntegral_iff_eNorm,
    eOscHolderNorm_def, ENNReal.add_ne_top]
  refine ⟨fun ⟨⟨hm, hfin⟩, hosc⟩ ↦ ⟨hm, hosc, ?_⟩, fun ⟨hm, hosc, hlp⟩ ↦ ⟨⟨hm, ?_⟩, hosc⟩⟩
  · rw [eLpNorm_one_eq_lintegral_eNorm hm]; exact hfin.ne
  · rw [eLpNorm_one_eq_lintegral_eNorm hm] at hlp; exact hlp.lt_top

/-- Bochner integrability projection from `MemOscHolder`. -/
theorem MemOscHolder.integrableOn {α ε₀ : ℝ} {f : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₀ f s μ) : IntegrableOn f s μ := hf.1

/-- Finiteness (`≠ ⊤`) of `eOscHolderSeminorm` from `MemOscHolder`. -/
theorem MemOscHolder.eOscHolderSeminorm_ne_top {α ε₀ : ℝ} {f : X → F} {s : Set X}
    {μ : Measure X} (hf : MemOscHolder α ε₀ f s μ) : eOscHolderSeminorm α ε₀ f s μ ≠ ⊤ := hf.2

/-- Strict finiteness (`< ⊤`) of `eOscHolderSeminorm` from `MemOscHolder`. -/
theorem MemOscHolder.eOscHolderSeminorm_lt_top {α ε₀ : ℝ} {f : X → F} {s : Set X}
    {μ : Measure X} (hf : MemOscHolder α ε₀ f s μ) : eOscHolderSeminorm α ε₀ f s μ < ⊤ :=
  hf.2.lt_top

/-- Finiteness (`≠ ⊤`) of `eOscHolderNorm` from `MemOscHolder`. -/
theorem MemOscHolder.eOscHolderNorm_ne_top {α ε₀ : ℝ} {f : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₀ f s μ) : eOscHolderNorm α ε₀ f s μ ≠ ⊤ :=
  (memOscHolder_iff_eOscHolderNorm_ne_top.mp hf).2

/-- For `hf : MemOscHolder α ε₀ f s μ`, `ofReal (oscHolderSeminorm ...)` recovers
`eOscHolderSeminorm`. -/
theorem MemOscHolder.ofReal_oscHolderSeminorm {α ε₀ : ℝ} {f : X → F} {s : Set X}
    {μ : Measure X} (hf : MemOscHolder α ε₀ f s μ) :
    ENNReal.ofReal (oscHolderSeminorm α ε₀ f s μ) = eOscHolderSeminorm α ε₀ f s μ :=
  ENNReal.ofReal_toReal hf.2

/-- For `hf : MemOscHolder α ε₀ f s μ`, `(eOscHolderNorm α ε₀ f s μ).toReal = oscHolderNorm ...`. -/
theorem MemOscHolder.toReal_eOscHolderNorm {α ε₀ : ℝ} {f : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₀ f s μ) :
    (eOscHolderNorm α ε₀ f s μ).toReal = oscHolderNorm α ε₀ f s μ := by
  have hlp : eLpNorm f 1 (μ.restrict s) ≠ ⊤ :=
    (ENNReal.add_ne_top.mp hf.eOscHolderNorm_ne_top).2
  rw [eOscHolderNorm_def, ENNReal.toReal_add hf.2 hlp, oscHolderNorm_def, oscHolderSeminorm_def,
    eLpNorm_one_eq_lintegral_eNorm hf.1.1, ← integral_norm_eq_lintegral_eNorm hf.1.1]

/-- For `hf : MemOscHolder α ε₀ f s μ` and `ε ∈ Set.Ioc 0 ε₀`, `eIntegratedEssOsc f s ε μ ≠ ⊤`. -/
theorem MemOscHolder.eIntegratedEssOsc_ne_top {α ε₀ : ℝ} {f : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₀ f s μ) {ε : ℝ} (hε : ε ∈ Ioc 0 ε₀) :
    eIntegratedEssOsc f s ε μ ≠ ⊤ := by
  intro htop
  have hc0 : ENNReal.ofReal (ε ^ (-α)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hε.1 (-α))).ne'
  have hle : ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc f s ε μ ≤
      eOscHolderSeminorm α ε₀ f s μ :=
    le_biSup (fun r ↦ ENNReal.ofReal (r ^ (-α)) * eIntegratedEssOsc f s r μ) hε
  rw [htop, ENNReal.mul_top hc0, top_le_iff] at hle; exact hf.2 hle

/-- `oscHolderNorm` is nonnegative for all `α`, `ε₀`, `f`, `s`, and `μ`. -/
theorem oscHolderNorm_nonneg (α ε₀ : ℝ) (f : X → F) (s : Set X) (μ : Measure X) :
    0 ≤ oscHolderNorm α ε₀ f s μ :=
  add_nonneg (oscHolderSeminorm_nonneg α ε₀ f s μ) (integral_nonneg fun _ ↦ norm_nonneg _)

@[simp, grind =] theorem eOscHolderSeminorm_zero (α ε₀ : ℝ) (s : Set X) (μ : Measure X) :
    eOscHolderSeminorm α ε₀ (0 : X → F) s μ = 0 := eOscHolderSeminorm_const α ε₀ 0 s μ

@[simp, grind =] theorem oscHolderSeminorm_zero (α ε₀ : ℝ) (s : Set X) (μ : Measure X) :
    oscHolderSeminorm α ε₀ (0 : X → F) s μ = 0 := oscHolderSeminorm_const α ε₀ 0 s μ

@[simp, grind =] theorem eOscHolderNorm_zero (α ε₀ : ℝ) (s : Set X) (μ : Measure X) :
    eOscHolderNorm α ε₀ (0 : X → F) s μ = 0 := by simp [eOscHolderNorm_def]

@[simp, grind =] theorem oscHolderNorm_zero (α ε₀ : ℝ) (s : Set X) (μ : Measure X) :
    oscHolderNorm α ε₀ (0 : X → F) s μ = 0 := by simp [oscHolderNorm_def]

/-- The zero function belongs to $H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$ for every `(s, μ)`. -/
theorem MemOscHolder.zero (α ε₀ : ℝ) (s : Set X) (μ : Measure X) :
    MemOscHolder α ε₀ (0 : X → F) s μ := ⟨integrableOn_zero, by simp⟩

/-- Every function belongs to $H^{\alpha, 1}_{\varepsilon_0}(\emptyset, \mu)$. -/
theorem memOscHolder_empty (α ε₀ : ℝ) (f : X → F) (μ : Measure X) :
    MemOscHolder α ε₀ f ∅ μ := by simp

/-- Every constant map belongs to $H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$ when `μ s ≠ ⊤`. -/
theorem memOscHolder_const (α ε₀ : ℝ) (c : F) {s : Set X} {μ : Measure X} (hs : μ s ≠ ⊤) :
    MemOscHolder α ε₀ (fun _ ↦ c) s μ := ⟨integrableOn_const hs, by simp⟩

/-- Threshold monotonicity for `MemOscHolder` (`ε₁ ≤ ε₂`). -/
theorem MemOscHolder.mono_threshold {α ε₁ ε₂ : ℝ} {f : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₂ f s μ) (hε : ε₁ ≤ ε₂) : MemOscHolder α ε₁ f s μ :=
  ⟨hf.1, ne_top_of_le_ne_top hf.2 (eOscHolderSeminorm_mono_threshold α hε f s μ)⟩

/-- Almost-everywhere transfer of `MemOscHolder` on `(s, μ)`. -/
theorem MemOscHolder.congr_ae {α ε₀ : ℝ} {f g : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₀ f s μ) (hfg : f =ᵐ[μ.restrict s] g) :
    MemOscHolder α ε₀ g s μ :=
  ⟨hf.1.congr_fun_ae hfg, eOscHolderSeminorm_congr_ae α ε₀ hfg ▸ hf.2⟩

/-- Almost-everywhere equivalence of `MemOscHolder` on `(s, μ)`. -/
theorem memOscHolder_congr_ae {α ε₀ : ℝ} {f g : X → F} {s : Set X} {μ : Measure X}
    (hfg : f =ᵐ[μ.restrict s] g) :
    MemOscHolder α ε₀ f s μ ↔ MemOscHolder α ε₀ g s μ :=
  ⟨fun hf ↦ hf.congr_ae hfg, fun hg ↦ hg.congr_ae hfg.symm⟩
end NormedDefs

/-! ### Real formula, universal lower semicontinuity, and seminorm structure -/

section RealFormulaAndMeasurability
variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace E]
/-- Pointwise upper bound `edist (f y₁) (f y₂) ≤ C` on `Metric.ball x ε ∩ s` implies
`localEssOsc f s ε x μ ≤ C` when `s` is measurable. -/
theorem localEssOsc_le_of_forall_edist_le [OpensMeasurableSpace X] {f : X → E} {s : Set X}
    (hs : MeasurableSet s) {ε : ℝ} {x : X} {μ : Measure X} {C : ℝ≥0∞}
    (hC : ∀ y₁ ∈ Metric.ball x ε ∩ s, ∀ y₂ ∈ Metric.ball x ε ∩ s, edist (f y₁) (f y₂) ≤ C) :
    localEssOsc f s ε x μ ≤ C := by
  have hmem : ∀ᵐ y ∂μ.restrict (Metric.ball x ε ∩ s), y ∈ Metric.ball x ε ∩ s :=
    ae_restrict_mem (Metric.isOpen_ball.measurableSet.inter hs)
  exact essSup_le_of_ae_le C (((Measure.quasiMeasurePreserving_fst.ae hmem).and
    (Measure.quasiMeasurePreserving_snd.ae hmem)).mono fun p hp ↦ hC p.1 hp.1 p.2 hp.2)

/-- **Real `essSup - essInf` formula in `ℝ≥0∞`.** Under an `s`-finite measure `μ`, if
`0 < μ (Metric.ball x ε ∩ s)` and `f : X → ℝ` is essentially bounded above and below with respect
to `ν = μ.restrict (Metric.ball x ε ∩ s)`, then
`localEssOsc f s ε x μ = ENNReal.ofReal (essSup f ν - essInf f ν)`. -/
theorem localEssOsc_eq_ofReal_essSup_sub_essInf {f : X → ℝ} {s : Set X} {ε : ℝ} {x : X}
    {μ : Measure X} [SFinite μ] (hμ : 0 < μ (Metric.ball x ε ∩ s))
    (hb_up : IsBoundedUnder (· ≤ ·) (ae (μ.restrict (Metric.ball x ε ∩ s))) f)
    (hb_lo : IsBoundedUnder (· ≥ ·) (ae (μ.restrict (Metric.ball x ε ∩ s))) f) :
    localEssOsc f s ε x μ = ENNReal.ofReal (essSup f (μ.restrict (Metric.ball x ε ∩ s)) -
      essInf f (μ.restrict (Metric.ball x ε ∩ s))) := by
  let ν := μ.restrict (Metric.ball x ε ∩ s)
  have hν_ne : ν ≠ 0 := fun h0 ↦ hμ.ne'
    (by simpa [ν, Measure.restrict_apply_univ] using congrArg (fun m : Measure X ↦ m univ) h0)
  have : (ae ν).NeBot := ae_neBot.mpr hν_ne
  let S := essSup f ν; let I := essInf f ν
  have hae : ∀ᵐ y ∂ν, I ≤ f y ∧ f y ≤ S := (ae_essInf_le hb_lo).and (ae_le_essSup hb_up)
  have hle : localEssOsc f s ε x μ ≤ ENNReal.ofReal (S - I) := by
    refine essSup_le_of_ae_le (ENNReal.ofReal (S - I))
      (((Measure.quasiMeasurePreserving_fst.ae hae).and
        (Measure.quasiMeasurePreserving_snd.ae hae)).mono fun p hp ↦ ?_)
    dsimp only
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (abs_sub_le_iff.mpr ⟨by linarith [hp.1.2, hp.2.1],
      by linarith [hp.2.2, hp.1.1]⟩)
  refine le_antisymm hle ?_
  have hfin : localEssOsc f s ε x μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hfin]
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  suffices hδ2 : S - I - δ / 2 ≤ (localEssOsc f s ε x μ).toReal by linarith
  by_cases hpos : S - I - δ / 2 ≤ 0; · exact hpos.trans ENNReal.toReal_nonneg
  push Not at hpos
  let η := δ / 4; let A₁ : Set X := {y | S - η < f y}; let A₂ : Set X := {y | f y < I + η}
  have hA₁ : ν A₁ ≠ 0 := fun h0 ↦ by
    have hae1 : f ≤ᵐ[ν] fun _ ↦ S - η := by rw [Filter.EventuallyLE, ae_iff]; simpa [A₁] using h0
    linarith [essSup_le_of_ae_le (S - η) hae1 hb_lo.isCobounded_le, show 0 < η by positivity]
  have hA₂ : ν A₂ ≠ 0 := fun h0 ↦ by
    have hae2 : (fun _ ↦ I + η) ≤ᵐ[ν] f := by rw [Filter.EventuallyLE, ae_iff]; simpa [A₂] using h0
    linarith [le_essInf_of_ae_le (I + η) hae2 hb_up.isCobounded_ge, show 0 < η by positivity]
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
  by_contra hlt; push Not at hlt
  have hae_lt := ae_lt_of_essSup_lt hlt; rw [ae_iff] at hae_lt
  have hprod0 := measure_mono_null (s := A₁ ×ˢ A₂) (fun ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ↦ by
    rw [mem_ofPred_eq, not_lt, edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal
      ((by dsimp [A₁, A₂, η] at hy₁ hy₂; linarith : S - I - δ / 2 ≤ f y₁ - f y₂).trans
        (le_abs_self _))) hae_lt
  rw [Measure.prod_prod] at hprod0; exact mul_ne_zero hA₁ hA₂ hprod0

/-- **Real `essSup - essInf` formula in `ℝ`.** Under an `s`-finite measure `μ`, if
`0 < μ (Metric.ball x ε ∩ s)` and `f : X → ℝ` is essentially bounded above and below with respect
to `ν = μ.restrict (Metric.ball x ε ∩ s)`, then `(localEssOsc f s ε x μ).toReal =
essSup f ν - essInf f ν`. -/
theorem toReal_localEssOsc_eq_essSup_sub_essInf {f : X → ℝ} {s : Set X} {ε : ℝ} {x : X}
    {μ : Measure X} [SFinite μ] (hμ : 0 < μ (Metric.ball x ε ∩ s))
    (hb_up : IsBoundedUnder (· ≤ ·) (ae (μ.restrict (Metric.ball x ε ∩ s))) f)
    (hb_lo : IsBoundedUnder (· ≥ ·) (ae (μ.restrict (Metric.ball x ε ∩ s))) f) :
    (localEssOsc f s ε x μ).toReal = essSup f (μ.restrict (Metric.ball x ε ∩ s)) -
      essInf f (μ.restrict (Metric.ball x ε ∩ s)) := by
  let ν := μ.restrict (Metric.ball x ε ∩ s)
  have hν_ne : ν ≠ 0 := fun h0 ↦ hμ.ne'
    (by simpa [ν, Measure.restrict_apply_univ] using congrArg (fun m : Measure X ↦ m univ) h0)
  have : (ae ν).NeBot := ae_neBot.mpr hν_ne
  obtain ⟨y₀, hy₀⟩ := ((ae_essInf_le hb_lo).and (ae_le_essSup hb_up)).exists
  rw [localEssOsc_eq_ofReal_essSup_sub_essInf hμ hb_up hb_lo,
    ENNReal.toReal_ofReal (by linarith [hy₀.1, hy₀.2])]

private lemma isBoundedUnder_of_memLp_top {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {f : Y → ℝ} (hf : MemLp f ∞ ν) :
    IsBoundedUnder (· ≤ ·) (ae ν) f ∧ IsBoundedUnder (· ≥ ·) (ae ν) f := by
  have hae : ∀ᵐ y ∂ν, |f y| ≤ (eLpNorm f ∞ ν).toReal :=
    (ae_le_eLpNormEssSup (f := f) (μ := ν)).mono fun y hy ↦ by
      rw [← eLpNorm_exponent_top hf.aestronglyMeasurable, Real.eNorm_eq_ofReal_abs] at hy
      exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_ne_top).mp hy
  exact ⟨isBoundedUnder_of_eventually_le (hae.mono fun _ hy ↦ (abs_le.mp hy).2),
    isBoundedUnder_of_eventually_ge (hae.mono fun _ hy ↦ (abs_le.mp hy).1)⟩

/-- `MemLp f ∞` specialization of `localEssOsc_eq_ofReal_essSup_sub_essInf`. -/
theorem MemLp.localEssOsc_eq_ofReal_essSup_sub_essInf {f : X → ℝ} {s : Set X} {ε : ℝ} {x : X}
    {μ : Measure X} [SFinite μ] (hf : MemLp f ∞ (μ.restrict (Metric.ball x ε ∩ s)))
    (hμ : 0 < μ (Metric.ball x ε ∩ s)) :
    localEssOsc f s ε x μ = ENNReal.ofReal (essSup f (μ.restrict (Metric.ball x ε ∩ s)) -
      essInf f (μ.restrict (Metric.ball x ε ∩ s))) :=
  let ⟨hb_up, hb_lo⟩ := isBoundedUnder_of_memLp_top hf
  MeasureTheory.localEssOsc_eq_ofReal_essSup_sub_essInf hμ hb_up hb_lo

/-- `MemLp f ∞` specialization of `toReal_localEssOsc_eq_essSup_sub_essInf`. -/
theorem MemLp.toReal_localEssOsc_eq_essSup_sub_essInf {f : X → ℝ} {s : Set X} {ε : ℝ} {x : X}
    {μ : Measure X} [SFinite μ] (hf : MemLp f ∞ (μ.restrict (Metric.ball x ε ∩ s)))
    (hμ : 0 < μ (Metric.ball x ε ∩ s)) :
    (localEssOsc f s ε x μ).toReal = essSup f (μ.restrict (Metric.ball x ε ∩ s)) -
      essInf f (μ.restrict (Metric.ball x ε ∩ s)) :=
  let ⟨hb_up, hb_lo⟩ := isBoundedUnder_of_memLp_top hf
  MeasureTheory.toReal_localEssOsc_eq_essSup_sub_essInf hμ hb_up hb_lo

/-- **Universal lower semicontinuity of `localEssOsc`.** When open sets in `X` are measurable and
`μ` is `s`-finite, `x ↦ localEssOsc f s ε x μ` is lower semicontinuous for every (not necessarily
measurable) `f : X → E` and `s : Set X`. -/
theorem lowerSemicontinuous_localEssOsc [OpensMeasurableSpace X] (f : X → E) (s : Set X) (ε : ℝ)
    (μ : Measure X) [SFinite μ] : LowerSemicontinuous (fun x ↦ localEssOsc f s ε x μ) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro c; rw [Metric.isOpen_iff]; intro x hx
  rw [mem_preimage, mem_Ioi] at hx
  have hε : 0 < ε := by by_contra hle; simp [localEssOsc_of_nonpos f s (not_lt.mp hle)] at hx
  let lam := (μ.restrict s).prod (μ.restrict s)
  let h : X × X → ℝ≥0∞ := fun p ↦ edist (f p.1) (f p.2)
  have hmeas_eq : ∀ (z : X) (r : ℝ),
      (μ.restrict (Metric.ball z r ∩ s)).prod (μ.restrict (Metric.ball z r ∩ s)) =
        lam.restrict (Metric.ball z r ×ˢ Metric.ball z r) := fun z r ↦ by
    rw [← Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Measure.prod_restrict]
  let P : Set (X × X) := {p | c < h p}
  have hP_pos : lam (P ∩ (Metric.ball x ε ×ˢ Metric.ball x ε)) ≠ 0 := fun h0 ↦ by
    have hr0 : (lam.restrict (Metric.ball x ε ×ˢ Metric.ball x ε)) P = 0 := by
      rwa [Measure.restrict_apply'
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)]
    exact hx.not_ge (by rw [localEssOsc_def, hmeas_eq, essSup_eq_sInf]; exact sInf_le hr0)
  let r : ℕ → ℝ := fun n ↦ ε - ((n : ℝ) + 1)⁻¹
  let U : ℕ → Set (X × X) := fun n ↦ P ∩ (Metric.ball x (r n) ×ˢ Metric.ball x (r n))
  have hU_mono : Monotone U := fun m n hmn ↦ by
    have hr_le : r m ≤ r n := by dsimp [r]; gcongr
    exact inter_subset_inter_right P
      (Set.prod_mono (Metric.ball_subset_ball hr_le) (Metric.ball_subset_ball hr_le))
  have hU_union : (⋃ n : ℕ, U n) = P ∩ (Metric.ball x ε ×ˢ Metric.ball x ε) := by
    ext p; simp only [mem_iUnion, U, mem_inter_iff, mem_prod, Metric.mem_ball]
    refine ⟨fun ⟨n, hp, h1, h2⟩ ↦ ⟨hp, ?_, ?_⟩, fun ⟨hp, h1, h2⟩ ↦ ?_⟩
    · dsimp [r] at h1; linarith [show 0 < ((n : ℝ) + 1)⁻¹ by positivity]
    · dsimp [r] at h2; linarith [show 0 < ((n : ℝ) + 1)⁻¹ by positivity]
    · let gap := ε - max (dist p.1 x) (dist p.2 x)
      have hgap : 0 < gap := sub_pos.mpr (max_lt h1 h2)
      obtain ⟨n, hn⟩ := exists_nat_gt gap⁻¹
      have hinv : ((n : ℝ) + 1)⁻¹ < gap := by rw [inv_lt_comm₀ (by positivity) hgap]; linarith
      exact ⟨n, hp, by dsimp [r, gap] at hinv ⊢; linarith [le_max_left (dist p.1 x) (dist p.2 x)],
        by dsimp [r, gap] at hinv ⊢; linarith [le_max_right (dist p.1 x) (dist p.2 x)]⟩
  have hiSup : (⨆ n : ℕ, lam (U n)) ≠ 0 := by rwa [← hU_mono.measure_iUnion, hU_union]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, lam (U n) ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hiSup
  have hc_rn : c < localEssOsc f s (r n) x μ := by
    by_contra hle; push Not at hle
    have hae := ENNReal.ae_le_essSup h
      (μ := (μ.restrict (Metric.ball x (r n) ∩ s)).prod (μ.restrict (Metric.ball x (r n) ∩ s)))
    rw [← localEssOsc_def, hmeas_eq] at hae
    have hae_c := hae.mono fun _ hp ↦ hp.trans hle
    rw [ae_iff, Measure.restrict_apply'
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)] at hae_c
    exact hn (by simpa [U, P, not_le] using hae_c)
  refine ⟨((n : ℝ) + 1)⁻¹, by positivity, fun x' hx' ↦ ?_⟩
  rw [mem_preimage, mem_Ioi]; refine hc_rn.trans_le ?_
  have hsub : Metric.ball x (r n) ∩ s ⊆ Metric.ball x' ε ∩ s :=
    inter_subset_inter_left s fun y hy ↦ by
      rw [Metric.mem_ball] at hy hx' ⊢
      linarith [dist_triangle y x x', dist_comm x x', sub_add_cancel ε ((n : ℝ) + 1)⁻¹]
  have hle : μ.restrict (Metric.ball x (r n) ∩ s) ≤ μ.restrict (Metric.ball x' ε ∩ s) :=
    Measure.restrict_mono hsub le_rfl
  exact essSup_mono_measure' (Measure.prod_mono hle hle)

/-- **Universal Borel measurability of `localEssOsc`.** When open sets in `X` are measurable (in
particular for any `[BorelSpace X]`) and `μ` is `s`-finite, `x ↦ localEssOsc f s ε x μ` is
measurable without any measurability assumptions on `f` or `s`. -/
@[fun_prop] theorem measurable_localEssOsc [OpensMeasurableSpace X] (f : X → E) (s : Set X) (ε : ℝ)
    (μ : Measure X) [SFinite μ] : Measurable (fun x ↦ localEssOsc f s ε x μ) :=
  (lowerSemicontinuous_localEssOsc f s ε μ).measurable

/-- When `eIntegratedEssOsc f s ε μ ≠ ⊤`, the Bochner integral over `(s, μ)` of the real-valued
local oscillation equals `integratedEssOsc f s ε μ`. -/
theorem integral_toReal_localEssOsc_eq_integratedEssOsc [OpensMeasurableSpace X] {f : X → E}
    {s : Set X} {ε : ℝ} {μ : Measure X} [SFinite μ] (hfin : eIntegratedEssOsc f s ε μ ≠ ⊤) :
    (∫ x in s, (localEssOsc f s ε x μ).toReal ∂μ) = integratedEssOsc f s ε μ := by
  rw [integratedEssOsc_def, eIntegratedEssOsc_def,
    integral_toReal (measurable_localEssOsc f s ε μ).aemeasurable]
  exact ae_lt_top (measurable_localEssOsc f s ε μ) hfin
end RealFormulaAndMeasurability

section VectorSpaceAndSeminorm
variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [NormedAddCommGroup F]
/-- Pointwise subadditivity of `localEssOsc` under addition. -/
theorem localEssOsc_add_le (f g : X → F) (s : Set X) (ε : ℝ) (x : X) (μ : Measure X) :
    localEssOsc (f + g) s ε x μ ≤ localEssOsc f s ε x μ + localEssOsc g s ε x μ := by
  let ν := (μ.restrict (Metric.ball x ε ∩ s)).prod (μ.restrict (Metric.ball x ε ∩ s))
  have h1 : essSup (fun p : X × X ↦ edist ((f + g) p.1) ((f + g) p.2)) ν ≤
      essSup ((fun p : X × X ↦ edist (f p.1) (f p.2)) +
        fun p : X × X ↦ edist (g p.1) (g p.2)) ν :=
    essSup_mono_ae (Eventually.of_forall fun p ↦ edist_add_add_le (f p.1) (g p.1) (f p.2) (g p.2))
  exact h1.trans (ENNReal.essSup_add_le _ _)

/-- Subadditivity of `eIntegratedEssOsc` under addition. -/
theorem eIntegratedEssOsc_add_le [OpensMeasurableSpace X] (f g : X → F) (s : Set X) (ε : ℝ)
    (μ : Measure X) [SFinite μ] :
    eIntegratedEssOsc (f + g) s ε μ ≤ eIntegratedEssOsc f s ε μ + eIntegratedEssOsc g s ε μ := by
  rw [eIntegratedEssOsc_def, eIntegratedEssOsc_def, eIntegratedEssOsc_def]
  exact (lintegral_mono fun x ↦ localEssOsc_add_le f g s ε x μ).trans_eq
    (lintegral_add_left (measurable_localEssOsc f s ε μ) _)

/-- Subadditivity of `eOscHolderSeminorm` under addition when open sets in `X` are measurable and
`μ` is `s`-finite. -/
theorem eOscHolderSeminorm_add_le [OpensMeasurableSpace X] (α ε₀ : ℝ) (f g : X → F) (s : Set X)
    (μ : Measure X) [SFinite μ] :
    eOscHolderSeminorm α ε₀ (f + g) s μ ≤
      eOscHolderSeminorm α ε₀ f s μ + eOscHolderSeminorm α ε₀ g s μ := by
  rw [eOscHolderSeminorm_def]
  refine iSup₂_le fun ε hε ↦ ?_
  calc ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc (f + g) s ε μ
      ≤ ENNReal.ofReal (ε ^ (-α)) * (eIntegratedEssOsc f s ε μ + eIntegratedEssOsc g s ε μ) := by
        gcongr; exact eIntegratedEssOsc_add_le f g s ε μ
    _ = ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc f s ε μ +
          ENNReal.ofReal (ε ^ (-α)) * eIntegratedEssOsc g s ε μ := mul_add _ _ _
    _ ≤ eOscHolderSeminorm α ε₀ f s μ + eOscHolderSeminorm α ε₀ g s μ :=
        add_le_add (le_biSup (fun r ↦ ENNReal.ofReal (r ^ (-α)) * eIntegratedEssOsc f s r μ) hε)
          (le_biSup (fun r ↦ ENNReal.ofReal (r ^ (-α)) * eIntegratedEssOsc g s r μ) hε)

@[simp, grind =] theorem localEssOsc_neg (f : X → F) (s : Set X) (ε : ℝ) (x : X) (μ : Measure X) :
    localEssOsc (-f) s ε x μ = localEssOsc f s ε x μ := by
  simp_rw [localEssOsc_def, Pi.neg_apply, edist_neg_neg]

@[simp, grind =] theorem eIntegratedEssOsc_neg (f : X → F) (s : Set X) (ε : ℝ) (μ : Measure X) :
    eIntegratedEssOsc (-f) s ε μ = eIntegratedEssOsc f s ε μ := by
  simp_rw [eIntegratedEssOsc_def, localEssOsc_neg]

@[simp, grind =] theorem eOscHolderSeminorm_neg (α ε₀ : ℝ) (f : X → F) (s : Set X)
    (μ : Measure X) : eOscHolderSeminorm α ε₀ (-f) s μ = eOscHolderSeminorm α ε₀ f s μ := by
  simp_rw [eOscHolderSeminorm_def, eIntegratedEssOsc_neg]

@[simp, grind =] theorem oscHolderSeminorm_neg (α ε₀ : ℝ) (f : X → F) (s : Set X) (μ : Measure X) :
    oscHolderSeminorm α ε₀ (-f) s μ = oscHolderSeminorm α ε₀ f s μ := by
  simp [oscHolderSeminorm_def]

@[simp, grind =] theorem eOscHolderNorm_neg (α ε₀ : ℝ) (f : X → F) (s : Set X) (μ : Measure X) :
    eOscHolderNorm α ε₀ (-f) s μ = eOscHolderNorm α ε₀ f s μ := by simp [eOscHolderNorm_def]

@[simp, grind =] theorem oscHolderNorm_neg (α ε₀ : ℝ) (f : X → F) (s : Set X) (μ : Measure X) :
    oscHolderNorm α ε₀ (-f) s μ = oscHolderNorm α ε₀ f s μ := by simp [oscHolderNorm_def]

/-- Subadditivity of `eOscHolderSeminorm` under subtraction. -/
theorem eOscHolderSeminorm_sub_le [OpensMeasurableSpace X] (α ε₀ : ℝ) (f g : X → F) (s : Set X)
    (μ : Measure X) [SFinite μ] :
    eOscHolderSeminorm α ε₀ (f - g) s μ ≤
      eOscHolderSeminorm α ε₀ f s μ + eOscHolderSeminorm α ε₀ g s μ := by
  rw [sub_eq_add_neg, ← eOscHolderSeminorm_neg α ε₀ g s μ]
  exact eOscHolderSeminorm_add_le α ε₀ f (-g) s μ

@[simp] theorem localEssOsc_add_const (f : X → F) (c : F) (s : Set X) (ε : ℝ) (x : X)
    (μ : Measure X) : localEssOsc (fun y ↦ f y + c) s ε x μ = localEssOsc f s ε x μ := by
  simp_rw [localEssOsc_def, edist_add_right]

@[simp] theorem eOscHolderSeminorm_add_const (α ε₀ : ℝ) (f : X → F) (c : F) (s : Set X)
    (μ : Measure X) :
    eOscHolderSeminorm α ε₀ (fun y ↦ f y + c) s μ = eOscHolderSeminorm α ε₀ f s μ := by
  simp_rw [eOscHolderSeminorm_def, eIntegratedEssOsc_def, localEssOsc_add_const]

@[simp] theorem oscHolderSeminorm_add_const (α ε₀ : ℝ) (f : X → F) (c : F) (s : Set X)
    (μ : Measure X) :
    oscHolderSeminorm α ε₀ (fun y ↦ f y + c) s μ = oscHolderSeminorm α ε₀ f s μ := by
  simp [oscHolderSeminorm_def]

/-- Closure of `MemOscHolder` under pointwise addition. -/
theorem MemOscHolder.add [OpensMeasurableSpace X] {α ε₀ : ℝ} {f g : X → F} {s : Set X}
    {μ : Measure X} [SFinite μ] (hf : MemOscHolder α ε₀ f s μ) (hg : MemOscHolder α ε₀ g s μ) :
    MemOscHolder α ε₀ (f + g) s μ :=
  ⟨hf.1.add hg.1, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2, hg.2⟩)
    (eOscHolderSeminorm_add_le α ε₀ f g s μ)⟩

/-- Closure of `MemOscHolder` under pointwise negation. -/
theorem MemOscHolder.neg {α ε₀ : ℝ} {f : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₀ f s μ) : MemOscHolder α ε₀ (-f) s μ :=
  ⟨hf.1.neg, by rw [eOscHolderSeminorm_neg]; exact hf.2⟩

/-- Closure of `MemOscHolder` under pointwise subtraction. -/
theorem MemOscHolder.sub [OpensMeasurableSpace X] {α ε₀ : ℝ} {f g : X → F} {s : Set X}
    {μ : Measure X} [SFinite μ] (hf : MemOscHolder α ε₀ f s μ) (hg : MemOscHolder α ε₀ g s μ) :
    MemOscHolder α ε₀ (f - g) s μ := by rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Subadditivity of `oscHolderSeminorm` under addition for maps with finite
`eOscHolderSeminorm`. -/
theorem oscHolderSeminorm_add_le [OpensMeasurableSpace X] {α ε₀ : ℝ} {f g : X → F} {s : Set X}
    {μ : Measure X} [SFinite μ] (hf : eOscHolderSeminorm α ε₀ f s μ ≠ ⊤)
    (hg : eOscHolderSeminorm α ε₀ g s μ ≠ ⊤) :
    oscHolderSeminorm α ε₀ (f + g) s μ ≤
      oscHolderSeminorm α ε₀ f s μ + oscHolderSeminorm α ε₀ g s μ := by
  rw [oscHolderSeminorm_def, oscHolderSeminorm_def, oscHolderSeminorm_def,
    ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
    (eOscHolderSeminorm_add_le α ε₀ f g s μ)

/-- Subadditivity of `oscHolderSeminorm` under subtraction for maps with finite
`eOscHolderSeminorm`. -/
theorem oscHolderSeminorm_sub_le [OpensMeasurableSpace X] {α ε₀ : ℝ} {f g : X → F} {s : Set X}
    {μ : Measure X} [SFinite μ] (hf : eOscHolderSeminorm α ε₀ f s μ ≠ ⊤)
    (hg : eOscHolderSeminorm α ε₀ g s μ ≠ ⊤) :
    oscHolderSeminorm α ε₀ (f - g) s μ ≤
      oscHolderSeminorm α ε₀ f s μ + oscHolderSeminorm α ε₀ g s μ := by
  rw [sub_eq_add_neg, ← oscHolderSeminorm_neg α ε₀ g s μ]
  exact oscHolderSeminorm_add_le hf (by rwa [eOscHolderSeminorm_neg])

/-- Triangle inequality for `oscHolderNorm` on $H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$. -/
theorem oscHolderNorm_add_le [OpensMeasurableSpace X] {α ε₀ : ℝ} {f g : X → F} {s : Set X}
    {μ : Measure X} [SFinite μ] (hf : MemOscHolder α ε₀ f s μ) (hg : MemOscHolder α ε₀ g s μ) :
    oscHolderNorm α ε₀ (f + g) s μ ≤ oscHolderNorm α ε₀ f s μ + oscHolderNorm α ε₀ g s μ := by
  have hsemi := oscHolderSeminorm_add_le hf.2 hg.2
  have hint : (∫ x in s, ‖(f + g) x‖ ∂μ) ≤ (∫ x in s, ‖f x‖ ∂μ) + ∫ x in s, ‖g x‖ ∂μ := by
    rw [← integral_add hf.1.norm hg.1.norm]
    exact integral_mono (hf.1.add hg.1).norm (hf.1.norm.add hg.1.norm)
      fun x ↦ norm_add_le (f x) (g x)
  rw [oscHolderNorm_def, oscHolderNorm_def, oscHolderNorm_def]; linarith

/-- Subadditivity of `oscHolderNorm` under subtraction on
$H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$. -/
theorem oscHolderNorm_sub_le [OpensMeasurableSpace X] {α ε₀ : ℝ} {f g : X → F} {s : Set X}
    {μ : Measure X} [SFinite μ] (hf : MemOscHolder α ε₀ f s μ) (hg : MemOscHolder α ε₀ g s μ) :
    oscHolderNorm α ε₀ (f - g) s μ ≤ oscHolderNorm α ε₀ f s μ + oscHolderNorm α ε₀ g s μ := by
  rw [sub_eq_add_neg, ← oscHolderNorm_neg α ε₀ g s μ]; exact oscHolderNorm_add_le hf hg.neg

section ConstSMul
variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 F] [NormSMulClass 𝕜 F]
/-- Scalar multiplication scales `localEssOsc` by `‖c‖ₑ`. -/
theorem localEssOsc_const_smul (c : 𝕜) (f : X → F) (s : Set X) (ε : ℝ) (x : X) (μ : Measure X) :
    localEssOsc (c • f) s ε x μ = ‖c‖ₑ * localEssOsc f s ε x μ := by
  simp_rw [localEssOsc_def, Pi.smul_apply, eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul,
    ENNReal.essSup_const_mul]

/-- Scalar multiplication scales `eIntegratedEssOsc` by `‖c‖ₑ`. -/
theorem eIntegratedEssOsc_const_smul (c : 𝕜) (f : X → F) (s : Set X) (ε : ℝ) (μ : Measure X) :
    eIntegratedEssOsc (c • f) s ε μ = ‖c‖ₑ * eIntegratedEssOsc f s ε μ := by
  simp_rw [eIntegratedEssOsc_def, localEssOsc_const_smul, lintegral_const_mul' _ _ eNorm_ne_top]

/-- Scalar multiplication scales `eOscHolderSeminorm` by `‖c‖ₑ`. -/
theorem eOscHolderSeminorm_const_smul (α ε₀ : ℝ) (c : 𝕜) (f : X → F) (s : Set X)
    (μ : Measure X) :
    eOscHolderSeminorm α ε₀ (c • f) s μ = ‖c‖ₑ * eOscHolderSeminorm α ε₀ f s μ := by
  rw [eOscHolderSeminorm_def, eOscHolderSeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun ε ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ by rw [eIntegratedEssOsc_const_smul, mul_left_comm]

/-- Positive homogeneity of `oscHolderSeminorm` under scalar multiplication. -/
theorem oscHolderSeminorm_const_smul (α ε₀ : ℝ) (c : 𝕜) (f : X → F) (s : Set X) (μ : Measure X) :
    oscHolderSeminorm α ε₀ (c • f) s μ = ‖c‖ * oscHolderSeminorm α ε₀ f s μ := by
  rw [oscHolderSeminorm_def, eOscHolderSeminorm_const_smul, ENNReal.toReal_mul, toReal_eNorm,
    oscHolderSeminorm_def]

/-- Positive homogeneity of `oscHolderNorm` under scalar multiplication. -/
theorem oscHolderNorm_const_smul (α ε₀ : ℝ) (c : 𝕜) (f : X → F) (s : Set X) (μ : Measure X) :
    oscHolderNorm α ε₀ (c • f) s μ = ‖c‖ * oscHolderNorm α ε₀ f s μ := by
  rw [oscHolderNorm_def, oscHolderSeminorm_const_smul, oscHolderNorm_def, mul_add]
  congr 1; simp_rw [Pi.smul_apply, norm_smul, integral_const_mul]

/-- Closure of `MemOscHolder` under scalar multiplication. -/
theorem MemOscHolder.const_smul {α ε₀ : ℝ} (c : 𝕜) {f : X → F} {s : Set X} {μ : Measure X}
    (hf : MemOscHolder α ε₀ f s μ) : MemOscHolder α ε₀ (c • f) s μ :=
  ⟨hf.1.smul c, by rw [eOscHolderSeminorm_const_smul]; exact ENNReal.mul_ne_top eNorm_ne_top hf.2⟩
end ConstSMul

/-- Bundled `𝕜`-submodule structure on Keller's oscillation space
$H^{\alpha, 1}_{\varepsilon_0}(s, \mu) \subseteq (X \to F)$ over any normed field `𝕜`. -/
def oscHolderSubmodule (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [OpensMeasurableSpace X]
    (α ε₀ : ℝ) (s : Set X) (μ : Measure X := by volume_tac) [SFinite μ] :
    Submodule 𝕜 (X → F) where
  carrier := {f | MemOscHolder α ε₀ f s μ}
  zero_mem' := MemOscHolder.zero α ε₀ s μ
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.const_smul c

@[simp, grind =] theorem mem_oscHolderSubmodule_iff {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [OpensMeasurableSpace X] {α ε₀ : ℝ} {s : Set X} {μ : Measure X} [SFinite μ] {f : X → F} :
    f ∈ oscHolderSubmodule 𝕜 α ε₀ s μ ↔ MemOscHolder α ε₀ f s μ := Iff.rfl

/-- **$L^1$-definiteness of `oscHolderNorm`.** If `f` belongs to
$H^{\alpha, 1}_{\varepsilon_0}(s, \mu)$ and `oscHolderNorm α ε₀ f s μ = 0`, then `f = 0`
`μ.restrict s`-almost everywhere. -/
theorem MemOscHolder.ae_eq_zero_of_oscHolderNorm_eq_zero {α ε₀ : ℝ} {f : X → F} {s : Set X}
    {μ : Measure X} (hf : MemOscHolder α ε₀ f s μ) (hzero : oscHolderNorm α ε₀ f s μ = 0) :
    f =ᵐ[μ.restrict s] 0 := by
  have hs0 : 0 ≤ oscHolderSeminorm α ε₀ f s μ := oscHolderSeminorm_nonneg α ε₀ f s μ
  have hi0 : 0 ≤ ∫ x in s, ‖f x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  rw [oscHolderNorm_def] at hzero
  exact ((setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
    hf.1.norm).mp (by linarith)).mono fun _ hx ↦ norm_eq_zero.mp hx
end VectorSpaceAndSeminorm

end MeasureTheory
