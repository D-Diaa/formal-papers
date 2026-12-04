module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# One-Shot Entropy-Distortion Definitions and Basic Properties

Foundational definitions and basic structural properties for one-shot lossy compression over a
measurable space $\mathcal{M}$ under expected squared-error distortion:

1. **Discrete encoder entropy**: for a random variable $X : \Omega \to \mathcal{M}$ under a
   measure $P$ on $\Omega$ and a discrete encoder $f : \mathcal{M} \to \mathbb{N}$, the extended
   encoder entropy $H(f(X)) = H((f \circ X)_\# P) \in [0, \infty]$
   (`PaperLib.InformationTheory.encoderEntropy`) and its real-valued counterpart
   $H_{\mathbb{R}}(f(X)) \in [0, \infty)$ (`PaperLib.InformationTheory.encoderEntropyReal`),
   together with series representations and vanishing on constant encoders.
2. **Conditional-expectation squared-error distortion**: when $\mathcal{M}$ is a real normed
   space, the encoder distortion
   $D(X, f) = \mathbb{E}_P\bigl[\|X - \mathbb{E}_P[X \mid \sigma(f(X))]\|^2\bigr]$
   (`PaperLib.InformationTheory.encoderDistortion`), nonnegativity, and evaluation on constant
   encoders via `MeasureTheory.condExp_bot'`.
3. **One-shot entropy-distortion function**: the extended-nonnegative and real-valued
   entropy-distortion functions
   $H_D(X) = \inf \{ H(f(X)) : f \text{ measurable},\; D(X, f) \le D \}$
   (`PaperLib.InformationTheory.entropyDistortion`,
   `PaperLib.InformationTheory.entropyDistortionReal`), antitonicity in $D$, upper bounds from
   feasible measurable encoders, infeasibility for $D < 0$, and vanishing above the
   constant-encoder distortion $\mathbb{E}_P[\|X - \mathbb{E}_P[X]\|^2]$.

## Main definitions

- `PaperLib.InformationTheory.encoderEntropy`, `PaperLib.InformationTheory.encoderEntropyReal`.
- `PaperLib.InformationTheory.encoderDistortion`.
- `PaperLib.InformationTheory.entropyDistortion`,
  `PaperLib.InformationTheory.entropyDistortionReal`.

## Main results

- `PaperLib.InformationTheory.encoderEntropy_def`,
  `PaperLib.InformationTheory.encoderEntropyReal_def`,
  `PaperLib.InformationTheory.encoderEntropyReal_nonneg`,
  `PaperLib.InformationTheory.encoderEntropy_eq_tsum`,
  `PaperLib.InformationTheory.encoderEntropy_eq_tsum_of_measurable`,
  `PaperLib.InformationTheory.encoderEntropy_const`,
  `PaperLib.InformationTheory.encoderEntropyReal_const`.
- `PaperLib.InformationTheory.encoderDistortion_def`,
  `PaperLib.InformationTheory.encoderDistortion_nonneg`,
  `PaperLib.InformationTheory.encoderDistortion_const`.
- `PaperLib.InformationTheory.entropyDistortion_def`,
  `PaperLib.InformationTheory.entropyDistortionReal_def`,
  `PaperLib.InformationTheory.entropyDistortionReal_nonneg`,
  `PaperLib.InformationTheory.antitone_entropyDistortion`,
  `PaperLib.InformationTheory.entropyDistortionReal_le_of_le`,
  `PaperLib.InformationTheory.entropyDistortion_le_of_measurable`,
  `PaperLib.InformationTheory.entropyDistortion_lt_top_of_measurable`,
  `PaperLib.InformationTheory.entropyDistortionReal_le_of_measurable`,
  `PaperLib.InformationTheory.entropyDistortion_of_neg`,
  `PaperLib.InformationTheory.entropyDistortionReal_of_neg`,
  `PaperLib.InformationTheory.entropyDistortion_eq_zero_of_const_le`,
  `PaperLib.InformationTheory.entropyDistortionReal_eq_zero_of_const_le`.

## References

- Edward C. Posner and Eugene R. Rodemich, *Epsilon Entropy and Data Compression*,
  Ann. Math. Statist. **42** (1971), 2079–2125, DOI: `10.1214/aoms/1177693077`.
- Allen Gersho and Robert M. Gray, *Vector Quantization and Signal Compression*,
  Kluwer Academic Publishers, Boston, 1992, ISBN: `978-0-7923-9181-4`.
- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, 2006, DOI: `10.1002/047174882x`.
-/

public section

noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace PaperLib.InformationTheory

/-! ### Discrete encoder Shannon entropy -/

section EncoderEntropy

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω]

/-- Extended discrete Shannon entropy $H(f(X)) = H((f \circ X)_\# P) \in [0, \infty]$ of a
discrete encoder $f : \mathcal{M} \to \mathbb{N}$ applied to $X : \Omega \to \mathcal{M}$ under a
measure $P$ on $\Omega$. -/
def encoderEntropy (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) : ℝ≥0∞ :=
  shannonEntropy (P.map (f ∘ X))

/-- Definitional unfolding of `PaperLib.InformationTheory.encoderEntropy`. -/
lemma encoderEntropy_def (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) :
    encoderEntropy X P f = shannonEntropy (P.map (f ∘ X)) := by rfl

/-- Real-valued discrete Shannon entropy $H_{\mathbb{R}}(f(X)) \in [0, \infty)$ of a discrete
encoder $f : \mathcal{M} \to \mathbb{N}$ applied to $X : \Omega \to \mathcal{M}$ under $P$
(with $\infty$ mapped to `0`). -/
def encoderEntropyReal (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) : ℝ :=
  (encoderEntropy X P f).toReal

/-- Definitional unfolding of `PaperLib.InformationTheory.encoderEntropyReal`. -/
lemma encoderEntropyReal_def (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) :
    encoderEntropyReal X P f = (encoderEntropy X P f).toReal := by rfl

/-- Real-valued discrete encoder Shannon entropy is always nonnegative. -/
@[simp] theorem encoderEntropyReal_nonneg (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) :
    0 ≤ encoderEntropyReal X P f :=
  ENNReal.toReal_nonneg

/-- Series expansion of `encoderEntropy` over `ℕ` in terms of pushforward singleton masses
`(P.map (f ∘ X)).real {n}`. -/
theorem encoderEntropy_eq_tsum (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) :
    encoderEntropy X P f =
      ∑' n : ℕ, ENNReal.ofReal (Real.negMulLog ((P.map (f ∘ X)).real {n})) :=
  shannonEntropy_def (P.map (f ∘ X))

/-- Extended encoder Shannon entropy of a constant encoder `fun _ ↦ c` under a probability
measure `P` vanishes. -/
@[simp] theorem encoderEntropy_const (X : Ω → 𝓜) (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℕ) :
    encoderEntropy X P (fun _ ↦ c) = 0 := by
  rw [encoderEntropy_def]
  change shannonEntropy (P.map (fun _ : Ω ↦ c)) = 0
  rw [Measure.map_const, measure_univ, one_smul, shannonEntropy_dirac]

/-- Real-valued encoder Shannon entropy of a constant encoder `fun _ ↦ c` under a probability
measure `P` vanishes. -/
@[simp] theorem encoderEntropyReal_const (X : Ω → 𝓜) (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℕ) :
    encoderEntropyReal X P (fun _ ↦ c) = 0 := by
  rw [encoderEntropyReal_def, encoderEntropy_const, ENNReal.toReal_zero]

end EncoderEntropy

section EncoderEntropyMeasurable

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]

/-- Series expansion of `encoderEntropy` in terms of fiber probabilities
`P.real ((f ∘ X) ⁻¹' {n})` when both `X` and `f` are measurable. -/
theorem encoderEntropy_eq_tsum_of_measurable {X : Ω → 𝓜} (hX : Measurable X) (P : Measure Ω)
    {f : 𝓜 → ℕ} (hf : Measurable f) :
    encoderEntropy X P f =
      ∑' n : ℕ, ENNReal.ofReal (Real.negMulLog (P.real ((f ∘ X) ⁻¹' {n}))) := by
  rw [encoderEntropy_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.real, Measure.map_apply (hf.comp hX) (measurableSet_singleton n), Measure.real]

end EncoderEntropyMeasurable

/-! ### Conditional-expectation distortion and entropy-distortion function -/

section EncoderDistortion

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜]

/-- Expected squared-error distortion
$D(X, f) = \mathbb{E}_P\bigl[\|X - \mathbb{E}_P[X \mid \sigma(f(X))]\|^2\bigr]$
of a discrete encoder $f : \mathcal{M} \to \mathbb{N}$ applied to $X : \Omega \to \mathcal{M}$
under a measure $P$ on $\Omega$. -/
def encoderDistortion (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) : ℝ :=
  ∫ ω, ‖X ω - (P[X | MeasurableSpace.comap (f ∘ X) inferInstance]) ω‖ ^ 2 ∂P

/-- Definitional unfolding of `PaperLib.InformationTheory.encoderDistortion`. -/
lemma encoderDistortion_def (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) :
    encoderDistortion X P f =
      ∫ ω, ‖X ω - (P[X | MeasurableSpace.comap (f ∘ X) inferInstance]) ω‖ ^ 2 ∂P := by rfl

/-- Expected squared-error encoder distortion is always nonnegative. -/
@[simp] theorem encoderDistortion_nonneg (X : Ω → 𝓜) (P : Measure Ω) (f : 𝓜 → ℕ) :
    0 ≤ encoderDistortion X P f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Under a probability measure `P` on a Banach space $\mathcal{M}$, any constant encoder
`fun _ ↦ c` induces the trivial $\sigma$-algebra `⊥`, so `P[X | ⊥] = fun _ ↦ ∫ x, X x ∂P` and its
squared-error distortion equals $\int_\Omega \|X(\omega) - \mathbb{E}_P[X]\|^2\,dP(\omega)$. -/
@[simp] theorem encoderDistortion_const [CompleteSpace 𝓜] (X : Ω → 𝓜) (P : Measure Ω)
    [IsProbabilityMeasure P] (c : ℕ) :
    encoderDistortion X P (fun _ ↦ c) = ∫ ω, ‖X ω - ∫ x, X x ∂P‖ ^ 2 ∂P := by
  rw [encoderDistortion_def]
  have hcomap : MeasurableSpace.comap ((fun _ : 𝓜 ↦ c) ∘ X) inferInstance = ⊥ :=
    le_antisymm (measurable_const (mβ := ⊥).comap_le) bot_le
  have hce : P[X | MeasurableSpace.comap ((fun _ : 𝓜 ↦ c) ∘ X) inferInstance] =
      fun _ ↦ ∫ x, X x ∂P := by
    rw [hcomap, condExp_bot' X, probReal_univ, inv_one, one_smul]
  rw [hce]

end EncoderDistortion

section EntropyDistortion

variable {Ω 𝓜 : Type*} [MeasurableSpace Ω] [NormedAddCommGroup 𝓜] [NormedSpace ℝ 𝓜]
  [MeasurableSpace 𝓜]

/-- Extended one-shot entropy-distortion function
$H_D(X) = \inf \{ H(f(X)) : f : \mathcal{M} \to \mathbb{N} \text{ measurable},\; D(X, f) \le D \}
\in [0, \infty]$ at distortion threshold $D \in \mathbb{R}$. -/
def entropyDistortion (X : Ω → 𝓜) (P : Measure Ω) (D : ℝ) : ℝ≥0∞ :=
  ⨅ (f : 𝓜 → ℕ) (_ : Measurable f) (_ : encoderDistortion X P f ≤ D), encoderEntropy X P f

/-- Definitional unfolding of `PaperLib.InformationTheory.entropyDistortion`. -/
lemma entropyDistortion_def (X : Ω → 𝓜) (P : Measure Ω) (D : ℝ) :
    entropyDistortion X P D =
      ⨅ (f : 𝓜 → ℕ) (_ : Measurable f) (_ : encoderDistortion X P f ≤ D),
        encoderEntropy X P f := by rfl

/-- Real-valued one-shot entropy-distortion function $H_{D,\mathbb{R}}(X) \in [0, \infty)$ at
distortion threshold $D \in \mathbb{R}$ (with $\infty$ mapped to `0`). -/
def entropyDistortionReal (X : Ω → 𝓜) (P : Measure Ω) (D : ℝ) : ℝ :=
  (entropyDistortion X P D).toReal

/-- Definitional unfolding of `PaperLib.InformationTheory.entropyDistortionReal`. -/
lemma entropyDistortionReal_def (X : Ω → 𝓜) (P : Measure Ω) (D : ℝ) :
    entropyDistortionReal X P D = (entropyDistortion X P D).toReal := by rfl

/-- Real-valued one-shot entropy-distortion is always nonnegative. -/
@[simp] theorem entropyDistortionReal_nonneg (X : Ω → 𝓜) (P : Measure Ω) (D : ℝ) :
    0 ≤ entropyDistortionReal X P D :=
  ENNReal.toReal_nonneg

/-- The extended one-shot entropy-distortion function $D \mapsto H_D(X)$ is antitone
(non-increasing) in the distortion threshold $D$. -/
theorem antitone_entropyDistortion (X : Ω → 𝓜) (P : Measure Ω) :
    Antitone (entropyDistortion X P) := by
  intro D₁ D₂ hD
  rw [entropyDistortion_def, entropyDistortion_def]
  exact iInf₂_mono fun f _ ↦ le_iInf fun hD₁ ↦ iInf_le _ (hD₁.trans hD)

/-- On the finite-entropy regime `entropyDistortion X P D₁ ≠ ⊤`, `entropyDistortionReal X P` is
non-increasing in the distortion threshold. -/
theorem entropyDistortionReal_le_of_le (X : Ω → 𝓜) (P : Measure Ω) {D₁ D₂ : ℝ} (hD : D₁ ≤ D₂)
    (hfin : entropyDistortion X P D₁ ≠ ⊤) :
    entropyDistortionReal X P D₂ ≤ entropyDistortionReal X P D₁ :=
  ENNReal.toReal_mono hfin (antitone_entropyDistortion X P hD)

/-- Any measurable encoder `f : 𝓜 → ℕ` with distortion at most `D` upper-bounds
`entropyDistortion X P D` by `encoderEntropy X P f`. -/
theorem entropyDistortion_le_of_measurable (X : Ω → 𝓜) (P : Measure Ω) {D : ℝ} {f : 𝓜 → ℕ}
    (hf : Measurable f) (hD : encoderDistortion X P f ≤ D) :
    entropyDistortion X P D ≤ encoderEntropy X P f := by
  rw [entropyDistortion_def]
  exact (iInf_le _ f).trans ((iInf_le _ hf).trans (iInf_le _ hD))

/-- If there exists a measurable encoder `f : 𝓜 → ℕ` with distortion at most `D` and finite
entropy `encoderEntropy X P f < ⊤`, then `entropyDistortion X P D < ⊤`. -/
theorem entropyDistortion_lt_top_of_measurable (X : Ω → 𝓜) (P : Measure Ω) {D : ℝ} {f : 𝓜 → ℕ}
    (hf : Measurable f) (hD : encoderDistortion X P f ≤ D) (hfin : encoderEntropy X P f < ⊤) :
    entropyDistortion X P D < ⊤ :=
  (entropyDistortion_le_of_measurable X P hf hD).trans_lt hfin

/-- Any measurable encoder `f : 𝓜 → ℕ` with distortion at most `D` and finite entropy
`encoderEntropy X P f ≠ ⊤` upper-bounds `entropyDistortionReal X P D` by
`encoderEntropyReal X P f`. -/
theorem entropyDistortionReal_le_of_measurable (X : Ω → 𝓜) (P : Measure Ω) {D : ℝ} {f : 𝓜 → ℕ}
    (hf : Measurable f) (hD : encoderDistortion X P f ≤ D) (hfin : encoderEntropy X P f ≠ ⊤) :
    entropyDistortionReal X P D ≤ encoderEntropyReal X P f :=
  ENNReal.toReal_mono hfin (entropyDistortion_le_of_measurable X P hf hD)

/-- For strictly negative distortion thresholds `D < 0`, no encoder is feasible, so
`entropyDistortion X P D = ⊤`. -/
theorem entropyDistortion_of_neg (X : Ω → 𝓜) (P : Measure Ω) {D : ℝ} (hD : D < 0) :
    entropyDistortion X P D = ⊤ :=
  le_antisymm le_top <| le_iInf fun f ↦ le_iInf fun _ ↦ le_iInf fun hfD ↦
    False.elim (not_le_of_gt (hD.trans_le (encoderDistortion_nonneg X P f)) hfD)

/-- For strictly negative distortion thresholds `D < 0`, `entropyDistortionReal X P D = 0`. -/
theorem entropyDistortionReal_of_neg (X : Ω → 𝓜) (P : Measure Ω) {D : ℝ} (hD : D < 0) :
    entropyDistortionReal X P D = 0 := by
  rw [entropyDistortionReal_def, entropyDistortion_of_neg X P hD, ENNReal.toReal_top]

/-- If the constant-encoder squared-error distortion $\int \|X(\omega) - \mathbb{E}_P[X]\|^2\,dP$
is at most $D$, then the extended one-shot entropy-distortion function $H_D(X)$ vanishes. -/
theorem entropyDistortion_eq_zero_of_const_le [CompleteSpace 𝓜] (X : Ω → 𝓜) (P : Measure Ω)
    [IsProbabilityMeasure P] {D : ℝ} (hD : ∫ ω, ‖X ω - ∫ x, X x ∂P‖ ^ 2 ∂P ≤ D) :
    entropyDistortion X P D = 0 := by
  refine le_antisymm ?_ bot_le
  have hconstD : encoderDistortion X P (fun _ : 𝓜 ↦ 0) ≤ D := by
    rwa [encoderDistortion_const X P 0]
  exact (entropyDistortion_le_of_measurable X P measurable_const hconstD).trans_eq
    (encoderEntropy_const X P 0)

/-- If the constant-encoder squared-error distortion $\int \|X(\omega) - \mathbb{E}_P[X]\|^2\,dP$
is at most $D$, then the real-valued one-shot entropy-distortion function $H_{D,\mathbb{R}}(X)$
vanishes. -/
theorem entropyDistortionReal_eq_zero_of_const_le [CompleteSpace 𝓜] (X : Ω → 𝓜) (P : Measure Ω)
    [IsProbabilityMeasure P] {D : ℝ} (hD : ∫ ω, ‖X ω - ∫ x, X x ∂P‖ ^ 2 ∂P ≤ D) :
    entropyDistortionReal X P D = 0 := by
  rw [entropyDistortionReal_def, entropyDistortion_eq_zero_of_const_le X P hD, ENNReal.toReal_zero]

end EntropyDistortion

end PaperLib.InformationTheory

end
