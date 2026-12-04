module

public import PaperLib.Statistics.TimeSeries.Mixing
public import TauCeti.Probability.Independence.DisjointBlocks
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Multiplicative $\psi$-, $\psi'$-, and $\psi^*$-Mixing Coefficients and Markov Dichotomies

This module defines the multiplicative mixing coefficients $\psi'(\mathcal{A}, \mathcal{B}; \mu)$,
$\psi^*(\mathcal{A}, \mathcal{B}; \mu)$, and $\psi(\mathcal{A}, \mathcal{B}; \mu)$ between
sub-$\sigma$-algebras, establishes their universal bounds, independence characterizations, and
quantitative hierarchy relative to Ibragimov uniform ($\phi$-) and Rosenblatt strong ($\alpha$-)
mixing, proves Bradley's supermultiplicative exponential convergence dichotomy for $\psi'_n$,
submultiplicative contraction for $\psi_n$, and upper-mixing convergence for $\psi^*_n$ along
stationary Markov chains, and provides nontrivial sharpness and separation witnesses on `Bool`.

## Main declarations

* `ProbabilityTheory.psiPrimeMixing`, `ProbabilityTheory.psiStarMixing`,
  `ProbabilityTheory.psiMixing`: lower ($\psi'$), upper ($\psi^*$), and symmetric ($\psi$)
  multiplicative mixing coefficients between sub-$\sigma$-algebras.
* `ProbabilityTheory.psiPrimeMixing_nonneg`, `ProbabilityTheory.psiPrimeMixing_le_one`,
  `ProbabilityTheory.one_le_psiStarMixing`,
  `ProbabilityTheory.phiMixing_le_one_sub_psiPrimeMixing`,
  `ProbabilityTheory.two_mul_alphaMixing_le_one_sub_psiPrimeMixing`: universal bounds and mixing
  hierarchy inequalities.
* `ProbabilityTheory.twoTimePsiPrimeMixing`, `ProbabilityTheory.twoTimePsiStarMixing`,
  `ProbabilityTheory.twoTimePsiMixing`: two-time lag-$n$ multiplicative mixing coefficients of an
  $\mathbb{N}$-indexed process.
* `ProbabilityTheory.one_sub_twoTimePsiPrimeMixing_add_le`,
  `ProbabilityTheory.tendsto_twoTimePsiPrimeMixing_of_pos`,
  `ProbabilityTheory.twoTimePsiMixing_add_le`,
  `ProbabilityTheory.twoTimePsiStarMixing_add_le_right`,
  `ProbabilityTheory.tendsto_twoTimePsiStarMixing_of_lt_top`: supermultiplicativity and Bradley's
  exponential $\psi'$-mixing dichotomy for stationary Markov chains, submultiplicativity of
  $\psi_n$, antitonicity of $\psi^*_n$, and convergence $\psi^*_n \to 1$ under $\phi$-mixing.
* `ProbabilityTheory.psiPrimeMixing_top_bool`, `ProbabilityTheory.psiMixing_top_bool`:
  nontrivial sharpness and separation witnesses on `Bool`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace ProbabilityTheory

/-! ### Multiplicative $\psi'$-, $\psi^*$-, and $\psi$-mixing coefficients -/

section SigmaAlgebraPsiMixing

/-- Lower multiplicative ($\psi'$-) mixing coefficient between two measurable space structures
`mA` and `mB` on `Ω` with respect to a measure `μ`:
$\psi'(\mathcal{A}, \mathcal{B}; \mu) = \inf_{A \in \mathcal{A},\, B \in \mathcal{B},\,
\mu(A)\mu(B) > 0} \frac{\mu(A \cap B)}{\mu(A)\mu(B)}$. -/
def psiPrimeMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ :=
  sInf {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧
    MeasurableSet[mB] B ∧ 0 < μ.real B ∧ r = μ.real (A ∩ B) / (μ.real A * μ.real B)}

/-- Definitional unfolding of `ProbabilityTheory.psiPrimeMixing`. -/
theorem psiPrimeMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    psiPrimeMixing mA mB μ =
      sInf {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧
        MeasurableSet[mB] B ∧ 0 < μ.real B ∧ r = μ.real (A ∩ B) / (μ.real A * μ.real B)} :=
  rfl

/-- Upper multiplicative ($\psi^*$-) mixing coefficient between two measurable space structures
`mA` and `mB` on `Ω` with respect to a finite (typically probability) measure `μ`, valued in
`ℝ≥0∞`:
$\psi^*(\mathcal{A}, \mathcal{B}; \mu) = \sup_{A \in \mathcal{A},\, B \in \mathcal{B},\,
0 < \mu_{\mathbb{R}}(A),\, 0 < \mu_{\mathbb{R}}(B)} \frac{\mu(A \cap B)}{\mu(A)\mu(B)}$.
For finite measures `μ`, the positivity condition `0 < μ.real A` agrees with `0 < μ A`. -/
def psiStarMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (A : {A : Set Ω // MeasurableSet[mA] A ∧ 0 < μ.real A})
    (B : {B : Set Ω // MeasurableSet[mB] B ∧ 0 < μ.real B}),
    μ (A.1 ∩ B.1) / (μ A.1 * μ B.1)

/-- Definitional unfolding of `ProbabilityTheory.psiStarMixing`. -/
theorem psiStarMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    psiStarMixing mA mB μ =
      ⨆ (A : {A : Set Ω // MeasurableSet[mA] A ∧ 0 < μ.real A})
        (B : {B : Set Ω // MeasurableSet[mB] B ∧ 0 < μ.real B}),
        μ (A.1 ∩ B.1) / (μ A.1 * μ B.1) :=
  rfl

/-- Symmetric multiplicative ($\psi$-) mixing coefficient between two measurable space structures
`mA` and `mB` on `Ω` with respect to a measure `μ`, valued in `ℝ≥0∞`:
$\psi(\mathcal{A}, \mathcal{B}; \mu) = \sup_{A \in \mathcal{A},\, B \in \mathcal{B},\,
\mu(A)\mu(B) > 0} \frac{|\mu(A \cap B) - \mu(A)\mu(B)|}{\mu(A)\mu(B)}$. -/
def psiMixing {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) : ℝ≥0∞ :=
  ⨆ (A : {A : Set Ω // MeasurableSet[mA] A ∧ 0 < μ.real A})
    (B : {B : Set Ω // MeasurableSet[mB] B ∧ 0 < μ.real B}),
    ENNReal.ofReal (|μ.real (A.1 ∩ B.1) - μ.real A.1 * μ.real B.1| /
      (μ.real A.1 * μ.real B.1))

/-- Definitional unfolding of `ProbabilityTheory.psiMixing`. -/
theorem psiMixing_def {Ω : Type*} (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    psiMixing mA mB μ =
      ⨆ (A : {A : Set Ω // MeasurableSet[mA] A ∧ 0 < μ.real A})
        (B : {B : Set Ω // MeasurableSet[mB] B ∧ 0 < μ.real B}),
        ENNReal.ofReal (|μ.real (A.1 ∩ B.1) - μ.real A.1 * μ.real B.1| /
          (μ.real A.1 * μ.real B.1)) :=
  rfl

end SigmaAlgebraPsiMixing

section SigmaAlgebraPsiMixingBasic

variable {Ω : Type*} {mA mB mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- On a probability space, the defining set of `psiPrimeMixing mA mB μ` is nonempty, witnessed by
`A = Set.univ` and `B = Set.univ` with ratio `1`. -/
theorem nonempty_psiPrimeMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧
      MeasurableSet[mB] B ∧ 0 < μ.real B ∧ r = μ.real (A ∩ B) / (μ.real A * μ.real B)}.Nonempty :=
  ⟨1, Set.univ, Set.univ, @MeasurableSet.univ Ω mA, by simp, @MeasurableSet.univ Ω mB, by simp,
    by simp⟩

/-- The defining set of `psiPrimeMixing mA mB μ` is bounded below by `0`. -/
theorem bddBelow_psiPrimeMixing_set (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) :
    BddBelow {r : ℝ | ∃ A B : Set Ω, MeasurableSet[mA] A ∧ 0 < μ.real A ∧
      MeasurableSet[mB] B ∧ 0 < μ.real B ∧ r = μ.real (A ∩ B) / (μ.real A * μ.real B)} :=
  ⟨0, fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ div_nonneg measureReal_nonneg
    (mul_nonneg measureReal_nonneg measureReal_nonneg)⟩

/-- Pointwise upper bound on `psiPrimeMixing mA mB μ` by the normalized intersection ratio of any
positive-measure measurable events `A ∈ mA` and `B ∈ mB`. -/
theorem psiPrimeMixing_le {A B : Set Ω} (hA : MeasurableSet[mA] A) (hApos : 0 < μ.real A)
    (hB : MeasurableSet[mB] B) (hBpos : 0 < μ.real B) :
    psiPrimeMixing mA mB μ ≤ μ.real (A ∩ B) / (μ.real A * μ.real B) :=
  csInf_le (bddBelow_psiPrimeMixing_set mA mB μ) ⟨A, B, hA, hApos, hB, hBpos, rfl⟩

/-- Division-free lower bound `psiPrimeMixing mA mB μ * (μ.real A * μ.real B) ≤ μ.real (A ∩ B)`
holding for all measurable `A ∈ mA` and `B ∈ mB`. -/
theorem psiPrimeMixing_mul_le {A B : Set Ω}
    (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    psiPrimeMixing mA mB μ * (μ.real A * μ.real B) ≤ μ.real (A ∩ B) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hA0 | hApos
  · simp [← hA0]
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B)) with hB0 | hBpos
    · simp [← hB0]
    · exact (le_div_iff₀ (mul_pos hApos hBpos)).mp (psiPrimeMixing_le (μ := μ) hA hApos hB hBpos)

/-- Greatest-lower-bound characterization of `c ≤ psiPrimeMixing mA mB μ` on a probability space. -/
theorem le_psiPrimeMixing_iff [IsProbabilityMeasure μ] {c : ℝ} :
    c ≤ psiPrimeMixing mA mB μ ↔
      ∀ A B : Set Ω, MeasurableSet[mA] A → 0 < μ.real A →
        MeasurableSet[mB] B → 0 < μ.real B →
        c ≤ μ.real (A ∩ B) / (μ.real A * μ.real B) := by
  rw [psiPrimeMixing_def, le_csInf_iff (bddBelow_psiPrimeMixing_set mA mB μ)
    (nonempty_psiPrimeMixing_set mA mB μ)]
  exact ⟨fun h A B hA hApos hB hBpos ↦ h _ ⟨A, B, hA, hApos, hB, hBpos, rfl⟩,
    fun h _ ⟨A, B, hA, hApos, hB, hBpos, hr⟩ ↦ hr ▸ h A B hA hApos hB hBpos⟩

/-- Nonnegativity `0 ≤ psiPrimeMixing mA mB μ` on a probability space. -/
theorem psiPrimeMixing_nonneg (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    0 ≤ psiPrimeMixing mA mB μ :=
  le_psiPrimeMixing_iff.mpr fun _ _ _ _ _ _ ↦
    div_nonneg measureReal_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)

/-- Universal upper bound `psiPrimeMixing mA mB μ ≤ 1` on a probability space. -/
theorem psiPrimeMixing_le_one (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    psiPrimeMixing mA mB μ ≤ 1 := by
  have h := psiPrimeMixing_le (μ := μ) (@MeasurableSet.univ Ω mA) (by simp)
    (@MeasurableSet.univ Ω mB) (by simp)
  simpa using h

/-- Pointwise lower bound on `psiStarMixing mA mB μ` by `μ (A ∩ B) / (μ A * μ B)`. -/
theorem le_psiStarMixing {A B : Set Ω} (hA : MeasurableSet[mA] A) (hApos : 0 < μ.real A)
    (hB : MeasurableSet[mB] B) (hBpos : 0 < μ.real B) :
    μ (A ∩ B) / (μ A * μ B) ≤ psiStarMixing mA mB μ :=
  le_iSup₂ (f := fun (A' : {A : Set Ω // MeasurableSet[mA] A ∧ 0 < μ.real A})
    (B' : {B : Set Ω // MeasurableSet[mB] B ∧ 0 < μ.real B}) ↦
      μ (A'.1 ∩ B'.1) / (μ A'.1 * μ B'.1)) ⟨A, hA, hApos⟩ ⟨B, hB, hBpos⟩

/-- Least-upper-bound characterization of `psiStarMixing mA mB μ ≤ c`. -/
theorem psiStarMixing_le_iff {c : ℝ≥0∞} :
    psiStarMixing mA mB μ ≤ c ↔
      ∀ A B : Set Ω, MeasurableSet[mA] A → 0 < μ.real A →
        MeasurableSet[mB] B → 0 < μ.real B →
        μ (A ∩ B) / (μ A * μ B) ≤ c := by
  rw [psiStarMixing_def, iSup₂_le_iff]
  exact ⟨fun h A B hA hApos hB hBpos ↦ h ⟨A, hA, hApos⟩ ⟨B, hB, hBpos⟩,
    fun h ⟨A, hA, hApos⟩ ⟨B, hB, hBpos⟩ ↦ h A B hA hApos hB hBpos⟩

/-- Universal lower bound `1 ≤ psiStarMixing mA mB μ` on a probability space. -/
theorem one_le_psiStarMixing (mA mB : MeasurableSpace Ω)
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    1 ≤ psiStarMixing mA mB μ := by
  have h := le_psiStarMixing (μ := μ) (@MeasurableSet.univ Ω mA) (by simp)
    (@MeasurableSet.univ Ω mB) (by simp)
  simpa using h

/-- Pointwise lower bound on `psiMixing mA mB μ`. -/
theorem le_psiMixing {A B : Set Ω} (hA : MeasurableSet[mA] A) (hApos : 0 < μ.real A)
    (hB : MeasurableSet[mB] B) (hBpos : 0 < μ.real B) :
    ENNReal.ofReal (|μ.real (A ∩ B) - μ.real A * μ.real B| / (μ.real A * μ.real B)) ≤
      psiMixing mA mB μ :=
  le_iSup₂ (f := fun (A' : {A : Set Ω // MeasurableSet[mA] A ∧ 0 < μ.real A})
    (B' : {B : Set Ω // MeasurableSet[mB] B ∧ 0 < μ.real B}) ↦
      ENNReal.ofReal (|μ.real (A'.1 ∩ B'.1) - μ.real A'.1 * μ.real B'.1| /
        (μ.real A'.1 * μ.real B'.1))) ⟨A, hA, hApos⟩ ⟨B, hB, hBpos⟩

/-- Least-upper-bound characterization of `psiMixing mA mB μ ≤ c`. -/
theorem psiMixing_le_iff {c : ℝ≥0∞} :
    psiMixing mA mB μ ≤ c ↔
      ∀ A B : Set Ω, MeasurableSet[mA] A → 0 < μ.real A →
        MeasurableSet[mB] B → 0 < μ.real B →
        ENNReal.ofReal (|μ.real (A ∩ B) - μ.real A * μ.real B| /
          (μ.real A * μ.real B)) ≤ c := by
  rw [psiMixing_def, iSup₂_le_iff]
  exact ⟨fun h A B hA hApos hB hBpos ↦ h ⟨A, hA, hApos⟩ ⟨B, hB, hBpos⟩,
    fun h ⟨A, hA, hApos⟩ ⟨B, hB, hBpos⟩ ↦ h A B hA hApos hB hBpos⟩

/-- Division-free upper bound `|μ.real (A ∩ B) - μ.real A * μ.real B| ≤ r * (μ.real A * μ.real B)`
valid for all measurable `A ∈ mA` and `B ∈ mB` (including null events) whenever
`psiMixing mA mB μ ≤ ENNReal.ofReal r` with `0 ≤ r`. -/
theorem abs_measureReal_inter_sub_mul_le_of_psiMixing [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hpsi : psiMixing mA mB μ ≤ ENNReal.ofReal r)
    {A B : Set Ω} (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ r * (μ.real A * μ.real B) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hA0 | hApos
  · have hAB0 : μ.real (A ∩ B) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans hA0.symm.le) measureReal_nonneg
    simp [← hA0, hAB0]
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B)) with hB0 | hBpos
    · have hAB0 : μ.real (A ∩ B) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans hB0.symm.le) measureReal_nonneg
      simp [← hB0, hAB0]
    · have hup := psiMixing_le_iff.mp hpsi A B hA hApos hB hBpos
      rw [ENNReal.ofReal_le_ofReal_iff hr0, div_le_iff₀ (mul_pos hApos hBpos)] at hup
      exact hup

/-- Division-free upper bound `μ.real (A ∩ B) ≤ r * (μ.real A * μ.real B)` valid for all
measurable `A ∈ mA` and `B ∈ mB` (including null events) whenever
`psiStarMixing mA mB μ ≤ ENNReal.ofReal r` with `0 ≤ r`. -/
theorem measureReal_inter_le_of_psiStarMixing [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hpsi : psiStarMixing mA mB μ ≤ ENNReal.ofReal r)
    {A B : Set Ω} (hA : MeasurableSet[mA] A) (hB : MeasurableSet[mB] B) :
    μ.real (A ∩ B) ≤ r * (μ.real A * μ.real B) := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with hA0 | hApos
  · have hAB0 : μ.real (A ∩ B) = 0 :=
      le_antisymm ((measureReal_mono Set.inter_subset_left).trans hA0.symm.le) measureReal_nonneg
    simp [← hA0, hAB0]
  · rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := B)) with hB0 | hBpos
    · have hAB0 : μ.real (A ∩ B) = 0 :=
        le_antisymm ((measureReal_mono Set.inter_subset_right).trans hB0.symm.le) measureReal_nonneg
      simp [← hB0, hAB0]
    · have hup := psiStarMixing_le_iff.mp hpsi A B hA hApos hB hBpos
      have hfin : μ A * μ B ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      have hpos_enn : 0 < μ A * μ B := by
        refine ENNReal.mul_pos ?_ ?_
        · rw [← ofReal_measureReal]; exact (ENNReal.ofReal_pos.mpr hApos).ne'
        · rw [← ofReal_measureReal]; exact (ENNReal.ofReal_pos.mpr hBpos).ne'
      rw [ENNReal.div_le_iff hpos_enn.ne' hfin, ← ofReal_measureReal, ← ofReal_measureReal,
        ← ofReal_measureReal, ← ENNReal.ofReal_mul hApos.le, ← ENNReal.ofReal_mul hr0,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr0 (mul_nonneg hApos.le hBpos.le))] at hup
      exact hup

/-- **Mixing hierarchy (`ϕ` vs. `ψ'`)**: Ibragimov uniform mixing is bounded above by
`1 - psiPrimeMixing mA mB μ` on any probability space with `mB ≤ mΩ`. -/
theorem phiMixing_le_one_sub_psiPrimeMixing [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) :
    phiMixing mA mB μ ≤ 1 - psiPrimeMixing mA mB μ := by
  rw [phiMixing_le_iff]
  intro A B hA hApos hB
  have hBm : MeasurableSet B := hmB B hB
  have hlow : psiPrimeMixing mA mB μ * (μ.real A * μ.real B) ≤ μ.real (A ∩ B) :=
    psiPrimeMixing_mul_le (μ := μ) hA hB
  have hlow_compl : psiPrimeMixing mA mB μ * (μ.real A * μ.real Bᶜ) ≤ μ.real (A ∩ Bᶜ) :=
    psiPrimeMixing_mul_le (μ := μ) hA hB.compl
  have hpart : μ.real (A ∩ B) + μ.real (A ∩ Bᶜ) = μ.real A := by
    have hsdiff : A \ B = A ∩ Bᶜ := rfl
    simpa [hsdiff] using measureReal_inter_add_sdiff (μ := μ) (s := A) hBm
  have hcomplB : μ.real Bᶜ = 1 - μ.real B := probReal_compl_eq_one_sub hBm
  have hp1 : psiPrimeMixing mA mB μ ≤ 1 := psiPrimeMixing_le_one mA mB μ
  have h1 : -(1 - psiPrimeMixing mA mB μ) ≤ μ.real (A ∩ B) / μ.real A - μ.real B := by
    rw [le_sub_iff_add_le, le_div_iff₀ hApos]
    have hB1 : μ.real B ≤ 1 := (measureReal_mono (Set.subset_univ B)).trans probReal_univ.le
    have hcoeff : -(1 - psiPrimeMixing mA mB μ) + μ.real B ≤ psiPrimeMixing mA mB μ * μ.real B := by
      have hnn : 0 ≤ (1 - psiPrimeMixing mA mB μ) * (1 - μ.real B) :=
        mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hB1)
      linarith [show (1 - psiPrimeMixing mA mB μ) * (1 - μ.real B) =
        psiPrimeMixing mA mB μ * μ.real B - (-(1 - psiPrimeMixing mA mB μ) + μ.real B) by ring]
    have hstep := mul_le_mul_of_nonneg_right hcoeff hApos.le
    linarith [show psiPrimeMixing mA mB μ * (μ.real A * μ.real B) =
      (psiPrimeMixing mA mB μ * μ.real B) * μ.real A by ring]
  have h2 : μ.real (A ∩ B) / μ.real A - μ.real B ≤ 1 - psiPrimeMixing mA mB μ := by
    rw [sub_le_iff_le_add, div_le_iff₀ hApos]
    rw [hcomplB] at hlow_compl
    have hnonneg3 : 0 ≤ (1 - psiPrimeMixing mA mB μ) * μ.real B * μ.real A :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) measureReal_nonneg) hApos.le
    linarith [show (1 - psiPrimeMixing mA mB μ) * μ.real B * μ.real A =
      (1 - psiPrimeMixing mA mB μ + μ.real B) * μ.real A -
        (μ.real A - psiPrimeMixing mA mB μ * (μ.real A * (1 - μ.real B))) by ring]
  exact abs_le.mpr ⟨h1, h2⟩

/-- **Mixing hierarchy (`α` vs. `ψ'`)**: `2 * alphaMixing mA mB μ ≤ 1 - psiPrimeMixing mA mB μ`
on any probability space with `mA ≤ mΩ` and `mB ≤ mΩ`. -/
theorem two_mul_alphaMixing_le_one_sub_psiPrimeMixing [IsProbabilityMeasure μ]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    2 * alphaMixing mA mB μ ≤ 1 - psiPrimeMixing mA mB μ :=
  (two_mul_alphaMixing_le_phiMixing hmA).trans (phiMixing_le_one_sub_psiPrimeMixing hmB)

private lemma measureReal_inter_eq_mul_of_mem_iff [IsFiniteMeasure μ] {A B : Set Ω} :
    μ.real (A ∩ B) = μ.real A * μ.real B ↔ μ (A ∩ B) = μ A * μ B := by
  constructor
  · intro h
    rw [← ofReal_measureReal (μ := μ) (s := A ∩ B), h, ENNReal.ofReal_mul measureReal_nonneg,
      ofReal_measureReal, ofReal_measureReal]
  · intro h
    have hlhs : ENNReal.ofReal (μ.real (A ∩ B)) = ENNReal.ofReal (μ.real A * μ.real B) := by
      rw [ofReal_measureReal, h, ENNReal.ofReal_mul measureReal_nonneg,
        ofReal_measureReal, ofReal_measureReal]
    exact (ENNReal.ofReal_eq_ofReal_iff measureReal_nonneg
      (mul_nonneg measureReal_nonneg measureReal_nonneg)).mp hlhs

/-- Lower multiplicative mixing equals `1` if and only if `mA` and `mB` are independent under `μ`
(when `mB ≤ mΩ`). -/
theorem psiPrimeMixing_eq_one_iff_indep [IsProbabilityMeasure μ] (hmB : mB ≤ mΩ) :
    psiPrimeMixing mA mB μ = 1 ↔ Indep mA mB μ := by
  constructor
  · intro h1
    have hphi0 : phiMixing mA mB μ = 0 := by
      have hle := phiMixing_le_one_sub_psiPrimeMixing (μ := μ) (mA := mA) hmB
      rw [h1, sub_self] at hle
      exact le_antisymm hle (phiMixing_nonneg mA mB μ)
    exact phiMixing_eq_zero_iff_indep.mp hphi0
  · intro hindep
    refine le_antisymm (psiPrimeMixing_le_one mA mB μ)
      (le_psiPrimeMixing_iff.mpr fun A B hA hApos hB hBpos ↦ ?_)
    have hmem : μ (A ∩ B) = μ A * μ B :=
      (ae_dirac_iff (α := Unit) MeasurableSet.of_discrete).mp
        (by simpa only [Kernel.const_apply] using hindep A B hA hB)
    have hinter := measureReal_inter_eq_mul_of_mem_iff.mpr hmem
    rw [hinter, div_self (mul_pos hApos hBpos).ne']

/-- With the trivial $\sigma$-algebra on the left, `psiPrimeMixing ⊥ mB μ = 1`. -/
@[simp, grind =]
theorem psiPrimeMixing_bot_left (mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    psiPrimeMixing ⊥ mB μ = 1 := by
  refine le_antisymm (psiPrimeMixing_le_one ⊥ mB μ)
    (le_psiPrimeMixing_iff.mpr fun A B hA hApos hB hBpos ↦ ?_)
  have hmem : μ (A ∩ B) = μ A * μ B :=
    (ae_dirac_iff (α := Unit) MeasurableSet.of_discrete).mp
      (by simpa only [Kernel.const_apply] using indep_bot_left (μ := μ) mB A B hA hB)
  have hinter := measureReal_inter_eq_mul_of_mem_iff.mpr hmem
  rw [hinter, div_self (mul_pos hApos hBpos).ne']

/-- With the trivial $\sigma$-algebra on the right, `psiPrimeMixing mA ⊥ μ = 1`. -/
@[simp, grind =]
theorem psiPrimeMixing_bot_right (mA : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    psiPrimeMixing mA ⊥ μ = 1 :=
  (psiPrimeMixing_eq_one_iff_indep bot_le).mpr (indep_bot_right mA)

/-- With the trivial $\sigma$-algebra on the left, `psiMixing ⊥ mB μ = 0`. -/
@[simp, grind =]
theorem psiMixing_bot_left (mB : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    psiMixing ⊥ mB μ = 0 := by
  rw [← nonpos_iff_eq_zero, psiMixing_le_iff]
  intro A B hA _ hB _
  have hmem : μ (A ∩ B) = μ A * μ B :=
    (ae_dirac_iff (α := Unit) MeasurableSet.of_discrete).mp
      (by simpa only [Kernel.const_apply] using indep_bot_left (μ := μ) mB A B hA hB)
  have hinter := measureReal_inter_eq_mul_of_mem_iff.mpr hmem
  rw [hinter, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]

/-- With the trivial $\sigma$-algebra on the right, `psiMixing mA ⊥ μ = 0`. -/
@[simp, grind =]
theorem psiMixing_bot_right (mA : MeasurableSpace Ω) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    psiMixing mA ⊥ μ = 0 := by
  rw [← nonpos_iff_eq_zero, psiMixing_le_iff]
  intro A B hA _ hB _
  have hmem : μ (A ∩ B) = μ A * μ B :=
    (ae_dirac_iff (α := Unit) MeasurableSet.of_discrete).mp
      (by simpa only [Kernel.const_apply] using indep_bot_right (μ := μ) mA A B hA hB)
  have hinter := measureReal_inter_eq_mul_of_mem_iff.mpr hmem
  rw [hinter, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]

end SigmaAlgebraPsiMixingBasic

/-! ### Two-time multiplicative mixing coefficients and Markov chain mixing rates -/

section MarkovProcessPsiMixing

/-- Two-time lag-$n$ lower multiplicative mixing coefficient $\psi'(\sigma(X_0), \sigma(X_n); P)$
of an $\mathbb{N}$-indexed process `X`. -/
def twoTimePsiPrimeMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (n : ℕ) : ℝ :=
  psiPrimeMixing (MeasurableSpace.comap (X 0) inferInstance)
    (MeasurableSpace.comap (X n) inferInstance) P

/-- Definitional unfolding of `ProbabilityTheory.twoTimePsiPrimeMixing`. -/
theorem twoTimePsiPrimeMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (n : ℕ) :
    twoTimePsiPrimeMixing X P n =
      psiPrimeMixing (MeasurableSpace.comap (X 0) inferInstance)
        (MeasurableSpace.comap (X n) inferInstance) P :=
  rfl

/-- Two-time lag-$n$ upper multiplicative mixing coefficient $\psi^*(\sigma(X_0), \sigma(X_n); P)$
of an $\mathbb{N}$-indexed process `X`. -/
def twoTimePsiStarMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (n : ℕ) : ℝ≥0∞ :=
  psiStarMixing (MeasurableSpace.comap (X 0) inferInstance)
    (MeasurableSpace.comap (X n) inferInstance) P

/-- Definitional unfolding of `ProbabilityTheory.twoTimePsiStarMixing`. -/
theorem twoTimePsiStarMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (n : ℕ) :
    twoTimePsiStarMixing X P n =
      psiStarMixing (MeasurableSpace.comap (X 0) inferInstance)
        (MeasurableSpace.comap (X n) inferInstance) P :=
  rfl

/-- Two-time lag-$n$ symmetric multiplicative mixing coefficient
$\psi(\sigma(X_0), \sigma(X_n); P)$ of an $\mathbb{N}$-indexed process `X`. -/
def twoTimePsiMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (n : ℕ) : ℝ≥0∞ :=
  psiMixing (MeasurableSpace.comap (X 0) inferInstance)
    (MeasurableSpace.comap (X n) inferInstance) P

/-- Definitional unfolding of `ProbabilityTheory.twoTimePsiMixing`. -/
theorem twoTimePsiMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) (n : ℕ) :
    twoTimePsiMixing X P n =
      psiMixing (MeasurableSpace.comap (X 0) inferInstance)
        (MeasurableSpace.comap (X n) inferInstance) P :=
  rfl

/-- Nonnegativity of `twoTimePsiPrimeMixing` on a probability space. -/
theorem twoTimePsiPrimeMixing_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    0 ≤ twoTimePsiPrimeMixing X P n :=
  psiPrimeMixing_nonneg _ _ P

/-- Universal upper bound `twoTimePsiPrimeMixing X P n ≤ 1` on a probability space. -/
theorem twoTimePsiPrimeMixing_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℕ → Ω → E) (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) :
    twoTimePsiPrimeMixing X P n ≤ 1 :=
  psiPrimeMixing_le_one _ _ P

section StationaryMarkovContraction

variable {α : Type*} [MeasurableSpace α]

private lemma prob_real_le_one {μ : Measure α} [IsProbabilityMeasure μ] (S : Set α) :
    μ.real S ≤ 1 :=
  (measureReal_mono (Set.subset_univ S)).trans probReal_univ.le

private lemma mul_le_one_of_bounds {a : ℝ} (ha1 : a ≤ 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 :=
  calc a * b ≤ 1 * 1 := mul_le_mul ha1 hb1 hb0 zero_le_one
    _ = 1 := one_mul 1

private lemma isMarkovKernel_pow (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ n ih =>
    rw [pow_succ]
    exact Kernel.IsMarkovKernel.comp (κ := κ) (η := κ ^ n)

private lemma kernel_pow_real_le_one (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (x : α)
    (B : Set α) : ((κ ^ n) x).real B ≤ 1 := by
  have := isMarkovKernel_pow κ n
  have := IsMarkovKernel.isProbabilityMeasure (κ := κ ^ n) x
  exact prob_real_le_one B

private lemma kernel_pow_ne_top (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) (x : α)
    (B : Set α) : ((κ ^ n) x) B ≠ ⊤ := by
  have := isMarkovKernel_pow κ n
  have := IsMarkovKernel.isProbabilityMeasure (κ := κ ^ n) x
  exact measure_ne_top _ _

private lemma integrable_kernel_pow_real (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) {B : Set α} (hB : MeasurableSet B) :
    Integrable (fun y ↦ ((κ ^ n) y).real B) μ :=
  Integrable.of_bound (Kernel.measurable_coe _ hB).ennreal_toReal.aestronglyMeasurable 1
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact kernel_pow_real_le_one κ n y B)

/-- By induction, a $\kappa$-stationary measure `μ` (`κ ∘ₘ μ = μ`) is invariant under every
kernel power `κ ^ n`. -/
theorem stationary_kernel_pow_comp {μ : Measure α} {κ : Kernel α α}
    (hstat : κ ∘ₘ μ = μ) (n : ℕ) : (κ ^ n) ∘ₘ μ = μ := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact Measure.id_comp
  | succ n ih =>
    rw [Kernel.pow_add, pow_one, ← Measure.comp_assoc, hstat, ih]

private lemma markovChainLaw_real_eval_zero (μ : Measure α)
    (κ : Kernel α α) [IsMarkovKernel κ] {A : Set α} (hA : MeasurableSet A) :
    (TauCeti.Probability.markovChainLaw μ κ).real ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A) = μ.real A := by
  rw [← map_measureReal_apply (measurable_pi_apply 0) hA,
    TauCeti.Probability.markovChainLaw_map_eval_zero]

private lemma markovChainLaw_real_eval {μ : Measure α}
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (n : ℕ) {B : Set α}
    (hB : MeasurableSet B) :
    (TauCeti.Probability.markovChainLaw μ κ).real ((fun ω : ℕ → α ↦ ω n) ⁻¹' B) = μ.real B := by
  rw [← map_measureReal_apply (measurable_pi_apply n) hB, Measure.markovChainLaw_map_eval,
    stationary_kernel_pow_comp hstat n]

/-- Two-time joint probability `(X₀ ∈ A, Xₙ ∈ B)` under `TauCeti.Probability.markovChainLaw μ κ`
expressed as the `A`-restricted integral of `(κ ^ n) x B` against `μ`. -/
theorem markovChainLaw_pair_lintegral {μ : Measure α}
    {κ : Kernel α α} [IsMarkovKernel κ] {n : ℕ} {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    TauCeti.Probability.markovChainLaw μ κ
        ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω n) ⁻¹' B) =
      ∫⁻ x in A, (κ ^ n) x B ∂μ := by
  have h0m : Measurable (fun ω : ℕ → α ↦ ω 0) := measurable_pi_apply 0
  have hnm : Measurable (fun ω : ℕ → α ↦ ω n) := measurable_pi_apply n
  have hS : MeasurableSet ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω n) ⁻¹' B) :=
    (h0m hA).inter (hnm hB)
  rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hS (Kernel.aemeasurable _),
    ← lintegral_indicator hA]
  refine lintegral_congr fun x ↦ ?_
  rw [Kernel.markovChainKernel_apply]
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx]
    set P₀ := TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
    have h0 : P₀ ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A) = 1 := by
      rw [← Measure.map_apply h0m hA,
        TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hA]
      simp [hx]
    have hcompl0 : P₀ ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A)ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (h0m hA), h0]
      simp
    have hcongr : P₀ ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω n) ⁻¹' B) =
        P₀ ((fun ω : ℕ → α ↦ ω n) ⁻¹' B) := by
      have hsplit := measure_inter_add_sdiff (μ := P₀) ((fun ω : ℕ → α ↦ ω n) ⁻¹' B) (h0m hA)
      have hdiff0 : P₀ (((fun ω : ℕ → α ↦ ω n) ⁻¹' B) \ ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A)) = 0 :=
        measure_mono_null (fun _ h ↦ h.2) hcompl0
      rw [Set.inter_comm, hdiff0, add_zero] at hsplit
      exact hsplit
    rw [hcongr, ← Measure.map_apply hnm hB]
    have hmap : P₀.map (fun ω : ℕ → α ↦ ω n) = (κ ^ n) x := by
      dsimp only [P₀]
      rw [← Kernel.markovChainKernel_apply κ x, ← Kernel.map_apply _ hnm,
        Kernel.markovChainKernel_map_eval]
    exact congrArg (fun ν : Measure α ↦ ν B) hmap
  · simp only [Set.indicator_of_notMem hx]
    refine measure_mono_null Set.inter_subset_left ?_
    rw [← Measure.map_apply h0m hA,
      TauCeti.Probability.markovChainLaw_map_eval_zero, Measure.dirac_apply' _ hA]
    simp [hx]

/-- Real-valued version of `markovChainLaw_pair_lintegral`. -/
theorem markovChainLaw_pair_real {μ : Measure α}
    {κ : Kernel α α} [IsMarkovKernel κ] {n : ℕ} {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (TauCeti.Probability.markovChainLaw μ κ).real
        ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω n) ⁻¹' B) =
      ∫ x in A, ((κ ^ n) x).real B ∂μ := by
  rw [measureReal_def, markovChainLaw_pair_lintegral hA hB, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((Kernel.measurable_coe _ hB).ennreal_toReal.aestronglyMeasurable)]
  congr 1
  refine setLIntegral_congr_fun hA fun x _ ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (kernel_pow_ne_top κ n x B)]

private noncomputable def stepBridgeMeasure (μ : Measure α) (κ : Kernel α α)
    (m : ℕ) (A : Set α) : Measure α :=
  ((κ ^ m : Kernel α α) ∘ₘ (μ.restrict A))

private instance instIsFiniteMeasureStepBridgeMeasure (μ : Measure α) [IsProbabilityMeasure μ]
    (κ : Kernel α α) [IsMarkovKernel κ] (m : ℕ) (A : Set α) :
    IsFiniteMeasure (stepBridgeMeasure μ κ m A) := by
  have := isMarkovKernel_pow κ m
  exact inferInstanceAs (IsFiniteMeasure (((κ ^ m : Kernel α α) ∘ₘ (μ.restrict A))))

private lemma stepBridgeMeasure_apply {μ : Measure α}
    {κ : Kernel α α} [IsMarkovKernel κ] {m : ℕ} {A E : Set α}
    (hA : MeasurableSet A) (hE : MeasurableSet E) :
    stepBridgeMeasure μ κ m A E =
      TauCeti.Probability.markovChainLaw μ κ
        ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω m) ⁻¹' E) := by
  rw [stepBridgeMeasure, Measure.bind_apply hE (Kernel.aemeasurable _),
    markovChainLaw_pair_lintegral hA hE]

private lemma stepBridgeMeasure_le {μ : Measure α} {κ : Kernel α α}
    (hstat : κ ∘ₘ μ = μ) (m : ℕ) (A : Set α) :
    stepBridgeMeasure μ κ m A ≤ μ := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  conv_lhs => rw [stepBridgeMeasure, Measure.bind_apply hE (Kernel.aemeasurable _)]
  conv_rhs =>
    rw [← stationary_kernel_pow_comp hstat m, Measure.bind_apply hE (Kernel.aemeasurable _)]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

private noncomputable def stepBridgeDensity (μ : Measure α) (κ : Kernel α α)
    (m : ℕ) (A : Set α) (y : α) : ℝ :=
  ((stepBridgeMeasure μ κ m A).rnDeriv μ y).toReal

private lemma stepBridgeDensity_measurable (μ : Measure α) (κ : Kernel α α)
    (m : ℕ) (A : Set α) :
    Measurable (stepBridgeDensity μ κ m A) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

private lemma stepBridgeDensity_mem_Icc {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} (hstat : κ ∘ₘ μ = μ) (m : ℕ) (A : Set α) :
    ∀ᵐ y ∂μ, stepBridgeDensity μ κ m A y ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (stepBridgeMeasure_le hstat m A)] with y hy
  exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top hy⟩

private lemma integrable_stepBridgeDensity {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} (hstat : κ ∘ₘ μ = μ) (m : ℕ) (A : Set α) :
    Integrable (stepBridgeDensity μ κ m A) μ :=
  Integrable.of_bound (stepBridgeDensity_measurable μ κ m A).aestronglyMeasurable 1 (by
    filter_upwards [stepBridgeDensity_mem_Icc hstat m A] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]; exact hy.2)

private lemma setIntegral_stepBridgeDensity {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) {m : ℕ} {A E : Set α}
    (hA : MeasurableSet A) (hE : MeasurableSet E) :
    ∫ y in E, stepBridgeDensity μ κ m A y ∂μ =
      (TauCeti.Probability.markovChainLaw μ κ).real
        ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω m) ⁻¹' E) := by
  have hac : stepBridgeMeasure μ κ m A ≪ μ :=
    Measure.absolutelyContinuous_of_le (stepBridgeMeasure_le hstat m A)
  have hwd := (stepBridgeMeasure μ κ m A).withDensity_rnDeriv_eq μ hac
  have hlint :
      ∫⁻ y in E, (stepBridgeMeasure μ κ m A).rnDeriv μ y ∂μ =
        ∫⁻ y in E, ENNReal.ofReal (((stepBridgeMeasure μ κ m A).rnDeriv μ y).toReal) ∂μ := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [Measure.rnDeriv_lt_top (stepBridgeMeasure μ κ m A) μ] with y hy
    exact (ENNReal.ofReal_toReal hy.ne).symm
  rw [measureReal_def, ← stepBridgeMeasure_apply hA hE, ← hwd, withDensity_apply _ hE, hlint,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (stepBridgeDensity_measurable μ κ m A).aestronglyMeasurable.restrict]
  rfl

private lemma integral_stepBridgeDensity {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) {m : ℕ} {A : Set α}
    (hA : MeasurableSet A) :
    ∫ y, stepBridgeDensity μ κ m A y ∂μ = μ.real A := by
  rw [← setIntegral_univ, setIntegral_stepBridgeDensity hstat hA MeasurableSet.univ,
    Set.preimage_univ, Set.inter_univ, markovChainLaw_real_eval_zero μ κ hA]

private lemma chapman_kolmogorov_bridge_integral {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) {m n : ℕ} {A B : Set α}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (TauCeti.Probability.markovChainLaw μ κ).real
        ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω (m + n)) ⁻¹' B) =
      ∫ y, stepBridgeDensity μ κ m A y * ((κ ^ n) y).real B ∂μ := by
  have hac : stepBridgeMeasure μ κ m A ≪ μ :=
    Measure.absolutelyContinuous_of_le (stepBridgeMeasure_le hstat m A)
  have hwd := (stepBridgeMeasure μ κ m A).withDensity_rnDeriv_eq μ hac
  have hlint :
      TauCeti.Probability.markovChainLaw μ κ
          ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω (m + n)) ⁻¹' B) =
        ∫⁻ y, ENNReal.ofReal
          (((stepBridgeMeasure μ κ m A).rnDeriv μ y).toReal * ((κ ^ n) y).real B) ∂μ := by
    rw [markovChainLaw_pair_lintegral hA hB, add_comm m n, Kernel.pow_add]
    have hcomp_eq : ∫⁻ x in A, ((κ ^ n) ∘ₖ (κ ^ m)) x B ∂μ =
        ∫⁻ y, (κ ^ n) y B ∂(stepBridgeMeasure μ κ m A) := by
      rw [stepBridgeMeasure, Measure.lintegral_bind (Kernel.aemeasurable _)
        (Kernel.measurable_coe _ hB).aemeasurable]
      refine setLIntegral_congr_fun hA fun x _ ↦ ?_
      rw [Kernel.comp_apply' _ _ _ hB]
    rw [hcomp_eq]
    conv_lhs =>
      rw [← hwd, lintegral_withDensity_eq_lintegral_mul μ (Measure.measurable_rnDeriv _ _)
        (Kernel.measurable_coe _ hB)]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top (stepBridgeMeasure μ κ m A) μ] with y hy
    dsimp only [Pi.mul_apply]
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hy.ne,
      ENNReal.ofReal_toReal (kernel_pow_ne_top κ n y B)]
  rw [measureReal_def, hlint,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg)
      ((stepBridgeDensity_measurable μ κ m A).mul
        (Kernel.measurable_coe _ hB).ennreal_toReal).aestronglyMeasurable]
  rfl

private lemma integral_kernel_pow_real {μ : Measure α}
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (n : ℕ) {B : Set α}
    (hB : MeasurableSet B) :
    ∫ y, ((κ ^ n) y).real B ∂μ = μ.real B := by
  rw [← setIntegral_univ, ← markovChainLaw_pair_real MeasurableSet.univ hB,
    Set.preimage_univ, Set.univ_inter, markovChainLaw_real_eval hstat n hB]

private lemma ae_lower_of_twoTimePsiPrimeMixing {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (n : ℕ) {B : Set α}
    (hB : MeasurableSet B) :
    ∀ᵐ y ∂μ, twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) n * μ.real B ≤ ((κ ^ n) y).real B := by
  refine ae_le_of_forall_setIntegral_le (integrable_const _)
    (integrable_kernel_pow_real μ κ n hB) fun E hE _ ↦ ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real E), ← markovChainLaw_pair_real hE hB]
  have hlow := psiPrimeMixing_mul_le (μ := TauCeti.Probability.markovChainLaw μ κ)
    (mA := MeasurableSpace.comap (fun ω : ℕ → α ↦ ω 0) inferInstance)
    (mB := MeasurableSpace.comap (fun ω : ℕ → α ↦ ω n) inferInstance)
    ⟨E, hE, rfl⟩ ⟨B, hB, rfl⟩
  rw [markovChainLaw_real_eval_zero μ κ hE, markovChainLaw_real_eval hstat n hB,
    mul_comm (μ.real E), ← mul_assoc] at hlow
  exact hlow

private lemma ae_lower_stepBridgeDensity {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (m : ℕ) {A : Set α}
    (hA : MeasurableSet A) :
    ∀ᵐ y ∂μ, twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) m * μ.real A ≤
      stepBridgeDensity μ κ m A y := by
  set P := TauCeti.Probability.markovChainLaw μ κ
  refine ae_le_of_forall_setIntegral_le (integrable_const _)
    (integrable_stepBridgeDensity hstat m A) fun E hE _ ↦ ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real E),
    setIntegral_stepBridgeDensity hstat hA hE]
  have hlow := psiPrimeMixing_mul_le (μ := P)
    (mA := MeasurableSpace.comap (fun ω : ℕ → α ↦ ω 0) inferInstance)
    (mB := MeasurableSpace.comap (fun ω : ℕ → α ↦ ω m) inferInstance)
    ⟨A, hA, rfl⟩ ⟨E, hE, rfl⟩
  have hm0 : P.real ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A) = μ.real A := by
    rw [← map_measureReal_apply (measurable_pi_apply 0) hA,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  have hmm : P.real ((fun ω : ℕ → α ↦ ω m) ⁻¹' E) = μ.real E := by
    rw [← map_measureReal_apply (measurable_pi_apply m) hE, Measure.markovChainLaw_map_eval,
      stationary_kernel_pow_comp hstat m]
  rw [hm0, hmm, ← mul_assoc] at hlow
  exact hlow

/-- **Bradley's supermultiplicative inequality for $\psi'_n$**: for a stationary Markov chain with
transition kernel `κ` and stationary probability distribution `μ`,
`1 - ψ'_{m+n} ≤ (1 - ψ'_m) * (1 - ψ'_n)` for all `m, n : ℕ`. -/
theorem one_sub_twoTimePsiPrimeMixing_add_le {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (m n : ℕ) :
    1 - twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) (m + n) ≤
      (1 - twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) m) *
      (1 - twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) n) := by
  set P := TauCeti.Probability.markovChainLaw μ κ
  set X : ℕ → (ℕ → α) → α := fun k ω ↦ ω k
  set cm := twoTimePsiPrimeMixing X P m
  set cn := twoTimePsiPrimeMixing X P n
  suffices h : cm + cn - cm * cn ≤ twoTimePsiPrimeMixing X P (m + n) by linarith
  rw [twoTimePsiPrimeMixing_def, le_psiPrimeMixing_iff]
  rintro _ _ ⟨A, hA, rfl⟩ hApos ⟨B, hB, rfl⟩ hBpos
  have hm0 : P.real (X 0 ⁻¹' A) = μ.real A := by
    rw [← map_measureReal_apply (measurable_pi_apply 0) hA,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  have hmn : P.real (X (m + n) ⁻¹' B) = μ.real B := by
    rw [← map_measureReal_apply (measurable_pi_apply (m + n)) hB, Measure.markovChainLaw_map_eval,
      stationary_kernel_pow_comp hstat (m + n)]
  rw [hm0] at hApos
  rw [hmn] at hBpos
  rw [hm0, hmn, le_div_iff₀ (mul_pos hApos hBpos), chapman_kolmogorov_bridge_integral hstat hA hB]
  set f := stepBridgeDensity μ κ m A
  set g : α → ℝ := fun y ↦ ((κ ^ n) y).real B
  have hf_meas : Measurable f := stepBridgeDensity_measurable μ κ m A
  have hg_meas : Measurable g := (Kernel.measurable_coe _ hB).ennreal_toReal
  have hf_int : Integrable f μ := integrable_stepBridgeDensity hstat m A
  have hg_int : Integrable g μ := integrable_kernel_pow_real μ κ n hB
  have hfg_int : Integrable (fun y ↦ f y * g y) μ :=
    Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable 1 (by
      filter_upwards [stepBridgeDensity_mem_Icc hstat m A] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.1 measureReal_nonneg)]
      exact mul_le_one_of_bounds hy.2 measureReal_nonneg (kernel_pow_real_le_one κ n y B))
  have hnonneg_ae :
      ∀ᵐ y ∂μ, 0 ≤ (f y - cm * μ.real A) * (g y - cn * μ.real B) := by
    filter_upwards [ae_lower_stepBridgeDensity hstat m hA,
      ae_lower_of_twoTimePsiPrimeMixing hstat n hB] with y hfy hgy
    exact mul_nonneg (sub_nonneg.mpr hfy) (sub_nonneg.mpr hgy)
  have hint_nonneg :
      0 ≤ ∫ y, (f y - cm * μ.real A) * (g y - cn * μ.real B) ∂μ :=
    integral_nonneg_of_ae hnonneg_ae
  have hexp :
      ∫ y, (f y - cm * μ.real A) * (g y - cn * μ.real B) ∂μ =
        (∫ y, f y * g y ∂μ) - (cm * μ.real A) * (∫ y, g y ∂μ) -
          (cn * μ.real B) * (∫ y, f y ∂μ) + (cm * μ.real A) * (cn * μ.real B) := by
    have h1 : (fun y ↦ (f y - cm * μ.real A) * (g y - cn * μ.real B)) =
        fun y ↦ (f y * g y - (cm * μ.real A) * g y) -
          ((cn * μ.real B) * f y - (cm * μ.real A) * (cn * μ.real B)) := by
      ext y; ring
    rw [h1,
      integral_sub (f := fun y ↦ f y * g y - (cm * μ.real A) * g y)
        (g := fun y ↦ (cn * μ.real B) * f y - (cm * μ.real A) * (cn * μ.real B))
        (hfg_int.sub (hg_int.const_mul _)) ((hf_int.const_mul _).sub (integrable_const _)),
      integral_sub (f := fun y ↦ f y * g y) (g := fun y ↦ (cm * μ.real A) * g y)
        hfg_int (hg_int.const_mul _),
      integral_sub (f := fun y ↦ (cn * μ.real B) * f y)
        (g := fun _ ↦ (cm * μ.real A) * (cn * μ.real B))
        (hf_int.const_mul _) (integrable_const _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    ring
  rw [hexp, integral_stepBridgeDensity hstat hA, integral_kernel_pow_real hstat n hB] at hint_nonneg
  linarith [show (cm * μ.real A) * μ.real B + (cn * μ.real B) * μ.real A -
      (cm * μ.real A) * (cn * μ.real B) =
      (cm + cn - cm * cn) * (μ.real A * μ.real B) by ring]

/-- Iterated power bound `1 - ψ'_{k * n₀} ≤ (1 - ψ'_{n₀}) ^ k` along a stationary Markov chain. -/
theorem one_sub_twoTimePsiPrimeMixing_nsmul_mul_le {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (n₀ k : ℕ) :
    1 - twoTimePsiPrimeMixing (fun j (ω : ℕ → α) ↦ ω j)
        (TauCeti.Probability.markovChainLaw μ κ) (k * n₀) ≤
      (1 - twoTimePsiPrimeMixing (fun j (ω : ℕ → α) ↦ ω j)
        (TauCeti.Probability.markovChainLaw μ κ) n₀) ^ k := by
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero, sub_le_self_iff]
    exact twoTimePsiPrimeMixing_nonneg _ _ 0
  | succ k ih =>
    have hstep := one_sub_twoTimePsiPrimeMixing_add_le hstat (k * n₀) n₀
    rw [show (k + 1) * n₀ = k * n₀ + n₀ by ring, pow_succ]
    have hnonneg : 0 ≤ 1 - twoTimePsiPrimeMixing (fun j (ω : ℕ → α) ↦ ω j)
        (TauCeti.Probability.markovChainLaw μ κ) n₀ :=
      sub_nonneg.mpr (twoTimePsiPrimeMixing_le_one _ _ n₀)
    exact hstep.trans (mul_le_mul_of_nonneg_right ih hnonneg)

/-- Monotonicity `ψ'_m ≤ ψ'_{m+n}` along a stationary Markov chain. -/
theorem twoTimePsiPrimeMixing_le_add {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (m n : ℕ) :
    twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) m ≤
      twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) (m + n) := by
  have h := one_sub_twoTimePsiPrimeMixing_add_le hstat m n
  have h1 : 0 ≤ 1 - twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ) m :=
    sub_nonneg.mpr (twoTimePsiPrimeMixing_le_one _ _ m)
  have h2 : 1 - twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ) n ≤ 1 :=
    sub_le_self 1 (twoTimePsiPrimeMixing_nonneg _ _ n)
  nlinarith

private lemma tendsto_nat_div_const_atTop {n₀ : ℕ} (hn₀ : 0 < n₀) :
    Tendsto (fun n : ℕ ↦ n / n₀) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b * n₀, fun _ ha ↦ (Nat.le_div_iff_mul_le hn₀).mpr ha⟩

/-- **Bradley's exponential convergence dichotomy for $\psi'_n$**: if `ψ'_{n₀} > 0` for some
`n₀ ≥ 1` along a stationary Markov chain, then `ψ'_n → 1` as `n → ∞` (with geometric decay of
`1 - ψ'_n`). -/
theorem tendsto_twoTimePsiPrimeMixing_of_pos {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hpos : 0 < twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ) n₀) :
    Tendsto (twoTimePsiPrimeMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ)) atTop (𝓝 1) := by
  set P := TauCeti.Probability.markovChainLaw μ κ
  set X : ℕ → (ℕ → α) → α := fun k ω ↦ ω k
  set r := 1 - twoTimePsiPrimeMixing X P n₀
  have hr0 : 0 ≤ r := sub_nonneg.mpr (twoTimePsiPrimeMixing_le_one X P n₀)
  have hr1 : r < 1 := sub_lt_self 1 hpos
  have hgeom : Tendsto (fun k : ℕ ↦ 1 - r ^ k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have hcomp : Tendsto (fun n : ℕ ↦ 1 - r ^ (n / n₀)) atTop (𝓝 1) :=
    hgeom.comp (tendsto_nat_div_const_atTop hn₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hcomp tendsto_const_nhds (fun n ↦ ?_)
    (fun n ↦ twoTimePsiPrimeMixing_le_one X P n)
  have hdecomp : n = (n / n₀) * n₀ + n % n₀ := (Nat.div_add_mod' n n₀).symm
  have hmono : twoTimePsiPrimeMixing X P ((n / n₀) * n₀) ≤ twoTimePsiPrimeMixing X P n := by
    conv_rhs => rw [hdecomp]
    exact twoTimePsiPrimeMixing_le_add hstat _ _
  have hpow := one_sub_twoTimePsiPrimeMixing_nsmul_mul_le hstat n₀ (n / n₀)
  linarith

private lemma ae_abs_sub_stepBridgeDensity_le {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (m : ℕ) {A : Set α}
    (hA : MeasurableSet A) {rm : ℝ} (hrm0 : 0 ≤ rm)
    (hpsi : twoTimePsiMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ) m ≤ ENNReal.ofReal rm) :
    ∀ᵐ y ∂μ, |stepBridgeDensity μ κ m A y - μ.real A| ≤ rm * μ.real A := by
  set P := TauCeti.Probability.markovChainLaw μ κ
  have hbound_E : ∀ {E : Set α}, MeasurableSet E →
      |P.real ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A ∩ (fun ω : ℕ → α ↦ ω m) ⁻¹' E) -
        μ.real A * μ.real E| ≤ rm * (μ.real A * μ.real E) := by
    intro E hE
    have hup := abs_measureReal_inter_sub_mul_le_of_psiMixing (μ := P) hrm0 hpsi
      (A := (fun ω : ℕ → α ↦ ω 0) ⁻¹' A) (B := (fun ω : ℕ → α ↦ ω m) ⁻¹' E)
      ⟨A, hA, rfl⟩ ⟨E, hE, rfl⟩
    have hm0 : P.real ((fun ω : ℕ → α ↦ ω 0) ⁻¹' A) = μ.real A := by
      rw [← map_measureReal_apply (measurable_pi_apply 0) hA,
        TauCeti.Probability.markovChainLaw_map_eval_zero]
    have hmm : P.real ((fun ω : ℕ → α ↦ ω m) ⁻¹' E) = μ.real E := by
      rw [← map_measureReal_apply (measurable_pi_apply m) hE, Measure.markovChainLaw_map_eval,
        stationary_kernel_pow_comp hstat m]
    rwa [hm0, hmm] at hup
  have hupper : ∀ᵐ y ∂μ, stepBridgeDensity μ κ m A y ≤ (1 + rm) * μ.real A := by
    refine ae_le_of_forall_setIntegral_le (integrable_stepBridgeDensity hstat m A)
      (integrable_const _) fun E hE _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, setIntegral_stepBridgeDensity hstat hA hE]
    have hE' := (abs_le.mp (hbound_E hE)).2
    linarith [show (1 + rm) * μ.real A * μ.real E =
      μ.real A * μ.real E + rm * (μ.real A * μ.real E) by ring]
  have hlower : ∀ᵐ y ∂μ, (1 - rm) * μ.real A ≤ stepBridgeDensity μ κ m A y := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _)
      (integrable_stepBridgeDensity hstat m A) fun E hE _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, setIntegral_stepBridgeDensity hstat hA hE]
    have hE' := (abs_le.mp (hbound_E hE)).1
    linarith [show (1 - rm) * μ.real A * μ.real E =
      μ.real A * μ.real E - rm * (μ.real A * μ.real E) by ring]
  filter_upwards [hupper, hlower] with y hyu hyl
  rw [abs_le]
  constructor <;> linarith

private lemma ae_abs_sub_kernel_pow_le {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (n : ℕ) {B : Set α}
    (hB : MeasurableSet B) {rn : ℝ} (hrn0 : 0 ≤ rn)
    (hpsi : twoTimePsiMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ) n ≤ ENNReal.ofReal rn) :
    ∀ᵐ y ∂μ, |((κ ^ n) y).real B - μ.real B| ≤ rn * μ.real B := by
  have hbound_E : ∀ {E : Set α}, MeasurableSet E →
      |(TauCeti.Probability.markovChainLaw μ κ).real
          ((fun ω : ℕ → α ↦ ω 0) ⁻¹' E ∩ (fun ω : ℕ → α ↦ ω n) ⁻¹' B) -
        μ.real E * μ.real B| ≤ rn * (μ.real E * μ.real B) := by
    intro E hE
    have hup := abs_measureReal_inter_sub_mul_le_of_psiMixing
      (μ := TauCeti.Probability.markovChainLaw μ κ) hrn0 hpsi
      (A := (fun ω : ℕ → α ↦ ω 0) ⁻¹' E) (B := (fun ω : ℕ → α ↦ ω n) ⁻¹' B)
      ⟨E, hE, rfl⟩ ⟨B, hB, rfl⟩
    rwa [markovChainLaw_real_eval_zero μ κ hE, markovChainLaw_real_eval hstat n hB] at hup
  have hupper : ∀ᵐ y ∂μ, ((κ ^ n) y).real B ≤ (1 + rn) * μ.real B := by
    refine ae_le_of_forall_setIntegral_le (integrable_kernel_pow_real μ κ n hB)
      (integrable_const _) fun E hE _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, ← markovChainLaw_pair_real hE hB]
    have hE' := (abs_le.mp (hbound_E hE)).2
    linarith [show (1 + rn) * μ.real B * μ.real E =
      μ.real E * μ.real B + rn * (μ.real E * μ.real B) by ring]
  have hlower : ∀ᵐ y ∂μ, (1 - rn) * μ.real B ≤ ((κ ^ n) y).real B := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _)
      (integrable_kernel_pow_real μ κ n hB) fun E hE _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul, ← markovChainLaw_pair_real hE hB]
    have hE' := (abs_le.mp (hbound_E hE)).1
    linarith [show (1 - rn) * μ.real B * μ.real E =
      μ.real E * μ.real B - rn * (μ.real E * μ.real B) by ring]
  filter_upwards [hupper, hlower] with y hyu hyl
  rw [abs_le]
  constructor <;> linarith

/-- **Submultiplicativity of symmetric $\psi$-mixing along stationary Markov chains**:
`ψ_{m+n} ≤ ψ_m * ψ_n` in `ℝ≥0∞`. -/
theorem twoTimePsiMixing_add_le {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (m n : ℕ) :
    twoTimePsiMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) (m + n) ≤
      twoTimePsiMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) m *
      twoTimePsiMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) n := by
  set P := TauCeti.Probability.markovChainLaw μ κ
  set X : ℕ → (ℕ → α) → α := fun k ω ↦ ω k
  rcases eq_top_or_lt_top (twoTimePsiMixing X P m) with hm_top | hm_lt
  · rw [hm_top]
    rcases eq_or_ne (twoTimePsiMixing X P n) 0 with hn0 | hn_ne
    · rw [hn0, mul_zero]
      rw [twoTimePsiMixing_def, psiMixing_le_iff]
      rintro _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
      have hn_le0 : twoTimePsiMixing X P n ≤ ENNReal.ofReal 0 := by simp [hn0]
      have hae_g := ae_abs_sub_kernel_pow_le hstat n hB le_rfl hn_le0
      rw [markovChainLaw_real_eval_zero μ κ hA, markovChainLaw_real_eval hstat (m + n) hB,
        chapman_kolmogorov_bridge_integral hstat hA hB]
      have hcongr : (fun y ↦ stepBridgeDensity μ κ m A y * ((κ ^ n) y).real B) =ᵐ[μ]
          fun y ↦ stepBridgeDensity μ κ m A y * μ.real B := by
        filter_upwards [hae_g] with y hy
        simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at hy
        rw [hy]
      rw [integral_congr_ae hcongr, integral_mul_const, integral_stepBridgeDensity hstat hA,
        sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]
    · rw [ENNReal.top_mul hn_ne]; exact le_top
  · rcases eq_top_or_lt_top (twoTimePsiMixing X P n) with hn_top | hn_lt
    · rw [hn_top]
      rcases eq_or_ne (twoTimePsiMixing X P m) 0 with hm0 | hm_ne
      · rw [hm0, zero_mul]
        rw [twoTimePsiMixing_def, psiMixing_le_iff]
        rintro _ _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
        have hm_le0 : twoTimePsiMixing X P m ≤ ENNReal.ofReal 0 := by simp [hm0]
        have hae_f := ae_abs_sub_stepBridgeDensity_le hstat m hA le_rfl hm_le0
        rw [markovChainLaw_real_eval_zero μ κ hA, markovChainLaw_real_eval hstat (m + n) hB,
          chapman_kolmogorov_bridge_integral hstat hA hB]
        have hcongr : (fun y ↦ stepBridgeDensity μ κ m A y * ((κ ^ n) y).real B) =ᵐ[μ]
            fun y ↦ μ.real A * ((κ ^ n) y).real B := by
          filter_upwards [hae_f] with y hy
          simp only [zero_mul, abs_nonpos_iff, sub_eq_zero] at hy
          rw [hy]
        rw [integral_congr_ae hcongr, integral_const_mul, integral_kernel_pow_real hstat n hB,
          sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]
      · rw [ENNReal.mul_top hm_ne]; exact le_top
    · set rm := (twoTimePsiMixing X P m).toReal
      set rn := (twoTimePsiMixing X P n).toReal
      have hrm0 : 0 ≤ rm := ENNReal.toReal_nonneg
      have hrn0 : 0 ≤ rn := ENNReal.toReal_nonneg
      have hrm_eq : ENNReal.ofReal rm = twoTimePsiMixing X P m := ENNReal.ofReal_toReal hm_lt.ne
      have hrn_eq : ENNReal.ofReal rn = twoTimePsiMixing X P n := ENNReal.ofReal_toReal hn_lt.ne
      rw [← hrm_eq, ← hrn_eq, ← ENNReal.ofReal_mul hrm0, twoTimePsiMixing_def, psiMixing_le_iff]
      rintro _ _ ⟨A, hA, rfl⟩ hApos ⟨B, hB, rfl⟩ hBpos
      rw [markovChainLaw_real_eval_zero μ κ hA] at hApos
      rw [markovChainLaw_real_eval hstat (m + n) hB] at hBpos
      rw [markovChainLaw_real_eval_zero μ κ hA, markovChainLaw_real_eval hstat (m + n) hB,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hrm0 hrn0),
        div_le_iff₀ (mul_pos hApos hBpos), chapman_kolmogorov_bridge_integral hstat hA hB]
      set f := stepBridgeDensity μ κ m A
      set g : α → ℝ := fun y ↦ ((κ ^ n) y).real B
      have hf_meas : Measurable f := stepBridgeDensity_measurable μ κ m A
      have hg_meas : Measurable g := (Kernel.measurable_coe _ hB).ennreal_toReal
      have hf_int : Integrable f μ := integrable_stepBridgeDensity hstat m A
      have hg_int : Integrable g μ := integrable_kernel_pow_real μ κ n hB
      have hfg_int : Integrable (fun y ↦ f y * g y) μ :=
        Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable 1 (by
          filter_upwards [stepBridgeDensity_mem_Icc hstat m A] with y hy
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.1 measureReal_nonneg)]
          exact mul_le_one_of_bounds hy.2 measureReal_nonneg (kernel_pow_real_le_one κ n y B))
      have hcenter :
          (∫ y, f y * g y ∂μ) - μ.real A * μ.real B =
            ∫ y, (f y - μ.real A) * (g y - μ.real B) ∂μ := by
        have h1 : (fun y ↦ (f y - μ.real A) * (g y - μ.real B)) =
            fun y ↦ (f y * g y - μ.real A * g y) -
              (μ.real B * f y - μ.real A * μ.real B) := by ext y; ring
        rw [h1,
          integral_sub (f := fun y ↦ f y * g y - μ.real A * g y)
            (g := fun y ↦ μ.real B * f y - μ.real A * μ.real B)
            (hfg_int.sub (hg_int.const_mul _)) ((hf_int.const_mul _).sub (integrable_const _)),
          integral_sub (f := fun y ↦ f y * g y) (g := fun y ↦ μ.real A * g y)
            hfg_int (hg_int.const_mul _),
          integral_sub (f := fun y ↦ μ.real B * f y) (g := fun _ ↦ μ.real A * μ.real B)
            (hf_int.const_mul _) (integrable_const _),
          integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
          integral_stepBridgeDensity hstat hA, integral_kernel_pow_real hstat n hB]
        ring
      rw [hcenter]
      have hae_f := ae_abs_sub_stepBridgeDensity_le hstat m hA hrm0 hrm_eq.symm.le
      have hae_g := ae_abs_sub_kernel_pow_le hstat n hB hrn0 hrn_eq.symm.le
      have hprod_int : Integrable (fun y ↦ (f y - μ.real A) * (g y - μ.real B)) μ := by
        refine (hg_int.sub (integrable_const _)).bdd_mul (c := rm * μ.real A)
          (hf_int.sub (integrable_const _)).aestronglyMeasurable ?_
        filter_upwards [hae_f] with y hfy
        rwa [Real.norm_eq_abs]
      calc |∫ y, (f y - μ.real A) * (g y - μ.real B) ∂μ|
          ≤ ∫ y, |(f y - μ.real A) * (g y - μ.real B)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ : α, (rm * μ.real A) * (rn * μ.real B) ∂μ := by
          refine integral_mono_ae hprod_int.norm (integrable_const _) ?_
          filter_upwards [hae_f, hae_g] with y hfy hgy
          rw [abs_mul]
          exact mul_le_mul hfy hgy (abs_nonneg _) (mul_nonneg hrm0 measureReal_nonneg)
        _ = (rm * rn) * (μ.real A * μ.real B) := by
          rw [integral_const, probReal_univ, one_smul]; ring

private lemma ae_upper_of_twoTimePsiStarMixing {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (n : ℕ) {B : Set α}
    (hB : MeasurableSet B) {rn : ℝ} (hrn0 : 0 ≤ rn)
    (hpsi : twoTimePsiStarMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ) n ≤ ENNReal.ofReal rn) :
    ∀ᵐ y ∂μ, ((κ ^ n) y).real B ≤ rn * μ.real B := by
  refine ae_le_of_forall_setIntegral_le (integrable_kernel_pow_real μ κ n hB)
    (integrable_const _) fun E hE _ ↦ ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real E), ← markovChainLaw_pair_real hE hB]
  have hup := measureReal_inter_le_of_psiStarMixing (μ := TauCeti.Probability.markovChainLaw μ κ)
    hrn0 hpsi (A := (fun ω : ℕ → α ↦ ω 0) ⁻¹' E) (B := (fun ω : ℕ → α ↦ ω n) ⁻¹' B)
    ⟨E, hE, rfl⟩ ⟨B, hB, rfl⟩
  rw [markovChainLaw_real_eval_zero μ κ hE, markovChainLaw_real_eval hstat n hB,
    mul_comm (μ.real E), ← mul_assoc] at hup
  exact hup

/-- **Antitonicity of upper $\psi^*$-mixing along stationary Markov chains**:
`ψ*_{m+n} ≤ ψ*_n` in `ℝ≥0∞`. -/
theorem twoTimePsiStarMixing_add_le_right {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ) (m n : ℕ) :
    twoTimePsiStarMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) (m + n) ≤
      twoTimePsiStarMixing (fun k (ω : ℕ → α) ↦ ω k)
        (TauCeti.Probability.markovChainLaw μ κ) n := by
  set P := TauCeti.Probability.markovChainLaw μ κ
  set X : ℕ → (ℕ → α) → α := fun k ω ↦ ω k
  rcases eq_top_or_lt_top (twoTimePsiStarMixing X P n) with hn_top | hn_lt
  · rw [hn_top]; exact le_top
  · set rn := (twoTimePsiStarMixing X P n).toReal
    have hrn0 : 0 ≤ rn := ENNReal.toReal_nonneg
    have hrn_eq : ENNReal.ofReal rn = twoTimePsiStarMixing X P n := ENNReal.ofReal_toReal hn_lt.ne
    rw [← hrn_eq, twoTimePsiStarMixing_def, psiStarMixing_le_iff]
    rintro _ _ ⟨A, hA, rfl⟩ hApos ⟨B, hB, rfl⟩ hBpos
    have hm0' : P.real (X 0 ⁻¹' A) = μ.real A := by
      rw [← map_measureReal_apply (measurable_pi_apply 0) hA,
        TauCeti.Probability.markovChainLaw_map_eval_zero]
    have hmn : P.real (X (m + n) ⁻¹' B) = μ.real B := by
      rw [← map_measureReal_apply (measurable_pi_apply (m + n)) hB, Measure.markovChainLaw_map_eval,
        stationary_kernel_pow_comp hstat (m + n)]
    rw [hm0'] at hApos
    rw [hmn] at hBpos
    have hfin : P (X 0 ⁻¹' A) * P (X (m + n) ⁻¹' B) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have hpos_enn : 0 < P (X 0 ⁻¹' A) * P (X (m + n) ⁻¹' B) := by
      refine ENNReal.mul_pos ?_ ?_
      · rw [← ofReal_measureReal, hm0']; exact (ENNReal.ofReal_pos.mpr hApos).ne'
      · rw [← ofReal_measureReal, hmn]; exact (ENNReal.ofReal_pos.mpr hBpos).ne'
    rw [ENNReal.div_le_iff hpos_enn.ne' hfin, ← ofReal_measureReal, ← ofReal_measureReal,
      ← ofReal_measureReal, hm0', hmn, ← ENNReal.ofReal_mul hApos.le, ← ENNReal.ofReal_mul hrn0,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hrn0 (mul_nonneg hApos.le hBpos.le)),
      chapman_kolmogorov_bridge_integral hstat hA hB]
    have hae_g := ae_upper_of_twoTimePsiStarMixing hstat n hB hrn0 hrn_eq.symm.le
    calc ∫ y, stepBridgeDensity μ κ m A y * ((κ ^ n) y).real B ∂μ
        ≤ ∫ y, stepBridgeDensity μ κ m A y * (rn * μ.real B) ∂μ := by
          refine integral_mono_ae
            (Integrable.of_bound
              ((stepBridgeDensity_measurable μ κ m A).mul
                (Kernel.measurable_coe _ hB).ennreal_toReal).aestronglyMeasurable 1
              (by
                filter_upwards [stepBridgeDensity_mem_Icc hstat m A] with y hy
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.1 measureReal_nonneg)]
                exact mul_le_one_of_bounds hy.2 measureReal_nonneg
                  (kernel_pow_real_le_one κ n y B)))
            ((integrable_stepBridgeDensity hstat m A).mul_const _) ?_
          filter_upwards [stepBridgeDensity_mem_Icc hstat m A, hae_g] with y hy hgy
          exact mul_le_mul_of_nonneg_left hgy hy.1
      _ = rn * (μ.real A * μ.real B) := by
        rw [integral_mul_const, integral_stepBridgeDensity hstat hA]; ring

/-- **Bradley's upper-mixing convergence for stationary $\phi$-mixing Markov chains**: if a
stationary Markov chain is two-time $\phi$-mixing (`ϕ_m → 0`) and `ψ*_{n₀} < ∞` for some `n₀`,
then `ψ*_n → 1` as `n → ∞`. -/
theorem tendsto_twoTimePsiStarMixing_of_lt_top {μ : Measure α} [IsProbabilityMeasure μ]
    {κ : Kernel α α} [IsMarkovKernel κ] (hstat : κ ∘ₘ μ = μ)
    (hphi : Tendsto (fun m : ℕ ↦
      phiMixing (MeasurableSpace.comap (fun ω : ℕ → α ↦ ω 0) inferInstance)
        (MeasurableSpace.comap (fun ω : ℕ → α ↦ ω m) inferInstance)
        (TauCeti.Probability.markovChainLaw μ κ)) atTop (𝓝 0))
    {n₀ : ℕ}
    (hlt : twoTimePsiStarMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ) n₀ < ⊤) :
    Tendsto (twoTimePsiStarMixing (fun k (ω : ℕ → α) ↦ ω k)
      (TauCeti.Probability.markovChainLaw μ κ)) atTop (𝓝 1) := by
  set P := TauCeti.Probability.markovChainLaw μ κ
  set X : ℕ → (ℕ → α) → α := fun k ω ↦ ω k
  set r₀ := (twoTimePsiStarMixing X P n₀).toReal
  have hr₀_ge1 : 1 ≤ r₀ := by
    have h1 : (1 : ℝ≥0∞) ≤ twoTimePsiStarMixing X P n₀ := one_le_psiStarMixing _ _ P
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal hlt.ne,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h1
    exact h1
  have hr₀_eq : ENNReal.ofReal r₀ = twoTimePsiStarMixing X P n₀ := ENNReal.ofReal_toReal hlt.ne
  have hbound : ∀ m : ℕ, twoTimePsiStarMixing X P (m + n₀) ≤
      ENNReal.ofReal (1 + r₀ * phiMixing (MeasurableSpace.comap (X 0) inferInstance)
        (MeasurableSpace.comap (X m) inferInstance) P) := by
    intro m
    set φm := phiMixing (MeasurableSpace.comap (X 0) inferInstance)
      (MeasurableSpace.comap (X m) inferInstance) P
    have hφm0 : 0 ≤ φm := phiMixing_nonneg _ _ P
    rw [twoTimePsiStarMixing_def, psiStarMixing_le_iff]
    rintro _ _ ⟨A, hA, rfl⟩ hApos ⟨B, hB, rfl⟩ hBpos
    have hm0' : P.real (X 0 ⁻¹' A) = μ.real A := by
      rw [← map_measureReal_apply (measurable_pi_apply 0) hA,
        TauCeti.Probability.markovChainLaw_map_eval_zero]
    have hmn : P.real (X (m + n₀) ⁻¹' B) = μ.real B := by
      rw [← map_measureReal_apply (measurable_pi_apply (m + n₀)) hB,
        Measure.markovChainLaw_map_eval, stationary_kernel_pow_comp hstat (m + n₀)]
    rw [hm0'] at hApos
    rw [hmn] at hBpos
    have hfin : P (X 0 ⁻¹' A) * P (X (m + n₀) ⁻¹' B) ≠ ⊤ :=
      ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
    have hpos_enn : 0 < P (X 0 ⁻¹' A) * P (X (m + n₀) ⁻¹' B) := by
      refine ENNReal.mul_pos ?_ ?_
      · rw [← ofReal_measureReal, hm0']; exact (ENNReal.ofReal_pos.mpr hApos).ne'
      · rw [← ofReal_measureReal, hmn]; exact (ENNReal.ofReal_pos.mpr hBpos).ne'
    rw [ENNReal.div_le_iff hpos_enn.ne' hfin, ← ofReal_measureReal, ← ofReal_measureReal,
      ← ofReal_measureReal, hm0', hmn, ← ENNReal.ofReal_mul hApos.le,
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (mul_nonneg hApos.le hBpos.le)),
      chapman_kolmogorov_bridge_integral hstat hA hB]
    set f := stepBridgeDensity μ κ m A
    set g : α → ℝ := fun y ↦ ((κ ^ n₀) y).real B
    have hf_meas : Measurable f := stepBridgeDensity_measurable μ κ m A
    have hg_meas : Measurable g := (Kernel.measurable_coe _ hB).ennreal_toReal
    have hf_int : Integrable f μ := integrable_stepBridgeDensity hstat m A
    have hg_int : Integrable g μ := integrable_kernel_pow_real μ κ n₀ hB
    have hfg_int : Integrable (fun y ↦ f y * g y) μ :=
      Integrable.of_bound (hf_meas.mul hg_meas).aestronglyMeasurable 1 (by
        filter_upwards [stepBridgeDensity_mem_Icc hstat m A] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.1 measureReal_nonneg)]
        exact mul_le_one_of_bounds hy.2 measureReal_nonneg (kernel_pow_real_le_one κ n₀ y B))
    have hae_g := ae_upper_of_twoTimePsiStarMixing hstat n₀ hB (by positivity) hr₀_eq.symm.le
    set E := {y | μ.real A ≤ f y}
    have hE : MeasurableSet E := measurableSet_le measurable_const hf_meas
    have hpoint : ∀ᵐ y ∂μ,
        (f y - μ.real A) * g y ≤ E.indicator (fun z ↦ (f z - μ.real A) * (r₀ * μ.real B)) y := by
      filter_upwards [hae_g] with y hgy
      by_cases hyE : y ∈ E
      · have hy' : μ.real A ≤ f y := hyE
        rw [Set.indicator_of_mem hyE]
        exact mul_le_mul_of_nonneg_left hgy (sub_nonneg.mpr hy')
      · have hy' : f y < μ.real A := lt_of_not_ge hyE
        rw [Set.indicator_of_notMem hyE]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy'.le) measureReal_nonneg
    have hsub_eq : (fun y ↦ (f y - μ.real A) * g y) = fun y ↦ f y * g y - μ.real A * g y := by
      ext y; ring
    have hsub_int : Integrable (fun y ↦ f y * g y - μ.real A * g y) μ :=
      hfg_int.sub (hg_int.const_mul _)
    have hind_int : Integrable (E.indicator fun z ↦ (f z - μ.real A) * (r₀ * μ.real B)) μ :=
      ((hf_int.sub (integrable_const _)).mul_const _).indicator hE
    have hle1 := integral_mono_ae (hsub_eq ▸ hsub_int) hind_int hpoint
    rw [hsub_eq, integral_sub (f := fun y ↦ f y * g y) (g := fun y ↦ μ.real A * g y)
        hfg_int (hg_int.const_mul _),
      integral_const_mul, integral_kernel_pow_real hstat n₀ hB, integral_indicator hE,
      integral_mul_const, integral_sub hf_int.integrableOn (integrable_const _).integrableOn,
      setIntegral_const, smul_eq_mul, setIntegral_stepBridgeDensity hstat hA hE] at hle1
    have hphi_E := mul_le_phiMixing_mul (μ := P)
      (mA := MeasurableSpace.comap (X 0) inferInstance)
      (mB := MeasurableSpace.comap (X m) inferInstance) ⟨A, hA, rfl⟩ ⟨E, hE, rfl⟩
    have hm0A : P.real (X 0 ⁻¹' A) = μ.real A := by
      rw [← map_measureReal_apply (measurable_pi_apply 0) hA,
        TauCeti.Probability.markovChainLaw_map_eval_zero]
    have hmmE : P.real (X m ⁻¹' E) = μ.real E := by
      rw [← map_measureReal_apply (measurable_pi_apply m) hE,
        Measure.markovChainLaw_map_eval, stationary_kernel_pow_comp hstat m]
    rw [hm0A, hmmE] at hphi_E
    have habsE := le_abs_self (P.real (X 0 ⁻¹' A ∩ X m ⁻¹' E) - μ.real A * μ.real E)
    have hdiff_le : P.real (X 0 ⁻¹' A ∩ X m ⁻¹' E) - μ.real E * μ.real A ≤ φm * μ.real A := by
      linarith [show μ.real E * μ.real A = μ.real A * μ.real E by ring]
    have hscaled : (P.real (X 0 ⁻¹' A ∩ X m ⁻¹' E) - μ.real E * μ.real A) * (r₀ * μ.real B) ≤
        (φm * μ.real A) * (r₀ * μ.real B) :=
      mul_le_mul_of_nonneg_right hdiff_le (by positivity)
    linarith [show (1 + r₀ * φm) * (μ.real A * μ.real B) =
      μ.real A * μ.real B + (φm * μ.real A) * (r₀ * μ.real B) by ring]
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (1 + r₀ * phiMixing (MeasurableSpace.comap (X 0) inferInstance)
        (MeasurableSpace.comap (X m) inferInstance) P)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hreal : Tendsto (fun m : ℕ ↦
        1 + r₀ * phiMixing (MeasurableSpace.comap (X 0) inferInstance)
          (MeasurableSpace.comap (X m) inferInstance) P) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hphi.const_mul r₀)
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp hreal
  have hlim_shift : Tendsto (fun m : ℕ ↦ twoTimePsiStarMixing X P (m + n₀)) atTop (𝓝 (1 : ℝ≥0∞)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun m ↦ one_le_psiStarMixing (MeasurableSpace.comap (X 0) inferInstance)
        (MeasurableSpace.comap (X (m + n₀)) inferInstance) P)
      hbound
  exact (Filter.tendsto_add_atTop_iff_nat (f := twoTimePsiStarMixing X P) n₀).mp hlim_shift

end StationaryMarkovContraction

end MarkovProcessPsiMixing

/-! ### Non-vacuity and separation witnesses on `Bool` -/

section PsiMixingWitnesses

private lemma bool_set_cases (S : Set Bool) :
    S = ∅ ∨ S = Set.univ ∨ S = {true} ∨ S = {false} := by
  by_cases ht : true ∈ S <;> by_cases hf : false ∈ S
  · right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; left; ext b; cases b <;> simp [ht, hf]
  · right; right; right; ext b; cases b <;> simp [ht, hf]
  · left; ext b; cases b <;> simp [ht, hf]

/-- On `Bool` with the fair-coin measure, `psiPrimeMixing ⊤ ⊤ μ_fair = 0`. -/
theorem psiPrimeMixing_top_bool :
    psiPrimeMixing (⊤ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 0 := by
  have := isProbabilityMeasure_fairCoinBool
  refine le_antisymm ?_ (psiPrimeMixing_nonneg _ _ _)
  have htrue : ((2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false).real {true} = 1 / 2 := by
    simp [measureReal_def, ENNReal.toReal_inv]
  have hfalse : ((2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false).real {false} = 1 / 2 := by
    simp [measureReal_def, ENNReal.toReal_inv]
  have hle := psiPrimeMixing_le
    (μ := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false)
    (mA := (⊤ : MeasurableSpace Bool)) (mB := ⊤)
    (A := {true}) (B := {false}) trivial (by linarith) trivial (by linarith)
  have hinter : ({true} ∩ {false} : Set Bool) = ∅ := by ext b; cases b <;> simp
  rwa [hinter, measureReal_empty, zero_div] at hle

/-- On `Bool` with the fair-coin measure, `psiMixing ⊤ ⊤ μ_fair = 1`. -/
theorem psiMixing_top_bool :
    psiMixing (⊤ : MeasurableSpace Bool) ⊤
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) = 1 := by
  set μ := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have := isProbabilityMeasure_fairCoinBool
  have htrue : μ.real {true} = 1 / 2 := by simp [μ, measureReal_def, ENNReal.toReal_inv]
  have hfalse : μ.real {false} = 1 / 2 := by simp [μ, measureReal_def, ENNReal.toReal_inv]
  refine le_antisymm (psiMixing_le_iff.mpr fun A B _ hApos _ hBpos ↦ ?_) ?_
  · rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one,
      div_le_iff₀ (mul_pos hApos hBpos), one_mul]
    rcases bool_set_cases A with rfl | rfl | rfl | rfl
    · simp at hApos
    · rw [Set.univ_inter, probReal_univ, one_mul, sub_self, abs_zero]
      exact measureReal_nonneg
    · rcases bool_set_cases B with rfl | rfl | rfl | rfl
      · simp at hBpos
      · rw [Set.inter_univ, probReal_univ, mul_one, sub_self, abs_zero]
        exact measureReal_nonneg
      · rw [Set.inter_self, htrue]; norm_num
      · have hinter : ({true} ∩ {false} : Set Bool) = ∅ := by ext b; cases b <;> simp
        rw [hinter, measureReal_empty, htrue, hfalse]; norm_num
    · rcases bool_set_cases B with rfl | rfl | rfl | rfl
      · simp at hBpos
      · rw [Set.inter_univ, probReal_univ, mul_one, sub_self, abs_zero]
        exact measureReal_nonneg
      · have hinter : ({false} ∩ {true} : Set Bool) = ∅ := by ext b; cases b <;> simp
        rw [hinter, measureReal_empty, htrue, hfalse]; norm_num
      · rw [Set.inter_self, hfalse]; norm_num
  · have hle := le_psiMixing (μ := μ) (mA := (⊤ : MeasurableSpace Bool)) (mB := ⊤)
      (A := {true}) (B := {false}) trivial (by linarith) trivial (by linarith)
    have hinter : ({true} ∩ {false} : Set Bool) = ∅ := by ext b; cases b <;> simp
    rw [hinter, measureReal_empty, htrue, hfalse] at hle
    norm_num at hle
    exact hle

end PsiMixingWitnesses

end ProbabilityTheory
