module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Process.Filtration.Progressive

import PaperLib.Probability.Process.Optional
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Topology.Instances.Real.DyadicGrid

/-!
# Hilbert Space of Square-Integrable Progressively Measurable Processes

This module constructs the Hilbert space $\mathcal{A}$ of square-integrable progressively measurable
real-valued processes on a finite deterministic horizon $[0, T]$ (continuous time) as well as its
discrete-time counterpart over a finite adapted time grid $\mathbb{T} \cong \mathrm{Fin}\,(N + 1)$.

In continuous time, $\mathcal{A}(T, \mathbb{F}, \mathbb{P})$ is realized canonically on Mathlib's
subspace `MeasureTheory.lpMeas ℝ ℝ F.progressive 2 μ`, where
`μ = ((Measure.restrict volume (Set.Icc (0 : ℝ) T)).comap Subtype.val).prod P` on
`Icc (0 : ℝ) T × Ω`. This directly equips `IntervalProgressiveL2` with a genuine
`InnerProductSpace ℝ` instance matching
$$\langle a_1, a_2 \rangle = \mathbb{E}_{\mathbb{P}}\!\left[\int_0^T a_1(t) a_2(t)\,dt\right]$$
and completeness (`CompleteSpace`). When $\mathbb{F}$ is left-continuous and each $\mathcal{F}_t$ is
separable (in particular, countably generated up to $\mathbb{P}$-null sets), $\mathcal{A}$ is
separable (`SeparableSpace`) — both in continuous time via predictable dyadic generation and in
discrete time over finite adapted time grids.

## Main declarations

* `ProbabilityTheory.SeparableSigmaAlgebra`, `ProbabilityTheory.separableSigmaAlgebra_def`,
  `ProbabilityTheory.separableSigmaAlgebra_iff`,
  `ProbabilityTheory.separableSigmaAlgebra_of_countablyGenerated`,
  `ProbabilityTheory.separableSigmaAlgebra_of_isCountablyGenerated`,
  `ProbabilityTheory.SeparableSigmaAlgebra.isSeparable_trim`:
  separable sub-$\sigma$-algebras via countable $\mathbb{P}$-symmetric-difference density.
* `ProbabilityTheory.progTimeMeasure`, `ProbabilityTheory.IntervalProgressiveL2`,
  `ProbabilityTheory.progressive_le_prod_Icc`,
  `ProbabilityTheory.instCompleteSpaceIntervalProgressiveL2`,
  `ProbabilityTheory.IntervalProgressiveL2.inner_eq_integral`,
  `ProbabilityTheory.IntervalProgressiveL2.norm_sq_eq_integral`,
  `ProbabilityTheory.IntervalProgressiveL2.inner_eq_expectation_integral`,
  `ProbabilityTheory.IntervalProgressiveL2.inner_eq_expectation_intervalIntegral`,
  `ProbabilityTheory.IsLeftContinuousFiltration`,
  `ProbabilityTheory.IntervalProgressiveL2.separableSpace_of_isLeftContinuous`:
  continuous-time Hilbert space of $\mathbb{F}$-progressive $L^2(\mathrm{d}t \otimes \mathbb{P})$
  processes on $[0, T] \times \Omega$ and its separability theorem.
* `ProbabilityTheory.discreteAdaptedSigma`, `ProbabilityTheory.discreteAdaptedMeasure`,
  `ProbabilityTheory.DiscreteAdaptedL2`, `ProbabilityTheory.discreteAdaptedSigma_le_prod`,
  `ProbabilityTheory.instCompleteSpaceDiscreteAdaptedL2`,
  `ProbabilityTheory.DiscreteAdaptedL2.inner_eq_integral`,
  `ProbabilityTheory.DiscreteAdaptedL2.separableSpace`:
  discrete-time finite-grid Hilbert space of adapted square-integrable processes and its
  separability theorem.
* `ProbabilityTheory.exists_nontrivial_separableSpace_intervalProgressiveL2`,
  `ProbabilityTheory.exists_not_separableSigmaAlgebra`:
  `[Nontrivial]` positive and negative witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped ENNReal InnerProductSpace ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### Separable sub-σ-algebras -/

section SeparableSigmaAlgebra

variable {Ω : Type*}

/-- A sub-`σ`-algebra `𝒢 ≤ m₀` on `(Ω, m₀, P)` is separable if there exists a countable family
`𝒞 ⊆ MeasurableSet[𝒢]` approximating every `A ∈ MeasurableSet[𝒢]` arbitrarily closely in
`P (A ∆ B)`. -/
def SeparableSigmaAlgebra {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : MeasurableSpace Ω) : Prop :=
  𝒢 ≤ m₀ ∧ ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧ (∀ B ∈ 𝒞, MeasurableSet[𝒢] B) ∧
    ∀ A : Set Ω, MeasurableSet[𝒢] A → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B ∈ 𝒞, P (symmDiff A B) < ε

theorem separableSigmaAlgebra_def {m₀ : MeasurableSpace Ω} (P : Measure Ω)
    (𝒢 : MeasurableSpace Ω) :
    SeparableSigmaAlgebra P 𝒢 =
      (𝒢 ≤ m₀ ∧ ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧ (∀ B ∈ 𝒞, MeasurableSet[𝒢] B) ∧
        ∀ A : Set Ω, MeasurableSet[𝒢] A → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ B ∈ 𝒞, P (symmDiff A B) < ε) := rfl

@[simp, grind =]
theorem separableSigmaAlgebra_iff {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {𝒢 : MeasurableSpace Ω} :
    SeparableSigmaAlgebra P 𝒢 ↔
      𝒢 ≤ m₀ ∧ ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧ (∀ B ∈ 𝒞, MeasurableSet[𝒢] B) ∧
        ∀ A : Set Ω, MeasurableSet[𝒢] A → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ B ∈ 𝒞, P (symmDiff A B) < ε := Iff.rfl

/-- Every `SeparableSigmaAlgebra` induces a `MeasureTheory.IsSeparable` trimmed measure. -/
theorem SeparableSigmaAlgebra.isSeparable_trim {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {𝒢 : MeasurableSpace Ω} (hsep : SeparableSigmaAlgebra P 𝒢) :
    @MeasureTheory.IsSeparable Ω 𝒢 (P.trim hsep.1) := by
  let _ := 𝒢
  refine ⟨⟨hsep.2.choose, hsep.2.choose_spec.1,
    ⟨hsep.2.choose_spec.2.1, fun s hs _ ε hε ↦ ?_⟩⟩⟩
  obtain ⟨B, hB, hlt⟩ :=
    hsep.2.choose_spec.2.2 s hs (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  refine ⟨B, hB, ?_⟩
  rw [@trim_measurableSet_eq Ω 𝒢 m₀ P (symmDiff s B) hsep.1
    (hs.symmDiff (hsep.2.choose_spec.2.1 B hB))]
  exact hlt

/-- If `𝒢 ≤ m₀` is countably generated up to `P`-null sets by a family `𝒞' ⊆ MeasurableSet[𝒢]`,
then `SeparableSigmaAlgebra P 𝒢` holds for any finite measure `P`. -/
theorem separableSigmaAlgebra_of_countablyGenerated {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m₀)
    (hcg : ∃ 𝒞' : Set (Set Ω), 𝒞'.Countable ∧ (∀ B ∈ 𝒞', MeasurableSet[𝒢] B) ∧
      ∀ A : Set Ω, MeasurableSet[𝒢] A →
        ∃ B' : Set Ω, MeasurableSet[MeasurableSpace.generateFrom 𝒞'] B' ∧
          P (symmDiff A B') = 0) :
    SeparableSigmaAlgebra P 𝒢 := by
  classical
  rcases hcg with ⟨𝒞', h𝒞'c, h𝒞'm, happrox⟩
  let mgen : MeasurableSpace Ω := MeasurableSpace.generateFrom 𝒞'
  have hgen_le : mgen ≤ 𝒢 := MeasurableSpace.generateFrom_le h𝒞'm
  have hgen_m0 : mgen ≤ m₀ := hgen_le.trans h𝒢
  let P_gen : @Measure Ω mgen := P.trim hgen_m0
  have hfin_gen : @IsFiniteMeasure Ω mgen P_gen := by
    refine ⟨?_⟩
    rw [@trim_measurableSet_eq Ω mgen m₀ P Set.univ hgen_m0 (by
      let _ := mgen; exact MeasurableSet.univ)]
    exact measure_lt_top P Set.univ
  have hsf : @SigmaFinite Ω mgen P_gen := @IsFiniteMeasure.toSigmaFinite Ω mgen P_gen hfin_gen
  have hcg_inst : @MeasurableSpace.CountablyGenerated Ω mgen := ⟨⟨𝒞', h𝒞'c, rfl⟩⟩
  have hsep : @MeasureTheory.IsSeparable Ω mgen P_gen :=
    @MeasureTheory.isSeparable_of_sigmaFinite Ω mgen P_gen hcg_inst hsf
  obtain ⟨𝒜, h𝒜c, h𝒜d⟩ := @MeasureTheory.exists_countable_measureDense Ω mgen P_gen hsep
  refine ⟨h𝒢, 𝒜, h𝒜c,
    fun B hB ↦ hgen_le B (@Measure.MeasureDense.measurable Ω mgen P_gen 𝒜 h𝒜d B hB),
    fun A hA ε hε ↦ ?_⟩
  obtain ⟨B', hB'm, hB'null⟩ := happrox A hA
  have hPgen : P_gen B' ≠ ∞ := @measure_ne_top Ω mgen P_gen hfin_gen B'
  let δ : ℝ := if ε = ∞ then 1 else ε.toReal
  have hδpos : 0 < δ := by
    dsimp [δ]; split_ifs with htop
    · exact zero_lt_one
    · exact ENNReal.toReal_pos hε.ne' htop
  have hδle : ENNReal.ofReal δ ≤ ε := by
    dsimp [δ]; split_ifs with htop
    · simp [htop]
    · simp [ENNReal.ofReal_toReal htop]
  obtain ⟨B, hB𝒜, hBlt⟩ := h𝒜d.approx B' hB'm hPgen δ hδpos
  refine ⟨B, hB𝒜, ?_⟩
  have hBm : MeasurableSet[mgen] B := @Measure.MeasureDense.measurable Ω mgen P_gen 𝒜 h𝒜d B hB𝒜
  have hsub : symmDiff A B ⊆ symmDiff A B' ∪ symmDiff B' B := fun x hx ↦ by
    rcases hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
    · by_cases hxB' : x ∈ B'
      · exact Or.inr (Or.inl ⟨hxB', hxB⟩)
      · exact Or.inl (Or.inl ⟨hxA, hxB'⟩)
    · by_cases hxB' : x ∈ B'
      · exact Or.inl (Or.inr ⟨hxB', hxA⟩)
      · exact Or.inr (Or.inr ⟨hxB, hxB'⟩)
  have htrim_eq : P_gen (symmDiff B' B) = P (symmDiff B' B) :=
    @trim_measurableSet_eq Ω mgen m₀ P (symmDiff B' B) hgen_m0 (by
      let _ := mgen; exact MeasurableSet.symmDiff hB'm hBm)
  calc P (symmDiff A B)
      ≤ P (symmDiff A B' ∪ symmDiff B' B) := measure_mono hsub
    _ ≤ P (symmDiff A B') + P (symmDiff B' B) := measure_union_le _ _
    _ = 0 + P_gen (symmDiff B' B) := by rw [hB'null, htrim_eq]
    _ = P_gen (symmDiff B' B) := zero_add _
    _ < ENNReal.ofReal δ := hBlt
    _ ≤ ε := hδle

/-- If `(Ω, 𝒢)` is countably generated and `𝒢 ≤ m₀`, then `SeparableSigmaAlgebra P 𝒢` holds for any
finite measure `P`. -/
theorem separableSigmaAlgebra_of_isCountablyGenerated {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (𝒢 : MeasurableSpace Ω) (h𝒢 : 𝒢 ≤ m₀)
    [hcg : @MeasurableSpace.CountablyGenerated Ω 𝒢] :
    SeparableSigmaAlgebra P 𝒢 := by
  let S : Set (Set Ω) := @MeasurableSpace.countableGeneratingSet Ω 𝒢 hcg
  have hSc : S.Countable := @MeasurableSpace.countable_countableGeneratingSet Ω 𝒢 hcg
  have hgen : MeasurableSpace.generateFrom S = 𝒢 :=
    @MeasurableSpace.generateFrom_countableGeneratingSet Ω 𝒢 hcg
  refine separableSigmaAlgebra_of_countablyGenerated h𝒢
    ⟨S, hSc,
      fun B hB ↦ hgen ▸ MeasurableSpace.measurableSet_generateFrom hB,
      fun A hA ↦ ⟨A, hgen.symm ▸ hA, by simp⟩⟩

/-- In a `SeparableSigmaAlgebra`, the `L²` space `Lp ℝ 2 (P.trim hm)` is separable. -/
theorem separableSpace_lp_trim_of_separableSigmaAlgebra {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : MeasurableSpace Ω} (hsep : SeparableSigmaAlgebra P 𝒢) :
    @TopologicalSpace.SeparableSpace (↥(@Lp Ω ℝ 𝒢 _ 2 (P.trim hsep.1))) inferInstance := by
  let _ := 𝒢
  have _ : MeasureTheory.IsSeparable (P.trim hsep.1) := hsep.isSeparable_trim
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : SecondCountableTopology (↥(Lp ℝ 2 (P.trim hsep.1))) :=
    MeasureTheory.Lp.SecondCountableTopology
  exact TopologicalSpace.SecondCountableTopology.to_separableSpace

/-- Equivalently, any `lpMeas ℝ ℝ 𝒢 2 P` subspace over a `SeparableSigmaAlgebra P 𝒢` is
separable. -/
theorem SeparableSigmaAlgebra.separableSpace_lpMeas {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {𝒢 : MeasurableSpace Ω} (hsep : SeparableSigmaAlgebra P 𝒢) :
    SeparableSpace ↥(@MeasureTheory.lpMeas Ω ℝ ℝ _ _ _ 𝒢 m₀ 2 P) := by
  have _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have _ : @TopologicalSpace.SeparableSpace
      (↥(@Lp Ω ℝ 𝒢 _ 2 (P.trim hsep.1))) inferInstance :=
    separableSpace_lp_trim_of_separableSigmaAlgebra hsep
  let e := @lpMeasToLpTrimLie Ω ℝ ℝ 2 _ _ _ 𝒢 m₀ P _ hsep.1
  exact e.symm.surjective.denseRange.separableSpace e.symm.continuous

end SeparableSigmaAlgebra

/-! ### Continuous-time Progressive L² Space -/

section ContinuousTime

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Product measure on `Icc (0 : ℝ) T × Ω` induced by Lebesgue measure on `[0, T]` and `P`. -/
def progTimeMeasure (T : ℝ) (P : Measure Ω) : Measure (Icc (0 : ℝ) T × Ω) :=
  ((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val).prod P

theorem progTimeMeasure_def (T : ℝ) (P : Measure Ω) :
    progTimeMeasure T P = ((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val).prod P :=
  rfl

/-- Product measure `progTimeMeasure T P` is finite whenever `P` is finite. -/
instance instIsFiniteMeasureProgTimeMeasure (T : ℝ) (P : Measure Ω) [IsFiniteMeasure P] :
    IsFiniteMeasure (progTimeMeasure T P) := by
  rw [progTimeMeasure_def]; infer_instance

/-- On a compact horizon `Icc (0 : ℝ) T`, the progressive `σ`-algebra `F.progressive` is contained
in the ambient product `σ`-algebra on `Icc (0 : ℝ) T × Ω`. -/
theorem progressive_le_prod_Icc {T : ℝ} (F : Filtration (Icc (0 : ℝ) T) m₀) :
    F.progressive ≤ (inferInstance : MeasurableSpace (Icc (0 : ℝ) T × Ω)) := by
  by_cases h0T : 0 ≤ T
  · intro s hs
    rw [Filtration.measurableSet_progressive_iff] at hs
    let tT : Icc (0 : ℝ) T := ⟨T, h0T, le_rfl⟩
    let f : Iic tT × Ω → Icc (0 : ℝ) T × Ω := fun p ↦ (p.1.1, p.2)
    let g : Icc (0 : ℝ) T × Ω → Iic tT × Ω := fun p ↦ (⟨p.1, p.1.2.2⟩, p.2)
    have hg_meas : Measurable g := (measurable_fst.subtype_mk).prodMk measurable_snd
    have hm1 : MeasurableSet[Subtype.instMeasurableSpace.prod m₀] (f ⁻¹' s) :=
      (MeasurableSpace.prod_mono le_rfl (F.le tT)) _ (hs tT)
    have hpre : g ⁻¹' (f ⁻¹' s) = s := by ext ⟨t, ω⟩; rfl
    rw [← hpre]
    exact hg_meas hm1
  · intro s _
    have hempty : IsEmpty (Icc (0 : ℝ) T × Ω) := ⟨fun ⟨t, _⟩ ↦ h0T (t.2.1.trans t.2.2)⟩
    have hs0 : s = ∅ := Set.eq_empty_of_isEmpty s
    rw [hs0]; exact MeasurableSet.empty

/-- Hilbert space $\mathcal{A}(T, \mathbb{F}, \mathbb{P})$ of square-integrable
$\mathbb{F}$-progressively measurable processes on $[0, T] \times \Omega$. -/
abbrev IntervalProgressiveL2 {T : ℝ} (F : Filtration (Icc (0 : ℝ) T) m₀) (P : Measure Ω) :
    Type _ :=
  ↥(MeasureTheory.lpMeas ℝ ℝ F.progressive 2 (progTimeMeasure T P))

/-- Completeness of `IntervalProgressiveL2 F P` as a Hilbert space. -/
instance instCompleteSpaceIntervalProgressiveL2 {T : ℝ} (F : Filtration (Icc (0 : ℝ) T) m₀)
    (P : Measure Ω) : CompleteSpace (IntervalProgressiveL2 F P) := by
  let _ : Fact (F.progressive ≤ (inferInstance : MeasurableSpace (Icc (0 : ℝ) T × Ω))) :=
    ⟨progressive_le_prod_Icc F⟩
  exact inferInstance

/-- Inner product formula in `IntervalProgressiveL2 F P`: the integral of the pointwise product
with respect to `progTimeMeasure T P`. -/
theorem IntervalProgressiveL2.inner_eq_integral {T : ℝ} {F : Filtration (Icc (0 : ℝ) T) m₀}
    {P : Measure Ω} (a₁ a₂ : IntervalProgressiveL2 F P) :
    ⟪a₁, a₂⟫_ℝ = ∫ p, (a₁.1 p) * (a₂.1 p) ∂(progTimeMeasure T P) := by
  change ⟪a₁.1, a₂.1⟫_ℝ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp [mul_comm]

/-- Squared-norm identity in `IntervalProgressiveL2 F P`. -/
theorem IntervalProgressiveL2.norm_sq_eq_integral {T : ℝ} {F : Filtration (Icc (0 : ℝ) T) m₀}
    {P : Measure Ω} (a : IntervalProgressiveL2 F P) :
    ‖a‖ ^ 2 = ∫ p, (a.1 p) ^ 2 ∂(progTimeMeasure T P) := by
  rw [← real_inner_self_eq_norm_sq, IntervalProgressiveL2.inner_eq_integral]
  refine integral_congr_ae (ae_of_all _ fun p ↦ (sq _).symm)

/-- Iterated expectation–time-integral formula for the inner product in `IntervalProgressiveL2 F P`.
-/
theorem IntervalProgressiveL2.inner_eq_expectation_integral {T : ℝ}
    {F : Filtration (Icc (0 : ℝ) T) m₀} {P : Measure Ω} [IsFiniteMeasure P]
    (a₁ a₂ : IntervalProgressiveL2 F P) :
    ⟪a₁, a₂⟫_ℝ =
      ∫ ω, (∫ t in Icc (0 : ℝ) T,
        if h : t ∈ Icc (0 : ℝ) T then (a₁.1 (⟨t, h⟩, ω)) * (a₂.1 (⟨t, h⟩, ω)) else 0) ∂P := by
  rw [IntervalProgressiveL2.inner_eq_integral]
  have hmem1 : MemLp (a₁.1 : Icc (0 : ℝ) T × Ω → ℝ) 2 (progTimeMeasure T P) := Lp.memLp a₁.1
  have hmem2 : MemLp (a₂.1 : Icc (0 : ℝ) T × Ω → ℝ) 2 (progTimeMeasure T P) := Lp.memLp a₂.1
  have hint : Integrable (fun p : Icc (0 : ℝ) T × Ω ↦ a₁.1 p * a₂.1 p) (progTimeMeasure T P) :=
    hmem1.integrable_mul hmem2
  have hprod := @integral_prod_symm (Icc (0 : ℝ) T) Ω ℝ _ _
    ((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val) P _ _ _ _
    (fun p : Icc (0 : ℝ) T × Ω ↦ a₁.1 p * a₂.1 p) hint
  refine hprod.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  have hsub := integral_subtype_comap (μ := Measure.restrict volume (Icc (0 : ℝ) T))
    (s := Icc (0 : ℝ) T) measurableSet_Icc (fun t : ℝ ↦
      if h : t ∈ Icc (0 : ℝ) T then a₁.1 (⟨t, h⟩, ω) * a₂.1 (⟨t, h⟩, ω) else 0)
  rw [Measure.restrict_restrict measurableSet_Icc, Set.inter_self] at hsub
  refine Eq.trans ?_ hsub
  dsimp only
  congr 1
  funext t
  simp

/-- Interval-integral expectation formula for `⟪a₁, a₂⟫_ℝ` when `0 ≤ T`. -/
theorem IntervalProgressiveL2.inner_eq_expectation_intervalIntegral {T : ℝ} (hT : 0 ≤ T)
    {F : Filtration (Icc (0 : ℝ) T) m₀} {P : Measure Ω} [IsFiniteMeasure P]
    (a₁ a₂ : IntervalProgressiveL2 F P) :
    ⟪a₁, a₂⟫_ℝ =
      ∫ ω, (∫ t in (0 : ℝ)..T,
        if h : t ∈ Icc (0 : ℝ) T then (a₁.1 (⟨t, h⟩, ω)) * (a₂.1 (⟨t, h⟩, ω)) else 0) ∂P := by
  rw [IntervalProgressiveL2.inner_eq_expectation_integral a₁ a₂]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  have hind := intervalIntegral.integral_of_le (μ := volume)
    (f := fun t ↦ if h : t ∈ Icc (0 : ℝ) T then a₁.1 (⟨t, h⟩, ω) * a₂.1 (⟨t, h⟩, ω) else 0) hT
  exact (setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume) (a := 0) (b := T))).symm.trans hind.symm

/-- Left-continuity of a filtration on `Icc (0 : ℝ) T`: for every `t > 0`, `ℱ_t = ⨆ s < t, ℱ_s`. -/
def IsLeftContinuousFiltration {T : ℝ} (F : Filtration (Icc (0 : ℝ) T) m₀) : Prop :=
  ∀ t : Icc (0 : ℝ) T, (0 : ℝ) < t.1 → F t = ⨆ s : {s : Icc (0 : ℝ) T // s < t}, F s.1

theorem isLeftContinuousFiltration_def {T : ℝ} (F : Filtration (Icc (0 : ℝ) T) m₀) :
    IsLeftContinuousFiltration F =
      ∀ t : Icc (0 : ℝ) T, (0 : ℝ) < t.1 → F t = ⨆ s : {s : Icc (0 : ℝ) T // s < t}, F s.1 := rfl

@[simp, grind =]
theorem isLeftContinuousFiltration_iff {T : ℝ} {F : Filtration (Icc (0 : ℝ) T) m₀} :
    IsLeftContinuousFiltration F ↔
      ∀ t : Icc (0 : ℝ) T, (0 : ℝ) < t.1 → F t = ⨆ s : {s : Icc (0 : ℝ) T // s < t}, F s.1 :=
  Iff.rfl

private lemma intervalProgressiveL2_subsingleton_of_nonpos {T : ℝ} (hT : T ≤ 0)
    (F : Filtration (Icc (0 : ℝ) T) m₀) (P : Measure Ω) :
    Subsingleton (IntervalProgressiveL2 F P) := by
  let μT := (Measure.restrict volume (Icc (0 : ℝ) T)).comap (Subtype.val : Icc (0 : ℝ) T → ℝ)
  have h0 : μT = 0 := by
    ext s hs
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ h ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr h)
      _ hs]
    have hsub : Subtype.val '' s ⊆ Icc (0 : ℝ) T := fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
    have hvol : volume (Icc (0 : ℝ) T) = 0 := by
      have : Icc (0 : ℝ) T ⊆ ({0} : Set ℝ) := fun x hx ↦ by
        simp [show x = 0 by linarith [hx.1, hx.2]]
      exact measure_mono_null this (by simp)
    simpa using measure_mono_null hsub hvol
  have hprod : progTimeMeasure T P = 0 := by
    rw [progTimeMeasure_def]; change μT.prod P = 0; simp [h0]
  refine ⟨fun x y ↦ Subtype.ext (Lp.ext ?_)⟩
  have h_ae : ∀ᵐ p ∂(progTimeMeasure T P), x.1 p = y.1 p := by
    rw [ae_iff]
    have hlt : ∀ s : Set (Icc (0 : ℝ) T × Ω), progTimeMeasure T P s = 0 := fun s ↦ by
      rw [hprod]; rfl
    exact hlt _
  exact h_ae

@[instance_reducible]
private def iccOrderBot {T : ℝ} (hT : 0 ≤ T) : OrderBot (Icc (0 : ℝ) T) where
  bot := ⟨0, le_rfl, hT⟩
  bot_le x := x.2.1

private lemma comapIcc_singleton_zero {T : ℝ} (t₀ : Icc (0 : ℝ) T) :
    ((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val) {t₀} = 0 := by
  rw [Measure.comap_apply _ Subtype.val_injective
    (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
    _ (measurableSet_singleton _)]
  simp

private lemma borel_icc_eq_generateFrom_Ioi (T : ℝ) :
    (inferInstance : MeasurableSpace (Icc (0 : ℝ) T)) =
      MeasurableSpace.generateFrom
        ({Set.univ} ∪ range (Ioi : Icc (0 : ℝ) T → Set (Icc (0 : ℝ) T))) := by
  rw [BorelSpace.measurable_eq (α := Icc (0 : ℝ) T), borel_eq_generateFrom_Ioi (Icc (0 : ℝ) T)]
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_mono subset_union_right
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ (rfl | ⟨r, rfl⟩)
    · exact MeasurableSet.univ
    · exact MeasurableSpace.measurableSet_generateFrom ⟨r, rfl⟩

private lemma isPiSystem_icc_Ioi (T : ℝ) :
    IsPiSystem ({Set.univ} ∪ range (Ioi : Icc (0 : ℝ) T → Set (Icc (0 : ℝ) T))) := by
  rintro u (rfl | ⟨r₁, rfl⟩) v (rfl | ⟨r₂, rfl⟩) _
  · exact Or.inl (univ_inter univ)
  · exact Or.inr ⟨r₂, (univ_inter _).symm⟩
  · exact Or.inr ⟨r₁, (inter_univ _).symm⟩
  · refine Or.inr ⟨max r₁ r₂, ?_⟩
    ext x; simp [max_lt_iff]

private lemma slice_stronglyMeasurable_of_progressive {T : ℝ} (F : Filtration (Icc (0 : ℝ) T) m₀)
    {f : Icc (0 : ℝ) T × Ω → ℝ} (hf : StronglyMeasurable[F.progressive] f)
    (t : Icc (0 : ℝ) T) :
    StronglyMeasurable[F t] (fun ω ↦ f (t, ω)) := by
  have hm : Measurable[F.progressive] f := hf.measurable
  have h1 : Measurable[Subtype.instMeasurableSpace.prod (F t)]
      (fun p : Iic t × Ω ↦ f (p.1.1, p.2)) :=
    hm.comp (F.measurable_inclusion_progressive t)
  let t0 : Iic t := ⟨t, mem_Iic.mpr le_rfl⟩
  have h2 : Measurable[F t] (fun _ : Ω ↦ t0) :=
    @measurable_const (Iic t) Ω Subtype.instMeasurableSpace (F t) t0
  have h3 : Measurable[F t, Subtype.instMeasurableSpace.prod (F t)]
      (fun ω : Ω ↦ (t0, ω)) :=
    h2.prodMk (@measurable_id Ω (F t))
  exact (h1.comp h3).stronglyMeasurable

private lemma slice_stronglyMeasurable_of_predictable {T : ℝ} (hT : 0 < T)
    (F : Filtration (Icc (0 : ℝ) T) m₀) {f : Icc (0 : ℝ) T × Ω → ℝ}
    (hf : let _ := iccOrderBot hT.le; StronglyMeasurable[F.predictable] f)
    (t : Icc (0 : ℝ) T) (ht : 0 < t.1) :
    StronglyMeasurable[⨆ s : {s : Icc (0 : ℝ) T // s < t}, F s.1] (fun ω ↦ f (t, ω)) := by
  let _ : OrderBot (Icc (0 : ℝ) T) := iccOrderBot hT.le
  let mt : MeasurableSpace Ω := ⨆ s : {s : Icc (0 : ℝ) T // s < t}, F s.1
  have hm : Measurable[F.predictable] f := hf.measurable
  suffices hincl : Measurable[mt, F.predictable] (fun ω : Ω ↦ (t, ω)) from
    (hm.comp hincl).stronglyMeasurable
  rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ (⟨A, _, rfl⟩ | ⟨s, A, hA, rfl⟩)
  · rw [MeasurableSpace.map_def]
    have hempty : (fun ω : Ω ↦ (t, ω)) ⁻¹' ({⊥} ×ˢ A) = ∅ := by
      ext ω; simp [show t ≠ ⊥ from fun h ↦ ht.ne' (congrArg Subtype.val h)]
    rw [hempty]; exact @MeasurableSet.empty Ω mt
  · rw [MeasurableSpace.map_def]
    by_cases hst : s < t
    · have hpre : (fun ω : Ω ↦ (t, ω)) ⁻¹' (Ioi s ×ˢ A) = A := by ext ω; simp [hst]
      rw [hpre]
      exact (le_iSup (fun r : {r : Icc (0 : ℝ) T // r < t} ↦ F r.1) ⟨s, hst⟩) A hA
    · have hpre : (fun ω : Ω ↦ (t, ω)) ⁻¹' (Ioi s ×ˢ A) = ∅ := by ext ω; simp [hst]
      rw [hpre]; exact @MeasurableSet.empty Ω mt

private lemma rect_fubini_zero {T : ℝ} (P : Measure Ω) [IsFiniteMeasure P]
    {f g : Icc (0 : ℝ) T × Ω → ℝ}
    (hf_int : Integrable f (progTimeMeasure T P))
    (hg_int : Integrable g (progTimeMeasure T P))
    {u : Icc (0 : ℝ) T} {A : Set Ω} (hAm0 : MeasurableSet A)
    (heq : ∫ p in Ioi u ×ˢ A, g p ∂(progTimeMeasure T P) =
      ∫ p in Ioi u ×ˢ A, f p ∂(progTimeMeasure T P)) :
    ∫ t in Ioi u, (∫ ω in A, (f (t, ω) - g (t, ω)) ∂P)
      ∂((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val) = 0 := by
  have hrect_prod : MeasurableSet (Ioi u ×ˢ A) := measurableSet_Ioi.prod hAm0
  have hsub_zero : ∫ p in Ioi u ×ˢ A, (f - g) p ∂(progTimeMeasure T P) = 0 := by
    change ∫ p in Ioi u ×ˢ A, (f p - g p) ∂(progTimeMeasure T P) = 0
    rw [integral_sub hf_int.integrableOn hg_int.integrableOn, heq, sub_self]
  have hind_int : Integrable ((Ioi u ×ˢ A).indicator (f - g)) (progTimeMeasure T P) :=
    (hf_int.sub hg_int).indicator hrect_prod
  have hfub := @integral_prod (Icc (0 : ℝ) T) Ω ℝ _ _
    ((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val) P _ _ _ _
    ((Ioi u ×ˢ A).indicator (f - g)) hind_int
  change ∫ p, (Ioi u ×ˢ A).indicator (f - g) p ∂(progTimeMeasure T P) = _ at hfub
  rw [integral_indicator hrect_prod, hsub_zero] at hfub
  rw [← integral_indicator measurableSet_Ioi]
  refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans hfub.symm
  by_cases htu : t ∈ Ioi u
  · rw [indicator_of_mem htu, ← integral_indicator hAm0]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases hωA : ω ∈ A <;> simp [htu, hωA]
  · rw [indicator_of_notMem htu]
    have hzero : ∀ ω, (Ioi u ×ˢ A).indicator (f - g) (t, ω) = 0 := fun ω ↦ by simp [htu]
    simp [hzero]

private lemma slice_ae_eq_zero_for_fixed {T : ℝ} (hT : 0 < T)
    (F : Filtration (Icc (0 : ℝ) T) m₀) (P : Measure Ω) [IsFiniteMeasure P]
    (hpred_le_prod : let _ := iccOrderBot hT.le
      F.predictable ≤ (inferInstance : MeasurableSpace (Icc (0 : ℝ) T × Ω)))
    {f : Icc (0 : ℝ) T × Ω → ℝ} (hf_int : Integrable f (progTimeMeasure T P))
    (s : Icc (0 : ℝ) T) (A : Set Ω) (hA : MeasurableSet[F s] A) :
    let _ := iccOrderBot hT.le
    ∀ᵐ t ∂((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val), s < t →
      ∫ ω in A, (f (t, ω) - ((progTimeMeasure T P)[f | F.predictable]) (t, ω)) ∂P = 0 := by
  let _ : OrderBot (Icc (0 : ℝ) T) := iccOrderBot hT.le
  let μT : Measure (Icc (0 : ℝ) T) :=
    (Measure.restrict volume (Icc (0 : ℝ) T)).comap (Subtype.val : Icc (0 : ℝ) T → ℝ)
  let μ := progTimeMeasure T P
  let g := μ[f | F.predictable]
  have hg_int : Integrable g μ := integrable_condExp
  let φ : Icc (0 : ℝ) T → ℝ := fun t ↦
    if s < t then ∫ ω in A, (f (t, ω) - g (t, ω)) ∂P else 0
  have hAm0 : MeasurableSet A := F.le s A hA
  have hφ_int_on : ∀ r : Icc (0 : ℝ) T, ∫ t in Ioi r, φ t ∂μT = 0 := by
    intro r
    let u := max s r
    have hpre_eq : ∀ t ∈ Ioi r,
        φ t = (Ioi u).indicator (fun τ ↦ ∫ ω in A, (f (τ, ω) - g (τ, ω)) ∂P) t := by
      intro t ht
      by_cases hst : s < t
      · have hut : u < t := max_lt hst ht
        simp [φ, hst, hut]
      · have hut : ¬ u < t := fun h ↦ hst (lt_of_le_of_lt (le_max_left _ _) h)
        simp [φ, hst, hut]
    rw [setIntegral_congr_fun measurableSet_Ioi hpre_eq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (le_max_right s r))]
    have hAu : MeasurableSet[F u] A := F.mono (le_max_left s r) A hA
    exact rect_fubini_zero P hf_int hg_int hAm0
      (setIntegral_condExp hpred_le_prod hf_int (measurableSet_predictable_Ioi_prod hAu))
  have hφ_univ : ∫ t in Set.univ, φ t ∂μT = 0 := by
    have hpre_eq : ∀ t : Icc (0 : ℝ) T,
        φ t = (Ioi s).indicator (fun τ ↦ ∫ ω in A, (f (τ, ω) - g (τ, ω)) ∂P) t := by
      intro t; by_cases hst : s < t <;> simp [φ, hst]
    rw [setIntegral_univ, integral_congr_ae (ae_of_all _ hpre_eq),
      integral_indicator measurableSet_Ioi]
    exact rect_fubini_zero P hf_int hg_int hAm0
      (setIntegral_condExp hpred_le_prod hf_int (measurableSet_predictable_Ioi_prod hA))
  have hφ_int : Integrable φ μT := by
    have hind_int : Integrable ((Ioi s ×ˢ A).indicator (f - g)) μ :=
      (hf_int.sub hg_int).indicator (measurableSet_Ioi.prod hAm0)
    have hind_int' : Integrable ((Ioi s ×ˢ A).indicator (f - g)) (μT.prod P) := hind_int
    have hi := hind_int'.integral_prod_left
    refine hi.congr (ae_of_all _ fun t ↦ ?_)
    by_cases hts : s < t
    · simp only [φ, ite_eq_left_iff.mpr fun h ↦ absurd hts h]
      rw [← integral_indicator hAm0]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have htu : t ∈ Ioi s := hts
      by_cases hωA : ω ∈ A <;> simp [htu, hωA]
    · simp only [φ, ite_eq_right_iff.mpr fun h ↦ absurd h hts]
      have htu : t ∉ Ioi s := hts
      have hzero : ∀ ω, (Ioi s ×ˢ A).indicator (f - g) (t, ω) = 0 := fun ω ↦ by simp [htu]
      simp [hzero]
  have hφ_zero : φ =ᵐ[μT] 0 := by
    refine TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
      (borel_icc_eq_generateFrom_Ioi T) (isPiSystem_icc_Ioi T)
      (fun _ : ℕ ↦ Set.univ) (fun _ ↦ Or.inl rfl) (iUnion_const Set.univ)
      (fun _ ↦ hφ_int.integrableOn) ?_
    rintro _ (rfl | ⟨r, rfl⟩)
    · exact hφ_univ
    · exact hφ_int_on r
  filter_upwards [hφ_zero] with t ht hst
  simpa [φ, hst] using ht

private lemma setIntegral_zero_of_symmDiff_approx {P : Measure Ω} [IsFiniteMeasure P]
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m₀)
    {𝒞 : Set (Set Ω)} (h𝒞m : ∀ B ∈ 𝒞, MeasurableSet[𝒢] B)
    (happrox : ∀ A : Set Ω, MeasurableSet[𝒢] A → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B ∈ 𝒞, P (symmDiff A B) < ε)
    {h : Ω → ℝ} (hh_bdd : ∀ᵐ ω ∂P, |h ω| ≤ 1) (hh_int : Integrable h P)
    (hB0 : ∀ B ∈ 𝒞, ∫ ω in B, h ω ∂P = 0)
    (A : Set Ω) (hA : MeasurableSet[𝒢] A) :
    ∫ ω in A, h ω ∂P = 0 := by
  by_contra hne
  have hpos : 0 < |∫ ω in A, h ω ∂P| := abs_pos.mpr hne
  let ε : ℝ≥0∞ := ENNReal.ofReal (|∫ ω in A, h ω ∂P| / 2)
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (half_pos hpos)
  obtain ⟨B, hB𝒞, hBlt⟩ := happrox A hA ε hε
  have hAm0 : MeasurableSet[m₀] A := h𝒢 A hA
  have hBm0 : MeasurableSet[m₀] B := h𝒢 B (h𝒞m B hB𝒞)
  have hdiff_eq : ∫ ω in A, h ω ∂P =
      ∫ ω, (A.indicator h ω - B.indicator h ω) ∂P := by
    rw [integral_sub (hh_int.indicator hAm0) (hh_int.indicator hBm0),
      integral_indicator hAm0, integral_indicator hBm0, hB0 B hB𝒞, sub_zero]
  have hp_le : ∀ᵐ ω ∂P,
      |A.indicator h ω - B.indicator h ω| ≤
        (symmDiff A B).indicator (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hh_bdd] with ω hω
    by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B
    · have hnsd : ω ∉ symmDiff A B := by simp [symmDiff, hωA, hωB]
      simp [hωA, hωB, hnsd]
    · have hsd : ω ∈ symmDiff A B := Or.inl ⟨hωA, hωB⟩
      simpa [hωA, hωB, hsd] using hω
    · have hsd : ω ∈ symmDiff A B := Or.inr ⟨hωB, hωA⟩
      simpa [hωA, hωB, hsd] using hω
    · have hnsd : ω ∉ symmDiff A B := by simp [symmDiff, hωA, hωB]
      simp [hωA, hωB, hnsd]
  have habs_le : |∫ ω in A, h ω ∂P| ≤ (P (symmDiff A B)).toReal := by
    rw [hdiff_eq, ← Real.norm_eq_abs]
    calc ‖∫ ω, (A.indicator h ω - B.indicator h ω) ∂P‖
        ≤ ∫ ω, ‖A.indicator h ω - B.indicator h ω‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (symmDiff A B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
          refine integral_mono_ae ((hh_int.indicator hAm0).sub (hh_int.indicator hBm0)).norm
            ((integrable_const (1 : ℝ)).indicator (hAm0.symmDiff hBm0)) ?_
          filter_upwards [hp_le] with ω hω
          simpa only [Real.norm_eq_abs] using hω
      _ = (P (symmDiff A B)).toReal := by
          rw [integral_indicator (hAm0.symmDiff hBm0), setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
  have htoReal_lt : (P (symmDiff A B)).toReal < |∫ ω in A, h ω ∂P| / 2 :=
    ENNReal.toReal_lt_of_lt_ofReal hBlt
  linarith

private lemma ae_eq_zero_of_forall_setIntegral_sub_sigma {P : Measure Ω}
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m₀)
    {h : Ω → ℝ} (hh_meas : StronglyMeasurable[𝒢] h) (hh_int : Integrable h P)
    (hzero : ∀ A : Set Ω, MeasurableSet[𝒢] A → ∫ ω in A, h ω ∂P = 0) :
    h =ᵐ[P] 0 := by
  have hpos_set : MeasurableSet[𝒢] {ω | 0 < h ω} :=
    hh_meas.measurable measurableSet_Ioi
  have hneg_set : MeasurableSet[𝒢] {ω | h ω < 0} :=
    hh_meas.measurable measurableSet_Iio
  have hpos_m0 : MeasurableSet[m₀] {ω | 0 < h ω} := h𝒢 _ hpos_set
  have hneg_m0 : MeasurableSet[m₀] {ω | h ω < 0} := h𝒢 _ hneg_set
  have hp0 : ∫ ω in {ω | 0 < h ω}, h ω ∂P = 0 := hzero _ hpos_set
  have hn0 : ∫ ω in {ω | h ω < 0}, (-h ω) ∂P = 0 := by
    rw [integral_neg, hzero _ hneg_set, neg_zero]
  have hp_ae : ∀ᵐ ω ∂(P.restrict {ω | 0 < h ω}), h ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hpos_m0).mono fun _ hω ↦ le_of_lt hω)
      hh_int.integrableOn).mp hp0
  have hn_ae : ∀ᵐ ω ∂(P.restrict {ω | h ω < 0}), -h ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem hneg_m0).mono fun _ hω ↦ neg_nonneg.mpr (le_of_lt hω))
      hh_int.neg.integrableOn).mp hn0
  rw [ae_restrict_iff' hpos_m0] at hp_ae
  rw [ae_restrict_iff' hneg_m0] at hn_ae
  filter_upwards [hp_ae, hn_ae] with ω h1 h2
  rcases lt_trichotomy (h ω) 0 with hlt | heq | hgt
  · exact neg_eq_zero.mp (h2 hlt)
  · exact heq
  · exact h1 hgt

private lemma exists_generateFrom_symmDiff_null {P : Measure Ω}
    {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ m₀)
    {𝒞 : Set (Set Ω)} (h𝒞m : ∀ B ∈ 𝒞, MeasurableSet[𝒢] B)
    (happrox : ∀ A : Set Ω, MeasurableSet[𝒢] A → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ B ∈ 𝒞, P (symmDiff A B) < ε)
    (A : Set Ω) (hA : MeasurableSet[𝒢] A) :
    ∃ A' : Set Ω, MeasurableSet[MeasurableSpace.generateFrom 𝒞] A' ∧ P (symmDiff A A') = 0 := by
  let _ := h𝒢
  let _ := h𝒞m
  have hex : ∀ m : ℕ, ∃ B ∈ 𝒞, P (symmDiff A B) < ((1 / 2 : ℝ≥0∞) ^ m) := fun m ↦
    happrox A hA ((1 / 2 : ℝ≥0∞) ^ m) (ENNReal.pow_pos (by simp) m)
  choose B hB𝒞 hBlt using hex
  let A' : Set Ω := ⋂ N : ℕ, ⋃ m ≥ N, B m
  have hA'_gen : MeasurableSet[MeasurableSpace.generateFrom 𝒞] A' := by
    let _ := MeasurableSpace.generateFrom 𝒞
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSpace.measurableSet_generateFrom (hB𝒞 m)
  refine ⟨A', hA'_gen, ?_⟩
  have htsum : (∑' m : ℕ, P (symmDiff A (B m))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun m ↦ (hBlt m).le)
    rw [ENNReal.tsum_geometric]
    norm_num
  have hbc : P (limsup (fun m ↦ symmDiff A (B m)) atTop) = 0 :=
    measure_limsup_atTop_eq_zero htsum
  refine measure_mono_null (fun ω hω ↦ ?_) hbc
  rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  intro N
  rcases hω with ⟨hωA, hωnA'⟩ | ⟨hωA', hωnA⟩
  · simp only [A', mem_iInter, mem_iUnion, not_forall, not_exists] at hωnA'
    obtain ⟨M, hM⟩ := hωnA'
    exact ⟨max N M, le_max_left N M, Or.inl ⟨hωA, hM (max N M) (le_max_right N M)⟩⟩
  · simp only [A', mem_iInter, mem_iUnion] at hωA'
    obtain ⟨m, hmN, hωBm⟩ := hωA' N
    exact ⟨m, hmN, Or.inr ⟨hωBm, hωnA⟩⟩

private lemma prog_set_exists_pred_ae_eq {T : ℝ} (hT : 0 < T)
    (F : Filtration (Icc (0 : ℝ) T) m₀) (P : Measure Ω) [IsFiniteMeasure P]
    (hleft : IsLeftContinuousFiltration F)
    (hsep : ∀ t : Icc (0 : ℝ) T, SeparableSigmaAlgebra P (F t))
    (S : Set (Icc (0 : ℝ) T × Ω)) (hS : MeasurableSet[F.progressive] S) :
    let _ := iccOrderBot hT.le
    ∃ E : Set (Icc (0 : ℝ) T × Ω), MeasurableSet[F.predictable] E ∧
      progTimeMeasure T P (symmDiff S E) = 0 := by
  let _ : OrderBot (Icc (0 : ℝ) T) := iccOrderBot hT.le
  let μT : Measure (Icc (0 : ℝ) T) :=
    (Measure.restrict volume (Icc (0 : ℝ) T)).comap (Subtype.val : Icc (0 : ℝ) T → ℝ)
  let μ := progTimeMeasure T P
  have hpred_le_prod : F.predictable ≤ (inferInstance : MeasurableSpace (Icc (0 : ℝ) T × Ω)) :=
    F.predictable_le_prod
  have hSm0 : MeasurableSet S := progressive_le_prod_Icc F S hS
  let f : Icc (0 : ℝ) T × Ω → ℝ := S.indicator (fun _ ↦ (1 : ℝ))
  have hf_prog : StronglyMeasurable[F.progressive] f :=
    (@stronglyMeasurable_const _ _ F.progressive _ (1 : ℝ)).indicator hS
  have hf_int : Integrable f μ := (integrable_const (1 : ℝ)).indicator hSm0
  let g : Icc (0 : ℝ) T × Ω → ℝ := μ[f | F.predictable]
  have hg_pred : StronglyMeasurable[F.predictable] g := stronglyMeasurable_condExp
  have hg_int : Integrable g μ := integrable_condExp
  have hf_nonneg : 0 ≤ᵐ[μ] f := ae_of_all _ fun p ↦ by by_cases hp : p ∈ S <;> simp [f, hp]
  have hf_le_one : f ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) :=
    ae_of_all _ fun p ↦ by by_cases hp : p ∈ S <;> simp [f, hp]
  have hg_nonneg : 0 ≤ᵐ[μ] g := condExp_nonneg hf_nonneg
  have hg_le_one : g ≤ᵐ[μ] (fun _ ↦ (1 : ℝ)) := by
    have h1 : g ≤ᵐ[μ] μ[fun _ ↦ (1 : ℝ) | F.predictable] :=
      condExp_mono hf_int (integrable_const (1 : ℝ)) hf_le_one
    rwa [condExp_const hpred_le_prod (1 : ℝ)] at h1
  have hC : ∀ t : Icc (0 : ℝ) T, ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧
      (∀ B ∈ 𝒞, MeasurableSet[F t] B) ∧
      ∀ A : Set Ω, MeasurableSet[F t] A → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ B ∈ 𝒞, P (symmDiff A B) < ε := fun t ↦ (hsep t).2
  choose 𝒞 h𝒞c h𝒞m h𝒞approx using hC
  let Q : Set (Icc (0 : ℝ) T) := ⋃ n : ℕ, range (TauCeti.dyadicPoint hT.le n)
  have hQc : Q.Countable := countable_iUnion fun n ↦ countable_range _
  have hQd : Dense Q := TauCeti.dense_iUnion_range_dyadicPoint hT.le
  have h_ae_pair : ∀ q ∈ Q, ∀ B ∈ 𝒞 q,
      ∀ᵐ t ∂μT, q < t → ∫ ω in B, (f (t, ω) - g (t, ω)) ∂P = 0 :=
    fun q _ B hB ↦ slice_ae_eq_zero_for_fixed hT F P hpred_le_prod hf_int q B (h𝒞m q B hB)
  have h_ae_all : ∀ᵐ t ∂μT, ∀ q ∈ Q, ∀ B ∈ 𝒞 q,
      q < t → ∫ ω in B, (f (t, ω) - g (t, ω)) ∂P = 0 := by
    rw [ae_ball_iff hQc]
    intro q hq
    rw [ae_ball_iff (h𝒞c q)]
    exact h_ae_pair q hq
  have h_pos_t : ∀ᵐ t ∂μT, (0 : ℝ) < t.1 := by
    have h0 : μT {⟨0, le_rfl, hT.le⟩} = 0 := comapIcc_singleton_zero _
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) h0
    simp only [Set.mem_ofPred_eq, not_lt] at ht
    exact mem_singleton_iff.mpr (Subtype.ext (le_antisymm ht t.2.1))
  have hf_sub_int_slice : ∀ᵐ t ∂μT, Integrable (fun ω ↦ f (t, ω) - g (t, ω)) P :=
    (hf_int.sub hg_int).prod_right_ae
  have hg_slice_bdd : ∀ᵐ t ∂μT, ∀ᵐ ω ∂P, |f (t, ω) - g (t, ω)| ≤ 1 := by
    have hprod_bdd : ∀ᵐ p ∂(μT.prod P), |f p - g p| ≤ 1 := by
      filter_upwards [hf_nonneg, hf_le_one, hg_nonneg, hg_le_one] with p hf0 hf1 hg0 hg1
      change 0 ≤ f p at hf0
      change f p ≤ 1 at hf1
      change 0 ≤ g p at hg0
      change g p ≤ 1 at hg1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    exact Measure.ae_ae_of_ae_prod hprod_bdd
  have h_slice_eq : ∀ᵐ t ∂μT, ∀ᵐ ω ∂P, f (t, ω) = g (t, ω) := by
    filter_upwards [h_ae_all, h_pos_t, hf_sub_int_slice, hg_slice_bdd] with t hall htpos hint hbdd
    have hf_t : StronglyMeasurable[F t] (fun ω ↦ f (t, ω)) :=
      slice_stronglyMeasurable_of_progressive F hf_prog t
    have hg_t : StronglyMeasurable[F t] (fun ω ↦ g (t, ω)) := by
      have hg_sup := slice_stronglyMeasurable_of_predictable hT F hg_pred t htpos
      rwa [← hleft t htpos] at hg_sup
    have hfg_t : StronglyMeasurable[F t] (fun ω ↦ f (t, ω) - g (t, ω)) := hf_t.sub hg_t
    have hgen_zero : ∀ q ∈ Q, q < t → ∀ A : Set Ω, MeasurableSet[F q] A →
        ∫ ω in A, (f (t, ω) - g (t, ω)) ∂P = 0 := fun q hq hqt A hA ↦
      setIntegral_zero_of_symmDiff_approx (F.le q) (h𝒞m q) (h𝒞approx q) hbdd hint
        (fun B hB ↦ hall q hq B hB hqt) A hA
    have hpi_zero : ∀ s : {s : Icc (0 : ℝ) T // s < t}, ∀ A : Set Ω, MeasurableSet[F s.1] A →
        ∫ ω in A, (f (t, ω) - g (t, ω)) ∂P = 0 := by
      intro ⟨s, hst⟩ A hA
      have hopen : IsOpen (Ioo s t) := isOpen_Ioo
      have hne_Ioo : (Ioo s t).Nonempty := by
        refine ⟨⟨((s : ℝ) + (t : ℝ)) / 2, ?_, ?_⟩, ?_, ?_⟩
        · linarith [s.2.1, (Subtype.coe_lt_coe.mpr hst)]
        · linarith [t.2.2, (Subtype.coe_lt_coe.mpr hst)]
        · exact Subtype.coe_lt_coe.mp (by dsimp; linarith [Subtype.coe_lt_coe.mpr hst])
        · exact Subtype.coe_lt_coe.mp (by dsimp; linarith [Subtype.coe_lt_coe.mpr hst])
      obtain ⟨q, hqQ, hsq, hqt⟩ := hQd.exists_mem_open hopen hne_Ioo
      exact hgen_zero q hqQ hqt A (F.mono hsq.le A hA)
    let P_pi : Set (Set Ω) :=
      {Set.univ} ∪ {A : Set Ω | ∃ s : {s : Icc (0 : ℝ) T // s < t}, MeasurableSet[F s.1] A}
    have hP_pi : IsPiSystem P_pi := by
      rintro u (rfl | ⟨s₁, hs₁⟩) v (rfl | ⟨s₂, hs₂⟩) _
      · exact Or.inl (univ_inter univ)
      · exact Or.inr ⟨s₂, by simpa using hs₂⟩
      · exact Or.inr ⟨s₁, by simpa using hs₁⟩
      · let smax : {s : Icc (0 : ℝ) T // s < t} := ⟨max s₁.1 s₂.1, max_lt s₁.2 s₂.2⟩
        exact Or.inr ⟨smax, (F.mono (le_max_left s₁.1 s₂.1) u hs₁).inter
          (F.mono (le_max_right s₁.1 s₂.1) v hs₂)⟩
    have hFt_eq : F t = MeasurableSpace.generateFrom P_pi := by
      rw [hleft t htpos]
      apply le_antisymm
      · refine iSup_le fun s A hA ↦ MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨s, hA⟩)
      · refine MeasurableSpace.generateFrom_le ?_
        rintro A (rfl | ⟨s, hA⟩)
        · exact @MeasurableSet.univ Ω (⨆ s : {s : Icc (0 : ℝ) T // s < t}, F s.1)
        · exact (le_iSup (fun r : {r : Icc (0 : ℝ) T // r < t} ↦ F r.1) s) A hA
    have huniv_zero : ∫ ω in Set.univ, (f (t, ω) - g (t, ω)) ∂P = 0 := by
      let s0 : {s : Icc (0 : ℝ) T // s < t} := ⟨⟨0, le_rfl, hT.le⟩, htpos⟩
      exact hpi_zero s0 Set.univ (@MeasurableSet.univ Ω (F s0.1))
    have hall_Ft_zero : ∀ A : Set Ω, MeasurableSet[F t] A →
        ∫ ω in A, (f (t, ω) - g (t, ω)) ∂P = 0 := by
      intro A hA
      exact @MeasurableSpace.induction_on_inter Ω (F t)
        (fun B _ ↦ ∫ ω in B, (f (t, ω) - g (t, ω)) ∂P = 0)
        P_pi hFt_eq hP_pi
        (by simp)
        (by
          rintro B (rfl | ⟨s, hsB⟩)
          · exact huniv_zero
          · exact hpi_zero s B hsB)
        (fun B hBgen hB0 ↦ by
          have hBm0 : MeasurableSet[m₀] B := F.le t B hBgen
          have hadd := integral_add_compl hBm0 hint
          rw [hB0, zero_add] at hadd
          rw [setIntegral_univ] at huniv_zero
          exact hadd.trans huniv_zero)
        (fun B hd hBgen hB0 ↦ by
          have hBm0 : ∀ n, MeasurableSet[m₀] (B n) := fun n ↦ F.le t (B n) (hBgen n)
          rw [integral_iUnion hBm0 hd hint.integrableOn]
          simp [hB0])
        A hA
    have hae_m0 := ae_eq_zero_of_forall_setIntegral_sub_sigma (F.le t) hfg_t hint hall_Ft_zero
    filter_upwards [hae_m0] with ω hω
    exact sub_eq_zero.mp hω
  have hfg_prod : ∀ᵐ p ∂μ, f p = g p := by
    have hmeas_eq : MeasurableSet {p : Icc (0 : ℝ) T × Ω | f p = g p} := by
      have heq_set : {p : Icc (0 : ℝ) T × Ω | f p = g p} =
          (fun p ↦ f p - g p) ⁻¹' {(0 : ℝ)} := by ext p; simp [sub_eq_zero]
      rw [heq_set]
      exact ((hf_prog.mono (progressive_le_prod_Icc F)).sub
        (hg_pred.mono hpred_le_prod)).measurable (measurableSet_singleton 0)
    exact (Measure.ae_prod_iff_ae_ae hmeas_eq).mpr h_slice_eq
  refine ⟨{p | (1 / 2 : ℝ) ≤ g p}, hg_pred.measurable measurableSet_Ici, ?_⟩
  have h_ae_not_sd : ∀ᵐ p ∂μ, p ∉ symmDiff S {p | (1 / 2 : ℝ) ≤ g p} := by
    filter_upwards [hfg_prod] with p hp
    rintro (⟨hpS, hng⟩ | ⟨hg12, hnpS⟩)
    · have hgp : g p = 1 := by simpa [f, hpS] using hp.symm
      apply hng
      change (1 / 2 : ℝ) ≤ g p
      rw [hgp]; norm_num
    · have hgp : g p = 0 := by simpa [f, hnpS] using hp.symm
      change (1 / 2 : ℝ) ≤ g p at hg12
      rw [hgp] at hg12; norm_num at hg12
  simpa [ae_iff] using h_ae_not_sd

private lemma symmDiff_triangle_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {A B C : Set α} (h1 : μ (symmDiff A B) = 0) (h2 : μ (symmDiff B C) = 0) :
    μ (symmDiff A C) = 0 := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := fun x hx ↦ by
    rcases hx with ⟨hxA, hxC⟩ | ⟨hxC, hxA⟩
    · by_cases hxB : x ∈ B
      · exact Or.inr (Or.inl ⟨hxB, hxC⟩)
      · exact Or.inl (Or.inl ⟨hxA, hxB⟩)
    · by_cases hxB : x ∈ B
      · exact Or.inl (Or.inr ⟨hxB, hxA⟩)
      · exact Or.inr (Or.inr ⟨hxC, hxB⟩)
  exact measure_mono_null hsub (measure_union_null h1 h2)

private lemma symmDiff_compl_eq {α : Type*} (A B : Set α) :
    symmDiff Aᶜ Bᶜ = symmDiff A B := by
  ext x; simp [symmDiff]; tauto

private lemma rect_generateFrom_measurable {ι α : Type*} (S : Set ι) (𝒞 : Set (Set α))
    (mgen : MeasurableSpace (ι × α))
    (huniv : MeasurableSet[mgen] (S ×ˢ Set.univ))
    (hmem : ∀ B ∈ 𝒞, MeasurableSet[mgen] (S ×ˢ B))
    {B' : Set α} (hB' : MeasurableSet[MeasurableSpace.generateFrom 𝒞] B') :
    MeasurableSet[mgen] (S ×ˢ B') := by
  let M : MeasurableSpace α :=
    { MeasurableSet' := fun U ↦ MeasurableSet[mgen] (S ×ˢ U)
      measurableSet_empty := by simp
      measurableSet_compl := fun U hUm ↦ by
        have heq : S ×ˢ Uᶜ = (S ×ˢ Set.univ) \ (S ×ˢ U) := by ext ⟨t, ω⟩; simp; tauto
        rw [heq]; exact huniv.diff hUm
      measurableSet_iUnion := fun U hUm ↦ by
        have heq : S ×ˢ (⋃ n, U n) = ⋃ n, S ×ˢ U n := by ext ⟨t, ω⟩; simp
        rw [heq]; exact @MeasurableSet.iUnion _ _ mgen _ _ hUm }
  exact @MeasurableSpace.generateFrom_le α 𝒞 M hmem B' hB'

/-- **Separability of the Hilbert space of progressively measurable `L²` processes**:
on a finite deterministic horizon `[0, T]` with a left-continuous filtration `F` whose time slices
`F t` satisfy `SeparableSigmaAlgebra P (F t)` for every `t ∈ [0, T]`,
`IntervalProgressiveL2 F P` is separable. -/
theorem IntervalProgressiveL2.separableSpace_of_isLeftContinuous {T : ℝ}
    (F : Filtration (Icc (0 : ℝ) T) m₀) (P : Measure Ω) [IsFiniteMeasure P]
    (hleft : IsLeftContinuousFiltration F)
    (hsep : ∀ t : Icc (0 : ℝ) T, SeparableSigmaAlgebra P (F t)) :
    SeparableSpace (IntervalProgressiveL2 F P) := by
  by_cases hT : 0 < T
  · let _ : OrderBot (Icc (0 : ℝ) T) := iccOrderBot hT.le
    let μ := progTimeMeasure T P
    have hC : ∀ t : Icc (0 : ℝ) T, ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧
        (∀ B ∈ 𝒞, MeasurableSet[F t] B) ∧
        ∀ A : Set Ω, MeasurableSet[F t] A → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ B ∈ 𝒞, P (symmDiff A B) < ε := fun t ↦ (hsep t).2
    choose 𝒞 h𝒞c h𝒞m h𝒞approx using hC
    let Q : Set (Icc (0 : ℝ) T) := ⋃ n : ℕ, range (TauCeti.dyadicPoint hT.le n)
    have hQc : Q.Countable := countable_iUnion fun n ↦ countable_range _
    have hQd : Dense Q := TauCeti.dense_iUnion_range_dyadicPoint hT.le
    let 𝒞_prod : Set (Set (Icc (0 : ℝ) T × Ω)) :=
      ⋃ q ∈ Q, (fun B : Set Ω ↦ Ioi q ×ˢ B) '' insert Set.univ (𝒞 q)
    have h𝒞_prod_c : 𝒞_prod.Countable := hQc.biUnion fun q _ ↦ ((h𝒞c q).insert Set.univ).image _
    have h𝒞_prod_prog : ∀ u ∈ 𝒞_prod, MeasurableSet[F.progressive] u := by
      rintro u ⟨_, ⟨q, rfl⟩, _, ⟨hqQ, rfl⟩, B, hB, rfl⟩
      have hBq : MeasurableSet[F q] B :=
        hB.elim (fun h ↦ h ▸ @MeasurableSet.univ Ω (F q)) (h𝒞m q B)
      exact F.rayOptional_le_progressive _
        (F.predictable_le_rayOptional _ (measurableSet_predictable_Ioi_prod hBq))
    have hpred_approx : ∀ E : Set (Icc (0 : ℝ) T × Ω), MeasurableSet[F.predictable] E →
        ∃ D : Set (Icc (0 : ℝ) T × Ω),
          MeasurableSet[MeasurableSpace.generateFrom 𝒞_prod] D ∧ μ (symmDiff E D) = 0 := by
      let M_good : MeasurableSpace (Icc (0 : ℝ) T × Ω) :=
        { MeasurableSet' := fun E ↦ ∃ D : Set (Icc (0 : ℝ) T × Ω),
              MeasurableSet[MeasurableSpace.generateFrom 𝒞_prod] D ∧ μ (symmDiff E D) = 0
          measurableSet_empty :=
            ⟨∅, @MeasurableSet.empty _ (MeasurableSpace.generateFrom 𝒞_prod), by simp⟩
          measurableSet_compl := fun E ⟨D, hDm, hD0⟩ ↦
            ⟨Dᶜ, hDm.compl, by rwa [symmDiff_compl_eq]⟩
          measurableSet_iUnion := fun E hE ↦ by
            choose D hDm hD0 using hE
            refine ⟨⋃ n, D n,
              @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom 𝒞_prod) _ D hDm,
              measure_mono_null (fun p hp ↦ ?_) (measure_iUnion_null hD0)⟩
            rcases hp with ⟨⟨_, ⟨n, rfl⟩, hpEn⟩, hpnD⟩ | ⟨⟨_, ⟨n, rfl⟩, hpDn⟩, hpnE⟩
            · exact mem_iUnion.mpr ⟨n, Or.inl ⟨hpEn, fun h ↦ hpnD (mem_iUnion.mpr ⟨n, h⟩)⟩⟩
            · exact mem_iUnion.mpr ⟨n, Or.inr ⟨hpDn, fun h ↦ hpnE (mem_iUnion.mpr ⟨n, h⟩)⟩⟩ }
      have hle : F.predictable ≤ M_good := by
        refine measurableSpace_le_predictable_of_measurableSet ?_ ?_
        · intro A _
          refine ⟨∅, @MeasurableSet.empty _ (MeasurableSpace.generateFrom 𝒞_prod), ?_⟩
          refine measure_mono_null (t := ({⊥} : Set (Icc (0 : ℝ) T)) ×ˢ Set.univ)
            (fun p hp ↦ hp.elim (fun h ↦ ⟨h.1.1, trivial⟩) (fun h ↦ False.elim h.1)) ?_
          change (((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val).prod P)
            (({⊥} : Set (Icc (0 : ℝ) T)) ×ˢ Set.univ) = 0
          rw [Measure.prod_prod, comapIcc_singleton_zero, zero_mul]
        · intro s A hA
          let Qs : Set (Icc (0 : ℝ) T) := Q ∩ Ioi s
          have _ : Countable Qs := (hQc.mono inter_subset_left).to_subtype
          have hIoi_eq : Ioi s = ⋃ q : Qs, Ioi q.1 := by
            ext t
            refine ⟨fun hst ↦ ?_, fun ht ↦ let ⟨q, hqt⟩ := mem_iUnion.mp ht; lt_trans q.2.2 hqt⟩
            have hne_Ioo : (Ioo s t).Nonempty :=
              ⟨⟨((s : ℝ) + (t : ℝ)) / 2, by linarith [s.2.1, Subtype.coe_lt_coe.mpr hst],
                by linarith [t.2.2, Subtype.coe_lt_coe.mpr hst]⟩,
                Subtype.coe_lt_coe.mp (by dsimp; linarith [Subtype.coe_lt_coe.mpr hst]),
                Subtype.coe_lt_coe.mp (by dsimp; linarith [Subtype.coe_lt_coe.mpr hst])⟩
            obtain ⟨q, hqQ, hsq, hqt⟩ := hQd.exists_mem_open isOpen_Ioo hne_Ioo
            exact mem_iUnion.mpr ⟨⟨q, hqQ, hsq⟩, hqt⟩
          have hq_approx : ∀ q : Qs,
              ∃ B' : Set Ω, MeasurableSet[MeasurableSpace.generateFrom (𝒞 q.1)] B' ∧
                P (symmDiff A B') = 0 := fun q ↦
            exists_generateFrom_symmDiff_null (F.le q.1) (h𝒞m q.1) (h𝒞approx q.1)
              A (F.mono q.2.2.le A hA)
          choose B' hB'm hB'0 using hq_approx
          have hrect_mgen : ∀ q : Qs,
              MeasurableSet[MeasurableSpace.generateFrom 𝒞_prod] (Ioi q.1 ×ˢ B' q) := fun q ↦
            rect_generateFrom_measurable (Ioi q.1) (𝒞 q.1) (MeasurableSpace.generateFrom 𝒞_prod)
              (MeasurableSpace.measurableSet_generateFrom <|
                mem_biUnion q.2.1 ⟨Set.univ, mem_insert Set.univ _, rfl⟩)
              (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom <|
                mem_biUnion q.2.1 ⟨B, mem_insert_of_mem Set.univ hB, rfl⟩)
              (hB'm q)
          refine ⟨⋃ q : Qs, Ioi q.1 ×ˢ B' q,
            @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom 𝒞_prod) _ _ hrect_mgen, ?_⟩
          have hprod_union : Ioi s ×ˢ A = ⋃ q : Qs, Ioi q.1 ×ˢ A := by
            ext ⟨t, ω⟩; simp only [mem_prod, hIoi_eq, mem_iUnion]
            exact ⟨fun ⟨⟨q, hq⟩, hω⟩ ↦ ⟨q, hq, hω⟩, fun ⟨q, hq, hω⟩ ↦ ⟨⟨q, hq⟩, hω⟩⟩
          rw [hprod_union]
          refine measure_mono_null (t := ⋃ q : Qs, symmDiff (Ioi q.1 ×ˢ A) (Ioi q.1 ×ˢ B' q))
            (fun p hp ↦ ?_) (measure_iUnion_null fun q ↦ ?_)
          · rcases hp with ⟨⟨_, ⟨q, rfl⟩, hp1⟩, hpn2⟩ | ⟨⟨_, ⟨q, rfl⟩, hp2⟩, hpn1⟩
            · exact mem_iUnion.mpr ⟨q, Or.inl ⟨hp1, fun h ↦ hpn2 (mem_iUnion.mpr ⟨q, h⟩)⟩⟩
            · exact mem_iUnion.mpr ⟨q, Or.inr ⟨hp2, fun h ↦ hpn1 (mem_iUnion.mpr ⟨q, h⟩)⟩⟩
          · have hrect_sd : symmDiff (Ioi q.1 ×ˢ A) (Ioi q.1 ×ˢ B' q) =
                Ioi q.1 ×ˢ symmDiff A (B' q) := by ext ⟨t, ω⟩; simp [symmDiff]; tauto
            rw [hrect_sd]
            change (((Measure.restrict volume (Icc (0 : ℝ) T)).comap Subtype.val).prod P)
              (Ioi q.1 ×ˢ symmDiff A (B' q)) = 0
            rw [Measure.prod_prod, hB'0 q, mul_zero]
      exact fun E hE ↦ hle E hE
    have hprog_cg : SeparableSigmaAlgebra μ F.progressive := by
      refine separableSigmaAlgebra_of_countablyGenerated (progressive_le_prod_Icc F)
        ⟨𝒞_prod, h𝒞_prod_c, h𝒞_prod_prog, fun S hS ↦ ?_⟩
      obtain ⟨E, hEpred, hSE0⟩ := prog_set_exists_pred_ae_eq hT F P hleft hsep S hS
      obtain ⟨D, hDmgen, hED0⟩ := hpred_approx E hEpred
      exact ⟨D, hDmgen, symmDiff_triangle_null μ hSE0 hED0⟩
    exact hprog_cg.separableSpace_lpMeas
  · have _ : Subsingleton (IntervalProgressiveL2 F P) :=
      intervalProgressiveL2_subsingleton_of_nonpos (not_lt.mp hT) F P
    infer_instance

end ContinuousTime

/-! ### Discrete-time Adapted L² Space -/

section DiscreteTime

variable {Ω : Type*} [m₀ : MeasurableSpace Ω]

/-- Adapted `σ`-algebra on `Fin (N + 1) × Ω` generated by step rectangles `{j} ×ˢ A` with
`A ∈ F j`. -/
@[instance_reducible]
def discreteAdaptedSigma {N : ℕ} (F : Filtration (Fin (N + 1)) m₀) :
    MeasurableSpace (Fin (N + 1) × Ω) :=
  MeasurableSpace.generateFrom
    { u | ∃ (j : Fin (N + 1)) (A : Set Ω), MeasurableSet[F j] A ∧ u = {j} ×ˢ A }

theorem discreteAdaptedSigma_def {N : ℕ} (F : Filtration (Fin (N + 1)) m₀) :
    discreteAdaptedSigma F =
      MeasurableSpace.generateFrom
        { u | ∃ (j : Fin (N + 1)) (A : Set Ω), MeasurableSet[F j] A ∧ u = {j} ×ˢ A } := rfl

/-- Product of counting measure on `Fin (N + 1)` and `P` on `Ω`. -/
def discreteAdaptedMeasure (N : ℕ) (P : Measure Ω) : Measure (Fin (N + 1) × Ω) :=
  Measure.count.prod P

theorem discreteAdaptedMeasure_def (N : ℕ) (P : Measure Ω) :
    discreteAdaptedMeasure N P = Measure.count.prod P := rfl

/-- `discreteAdaptedMeasure N P` is finite whenever `P` is finite. -/
instance instIsFiniteMeasureDiscreteAdaptedMeasure (N : ℕ) (P : Measure Ω) [IsFiniteMeasure P] :
    IsFiniteMeasure (discreteAdaptedMeasure N P) := by
  rw [discreteAdaptedMeasure_def]; infer_instance

/-- Every adapted set in `discreteAdaptedSigma F` is measurable in the product `σ`-algebra on
`Fin (N + 1) × Ω`. -/
theorem discreteAdaptedSigma_le_prod {N : ℕ} (F : Filtration (Fin (N + 1)) m₀) :
    discreteAdaptedSigma F ≤ (inferInstance : MeasurableSpace (Fin (N + 1) × Ω)) := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨j, A, hA, rfl⟩
  exact (measurableSet_singleton j).prod (F.le j A hA)

/-- Characterization of `discreteAdaptedSigma F`-measurability by slicewise `F j`-measurability. -/
@[simp]
theorem measurableSet_discreteAdaptedSigma_iff {N : ℕ} {F : Filtration (Fin (N + 1)) m₀}
    {S : Set (Fin (N + 1) × Ω)} :
    MeasurableSet[discreteAdaptedSigma F] S ↔
      ∀ j : Fin (N + 1), MeasurableSet[F j] {ω | (j, ω) ∈ S} := by
  constructor
  · intro hS j
    let Mslice : MeasurableSpace (Fin (N + 1) × Ω) :=
      { MeasurableSet' := fun U ↦ MeasurableSet[F j] {ω | (j, ω) ∈ U}
        measurableSet_empty := @MeasurableSet.empty Ω (F j)
        measurableSet_compl := fun U hU ↦ hU.compl
        measurableSet_iUnion := fun U hU ↦ by
          have heq : {ω | (j, ω) ∈ ⋃ n, U n} = ⋃ n, {ω | (j, ω) ∈ U n} := by ext ω; simp
          rw [heq]; exact @MeasurableSet.iUnion Ω _ (F j) _ _ hU }
    have hle : discreteAdaptedSigma F ≤ Mslice := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨i, A, hA, rfl⟩
      by_cases hij : j = i
      · subst hij
        have heq : {ω | (j, ω) ∈ ({j} : Set (Fin (N + 1))) ×ˢ A} = A := by ext ω; simp
        change MeasurableSet[F j] {ω | (j, ω) ∈ ({j} : Set (Fin (N + 1))) ×ˢ A}
        rwa [heq]
      · have heq : {ω | (j, ω) ∈ ({i} : Set (Fin (N + 1))) ×ˢ A} = ∅ := by ext ω; simp [hij]
        change MeasurableSet[F j] {ω | (j, ω) ∈ ({i} : Set (Fin (N + 1))) ×ˢ A}
        rw [heq]; exact @MeasurableSet.empty Ω (F j)
    exact hle S hS
  · intro hS
    have heq : S = ⋃ j : Fin (N + 1), {j} ×ˢ {ω | (j, ω) ∈ S} := by ext ⟨j, ω⟩; simp
    rw [heq]
    exact @MeasurableSet.iUnion _ _ (discreteAdaptedSigma F) _ _ fun j ↦
      MeasurableSpace.measurableSet_generateFrom ⟨j, {ω | (j, ω) ∈ S}, hS j, rfl⟩

/-- Discrete-time Hilbert space of adapted square-integrable processes on `Fin (N + 1) × Ω`. -/
abbrev DiscreteAdaptedL2 {N : ℕ} (F : Filtration (Fin (N + 1)) m₀) (P : Measure Ω) : Type _ :=
  ↥(MeasureTheory.lpMeas ℝ ℝ (discreteAdaptedSigma F) 2 (discreteAdaptedMeasure N P))

/-- Completeness of `DiscreteAdaptedL2 F P` as a Hilbert space. -/
instance instCompleteSpaceDiscreteAdaptedL2 {N : ℕ} (F : Filtration (Fin (N + 1)) m₀)
    (P : Measure Ω) : CompleteSpace (DiscreteAdaptedL2 F P) := by
  let _ : Fact (discreteAdaptedSigma F ≤ (inferInstance : MeasurableSpace (Fin (N + 1) × Ω))) :=
    ⟨discreteAdaptedSigma_le_prod F⟩
  exact inferInstance

/-- Inner product formula in `DiscreteAdaptedL2 F P` as an integral over
`discreteAdaptedMeasure N P`. -/
theorem DiscreteAdaptedL2.inner_eq_integral {N : ℕ} {F : Filtration (Fin (N + 1)) m₀}
    {P : Measure Ω} (a₁ a₂ : DiscreteAdaptedL2 F P) :
    ⟪a₁, a₂⟫_ℝ = ∫ p, (a₁.1 p) * (a₂.1 p) ∂(discreteAdaptedMeasure N P) := by
  change ⟪a₁.1, a₂.1⟫_ℝ = _
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)

/-- Expectation-of-finite-sum inner product formula in `DiscreteAdaptedL2 F P`:
`⟪a₁, a₂⟫_ℝ = ∫ ω, (∑ j : Fin (N + 1), a₁.1 (j, ω) * a₂.1 (j, ω)) ∂P`. -/
theorem DiscreteAdaptedL2.inner_eq_expectation_sum {N : ℕ} {F : Filtration (Fin (N + 1)) m₀}
    {P : Measure Ω} [IsFiniteMeasure P] (a₁ a₂ : DiscreteAdaptedL2 F P) :
    ⟪a₁, a₂⟫_ℝ = ∫ ω, (∑ j : Fin (N + 1), (a₁.1 (j, ω)) * (a₂.1 (j, ω))) ∂P := by
  rw [DiscreteAdaptedL2.inner_eq_integral]
  have hint : Integrable (fun p : Fin (N + 1) × Ω ↦ a₁.1 p * a₂.1 p) (discreteAdaptedMeasure N P) :=
    (Lp.memLp a₁.1).integrable_mul (Lp.memLp a₂.1)
  have hprod := @integral_prod_symm (Fin (N + 1)) Ω ℝ _ _ Measure.count P _ _ _ _
    (fun p : Fin (N + 1) × Ω ↦ a₁.1 p * a₂.1 p) hint
  refine hprod.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  simp [integral_fintype]

/-- **Separability of the discrete-time adapted `L²` space**:
if `F j` satisfies `SeparableSigmaAlgebra P (F j)` for each `j : Fin (N + 1)`, then
`DiscreteAdaptedL2 F P` is separable. -/
theorem DiscreteAdaptedL2.separableSpace {N : ℕ} (F : Filtration (Fin (N + 1)) m₀)
    (P : Measure Ω) [IsFiniteMeasure P]
    (hsep : ∀ j : Fin (N + 1), SeparableSigmaAlgebra P (F j)) :
    SeparableSpace (DiscreteAdaptedL2 F P) := by
  have hC : ∀ j : Fin (N + 1), ∃ 𝒞 : Set (Set Ω), 𝒞.Countable ∧
      (∀ B ∈ 𝒞, MeasurableSet[F j] B) ∧
      ∀ A : Set Ω, MeasurableSet[F j] A → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ B ∈ 𝒞, P (symmDiff A B) < ε := fun j ↦ (hsep j).2
  choose 𝒞 h𝒞c h𝒞m h𝒞approx using hC
  let 𝒞_prod : Set (Set (Fin (N + 1) × Ω)) :=
    ⋃ j : Fin (N + 1), (fun B : Set Ω ↦ {j} ×ˢ B) '' insert Set.univ (𝒞 j)
  have h𝒞_prod_c : 𝒞_prod.Countable := countable_iUnion fun j ↦ ((h𝒞c j).insert Set.univ).image _
  have h𝒞_prod_m : ∀ u ∈ 𝒞_prod, MeasurableSet[discreteAdaptedSigma F] u := by
    rintro u ⟨_, ⟨j, rfl⟩, B, hB, rfl⟩
    have hBj : MeasurableSet[F j] B :=
      hB.elim (fun h ↦ h ▸ @MeasurableSet.univ Ω (F j)) (h𝒞m j B)
    exact MeasurableSpace.measurableSet_generateFrom ⟨j, B, hBj, rfl⟩
  have hcg : SeparableSigmaAlgebra (discreteAdaptedMeasure N P) (discreteAdaptedSigma F) := by
    refine separableSigmaAlgebra_of_countablyGenerated (discreteAdaptedSigma_le_prod F)
      ⟨𝒞_prod, h𝒞_prod_c, h𝒞_prod_m, fun S hS ↦ ?_⟩
    rw [measurableSet_discreteAdaptedSigma_iff] at hS
    have hj_approx : ∀ j : Fin (N + 1),
        ∃ B' : Set Ω, MeasurableSet[MeasurableSpace.generateFrom (𝒞 j)] B' ∧
          P (symmDiff {ω | (j, ω) ∈ S} B') = 0 := fun j ↦
      exists_generateFrom_symmDiff_null (F.le j) (h𝒞m j) (h𝒞approx j) _ (hS j)
    choose B' hB'm hB'0 using hj_approx
    have hrect_mgen : ∀ j : Fin (N + 1),
        MeasurableSet[MeasurableSpace.generateFrom 𝒞_prod] ({j} ×ˢ B' j) := fun j ↦
      rect_generateFrom_measurable {j} (𝒞 j) (MeasurableSpace.generateFrom 𝒞_prod)
        (MeasurableSpace.measurableSet_generateFrom <|
          mem_iUnion.mpr ⟨j, Set.univ, mem_insert Set.univ _, rfl⟩)
        (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom <|
          mem_iUnion.mpr ⟨j, B, mem_insert_of_mem Set.univ hB, rfl⟩)
        (hB'm j)
    refine ⟨⋃ j : Fin (N + 1), {j} ×ˢ B' j,
      @MeasurableSet.iUnion _ _ (MeasurableSpace.generateFrom 𝒞_prod) _ _ hrect_mgen, ?_⟩
    refine measure_mono_null (t := ⋃ j : Fin (N + 1), {j} ×ˢ symmDiff {ω | (j, ω) ∈ S} (B' j))
      (fun ⟨j, ω⟩ hp ↦ ?_) (measure_iUnion_null fun j ↦ ?_)
    · rcases hp with ⟨hpS, hpnB⟩ | ⟨⟨_, ⟨i, rfl⟩, hpi1, hpi2⟩, hpnS⟩
      · exact mem_iUnion.mpr ⟨j, rfl, Or.inl ⟨hpS, fun h ↦ hpnB (mem_iUnion.mpr ⟨j, rfl, h⟩)⟩⟩
      · simp only [mem_singleton_iff] at hpi1; subst hpi1
        exact mem_iUnion.mpr ⟨j, rfl, Or.inr ⟨hpi2, hpnS⟩⟩
    · change (Measure.count.prod P) ({j} ×ˢ symmDiff {ω | (j, ω) ∈ S} (B' j)) = 0
      rw [Measure.prod_prod, hB'0 j, mul_zero]
  exact hcg.separableSpace_lpMeas

end DiscreteTime

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness: on `Icc (0 : ℝ) 1 × Bool` with the constant discrete
filtration and Dirac probability measure `Measure.dirac true`, `IntervalProgressiveL2 F P` is
nontrivial, complete, and separable. -/
theorem exists_nontrivial_separableSpace_intervalProgressiveL2 :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀)
      (F : @Filtration Ω (Icc (0 : ℝ) 1) _ m₀),
      @IsProbabilityMeasure Ω m₀ P ∧
      IsLeftContinuousFiltration F ∧
      (∀ t, SeparableSigmaAlgebra P (F t)) ∧
      Nontrivial (IntervalProgressiveL2 F P) ∧
      SeparableSpace (IntervalProgressiveL2 F P) := by
  let P : Measure Bool := Measure.dirac true
  let F : Filtration (Icc (0 : ℝ) 1) (inferInstance : MeasurableSpace Bool) :=
    { seq := fun _ ↦ inferInstance, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  have hleft : IsLeftContinuousFiltration F := fun t ht ↦ le_antisymm
    (le_iSup (fun s : {s : Icc (0 : ℝ) 1 // s < t} ↦ F s.1) ⟨⟨0, le_rfl, zero_le_one⟩, ht⟩)
    (iSup_le fun _ ↦ le_rfl)
  have hsep : ∀ t : Icc (0 : ℝ) 1, SeparableSigmaAlgebra P (F t) := fun _ ↦
    ⟨le_rfl, Set.univ, Set.to_countable _, fun _ _ ↦ trivial, fun A _ _ hε ↦
      ⟨A, trivial, by simpa using hε⟩⟩
  have hnt : Nontrivial (IntervalProgressiveL2 F P) := by
    let μ := progTimeMeasure 1 P
    have hμ_univ : μ Set.univ = 1 := by
      change (((Measure.restrict volume (Icc (0 : ℝ) 1)).comap Subtype.val).prod P) Set.univ = 1
      have hP1 : P Set.univ = 1 := measure_univ
      have hemb := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
      rw [← Set.univ_prod_univ, Measure.prod_prod, hP1, mul_one,
        Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs)
          _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe,
        Measure.restrict_apply_self, Real.volume_Icc]
      norm_num
    have _ : NeZero μ := ⟨fun h0 ↦ by rw [h0] at hμ_univ; simp at hμ_univ⟩
    let c1_lp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
    have hc1_mem : c1_lp ∈ MeasureTheory.lpMeas ℝ ℝ F.progressive 2 μ := by
      rw [MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable]
      exact (@stronglyMeasurable_const _ _ F.progressive _ (1 : ℝ)).aestronglyMeasurable.congr
        (Lp.coeFn_const 2 μ (1 : ℝ)).symm
    refine ⟨⟨0, ⟨c1_lp, hc1_mem⟩, fun h01 ↦ ?_⟩⟩
    have hsq := congrArg (fun x : IntervalProgressiveL2 F P ↦ ‖x‖ ^ 2) h01
    rw [norm_zero, zero_pow two_ne_zero,
      IntervalProgressiveL2.norm_sq_eq_integral
        (⟨c1_lp, hc1_mem⟩ : IntervalProgressiveL2 F P)] at hsq
    have hae1 : (fun p ↦ c1_lp p ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with p hp
      change c1_lp p = 1 at hp; rw [hp, one_pow]
    have hint1 : ∫ p, c1_lp p ^ 2 ∂μ = 1 := by
      rw [integral_congr_ae hae1, integral_const, smul_eq_mul, mul_one, measureReal_def, hμ_univ]
      simp
    exact zero_ne_one (hsq.trans hint1)
  exact ⟨Bool, inferInstance, P, F, inferInstance, hleft, hsep, hnt,
    IntervalProgressiveL2.separableSpace_of_isLeftContinuous F P hleft hsep⟩

/-- Negative witness: on `ℕ → Bool` equipped with `m₀ = ⊤` and counting measure `Measure.count`,
every two distinct singletons have positive symmetric-difference measure, so Cantor's diagonal
argument refutes `SeparableSigmaAlgebra`. -/
theorem exists_not_separableSigmaAlgebra :
    ∃ (Ω : Type) (m₀ : MeasurableSpace Ω) (P : @Measure Ω m₀),
      ¬ @SeparableSigmaAlgebra Ω m₀ P m₀ := by
  let mTop : MeasurableSpace (ℕ → Bool) := ⊤
  let _ : MeasurableSpace (ℕ → Bool) := mTop
  have _ : MeasurableSingletonClass (ℕ → Bool) := ⟨fun _ ↦ trivial⟩
  refine ⟨ℕ → Bool, mTop, Measure.count, ?_⟩
  rintro ⟨_, 𝒞, h𝒞c, _, happrox⟩
  let f : (ℕ → Bool) → 𝒞 := fun x ↦
    ⟨(happrox {x} trivial 1 zero_lt_one).choose,
      (happrox {x} trivial 1 zero_lt_one).choose_spec.1⟩
  have hf_eq : ∀ x : ℕ → Bool, (f x).1 = {x} := fun x ↦ by
    by_contra hne
    have hnonempty : (symmDiff ({x} : Set (ℕ → Bool)) (f x).1).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine hne (Set.ext fun z ↦ ?_)
      by_contra hiff
      have hz : z ∈ symmDiff ({x} : Set (ℕ → Bool)) (f x).1 := by
        by_cases hzx : z ∈ ({x} : Set (ℕ → Bool))
        · exact Or.inl ⟨hzx, fun hzB ↦ hiff (iff_of_true hzB hzx)⟩
        · exact Or.inr ⟨by tauto, hzx⟩
      rw [hempty] at hz; exact hz
    obtain ⟨y, hy⟩ := hnonempty
    have h1 : (1 : ℝ≥0∞) ≤ Measure.count (symmDiff ({x} : Set (ℕ → Bool)) (f x).1) :=
      (Measure.count_singleton y).symm.trans_le (measure_mono (singleton_subset_iff.mpr hy))
    exact not_lt_of_ge h1 (happrox {x} trivial 1 zero_lt_one).choose_spec.2
  have hinj : Function.Injective f := fun x y hxy ↦
    singleton_eq_singleton_iff.mp (by rw [← hf_eq x, ← hf_eq y, congrArg Subtype.val hxy])
  have _ : Countable 𝒞 := h𝒞c.to_subtype
  have _ : Countable (ℕ → Bool) := Function.Injective.countable hinj
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := hg (fun k ↦ !(g k k))
  have hnn := congrFun hn n
  cases hgn : g n n <;> simp [hgn] at hnn

end Witnesses

end ProbabilityTheory

end
