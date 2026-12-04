module

public import PaperLib.Probability.BranchingProcess.Semigroup
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Varying-Environment and Defective Galton–Watson Branching Laws

This module develops the single-step transition kernels, finite-horizon trajectory measures, and
inhomogeneous generating-function calculus for varying-environment Galton–Watson branching
processes with possibly defective (sub-probability) offspring laws on `Option ℕ`, where `none`
denotes an absorbing graveyard state $\Delta$ and `some k` denotes a living population of size
$k \in \mathbb{N}$:

1. **Sub-probability offspring laws** (`ProbabilityTheory.IsSubProbOffspring`):
   offspring measures $\mu$ on $\mathbb{N}$ satisfying $\mu(\mathbb{N}) \le 1$, carrying
   finite-measure and convolution-power closure instances, unit-interval / unit-disk
   generating-function bounds, and $G_{\mu^{\ast k}}(s) = (G_\mu(s))^k$ for $|s| \le 1$.
2. **Defective Galton–Watson transition kernel** (`ProbabilityTheory.gwDefectiveKernel`):
   Markov kernel on `Option ℕ` sending `none` to $\delta_{\Delta}$ and `some k` to
   $(\mu^{\ast k})_{\mathrm{some}} + (1 - \mu(\mathbb{N})^k)\,\delta_{\Delta}$, with
   restricted generating-function evaluation, $0$-absorption, and singleton persistence bounds.
3. **Varying-environment trajectory law and inhomogeneous PGF iteration**
   (`ProbabilityTheory.gwVaryingEnvKernel`, `ProbabilityTheory.gwVaryingEnvLaw`,
   `ProbabilityTheory.compPGF`):
   constructed via `ProbabilityTheory.Kernel.trajMeasure`, with process-level identities for any
   `Z` satisfying `HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P`:
   generating-function integrals, extinction/graveyard/survival probabilities, almost-sure
   absorption at $0$ and $\Delta$, non-explosion under probability offspring laws, and one-step
   persistence bounds.

## Main declarations

- `ProbabilityTheory.IsSubProbOffspring`, `ProbabilityTheory.isSubProbOffspring_iff`,
  `ProbabilityTheory.isFiniteMeasure_of_isSubProbOffspring`,
  `ProbabilityTheory.measure_convolutionPower_univ`,
  `ProbabilityTheory.pgf_mem_Icc_of_isSubProbOffspring`,
  `ProbabilityTheory.abs_pgf_le_one_of_isSubProbOffspring`,
  `ProbabilityTheory.pgf_convolutionPower_of_abs_le_one_of_isSubProbOffspring`.
- `ProbabilityTheory.gwDefectiveKernel`, `ProbabilityTheory.gwDefectiveKernel_def`,
  `ProbabilityTheory.gwDefectiveKernel_none`, `ProbabilityTheory.gwDefectiveKernel_some`,
  `ProbabilityTheory.gwDefectiveKernel_some_zero`, `ProbabilityTheory.gwDefectiveKernel_some_some`,
  `ProbabilityTheory.gwDefectiveKernel_some_none`,
  `ProbabilityTheory.setIntegral_pow_gwDefectiveKernel`,
  `ProbabilityTheory.setIntegral_pow_gwDefectiveKernel_none`,
  `ProbabilityTheory.gwDefectiveKernel_some_singleton_ge`,
  `ProbabilityTheory.one_sub_gwDefectiveKernel_real_some_singleton_le`.
- `ProbabilityTheory.gwVaryingEnvKernel`, `ProbabilityTheory.gwVaryingEnvLaw`,
  `ProbabilityTheory.compPGF`, `ProbabilityTheory.compPGF_zero`,
  `ProbabilityTheory.compPGF_succ`, `ProbabilityTheory.compPGF_succ_left`,
  `ProbabilityTheory.compPGF_pgf_mem_Icc`, `ProbabilityTheory.abs_compPGF_pgf_le_one`,
  `ProbabilityTheory.gwVaryingEnvLaw_map_zero`, `ProbabilityTheory.gwVaryingEnvLaw_map_pair`,
  `ProbabilityTheory.gwVaryingEnvLaw_map_succ`,
  `ProbabilityTheory.setIntegral_pow_gwVaryingEnvLaw`, `ProbabilityTheory.ae_eq_step_of_dirac`,
  `ProbabilityTheory.hasLaw_eval`, `ProbabilityTheory.setIntegral_pow_gwVaryingEnv`,
  `ProbabilityTheory.measureReal_eq_some_zero_gwVaryingEnv`,
  `ProbabilityTheory.measureReal_eq_none_gwVaryingEnv`,
  `ProbabilityTheory.measureReal_ne_none_gwVaryingEnv`,
  `ProbabilityTheory.measureReal_pos_gwVaryingEnv`, `ProbabilityTheory.ae_eq_some_zero_of_le`,
  `ProbabilityTheory.ae_eq_none_of_le`, `ProbabilityTheory.ae_ne_none_of_isProbabilityMeasure`,
  `ProbabilityTheory.measureReal_ne_of_pos_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory

/-- Discrete measurable-space structure on `Option ℕ` transported from `Option.instMeasurableSpace`
and `Nat.instDiscreteMeasurableSpace`. -/
scoped instance instDiscreteMeasurableSpaceOptionNat :
    DiscreteMeasurableSpace (Option ℕ) where
  forall_measurableSet s := by
    classical
    have hnone : MeasurableSet
        (if (none : Option ℕ) ∈ s then ({none} : Set (Option ℕ)) else ∅) := by
      split_ifs <;> simp [Option.measurableSet_none]
    have hsome : MeasurableSet (Option.some '' (Option.some ⁻¹' s)) :=
      Option.measurableEmbedding_some.measurableSet_image.mpr .of_discrete
    convert hsome.union hnone
    ext x; cases x <;> simp

/-! ### 1. Discrete measurable structure on `Option ℕ` and sub-probability offspring laws -/

section SubProbOffspring

private lemma measurableSet_eval (n : ℕ) (p : Option ℕ → Prop) :
    MeasurableSet {x : ℕ → Option ℕ | p (x n)} :=
  (measurable_pi_apply n) (.of_discrete : MeasurableSet {y : Option ℕ | p y})

private lemma measurable_getD_pow (s : ℝ) : Measurable (fun y : Option ℕ ↦ s ^ (y.getD 0)) :=
  measurable_of_countable _

/-- A measure $\mu$ on $\mathbb{N}$ is a sub-probability offspring law if $\mu(\mathbb{N}) \le 1$.
-/
class IsSubProbOffspring (μ : Measure ℕ) : Prop where
  /-- Total-mass bound $\mu(\mathbb{N}) \le 1$. -/
  univ_le_one : μ Set.univ ≤ 1

/-- Characterization of `ProbabilityTheory.IsSubProbOffspring`. -/
@[simp, grind =]
theorem isSubProbOffspring_iff (μ : Measure ℕ) :
    IsSubProbOffspring μ ↔ μ Set.univ ≤ 1 :=
  ⟨fun h ↦ h.univ_le_one, fun h ↦ ⟨h⟩⟩

/-- Every probability measure on $\mathbb{N}$ is a sub-probability offspring law. -/
instance instIsSubProbOffspringOfIsProbabilityMeasure (μ : Measure ℕ)
    [IsProbabilityMeasure μ] : IsSubProbOffspring μ :=
  ⟨measure_univ.le⟩

/-- Every sub-probability offspring law is a finite measure on $\mathbb{N}$. -/
instance isFiniteMeasure_of_isSubProbOffspring (μ : Measure ℕ) [h : IsSubProbOffspring μ] :
    IsFiniteMeasure μ :=
  ⟨h.univ_le_one.trans_lt ENNReal.one_lt_top⟩

/-- Total mass of a $k$-fold additive convolution power on $\mathbb{N}$:
$\mu^{\ast k}(\mathbb{N}) = \mu(\mathbb{N})^k$. -/
theorem measure_convolutionPower_univ (μ : Measure ℕ) [SFinite μ] (k : ℕ) :
    μ.convolutionPower k Set.univ = (μ Set.univ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add .univ, Set.preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod, ih, pow_succ]

/-- Sub-probability offspring laws are closed under additive convolution powers. -/
instance instIsSubProbOffspringConvolutionPower (μ : Measure ℕ) [h : IsSubProbOffspring μ]
    (k : ℕ) : IsSubProbOffspring (μ.convolutionPower k) where
  univ_le_one := by
    rw [measure_convolutionPower_univ]
    exact pow_le_one₀ bot_le h.univ_le_one

private lemma measureReal_univ_le_one_of_isSubProbOffspring (μ : Measure ℕ)
    [h : IsSubProbOffspring μ] : μ.real Set.univ ≤ 1 := by
  rw [Measure.real, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top h.univ_le_one

/-- For a sub-probability offspring law $\mu$ on $\mathbb{N}$, the probability generating function
maps $[0, 1]$ into $[0, 1]$. -/
theorem pgf_mem_Icc_of_isSubProbOffspring (μ : Measure ℕ) [IsSubProbOffspring μ] {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id μ s ∈ Icc (0 : ℝ) 1 := by
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Probability.pgf_def]
    exact integral_nonneg fun k ↦ pow_nonneg hs.1 (id k)
  · rw [TauCeti.Probability.pgf_def]
    calc
      ∫ k : ℕ, s ^ (id k) ∂μ ≤ ∫ _ : ℕ, (1 : ℝ) ∂μ :=
        integral_mono (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id habs)
          (integrable_const 1) fun k ↦ pow_le_one₀ hs.1 hs.2 (n := id k)
      _ = μ.real Set.univ := by simp
      _ ≤ 1 := measureReal_univ_le_one_of_isSubProbOffspring μ

/-- For a sub-probability offspring law $\mu$ on $\mathbb{N}$ and $|s| \le 1$, $|G_\mu(s)| \le 1$.
-/
theorem abs_pgf_le_one_of_isSubProbOffspring (μ : Measure ℕ) [IsSubProbOffspring μ] {s : ℝ}
    (hs : |s| ≤ 1) :
    |TauCeti.Probability.pgf id μ s| ≤ 1 := by
  rw [TauCeti.Probability.pgf_def, ← Real.norm_eq_abs]
  have hb : ∀ k : ℕ, ‖s ^ (id k)‖ ≤ (1 : ℝ) := fun k ↦ by
    simpa only [Real.norm_eq_abs, abs_pow, id_eq] using pow_le_one₀ (abs_nonneg s) hs
  have hle := norm_integral_le_of_norm_le_const (μ := μ) (C := (1 : ℝ)) (Eventually.of_forall hb)
  rw [one_mul] at hle
  exact hle.trans (measureReal_univ_le_one_of_isSubProbOffspring μ)

/-- On $[-1, 1]$, the probability generating function of the $k$-fold convolution power of a
sub-probability offspring law $\mu$ equals $(G_\mu(s))^k$. -/
theorem pgf_convolutionPower_of_abs_le_one_of_isSubProbOffspring (μ : Measure ℕ)
    [IsSubProbOffspring μ] (k : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    TauCeti.Probability.pgf id (μ.convolutionPower k) s = (TauCeti.Probability.pgf id μ s) ^ k := by
  induction k with
  | zero => simp [TauCeti.Probability.pgf_def]
  | succ k ih =>
    rw [Measure.convolutionPower_succ, Measure.pgf_conv_of_abs_le_one _ _ hs, ih, pow_succ]

end SubProbOffspring

/-! ### 2. Defective Galton–Watson transition kernel on `Option ℕ` -/

section DefectiveKernel

/-- The one-step defective Galton–Watson transition kernel on `Option ℕ` associated with an
offspring measure $\mu$ on $\mathbb{N}$. The cemetery state `none` ($\Delta$) is absorbing, and from
`some k` the process transitions to `some m` with probability $\mu^{\ast k}(\{m\})$ and to `none`
with defect mass $1 - \mu(\mathbb{N})^k$. -/
def gwDefectiveKernel (μ : Measure ℕ) : Kernel (Option ℕ) (Option ℕ) where
  toFun
    | none => Measure.dirac none
    | some k =>
        (μ.convolutionPower k).map Option.some + (1 - (μ Set.univ) ^ k) • Measure.dirac none
  measurable' := Option.measurable_iff.mpr (measurable_of_countable _)

/-- Definitional evaluation of `ProbabilityTheory.gwDefectiveKernel` at `x : Option ℕ`. -/
theorem gwDefectiveKernel_def (μ : Measure ℕ) (x : Option ℕ) :
    gwDefectiveKernel μ x =
      match x with
      | none => Measure.dirac none
      | some k =>
          (μ.convolutionPower k).map Option.some + (1 - (μ Set.univ) ^ k) • Measure.dirac none :=
  rfl

/-- At the cemetery state `none`, `ProbabilityTheory.gwDefectiveKernel` is the point mass
$\delta_\Delta$. -/
@[simp, grind =]
theorem gwDefectiveKernel_none (μ : Measure ℕ) :
    gwDefectiveKernel μ none = Measure.dirac none := rfl

/-- Evaluation of `ProbabilityTheory.gwDefectiveKernel` at a living population `some k`. -/
theorem gwDefectiveKernel_some (μ : Measure ℕ) (k : ℕ) :
    gwDefectiveKernel μ (some k) =
      (μ.convolutionPower k).map Option.some + (1 - (μ Set.univ) ^ k) • Measure.dirac none := rfl

/-- At zero population `some 0`, `ProbabilityTheory.gwDefectiveKernel` absorbs deterministically at
`some 0`. -/
@[simp, grind =]
theorem gwDefectiveKernel_some_zero (μ : Measure ℕ) :
    gwDefectiveKernel μ (some 0) = Measure.dirac (some 0) := by
  rw [gwDefectiveKernel_some, Measure.convolutionPower_zero, pow_zero, tsub_self, zero_smul,
    add_zero, Measure.map_dirac' Option.measurable_some]

/-- Singleton mass of `some m` under `ProbabilityTheory.gwDefectiveKernel μ (some k)`. -/
@[simp, grind =]
theorem gwDefectiveKernel_some_some (μ : Measure ℕ) (k m : ℕ) :
    gwDefectiveKernel μ (some k) {some m} = μ.convolutionPower k {m} := by
  rw [gwDefectiveKernel_some, add_apply,
    Measure.map_apply Option.measurable_some (measurableSet_singleton (some m)),
    smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (some m))]
  have hpre : Option.some ⁻¹' ({some m} : Set (Option ℕ)) = {m} := by ext j; simp
  have hmem : (none : Option ℕ) ∉ ({some m} : Set (Option ℕ)) := by simp
  simp [hpre, hmem]

/-- Singleton mass of the cemetery state `none` under
`ProbabilityTheory.gwDefectiveKernel μ (some k)`. -/
@[simp, grind =]
theorem gwDefectiveKernel_some_none (μ : Measure ℕ) (k : ℕ) :
    gwDefectiveKernel μ (some k) {none} = 1 - (μ Set.univ) ^ k := by
  rw [gwDefectiveKernel_some, add_apply,
    Measure.map_apply Option.measurable_some Option.measurableSet_none,
    smul_apply, Measure.dirac_apply' _ Option.measurableSet_none]
  have hpre : Option.some ⁻¹' ({none} : Set (Option ℕ)) = ∅ := by ext j; simp
  simp [hpre]

/-- For every sub-probability offspring law $\mu$, `ProbabilityTheory.gwDefectiveKernel μ` is a
Markov kernel on `Option ℕ`. -/
instance instIsMarkovKernelGwDefectiveKernel (μ : Measure ℕ) [h : IsSubProbOffspring μ] :
    IsMarkovKernel (gwDefectiveKernel μ) where
  isProbabilityMeasure x := by
    cases x with
    | none => rw [gwDefectiveKernel_none]; infer_instance
    | some k =>
      refine ⟨?_⟩
      rw [gwDefectiveKernel_some, add_apply,
        Measure.map_apply Option.measurable_some .univ, Set.preimage_univ,
        measure_convolutionPower_univ, smul_apply,
        Measure.dirac_apply_of_mem (mem_univ none), smul_eq_mul, mul_one]
      exact add_tsub_cancel_of_le (pow_le_one₀ bot_le h.univ_le_one)

private lemma gwDefectiveKernel_some_restrict_ne_none (μ : Measure ℕ) (k : ℕ) :
    (gwDefectiveKernel μ (some k)).restrict {y : Option ℕ | y ≠ none} =
      (μ.convolutionPower k).map Option.some := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.restrict_apply' .of_discrete]
  cases y with
  | none =>
    rw [show ({none} ∩ {y : Option ℕ | y ≠ none}) = ∅ from by ext z; simp, measure_empty,
      Measure.map_apply Option.measurable_some Option.measurableSet_none,
      show Option.some ⁻¹' ({none} : Set (Option ℕ)) = ∅ from by ext z; simp, measure_empty]
  | some m =>
    rw [show ({some m} ∩ {y : Option ℕ | y ≠ none}) = {some m} from by ext z; simp,
      gwDefectiveKernel_some_some,
      Measure.map_apply Option.measurable_some (measurableSet_singleton (some m)),
      show Option.some ⁻¹' ({some m} : Set (Option ℕ)) = {m} from by ext z; simp]

/-- Restricted generating-function expectation under
`ProbabilityTheory.gwDefectiveKernel μ (some k)`: for $|s| \le 1$,
$\int_{\{y \ne \Delta\}} s^{y.\mathrm{getD}\; 0}\,\mathrm{d}K_\mu(\mathrm{some}\; k, y) =
(G_\mu(s))^k$. -/
theorem setIntegral_pow_gwDefectiveKernel (μ : Measure ℕ) [IsSubProbOffspring μ] (k : ℕ)
    {s : ℝ} (hs : |s| ≤ 1) :
    ∫ y in {y : Option ℕ | y ≠ none}, s ^ (y.getD 0) ∂(gwDefectiveKernel μ (some k)) =
      (TauCeti.Probability.pgf id μ s) ^ k := by
  rw [gwDefectiveKernel_some_restrict_ne_none,
    integral_map Option.measurable_some.aemeasurable
      (measurable_getD_pow s).aestronglyMeasurable]
  simp only [Option.getD_some]
  change ∫ m : ℕ, s ^ (id m) ∂μ.convolutionPower k = _
  rw [← TauCeti.Probability.pgf_def,
    pgf_convolutionPower_of_abs_le_one_of_isSubProbOffspring μ k hs]

/-- On the cemetery state `none`, the restricted generating-function integral over
$\{y \ne \Delta\}$ vanishes identically. -/
theorem setIntegral_pow_gwDefectiveKernel_none (μ : Measure ℕ) (s : ℝ) :
    ∫ y in {y : Option ℕ | y ≠ none}, s ^ (y.getD 0) ∂(gwDefectiveKernel μ none) = 0 := by
  have hres : (gwDefectiveKernel μ none).restrict {y : Option ℕ | y ≠ none} = 0 := by
    rw [gwDefectiveKernel_none, Measure.restrict_eq_zero]; simp
  rw [hres, integral_zero_measure]

/-- Lower bound on persistence at population size $k$:
$\mu(\{1\})^k \le K_\mu(\mathrm{some}\; k, \{\mathrm{some}\; k\})$. -/
theorem gwDefectiveKernel_some_singleton_ge (μ : Measure ℕ) [SFinite μ] (k : ℕ) :
    (μ {1}) ^ k ≤ gwDefectiveKernel μ (some k) {some k} := by
  rw [gwDefectiveKernel_some_some]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Measure.convolutionPower_succ, Measure.conv,
      Measure.map_apply measurable_add (measurableSet_singleton (k + 1))]
    have hsub : ({k} : Set ℕ) ×ˢ ({1} : Set ℕ) ⊆
        (fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {k + 1} := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      simp only [mem_singleton_iff] at ha hb
      simp [mem_preimage, mem_singleton_iff, ha, hb]
    calc
      (μ {1}) ^ k * μ {1} ≤ μ.convolutionPower k {k} * μ {1} := mul_le_mul_left ih _
      _ = (μ.convolutionPower k).prod μ (({k} : Set ℕ) ×ˢ ({1} : Set ℕ)) :=
        (Measure.prod_prod {k} {1}).symm
      _ ≤ (μ.convolutionPower k).prod μ ((fun p : ℕ × ℕ ↦ p.1 + p.2) ⁻¹' {k + 1}) :=
        measure_mono hsub

/-- Real one-step departure bound from population size $k$:
$1 - K_\mu(\mathrm{some}\; k)_{\mathbb{R}}(\{\mathrm{some}\; k\}) \le
k\,(1 - \mu_{\mathbb{R}}(\{1\}))$. -/
theorem one_sub_gwDefectiveKernel_real_some_singleton_le (μ : Measure ℕ) [IsSubProbOffspring μ]
    (k : ℕ) :
    1 - (gwDefectiveKernel μ (some k)).real {some k} ≤ (k : ℝ) * (1 - μ.real {1}) := by
  have hp1_le : μ {1} ≤ 1 := (measure_mono (subset_univ {1})).trans IsSubProbOffspring.univ_le_one
  have hp1_real_le : μ.real {1} ≤ 1 := by
    rw [Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hp1_le
  have hpow_bound : ∀ m : ℕ, 1 - (μ.real {1}) ^ m ≤ (m : ℝ) * (1 - μ.real {1}) := by
    have h1p : 0 ≤ 1 - μ.real {1} := sub_nonneg.mpr hp1_real_le
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hp_pow : (μ.real {1}) ^ m ≤ 1 := pow_le_one₀ measureReal_nonneg hp1_real_le
      calc
        1 - (μ.real {1}) ^ (m + 1)
            = (1 - (μ.real {1}) ^ m) + (μ.real {1}) ^ m * (1 - μ.real {1}) := by
          rw [pow_succ]; ring
        _ ≤ (m : ℝ) * (1 - μ.real {1}) + 1 * (1 - μ.real {1}) :=
          add_le_add ih (mul_le_mul_of_nonneg_right hp_pow h1p)
        _ = ((m + 1 : ℕ) : ℝ) * (1 - μ.real {1}) := by push_cast; ring
  have hpow_le : (μ.real {1}) ^ k ≤ (gwDefectiveKernel μ (some k)).real {some k} := by
    have hreal := ENNReal.toReal_mono (measure_ne_top (gwDefectiveKernel μ (some k)) {some k})
      (gwDefectiveKernel_some_singleton_ge μ k)
    rwa [ENNReal.toReal_pow] at hreal
  linarith [hpow_bound k]

end DefectiveKernel

/-! ### 3. Varying-environment trajectory law, inhomogeneous PGF iteration, and process laws -/

section VaryingEnvLaw

/-- Time-inhomogeneous history kernel on `Π _ : Finset.Iic n, Option ℕ` extracting the
population state at generation `n` and applying `ProbabilityTheory.gwDefectiveKernel (μs n)`. -/
def gwVaryingEnvKernel (μs : ℕ → Measure ℕ) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, Option ℕ) (Option ℕ) :=
  (gwDefectiveKernel (μs n)).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩)
    (measurable_pi_apply _)

/-- Definitional unfolding of `ProbabilityTheory.gwVaryingEnvKernel`. -/
theorem gwVaryingEnvKernel_def (μs : ℕ → Measure ℕ) (n : ℕ) :
    gwVaryingEnvKernel μs n =
      (gwDefectiveKernel (μs n)).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩)
        (measurable_pi_apply _) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.gwVaryingEnvKernel`. -/
@[simp, grind =]
theorem gwVaryingEnvKernel_apply (μs : ℕ → Measure ℕ) (n : ℕ)
    (u : Π _ : Finset.Iic n, Option ℕ) :
    gwVaryingEnvKernel μs n u = gwDefectiveKernel (μs n) (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) := rfl

/-- When each $\mu_n$ is a sub-probability offspring law, `ProbabilityTheory.gwVaryingEnvKernel`
is a Markov kernel at every generation $n \in \mathbb{N}$. -/
instance instIsMarkovKernelGwVaryingEnvKernel (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (n : ℕ) : IsMarkovKernel (gwVaryingEnvKernel μs n) := by
  rw [gwVaryingEnvKernel_def]
  infer_instance

/-- Canonical path-space law on `ℕ → Option ℕ` of the varying-environment defective Galton–Watson
process driven by `μs : ℕ → Measure ℕ` starting deterministically from state `i : Option ℕ`,
constructed via `ProbabilityTheory.Kernel.trajMeasure`. -/
def gwVaryingEnvLaw (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)] (i : Option ℕ) :
    Measure (ℕ → Option ℕ) :=
  Kernel.trajMeasure (X := fun _ ↦ Option ℕ) (Measure.dirac i) (gwVaryingEnvKernel μs)

/-- Definitional unfolding of `ProbabilityTheory.gwVaryingEnvLaw`. -/
theorem gwVaryingEnvLaw_def (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (i : Option ℕ) :
    gwVaryingEnvLaw μs i =
      Kernel.trajMeasure (X := fun _ ↦ Option ℕ) (Measure.dirac i) (gwVaryingEnvKernel μs) := rfl

/-- Every varying-environment Galton–Watson path law `ProbabilityTheory.gwVaryingEnvLaw` is a
probability measure on `ℕ → Option ℕ`. -/
instance instIsProbabilityMeasureGwVaryingEnvLaw (μs : ℕ → Measure ℕ)
    [∀ n, IsSubProbOffspring (μs n)] (i : Option ℕ) :
    IsProbabilityMeasure (gwVaryingEnvLaw μs i) := by
  rw [gwVaryingEnvLaw_def]
  infer_instance

/-- Inhomogeneous forward composition of a sequence of univariate generating functions
`fs : ℕ → ℝ → ℝ`: `compPGF fs 0 = id` and `compPGF fs (n + 1) s = compPGF fs n (fs n s)`. -/
def compPGF (fs : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | n + 1 => fun s ↦ compPGF fs n (fs n s)

/-- Definitional equations for `ProbabilityTheory.compPGF`. -/
theorem compPGF_def (fs : ℕ → ℝ → ℝ) :
    compPGF fs 0 = id ∧ ∀ n s, compPGF fs (n + 1) s = compPGF fs n (fs n s) :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- At generation $0$, `ProbabilityTheory.compPGF` acts as the identity. -/
@[simp, grind =]
theorem compPGF_zero (fs : ℕ → ℝ → ℝ) (s : ℝ) : compPGF fs 0 s = s := rfl

/-- One-step right recursion for `ProbabilityTheory.compPGF`:
`compPGF fs (n + 1) s = compPGF fs n (fs n s)`. -/
@[simp, grind =]
theorem compPGF_succ (fs : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :
    compPGF fs (n + 1) s = compPGF fs n (fs n s) := rfl

/-- One-step left recursion for `ProbabilityTheory.compPGF`:
`compPGF fs (n + 1) s = fs 0 (compPGF (fun k ↦ fs (k + 1)) n s)`. -/
theorem compPGF_succ_left (fs : ℕ → ℝ → ℝ) (n : ℕ) (s : ℝ) :
    compPGF fs (n + 1) s = fs 0 (compPGF (fun k ↦ fs (k + 1)) n s) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [compPGF_succ, ih (fs (n + 1) s), ← compPGF_succ]

/-- Inhomogeneous composition of sub-probability generating functions maps $[0, 1]$ into $[0, 1]$.
-/
theorem compPGF_pgf_mem_Icc (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)] (n : ℕ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s ∈ Icc (0 : ℝ) 1 := by
  induction n generalizing s with
  | zero => simpa using hs
  | succ n ih =>
    rw [compPGF_succ]
    exact ih (pgf_mem_Icc_of_isSubProbOffspring (μs n) hs)

/-- Inhomogeneous composition of sub-probability generating functions maps $[-1, 1]$ into $[-1, 1]$.
-/
theorem abs_compPGF_pgf_le_one (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)] (n : ℕ)
    {s : ℝ} (hs : |s| ≤ 1) :
    |compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s| ≤ 1 := by
  induction n generalizing s with
  | zero => simpa using hs
  | succ n ih =>
    rw [compPGF_succ]
    exact ih (abs_pgf_le_one_of_isSubProbOffspring (μs n) hs)

/-- Initial coordinate pushforward of `ProbabilityTheory.gwVaryingEnvLaw`: time $0$ is
distributed as $\delta_i$. -/
theorem gwVaryingEnvLaw_map_zero (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (i : Option ℕ) :
    (gwVaryingEnvLaw μs i).map (fun x : ℕ → Option ℕ ↦ x 0) = Measure.dirac i := by
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) ↦ Option ℕ)
  have hle0 : (default : Finset.Iic (0 : ℕ)).1 = 0 :=
    Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 (default : Finset.Iic (0 : ℕ)).2)
  have hcomp :
      (fun x : ℕ → Option ℕ ↦ x 0) = e ∘ Preorder.frestrictLe (π := fun _ ↦ Option ℕ) 0 := by
    ext x; simp [e, MeasurableEquiv.piUnique, Equiv.piUnique, hle0]
  have hfrestrict : (gwVaryingEnvLaw μs i).map (Preorder.frestrictLe 0) =
      (Measure.dirac i).map e.symm := by
    rw [gwVaryingEnvLaw_def, Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  rw [hcomp, ← Measure.map_map e.measurable (by fun_prop), hfrestrict,
    Measure.map_map e.measurable e.symm.measurable, MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- Two-step joint marginal `(x n, x (n + 1))` under `ProbabilityTheory.gwVaryingEnvLaw` equals the
composition-product of the time-$n$ marginal with `ProbabilityTheory.gwDefectiveKernel (μs n)`. -/
theorem gwVaryingEnvLaw_map_pair (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (i : Option ℕ) (n : ℕ) :
    (gwVaryingEnvLaw μs i).map (fun x : ℕ → Option ℕ ↦ (x n, x (n + 1))) =
      (gwVaryingEnvLaw μs i).map (fun x ↦ x n) ⊗ₘ gwDefectiveKernel (μs n) := by
  let evalN : (Π _ : Finset.Iic n, Option ℕ) → Option ℕ :=
    fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hevalN : Measurable evalN := measurable_pi_apply _
  have hstep := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ Option ℕ) (μ₀ := Measure.dirac i) (κ := gwVaryingEnvKernel μs) (a := n)
  rw [← gwVaryingEnvLaw_def] at hstep
  have hmap := congrArg (fun m ↦ m.map (Prod.map evalN id)) hstep
  rw [gwVaryingEnvKernel_def,
    Measure.map_prodMap_compProd_comap _ (gwDefectiveKernel (μs n)) hevalN,
    Measure.map_map (hevalN.prodMap measurable_id) (by fun_prop),
    Measure.map_map hevalN (by fun_prop)] at hmap
  exact hmap.symm

/-- One-step marginal pushforward under `ProbabilityTheory.gwVaryingEnvLaw`: the marginal at
$n + 1$ is the kernel image of the marginal at $n$ under
`ProbabilityTheory.gwDefectiveKernel (μs n)`. -/
theorem gwVaryingEnvLaw_map_succ (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (i : Option ℕ) (n : ℕ) :
    (gwVaryingEnvLaw μs i).map (fun x : ℕ → Option ℕ ↦ x (n + 1)) =
      (gwDefectiveKernel (μs n)) ∘ₘ ((gwVaryingEnvLaw μs i).map (fun x ↦ x n)) := by
  have hsnd := congrArg Measure.snd (gwVaryingEnvLaw_map_pair μs i n)
  rw [Measure.snd_map_prodMk (by fun_prop) (by fun_prop), Measure.snd_compProd] at hsnd
  exact hsnd

/-- Canonical generating-function integral identity at generation $n$ for
`ProbabilityTheory.gwVaryingEnvLaw μs (some 1)`. -/
theorem setIntegral_pow_gwVaryingEnvLaw (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∫ x in {x : ℕ → Option ℕ | x n ≠ none}, s ^ ((x n).getD 0) ∂(gwVaryingEnvLaw μs (some 1)) =
      compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s := by
  have hcoord : ∀ m (r : ℝ), |r| ≤ 1 →
      ∫ y in {y : Option ℕ | y ≠ none}, r ^ (y.getD 0)
        ∂((gwVaryingEnvLaw μs (some 1)).map (fun x ↦ x m)) =
        compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) m r := by
    intro m
    induction m with
    | zero =>
      intro r _
      rw [gwVaryingEnvLaw_map_zero, ← integral_indicator .of_discrete, integral_dirac,
        indicator_of_mem (by simp), Option.getD_some, pow_one, compPGF_zero]
    | succ m ih =>
      intro r hr
      let g : Option ℕ → ℝ := ({y : Option ℕ | y ≠ none}).indicator fun y ↦ r ^ (y.getD 0)
      have hint : Integrable g (gwDefectiveKernel (μs m) ∘ₘ
          ((gwVaryingEnvLaw μs (some 1)).map (fun x ↦ x m))) := by
        refine (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
          (Eventually.of_forall fun y ↦ ?_)
        dsimp only [g]
        by_cases hy : y ≠ none
        · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_pow]
          exact pow_le_one₀ (abs_nonneg r) hr
        · rw [indicator_of_notMem hy, norm_zero]
          exact zero_le_one
      rw [gwVaryingEnvLaw_map_succ, ← integral_indicator .of_discrete]
      change ∫ y, g y ∂(Measure.bind ((gwVaryingEnvLaw μs (some 1)).map (fun x ↦ x m))
        (gwDefectiveKernel (μs m))) = _
      rw [Measure.integral_bind (gwDefectiveKernel (μs m)).measurable.aemeasurable hint]
      have hinner : ∀ u : Option ℕ, (∫ y, g y ∂gwDefectiveKernel (μs m) u) =
          ({u : Option ℕ | u ≠ none}).indicator
            (fun u ↦ (TauCeti.Probability.pgf id (μs m) r) ^ (u.getD 0)) u := by
        intro u
        dsimp only [g]
        rw [integral_indicator .of_discrete]
        cases u with
        | none =>
          rw [setIntegral_pow_gwDefectiveKernel_none, indicator_of_notMem (by simp)]
        | some k =>
          rw [indicator_of_mem (by simp), Option.getD_some,
            setIntegral_pow_gwDefectiveKernel (μs m) k hr]
      simp_rw [hinner, integral_indicator .of_discrete]
      rw [ih _ (abs_pgf_le_one_of_isSubProbOffspring (μs m) hr), compPGF_succ]
  have hmap := integral_map (μ := gwVaryingEnvLaw μs (some 1)) (measurable_pi_apply n).aemeasurable
    (measurable_of_countable
      (({y : Option ℕ | y ≠ none}).indicator (fun y ↦ s ^ (y.getD 0)))).aestronglyMeasurable
  rw [integral_indicator (.of_discrete : MeasurableSet {y : Option ℕ | y ≠ none})] at hmap
  rw [← integral_indicator (measurableSet_eval n (· ≠ none)),
    show ({x : ℕ → Option ℕ | x n ≠ none}).indicator (fun x ↦ s ^ ((x n).getD 0)) =
      fun x ↦ ({y : Option ℕ | y ≠ none}).indicator (fun y ↦ s ^ (y.getD 0)) (x n) from by
      ext x; simp [Set.indicator],
    ← hmap]
  exact hcoord n s (abs_le.mpr hs)

private lemma ae_iff_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {P₀ : Measure (ℕ → Option ℕ)} {Z : ℕ → Ω → Option ℕ}
    (hZ : HasLaw (fun ω n ↦ Z n ω) P₀ P) {p : (ℕ → Option ℕ) → Prop}
    (hp : MeasurableSet {x | p x}) (hp0 : ∀ᵐ x ∂P₀, p x) :
    ∀ᵐ ω ∂P, p (fun n ↦ Z n ω) := by
  rw [ae_iff,
    show {ω | ¬p (fun n ↦ Z n ω)} = (fun ω n ↦ Z n ω) ⁻¹' {x | p x}ᶜ from rfl,
    ← Measure.map_apply_of_aemeasurable hZ.aemeasurable hp.compl, hZ.map_eq]
  exact ae_iff.mp hp0

/-- One-step almost-sure absorption at any state $a$ whose transition kernel under
`ProbabilityTheory.gwDefectiveKernel (μs n)` is $\delta_a$. -/
theorem ae_eq_step_of_dirac (μs : ℕ → Measure ℕ) [∀ n, IsSubProbOffspring (μs n)]
    (a : Option ℕ) (n : ℕ) (hstep : gwDefectiveKernel (μs n) a = Measure.dirac a) :
    ∀ᵐ x ∂(gwVaryingEnvLaw μs (some 1)), x n = a → x (n + 1) = a := by
  rw [ae_iff]
  let S : Set (Option ℕ × Option ℕ) := {p | p.1 = a ∧ p.2 ≠ a}
  have hSm : MeasurableSet S :=
    (measurable_fst (measurableSet_singleton a)).inter
      (measurable_snd (measurableSet_singleton a).compl)
  have hpre : {x : ℕ → Option ℕ | ¬(x n = a → x (n + 1) = a)} =
      (fun x ↦ (x n, x (n + 1))) ⁻¹' S := by ext x; simp [S]
  rw [hpre, ← Measure.map_apply (by fun_prop) hSm, gwVaryingEnvLaw_map_pair,
    Measure.compProd_apply hSm]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
  dsimp only
  by_cases hy : y = a
  · subst hy
    rw [show Prod.mk y ⁻¹' S = ({y} : Set (Option ℕ))ᶜ from by ext z; simp [S], hstep,
      Measure.dirac_apply' _ (measurableSet_singleton y).compl]
    simp
  · rw [show Prod.mk y ⁻¹' S = ∅ from by ext z; simp [S, hy]]
    simp

section ProcessLaws

variable {μs : ℕ → Measure ℕ} [∀ n, IsSubProbOffspring (μs n)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Z : ℕ → Ω → Option ℕ}

/-- Marginal law of coordinate `Z n` under `HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1))
P`. -/
theorem hasLaw_eval (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) (n : ℕ) :
    HasLaw (Z n) ((gwVaryingEnvLaw μs (some 1)).map (fun x : ℕ → Option ℕ ↦ x n)) P :=
  (hasLaw_map (measurable_pi_apply n).aemeasurable).fun_comp hZ

/-- Generating-function identity at generation $n$ for any process $Z$ distributed as
`ProbabilityTheory.gwVaryingEnvLaw μs (some 1)`: for $s \in [-1, 1]$,
$\int_{\{Z_n \ne \Delta\}} s^{Z_n.\mathrm{getD}\; 0}\,\mathrm{d}P =
\mathrm{compPGF}\,(G_{\mu_\cdot})\,n\,(s)$. -/
theorem setIntegral_pow_gwVaryingEnv
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∫ ω in {ω | Z n ω ≠ none}, s ^ ((Z n ω).getD 0) ∂P =
      compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n s := by
  have hres : HasLaw (fun ω k ↦ Z k ω)
      ((gwVaryingEnvLaw μs (some 1)).restrict {x : ℕ → Option ℕ | x n ≠ none})
      (P.restrict {ω | Z n ω ≠ none}) := by
    refine ⟨hZ.aemeasurable.mono_ac Measure.restrict_le_self.absolutelyContinuous, ?_⟩
    rw [show {ω | Z n ω ≠ none} = (fun ω k ↦ Z k ω) ⁻¹' {x : ℕ → Option ℕ | x n ≠ none} from rfl,
      ← Measure.restrict_map_of_aemeasurable hZ.aemeasurable (measurableSet_eval n (· ≠ none)),
      hZ.map_eq]
  rw [← setIntegral_pow_gwVaryingEnvLaw μs n hs]
  exact hres.integral_comp (f := fun x : ℕ → Option ℕ ↦ s ^ ((x n).getD 0))
    ((measurable_getD_pow s).comp (measurable_pi_apply n)).aestronglyMeasurable

/-- Extinction probability at generation $n$:
$P_{\mathbb{R}}(\{Z_n = \mathrm{some}\; 0\}) = \mathrm{compPGF}\,(G_{\mu_\cdot})\,n\,(0)$. -/
theorem measureReal_eq_some_zero_gwVaryingEnv
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) (n : ℕ) :
    P.real {ω | Z n ω = some 0} =
      compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 0 := by
  rw [hZ.measureReal_eq (p := fun x : ℕ → Option ℕ ↦ x n = some 0)
      (measurableSet_eval n (· = some 0)),
    ← setIntegral_pow_gwVaryingEnvLaw μs n ⟨by norm_num, zero_le_one⟩,
    ← integral_indicator (measurableSet_eval n (· ≠ none))]
  have hind : ({x : ℕ → Option ℕ | x n ≠ none}).indicator (fun x ↦ (0 : ℝ) ^ ((x n).getD 0)) =
      ({x : ℕ → Option ℕ | x n = some 0}).indicator 1 := by
    ext x
    cases hx : x n with
    | none => simp [hx]
    | some k => cases k <;> simp [hx]
  rw [hind, integral_indicator_one (measurableSet_eval n (· = some 0))]

/-- Survival-to-generation-$n$ probability:
$P_{\mathbb{R}}(\{Z_n \ne \Delta\}) = \mathrm{compPGF}\,(G_{\mu_\cdot})\,n\,(1)$. -/
theorem measureReal_ne_none_gwVaryingEnv
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) (n : ℕ) :
    P.real {ω | Z n ω ≠ none} =
      compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 := by
  rw [hZ.measureReal_eq (p := fun x : ℕ → Option ℕ ↦ x n ≠ none) (measurableSet_eval n (· ≠ none))]
  simpa using setIntegral_pow_gwVaryingEnvLaw μs n ⟨by norm_num, le_rfl⟩

/-- Cemetery absorption probability at generation $n$:
$P_{\mathbb{R}}(\{Z_n = \Delta\}) = 1 - \mathrm{compPGF}\,(G_{\mu_\cdot})\,n\,(1)$. -/
theorem measureReal_eq_none_gwVaryingEnv
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) (n : ℕ) :
    P.real {ω | Z n ω = none} =
      1 - compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 := by
  have : IsProbabilityMeasure ((gwVaryingEnvLaw μs (some 1)).map (fun x : ℕ → Option ℕ ↦ x n)) :=
    ⟨by rw [Measure.map_apply (measurable_pi_apply n) .univ, Set.preimage_univ, measure_univ]⟩
  rw [(hasLaw_eval hZ n).measureReal_eq Option.measurableSet_none,
    show {y : Option ℕ | y = none} = ({y : Option ℕ | y ≠ none})ᶜ from by ext y; simp,
    probReal_compl_eq_one_sub .of_discrete, ← (hasLaw_eval hZ n).measureReal_eq .of_discrete,
    measureReal_ne_none_gwVaryingEnv hZ n]

/-- Positive-population probability at generation $n$:
$P_{\mathbb{R}}(\{\exists k \ge 1,\, Z_n = \mathrm{some}\; k\}) =
\mathrm{compPGF}\,(G_{\mu_\cdot})\,n\,(1) - \mathrm{compPGF}\,(G_{\mu_\cdot})\,n\,(0)$. -/
theorem measureReal_pos_gwVaryingEnv
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) (n : ℕ) :
    P.real {ω | ∃ k ≥ 1, Z n ω = some k} =
      compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 1 -
        compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) n 0 := by
  let Ypos : Set (Option ℕ) := {y | ∃ k ≥ 1, y = some k}
  have hunion : {y : Option ℕ | y ≠ none} = ({some 0} : Set (Option ℕ)) ∪ Ypos := by
    ext y
    cases y with
    | none => simp [Ypos]
    | some k => cases k <;> simp [Ypos]
  have hdisj : Disjoint ({some 0} : Set (Option ℕ)) Ypos := by
    rw [Set.disjoint_left]
    rintro y hy ⟨k, hk, hxk⟩
    simp only [mem_singleton_iff] at hy
    rw [hy] at hxk
    cases Option.some.inj hxk; omega
  have hYpos_m : MeasurableSet Ypos := .of_discrete
  have hm := measureReal_union (μ := (gwVaryingEnvLaw μs (some 1)).map (fun x ↦ x n))
    hdisj hYpos_m
  rw [← hunion, ← (hasLaw_eval hZ n).measureReal_eq .of_discrete,
    show ({some 0} : Set (Option ℕ)) = {y | y = some 0} from rfl,
    ← (hasLaw_eval hZ n).measureReal_eq (p := fun y : Option ℕ ↦ y = some 0)
      (measurableSet_singleton (some 0)),
    ← (hasLaw_eval hZ n).measureReal_eq (p := fun y ↦ ∃ k ≥ 1, y = some k) hYpos_m] at hm
  rw [measureReal_ne_none_gwVaryingEnv hZ n, measureReal_eq_some_zero_gwVaryingEnv hZ n] at hm
  linarith

private lemma ae_eq_of_le_of_dirac
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) (a : Option ℕ)
    (hstep : ∀ k, gwDefectiveKernel (μs k) a = Measure.dirac a) {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ ω ∂P, Z m ω = a → Z n ω = a := by
  refine ae_iff_transfer hZ (p := fun x : ℕ → Option ℕ ↦ x m = a → x n = a) ?_ ?_
  · rw [show {x : ℕ → Option ℕ | x m = a → x n = a} =
        {x | x m = a}ᶜ ∪ {x | x n = a} from by ext x; simp [imp_iff_not_or]]
    exact (measurableSet_eval m (· = a)).compl.union (measurableSet_eval n (· = a))
  · induction hmn with
    | refl => exact ae_of_all _ fun _ h ↦ h
    | @step k _ ih =>
      filter_upwards [ih, ae_eq_step_of_dirac μs a k (hstep k)] with x hxk hk1 hxm using
        hk1 (hxk hxm)

/-- Almost-sure absorption at $0$: for $m \le n$,
$\forall^\omega\, (Z_m(\omega) = \mathrm{some}\; 0 \implies Z_n(\omega) = \mathrm{some}\; 0)$. -/
theorem ae_eq_some_zero_of_le
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ ω ∂P, Z m ω = some 0 → Z n ω = some 0 :=
  ae_eq_of_le_of_dirac hZ (some 0) (fun k ↦ gwDefectiveKernel_some_zero (μs k)) hmn

/-- Almost-sure absorption at the cemetery state $\Delta$: for $m \le n$,
$\forall^\omega\, (Z_m(\omega) = \Delta \implies Z_n(\omega) = \Delta)$. -/
theorem ae_eq_none_of_le
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) {m n : ℕ} (hmn : m ≤ n) :
    ∀ᵐ ω ∂P, Z m ω = none → Z n ω = none :=
  ae_eq_of_le_of_dirac hZ none (fun k ↦ gwDefectiveKernel_none (μs k)) hmn

/-- When every offspring law $\mu_k$ is a probability measure on $\mathbb{N}$, the process almost
surely never enters the cemetery state `none`. -/
theorem ae_ne_none_of_isProbabilityMeasure
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P)
    (hprob : ∀ k, IsProbabilityMeasure (μs k)) :
    ∀ᵐ ω ∂P, ∀ n, Z n ω ≠ none := by
  have := hZ.isProbabilityMeasure
  rw [ae_all_iff]
  intro n
  have hF1 : ∀ m, compPGF (fun k ↦ TauCeti.Probability.pgf id (μs k)) m 1 = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := hprob m
      rw [compPGF_succ, TauCeti.Probability.pgf_one, probReal_univ, ih]
  have hreal : P.real {ω | Z n ω = none} = 0 := by
    rw [measureReal_eq_none_gwVaryingEnv hZ n, hF1 n, sub_self]
  have hnull : P {ω | Z n ω = none} = 0 := by
    have h0 := hreal
    rw [(hasLaw_eval hZ n).measureReal_eq Option.measurableSet_none,
      Measure.real, ENNReal.toReal_eq_zero_iff] at h0
    rcases h0 with h0 | htop
    · rw [(hasLaw_eval hZ n).measure_eq (p := fun y : Option ℕ ↦ y = none)
        Option.measurableSet_none]
      exact h0
    · exact absurd htop (measure_ne_top _ _)
  exact ae_iff.mpr (by simpa using hnull)

/-- One-step persistence bound at generation $n$ below cutoff $M$:
$P_{\mathbb{R}}(\{(1 \le Z_n \le M) \wedge Z_{n+1} \ne Z_n\}) \le
M\,(1 - \mu_{n,\mathbb{R}}(\{1\}))$. -/
theorem measureReal_ne_of_pos_le
    (hZ : HasLaw (fun ω n ↦ Z n ω) (gwVaryingEnvLaw μs (some 1)) P) (n M : ℕ) :
    P.real {ω | (∃ k, 1 ≤ k ∧ k ≤ M ∧ Z n ω = some k) ∧ Z (n + 1) ω ≠ Z n ω} ≤
      (M : ℝ) * (1 - (μs n).real {1}) := by
  let S : Set (Option ℕ × Option ℕ) :=
    ⋃ k ∈ Finset.Icc 1 M, ({some k} : Set (Option ℕ)) ×ˢ ({some k} : Set (Option ℕ))ᶜ
  have hSm : MeasurableSet S :=
    MeasurableSet.biUnion (Finset.Icc 1 M).countable_toSet fun k _ ↦
      (measurableSet_singleton (some k)).prod (measurableSet_singleton (some k)).compl
  have hS_iff : ∀ p : Option ℕ × Option ℕ,
      p ∈ S ↔ (∃ k, 1 ≤ k ∧ k ≤ M ∧ p.1 = some k) ∧ p.2 ≠ p.1 := by
    intro ⟨a, b⟩
    simp only [S, mem_iUnion, Finset.mem_Icc, mem_prod, mem_singleton_iff, mem_compl_iff]
    exact ⟨fun ⟨k, hk, ha, hb⟩ ↦ ⟨⟨k, hk.1, hk.2, ha⟩, fun h ↦ hb (h.trans ha)⟩,
      fun ⟨⟨k, hk1, hkM, ha⟩, hb⟩ ↦ ⟨k, ⟨hk1, hkM⟩, ha, fun h ↦ hb (h.trans ha.symm)⟩⟩
  let Spath : Set (ℕ → Option ℕ) :=
    {x | (∃ k, 1 ≤ k ∧ k ≤ M ∧ x n = some k) ∧ x (n + 1) ≠ x n}
  have hSpath_eq : Spath = (fun x ↦ (x n, x (n + 1))) ⁻¹' S := by
    ext x; exact (hS_iff (x n, x (n + 1))).symm
  have hSpath_m : MeasurableSet Spath := by
    rw [hSpath_eq]
    exact hSm.preimage ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))
  have hp1_le : (μs n).real {1} ≤ 1 := by
    rw [Measure.real, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ {1})).trans IsSubProbOffspring.univ_le_one)
  have hrhs_nn : 0 ≤ (M : ℝ) * (1 - (μs n).real {1}) :=
    mul_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hp1_le)
  have hmeas_le : gwVaryingEnvLaw μs (some 1) Spath ≤
      ENNReal.ofReal ((M : ℝ) * (1 - (μs n).real {1})) := by
    rw [hSpath_eq, ← Measure.map_apply (by fun_prop) hSm, gwVaryingEnvLaw_map_pair,
      Measure.compProd_apply hSm]
    calc
      ∫⁻ y, gwDefectiveKernel (μs n) y (Prod.mk y ⁻¹' S)
          ∂((gwVaryingEnvLaw μs (some 1)).map (fun x ↦ x n))
          ≤ ∫⁻ _, ENNReal.ofReal ((M : ℝ) * (1 - (μs n).real {1}))
              ∂((gwVaryingEnvLaw μs (some 1)).map (fun x ↦ x n)) := by
        refine lintegral_mono fun y ↦ ?_
        cases y with
        | none =>
          rw [show Prod.mk (none : Option ℕ) ⁻¹' S = ∅ from by ext z; simp [hS_iff]]; simp
        | some k =>
          by_cases hk : 1 ≤ k ∧ k ≤ M
          · have hpre : Prod.mk (some k) ⁻¹' S = ({some k} : Set (Option ℕ))ᶜ := by
              ext z
              simp only [mem_preimage, hS_iff, mem_compl_iff, mem_singleton_iff, Option.some.injEq]
              exact ⟨fun ⟨_, hne⟩ ↦ hne, fun hne ↦ ⟨⟨k, hk.1, hk.2, rfl⟩, hne⟩⟩
            rw [hpre, prob_compl_eq_one_sub (measurableSet_singleton (some k)),
              show 1 - gwDefectiveKernel (μs n) (some k) {some k} =
                ENNReal.ofReal (1 - (gwDefectiveKernel (μs n) (some k)).real {some k}) from by
                rw [ENNReal.ofReal_sub _ measureReal_nonneg, ENNReal.ofReal_one,
                  Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]]
            exact ENNReal.ofReal_le_ofReal ((one_sub_gwDefectiveKernel_real_some_singleton_le
              (μs n) k).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk.2)
                (sub_nonneg.mpr hp1_le)))
          · have hpre : Prod.mk (some k) ⁻¹' S = ∅ := by
              ext z; simp only [mem_preimage, hS_iff, Option.some.injEq, mem_empty_iff_false,
                iff_false]
              rintro ⟨⟨j, hj1, hjM, rfl⟩, _⟩; exact hk ⟨hj1, hjM⟩
            simp [hpre]
      _ = ENNReal.ofReal ((M : ℝ) * (1 - (μs n).real {1})) := by simp
  rw [hZ.measureReal_eq (p := fun x : ℕ → Option ℕ ↦
      (∃ k, 1 ≤ k ∧ k ≤ M ∧ x n = some k) ∧ x (n + 1) ≠ x n) hSpath_m, Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal hrhs_nn)

end ProcessLaws

end VaryingEnvLaw

end ProbabilityTheory
