module

public import PaperLib.Probability.StatisticalMechanics.GibbsExistence
public import PaperLib.Probability.StatisticalMechanics.IsingCorrelation
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Ising DLR Specifications and Graph Nearest-Neighbor Interactions

Finite-volume Dobrushin–Lanford–Ruelle (DLR) specifications for lattice Ising models on countable
spin spaces under standard Lean axioms, together with nearest-neighbor unit-coupling graph
interactions.

## Main declarations (`ProbabilityTheory.*`)

- Effective local fields & boundary splicing: `isingSiteField`, `isingVolEffField`,
  `spliceExtend`, `spliceConfig_spliceExtend`.
- Single-site & finite-volume Ising kernels: `isingSiteKernel`,
  `instIsMarkovKernelIsingSiteKernel`, `isingVolKernel`, `instIsMarkovKernelIsingVolKernel`,
  `integral_isingVolKernel_eq_isingExpect`.
- DLR consistency & Feller properties: `inducedSiteKernel_isingVolKernel_eq`,
  `isBoundaryOnlySiteKernel_isingSiteKernel`, `isBoundaryOnlyVolKernel_isingVolKernel`,
  `isFellerVolKernel_isingVolKernel`, `integral_isingVolKernel_spliceConfig_subset`,
  `exists_isVolDLRCompatible_ising`.
- Nearest-neighbor graph interaction: `graphAdjInteraction`, `graphAdjInteraction_symm`,
  `graphAdjInteraction_nonneg`, `graphAdjInteraction_summable_of_locallyFinite`.
-/

public section

open MeasureTheory Set Filter Finset Matrix Topology
open scoped ENNReal Topology

namespace ProbabilityTheory

section IsingSpecification

variable {I : Type*}

/-- Effective single-site local field $h_i + \sum_{j \ne i} J_{i, j} s(\xi_j)$ experienced by site
$i$ under boundary configuration $\xi$. -/
@[expose] noncomputable def isingSiteField [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ) (i : I)
    (ξ : I → Bool) : ℝ :=
  h i + ∑' j : I, if j = i then 0 else J i j * isingSpin (ξ j)

/-- Definitional unfolding of `isingSiteField`. -/
theorem isingSiteField_def [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ) (i : I) :
    isingSiteField J h i =
      fun ξ ↦ h i + ∑' j : I, if j = i then 0 else J i j * isingSpin (ξ j) := rfl

/-- Pointwise evaluation of `isingSiteField`. -/
@[simp, grind =] theorem isingSiteField_apply [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ)
    (i : I) (ξ : I → Bool) :
    isingSiteField J h i ξ = h i + ∑' j : I, if j = i then 0 else J i j * isingSpin (ξ j) := rfl

/-- Effective external field inside finite volume $\Lambda$ induced by exterior configuration
$\xi$: $h_u + \sum_{v \notin \Lambda} J_{u, v} s(\xi_v)$. -/
@[expose] noncomputable def isingVolEffField [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ)
    (Λ : Finset I) (ξ : I → Bool) (u : Λ) : ℝ :=
  h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ v)

/-- Definitional unfolding of `isingVolEffField`. -/
theorem isingVolEffField_def [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ) (Λ : Finset I) :
    isingVolEffField J h Λ =
      fun ξ u ↦ h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ v) := rfl

/-- Pointwise evaluation of `isingVolEffField`. -/
@[simp, grind =] theorem isingVolEffField_apply [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ)
    (Λ : Finset I) (ξ : I → Bool) (u : Λ) :
    isingVolEffField J h Λ ξ u =
      h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ v) := rfl

/-- Extension of an interior configuration $\sigma : \Lambda \to \mathrm{Bool}$ by exterior boundary
values $\xi : I \to \mathrm{Bool}$. -/
@[expose] def spliceExtend [DecidableEq I] (Λ : Finset I) (σ : Λ → Bool) (ξ : I → Bool) :
    I → Bool :=
  fun k ↦ if hk : k ∈ Λ then σ ⟨k, hk⟩ else ξ k

/-- Definitional unfolding of `spliceExtend`. -/
theorem spliceExtend_def [DecidableEq I] (Λ : Finset I) (σ : Λ → Bool) :
    spliceExtend Λ σ = fun ξ k ↦ if hk : k ∈ Λ then σ ⟨k, hk⟩ else ξ k := rfl

/-- Evaluating `spliceExtend` inside $\Lambda$ returns the interior spin $\sigma$. -/
@[simp, grind =] theorem spliceExtend_of_mem [DecidableEq I] {Λ : Finset I} (σ : Λ → Bool)
    (ξ : I → Bool) {k : I} (hk : k ∈ Λ) :
    spliceExtend Λ σ ξ k = σ ⟨k, hk⟩ := by
  simp [spliceExtend_def, hk]

/-- Evaluating `spliceExtend` outside $\Lambda$ returns the boundary spin $\xi$. -/
@[simp, grind =] theorem spliceExtend_of_notMem [DecidableEq I] {Λ : Finset I} (σ : Λ → Bool)
    (ξ : I → Bool) {k : I} (hk : k ∉ Λ) :
    spliceExtend Λ σ ξ k = ξ k := by
  simp [spliceExtend_def, hk]

/-- Splicing `spliceExtend Λ σ ξ` with `ξ` on `Λ` leaves `spliceExtend Λ σ ξ` unchanged. -/
@[simp, grind =] theorem spliceConfig_spliceExtend [DecidableEq I] (Λ : Finset I) (σ : Λ → Bool)
    (ξ : I → Bool) : spliceConfig Λ (spliceExtend Λ σ ξ) ξ = spliceExtend Λ σ ξ := by
  ext k; by_cases hk : k ∈ Λ <;> simp [hk]

private lemma continuous_isingSiteField [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ) (i : I)
    (hJ : Summable (fun j ↦ |J i j|)) : Continuous (isingSiteField J h i) := by
  rw [isingSiteField_def]
  refine continuous_const.add (continuous_tsum (u := fun j ↦ |J i j|) (fun j ↦ ?_) hJ
    fun j ξ ↦ by by_cases hji : j = i <;> simp [hji, abs_isingSpin])
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]; exact continuous_const
  · simp only [hji, ↓reduceIte]
    exact continuous_const.mul ((continuous_of_discreteTopology (f := isingSpin)).comp
      (continuous_apply j))

private lemma measurable_isingSiteField [Countable I] [DecidableEq I] (J : I → I → ℝ)
    (h : I → ℝ) (i : I) : Measurable (isingSiteField J h i) := by
  by_cases hJ : Summable (fun j ↦ |J i j|)
  · exact (continuous_isingSiteField J h i hJ).measurable
  · rw [show isingSiteField J h i = fun _ ↦ h i from funext fun ξ ↦ by
      have hns : ¬Summable fun j : I ↦ if j = i then 0 else J i j * isingSpin (ξ j) := fun hs ↦
        hJ (({i} : Finset I).summable_compl_iff.mp ((({i} : Finset I).summable_compl_iff.mpr
          hs.abs).congr fun j ↦ by
            have hj : j.1 ≠ i := by simpa using j.2
            simp [hj, abs_mul, abs_isingSpin]))
      rw [isingSiteField_apply, tsum_eq_zero_of_not_summable hns, add_zero]]
    exact measurable_const

private lemma continuous_isingVolEffField [DecidableEq I] (J : I → I → ℝ) (h : I → ℝ)
    (Λ : Finset I) (u : Λ) (hJ : Summable (fun v ↦ |J u.1 v|)) :
    Continuous (fun ξ ↦ isingVolEffField J h Λ ξ u) := by
  simp_rw [isingVolEffField_apply]
  refine continuous_const.add (continuous_tsum (u := fun v ↦ |J u.1 v|) (fun v ↦ ?_) hJ
    fun v ξ ↦ by by_cases hv : v ∈ Λ <;> simp [hv, abs_isingSpin])
  by_cases hv : v ∈ Λ
  · simp only [hv, ↓reduceIte]; exact continuous_const
  · simp only [hv, ↓reduceIte]
    exact continuous_const.mul ((continuous_of_discreteTopology (f := isingSpin)).comp
      (continuous_apply v))

private lemma measurable_isingVolEffField [Countable I] [DecidableEq I] (J : I → I → ℝ)
    (h : I → ℝ) (Λ : Finset I) (u : Λ) : Measurable (fun ξ ↦ isingVolEffField J h Λ ξ u) := by
  by_cases hJ : Summable (fun v ↦ |J u.1 v|)
  · exact (continuous_isingVolEffField J h Λ u hJ).measurable
  · rw [show (fun ξ ↦ isingVolEffField J h Λ ξ u) = fun _ ↦ h u.1 from funext fun ξ ↦ by
      have hns : ¬Summable fun v : I ↦ if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ v) := fun hs ↦
        hJ (Λ.summable_compl_iff.mp ((Λ.summable_compl_iff.mpr hs.abs).congr fun v ↦ by
          have hv : v.1 ∉ Λ := v.2; simp [hv, abs_mul, abs_isingSpin]))
      rw [isingVolEffField_apply, tsum_eq_zero_of_not_summable hns, add_zero]]
    exact measurable_const

private lemma measurable_isingSiteMeasure [Countable I] [DecidableEq I] (β : ℝ) (J : I → I → ℝ)
    (h : I → ℝ) (i : I) : Measurable fun ξ ↦
      latticeGibbsMeasure (fun b : Bool ↦ Real.exp (β * isingSiteField J h i ξ * isingSpin b)) := by
  classical
  refine Measure.measurable_measure.mpr fun s _ ↦ ?_
  have hm_w (b : Bool) : Measurable fun ξ ↦ Real.exp (β * isingSiteField J h i ξ * isingSpin b) :=
    ((measurable_const.mul (measurable_isingSiteField J h i)).mul measurable_const).exp
  have hm_Z := Finset.measurable_sum Finset.univ fun b _ ↦ hm_w b
  rw [show (fun ξ ↦ latticeGibbsMeasure
        (fun b : Bool ↦ Real.exp (β * isingSiteField J h i ξ * isingSpin b)) s) =
      fun ξ ↦ ∑ b : Bool, if b ∈ s then ENNReal.ofReal
        (Real.exp (β * isingSiteField J h i ξ * isingSpin b) /
          ∑ c : Bool, Real.exp (β * isingSiteField J h i ξ * isingSpin c)) else 0 from
      funext fun ξ ↦ by
        simp only [latticeGibbsMeasure_def, sum_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
        exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ s <;> simp [hb]]
  exact Finset.measurable_sum Finset.univ fun b _ ↦
    if hb : b ∈ s then by simp only [hb, ↓reduceIte]; exact ((hm_w b).div hm_Z).ennreal_ofReal
    else by simp only [hb, ↓reduceIte]; exact measurable_const

/-- Single-site Ising DLR Gibbs kernel $\pi_i^{\beta, J, h}(\xi, \cdot)$ on `Bool`. -/
noncomputable def isingSiteKernel [Countable I] [DecidableEq I] (β : ℝ) (J : I → I → ℝ)
    (h : I → ℝ) (i : I) : Kernel (I → Bool) Bool where
  toFun ξ :=
    latticeGibbsMeasure (fun b : Bool ↦ Real.exp (β * isingSiteField J h i ξ * isingSpin b))
  measurable' := measurable_isingSiteMeasure β J h i

/-- Definitional evaluation of `isingSiteKernel`. -/
@[simp, grind =] theorem isingSiteKernel_apply [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) (i : I) (ξ : I → Bool) :
    isingSiteKernel β J h i ξ =
      latticeGibbsMeasure (fun b : Bool ↦ Real.exp (β * isingSiteField J h i ξ * isingSpin b)) :=
  (rfl)

/-- Every single-site Ising kernel `isingSiteKernel` is a Markov kernel. -/
instance instIsMarkovKernelIsingSiteKernel [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) (i : I) : IsMarkovKernel (isingSiteKernel β J h i) where
  isProbabilityMeasure ξ := by
    rw [isingSiteKernel_apply]
    exact isProbabilityMeasure_latticeGibbsMeasure (fun b ↦ (Real.exp_pos _).le)
      (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty)

private lemma measurable_spliceExtend [DecidableEq I] (Λ : Finset I) (σ : Λ → Bool) :
    Measurable fun ξ : I → Bool ↦ spliceExtend Λ σ ξ :=
  measurable_pi_iff.mpr fun k ↦ if hk : k ∈ Λ then by
      simp only [spliceExtend_of_mem _ _ hk]; exact measurable_const
    else by simp only [spliceExtend_of_notMem _ _ hk]; exact measurable_pi_apply k

private lemma measurable_isingVolMeasure [Countable I] [DecidableEq I] (β : ℝ) (J : I → I → ℝ)
    (h : I → ℝ) (Λ : Finset I) : Measurable fun ξ ↦
      (isingGibbsMeasure β (Matrix.of fun u v : Λ ↦ J u.1 v.1)
        (isingVolEffField J h Λ ξ)).map (fun σ ↦ spliceExtend Λ σ ξ) := by
  classical
  let _ : Fintype (Λ → Bool) := Fintype.ofFinite (Λ → Bool)
  let JΛ : Matrix Λ Λ ℝ := Matrix.of fun u v : Λ ↦ J u.1 v.1
  refine Measure.measurable_measure.mpr fun s hs ↦ ?_
  have hm_w (σ : Λ → Bool) :
      Measurable fun ξ ↦ isingBoltzmannWeight β JΛ (isingVolEffField J h Λ ξ) σ := by
    simp only [isingBoltzmannWeight_def, isingHamiltonian_def]
    exact (measurable_const.mul (measurable_const.sub (Finset.measurable_sum Finset.univ fun u _ ↦
      (measurable_isingVolEffField J h Λ u).mul measurable_const))).exp
  have hm_Z : Measurable fun ξ ↦ isingPartition β JΛ (isingVolEffField J h Λ ξ) := by
    simp only [isingPartition_def]; exact Finset.measurable_sum Finset.univ fun σ _ ↦ hm_w σ
  rw [show (fun ξ ↦ ((isingGibbsMeasure β JΛ (isingVolEffField J h Λ ξ)).map
          (fun σ ↦ spliceExtend Λ σ ξ)) s) = fun ξ ↦
      ∑ σ : Λ → Bool, if spliceExtend Λ σ ξ ∈ s then ENNReal.ofReal
        (isingBoltzmannWeight β JΛ (isingVolEffField J h Λ ξ) σ /
          isingPartition β JΛ (isingVolEffField J h Λ ξ)) else 0 from funext fun ξ ↦ by
    rw [Measure.map_apply (measurable_of_finite _) hs]
    let F : Finset (Λ → Bool) := Finset.univ.filter fun σ : Λ → Bool ↦ spliceExtend Λ σ ξ ∈ s
    rw [show (fun σ : Λ → Bool ↦ spliceExtend Λ σ ξ) ⁻¹' s = (F : Set (Λ → Bool)) by
        ext σ; simp [F],
      show (F : Set (Λ → Bool)) = ⋃ σ ∈ F, ({σ} : Set (Λ → Bool)) by ext σ; simp,
      measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
        (fun σ _ ↦ measurableSet_singleton σ)]
    simp_rw [isingGibbsMeasure_singleton, F]; rw [← Finset.sum_filter]]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    Measurable.ite (hs.preimage (measurable_spliceExtend Λ σ))
      ((hm_w σ).div hm_Z).ennreal_ofReal measurable_const

/-- Finite-volume Ising DLR Gibbs specification $\gamma_\Lambda^{\beta, J, h}(\xi, \cdot)$ on
$I \to \mathrm{Bool}$. -/
noncomputable def isingVolKernel [Countable I] [DecidableEq I] (β : ℝ) (J : I → I → ℝ)
    (h : I → ℝ) (Λ : Finset I) : Kernel (I → Bool) (I → Bool) where
  toFun ξ := (isingGibbsMeasure β (Matrix.of fun u v : Λ ↦ J u.1 v.1)
    (isingVolEffField J h Λ ξ)).map (fun σ ↦ spliceExtend Λ σ ξ)
  measurable' := measurable_isingVolMeasure β J h Λ

/-- Definitional unfolding of `isingVolKernel`. -/
theorem isingVolKernel_def [Countable I] [DecidableEq I] (β : ℝ) (J : I → I → ℝ) (h : I → ℝ)
    (Λ : Finset I) : isingVolKernel β J h Λ = fun ξ ↦
      (isingGibbsMeasure β (Matrix.of fun u v : Λ ↦ J u.1 v.1)
        (isingVolEffField J h Λ ξ)).map (fun σ ↦ spliceExtend Λ σ ξ) :=
  (rfl)

/-- Pointwise evaluation of `isingVolKernel`. -/
@[simp, grind =] theorem isingVolKernel_apply [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) (Λ : Finset I) (ξ : I → Bool) :
    isingVolKernel β J h Λ ξ = (isingGibbsMeasure β (Matrix.of fun u v : Λ ↦ J u.1 v.1)
      (isingVolEffField J h Λ ξ)).map (fun σ ↦ spliceExtend Λ σ ξ) :=
  (rfl)

/-- Every finite-volume Ising kernel `isingVolKernel` is a Markov kernel. -/
instance instIsMarkovKernelIsingVolKernel [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) (Λ : Finset I) : IsMarkovKernel (isingVolKernel β J h Λ) where
  isProbabilityMeasure ξ := by
    rw [isingVolKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
      inferInstance

/-- Integration against `isingVolKernel β J h Λ ξ` reduces to `isingExpect` on `Λ → Bool`. -/
theorem integral_isingVolKernel_eq_isingExpect [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) (Λ : Finset I) (ξ : I → Bool) (f : (I → Bool) → ℝ) :
    ∫ ω, f ω ∂(isingVolKernel β J h Λ ξ) =
      isingExpect β (Matrix.of fun u v : Λ ↦ J u.1 v.1) (isingVolEffField J h Λ ξ)
        (fun σ ↦ f (spliceExtend Λ σ ξ)) := by
  classical
  let _ : Fintype (Λ → Bool) := Fintype.ofFinite (Λ → Bool)
  let JΛ : Matrix Λ Λ ℝ := Matrix.of fun u v : Λ ↦ J u.1 v.1
  let φ : (Λ → Bool) → (I → Bool) := fun σ ↦ spliceExtend Λ σ ξ
  have hφ : Measurable φ := measurable_of_finite φ
  rw [show isingVolKernel β J h Λ ξ = ∑ σ : Λ → Bool,
        ENNReal.ofReal (isingBoltzmannWeight β JΛ (isingVolEffField J h Λ ξ) σ /
          isingPartition β JΛ (isingVolEffField J h Λ ξ)) • Measure.dirac (φ σ) by
    rw [isingVolKernel_apply, isingGibbsMeasure_def, latticeGibbsMeasure_def,
      Measure.map_finset_sum' hφ.aemeasurable]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Measure.map_smul, Measure.map_dirac' hφ]
    · simp only [isingPartition_def]; rfl
    · exact hφ.aemeasurable,
    integral_finsetSum_measure fun σ _ ↦
      (integrable_dirac (by simp : ‖f (φ σ)‖ₑ < ⊤)).smul_measure ENNReal.ofReal_ne_top]
  simp_rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (isingBoltzmannWeight_pos _ _ _ _).le
      (isingPartition_pos _ _ _).le),
    smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, isingExpect_eq_sum]; rfl

/-- The single-site marginal `inducedSiteKernel (isingVolKernel β J h) i` coincides with
`isingSiteKernel β J h i`. -/
theorem inducedSiteKernel_isingVolKernel_eq [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) (i : I) :
    inducedSiteKernel (isingVolKernel β J h) i = isingSiteKernel β J h i := by
  ext ξ s _
  have hmap : inducedSiteKernel (isingVolKernel β J h) i ξ =
      (isingGibbsMeasure β (Matrix.of fun u v : ({i} : Finset I) ↦ J u.1 v.1)
        (isingVolEffField J h {i} ξ)).map
          (fun σ : ({i} : Finset I) → Bool ↦ σ ⟨i, Finset.mem_singleton_self i⟩) := by
    rw [inducedSiteKernel_apply, isingVolKernel_apply,
      Measure.map_map (measurable_pi_apply i) (measurable_of_finite _)]
    congr 1; ext σ; simp
  rw [hmap, isingSiteKernel_apply]; refine congrArg (· s) (Measure.ext_of_singleton fun b ↦ ?_)
  have heq : (fun σ : ({i} : Finset I) → Bool ↦ σ ⟨i, Finset.mem_singleton_self i⟩) ⁻¹'
      ({b} : Set Bool) = ({fun _ ↦ b} : Set (({i} : Finset I) → Bool)) := by
    ext σ; simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Subtype.forall]
    exact ⟨fun hσ k hk ↦ (Finset.mem_singleton.mp hk) ▸ hσ,
      fun hσ ↦ hσ i (Finset.mem_singleton_self i)⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b), heq,
    isingGibbsMeasure_singleton]
  have hfield : isingVolEffField J h {i} ξ ⟨i, Finset.mem_singleton_self i⟩ =
      isingSiteField J h i ξ := by simp [isingVolEffField_apply, isingSiteField_apply]
  let C : ℝ := Real.exp ((β / 2) * J i i)
  have hw (c : Bool) : isingBoltzmannWeight β (Matrix.of fun u v : ({i} : Finset I) ↦ J u.1 v.1)
        (isingVolEffField J h {i} ξ) (fun _ ↦ c) =
      C * Real.exp (β * isingSiteField J h i ξ * isingSpin c) := by
    rw [isingBoltzmannWeight_def, isingHamiltonian_def]
    simp only [Finset.univ_unique, Finset.sum_singleton, Matrix.of_apply,
      show (default : ↥({i} : Finset I)) = ⟨i, Finset.mem_singleton_self i⟩ from
        Subsingleton.elim _ _, hfield, mul_assoc (J i i)]
    rw [← sq, isingSpin_sq, mul_one, show -β * (-(1 / 2 : ℝ) * J i i -
      isingSiteField J h i ξ * isingSpin c) =
        (β / 2) * J i i + β * isingSiteField J h i ξ * isingSpin c by ring, Real.exp_add]
  let _ : Fintype (({i} : Finset I) → Bool) := Fintype.ofFinite _
  let e : Bool ≃ (({i} : Finset I) → Bool) :=
    ⟨fun c _ ↦ c, fun σ ↦ σ ⟨i, Finset.mem_singleton_self i⟩, fun _ ↦ rfl,
      fun σ ↦ by ext ⟨k, hk⟩; rcases Finset.mem_singleton.mp hk with rfl; rfl⟩
  have hZ : isingPartition β (Matrix.of fun u v : ({i} : Finset I) ↦ J u.1 v.1)
        (isingVolEffField J h {i} ξ) =
      C * ∑ c : Bool, Real.exp (β * isingSiteField J h i ξ * isingSpin c) := by
    rw [isingPartition_def, ← Equiv.sum_comp e]; simp_rw [e, Equiv.coe_fn_mk, hw, ← Finset.mul_sum]
  let _ := isProbabilityMeasure_latticeGibbsMeasure
    (fun c : Bool ↦ (Real.exp_pos (β * isingSiteField J h i ξ * isingSpin c)).le)
    (Finset.sum_pos (fun c _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  have hreal := latticeGibbsMeasure_real_apply
    (fun c : Bool ↦ (Real.exp_pos (β * isingSiteField J h i ξ * isingSpin c)).le) {b}
  rw [measureReal_def] at hreal
  rw [hw b, hZ, mul_div_mul_left _ _ (Real.exp_pos _).ne',
    ← ENNReal.ofReal_toReal (measure_ne_top _ {b}), hreal]; simp

/-- `isingSiteKernel β J h` depends only on coordinates outside site `i`. -/
theorem isBoundaryOnlySiteKernel_isingSiteKernel [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) : IsBoundaryOnlySiteKernel (isingSiteKernel β J h) := by
  rw [isBoundaryOnlySiteKernel_iff]; intro i η ζ heq
  rw [isingSiteKernel_apply, isingSiteKernel_apply, show isingSiteField J h i η =
      isingSiteField J h i ζ by
    simp only [isingSiteField_apply]; congr 1
    exact tsum_congr fun j ↦ by by_cases hji : j = i <;> simp [hji, heq j]]

/-- `isingVolKernel β J h` depends only on coordinates outside finite volume `Λ`. -/
theorem isBoundaryOnlyVolKernel_isingVolKernel [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (h : I → ℝ) : IsBoundaryOnlyVolKernel (isingVolKernel β J h) := by
  rw [isBoundaryOnlyVolKernel_iff]; intro Λ η ζ heq
  simp [isingVolKernel_apply,
    show isingVolEffField J h Λ η = isingVolEffField J h Λ ζ from funext fun u ↦ by
      simp only [isingVolEffField_apply]; congr 1
      exact tsum_congr fun v ↦ by by_cases hv : v ∈ Λ <;> simp [hv, heq v],
    show (fun σ : Λ → Bool ↦ spliceExtend Λ σ η) = fun σ : Λ → Bool ↦ spliceExtend Λ σ ζ from
      funext fun σ ↦ funext fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk, heq k]]

/-- For an absolutely summable interaction $J$, `isingVolKernel β J h` satisfies the Feller
property `IsFellerVolKernel`. -/
theorem isFellerVolKernel_isingVolKernel [Countable I] [DecidableEq I] (β : ℝ)
    (J : I → I → ℝ) (hJ : ∀ i, Summable (fun j ↦ |J i j|)) (h : I → ℝ) :
    IsFellerVolKernel (isingVolKernel β J h) := by
  rw [isFellerVolKernel_iff]; intro Γ f
  let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
  let JΓ : Matrix Γ Γ ℝ := Matrix.of fun u v : Γ ↦ J u.1 v.1
  simp_rw [show ∀ ξ, ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(isingVolKernel β J h Γ ξ) =
      (∑ σ : Γ → Bool, isingBoltzmannWeight β JΓ (isingVolEffField J h Γ ξ) σ *
        f (spliceExtend Γ σ ξ)) / isingPartition β JΓ (isingVolEffField J h Γ ξ) from fun ξ ↦ by
    rw [integral_isingVolKernel_eq_isingExpect]; simp_rw [spliceConfig_spliceExtend]
    rw [isingExpect_eq_sum]]
  have hc_w (σ : Γ → Bool) : Continuous fun ξ ↦
      isingBoltzmannWeight β JΓ (isingVolEffField J h Γ ξ) σ := by
    simp only [isingBoltzmannWeight_def, isingHamiltonian_def]
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
      (continuous_finsetSum Finset.univ fun u _ ↦
        (continuous_isingVolEffField J h Γ u (hJ u.1)).mul continuous_const)))
  refine Continuous.div (continuous_finsetSum Finset.univ fun σ _ ↦
      (hc_w σ).mul (f.continuous.comp (continuous_pi fun k ↦ if hk : k ∈ Γ then by
        simp only [spliceExtend_of_mem _ _ hk]; exact continuous_const
      else by simp only [spliceExtend_of_notMem _ _ hk]; exact continuous_apply k)))
    (by simp only [isingPartition_def]; exact continuous_finsetSum Finset.univ fun σ _ ↦ hc_w σ)
    (fun ξ ↦ (isingPartition_pos β JΓ _).ne')

private def splitVolConfigEquiv [DecidableEq I] {Γ Λ : Finset I} (hΓΛ : Γ ⊆ Λ) :
    (Λ → Bool) ≃ (Γ → Bool) × (↥(Λ \ Γ) → Bool) where
  toFun σ := (fun u ↦ σ ⟨u.1, hΓΛ u.2⟩, fun v ↦ σ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩)
  invFun p u := if hu : u.1 ∈ Γ then p.1 ⟨u.1, hu⟩ else p.2 ⟨u.1, Finset.mem_sdiff.mpr ⟨u.2, hu⟩⟩
  left_inv σ := by ext ⟨k, hk⟩; by_cases hkΓ : k ∈ Γ <;> simp [hkΓ]
  right_inv p := Prod.ext (funext fun u ↦ by simp [u.2])
    (funext fun u ↦ by simp [(Finset.mem_sdiff.mp u.2).2])

private lemma spliceExtend_splitVolConfig [DecidableEq I] {Γ Λ : Finset I} (hΓΛ : Γ ⊆ Λ)
    (τ : Γ → Bool) (ρ : ↥(Λ \ Γ) → Bool) (ξ₀ : I → Bool) :
    spliceExtend Λ ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) ξ₀ =
      spliceExtend Γ τ (spliceExtend (Λ \ Γ) ρ ξ₀) := by
  ext k; by_cases hkΓ : k ∈ Γ
  · simp [hΓΛ hkΓ, hkΓ, splitVolConfigEquiv]
  · by_cases hkΛ : k ∈ Λ
    · simp [hkΛ, hkΓ, Finset.mem_sdiff.mpr ⟨hkΛ, hkΓ⟩, splitVolConfigEquiv]
    · simp [hkΛ, hkΓ, show k ∉ Λ \ Γ from fun h ↦ hkΛ (Finset.mem_sdiff.mp h).1]

private lemma isingBoltzmannWeight_splitVolConfig [DecidableEq I] (β : ℝ) {J : I → I → ℝ}
    (hJ_symm : ∀ i j, J i j = J j i) (hJ_summ : ∀ i, Summable (fun j ↦ |J i j|))
    (h : I → ℝ) {Γ Λ : Finset I} (hΓΛ : Γ ⊆ Λ) (ξ₀ : I → Bool) (τ : Γ → Bool)
    (ρ : ↥(Λ \ Γ) → Bool) :
    isingBoltzmannWeight β (Matrix.of fun u v : Λ ↦ J u.1 v.1) (isingVolEffField J h Λ ξ₀)
        ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) =
      isingBoltzmannWeight β (Matrix.of fun u v : Γ ↦ J u.1 v.1)
          (isingVolEffField J h Γ (spliceExtend (Λ \ Γ) ρ ξ₀)) τ *
        Real.exp (β * ((1 / 2 : ℝ) * ∑ u : ↥(Λ \ Γ), ∑ v : ↥(Λ \ Γ),
            J u.1 v.1 * isingSpin (ρ u) * isingSpin (ρ v) +
          ∑ u : ↥(Λ \ Γ), (h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v)) *
            isingSpin (ρ u))) := by
  classical
  let η₀ := spliceExtend (Λ \ Γ) ρ ξ₀; let η := spliceExtend Γ τ η₀
  have hs_Λ (u : Λ) :
      isingSpin (((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) u) = isingSpin (η u.1) := by
    rw [← spliceExtend_of_mem ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) ξ₀ u.2,
      spliceExtend_splitVolConfig hΓΛ τ ρ ξ₀]
  have hs_Γ (u : Γ) : isingSpin (τ u) = isingSpin (η u.1) := by simp [η]
  have hs_Δ (u : ↥(Λ \ Γ)) : isingSpin (ρ u) = isingSpin (η u.1) := by
    simp [η, η₀, (Finset.mem_sdiff.mp u.2).2]
  have hfield_Γ (u : Γ) : isingVolEffField J h Γ η₀ u =
      (h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v)) +
        ∑ v ∈ Λ \ Γ, J u.1 v * isingSpin (η v) := by
    rw [isingVolEffField_apply]
    have hs (p : I → Prop) [DecidablePred p] :
        Summable (fun v : I ↦ if p v then 0 else J u.1 v * isingSpin (η₀ v)) :=
      Summable.of_norm_bounded (hJ_summ u.1) fun v ↦ by
        by_cases hv : p v <;> simp [hv, Real.norm_eq_abs, abs_isingSpin]
    rw [← (hs (· ∈ Γ)).sum_add_tsum_compl (s := Λ \ Γ),
      show (∑ v ∈ Λ \ Γ, if v ∈ Γ then 0 else J u.1 v * isingSpin (η₀ v)) =
        ∑ v ∈ Λ \ Γ, J u.1 v * isingSpin (η v) from
        Finset.sum_congr rfl fun v hv ↦ by simp [η, η₀, (Finset.mem_sdiff.mp hv).2],
      show (∑' v : ↥((Λ \ Γ : Finset I) : Set I)ᶜ,
          if v.1 ∈ Γ then 0 else J u.1 v.1 * isingSpin (η₀ v.1)) =
        ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v) by
        rw [show (∑' v : ↥((Λ \ Γ : Finset I) : Set I)ᶜ,
              if v.1 ∈ Γ then 0 else J u.1 v.1 * isingSpin (η₀ v.1)) =
            ∑' v : I, if v ∈ Λ \ Γ then 0 else if v ∈ Γ then 0 else J u.1 v * isingSpin (η₀ v) by
          rw [← (Summable.of_norm_bounded (hJ_summ u.1) fun v ↦ by
              by_cases h1 : v ∈ Λ \ Γ <;> by_cases h2 : v ∈ Γ <;>
                simp [h1, h2, Real.norm_eq_abs, abs_isingSpin]).sum_add_tsum_compl (s := Λ \ Γ),
            Finset.sum_eq_zero (fun v hv ↦ by simp [hv]), zero_add]
          exact tsum_congr fun v ↦ by simp [show v.1 ∉ Λ \ Γ from v.2]]
        refine tsum_congr fun v ↦ ?_; by_cases hvΛ : v ∈ Λ <;> by_cases hvΓ : v ∈ Γ
        · simp [hvΛ, hvΓ, show v ∉ Λ \ Γ from fun h ↦ (Finset.mem_sdiff.mp h).2 hvΓ]
        · simp [hvΛ, Finset.mem_sdiff.mpr ⟨hvΛ, hvΓ⟩]
        · exact absurd (hΓΛ hvΓ) hvΛ
        · simp [hvΛ, hvΓ, η₀, show v ∉ Λ \ Γ from fun h ↦ hvΛ (Finset.mem_sdiff.mp h).1]]; ring
  rw [isingBoltzmannWeight_def, isingBoltzmannWeight_def, ← Real.exp_add]; congr 1
  simp only [isingHamiltonian_def, Matrix.of_apply, hs_Λ, hs_Γ, hs_Δ]
  have hsum_eq (g : I → ℝ) : (∑ u : Λ, g u.1) = (∑ u : Γ, g u.1) + ∑ u : ↥(Λ \ Γ), g u.1 := by
    rw [Finset.sum_coe_sort Λ g, Finset.sum_coe_sort Γ g, Finset.sum_coe_sort (Λ \ Γ) g,
      ← Finset.sum_sdiff hΓΛ, add_comm]
  have hquad : (∑ u : Λ, ∑ v : Λ, J u.1 v.1 * isingSpin (η u.1) * isingSpin (η v.1)) =
      (∑ u : Γ, ∑ v : Γ, J u.1 v.1 * isingSpin (η u.1) * isingSpin (η v.1)) +
        (∑ u : ↥(Λ \ Γ), ∑ v : ↥(Λ \ Γ), J u.1 v.1 * isingSpin (η u.1) * isingSpin (η v.1)) +
        2 * ∑ u : Γ, ∑ v ∈ Λ \ Γ, J u.1 v * isingSpin (η u.1) * isingSpin (η v) := by
    rw [hsum_eq fun u ↦ ∑ v : Λ, J u v.1 * isingSpin (η u) * isingSpin (η v.1)]
    simp_rw [fun u : I ↦ hsum_eq fun v ↦ J u v * isingSpin (η u) * isingSpin (η v),
      Finset.sum_add_distrib]
    have hcross : (∑ u : ↥(Λ \ Γ), ∑ v : Γ, J u.1 v.1 * isingSpin (η u.1) * isingSpin (η v.1)) =
        ∑ u : Γ, ∑ v ∈ Λ \ Γ, J u.1 v * isingSpin (η u.1) * isingSpin (η v) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_coe_sort (Λ \ Γ) (fun v ↦ J v u.1 * isingSpin (η v) * isingSpin (η u.1))]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hJ_symm v u.1]; ring
    have hsame : (∑ u : Γ, ∑ v : ↥(Λ \ Γ), J u.1 v.1 * isingSpin (η u.1) * isingSpin (η v.1)) =
        ∑ u : Γ, ∑ v ∈ Λ \ Γ, J u.1 v * isingSpin (η u.1) * isingSpin (η v) :=
      Finset.sum_congr rfl fun u _ ↦ Finset.sum_coe_sort (Λ \ Γ)
        (fun v ↦ J u.1 v * isingSpin (η u.1) * isingSpin (η v))
    rw [hcross, hsame]; ring
  have hlin : (∑ u : Λ, isingVolEffField J h Λ ξ₀ u * isingSpin (η u.1)) =
      (∑ u : Γ, isingVolEffField J h Γ η₀ u * isingSpin (η u.1)) -
        (∑ u : Γ, ∑ v ∈ Λ \ Γ, J u.1 v * isingSpin (η u.1) * isingSpin (η v)) +
        ∑ u : ↥(Λ \ Γ), (h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v)) *
          isingSpin (η u.1) := by
    have h1 : (∑ u : Λ, isingVolEffField J h Λ ξ₀ u * isingSpin (η u.1)) =
        (∑ u : Γ, (h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v)) *
            isingSpin (η u.1)) +
          ∑ u : ↥(Λ \ Γ), (h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v)) *
            isingSpin (η u.1) := by
      simpa only [isingVolEffField_apply] using hsum_eq fun u ↦
        (h u + ∑' v : I, if v ∈ Λ then 0 else J u v * isingSpin (ξ₀ v)) * isingSpin (η u)
    have h2 : (∑ u : Γ, isingVolEffField J h Γ η₀ u * isingSpin (η u.1)) =
        (∑ u : Γ, (h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v)) *
            isingSpin (η u.1)) +
          ∑ u : Γ, ∑ v ∈ Λ \ Γ, J u.1 v * isingSpin (η u.1) * isingSpin (η v) := by
      simp_rw [hfield_Γ, add_mul, Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    linarith [h1, h2]
  rw [hquad, hlin]; ring

/-- Exact finite-volume DLR consistency of `isingVolKernel` for nested volumes $\Gamma \subseteq
\Lambda$. -/
theorem integral_isingVolKernel_spliceConfig_subset [Countable I] [DecidableEq I] (β : ℝ)
    {J : I → I → ℝ} (hJ_symm : ∀ i j, J i j = J j i)
    (hJ_summ : ∀ i, Summable (fun j ↦ |J i j|)) (h : I → ℝ) {Γ Λ : Finset I} (hΓΛ : Γ ⊆ Λ)
    (ξ₀ : I → Bool) (f : (I → Bool) → ℝ) :
    ∫ ξ, f ξ ∂(isingVolKernel β J h Λ ξ₀) =
      ∫ ξ, (∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(isingVolKernel β J h Γ ξ))
        ∂(isingVolKernel β J h Λ ξ₀) := by
  classical
  let _ : Fintype (Λ → Bool) := Fintype.ofFinite (Λ → Bool)
  let _ : Fintype (Γ → Bool) := Fintype.ofFinite (Γ → Bool)
  let _ : Fintype (↥(Λ \ Γ) → Bool) := Fintype.ofFinite (↥(Λ \ Γ) → Bool)
  let JΛ : Matrix Λ Λ ℝ := Matrix.of fun u v : Λ ↦ J u.1 v.1
  let JΓ : Matrix Γ Γ ℝ := Matrix.of fun u v : Γ ↦ J u.1 v.1
  let restW (ρ : ↥(Λ \ Γ) → Bool) : ℝ := Real.exp (β * ((1 / 2 : ℝ) *
    ∑ u : ↥(Λ \ Γ), ∑ v : ↥(Λ \ Γ), J u.1 v.1 * isingSpin (ρ u) * isingSpin (ρ v) +
    ∑ u : ↥(Λ \ Γ), (h u.1 + ∑' v : I, if v ∈ Λ then 0 else J u.1 v * isingSpin (ξ₀ v)) *
      isingSpin (ρ u)))
  let wΓ (ρ : ↥(Λ \ Γ) → Bool) (τ : Γ → Bool) : ℝ :=
    isingBoltzmannWeight β JΓ (isingVolEffField J h Γ (spliceExtend (Λ \ Γ) ρ ξ₀)) τ
  let ZΓ (ρ : ↥(Λ \ Γ) → Bool) : ℝ :=
    isingPartition β JΓ (isingVolEffField J h Γ (spliceExtend (Λ \ Γ) ρ ξ₀))
  have hinner (τ : Γ → Bool) (ρ : ↥(Λ \ Γ) → Bool) :
      (∫ ξ', f (spliceConfig Γ ξ' (spliceExtend Γ τ (spliceExtend (Λ \ Γ) ρ ξ₀)))
          ∂(isingVolKernel β J h Γ (spliceExtend Γ τ (spliceExtend (Λ \ Γ) ρ ξ₀)))) =
        (∑ τ' : Γ → Bool, wΓ ρ τ' * f (spliceExtend Γ τ' (spliceExtend (Λ \ Γ) ρ ξ₀))) / ZΓ ρ := by
    rw [integral_isingVolKernel_eq_isingExpect, isingExpect_eq_sum]
    have hfeq : isingVolEffField J h Γ (spliceExtend Γ τ (spliceExtend (Λ \ Γ) ρ ξ₀)) =
        isingVolEffField J h Γ (spliceExtend (Λ \ Γ) ρ ξ₀) := by
      ext u; simp only [isingVolEffField_apply]; congr 1
      exact tsum_congr fun v ↦ by by_cases hv : v ∈ Γ <;> simp [hv]
    have hext (τ' : Γ → Bool) :
        spliceConfig Γ (spliceExtend Γ τ' (spliceExtend Γ τ (spliceExtend (Λ \ Γ) ρ ξ₀)))
            (spliceExtend Γ τ (spliceExtend (Λ \ Γ) ρ ξ₀)) =
          spliceExtend Γ τ' (spliceExtend (Λ \ Γ) ρ ξ₀) := by
      ext k; by_cases hk : k ∈ Γ <;> simp [hk]
    simp_rw [hfeq, hext]; rfl
  rw [integral_isingVolKernel_eq_isingExpect, integral_isingVolKernel_eq_isingExpect,
    isingExpect_eq_sum, isingExpect_eq_sum, ← Equiv.sum_comp (splitVolConfigEquiv hΓΛ).symm,
    ← Equiv.sum_comp (splitVolConfigEquiv hΓΛ).symm, Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  congr 1; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hlhs : (∑ τ : Γ → Bool, isingBoltzmannWeight β JΛ (isingVolEffField J h Λ ξ₀)
        ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) *
        f (spliceExtend Λ ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) ξ₀)) =
      restW ρ * ∑ τ : Γ → Bool, wΓ ρ τ * f (spliceExtend Γ τ (spliceExtend (Λ \ Γ) ρ ξ₀)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [isingBoltzmannWeight_splitVolConfig β hJ_symm hJ_summ h hΓΛ ξ₀ τ ρ,
      spliceExtend_splitVolConfig hΓΛ τ ρ ξ₀]; dsimp only [wΓ, restW]; ring
  have hterm (τ : Γ → Bool) :
      isingBoltzmannWeight β JΛ (isingVolEffField J h Λ ξ₀)
          ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) *
          ∫ ξ', f (spliceConfig Γ ξ' (spliceExtend Λ ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) ξ₀))
            ∂(isingVolKernel β J h Γ
              (spliceExtend Λ ((splitVolConfigEquiv hΓΛ).symm (τ, ρ)) ξ₀)) =
        wΓ ρ τ * (restW ρ *
          ((∑ τ' : Γ → Bool, wΓ ρ τ' *
            f (spliceExtend Γ τ' (spliceExtend (Λ \ Γ) ρ ξ₀))) / ZΓ ρ)) := by
    rw [isingBoltzmannWeight_splitVolConfig β hJ_symm hJ_summ h hΓΛ ξ₀ τ ρ,
      spliceExtend_splitVolConfig hΓΛ τ ρ ξ₀, hinner τ ρ]; dsimp only [wΓ, restW]; ring
  rw [hlhs, Finset.sum_congr rfl fun τ _ ↦ hterm τ, ← Finset.sum_mul,
    show (∑ τ : Γ → Bool, wΓ ρ τ) = ZΓ ρ from rfl,
    mul_left_comm, mul_div_cancel₀ _ (isingPartition_pos β JΓ _).ne']

/-- Existence of at least one infinite-volume `IsVolDLRCompatible` Ising Gibbs probability measure
for any countable site space `I` and absolutely summable symmetric interaction `J`. -/
theorem exists_isVolDLRCompatible_ising [Countable I] [DecidableEq I] (β : ℝ)
    {J : I → I → ℝ} (hJ_symm : ∀ i j, J i j = J j i)
    (hJ_summ : ∀ i, Summable (fun j ↦ |J i j|)) (h : I → ℝ) (ξ₀ : I → Bool) :
    ∃ μ : ProbabilityMeasure (I → Bool),
      MapClusterPt μ (atTop : Filter (Finset I))
        (fun Λ : Finset I ↦ ⟨isingVolKernel β J h Λ ξ₀, inferInstance⟩) ∧
      IsVolDLRCompatible (isingVolKernel β J h) (μ : Measure (I → Bool)) :=
  exists_isVolDLRCompatible_and_mapClusterPt (isFellerVolKernel_isingVolKernel β J hJ_summ h)
    (fun Λ : Finset I ↦ ⟨isingVolKernel β J h Λ ξ₀, inferInstance⟩) fun Γ ↦
    eventually_atTop.mpr ⟨Γ, fun _ hΓΛ f ↦
      integral_isingVolKernel_spliceConfig_subset β hJ_symm hJ_summ h hΓΛ ξ₀ f⟩

/-- Nearest-neighbor unit-coupling interaction `fun u v ↦ if G.Adj u v then 1 else 0` induced by
a simple graph `G`. -/
@[expose] noncomputable def graphAdjInteraction {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : ℝ := if G.Adj u v then 1 else 0

/-- Definitional unfolding of `graphAdjInteraction`. -/
theorem graphAdjInteraction_def {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphAdjInteraction G = fun u v ↦ if G.Adj u v then (1 : ℝ) else 0 := rfl

/-- Pointwise evaluation of `graphAdjInteraction`. -/
@[simp, grind =] theorem graphAdjInteraction_apply {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) : graphAdjInteraction G u v = if G.Adj u v then 1 else 0 := rfl

/-- Symmetry of the nearest-neighbor graph interaction `graphAdjInteraction G`. -/
theorem graphAdjInteraction_symm {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : graphAdjInteraction G u v = graphAdjInteraction G v u := by
  simp [graphAdjInteraction_apply, G.adj_comm]

/-- Nonnegativity of the nearest-neighbor graph interaction `graphAdjInteraction G`. -/
theorem graphAdjInteraction_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) : 0 ≤ graphAdjInteraction G u v := by by_cases h : G.Adj u v <;> simp [h]

/-- Absolute row summability of `graphAdjInteraction G` for any locally finite graph `G`. -/
theorem graphAdjInteraction_summable_of_locallyFinite {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] [G.LocallyFinite] (u : V) :
    Summable (fun v ↦ |graphAdjInteraction G u v|) :=
  summable_of_ne_finset_zero (s := G.neighborFinset u) fun v hv ↦ by
    simp [show ¬ G.Adj u v by simpa [SimpleGraph.mem_neighborFinset] using hv]

end IsingSpecification

end ProbabilityTheory
