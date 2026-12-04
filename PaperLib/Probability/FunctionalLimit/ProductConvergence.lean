module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Tightness, Finite-Marginal Convergence, and Characteristic-Function Criteria on Countable Products

This module develops weak convergence of probability measures and convergence in distribution on
countable product spaces `∀ i : ι, X i` and `ι → E`:

1. **Coordinatewise tightness on countable products**: for a countable index type `ι`, any family of
   measures on `∀ i, X i` whose single-coordinate pushforwards are tight is itself tight on the
   product topology via Tychonoff's theorem and geometric tail allocation; when each factor `X i` is
   a second-countable Hausdorff Borel space (in particular, a Polish Borel space), tightness on the
   product space is equivalent to tightness of every single-coordinate marginal family.
2. **Projective uniqueness and weak convergence via finite-dimensional marginals**: two finite (or
   probability) measures on an arbitrary product `∀ i, X i` coincide iff all `Finset.restrict`
   pushforwards coincide; when `ι` is countable and each `X i` is a Polish Borel space, weak
   convergence `μ n → μ₀` in `ProbabilityMeasure (∀ i, X i)` (and `TendstoInDistribution`) holds iff
   all finite-coordinate marginals `(μ n).map J.restrict` converge weakly, with tightness deduced
   automatically from the singleton marginals `{i}`.
3. **Characteristic-function criteria on `ι → E` and convergence to `Measure.infinitePi`**: for a
   countable index type `ι` and a finite-dimensional real inner product Borel space `E`,
   transporting each finite product `J → E` through `WithLp.toLp 2` to `PiLp 2 (fun _ : J ↦ E)` and
   applying Lévy's continuity theorem characterizes weak convergence on `ι → E` by convergence of
   joint characteristic integrals `∫ x, exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ) * I) ∂μ n`, with specialized
   criteria for weak and distributional convergence to `Measure.infinitePi ν`.
4. **Domain-authentic `[Nontrivial]` witnesses on `ℕ → ℝ`**: deterministic product Dirac laws at
   `k ↦ k / (n + 1)` converge weakly on `ℕ → ℝ` to the Dirac law at `0` despite unbounded growth in
   the coordinate index `k`, whereas `Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (n : ℝ))` fails
   coordinatewise tightness and has no weak limit in `ProbabilityMeasure (ℕ → ℝ)`.

## Main declarations

* `MeasureTheory.isTightMeasureSet_pi_of_coord`, `MeasureTheory.isTightMeasureSet_pi_iff`,
  `MeasureTheory.isTightMeasureSet_pi_iff_coord`,
  `MeasureTheory.ProbabilityMeasure.isTightMeasureSet_pi_iff_coord`: coordinatewise tightness
  sufficiency and equivalence on countable product spaces.
* `MeasureTheory.Measure.eq_of_forall_finset_map_restrict_eq`,
  `MeasureTheory.Measure.eq_iff_forall_finset_map_restrict_eq`,
  `MeasureTheory.ProbabilityMeasure.eq_iff_forall_finset_map_restrict_eq`: projective uniqueness of
  finite and probability measures on product spaces from `Finset.restrict` marginals.
* `MeasureTheory.ProbabilityMeasure.tendsto_pi_iff_forall_finset_restrict`,
  `MeasureTheory.tendstoInDistribution_pi_iff_forall_finset_restrict`,
  `MeasureTheory.tendstoInDistribution_pi_of_forall_finset_restrict_tendsto`: weak convergence and
  convergence in distribution on countable Polish Borel products iff all finite-set marginals
  converge.
* `MeasureTheory.Measure.integral_exp_sum_inner_infinitePi`,
  `MeasureTheory.ProbabilityMeasure.tendsto_pi_iff_tendsto_charFun_finset`,
  `MeasureTheory.ProbabilityMeasure.tendsto_infinitePi_iff_tendsto_charFun_finset`,
  `MeasureTheory.ProbabilityMeasure.tendsto_infinitePi_of_tendsto_charFun_finset`,
  `MeasureTheory.tendstoInDistribution_infinitePi_of_tendsto_charFun_finset`,
  `MeasureTheory.tendstoInDistribution_hasLaw_infinitePi_of_tendsto_charFun`: finite-dimensional
  characteristic-function criteria on `ι → E` and convergence to `Measure.infinitePi`.
* `MeasureTheory.ProbabilityMeasure.tendsto_infinitePi_dirac_div_succ`,
  `MeasureTheory.ProbabilityMeasure.exists_tendsto_infinitePi_unbounded_coord`,
  `MeasureTheory.not_isTightMeasureSet_infinitePi_dirac_nat`,
  `MeasureTheory.ProbabilityMeasure.not_tendsto_infinitePi_dirac_nat`: positive and negative
  `[Nontrivial]` witnesses on `ℕ → ℝ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Tightness on countable product spaces -/

namespace MeasureTheory

section PiTightness

/-- On a countable product of topological measurable spaces, a set of measures `S` is tight whenever
every single-coordinate pushforward family `Measure.map (fun x ↦ x i) '' S` is tight. -/
theorem isTightMeasureSet_pi_of_coord {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, MeasurableSpace (X i)]
    {S : Set (Measure (∀ i, X i))}
    (h : ∀ i : ι, IsTightMeasureSet (Measure.map (fun x : ∀ j, X j ↦ x i) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let e : Encodable ι := Encodable.ofCountable ι
  let δ (i : ι) : ℝ≥0∞ := ε * (2⁻¹ : ℝ≥0∞) ^ (e.encode i + 1)
  have h2_pos : (0 : ℝ≥0∞) < 2⁻¹ := ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top
  have hδ_pos (i : ι) : 0 < δ i :=
    ENNReal.mul_pos hε.ne' (pow_ne_zero (e.encode i + 1) h2_pos.ne')
  have hchoose (i : ι) :
      ∃ K : Set (X i), IsCompact K ∧ ∀ μ ∈ S, (μ.map (fun x : ∀ j, X j ↦ x i)) Kᶜ ≤ δ i := by
    obtain ⟨K, hK_comp, hK_le⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i) (δ i) (hδ_pos i)
    exact ⟨K, hK_comp, fun μ hμ ↦ hK_le _ ⟨μ, hμ, rfl⟩⟩
  choose K hK_comp hK_le using hchoose
  refine ⟨Set.univ.pi K, isCompact_univ_pi hK_comp, fun μ hμ ↦ ?_⟩
  have hcompl : (Set.univ.pi K)ᶜ = ⋃ i : ι, (fun x : ∀ j, X j ↦ x i) ⁻¹' (K i)ᶜ := by
    ext x
    simp
  have hgeom : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.inv_mul_cancel (Ne.symm (NeZero.ne' 2)) ENNReal.ofNat_ne_top
  calc
    μ (Set.univ.pi K)ᶜ
        = μ (⋃ i : ι, (fun x : ∀ j, X j ↦ x i) ⁻¹' (K i)ᶜ) := congrArg μ hcompl
    _ ≤ ∑' i : ι, μ ((fun x : ∀ j, X j ↦ x i) ⁻¹' (K i)ᶜ) := measure_iUnion_le _
    _ ≤ ∑' i : ι, (μ.map (fun x : ∀ j, X j ↦ x i)) (K i)ᶜ :=
        tsum_le_tsum fun i ↦ Measure.le_map_apply (measurable_pi_apply i).aemeasurable _
    _ ≤ ∑' i : ι, δ i := tsum_le_tsum fun i ↦ hK_le i μ hμ
    _ = ε * ∑' i : ι, (2⁻¹ : ℝ≥0∞) ^ (e.encode i + 1) := ENNReal.tsum_mul_left
    _ ≤ ε * ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        gcongr
        exact tsum_comp_le_tsum_of_injective e.encode_injective (fun n ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1))
    _ = ε := by rw [hgeom, mul_one]

/-- On a countable product of second-countable Hausdorff Borel spaces, a set of measures `S` is
tight if and only if each single-coordinate pushforward family `Measure.map (fun x ↦ x i) '' S` is
tight. -/
theorem isTightMeasureSet_pi_iff {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {S : Set (Measure (∀ i, X i))} :
    IsTightMeasureSet S ↔
      ∀ i : ι, IsTightMeasureSet (Measure.map (fun x : ∀ j, X j ↦ x i) '' S) :=
  ⟨fun hS i ↦ hS.map (continuous_apply i), isTightMeasureSet_pi_of_coord⟩

/-- Coordinatewise tightness characterization for an indexed family of measures on a countable
product of second-countable Hausdorff Borel spaces (including any countable product of Polish Borel
spaces). -/
theorem isTightMeasureSet_pi_iff_coord {α ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, SecondCountableTopology (X i)] [∀ i, T2Space (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : α → Measure (∀ i, X i)} :
    IsTightMeasureSet (Set.range μ) ↔
      ∀ i : ι, IsTightMeasureSet (Set.range fun a ↦ (μ a).map (fun x ↦ x i)) := by
  rw [isTightMeasureSet_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Set.range_comp]
  rfl

end PiTightness

namespace ProbabilityMeasure

/-- **Coordinatewise tightness characterization** for an indexed family of probability measures on a
countable product of Polish Borel spaces. -/
theorem isTightMeasureSet_pi_iff_coord {α ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : α → ProbabilityMeasure (∀ i, X i)} :
    IsTightMeasureSet (Set.range fun a ↦ (μ a : Measure (∀ i, X i))) ↔
      ∀ i : ι, IsTightMeasureSet
        (Set.range fun a ↦ ((μ a : Measure (∀ i, X i)).map (fun x ↦ x i))) := by
  let _ : ∀ i, MetricSpace (X i) := fun i ↦ completelyMetrizableMetric (X i)
  exact MeasureTheory.isTightMeasureSet_pi_iff_coord

end ProbabilityMeasure

end MeasureTheory

/-! ### Finite-marginal uniqueness and weak convergence on countable Polish products -/

namespace MeasureTheory.Measure

section ProjectiveUniqueness

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- Two measures on a product space `∀ i, X i`, the first of which is finite, coincide as soon as
all finite-set coordinate restrictions `Finset.restrict` have equal pushforwards. -/
theorem eq_of_forall_finset_map_restrict_eq {μ ν : Measure (∀ i, X i)} [IsFiniteMeasure μ]
    (h : ∀ J : Finset ι, μ.map J.restrict = ν.map J.restrict) :
    μ = ν :=
  (IsProjectiveLimit.unique (P := fun J ↦ μ.map J.restrict)
    (fun J ↦ (h J).symm) (fun _ ↦ rfl)).symm

/-- Equivalence form of finite-marginal uniqueness for finite measures on `∀ i, X i`. -/
theorem eq_iff_forall_finset_map_restrict_eq {μ ν : Measure (∀ i, X i)} [IsFiniteMeasure μ] :
    μ = ν ↔ ∀ J : Finset ι, μ.map J.restrict = ν.map J.restrict :=
  ⟨by rintro rfl _; rfl, eq_of_forall_finset_map_restrict_eq⟩

end ProjectiveUniqueness

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

section PiWeakConvergence

/-- Two probability measures on an arbitrary product space `∀ i, X i` coincide iff all finite-set
marginals `Finset.restrict` agree. -/
theorem eq_iff_forall_finset_map_restrict_eq {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : ProbabilityMeasure (∀ i, X i)} :
    μ = ν ↔ ∀ J : Finset ι, μ.map J.restrict = ν.map J.restrict := by
  refine ⟨by rintro rfl _; rfl, fun h ↦ toMeasure_injective ?_⟩
  exact Measure.eq_of_forall_finset_map_restrict_eq fun J ↦ congrArg toMeasure (h J)

/-- **Weak convergence on countable products of Polish Borel spaces**: a sequence `μ` in
`ProbabilityMeasure (∀ i, X i)` converges weakly to `μ₀` if and only if all finite-dimensional
marginals `(μ n).map J.restrict` converge weakly to `μ₀.map J.restrict` for `J : Finset ι`. -/
theorem tendsto_pi_iff_forall_finset_restrict {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {μ : ℕ → ProbabilityMeasure (∀ i, X i)} {μ₀ : ProbabilityMeasure (∀ i, X i)} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ J : Finset ι, Tendsto (fun n ↦ (μ n).map J.restrict) atTop (𝓝 (μ₀.map J.restrict)) := by
  refine ⟨fun h J ↦ tendsto_map_of_tendsto_of_continuous μ μ₀ h J.continuous_restrict,
    fun hfdd ↦ ?_⟩
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (∀ i, X i))) := by
    rw [isTightMeasureSet_pi_iff_coord]
    intro i
    let i₀ : ({i} : Finset ι) := ⟨i, Finset.mem_singleton_self i⟩
    let ev : (∀ j : ({i} : Finset ι), X j) → X i := fun y ↦ y i₀
    have hev_cont : Continuous ev := continuous_apply i₀
    have hlim_i : Tendsto (fun n ↦ ((μ n).map ({i} : Finset ι).restrict).map ev) atTop
        (𝓝 ((μ₀.map ({i} : Finset ι).restrict).map ev)) :=
      tendsto_map_of_tendsto_of_continuous _ _ (hfdd {i}) hev_cont
    have hmap_eq (ν : ProbabilityMeasure (∀ j, X j)) :
        (((ν.map ({i} : Finset ι).restrict).map ev : ProbabilityMeasure (X i)) : Measure (X i)) =
          (ν : Measure (∀ j, X j)).map (fun x ↦ x i) := by
      change (((ν : Measure (∀ j, X j)).map ({i} : Finset ι).restrict).map ev) = _
      rw [Measure.map_map hev_cont.measurable (Finset.measurable_restrict {i})]
      rfl
    have htight_ev := (tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hlim_i).1
    refine htight_ev.subset ?_
    rintro - ⟨n, rfl⟩
    exact ⟨n, hmap_eq (μ n)⟩
  refine tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mpr ⟨hTight, fun φ ν hφ hν ↦ ?_⟩
  rw [eq_iff_forall_finset_map_restrict_eq]
  intro J
  let _ : ∀ j : J, MetricSpace (X j) := fun j ↦ completelyMetrizableMetric (X j)
  have hν_J : Tendsto (fun k ↦ (μ (φ k)).map J.restrict) atTop (𝓝 (ν.map J.restrict)) :=
    tendsto_map_of_tendsto_of_continuous (μ ∘ φ) ν hν J.continuous_restrict
  exact tendsto_nhds_unique hν_J ((hfdd J).comp hφ.tendsto_atTop)

end PiWeakConvergence

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory

section PiTendstoInDistribution

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {ι : Type*} [Countable ι] {X : ι → Type*}
  [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

/-- **Convergence in distribution on countable Polish Borel products**: random elements
`Z n : Ω n → ∀ i, X i` converge in distribution to `Z₀ : Ω' → ∀ i, X i` if and only if for every
finite coordinate set `J : Finset ι`, the restrictions `J.restrict ∘ Z n` converge in distribution
to `J.restrict ∘ Z₀`. -/
theorem tendstoInDistribution_pi_iff_forall_finset_restrict
    {Z : (n : ℕ) → Ω n → ∀ i, X i} {Z₀ : Ω' → ∀ i, X i} :
    TendstoInDistribution Z atTop Z₀ P P' ↔
      ∀ J : Finset ι,
        TendstoInDistribution (fun n ↦ J.restrict ∘ Z n) atTop (J.restrict ∘ Z₀) P P' := by
  refine ⟨fun h J ↦ h.continuous_comp J.continuous_restrict, fun hfdd ↦ ?_⟩
  have hZ (n : ℕ) : AEMeasurable (Z n) (P n) := by
    rw [aemeasurable_pi_iff]
    intro i
    exact (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩).comp_aemeasurable
      ((hfdd {i}).forall_aemeasurable n)
  have hZ₀ : AEMeasurable Z₀ P' := by
    rw [aemeasurable_pi_iff]
    intro i
    exact (measurable_pi_apply ⟨i, Finset.mem_singleton_self i⟩).comp_aemeasurable
      (hfdd {i}).aemeasurable_limit
  refine ⟨hZ, hZ₀, ?_⟩
  change Tendsto (fun n ↦ ((P n).map (Z n)).toProbabilityMeasure) atTop
    (𝓝 (P'.map Z₀).toProbabilityMeasure)
  rw [ProbabilityMeasure.tendsto_pi_iff_forall_finset_restrict]
  intro J
  have ht : Tendsto (fun n ↦ ((P n).map (J.restrict ∘ Z n)).toProbabilityMeasure) atTop
      (𝓝 (P'.map (J.restrict ∘ Z₀)).toProbabilityMeasure) := (hfdd J).tendsto
  have hlim_eq :
      (P'.map Z₀).toProbabilityMeasure.map J.restrict =
        (P'.map (J.restrict ∘ Z₀)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective <| by
      simpa using
        AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable hZ₀
  rw [hlim_eq]
  refine ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  simpa using (AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable
    (hZ n)).symm

/-- Convergence in distribution on countable Polish Borel products from coordinatewise
almost-everywhere measurability and weak convergence of finite-marginal pushforward laws. -/
theorem tendstoInDistribution_pi_of_forall_finset_restrict_tendsto
    {Z : (n : ℕ) → Ω n → ∀ i, X i} {Z₀ : Ω' → ∀ i, X i}
    (hZ : ∀ n i, AEMeasurable (fun ω ↦ Z n ω i) (P n))
    (hZ₀ : ∀ i, AEMeasurable (fun ω' ↦ Z₀ ω' i) P')
    (hfdd : ∀ J : Finset ι,
      Tendsto
        (fun n ↦ ((P n).map (J.restrict ∘ Z n)).toProbabilityMeasure)
        atTop (𝓝 (P'.map (J.restrict ∘ Z₀)).toProbabilityMeasure)) :
    TendstoInDistribution Z atTop Z₀ P P' := by
  rw [tendstoInDistribution_pi_iff_forall_finset_restrict]
  intro J
  have hZJ (n : ℕ) : AEMeasurable (J.restrict ∘ Z n) (P n) :=
    aemeasurable_pi_iff.mpr fun j ↦ hZ n j.1
  have hZ₀J : AEMeasurable (J.restrict ∘ Z₀) P' :=
    aemeasurable_pi_iff.mpr fun j ↦ hZ₀ j.1
  exact ⟨hZJ, hZ₀J, hfdd J⟩

end PiTendstoInDistribution

end MeasureTheory

/-! ### Characteristic-function criteria on `ι → E` and convergence to `Measure.infinitePi` -/

namespace MeasureTheory.Measure

/-- Under the infinite product measure `Measure.infinitePi ν` on `ι → E`, the joint characteristic
integral over any finite coordinate set `J : Finset ι` factors as the finite product of the marginal
characteristic functions `charFun (ν j.1) (t j)`. -/
theorem integral_exp_sum_inner_infinitePi {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (ν : ι → Measure E) [∀ i, IsProbabilityMeasure (ν i)] (J : Finset ι) (t : J → E) :
    (∫ x, Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I) ∂Measure.infinitePi ν) =
      ∏ j : J, charFun (ν j.1) (t j) := by
  let g : (J → E) → ℂ := fun y ↦ Complex.exp ((∑ j : J, ⟪y j, t j⟫_ℝ : ℝ) * Complex.I)
  have hg_meas : Measurable g := by
    refine Complex.measurable_exp.comp ((Measurable.mul_const ?_ Complex.I))
    refine Complex.measurable_ofReal.comp ?_
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (Continuous.inner continuous_id continuous_const).measurable.comp (measurable_pi_apply j)
  have hrest :
      (∫ x, Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I) ∂Measure.infinitePi ν) =
        ∫ y, g y ∂Measure.pi (fun j : J ↦ ν j.1) :=
    integral_restrict_infinitePi ν (f := g) hg_meas.aestronglyMeasurable
  rw [hrest, ← charFun_pi (μ := fun j : J ↦ ν j.1) (toLp 2 t), charFun_apply,
    ← MeasurableEquiv.coe_toLp, integral_map_equiv]
  rfl

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

section PiCharFun

variable {ι E : Type*} [Countable ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma charFun_map_toLp_restrict_eq (ρ : Measure (ι → E)) (J : Finset ι) (t : J → E) :
    charFun ((ρ.map J.restrict).map (toLp 2)) (toLp 2 t) =
      ∫ x, Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I) ∂ρ := by
  rw [charFun_apply, ← MeasurableEquiv.coe_toLp, integral_map_equiv]
  have hmeas : AEStronglyMeasurable
      (fun y : J → E ↦ Complex.exp ((∑ j : J, ⟪y j, t j⟫_ℝ : ℝ) * Complex.I))
      (ρ.map J.restrict) :=
    (Continuous.aestronglyMeasurable (by fun_prop))
  rw [integral_map (Finset.measurable_restrict J).aemeasurable hmeas]
  rfl

/-- **Characteristic-function criterion for weak convergence on countable products `ι → E`**:
for countable `ι` and a finite-dimensional real inner product Borel space `E`, a sequence `μ` in
`ProbabilityMeasure (ι → E)` converges weakly to `μ₀` if and only if for every finite subset
`J : Finset ι` and test tuple `t : J → E`, the finite-dimensional characteristic integrals converge
to those of `μ₀`. -/
theorem tendsto_pi_iff_tendsto_charFun_finset
    {μ : ℕ → ProbabilityMeasure (ι → E)} {μ₀ : ProbabilityMeasure (ι → E)} :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ (J : Finset ι) (t : J → E),
        Tendsto
          (fun n ↦ ∫ x, Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I)
            ∂(μ n : Measure (ι → E)))
          atTop
          (𝓝 (∫ x, Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I)
            ∂(μ₀ : Measure (ι → E)))) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : PolishSpace E := inferInstance
  rw [tendsto_pi_iff_forall_finset_restrict]
  refine forall_congr' fun J ↦ ?_
  let _ : FiniteDimensional ℝ (PiLp 2 (fun _ : J ↦ E)) :=
    Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (J → E)).symm
  have h_equiv :
      Tendsto (fun n ↦ (μ n).map J.restrict) atTop (𝓝 (μ₀.map J.restrict)) ↔
        Tendsto (fun n ↦ ((μ n).map J.restrict).map (toLp 2)) atTop
          (𝓝 (((μ₀.map J.restrict).map (toLp 2) :
            ProbabilityMeasure (PiLp 2 (fun _ : J ↦ E))))) := by
    refine ⟨fun h ↦ tendsto_map_of_tendsto_of_continuous _ _ h (PiLp.continuous_toLp 2 _),
      fun h ↦ ?_⟩
    have hback := tendsto_map_of_tendsto_of_continuous _ _ h (PiLp.continuous_ofLp 2 _)
    have hid (ν : ProbabilityMeasure (J → E)) :
        (ν.map (toLp 2)).map ofLp = ν := by
      refine toMeasure_injective ?_
      change ((ν : Measure (J → E)).map (toLp 2)).map ofLp = (ν : Measure (J → E))
      rw [Measure.map_map (PiLp.continuous_ofLp 2 _).measurable
        (PiLp.continuous_toLp 2 _).measurable]
      exact Measure.map_id
    simpa only [hid] using hback
  rw [h_equiv, tendsto_iff_tendsto_charFun]
  refine ⟨fun h t ↦ ?_, fun h s ↦ ?_⟩
  · simpa only [toMeasure_map, charFun_map_toLp_restrict_eq] using h (toLp 2 t)
  · have hs : toLp 2 (ofLp s) = s := rfl
    rw [← hs]
    simpa only [toMeasure_map, charFun_map_toLp_restrict_eq] using h (ofLp s)

/-- Equivalence characterizing weak convergence of `μ : ℕ → ProbabilityMeasure (ι → E)` to the
infinite product measure `Measure.infinitePi ν` via finite-dimensional characteristic integrals. -/
theorem tendsto_infinitePi_iff_tendsto_charFun_finset
    {μ : ℕ → ProbabilityMeasure (ι → E)} {ν : ι → Measure E} [∀ i, IsProbabilityMeasure (ν i)] :
    Tendsto μ atTop (𝓝 (Measure.infinitePi ν).toProbabilityMeasure) ↔
      ∀ (J : Finset ι) (t : J → E),
        Tendsto
          (fun n ↦ ∫ x, Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I)
            ∂(μ n : Measure (ι → E)))
          atTop (𝓝 (∏ j : J, charFun (ν j.1) (t j))) := by
  rw [tendsto_pi_iff_tendsto_charFun_finset]
  refine forall_congr' fun J ↦ forall_congr' fun t ↦ ?_
  rw [Measure.coe_toProbabilityMeasure, Measure.integral_exp_sum_inner_infinitePi]

/-- **Characteristic-function criterion for weak convergence of pushforward laws to
`Measure.infinitePi`**: if `Z : ℕ → Ω → ι → E` has almost everywhere measurable coordinates and its
finite-dimensional characteristic integrals converge to `∏ j : J, charFun (ν j.1) (t j)` for all
`J : Finset ι` and `t : J → E`, then `P.map (Z n)` converges weakly to `Measure.infinitePi ν`. -/
theorem tendsto_infinitePi_of_tendsto_charFun_finset
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ι → E} {ν : ι → Measure E} [∀ i, IsProbabilityMeasure (ν i)]
    (hZ : ∀ n i, AEMeasurable (fun ω ↦ Z n ω i) P)
    (hcf : ∀ (J : Finset ι) (t : J → E),
      Tendsto
        (fun n ↦ ∫ ω, Complex.exp ((∑ j : J, ⟪Z n ω j.1, t j⟫_ℝ : ℝ) * Complex.I) ∂P)
        atTop (𝓝 (∏ j : J, charFun (ν j.1) (t j)))) :
    Tendsto
      (fun n ↦ (P.map (Z n)).toProbabilityMeasure)
      atTop (𝓝 (Measure.infinitePi ν).toProbabilityMeasure) := by
  have hZ_pi (n : ℕ) : AEMeasurable (Z n) P := aemeasurable_pi_iff.mpr (hZ n)
  rw [tendsto_infinitePi_iff_tendsto_charFun_finset]
  intro J t
  refine (hcf J t).congr fun n ↦ ?_
  have hmeas : AEStronglyMeasurable
      (fun x : ι → E ↦ Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I))
      (P.map (Z n)) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  rw [Measure.coe_toProbabilityMeasure]
  exact (integral_map (hZ_pi n) hmeas).symm

end PiCharFun

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory

section PiCharFunDist

variable {ι E : Type*} [Countable ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Characteristic-function criterion for convergence in distribution to `Measure.infinitePi`**:
if `Z n : Ω n → ι → E` has almost everywhere measurable coordinates and its finite-dimensional
characteristic integrals converge to `∏ j : J, charFun (ν j.1) (t j)` for every `J : Finset ι` and
`t : J → E`, then `Z n` converges in distribution to the canonical identity variable under
`Measure.infinitePi ν`. -/
theorem tendstoInDistribution_infinitePi_of_tendsto_charFun_finset
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : (n : ℕ) → Ω n → ι → E} {ν : ι → Measure E} [∀ i, IsProbabilityMeasure (ν i)]
    (hZ : ∀ n i, AEMeasurable (fun ω ↦ Z n ω i) (P n))
    (hcf : ∀ (J : Finset ι) (t : J → E),
      Tendsto
        (fun n ↦ ∫ ω, Complex.exp ((∑ j : J, ⟪Z n ω j.1, t j⟫_ℝ : ℝ) * Complex.I) ∂(P n))
        atTop (𝓝 (∏ j : J, charFun (ν j.1) (t j)))) :
    TendstoInDistribution Z atTop id P (Measure.infinitePi ν) where
  forall_aemeasurable n := aemeasurable_pi_iff.mpr (hZ n)
  aemeasurable_limit := measurable_id.aemeasurable
  tendsto := by
    have hZ_pi (n : ℕ) : AEMeasurable (Z n) (P n) := aemeasurable_pi_iff.mpr (hZ n)
    change Tendsto (fun n ↦ ((P n).map (Z n)).toProbabilityMeasure) atTop
      (𝓝 ((Measure.infinitePi ν).map id).toProbabilityMeasure)
    have hid :
        ((Measure.infinitePi ν).map id).toProbabilityMeasure =
          (Measure.infinitePi ν).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective Measure.map_id
    rw [hid, ProbabilityMeasure.tendsto_infinitePi_iff_tendsto_charFun_finset]
    intro J t
    refine (hcf J t).congr fun n ↦ ?_
    have hmeas : AEStronglyMeasurable
        (fun x : ι → E ↦ Complex.exp ((∑ j : J, ⟪x j.1, t j⟫_ℝ : ℝ) * Complex.I))
        ((P n).map (Z n)) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [Measure.coe_toProbabilityMeasure]
    exact (integral_map (hZ_pi n) hmeas).symm

/-- `HasLaw` companion to `tendstoInDistribution_infinitePi_of_tendsto_charFun_finset`: for any
limit variable `Z₀ : Ω' → ι → E` with law `Measure.infinitePi ν`, convergence of all finite-set
characteristic integrals implies `TendstoInDistribution Z atTop Z₀ P P'`. -/
theorem tendstoInDistribution_hasLaw_infinitePi_of_tendsto_charFun
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : (n : ℕ) → Ω n → ι → E} {Z₀ : Ω' → ι → E}
    {ν : ι → Measure E} [∀ i, IsProbabilityMeasure (ν i)]
    (hZ : ∀ n i, AEMeasurable (fun ω ↦ Z n ω i) (P n))
    (hZ₀ : HasLaw Z₀ (Measure.infinitePi ν) P')
    (hcf : ∀ (J : Finset ι) (t : J → E),
      Tendsto
        (fun n ↦ ∫ ω, Complex.exp ((∑ j : J, ⟪Z n ω j.1, t j⟫_ℝ : ℝ) * Complex.I) ∂(P n))
        atTop (𝓝 (∏ j : J, charFun (ν j.1) (t j)))) :
    TendstoInDistribution Z atTop Z₀ P P' where
  forall_aemeasurable n := aemeasurable_pi_iff.mpr (hZ n)
  aemeasurable_limit := hZ₀.aemeasurable
  tendsto := by
    have hlim : Tendsto (fun n ↦ ((P n).map (Z n)).toProbabilityMeasure) atTop
        (𝓝 ((Measure.infinitePi ν).map id).toProbabilityMeasure) :=
      (tendstoInDistribution_infinitePi_of_tendsto_charFun_finset hZ hcf).tendsto
    change Tendsto (fun n ↦ ((P n).map (Z n)).toProbabilityMeasure) atTop
      (𝓝 (P'.map Z₀).toProbabilityMeasure)
    have htarget :
        (P'.map Z₀).toProbabilityMeasure =
          ((Measure.infinitePi ν).map id).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (hZ₀.map_eq.trans Measure.map_id.symm)
    rwa [htarget]

end PiCharFunDist

end MeasureTheory

/-! ### Domain-authentic `[Nontrivial]` witnesses on `ℕ → ℝ` -/

namespace MeasureTheory

section Witnesses

/-- **Positive product-convergence witness on `ℕ → ℝ`**: the infinite product Dirac measures
`Measure.infinitePi (fun k : ℕ ↦ Measure.dirac ((k : ℝ) / (n + 1 : ℝ)))` converge weakly on
`ℕ → ℝ` to `Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (0 : ℝ))` as `n → ∞`. -/
theorem ProbabilityMeasure.tendsto_infinitePi_dirac_div_succ :
    Tendsto
      (fun n : ℕ ↦ (Measure.infinitePi
        (fun k : ℕ ↦ Measure.dirac ((k : ℝ) / (n + 1 : ℝ)))).toProbabilityMeasure)
      atTop
      (𝓝 (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (0 : ℝ))).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_infinitePi_iff_tendsto_charFun_finset]
  intro J t
  simp only [Measure.coe_toProbabilityMeasure, Measure.integral_exp_sum_inner_infinitePi]
  simp only [charFun_dirac, Real.inner_apply, zero_mul, Complex.ofReal_zero]
  refine tendsto_finsetProd (Finset.univ : Finset J) fun j _ ↦ ?_
  have hdiv : Tendsto (fun n : ℕ ↦ (j.1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun n : ℕ ↦ (j.1 : ℝ) * (1 / (n + 1 : ℝ))) atTop (𝓝 ((j.1 : ℝ) * 0)) :=
      (tendsto_const_nhds (x := (j.1 : ℝ))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at hmul0
    exact hmul0.congr fun n ↦ (mul_one_div (j.1 : ℝ) (n + 1 : ℝ))
  have hmul : Tendsto (fun n : ℕ ↦ ((j.1 : ℝ) / (n + 1 : ℝ)) * t j) atTop (𝓝 0) := by
    simpa only [zero_mul] using hdiv.mul_const (t j)
  have harg :
      Tendsto (fun n : ℕ ↦ ((((j.1 : ℝ) / (n + 1 : ℝ)) * t j : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, zero_mul] using
      ((Complex.continuous_ofReal.tendsto 0).comp hmul).mul_const Complex.I
  exact ((Complex.continuous_exp.tendsto 0).comp harg).congr fun _ ↦ rfl

/-- Non-vacuity and sharpness witness on the `[Nontrivial]` carrier `ℕ → ℝ`: the laws
`μ n = Measure.infinitePi (fun k ↦ Measure.dirac (k / (n + 1)))` are all distinct from the limit
law `Measure.infinitePi (fun _ ↦ Measure.dirac 0)` and carry unbounded coordinate profiles in `k`
for every fixed `n`, yet form a tight family and converge weakly on `ℕ → ℝ`. -/
theorem ProbabilityMeasure.exists_tendsto_infinitePi_unbounded_coord :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (μ : ℕ → ProbabilityMeasure (ℕ → ℝ)) (μ₀ : ProbabilityMeasure (ℕ → ℝ)),
        (∀ n, μ n ≠ μ₀) ∧
        (∀ (n : ℕ) (M : ℝ), ∃ k : ℕ,
          ((μ n : Measure (ℕ → ℝ)).map (fun x ↦ x k)) (Set.Ioi M) = 1) ∧
        IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (ℕ → ℝ))) ∧
        Tendsto μ atTop (𝓝 μ₀) := by
  refine ⟨inferInstance, ?_⟩
  let μ (n : ℕ) : ProbabilityMeasure (ℕ → ℝ) :=
    (Measure.infinitePi (fun k : ℕ ↦ Measure.dirac ((k : ℝ) / (n + 1 : ℝ)))).toProbabilityMeasure
  let μ₀ : ProbabilityMeasure (ℕ → ℝ) :=
    (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (0 : ℝ))).toProbabilityMeasure
  have hlim : Tendsto μ atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_infinitePi_dirac_div_succ
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure (ℕ → ℝ))) :=
    (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hlim).1
  have hne (n : ℕ) : μ n ≠ μ₀ := by
    intro heq
    have heval := congrArg
      (fun ν : ProbabilityMeasure (ℕ → ℝ) ↦ ((ν : Measure (ℕ → ℝ)).map (fun x ↦ x 1)) {(0 : ℝ)}) heq
    simp only [μ, μ₀, Measure.coe_toProbabilityMeasure, Measure.infinitePi_map_eval,
      Nat.cast_one] at heval
    have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hpos.ne'),
      Measure.dirac_apply_of_mem (Set.mem_singleton 0)] at heval
    exact zero_ne_one heval
  have hunb (n : ℕ) (M : ℝ) :
      ∃ k : ℕ, ((μ n : Measure (ℕ → ℝ)).map (fun x ↦ x k)) (Set.Ioi M) = 1 := by
    obtain ⟨k, hk⟩ := exists_nat_gt (M * (n + 1 : ℝ))
    refine ⟨k, ?_⟩
    simp only [μ, Measure.coe_toProbabilityMeasure, Measure.infinitePi_map_eval]
    have hgt : M < (k : ℝ) / (n + 1 : ℝ) := (lt_div_iff₀ (by positivity)).mpr hk
    exact Measure.dirac_apply_of_mem hgt
  exact ⟨μ, μ₀, hne, hunb, hTight, hlim⟩

/-- **Negative tightness witness on `ℕ → ℝ`**: the translation-escaping product Dirac sequence
`Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (n : ℝ))` is not tight on `ℕ → ℝ`. -/
theorem not_isTightMeasureSet_infinitePi_dirac_nat :
    ¬ IsTightMeasureSet
      (Set.range fun n : ℕ ↦ Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (n : ℝ))) := by
  rw [isTightMeasureSet_pi_iff_coord]
  intro hcoord
  have h0 := hcoord 0
  simp only [Measure.infinitePi_map_eval] at h0
  obtain ⟨K, hK_comp, hK_le⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp h0 (1 / 2) (by norm_num)
  obtain ⟨C, hC⟩ := hK_comp.isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hn_notMem : (n : ℝ) ∉ K := by
    intro hmem
    have hle : (n : ℝ) ≤ C := (le_abs_self (n : ℝ)).trans (by simpa using hC (n : ℝ) hmem)
    exact hn.not_ge hle
  have hmeas_one : (Measure.dirac (n : ℝ)) Kᶜ = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_compl hn_notMem)
  have hle_half : (Measure.dirac (n : ℝ)) Kᶜ ≤ 1 / 2 := hK_le _ ⟨n, rfl⟩
  rw [hmeas_one] at hle_half
  norm_num at hle_half

/-- **Negative weak-convergence witness on `ℕ → ℝ`**: the escaping product Dirac sequence
`(Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (n : ℝ))).toProbabilityMeasure` does not converge
weakly to any probability measure `μ₀` on `ℕ → ℝ` (in particular, not to the Dirac product at
`0`). -/
theorem ProbabilityMeasure.not_tendsto_infinitePi_dirac_nat
    (μ₀ : ProbabilityMeasure (ℕ → ℝ)) :
    ¬ Tendsto
      (fun n : ℕ ↦ (Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac (n : ℝ))).toProbabilityMeasure)
      atTop (𝓝 μ₀) := by
  intro hlim
  exact not_isTightMeasureSet_infinitePi_dirac_nat
    (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hlim).1

end Witnesses

end MeasureTheory
