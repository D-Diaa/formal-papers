module

public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_4.DPrimeSequence
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_4.MaximalInequality
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_4.Witnesses

import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_4.Regularity

/-!
# Lebesgue Differentiation on Second-Countable Locally Compact Groups

This module assembles the complete Lebesgue differentiation theory along Edwards–Hewitt
$D'$-sequences (`MeasureTheory.IsDPrimeSequence`) on second-countable locally compact Hausdorff
topological groups (and in particular Hausdorff locally compact abelian groups) equipped with a
left Haar measure $\mu$.

Given a $D'$-sequence $U = \{U_k\}_{k \ge 0}$ and a locally integrable function $f \in
L^1_{\mathrm{loc}}(G, \mu; E)$ into a real Banach space $E$ (such as $\mathbb{R}$ or $\mathbb{C}$),
we consider the Haar averaging operators

$$A_{U_k}(f)(x) := \frac{1}{\mu(x \cdot U_k)} \int_{x \cdot U_k} f(y) \, d\mu(y)$$

(`MeasureTheory.haarAverage`), the regularity (convergence) set `MeasureTheory.dPrimeRegSet`, the
generalized Lebesgue set `MeasureTheory.dPrimeLebesgueSet`, and the pointwise smoothening
`MeasureTheory.dPrimeSmoothening`.

## Main declarations

- **Regularity set, Lebesgue set, and smoothening**:
  `MeasureTheory.dPrimeRegSet`, `MeasureTheory.mem_dPrimeRegSet_iff`,
  `MeasureTheory.dPrimeLebesgueSet`, `MeasureTheory.mem_dPrimeLebesgueSet_iff`,
  `MeasureTheory.dPrimeSmoothening`, `MeasureTheory.dPrimeSmoothening_def`,
  `MeasureTheory.tendsto_haarAverage_dPrimeSmoothening`,
  `MeasureTheory.dPrimeSmoothening_eq_of_tendsto`,
  `MeasureTheory.dPrimeLebesgueSet_subset_dPrimeRegSet`,
  `MeasureTheory.tendsto_haarAverage_of_mem_dPrimeLebesgueSet`,
  `MeasureTheory.dPrimeSmoothening_eq_of_mem_dPrimeLebesgueSet`,
  `MeasureTheory.dPrimeRegSet_congr_ae`, `MeasureTheory.dPrimeSmoothening_congr_ae`.
- **Lebesgue differentiation**:
  `MeasureTheory.ae_tendsto_setLAverage_enorm_sub_of_locallyIntegrable`,
  `MeasureTheory.ae_tendsto_haarAverage_norm_sub`,
  `MeasureTheory.measure_compl_dPrimeLebesgueSet`,
  `MeasureTheory.ae_tendsto_haarAverage`,
  `MeasureTheory.measure_compl_dPrimeRegSet`,
  `MeasureTheory.dPrimeSmoothening_ae_eq`,
  `MeasureTheory.ae_restrict_dPrimeRegSet_tendsto_haarAverage`,
  `MeasureTheory.lebesgueDifferentiation_haar`,
  `MeasureTheory.lebesgueDifferentiation_lca`,
  `MeasureTheory.lebesgueDifferentiation_lca_integrable`.
- **Strict inclusion of the Lebesgue set in the regularity set**:
  `MeasureTheory.exists_dPrimeLebesgueSet_ssubset_dPrimeRegSet`.
- **Multiplication by continuous functions**:
  `MeasureTheory.norm_haarAverage_smul_sub_le`,
  `MeasureTheory.tendsto_haarAverage_smul_sub_zero_of_eventually_le`,
  `MeasureTheory.tendsto_haarAverage_smul_of_dPrimeMaximal_lt_top`,
  `MeasureTheory.tendsto_haarAverage_mul_of_nonneg`,
  `MeasureTheory.tendsto_haarAverage_smul_of_mem_dPrimeLebesgueSet`,
  `MeasureTheory.ae_tendsto_haarAverage_smul`,
  `MeasureTheory.dPrimeSmoothening_smul_ae_eq`,
  `MeasureTheory.tendsto_haarAverage_mul_complex_of_dPrimeMaximal_lt_top`,
  `MeasureTheory.ae_tendsto_haarAverage_mul_complex`.

## References

- R. E. Edwards and E. Hewitt, *Pointwise limits for sequences of convolution operators*,
  Acta Math. **113** (1965), 181–218, §2.
- G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed., Wiley (1999),
  §3.4 and §7.1.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory

/-! ### Regularity Set, Generalized Lebesgue Set, and Smoothening -/

section LebesgueSetDef

variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E]

/-- The **generalized Lebesgue set** of `f` along a sequence `U`: the set of points `x` at which
the $L^1$-oscillation averages `⨍ y in x • U k, ‖f y - f x‖ ∂μ` converge to `0`. -/
def dPrimeLebesgueSet (μ : Measure G) (U : ℕ → Set G) (f : G → E) : Set G :=
  {x : G | Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0)}

/-- Membership characterization of `MeasureTheory.dPrimeLebesgueSet`. -/
@[simp, grind =]
theorem mem_dPrimeLebesgueSet_iff {μ : Measure G} {U : ℕ → Set G} {f : G → E} {x : G} :
    x ∈ dPrimeLebesgueSet μ U f ↔
      Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) :=
  Iff.rfl

end LebesgueSetDef

section RegAndSmoothening

variable {G E : Type*} [Group G] [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **regularity set** (set of points of convergence) of the Haar averages
`k ↦ haarAverage μ U k f x`. -/
def dPrimeRegSet (μ : Measure G) (U : ℕ → Set G) (f : G → E) : Set G :=
  {x : G | ∃ L : E, Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 L)}

/-- Membership characterization of `MeasureTheory.dPrimeRegSet`. -/
@[simp, grind =]
theorem mem_dPrimeRegSet_iff {μ : Measure G} {U : ℕ → Set G} {f : G → E} {x : G} :
    x ∈ dPrimeRegSet μ U f ↔
      ∃ L : E, Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 L) :=
  Iff.rfl

/-- The **smoothening** of `f` along `U`: the pointwise limit `limUnder atTop` of the Haar
averages `k ↦ haarAverage μ U k f x`. -/
noncomputable def dPrimeSmoothening (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) : E :=
  limUnder atTop (fun k ↦ haarAverage μ U k f x)

/-- Definitional unfolding of `MeasureTheory.dPrimeSmoothening`. -/
theorem dPrimeSmoothening_def (μ : Measure G) (U : ℕ → Set G) (f : G → E) (x : G) :
    dPrimeSmoothening μ U f x = limUnder atTop (fun k ↦ haarAverage μ U k f x) :=
  rfl

/-- At every point `x` in the regularity set `dPrimeRegSet μ U f`, the Haar averages converge to
`dPrimeSmoothening μ U f x`. -/
theorem tendsto_haarAverage_dPrimeSmoothening {μ : Measure G} {U : ℕ → Set G} {f : G → E} {x : G}
    (hx : x ∈ dPrimeRegSet μ U f) :
    Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (dPrimeSmoothening μ U f x)) := by
  obtain ⟨L, hL⟩ := hx
  rw [dPrimeSmoothening_def, hL.limUnder_eq]
  exact hL

/-- Whenever `haarAverage μ U k f x → L`, the smoothening equals `L`. -/
theorem dPrimeSmoothening_eq_of_tendsto {μ : Measure G} {U : ℕ → Set G} {f : G → E} {x : G}
    {L : E} (h : Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 L)) :
    dPrimeSmoothening μ U f x = L :=
  h.limUnder_eq

/-- Almost everywhere equal functions have identical regularity sets. -/
theorem dPrimeRegSet_congr_ae {μ : Measure G} {U : ℕ → Set G} {f g : G → E} (h : f =ᵐ[μ] g) :
    dPrimeRegSet μ U f = dPrimeRegSet μ U g := by
  ext x
  simp only [mem_dPrimeRegSet_iff]
  have havg : (fun k ↦ haarAverage μ U k f x) = (fun k ↦ haarAverage μ U k g x) :=
    funext fun k ↦ haarAverage_congr_ae h x
  rw [havg]

/-- Almost everywhere equal functions have identically equal smoothenings everywhere. -/
theorem dPrimeSmoothening_congr_ae {μ : Measure G} {U : ℕ → Set G} {f g : G → E}
    (h : f =ᵐ[μ] g) (x : G) :
    dPrimeSmoothening μ U f x = dPrimeSmoothening μ U g x := by
  have havg : (fun k ↦ haarAverage μ U k f x) = (fun k ↦ haarAverage μ U k g x) :=
    funext fun k ↦ haarAverage_congr_ae h x
  rw [dPrimeSmoothening_def, dPrimeSmoothening_def, havg]

end RegAndSmoothening

section LebesgueToReg

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- At every point `x ∈ dPrimeLebesgueSet μ U f`, the Haar averages of a locally integrable
function `f` converge to `f x`. -/
theorem tendsto_haarAverage_of_mem_dPrimeLebesgueSet {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ)
    {x : G} (hx : x ∈ dPrimeLebesgueSet μ U f) :
    Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ norm_haarAverage_sub_le hU x k (hU.integrableOn_smul hf x k)) hx

/-- The generalized Lebesgue set is contained in the regularity set for every locally integrable
function. -/
theorem dPrimeLebesgueSet_subset_dPrimeRegSet {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    dPrimeLebesgueSet μ U f ⊆ dPrimeRegSet μ U f :=
  fun _ hx ↦ ⟨_, tendsto_haarAverage_of_mem_dPrimeLebesgueSet hU hf hx⟩

/-- At every generalized Lebesgue point `x ∈ dPrimeLebesgueSet μ U f`, the smoothening equals
`f x`. -/
theorem dPrimeSmoothening_eq_of_mem_dPrimeLebesgueSet {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ)
    {x : G} (hx : x ∈ dPrimeLebesgueSet μ U f) :
    dPrimeSmoothening μ U f x = f x :=
  dPrimeSmoothening_eq_of_tendsto (tendsto_haarAverage_of_mem_dPrimeLebesgueSet hU hf hx)

end LebesgueToReg

/-! ### Lebesgue Differentiation Theorem on Second-Countable Locally Compact Groups -/

section Differentiation

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Local extended-norm Lebesgue differentiation**: for any locally integrable `f : G → E` on a
second-countable locally compact Hausdorff group with a $D'$-sequence `U`, the extended-norm
oscillation averages `⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ` converge to `0` for `μ`-almost every
`x`. -/
theorem ae_tendsto_setLAverage_enorm_sub_of_locallyIntegrable {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ ⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ) atTop (𝓝 0) := by
  obtain ⟨V, hVopen, hVuniv, hVint⟩ := hf.exists_nat_integrableOn
  have hae_all : ∀ᵐ x ∂μ, ∀ n : ℕ,
      Tendsto (fun k ↦
        ⨍⁻ y in x • U k, ‖(V n).indicator f y - (V n).indicator f x‖ₑ ∂μ) atTop (𝓝 0) :=
    ae_all_iff.mpr fun n ↦
      ae_tendsto_setLAverage_enorm_sub_of_integrable hU
        ((hVint n).integrable_indicator (hVopen n).measurableSet)
  filter_upwards [hae_all] with x hx
  have hxU : x ∈ ⋃ n, V n := hVuniv.symm ▸ Set.mem_univ x
  obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxU
  have hnhds : (fun u : G ↦ x * u) ⁻¹' V n ∈ 𝓝 (1 : G) := by
    have hcont : ContinuousAt (fun u : G ↦ x * u) 1 := (continuous_const_mul x).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [mul_one] using (hVopen n).mem_nhds hxn)
  refine (hx n).congr' ?_
  filter_upwards [hU.tendsto_nhds_one _ hnhds] with k hk
  refine setLAverage_congr_fun (hU.measurableSet_smul x k) fun y hy ↦ ?_
  obtain ⟨u, hu, rfl⟩ := hy
  have hxu : x * u ∈ V n := hk hu
  change ‖(V n).indicator f (x * u) - (V n).indicator f x‖ₑ = ‖f (x * u) - f x‖ₑ
  rw [Set.indicator_of_mem hxu, Set.indicator_of_mem hxn]

/-- **$L^1$-oscillation Lebesgue differentiation**: for any locally integrable `f : G → E`,
`⨍ y in x • U k, ‖f y - f x‖ ∂μ → 0` for `μ`-almost every `x ∈ G`. -/
theorem ae_tendsto_haarAverage_norm_sub {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ ⨍ y in x • U k, ‖f y - f x‖ ∂μ) atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_setLAverage_enorm_sub_of_locallyIntegrable hU hf] with x hx
  have hreal : Tendsto (fun k ↦ (⨍⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ).toReal) atTop (𝓝 0) := by
    have hcomp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hx
    simpa [Function.comp_def, ENNReal.toReal_zero] using hcomp
  refine hreal.congr fun k ↦ ?_
  have hμfin : μ (x • U k) ≠ ∞ := by rw [hU.measure_smul]; exact hU.measure_ne_top k
  rw [setLAverage_eq, ENNReal.toReal_div, setAverage_eq, smul_eq_mul, div_eq_inv_mul,
    ← measureReal_def]
  congr 1
  have hlint : ∫⁻ y in x • U k, ‖f y - f x‖ₑ ∂μ =
      ENNReal.ofReal (∫ y in x • U k, ‖f y - f x‖ ∂μ) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm]
    exact (hU.integrableOn_smul hf x k).sub (integrableOn_const hμfin)
  rw [hlint, ENNReal.toReal_ofReal (setIntegral_nonneg (hU.measurableSet_smul x k)
    fun _ _ ↦ norm_nonneg _)]

/-- The complement of the generalized Lebesgue set `dPrimeLebesgueSet μ U f` is `μ`-null. -/
theorem measure_compl_dPrimeLebesgueSet {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    μ (dPrimeLebesgueSet μ U f)ᶜ = 0 :=
  ae_iff.mp (ae_tendsto_haarAverage_norm_sub hU hf)

variable [CompleteSpace E]

/-- **Lebesgue Differentiation Theorem**: for any locally integrable `f : G → E` into a real
Banach space `E`, `haarAverage μ U k f x → f x` for `μ`-almost every `x ∈ G`. -/
theorem ae_tendsto_haarAverage {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (f x)) := by
  filter_upwards [ae_tendsto_haarAverage_norm_sub hU hf] with x hx
  exact tendsto_haarAverage_of_mem_dPrimeLebesgueSet hU hf hx

/-- The complement of the regularity set `dPrimeRegSet μ U f` is `μ`-null. -/
theorem measure_compl_dPrimeRegSet {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    μ (dPrimeRegSet μ U f)ᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr (dPrimeLebesgueSet_subset_dPrimeRegSet hU hf))
    (measure_compl_dPrimeLebesgueSet hU hf)

/-- The smoothening `dPrimeSmoothening μ U f` agrees with `f` `μ`-almost everywhere. -/
theorem dPrimeSmoothening_ae_eq {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    dPrimeSmoothening μ U f =ᵐ[μ] f := by
  filter_upwards [ae_tendsto_haarAverage hU hf] with x hx
  exact dPrimeSmoothening_eq_of_tendsto hx

/-- For `μ`-almost every `x` in the regularity set `dPrimeRegSet μ U f`, the Haar averages
converge to `f x`. -/
theorem ae_restrict_dPrimeRegSet_tendsto_haarAverage {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂(μ.restrict (dPrimeRegSet μ U f)),
      Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (f x)) :=
  ae_restrict_of_ae (ae_tendsto_haarAverage hU hf)

/-- **Combined Lebesgue Differentiation Theorem** for a second-countable locally compact Hausdorff
group `G`, left Haar measure `μ`, $D'$-sequence `U`, and locally integrable `f : G → E` into a
real Banach space `E`. -/
theorem lebesgueDifferentiation_haar {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → E} (hf : LocallyIntegrable f μ) :
    (∀ k, Continuous (haarAverage μ U k f)) ∧
    (∀ᵐ x ∂μ, ∃ L : E, Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 L)) ∧
    μ (dPrimeRegSet μ U f)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (f x))) ∧
    dPrimeSmoothening μ U f =ᵐ[μ] f :=
  ⟨fun k ↦ continuous_haarAverage_of_locallyIntegrable hU hf k,
    (ae_tendsto_haarAverage hU hf).mono fun _ hx ↦ ⟨_, hx⟩,
    measure_compl_dPrimeRegSet hU hf,
    ae_tendsto_haarAverage hU hf,
    dPrimeSmoothening_ae_eq hU hf⟩

end Differentiation

section AbelianSpecialization

variable {G : Type*} [CommGroup G] [UniformSpace G] [IsUniformGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- **Lebesgue Differentiation Theorem for Hausdorff locally compact abelian groups** (complex
locally integrable functions): each Haar average is continuous and uniformly continuous on compact
subsets, the regularity set has negligible complement, and the averages converge almost everywhere
to `f`. -/
theorem lebesgueDifferentiation_lca {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    (∀ k, Continuous (haarAverage μ U k f)) ∧
    (∀ k, ∀ K : Set G, IsCompact K → UniformContinuousOn (haarAverage μ U k f) K) ∧
    μ (dPrimeRegSet μ U f)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (f x))) ∧
    dPrimeSmoothening μ U f =ᵐ[μ] f :=
  ⟨fun k ↦ continuous_haarAverage_of_locallyIntegrable hU hf k,
    fun k _ hK ↦ uniformContinuousOn_haarAverage_of_isCompact hU hf hK k,
    measure_compl_dPrimeRegSet hU hf,
    ae_tendsto_haarAverage hU hf,
    dPrimeSmoothening_ae_eq hU hf⟩

/-- **Lebesgue Differentiation Theorem for integrable complex functions on Hausdorff locally compact
abelian groups**: each Haar average is globally uniformly continuous on `G`, the regularity set has
negligible complement, and the averages converge almost everywhere to `f`. -/
theorem lebesgueDifferentiation_lca_integrable {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {f : G → ℂ} (hf : Integrable f μ) :
    (∀ k, UniformContinuous (haarAverage μ U k f)) ∧
    μ (dPrimeRegSet μ U f)ᶜ = 0 ∧
    (∀ᵐ x ∂μ, Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 (f x))) ∧
    dPrimeSmoothening μ U f =ᵐ[μ] f :=
  ⟨fun k ↦ uniformContinuous_haarAverage_of_integrable hU hf k,
    measure_compl_dPrimeRegSet hU hf.locallyIntegrable,
    ae_tendsto_haarAverage hU hf.locallyIntegrable,
    dPrimeSmoothening_ae_eq hU hf.locallyIntegrable⟩

end AbelianSpecialization

/-! ### Strict Inclusion of the Lebesgue Set in the Regularity Set -/

section StrictInclusionWitness

private noncomputable def signStepReal (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

private lemma integral_Ioo_signStepReal (r : ℝ) (hr : 0 < r) :
    ∫ t in Set.Ioo (-r) r, signStepReal t = 0 := by
  have h1 : ∫ t in Set.Ioo (-r) r, signStepReal t = ∫ t in (-r)..r, signStepReal t := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h1]
  have hint1 : IntervalIntegrable signStepReal volume (-r) 0 := by
    have hcongr : Set.EqOn signStepReal (fun _ ↦ (-1 : ℝ)) (Set.Ioo (-r) 0) := by
      intro t ht
      simp [signStepReal, not_le.mpr ht.2]
    exact (intervalIntegrable_const (c := (-1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr <| by
        rw [Set.uIoc_of_le (by linarith : -r ≤ 0)]
        have hzero : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hzero] with t ht hmem
        exact (hcongr ⟨hmem.1, lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp ht)⟩).symm)
  have hint2 : IntervalIntegrable signStepReal volume 0 r := by
    have hcongr : Set.EqOn signStepReal (fun _ ↦ (1 : ℝ)) (Set.Ioc 0 r) := by
      intro t ht
      simp [signStepReal, ht.1.le]
    exact (intervalIntegrable_const (c := (1 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr <|
        Eventually.of_forall fun t ht ↦ by
          rw [Set.uIoc_of_le hr.le] at ht
          exact (hcongr ht).symm)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ t in (-r)..0, signStepReal t = -r := by
    have hEq : ∫ t in (-r)..0, signStepReal t = ∫ _ in (-r)..0, (-1 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [signStepReal, not_le.mpr ht.2]
    rw [hEq, intervalIntegral.integral_const]
    ring
  have hright : ∫ t in (0 : ℝ)..r, signStepReal t = r := by
    have hEq : ∫ t in (0 : ℝ)..r, signStepReal t = ∫ _ in (0 : ℝ)..r, (1 : ℝ) := by
      rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp [signStepReal, ht.1.le]
    rw [hEq, intervalIntegral.integral_const]
    ring
  rw [hleft, hright, neg_add_cancel]

private lemma integral_Ioo_abs_signStepReal_sub_one (r : ℝ) (hr : 0 < r) :
    ∫ t in Set.Ioo (-r) r, |signStepReal t - 1| = 2 * r := by
  have h1 : ∫ t in Set.Ioo (-r) r, |signStepReal t - 1| =
      ∫ t in (-r)..r, |signStepReal t - 1| := by
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [h1]
  have hint1 : IntervalIntegrable (fun t ↦ |signStepReal t - 1|) volume (-r) 0 := by
    refine (intervalIntegrable_const (c := (2 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    rw [Set.uIoc_of_le (by linarith : -r ≤ 0)]
    filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))] with t ht hmem
    have hlt : t < 0 := lt_of_le_of_ne hmem.2 (Set.mem_compl_singleton_iff.mp ht)
    simp [signStepReal, not_le.mpr hlt]
    norm_num
  have hint2 : IntervalIntegrable (fun t ↦ |signStepReal t - 1|) volume 0 r := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr ?_)
    rw [Set.uIoc_of_le hr.le]
    exact Eventually.of_forall fun t ht ↦ by simp [signStepReal, ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hleft : ∫ t in (-r)..0, |signStepReal t - 1| = 2 * r := by
    have hEq : ∫ t in (-r)..0, |signStepReal t - 1| = ∫ _ in (-r)..0, (2 : ℝ) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.integral_Ioc_eq_integral_Ioo,
        MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      simp [signStepReal, not_le.mpr ht.2]
      norm_num
    rw [hEq, intervalIntegral.integral_const]
    ring
  have hright : ∫ t in (0 : ℝ)..r, |signStepReal t - 1| = 0 := by
    have hEq : ∫ t in (0 : ℝ)..r, |signStepReal t - 1| = ∫ _ in (0 : ℝ)..r, (0 : ℝ) := by
      rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      simp [signStepReal, ht.1.le]
    rw [hEq, intervalIntegral.integral_const]
    simp
  rw [hleft, hright, add_zero]

/-- On `(Multiplicative ℝ, mulRealHaar)` with the dyadic $D'$-sequence `dyadicMulRealU`, the
generalized Lebesgue set `dPrimeLebesgueSet` can be strictly smaller than the regularity set
`dPrimeRegSet`: the step function `x ↦ if 0 ≤ x.toAdd then 1 else -1` is locally integrable with
`1 ∈ dPrimeRegSet` (its symmetric averages all vanish) yet `1 ∉ dPrimeLebesgueSet`. -/
theorem exists_dPrimeLebesgueSet_ssubset_dPrimeRegSet :
    ∃ f : Multiplicative ℝ → ℝ,
      LocallyIntegrable f mulRealHaar ∧
      dPrimeLebesgueSet mulRealHaar dyadicMulRealU f ⊂
        dPrimeRegSet mulRealHaar dyadicMulRealU f := by
  let f : Multiplicative ℝ → ℝ := fun x ↦ signStepReal x.toAdd
  have hf_meas : Measurable f := by
    have hset : MeasurableSet {x : Multiplicative ℝ | (0 : ℝ) ≤ x.toAdd} :=
      measurableSet_le measurable_const continuous_toAdd.measurable
    exact measurable_const.ite hset measurable_const
  have hf_loc : LocallyIntegrable f mulRealHaar := by
    refine (locallyIntegrable_const (1 : ℝ)).mono hf_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    dsimp [f, signStepReal]
    split_ifs <;> norm_num
  refine ⟨f, hf_loc,
    Set.ssubset_iff_subset_ne.mpr
      ⟨dPrimeLebesgueSet_subset_dPrimeRegSet isDPrimeSequence_dyadicMulReal hf_loc, ?_⟩⟩
  intro hEq
  have h1_reg : (1 : Multiplicative ℝ) ∈ dPrimeRegSet mulRealHaar dyadicMulRealU f := by
    refine ⟨0, ?_⟩
    have hzero : ∀ k : ℕ, haarAverage mulRealHaar dyadicMulRealU k f 1 = 0 := by
      intro k
      have h1 : (1 : Multiplicative ℝ) = Multiplicative.ofAdd (0 : ℝ) := rfl
      rw [h1, haarAverage_dyadicMulReal_eq]
      simp only [zero_sub, zero_add]
      have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
      have hint : ∫ y in Set.Ioo (-(2⁻¹ : ℝ) ^ k) ((2⁻¹ : ℝ) ^ k), f (Multiplicative.ofAdd y) =
          0 := by
        simpa [f] using integral_Ioo_signStepReal ((2⁻¹ : ℝ) ^ k) hpos
      rw [hint, smul_zero]
    simp_rw [hzero]
    exact tendsto_const_nhds
  have h1_leb : (1 : Multiplicative ℝ) ∈ dPrimeLebesgueSet mulRealHaar dyadicMulRealU f :=
    hEq ▸ h1_reg
  have hosc : ∀ k : ℕ, ⨍ y in (1 : Multiplicative ℝ) • dyadicMulRealU k,
      ‖f y - f 1‖ ∂mulRealHaar = 1 := by
    intro k
    have h1 : (1 : Multiplicative ℝ) = Multiplicative.ofAdd (0 : ℝ) := rfl
    have havg : ⨍ y in (1 : Multiplicative ℝ) • dyadicMulRealU k, ‖f y - f 1‖ ∂mulRealHaar =
        haarAverage mulRealHaar dyadicMulRealU k (fun y ↦ ‖f y - f 1‖) 1 := rfl
    rw [havg, h1, haarAverage_dyadicMulReal_eq]
    simp only [zero_sub, zero_add]
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
    have hsign0 : signStepReal 0 = 1 := by simp [signStepReal]
    have hint : ∫ y in Set.Ioo (-(2⁻¹ : ℝ) ^ k) ((2⁻¹ : ℝ) ^ k),
        ‖f (Multiplicative.ofAdd y) - f (Multiplicative.ofAdd 0)‖ = 2 * (2⁻¹ : ℝ) ^ k := by
      simpa [f, hsign0, Real.norm_eq_abs] using
        integral_Ioo_abs_signStepReal_sub_one ((2⁻¹ : ℝ) ^ k) hpos
    rw [hint, smul_eq_mul, inv_mul_cancel₀ (by positivity)]
  rw [mem_dPrimeLebesgueSet_iff] at h1_leb
  simp_rw [hosc] at h1_leb
  exact zero_ne_one (tendsto_nhds_unique h1_leb tendsto_const_nhds)

end StrictInclusionWitness

/-! ### Multiplication by Continuous Functions -/

section MultiplicationByContinuous

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [SMulCommClass ℝ 𝕜 E]

/-- Quantitative estimate for multiplying a locally integrable function `f` by a scalar function
`φ`: if `‖φ y - φ x‖ ≤ M` on `x • U k`, then
`‖A_{U_k}(φ • f)(x) - φ(x) • A_{U_k}(f)(x)‖ ≤ M * ⨍ y in x • U k, ‖f y‖ ∂μ`. -/
theorem norm_haarAverage_smul_sub_le {μ : Measure G}
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → 𝕜} {f : G → E}
    {x : G} {k : ℕ} {M : ℝ}
    (hφf : IntegrableOn (fun y ↦ φ y • f y) (x • U k) μ)
    (hf : IntegrableOn f (x • U k) μ)
    (hM : ∀ y ∈ x • U k, ‖φ y - φ x‖ ≤ M) :
    ‖haarAverage μ U k (fun y ↦ φ y • f y) x - φ x • haarAverage μ U k f x‖ ≤
      M * ⨍ y in x • U k, ‖f y‖ ∂μ := by
  have hconst_int : IntegrableOn (fun y ↦ φ x • f y) (x • U k) μ := hf.smul (φ x)
  have hsub_eq : haarAverage μ U k (fun y ↦ φ y • f y) x - φ x • haarAverage μ U k f x =
      haarAverage μ U k (fun y ↦ (φ y - φ x) • f y) x := by
    rw [← haarAverage_smul, ← haarAverage_sub hφf hconst_int]
    simp_rw [sub_smul]
  rw [hsub_eq]
  have hμinv : 0 ≤ (μ.real (x • U k))⁻¹ := inv_nonneg.mpr measureReal_nonneg
  have hnorm_int : IntegrableOn (fun y ↦ ‖(φ y - φ x) • f y‖) (x • U k) μ := by
    have hdiff : IntegrableOn (fun y ↦ (φ y - φ x) • f y) (x • U k) μ :=
      (hφf.sub hconst_int).congr_fun (fun y _ ↦ by simp [sub_smul]) (hU.measurableSet_smul x k)
    exact hdiff.norm
  have hdom : IntegrableOn (fun y ↦ M * ‖f y‖) (x • U k) μ := hf.norm.const_mul M
  have hmono : ∫ y in x • U k, ‖(φ y - φ x) • f y‖ ∂μ ≤ ∫ y in x • U k, M * ‖f y‖ ∂μ :=
    setIntegral_mono_on hnorm_int hdom (hU.measurableSet_smul x k) fun y hy ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg _)
  calc
    ‖haarAverage μ U k (fun y ↦ (φ y - φ x) • f y) x‖
        ≤ ⨍ y in x • U k, ‖(φ y - φ x) • f y‖ ∂μ := norm_haarAverage_le μ U k _ x
    _ = (μ.real (x • U k))⁻¹ * ∫ y in x • U k, ‖(φ y - φ x) • f y‖ ∂μ := by
          rw [setAverage_eq, smul_eq_mul]
    _ ≤ (μ.real (x • U k))⁻¹ * ∫ y in x • U k, M * ‖f y‖ ∂μ :=
          mul_le_mul_of_nonneg_left hmono hμinv
    _ = M * ((μ.real (x • U k))⁻¹ * ∫ y in x • U k, ‖f y‖ ∂μ) := by
          rw [integral_const_mul]; ring
    _ = M * ⨍ y in x • U k, ‖f y‖ ∂μ := by rw [setAverage_eq, smul_eq_mul]

/-- If `φ` is continuous at `x`, `f` is locally integrable, and the $L^1$-averages
`⨍ y in x • U k, ‖f y‖ ∂μ` are eventually bounded above, then the commutator
`A_{U_k}(φ • f)(x) - φ(x) • A_{U_k}(f)(x)` converges to `0`. -/
theorem tendsto_haarAverage_smul_sub_zero_of_eventually_le {μ : Measure G}
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → 𝕜} {f : G → E} {x : G}
    (hφ : ContinuousAt φ x) (hφf_loc : LocallyIntegrable (fun y ↦ φ y • f y) μ)
    (hf : LocallyIntegrable f μ)
    {B : ℝ} (hB : ∀ᶠ k in atTop, ⨍ y in x • U k, ‖f y‖ ∂μ ≤ B) :
    Tendsto (fun k ↦ haarAverage μ U k (fun y ↦ φ y • f y) x -
      φ x • haarAverage μ U k f x) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B' : ℝ := max B 1
  have hB'pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hδpos : 0 < ε / (2 * B') := by positivity
  have hnhds : φ ⁻¹' Metric.ball (φ x) (ε / (2 * B')) ∈ 𝓝 x :=
    hφ.preimage_mem_nhds (Metric.ball_mem_nhds _ hδpos)
  have hmul : (fun u : G ↦ x * u) ⁻¹' (φ ⁻¹' Metric.ball (φ x) (ε / (2 * B'))) ∈ 𝓝 (1 : G) := by
    have hcont : ContinuousAt (fun u : G ↦ x * u) 1 := (continuous_const_mul x).continuousAt
    exact hcont.preimage_mem_nhds (by simpa [mul_one] using hnhds)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hU.tendsto_nhds_one _ hmul)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hB
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
  rw [dist_zero_right]
  have hM : ∀ y ∈ x • U k, ‖φ y - φ x‖ ≤ ε / (2 * B') := by
    rintro y ⟨u, hu, rfl⟩
    have hmem : φ (x * u) ∈ Metric.ball (φ x) (ε / (2 * B')) :=
      hN₁ k (le_trans (le_max_left N₁ N₂) hk) hu
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hmem).le
  have hbound := norm_haarAverage_smul_sub_le hU (hU.integrableOn_smul hφf_loc x k)
    (hU.integrableOn_smul hf x k) hM
  have havg_le : ⨍ y in x • U k, ‖f y‖ ∂μ ≤ B' :=
    (hN₂ k (le_trans (le_max_right N₁ N₂) hk)).trans (le_max_left B 1)
  calc
    ‖haarAverage μ U k (fun y ↦ φ y • f y) x - φ x • haarAverage μ U k f x‖
        ≤ (ε / (2 * B')) * ⨍ y in x • U k, ‖f y‖ ∂μ := hbound
    _ ≤ (ε / (2 * B')) * B' := mul_le_mul_of_nonneg_left havg_le hδpos.le
    _ = ε / 2 := by field_simp [hB'pos.ne']
    _ < ε := half_lt_self hε

/-- Pointwise multiplication theorem at any point where the maximal function `dPrimeMaximal μ U f x`
is finite: if `φ` is continuous, `f` is locally integrable, and `A_{U_k}(f)(x) → L`, then
`A_{U_k}(φ • f)(x) → φ(x) • L`. -/
theorem tendsto_haarAverage_smul_of_dPrimeMaximal_lt_top [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopologyEither G 𝕜] {μ : Measure G}
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → 𝕜} (hφ : Continuous φ)
    {f : G → E} (hf : LocallyIntegrable f μ) {x : G}
    (hmax : dPrimeMaximal μ U f x < ∞) {L : E}
    (hL : Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 L)) :
    Tendsto (fun k ↦ haarAverage μ U k (fun y ↦ φ y • f y) x) atTop (𝓝 (φ x • L)) := by
  have hφf_loc : LocallyIntegrable (fun y ↦ φ y • f y) μ :=
    hf.continuous_smul hφ
  have hB : ∀ᶠ k in atTop, ⨍ y in x • U k, ‖f y‖ ∂μ ≤ (dPrimeMaximal μ U f x).toReal := by
    refine Eventually.of_forall fun k ↦ ?_
    have hle : ⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ ≤ dPrimeMaximal μ U f x :=
      setLAverage_le_dPrimeMaximal μ U f x k
    have htoReal := ENNReal.toReal_mono hmax.ne hle
    have hEq : (⨍⁻ y in x • U k, ‖f y‖ₑ ∂μ).toReal = ⨍ y in x • U k, ‖f y‖ ∂μ := by
      rw [setLAverage_eq, ENNReal.toReal_div, setAverage_eq, smul_eq_mul, div_eq_inv_mul,
        ← measureReal_def]
      congr 1
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hU.integrableOn_smul hf x k),
        ENNReal.toReal_ofReal (setIntegral_nonneg (hU.measurableSet_smul x k)
          fun _ _ ↦ norm_nonneg _)]
    exact hEq ▸ htoReal
  have hdiff := tendsto_haarAverage_smul_sub_zero_of_eventually_le hU hφ.continuousAt hφf_loc hf hB
  have hscaled : Tendsto (fun k ↦ φ x • haarAverage μ U k f x) atTop (𝓝 (φ x • L)) :=
    hL.const_smul (φ x)
  simpa using hdiff.add hscaled

/-- At every generalized Lebesgue point `x ∈ dPrimeLebesgueSet μ U f`, multiplying `f` by any
continuous function `φ` preserves convergence: `A_{U_k}(φ • f)(x) → φ(x) • f(x)`. -/
theorem tendsto_haarAverage_smul_of_mem_dPrimeLebesgueSet [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopologyEither G 𝕜] [CompleteSpace E]
    {μ : Measure G} [μ.IsHaarMeasure] {U : ℕ → Set G} (hU : IsDPrimeSequence μ U)
    {φ : G → 𝕜} (hφ : Continuous φ) {f : G → E} (hf : LocallyIntegrable f μ)
    {x : G} (hx : x ∈ dPrimeLebesgueSet μ U f) :
    Tendsto (fun k ↦ haarAverage μ U k (fun y ↦ φ y • f y) x) atTop (𝓝 (φ x • f x)) := by
  have hφf_loc : LocallyIntegrable (fun y ↦ φ y • f y) μ := hf.continuous_smul hφ
  have hB : ∀ᶠ k in atTop, ⨍ y in x • U k, ‖f y‖ ∂μ ≤ ‖f x‖ + 1 := by
    filter_upwards [hx.eventually (gt_mem_nhds zero_lt_one)] with k hk
    have hμfin : μ (x • U k) ≠ ∞ := by rw [hU.measure_smul]; exact hU.measure_ne_top k
    have hμ0 : μ (x • U k) ≠ 0 := by rw [hU.measure_smul]; exact hU.measure_ne_zero k
    have hint1 : IntegrableOn (fun y ↦ ‖f y‖) (x • U k) μ := (hU.integrableOn_smul hf x k).norm
    have hint_sub : IntegrableOn (fun y ↦ ‖f y - f x‖) (x • U k) μ :=
      ((hU.integrableOn_smul hf x k).sub (integrableOn_const hμfin)).norm
    have hint_c : IntegrableOn (fun _ : G ↦ ‖f x‖) (x • U k) μ := integrableOn_const hμfin
    have hint2 : IntegrableOn (fun y ↦ ‖f y - f x‖ + ‖f x‖) (x • U k) μ := hint_sub.add hint_c
    have hmono : ∫ y in x • U k, ‖f y‖ ∂μ ≤ ∫ y in x • U k, (‖f y - f x‖ + ‖f x‖) ∂μ :=
      setIntegral_mono_on hint1 hint2 (hU.measurableSet_smul x k) fun y _ ↦ by
        simpa using norm_le_norm_sub_add (f y) (f x)
    have havg : ⨍ y in x • U k, ‖f y‖ ∂μ ≤ (⨍ y in x • U k, ‖f y - f x‖ ∂μ) + ‖f x‖ := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
      calc
        (μ.real (x • U k))⁻¹ * ∫ y in x • U k, ‖f y‖ ∂μ
            ≤ (μ.real (x • U k))⁻¹ * ∫ y in x • U k, (‖f y - f x‖ + ‖f x‖) ∂μ :=
              mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr measureReal_nonneg)
        _ = (μ.real (x • U k))⁻¹ *
              ((∫ y in x • U k, ‖f y - f x‖ ∂μ) + ∫ _ in x • U k, ‖f x‖ ∂μ) := by
              rw [integral_add hint_sub hint_c]
        _ = (μ.real (x • U k))⁻¹ * (∫ y in x • U k, ‖f y - f x‖ ∂μ) +
              ⨍ _ in x • U k, ‖f x‖ ∂μ := by
              rw [mul_add, setAverage_eq, smul_eq_mul]
        _ = (μ.real (x • U k))⁻¹ * (∫ y in x • U k, ‖f y - f x‖ ∂μ) + ‖f x‖ := by
              rw [setAverage_const hμ0 hμfin]
    linarith
  have hdiff := tendsto_haarAverage_smul_sub_zero_of_eventually_le hU hφ.continuousAt hφf_loc hf hB
  have hscaled : Tendsto (fun k ↦ φ x • haarAverage μ U k f x) atTop (𝓝 (φ x • f x)) :=
    (tendsto_haarAverage_of_mem_dPrimeLebesgueSet hU hf hx).const_smul (φ x)
  simpa using hdiff.add hscaled

end MultiplicationByContinuous

section NonnegMultiplication

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- For a nonnegative real-valued locally integrable function `f`, no auxiliary boundedness
assumption is needed: at every point `x` where `A_{U_k}(f)(x) → L`, multiplication by any
continuous real function `φ` satisfies `A_{U_k}(φ * f)(x) → φ(x) * L`. -/
theorem tendsto_haarAverage_mul_of_nonneg {μ : Measure G}
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → ℝ} (hφ : Continuous φ)
    {f : G → ℝ} (hf : LocallyIntegrable f μ) (hf_nonneg : ∀ᵐ y ∂μ, 0 ≤ f y)
    {x : G} {L : ℝ} (hL : Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 L)) :
    Tendsto (fun k ↦ haarAverage μ U k (fun y ↦ φ y * f y) x) atTop (𝓝 (φ x * L)) := by
  have hφf_loc : LocallyIntegrable (fun y ↦ φ y • f y) μ := hf.continuous_smul hφ
  have hnorm_eq : ∀ k : ℕ, ⨍ y in x • U k, ‖f y‖ ∂μ = haarAverage μ U k f x := by
    intro k
    rw [haarAverage_def, setAverage_eq, setAverage_eq]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf_nonneg] with y hy
    rw [Real.norm_of_nonneg hy]
  have hB : ∀ᶠ k in atTop, ⨍ y in x • U k, ‖f y‖ ∂μ ≤ L + 1 := by
    filter_upwards [hL.eventually (gt_mem_nhds (lt_add_one L))] with k hk
    rw [hnorm_eq k]
    exact hk.le
  have hdiff := tendsto_haarAverage_smul_sub_zero_of_eventually_le hU hφ.continuousAt hφf_loc hf hB
  have hscaled : Tendsto (fun k ↦ φ x • haarAverage μ U k f x) atTop (𝓝 (φ x • L)) :=
    hL.const_smul (φ x)
  simpa only [smul_eq_mul, sub_add_cancel, zero_add] using hdiff.add hscaled

end NonnegMultiplication

section AeMultiplication

variable {G 𝕜 E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] [CompleteSpace E]

/-- **Almost everywhere multiplication theorem for Haar averages**: for any locally integrable
`f : G → E` and continuous `φ : G → 𝕜`, `A_{U_k}(φ • f)(x) → φ(x) • dPrimeSmoothening μ U f x`
for `μ`-almost every `x ∈ G`. -/
theorem ae_tendsto_haarAverage_smul {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → 𝕜} (hφ : Continuous φ)
    {f : G → E} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ haarAverage μ U k (fun y ↦ φ y • f y) x) atTop
      (𝓝 (φ x • dPrimeSmoothening μ U f x)) := by
  filter_upwards [ae_dPrimeMaximal_lt_top_of_locallyIntegrable hU hf,
    ae_tendsto_haarAverage hU hf] with x hmax hconv
  have hreg : x ∈ dPrimeRegSet μ U f := ⟨f x, hconv⟩
  exact tendsto_haarAverage_smul_of_dPrimeMaximal_lt_top hU hφ hf hmax
    (tendsto_haarAverage_dPrimeSmoothening hreg)

/-- Almost everywhere multiplicativity of smoothening under continuous scalar multipliers. -/
theorem dPrimeSmoothening_smul_ae_eq {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → 𝕜} (hφ : Continuous φ)
    {f : G → E} (hf : LocallyIntegrable f μ) :
    dPrimeSmoothening μ U (fun y ↦ φ y • f y) =ᵐ[μ] fun x ↦ φ x • dPrimeSmoothening μ U f x := by
  filter_upwards [ae_tendsto_haarAverage_smul hU hφ hf] with x hx
  exact dPrimeSmoothening_eq_of_tendsto hx

end AeMultiplication

section ComplexMultiplication

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- Complex-valued pointwise multiplication theorem at any point where the maximal function
`dPrimeMaximal μ U f x` is finite: if `φ : G → ℂ` is continuous, `f : G → ℂ` is locally
integrable, and `A_{U_k}(f)(x) → L`, then `A_{U_k}(φ * f)(x) → φ(x) * L`. -/
theorem tendsto_haarAverage_mul_complex_of_dPrimeMaximal_lt_top {μ : Measure G}
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → ℂ} (hφ : Continuous φ)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) {x : G}
    (hmax : dPrimeMaximal μ U f x < ∞) {L : ℂ}
    (hL : Tendsto (fun k ↦ haarAverage μ U k f x) atTop (𝓝 L)) :
    Tendsto (fun k ↦ haarAverage μ U k (fun y ↦ φ y * f y) x) atTop (𝓝 (φ x * L)) :=
  tendsto_haarAverage_smul_of_dPrimeMaximal_lt_top hU hφ hf hmax hL

/-- Complex-valued almost everywhere multiplication theorem: for any locally integrable
`f : G → ℂ` and continuous `φ : G → ℂ` on a second-countable locally compact Hausdorff group,
`A_{U_k}(φ * f)(x) → φ(x) * dPrimeSmoothening μ U f x` for `μ`-almost every `x ∈ G`. -/
theorem ae_tendsto_haarAverage_mul_complex
    [SecondCountableTopology G] {μ : Measure G} [μ.IsHaarMeasure]
    {U : ℕ → Set G} (hU : IsDPrimeSequence μ U) {φ : G → ℂ} (hφ : Continuous φ)
    {f : G → ℂ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun k ↦ haarAverage μ U k (fun y ↦ φ y * f y) x) atTop
      (𝓝 (φ x * dPrimeSmoothening μ U f x)) :=
  ae_tendsto_haarAverage_smul hU hφ hf

end ComplexMultiplication

end MeasureTheory
