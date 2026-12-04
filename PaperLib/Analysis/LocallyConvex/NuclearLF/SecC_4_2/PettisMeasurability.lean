/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.GrothendieckPietsch
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import PaperLib.MeasureTheory.Integral.PettisDunford
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Pettis Measurability, Non-Normability of Nuclear Spaces, and a Weak-vs-Strong Counterexample

Three results supporting vector-valued integration and locally convex nuclear space theory:

1. **Pettis' separable measurability theorem** over `[RCLike 𝕜]`: a map `f : X → E` into a normed
   `𝕜`-space is `μ`-a.e. strongly measurable if and only if it is `μ`-a.e. separably valued and
   every continuous linear functional `φ : StrongDual 𝕜 E` makes `φ ∘ f` `μ`-a.e. measurable,
   together with the separable-space specialization and the corresponding Bochner integrability
   characterizations.
2. **Non-normability of infinite-dimensional Hausdorff nuclear spaces**: any Hausdorff normable
   nuclear space over `[RCLike 𝕜]` is finite-dimensional; equivalently, no infinite-dimensional
   nuclear space carries a compatible norm inducing its topology. As a concrete witness, the
   rapidly decreasing $\ell^1$-Köthe space is infinite-dimensional, nuclear, and non-normable.
3. **Sharpness counterexample in $\ell^2(\mathbb{N}, \mathbb{C})$**: on
   $(\mathbb{N}, \mathrm{count})$, the sequence $n \mapsto (n + 1)^{-1} e_n \in
   \ell^2(\mathbb{N}, \mathbb{C})$ is weakly integrable against every
   $\varphi \in (\ell^2(\mathbb{N}, \mathbb{C}))^*$ with scalar integral
   $\varphi(\sum_n (n + 1)^{-1} e_n)$, yet fails to be Bochner integrable because the harmonic
   series diverges.

## Main declarations

- `MeasureTheory.aestronglyMeasurable_of_isAESeparablyValued_of_forall_aemeasurable`
- `MeasureTheory.aestronglyMeasurable_iff_isAESeparablyValued_and_forall_aemeasurable`
- `MeasureTheory.aestronglyMeasurable_iff_forall_aemeasurable_of_separableSpace`
- `MeasureTheory.integrable_iff_forall_aemeasurable_and_hasFiniteIntegral`
- `MeasureTheory.integrable_iff_isAESeparablyValued_and_forall_aemeasurable_and_hasFiniteIntegral`
- `IsNuclearSpace.finiteDimensional_of_isNormableSpace`
- `IsNuclearSpace.not_isNormableSpace_of_infiniteDimensional`
- `IsNuclearSpace.no_norm_inducing_topology`
- `KoetheSpace.not_finiteDimensional_rapidlyDecreasing`
- `KoetheSpace.not_isNormableSpace_rapidlyDecreasing`
- `MeasureTheory.harmonicLpTwoSeq`, `MeasureTheory.norm_harmonicLpTwoSeq`,
  `MeasureTheory.harmonicLpTwoLimit`, `MeasureTheory.harmonicLpTwoLimit_apply`,
  `MeasureTheory.harmonicLpTwoLimit_ne_zero`, `MeasureTheory.hasSum_harmonicLpTwoSeq`,
  `MeasureTheory.summable_norm_apply_harmonicLpTwoSeq`,
  `MeasureTheory.integrable_apply_harmonicLpTwoSeq_count`,
  `MeasureTheory.integral_apply_harmonicLpTwoSeq_count`,
  `MeasureTheory.aestronglyMeasurable_harmonicLpTwoSeq_count`,
  `MeasureTheory.not_integrable_harmonicLpTwoSeq_count`

## Source correspondence

- J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, AMS, 1977:
  `MeasureTheory.aestronglyMeasurable_of_isAESeparablyValued_of_forall_aemeasurable`,
  `MeasureTheory.aestronglyMeasurable_iff_isAESeparablyValued_and_forall_aemeasurable`,
  `MeasureTheory.aestronglyMeasurable_iff_forall_aemeasurable_of_separableSpace`,
  `MeasureTheory.integrable_iff_forall_aemeasurable_and_hasFiniteIntegral`,
  `MeasureTheory.integrable_iff_isAESeparablyValued_and_forall_aemeasurable_and_hasFiniteIntegral`.
- F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967:
  `IsNuclearSpace.finiteDimensional_of_isNormableSpace`,
  `IsNuclearSpace.not_isNormableSpace_of_infiniteDimensional`,
  `IsNuclearSpace.no_norm_inducing_topology`,
  `KoetheSpace.not_finiteDimensional_rapidlyDecreasing`,
  `KoetheSpace.not_isNormableSpace_rapidlyDecreasing`.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ### Pettis' separable measurability theorem over `[RCLike 𝕜]` -/

namespace MeasureTheory

section PettisMeasurability

variable {𝕜 X E : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma ofReal_norm_eq_iSup_dual {F : Submodule 𝕜 E} {d : ℕ → F} (hd : DenseRange d)
    {φ : ℕ → StrongDual 𝕜 E} (hφ_norm : ∀ j, ‖φ j‖ ≤ 1)
    (hφ_eval : ∀ j, φ j (d j : E) = (‖(d j : E)‖ : 𝕜)) {z : E} (hz : z ∈ F) :
    ENNReal.ofReal ‖z‖ = ⨆ j : ℕ, ENNReal.ofReal ‖φ j z‖ := by
  have hle_norm : ∀ j : ℕ, ‖φ j z‖ ≤ ‖z‖ := fun j ↦
    ((φ j).le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) (hφ_norm j))
  have hsup_le : (⨆ j : ℕ, ENNReal.ofReal ‖φ j z‖) ≤ ENNReal.ofReal ‖z‖ :=
    iSup_le fun j ↦ ENNReal.ofReal_le_ofReal (hle_norm j)
  have hne_top : (⨆ j : ℕ, ENNReal.ofReal ‖φ j z‖) ≠ ⊤ :=
    ne_of_lt (hsup_le.trans_lt ENNReal.ofReal_lt_top)
  refine le_antisymm ?_ hsup_le
  refine (ENNReal.ofReal_le_iff_le_toReal hne_top).mpr ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd ⟨z, hz⟩ (ε / 2) (half_pos hε)
  rw [Subtype.dist_eq, dist_eq_norm] at hj
  have htri : ‖z‖ ≤ ‖(d j : E)‖ + ‖z - (d j : E)‖ := by
    simpa [sub_add_cancel] using (norm_add_le (z - (d j : E)) (d j : E)).trans_eq (add_comm _ _)
  have hdiff : ‖φ j (z - (d j : E))‖ ≤ ‖z - (d j : E)‖ :=
    ((φ j).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ_norm j))
  have hdj : ‖(d j : E)‖ = ‖φ j (d j : E)‖ := by
    rw [hφ_eval j, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
  have hphi_lb : ‖(d j : E)‖ ≤ ‖φ j z‖ + ‖z - (d j : E)‖ := by
    have hsub : φ j (d j : E) = φ j z - φ j (z - (d j : E)) := by
      rw [map_sub, sub_sub_cancel]
    have hle := norm_sub_le (φ j z) (φ j (z - (d j : E)))
    rw [← hsub, ← hdj] at hle
    linarith
  have hle_iSup : ‖φ j z‖ ≤ (⨆ k : ℕ, ENNReal.ofReal ‖φ k z‖).toReal := by
    have hle1 : ENNReal.ofReal ‖φ j z‖ ≤ ⨆ k : ℕ, ENNReal.ofReal ‖φ k z‖ :=
      le_iSup (fun k : ℕ ↦ ENNReal.ofReal ‖φ k z‖) j
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_mono hne_top hle1
  linarith

/-- **Pettis' separable measurability theorem** over `[RCLike 𝕜]`: if `f : X → E` is `μ`-a.e.
separably valued and `x ↦ φ (f x)` is `μ`-a.e. measurable for every `φ : StrongDual 𝕜 E`, then
`f` is `μ`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_isAESeparablyValued_of_forall_aemeasurable {f : X → E}
    (hsep : IsAESeparablyValued f μ)
    (hweak : ∀ φ : StrongDual 𝕜 E, AEMeasurable (fun x ↦ φ (f x)) μ) :
    AEStronglyMeasurable f μ := by
  classical
  obtain ⟨S, hS_sep, hS_ae⟩ := hsep
  let F : Submodule 𝕜 E := (Submodule.span 𝕜 S).topologicalClosure
  have hF_sep : IsSeparable (F : Set E) := by
    rw [Submodule.topologicalClosure_coe]
    exact hS_sep.span.closure
  have : SeparableSpace F := hF_sep.separableSpace
  have : SecondCountableTopology F := UniformSpace.secondCountable_of_separable F
  obtain ⟨d, hd⟩ := exists_dense_seq F
  choose φ hφ_norm hφ_eval using fun j : ℕ ↦ exists_dual_vector'' 𝕜 (d j : E)
  choose g hg_meas hg_ae using fun j : ℕ ↦ hweak (φ j)
  have hF_ae : ∀ᵐ x ∂μ, f x ∈ F := by
    filter_upwards [hS_ae] with x hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span hx)
  have hnull_all : ∀ᵐ x ∂μ, f x ∈ F ∧ ∀ j : ℕ, φ j (f x) = g j x :=
    hF_ae.and (ae_all_iff.mpr hg_ae)
  obtain ⟨M, hM_sub, hM_meas, hM_zero⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hnull_all)
  let f₀ : X → E := Mᶜ.indicator f
  have hf_ae_f₀ : f =ᵐ[μ] f₀ := by
    have hMc : ∀ᵐ x ∂μ, x ∈ Mᶜ := by
      rw [ae_iff]
      simpa only [Set.mem_compl_iff, not_not, Set.ofPred_mem_eq] using hM_zero
    filter_upwards [hMc] with x hx
    simp only [f₀, Set.indicator_of_mem hx]
  have hf₀_mem : ∀ x, f₀ x ∈ F := fun x ↦ by
    by_cases hxM : x ∈ M
    · have hnot : x ∉ Mᶜ := fun h ↦ h hxM
      simp only [f₀, Set.indicator_of_notMem hnot]
      exact F.zero_mem
    · have hmem : x ∈ Mᶜ := hxM
      simp only [f₀, Set.indicator_of_mem hmem]
      have hgood : f x ∈ F ∧ ∀ j : ℕ, φ j (f x) = g j x := by
        by_contra hbad
        exact hxM (hM_sub hbad)
      exact hgood.1
  have hφ_f₀_meas : ∀ j : ℕ, Measurable (fun x ↦ φ j (f₀ x)) := fun j ↦ by
    have heq : (fun x ↦ φ j (f₀ x)) = Mᶜ.indicator (g j) := by
      funext x
      by_cases hxM : x ∈ M
      · have hnot : x ∉ Mᶜ := fun h ↦ h hxM
        simp only [f₀, Set.indicator_of_notMem hnot, map_zero]
      · have hmem : x ∈ Mᶜ := hxM
        simp only [f₀, Set.indicator_of_mem hmem]
        have hgood : f x ∈ F ∧ ∀ k : ℕ, φ k (f x) = g k x := by
          by_contra hbad
          exact hxM (hM_sub hbad)
        exact hgood.2 j
    rw [heq]
    exact (hg_meas j).indicator hM_meas.compl
  let F₀ : X → F := fun x ↦ ⟨f₀ x, hf₀_mem x⟩
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hdist_meas : ∀ c : F, Measurable (fun x ↦ ENNReal.ofReal (dist (F₀ x) c)) := fun c ↦ by
    have heq : (fun x ↦ ENNReal.ofReal (dist (F₀ x) c)) =
        fun x ↦ ⨆ j : ℕ, ENNReal.ofReal ‖φ j (f₀ x) - φ j (c : E)‖ := by
      funext x
      rw [Subtype.dist_eq, dist_eq_norm,
        ofReal_norm_eq_iSup_dual hd hφ_norm hφ_eval (F.sub_mem (hf₀_mem x) c.2)]
      simp only [map_sub]
    rw [heq]
    exact Measurable.iSup fun j ↦
      ENNReal.measurable_ofReal.comp
        (continuous_norm.measurable.comp ((hφ_f₀_meas j).sub measurable_const))
  have hF₀_meas : Measurable F₀ := by
    refine measurable_of_isOpen fun U hU ↦ ?_
    let I : Set (ℕ × ℚ) := {p | 0 < (p.2 : ℝ) ∧ Metric.ball (d p.1) (p.2 : ℝ) ⊆ U}
    have hU_eq : U = ⋃ p ∈ I, Metric.ball (d p.1) (p.2 : ℝ) := by
      ext y
      constructor
      · intro hy
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU y hy
        obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (half_pos hε_pos)
        obtain ⟨j, hj⟩ := Metric.denseRange_iff.mp hd y (q : ℝ) hq_pos
        refine Set.mem_iUnion₂.mpr ⟨(j, q), ⟨hq_pos, fun w hw ↦ hε_sub ?_⟩, ?_⟩
        · rw [Metric.mem_ball] at hw ⊢
          have h1 : dist w y ≤ dist w (d j) + dist (d j) y := dist_triangle w (d j) y
          rw [dist_comm (d j) y] at h1
          linarith
        · simpa only [Metric.mem_ball, dist_comm] using hj
      · rintro hy
        obtain ⟨p, hpI, hy_ball⟩ := Set.mem_iUnion₂.mp hy
        exact hpI.2 hy_ball
    rw [hU_eq, Set.preimage_iUnion₂]
    refine MeasurableSet.biUnion (Set.to_countable I) fun p hpI ↦ ?_
    have hball_eq : F₀ ⁻¹' Metric.ball (d p.1) (p.2 : ℝ) =
        (fun x ↦ ENNReal.ofReal (dist (F₀ x) (d p.1))) ⁻¹' Set.Iio (ENNReal.ofReal (p.2 : ℝ)) := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball, Set.mem_Iio,
        ENNReal.ofReal_lt_ofReal_iff hpI.1]
    rw [hball_eq]
    exact hdist_meas (d p.1) measurableSet_Iio
  have hF₀_sm : StronglyMeasurable F₀ := hF₀_meas.stronglyMeasurable
  have hf₀_sm : StronglyMeasurable f₀ := continuous_subtype_val.comp_stronglyMeasurable hF₀_sm
  exact hf₀_sm.aestronglyMeasurable.congr hf_ae_f₀.symm

/-- **Pettis' separable measurability equivalence** over `[RCLike 𝕜]`: `f : X → E` is `μ`-a.e.
strongly measurable if and only if it is `μ`-a.e. separably valued and every continuous linear
functional `φ : StrongDual 𝕜 E` makes `φ ∘ f` `μ`-a.e. measurable. -/
theorem aestronglyMeasurable_iff_isAESeparablyValued_and_forall_aemeasurable {f : X → E} :
    AEStronglyMeasurable f μ ↔
      IsAESeparablyValued f μ ∧ ∀ φ : StrongDual 𝕜 E, AEMeasurable (fun x ↦ φ (f x)) μ :=
  ⟨fun hf ↦ ⟨hf.isAESeparablyValued,
      fun φ ↦ (φ.continuous.comp_aestronglyMeasurable hf).aemeasurable⟩,
    fun ⟨hsep, hweak⟩ ↦
      aestronglyMeasurable_of_isAESeparablyValued_of_forall_aemeasurable hsep hweak⟩

/-- **Pettis' measurability theorem for separable normed spaces** over `[RCLike 𝕜]`: when `E` is
separable, `f : X → E` is `μ`-a.e. strongly measurable if and only if `φ ∘ f` is `μ`-a.e.
measurable for every `φ : StrongDual 𝕜 E`. -/
theorem aestronglyMeasurable_iff_forall_aemeasurable_of_separableSpace [SeparableSpace E]
    {f : X → E} :
    AEStronglyMeasurable f μ ↔ ∀ φ : StrongDual 𝕜 E, AEMeasurable (fun x ↦ φ (f x)) μ := by
  rw [aestronglyMeasurable_iff_isAESeparablyValued_and_forall_aemeasurable (𝕜 := 𝕜)]
  exact and_iff_right (isAESeparablyValued_of_separableSpace f μ)

/-- **Bochner integrability criterion in separable normed spaces** over `[RCLike 𝕜]`: when `E` is
separable, `f : X → E` is Bochner integrable with respect to `μ` if and only if `φ ∘ f` is
`μ`-a.e. measurable for every `φ : StrongDual 𝕜 E` and `HasFiniteIntegral f μ`. -/
theorem integrable_iff_forall_aemeasurable_and_hasFiniteIntegral [SeparableSpace E] {f : X → E} :
    Integrable f μ ↔
      (∀ φ : StrongDual 𝕜 E, AEMeasurable (fun x ↦ φ (f x)) μ) ∧ HasFiniteIntegral f μ := by
  rw [Integrable, aestronglyMeasurable_iff_forall_aemeasurable_of_separableSpace (𝕜 := 𝕜)]

/-- **Bochner integrability criterion in general normed spaces** over `[RCLike 𝕜]`: `f : X → E` is
Bochner integrable with respect to `μ` if and only if it is `μ`-a.e. separably valued, `φ ∘ f` is
`μ`-a.e. measurable for every `φ : StrongDual 𝕜 E`, and `HasFiniteIntegral f μ`. -/
theorem integrable_iff_isAESeparablyValued_and_forall_aemeasurable_and_hasFiniteIntegral
    {f : X → E} :
    Integrable f μ ↔
      IsAESeparablyValued f μ ∧
        (∀ φ : StrongDual 𝕜 E, AEMeasurable (fun x ↦ φ (f x)) μ) ∧ HasFiniteIntegral f μ := by
  rw [Integrable, aestronglyMeasurable_iff_isAESeparablyValued_and_forall_aemeasurable (𝕜 := 𝕜),
    and_assoc]

end PettisMeasurability

end MeasureTheory

/-! ### Non-normability of infinite-dimensional Hausdorff nuclear spaces -/

section NonNormability

/-- Every Hausdorff normable nuclear space over `[RCLike 𝕜]` is finite-dimensional. -/
theorem IsNuclearSpace.finiteDimensional_of_isNormableSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E]
    [IsNormableSpace 𝕜 E] [IsNuclearSpace 𝕜 E] :
    FiniteDimensional 𝕜 E := by
  let hsemi : SeminormedAddCommGroup E := IsNormableSpace.toSeminormedAddCommGroup 𝕜 E
  let hns : NormedSpace 𝕜 E := IsNormableSpace.toNormedSpace 𝕜 E
  let hnorm : NormedAddCommGroup E := NormedAddCommGroup.ofSeparation fun x hx ↦
    eq_of_nhds_neBot <| by
      have hdist : dist x 0 = 0 := by simpa only [dist_zero_right] using hx
      have hmem : ∀ U ∈ 𝓝 (0 : E), x ∈ U := fun U hU ↦ by
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
        exact hball (by simpa only [Metric.mem_ball, hdist] using hε)
      exact Filter.neBot_of_le (le_inf (pure_le_nhds x) fun U hU ↦ hmem U hU)
  exact @IsNuclearSpace.finiteDimensional_of_normed 𝕜 E _ hnorm hns ‹IsNuclearSpace 𝕜 E›

/-- No infinite-dimensional Hausdorff nuclear space over `[RCLike 𝕜]` is normable. -/
theorem IsNuclearSpace.not_isNormableSpace_of_infiniteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [T2Space E] [IsNuclearSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ IsNormableSpace 𝕜 E :=
  fun _ ↦ hinf IsNuclearSpace.finiteDimensional_of_isNormableSpace

/-- No infinite-dimensional nuclear topological vector space over `[RCLike 𝕜]` admits a compatible
norm inducing its topology. -/
theorem IsNuclearSpace.no_norm_inducing_topology {𝕜 E : Type*} [RCLike 𝕜]
    [ha : AddCommGroup E] [hm : Module 𝕜 E] [t : TopologicalSpace E] [IsNuclearSpace 𝕜 E]
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ¬ ∃ (n : NormedAddCommGroup E) (hns : @NormedSpace 𝕜 E _ n.toSeminormedAddCommGroup),
        n.toAddCommGroup = ha ∧ HEq hns.toModule hm ∧
        n.toUniformSpace.toTopologicalSpace = t := by
  rintro ⟨n, hns, rfl, hmod, rfl⟩
  cases eq_of_heq hmod
  exact hinf (@IsNuclearSpace.finiteDimensional_of_normed 𝕜 E _ n hns ‹_›)

/-- The rapidly decreasing $\ell^1$-Köthe space `KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)
rapidlyDecreasingMatrix` is infinite-dimensional over `[RCLike 𝕜]`. -/
theorem KoetheSpace.not_finiteDimensional_rapidlyDecreasing (𝕜 : Type*) [RCLike 𝕜] :
    ¬ FiniteDimensional 𝕜
      (KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) := by
  intro hfin
  let L := lp (fun _ : ℕ ↦ 𝕜) 1
  have hli : LinearIndependent 𝕜
      (fun n : ℕ ↦ KoetheSpace.single 𝕜 L rapidlyDecreasingMatrix n) := by
    rw [linearIndependent_iff']
    intro s c hc n hn
    have hcoord := congrArg (fun z : KoetheSpace 𝕜 L rapidlyDecreasingMatrix ↦ z n) hc
    simp only [KoetheSpace.coe_sum, KoetheSpace.coe_smul, smul_eq_mul,
      KoetheSpace.single_apply, KoetheSpace.coe_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, hn, ↓reduceIte] at hcoord
    exact hcoord
  have : Finite ℕ := hli.finite
  exact _root_.not_finite ℕ

/-- The rapidly decreasing $\ell^1$-Köthe space is a concrete Hausdorff nuclear Fréchet space
that is not normable. -/
theorem KoetheSpace.not_isNormableSpace_rapidlyDecreasing (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsNormableSpace 𝕜
      (KoetheSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) rapidlyDecreasingMatrix) := by
  let L := lp (fun _ : ℕ ↦ 𝕜) 1
  have : T2Space (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) :=
    KoetheSpace.t2Space 𝕜 L isKoetheMatrix_rapidlyDecreasingMatrix
  have : IsNuclearSpace 𝕜 (KoetheSpace 𝕜 L rapidlyDecreasingMatrix) :=
    (KoetheSpace.isNuclearSpace_rapidlyDecreasing 𝕜 L).2.1
  exact IsNuclearSpace.not_isNormableSpace_of_infiniteDimensional
    (KoetheSpace.not_finiteDimensional_rapidlyDecreasing 𝕜)

end NonNormability

/-! ### Sharpness counterexample: weakly integrable but non-Bochner-integrable sequence in `ℓ²` -/

namespace MeasureTheory

section HarmonicLpTwoCounterexample

/-- The sequence $n \mapsto (n + 1)^{-1} e_n$ in $\ell^2(\mathbb{N}, \mathbb{C})$, which is weakly
integrable against every continuous linear functional under counting measure yet fails to be
Bochner integrable. -/
noncomputable def harmonicLpTwoSeq (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  (((n : ℂ) + 1)⁻¹) • lp.single 2 n (1 : ℂ)

/-- The $\ell^2$-norm of `harmonicLpTwoSeq n` is $(n + 1)^{-1}$. -/
@[simp, grind =] theorem norm_harmonicLpTwoSeq (n : ℕ) :
    ‖harmonicLpTwoSeq n‖ = ((n : ℝ) + 1)⁻¹ := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [harmonicLpTwoSeq, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one,
    mul_one, norm_inv, hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le]

/-- The element $(1, 1/2, 1/3, \dots) \in \ell^2(\mathbb{N}, \mathbb{C})$ serving as the
weak (Pettis) integral of `harmonicLpTwoSeq` under counting measure. -/
noncomputable def harmonicLpTwoLimit : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun n ↦ ((n : ℂ) + 1)⁻¹, by
    change Memℓp (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
      have h2 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h2
    refine hsum.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_inv, hcast, Complex.norm_real, Real.norm_of_nonneg hpos.le, one_div, inv_pow]⟩

/-- Coordinate evaluation of `harmonicLpTwoLimit` at `n` is $(n + 1)^{-1}$. -/
@[simp, grind =] theorem harmonicLpTwoLimit_apply (n : ℕ) :
    harmonicLpTwoLimit n = ((n : ℂ) + 1)⁻¹ := rfl

/-- `harmonicLpTwoLimit` is nonzero in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
theorem harmonicLpTwoLimit_ne_zero : harmonicLpTwoLimit ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : lp (fun _ : ℕ ↦ ℂ) 2 ↦ z 0) h
  simp only [harmonicLpTwoLimit_apply, Nat.cast_zero, zero_add, inv_one, lp.coeFn_zero,
    Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- The series `∑ n, harmonicLpTwoSeq n` converges unconditionally in
$\ell^2(\mathbb{N}, \mathbb{C})$ to `harmonicLpTwoLimit`. -/
theorem hasSum_harmonicLpTwoSeq : HasSum harmonicLpTwoSeq harmonicLpTwoLimit := by
  have h := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) harmonicLpTwoLimit
  refine h.congr_fun fun n ↦ ?_
  ext m
  by_cases hmn : m = n
  · subst hmn
    simp [harmonicLpTwoSeq, harmonicLpTwoLimit_apply]
  · simp [harmonicLpTwoSeq, Pi.single_eq_of_ne hmn]

/-- For every continuous linear functional $\varphi \in (\ell^2(\mathbb{N}, \mathbb{C}))^*$, the
scalar sequence $n \mapsto \|\varphi(\text{harmonicLpTwoSeq } n)\|$ is summable. -/
theorem summable_norm_apply_harmonicLpTwoSeq (φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    Summable (fun n ↦ ‖φ (harmonicLpTwoSeq n)‖) := by
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _)
    (c := ‖φ‖ * ‖harmonicLpTwoLimit‖) fun s ↦ ?_
  let θ : ℕ → ℂ := fun n ↦
    if φ (harmonicLpTwoSeq n) = 0 then 0
    else (‖φ (harmonicLpTwoSeq n)‖ : ℂ) / φ (harmonicLpTwoSeq n)
  have hθ_norm : ∀ n, ‖θ n‖ ≤ 1 := fun n ↦ by
    dsimp only [θ]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hθ_mul : ∀ n, θ n * φ (harmonicLpTwoSeq n) = (‖φ (harmonicLpTwoSeq n)‖ : ℂ) := fun n ↦ by
    dsimp only [θ]
    split_ifs with h0
    · simp [h0]
    · exact div_mul_cancel₀ _ h0
  let v : lp (fun _ : ℕ ↦ ℂ) 2 := ∑ n ∈ s, θ n • harmonicLpTwoSeq n
  have hφv : φ v = ((∑ n ∈ s, ‖φ (harmonicLpTwoSeq n)‖ : ℝ) : ℂ) := by
    simp only [v, map_sum, map_smul, smul_eq_mul, hθ_mul, Complex.ofReal_sum]
  have hv_le : ‖v‖ ≤ ‖harmonicLpTwoLimit‖ := by
    refine lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun m ↦ ?_
    have hvm : v m = if m ∈ s then θ m * ((m : ℂ) + 1)⁻¹ else 0 := by
      simp only [v, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
        harmonicLpTwoSeq, lp.single_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq]
    rw [hvm, harmonicLpTwoLimit_apply]
    split_ifs
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ_norm m)
    · simp
  have hsum_nonneg : 0 ≤ ∑ n ∈ s, ‖φ (harmonicLpTwoSeq n)‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  calc ∑ n ∈ s, ‖φ (harmonicLpTwoSeq n)‖
      = ‖((∑ n ∈ s, ‖φ (harmonicLpTwoSeq n)‖ : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hsum_nonneg]
    _ = ‖φ v‖ := by rw [hφv]
    _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
    _ ≤ ‖φ‖ * ‖harmonicLpTwoLimit‖ := mul_le_mul_of_nonneg_left hv_le (norm_nonneg φ)

/-- Every scalar composition $n \mapsto \varphi(\text{harmonicLpTwoSeq } n)$ is integrable with
respect to counting measure on $\mathbb{N}$. -/
theorem integrable_apply_harmonicLpTwoSeq_count (φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    Integrable (fun n ↦ φ (harmonicLpTwoSeq n)) Measure.count :=
  integrable_count_iff.mpr (summable_norm_apply_harmonicLpTwoSeq φ)

/-- The counting-measure integral of $n \mapsto \varphi(\text{harmonicLpTwoSeq } n)$ equals
$\varphi(\text{harmonicLpTwoLimit})$. -/
theorem integral_apply_harmonicLpTwoSeq_count (φ : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :
    ∫ n, φ (harmonicLpTwoSeq n) ∂Measure.count = φ harmonicLpTwoLimit := by
  rw [integral_countable (integrable_apply_harmonicLpTwoSeq_count φ)]
  have hreal : ∀ n : ℕ, (Measure.count : Measure ℕ).real {n} = 1 := fun n ↦ by
    rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one]
  simp_rw [hreal, one_smul]
  exact (φ.hasSum hasSum_harmonicLpTwoSeq).tsum_eq

/-- `harmonicLpTwoSeq` is a.e. strongly measurable with respect to counting measure on
$\mathbb{N}$ (directly by Pettis' separable measurability theorem and separability of
$\ell^2(\mathbb{N}, \mathbb{C})$). -/
theorem aestronglyMeasurable_harmonicLpTwoSeq_count :
    AEStronglyMeasurable harmonicLpTwoSeq Measure.count := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) := _root_.lp.separableSpace (by norm_num)
  exact (aestronglyMeasurable_iff_forall_aemeasurable_of_separableSpace (𝕜 := ℂ)).mpr fun φ ↦
    (integrable_apply_harmonicLpTwoSeq_count φ).aemeasurable

/-- `harmonicLpTwoSeq` is not Bochner integrable with respect to counting measure on $\mathbb{N}$,
since its norms form the divergent harmonic series. -/
theorem not_integrable_harmonicLpTwoSeq_count :
    ¬ Integrable harmonicLpTwoSeq Measure.count := by
  rw [integrable_count_iff]
  simp_rw [norm_harmonicLpTwoSeq]
  intro hsum
  have hnat : Summable (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa only [Nat.cast_add, Nat.cast_one] using hsum
  exact Real.not_summable_natCast_inv hnat

end HarmonicLpTwoCounterexample

end MeasureTheory
