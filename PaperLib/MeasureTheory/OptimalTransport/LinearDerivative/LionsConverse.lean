module

public import PaperLib.MeasureTheory.OptimalTransport.LinearDerivative.Basic
public import PaperLib.Probability.Control.MeanFieldControl.LionsCalculus

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Quantile

/-!
# Lipschitz Lions Gradient Implies Linear Derivative on 2-Wasserstein Space

This module proves the converse direction of the Carmona–Delarue equivalence between linear
(flat) derivatives and Lions (Wasserstein) $L$-derivatives on `TauCeti.WassersteinSpace 2 E`:
on a probability space $(\Omega, P)$ supporting a $\mathrm{Unif}([0, 1])$ random variable, if
$F : \mathcal{P}_2(E) \to \mathbb{R}$ has a jointly continuous Lions derivative `df` whose lifted
Fréchet gradient is $K$-Lipschitz on `Lp E 2 P`, then $x \mapsto \mathrm{df}(m, x)$ is
$K$-Lipschitz uniformly in $m$, and the radial line-integral antiderivative
`MeasureTheory.wassersteinRadialAntiderivative df` is a jointly continuous linear derivative of $F$
whose spatial Fréchet gradient recovers `df`.

## Main declarations

- `MeasureTheory.wassersteinRadialAntiderivative`,
  `MeasureTheory.wassersteinRadialAntiderivative_def`,
  `MeasureTheory.wassersteinRadialAntiderivative_apply`:
  radial line-integral antiderivative reconstructing a linear derivative from a Lions gradient.
- `MeasureTheory.lipschitzWith_df_of_isLionsC1Lip`:
  uniform spatial $K$-Lipschitz regularity of `df m` via spike perturbations.
- `MeasureTheory.exists_hasWassersteinLinearDeriv_of_isLionsC1Lip`:
  existence of a jointly continuous, spatially differentiable linear derivative for $F$ from a
  Lipschitz Lions gradient.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section RadialAntiderivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Radial line-integral antiderivative $f(m, x) := \int_0^1 \langle df(m, s x), x \rangle\,ds$
reconstructing a linear derivative from a Lions/Wasserstein gradient `df`. -/
def wassersteinRadialAntiderivative (df : TauCeti.WassersteinSpace 2 E → E → E)
    (m : TauCeti.WassersteinSpace 2 E) (x : E) : ℝ :=
  ∫ s in (0 : ℝ)..1, ⟪df m (s • x), x⟫

/-- Definitional unfolding of `wassersteinRadialAntiderivative`. -/
theorem wassersteinRadialAntiderivative_def (df : TauCeti.WassersteinSpace 2 E → E → E)
    (m : TauCeti.WassersteinSpace 2 E) (x : E) :
    wassersteinRadialAntiderivative df m x = ∫ s in (0 : ℝ)..1, ⟪df m (s • x), x⟫ := rfl

@[simp, grind =]
theorem wassersteinRadialAntiderivative_apply (df : TauCeti.WassersteinSpace 2 E → E → E)
    (m : TauCeti.WassersteinSpace 2 E) (x : E) :
    wassersteinRadialAntiderivative df m x = ∫ s in (0 : ℝ)..1, ⟪df m (s • x), x⟫ := rfl

end RadialAntiderivative

section SpikeHelpers

private lemma exists_measurable_map_volume_Icc_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ η : ℝ → S, Measurable η ∧ (volume.restrict (Set.Icc (0 : ℝ) 1)).map η = μ := by
  let ν : Measure ℝ := μ.map (embeddingReal S)
  let e : TauCeti.Mod0MeasureIso S ℝ μ ν :=
    (measurableEmbedding_embeddingReal S).mod0MeasureIso rfl
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff
      (measurableEmbedding_embeddingReal S).measurable.aemeasurable).2 inferInstance
  refine ⟨e.invFun ∘ ν.quantile, e.measurable_invFun.comp (Measure.measurable_quantile ν), ?_⟩
  rw [← Measure.map_map e.measurable_invFun (Measure.measurable_quantile ν),
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Measure.map_quantile_volume_Ioo ν]
  exact e.map_invFun

private lemma exists_rv_of_uniform_Icc {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] {P : Measure Ω}
    (hunif : ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Set.Icc (0 : ℝ) 1))
    (μ : Measure S) [IsProbabilityMeasure μ] :
    ∃ X : Ω → S, Measurable X ∧ P.map X = μ := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := hunif
  obtain ⟨η, hη_meas, hη_law⟩ := exists_measurable_map_volume_Icc_eq μ
  exact ⟨η ∘ Γ, hη_meas.comp hΓ_meas, by rw [← Measure.map_map hη_meas hΓ_meas, hΓ_law, hη_law]⟩

private lemma exists_Lp_wassersteinLawOfLp {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [StandardBorelSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    (hunif : ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Set.Icc (0 : ℝ) 1))
    (m : TauCeti.WassersteinSpace 2 E) :
    ∃ θ₀ : Lp E 2 P, PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ₀ = m := by
  obtain ⟨X, hX_meas, hX_law⟩ :=
    exists_rv_of_uniform_Icc hunif ((m : ProbabilityMeasure E) : Measure E)
  have hX_lp : MemLp X 2 P := by
    have hm := PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace m
    rw [← hX_law] at hm
    have hnorm : MemLp (fun ω ↦ ‖X ω‖) 2 P :=
      (memLp_map_measure_iff continuous_norm.aestronglyMeasurable hX_meas.aemeasurable).1 hm
    exact (memLp_norm_iff hX_meas.aestronglyMeasurable).1 hnorm
  refine ⟨hX_lp.toLp X, ?_⟩
  apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
  rw [PaperLib.ProbabilityTheory.wassersteinLawOfLp_toLp,
    PaperLib.ProbabilityTheory.wassersteinLaw_toMeasure,
    hX_law]

private def indicatorConstCLM {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) [IsProbabilityMeasure P]
    {A : Set Ω} (hA : MeasurableSet A) : E →L[ℝ] Lp E 2 P :=
  (LinearMap.mk (AddHom.mk (fun z : E ↦ indicatorConstLp 2 hA (measure_ne_top P A) z)
      (fun _ _ ↦ indicatorConstLp_add.symm))
    (fun r z ↦ by
      rw [Lp.ext_iff]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA)
          (hμs := measure_ne_top P A) (c := r • z),
        indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top P A) (c := z),
        Lp.coeFn_smul r (indicatorConstLp 2 hA (measure_ne_top P A) z)] with ω h1 h2 h3
      dsimp only [RingHom.id_apply, Pi.smul_apply] at h3 ⊢
      rw [h1, h3, h2]
      by_cases hω : ω ∈ A <;> simp [hω])).mkContinuous 1 (fun z ↦ by
    rw [one_mul]; change ‖indicatorConstLp 2 hA (measure_ne_top P A) z‖ ≤ ‖z‖
    exact norm_indicatorConstLp_le.trans (mul_le_of_le_one_right (norm_nonneg z)
      (Real.rpow_le_one measureReal_nonneg measureReal_le_one (by positivity))))

private def spikePerturbLp {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) [IsProbabilityMeasure P]
    {Γ : Ω → ℝ} (hΓ_meas : Measurable Γ) (θ₀ : Lp E 2 P) (k : ℕ) (z : E) : Lp E 2 P :=
  let A : Set Ω := Γ ⁻¹' Set.Iio (1 / ((k : ℝ) + 2))
  have hA : MeasurableSet A := (measurableSet_Iio (a := (1 : ℝ) / ((k : ℝ) + 2))).preimage hΓ_meas
  ((Lp.memLp θ₀).indicator hA.compl.nullMeasurableSet).toLp (Aᶜ.indicator θ₀) +
    indicatorConstCLM P hA z

private lemma unif_preimage_Iio_real {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {Γ : Ω → ℝ} (hΓ_meas : Measurable Γ) (hΓ_law : P.map Γ = volume.restrict (Set.Icc (0 : ℝ) 1))
    (k : ℕ) : P.real (Γ ⁻¹' Set.Iio (1 / ((k : ℝ) + 2))) = 1 / ((k : ℝ) + 2) := by
  let pk : ℝ := 1 / ((k : ℝ) + 2)
  have hpk0 : 0 ≤ pk := by dsimp [pk]; positivity
  have hpk1 : pk ≤ 1 := by
    dsimp [pk]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [Measure.real, show P (Γ ⁻¹' Set.Iio pk) = (P.map Γ) (Set.Iio pk) from
    (Measure.map_apply hΓ_meas measurableSet_Iio).symm, hΓ_law,
    Measure.restrict_apply measurableSet_Iio]
  have hsub : Set.Iio pk ∩ Set.Icc 0 1 = Set.Ico 0 pk := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hpk1⟩⟩
  rw [hsub, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hpk0]

private lemma spikePerturbLp_ae_on {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Ω → ℝ} (hΓ_meas : Measurable Γ) (θ₀ : Lp E 2 P) (k : ℕ) (z : E) :
    ∀ᵐ ω ∂P, ω ∈ Γ ⁻¹' Set.Iio (1 / ((k : ℝ) + 2)) →
      spikePerturbLp P hΓ_meas θ₀ k z ω = z := by
  let A : Set Ω := Γ ⁻¹' Set.Iio (1 / ((k : ℝ) + 2))
  have hA : MeasurableSet A := (measurableSet_Iio (a := (1 : ℝ) / ((k : ℝ) + 2))).preimage hΓ_meas
  filter_upwards [Lp.coeFn_add
      (((Lp.memLp θ₀).indicator hA.compl.nullMeasurableSet).toLp (Aᶜ.indicator θ₀))
      (indicatorConstLp 2 hA (measure_ne_top P A) z),
    ((Lp.memLp θ₀).indicator hA.compl.nullMeasurableSet).coeFn_toLp,
    indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := measure_ne_top P A) (c := z)]
    with ω hadd h1 h2 hω
  change (((Lp.memLp θ₀).indicator hA.compl.nullMeasurableSet).toLp (Aᶜ.indicator θ₀) +
    indicatorConstLp 2 hA (measure_ne_top P A) z) ω = z
  have hnot : ω ∉ Aᶜ := fun hc ↦ hc hω
  rw [hadd, Pi.add_apply, h1, h2, Set.indicator_of_notMem hnot, Set.indicator_of_mem hω, zero_add]

private lemma spikePerturbLp_tendsto {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {Γ : Ω → ℝ} (hΓ_meas : Measurable Γ)
    (hΓ_law : P.map Γ = volume.restrict (Set.Icc (0 : ℝ) 1)) (θ₀ : Lp E 2 P) (z : E) :
    Tendsto (fun k : ℕ ↦ spikePerturbLp P hΓ_meas θ₀ k z) atTop (𝓝 θ₀) := by
  let A : ℕ → Set Ω := fun k ↦ Γ ⁻¹' Set.Iio (1 / ((k : ℝ) + 2))
  have hA : ∀ k, MeasurableSet (A k) :=
    fun k ↦ (measurableSet_Iio (a := (1 : ℝ) / ((k : ℝ) + 2))).preimage hΓ_meas
  let ψ_fn : ℕ → Ω → E := fun k ω ↦ (A k)ᶜ.indicator θ₀ ω + (A k).indicator (fun _ ↦ z) ω
  have hψ_mem : ∀ k, MemLp (ψ_fn k) 2 P := fun k ↦
    ((Lp.memLp θ₀).indicator (hA k).compl.nullMeasurableSet).add
      (memLp_indicator_const 2 (hA k).nullMeasurableSet z (Or.inr (measure_ne_top P _)))
  have hψ_eq : ∀ k, spikePerturbLp P hΓ_meas θ₀ k z = (hψ_mem k).toLp (ψ_fn k) := fun k ↦ by
    rw [Lp.ext_iff]
    filter_upwards [Lp.coeFn_add
        (((Lp.memLp θ₀).indicator (hA k).compl.nullMeasurableSet).toLp ((A k)ᶜ.indicator θ₀))
        (indicatorConstLp 2 (hA k) (measure_ne_top P _) z),
      ((Lp.memLp θ₀).indicator (hA k).compl.nullMeasurableSet).coeFn_toLp,
      indicatorConstLp_coeFn (p := 2) (hs := hA k) (hμs := measure_ne_top P _) (c := z),
      (hψ_mem k).coeFn_toLp] with ω hadd h1 h2 h3
    change (((Lp.memLp θ₀).indicator (hA k).compl.nullMeasurableSet).toLp ((A k)ᶜ.indicator θ₀) +
      indicatorConstLp 2 (hA k) (measure_ne_top P _) z) ω = _
    rw [hadd, Pi.add_apply, h1, h2, h3]
  have hae_pos : ∀ᵐ ω ∂P, 0 < Γ ω := by
    rw [ae_iff, show {ω | ¬ 0 < Γ ω} = Γ ⁻¹' Set.Iic 0 by ext; simp,
      ← Measure.map_apply hΓ_meas measurableSet_Iic, hΓ_law,
      Measure.restrict_apply measurableSet_Iic,
      show Set.Iic (0 : ℝ) ∩ Set.Icc 0 1 = {0} by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_singleton_iff]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge, h ▸ zero_le_one⟩⟩,
      Real.volume_singleton]
  have hlim : Tendsto (fun k ↦ (hψ_mem k).toLp (ψ_fn k)) atTop (𝓝 ((Lp.memLp θ₀).toLp θ₀)) := by
    refine tendsto_Lp_of_dominated_ae hψ_mem (Lp.memLp θ₀)
      ((Lp.memLp θ₀).norm.add (memLp_const ‖z‖)) (fun k ↦ .of_forall fun ω ↦ ?_) ?_
    · change ‖(A k)ᶜ.indicator θ₀ ω + (A k).indicator (fun _ ↦ z) ω - θ₀ ω‖ ≤ ‖θ₀ ω‖ + ‖z‖
      by_cases hω : ω ∈ A k
      · have hnot : ω ∉ (A k)ᶜ := fun hc ↦ hc hω
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hω, zero_add]
        exact (norm_sub_le z (θ₀ ω)).trans (by rw [add_comm])
      · have hc : ω ∈ (A k)ᶜ := hω
        rw [Set.indicator_of_mem hc, Set.indicator_of_notMem hω, add_zero, sub_self, norm_zero]
        positivity
    · filter_upwards [hae_pos] with ω hω
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / Γ ω)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
      have hk_not : ω ∉ A k := by
        simp only [A, Set.mem_preimage, Set.mem_Iio, not_lt]
        rw [div_le_iff₀ (by positivity)]
        have h1 : 1 < N * Γ ω := (div_lt_iff₀ hω).1 hN
        have h2 : (N : ℝ) ≤ k := Nat.cast_le.2 hk
        nlinarith
      simp [ψ_fn, hk_not]
  rw [Lp.toLp_coeFn] at hlim
  exact hlim.congr fun k ↦ (hψ_eq k).symm

end SpikeHelpers

section Converse

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [StandardBorelSpace E]

/-- **Spatial Lipschitz regularity from lifted Lions gradient Lipschitzness**: on a probability
space supporting a $\mathrm{Unif}([0, 1])$ random variable, if `(m, x) ↦ df m x` is jointly
continuous and the lifted operator `θ ↦ df (wassersteinLawOfLp P θ) (θ ·)` is `K`-Lipschitz on
`Lp E 2 P`, then `x ↦ df m x` is `K`-Lipschitz uniformly in `m : TauCeti.WassersteinSpace 2 E`. -/
theorem lipschitzWith_df_of_isLionsC1Lip (P : Measure Ω) [IsProbabilityMeasure P]
    (hunif : ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Set.Icc (0 : ℝ) 1))
    {df : TauCeti.WassersteinSpace 2 E → E → E} {K : ℝ≥0}
    (hdf_cont : Continuous (Function.uncurry df))
    (hLip : ∃ hmem : ∀ θ : Lp E 2 P,
      MemLp (fun ω ↦ df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω)) 2 P,
      LipschitzWith K (fun θ : Lp E 2 P ↦ (hmem θ).toLp
        (fun ω ↦ df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω))))
    (m : TauCeti.WassersteinSpace 2 E) :
    LipschitzWith K (df m) := by
  rcases hLip with ⟨hmem, hGLip⟩
  let G : Lp E 2 P → Lp E 2 P := fun θ ↦
    (hmem θ).toLp (fun ω ↦ df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω))
  obtain ⟨θ₀, hθ₀_law⟩ := exists_Lp_wassersteinLawOfLp hunif m
  obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := hunif
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  let Θ := spikePerturbLp P hΓ_meas θ₀
  have hlaw_lim : ∀ z : E,
      Tendsto (fun k ↦ PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k z)) atTop (𝓝 m) :=
        fun z ↦
    hθ₀_law ▸ (PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp P).continuousAt.tendsto.comp
      (spikePerturbLp_tendsto hΓ_meas hΓ_law θ₀ z)
  have hstep : ∀ k : ℕ,
      ‖df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k x₁)) x₁ -
        df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k x₂)) x₂‖ ^ 2 ≤
      ((K : ℝ) * ‖x₁ - x₂‖) ^ 2 := fun k ↦ by
    let pk : ℝ := 1 / ((k : ℝ) + 2)
    let Ak : Set Ω := Γ ⁻¹' Set.Iio pk
    have hAk : MeasurableSet Ak := (measurableSet_Iio (a := pk)).preimage hΓ_meas
    let μ₁ := PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k x₁)
    let μ₂ := PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k x₂)
    have hpk_pos : 0 < pk := by dsimp [pk]; positivity
    have hΘ_norm : ‖Θ k x₁ - Θ k x₂‖ ^ 2 = pk * ‖x₁ - x₂‖ ^ 2 := by
      have hsub : Θ k x₁ - Θ k x₂ = indicatorConstLp 2 hAk (measure_ne_top P Ak) (x₁ - x₂) := by
        dsimp only [Θ, spikePerturbLp]; rw [add_sub_add_left_eq_sub, ← map_sub]; rfl
      rw [hsub, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
        unif_preimage_Iio_real hΓ_meas hΓ_law k, ENNReal.toReal_ofNat, mul_pow,
        ← Real.rpow_natCast ((1 / ((k : ℝ) + 2)) ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul hpk_pos.le]
      norm_num; dsimp [pk]; ring
    have hG_bound : ‖G (Θ k x₁) - G (Θ k x₂)‖ ^ 2 ≤ (K : ℝ) ^ 2 * (pk * ‖x₁ - x₂‖ ^ 2) := by
      have h1 := hGLip.dist_le_mul (Θ k x₁) (Θ k x₂)
      rw [dist_eq_norm, dist_eq_norm] at h1
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rwa [mul_pow, hΘ_norm] at hsq
    have hae_G : ∀ᵐ ω ∂P, ω ∈ Ak →
        ‖(G (Θ k x₁) - G (Θ k x₂)) ω‖ ^ 2 = ‖df μ₁ x₁ - df μ₂ x₂‖ ^ 2 := by
      filter_upwards [Lp.coeFn_sub (G (Θ k x₁)) (G (Θ k x₂)), (hmem (Θ k x₁)).coeFn_toLp,
        (hmem (Θ k x₂)).coeFn_toLp, spikePerturbLp_ae_on hΓ_meas θ₀ k x₁,
        spikePerturbLp_ae_on hΓ_meas θ₀ k x₂] with ω hsub h1 h2 hx1 hx2 hω
      dsimp only [G, Pi.sub_apply] at hsub ⊢
      rw [hsub, h1, h2, hx1 hω, hx2 hω]
    have hG_norm_sq :
        ∫ ω, ‖(G (Θ k x₁) - G (Θ k x₂)) ω‖ ^ 2 ∂P = ‖G (Θ k x₁) - G (Θ k x₂)‖ ^ 2 := by
      rw [(real_inner_self_eq_norm_sq (G (Θ k x₁) - G (Θ k x₂))).symm, L2.inner_def]
      exact integral_congr_ae (.of_forall fun ω ↦
        (real_inner_self_eq_norm_sq ((G (Θ k x₁) - G (Θ k x₂)) ω)).symm)
    have hset_le : pk * ‖df μ₁ x₁ - df μ₂ x₂‖ ^ 2 ≤ ‖G (Θ k x₁) - G (Θ k x₂)‖ ^ 2 := by
      have h1 :
          ∫ ω in Ak, ‖(G (Θ k x₁) - G (Θ k x₂)) ω‖ ^ 2 ∂P = pk * ‖df μ₁ x₁ - df μ₂ x₂‖ ^ 2 := by
        rw [setIntegral_congr_ae hAk hae_G, setIntegral_const, smul_eq_mul,
          unif_preimage_Iio_real hΓ_meas hΓ_law k]
      rw [← h1, ← hG_norm_sq]
      exact setIntegral_le_integral ((Lp.memLp (G (Θ k x₁) - G (Θ k x₂))).norm.integrable_sq)
        (.of_forall fun _ ↦ sq_nonneg _)
    nlinarith [hset_le.trans hG_bound, hpk_pos]
  have hlim_lhs : Tendsto
      (fun k ↦ ‖df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k x₁)) x₁ -
        df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k x₂)) x₂‖ ^ 2)
      atTop (𝓝 (‖df m x₁ - df m x₂‖ ^ 2)) :=
    (((continuous_pow 2).comp continuous_norm).tendsto (df m x₁ - df m x₂)).comp
      (((hdf_cont.tendsto (m, x₁)).comp ((hlaw_lim x₁).prodMk_nhds tendsto_const_nhds)).sub
        ((hdf_cont.tendsto (m, x₂)).comp ((hlaw_lim x₂).prodMk_nhds tendsto_const_nhds)))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    (le_of_tendsto_of_tendsto' hlim_lhs tendsto_const_nhds hstep)

/-- **Converse: Lipschitz Lions/Wasserstein gradient implies linear derivative**: on a probability
space $(\Omega, P)$ supporting a $\mathrm{Unif}([0, 1])$ random variable, if
$F : \mathcal{P}_2(E) \to \mathbb{R}$ has jointly continuous Lions derivative `df` whose lifted
Fréchet gradient is `K`-Lipschitz on `Lp E 2 P`, then:
1. `x ↦ df m x` is `K`-Lipschitz uniformly in `m`, and
2. `f := wassersteinRadialAntiderivative df` is jointly continuous on $\mathcal{P}_2(E) \times E$,
   satisfies `HasFDerivAt (f m) (innerSL ℝ (df m x)) x` everywhere, and is a linear derivative of
   $F$ (`HasWassersteinLinearDeriv F f`). -/
theorem exists_hasWassersteinLinearDeriv_of_isLionsC1Lip (P : Measure Ω) [IsProbabilityMeasure P]
    (hunif : ∃ Γ : Ω → ℝ, Measurable Γ ∧ P.map Γ = volume.restrict (Set.Icc (0 : ℝ) 1))
    {F : TauCeti.WassersteinSpace 2 E → ℝ} {df : TauCeti.WassersteinSpace 2 E → E → E} {K : ℝ≥0}
    (hF : PaperLib.ProbabilityTheory.HasLionsDerivOnSpace P F df)
    (hdf_cont : Continuous (Function.uncurry df))
    (hLip : ∃ hmem : ∀ θ : Lp E 2 P,
      MemLp (fun ω ↦ df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω)) 2 P,
      LipschitzWith K (fun θ : Lp E 2 P ↦ (hmem θ).toLp
        (fun ω ↦ df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P θ) (θ ω)))) :
    (∀ m : TauCeti.WassersteinSpace 2 E, LipschitzWith K (df m)) ∧
      Continuous (Function.uncurry (wassersteinRadialAntiderivative df)) ∧
      (∀ m : TauCeti.WassersteinSpace 2 E, ∀ x : E,
        HasFDerivAt (wassersteinRadialAntiderivative df m) (innerSL ℝ (df m x)) x) ∧
      HasWassersteinLinearDeriv F (wassersteinRadialAntiderivative df) := by
  have hdf_lip := lipschitzWith_df_of_isLionsC1Lip P hunif hdf_cont hLip
  let f := wassersteinRadialAntiderivative df
  have hf_cont : Continuous (Function.uncurry f) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (Continuous.inner
        (hdf_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.smul (continuous_snd.comp continuous_fst))))
        (continuous_snd.comp continuous_fst)) 0 1
  -- Conservative line-integral identity via localized spike perturbations
  have hf_line : ∀ (m : TauCeti.WassersteinSpace 2 E) (x₀ v : E),
      f m (x₀ + v) - f m x₀ = ∫ t in (0 : ℝ)..1, ⟪df m (x₀ + t • v), v⟫ := by
    intro m x₀ v
    obtain ⟨θ₀, hθ₀_law⟩ := exists_Lp_wassersteinLawOfLp hunif m
    obtain ⟨Γ, hΓ_meas, hΓ_law⟩ := hunif
    let p : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
    let A : ℕ → Set Ω := fun k ↦ Γ ⁻¹' Set.Iio (p k)
    have hA_meas : ∀ k, MeasurableSet (A k) :=
      fun k ↦ (measurableSet_Iio (a := p k)).preimage hΓ_meas
    let Θ := spikePerturbLp P hΓ_meas θ₀
    let g_k : ℕ → E → ℝ := fun k z ↦
      (p k)⁻¹ * (PaperLib.ProbabilityTheory.wassersteinLift P F (Θ k z) -
        PaperLib.ProbabilityTheory.wassersteinLift P F (Θ k 0))
    have hg_seg : ∀ (k : ℕ) (y₀ w : E),
        g_k k (y₀ + w) - g_k k y₀ =
          ∫ t in (0 : ℝ)..1,
            ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w))) (y₀ +
              t • w), w⟫ := by
      intro k y₀ w
      have hpk_ne : p k ≠ 0 := by dsimp [p]; positivity
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ g_k k (y₀ + r • w))
            ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w))) (y₀ +
              t • w), w⟫ t := by
        intro t _
        have hΘ_line : ∀ r : ℝ, Θ k (y₀ + r • w) = Θ k y₀ + r • indicatorConstCLM P (hA_meas k) w :=
          fun r ↦ by dsimp only [Θ, spikePerturbLp]; rw [map_add, map_smul]; abel
        have h1 := hF.hasDerivAt_add_smul (Θ k y₀) (indicatorConstCLM P (hA_meas k) w) t
        simp_rw [← hΘ_line] at h1
        have hae_int : (fun ω ↦ ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ +
          t • w)))
            ((Θ k (y₀ + t • w)) ω), (indicatorConstCLM P (hA_meas k) w) ω⟫) =ᵐ[P]
            (A k).indicator (fun _ ↦
              ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w)))
                (y₀ + t • w), w⟫) := by
          filter_upwards [spikePerturbLp_ae_on hΓ_meas θ₀ k (y₀ + t • w),
            indicatorConstLp_coeFn (p := 2) (hs := hA_meas k)
              (hμs := measure_ne_top P (A k)) (c := w)] with ω hΘω hLω
          change ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w)))
            ((Θ k (y₀ + t • w)) ω), (indicatorConstLp 2 (hA_meas k) (measure_ne_top P _) w) ω⟫ = _
          rw [hLω]
          by_cases hω : ω ∈ A k
          · dsimp only [Θ]; rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, hΘω hω]
          · simp [hω]
        rw [integral_congr_ae hae_int, integral_indicator (hA_meas k), setIntegral_const,
          smul_eq_mul, unif_preimage_Iio_real hΓ_meas hΓ_law k] at h1
        have h2 :=
          (h1.sub_const (PaperLib.ProbabilityTheory.wassersteinLift P F (Θ k 0))).const_mul (p k)⁻¹
        rwa [← mul_assoc, inv_mul_cancel₀ hpk_ne, one_mul] at h2
      have hline_c : Continuous (fun t : ℝ ↦ y₀ + t • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hΘ_c : Continuous (fun t : ℝ ↦ Θ k (y₀ + t • w)) :=
        (continuous_const.add (indicatorConstCLM P (hA_meas k)).continuous).comp hline_c
      have hcont_t : Continuous (fun t : ℝ ↦
          ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w))) (y₀ +
            t • w), w⟫) :=
        Continuous.inner (hdf_cont.comp
          (((PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp P).comp hΘ_c).prodMk
            hline_c)) continuous_const
      simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_t.intervalIntegrable 0 1)).symm
    have hseg_lim : ∀ (y₀ w : E),
        Tendsto (fun k : ℕ ↦ g_k k (y₀ + w) - g_k k y₀) atTop
          (𝓝 (∫ t in (0 : ℝ)..1, ⟪df m (y₀ + t • w), w⟫)) := by
      intro y₀ w
      have hlaw_unif : ∀ r > 0, ∀ᶠ k : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          dist (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w))) m < r := by
        intro r hr
        have h1 : Tendsto (fun k ↦ ‖Θ k 0 - θ₀‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.1 (spikePerturbLp_tendsto hΓ_meas hΓ_law θ₀ 0)
        have h2 : Tendsto (fun k : ℕ ↦ (p k) ^ (1 / (2 : ℝ)) * (‖y₀‖ + ‖w‖)) atTop (𝓝 0) := by
          have hp_lim : Tendsto p atTop (𝓝 0) :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
              |>.congr fun k ↦ by dsimp [p]; push_cast; ring
          simpa using (((Real.continuousAt_rpow_const (0 : ℝ) (1 / (2 : ℝ))
            (Or.inr (by positivity))).tendsto).comp hp_lim).mul_const (‖y₀‖ + ‖w‖)
        filter_upwards [(tendsto_order.1 h1).2 (r / 2) (half_pos hr),
          (tendsto_order.1 h2).2 (r / 2) (half_pos hr)] with k hk1 hk2 t ht
        have hdiff_eq : Θ k (y₀ + t • w) - θ₀ =
            (Θ k 0 - θ₀) + indicatorConstLp 2 (hA_meas k) (measure_ne_top P _) (y₀ + t • w) := by
          have hsub0 : Θ k (y₀ + t • w) - Θ k 0 =
              indicatorConstLp 2 (hA_meas k) (measure_ne_top P _) (y₀ + t • w) := by
            dsimp only [Θ, spikePerturbLp]; rw [map_zero, add_zero, add_sub_cancel_left]; rfl
          rw [← hsub0]; abel
        have hind_norm :
            ‖indicatorConstLp 2 (hA_meas k) (measure_ne_top P _) (y₀ + t • w)‖ ≤
              (p k) ^ (1 / (2 : ℝ)) * (‖y₀‖ + ‖w‖) := by
          rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
            unif_preimage_Iio_real hΓ_meas hΓ_law k, ENNReal.toReal_ofNat, mul_comm]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add_right ?_ _))
            (Real.rpow_nonneg (by positivity) _)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2
        have hdist_le :
            dist (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w))) m ≤
              ‖Θ k (y₀ + t • w) - θ₀‖ := by
          rw [← hθ₀_law, ← dist_eq_norm]
          simpa using
            (PaperLib.ProbabilityTheory.lipschitzWith_wassersteinLawOfLp P).dist_le_mul _ θ₀
        exact (hdist_le.trans ((hdiff_eq ▸ norm_add_le _ _).trans
          (add_le_add_right hind_norm _))).trans_lt ((add_lt_add hk1 hk2).trans_eq (add_halves r))
      obtain ⟨δ₀, hδ₀, hball0⟩ := Metric.continuousAt_iff.1
        (hdf_cont.continuousAt (x := (m, (0 : E)))) 1 one_pos
      refine (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ (‖df m 0‖ + 1 + (K : ℝ) * (‖y₀‖ + ‖w‖)) * ‖w‖) ?_ ?_
        intervalIntegrable_const ?_).congr fun k ↦ (hg_seg k y₀ w).symm
      · refine .of_forall fun k ↦ ?_
        have hline_c : Continuous (fun t : ℝ ↦ y₀ + t • w) :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact (Continuous.inner
          (hdf_cont.comp (((PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp P).comp
            ((continuous_const.add (indicatorConstCLM P (hA_meas k)).continuous).comp
              hline_c)).prodMk hline_c)) continuous_const).aestronglyMeasurable
      · filter_upwards [hlaw_unif δ₀ hδ₀] with k hk
        refine .of_forall fun t ht ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht_Icc := Set.Ioc_subset_Icc_self ht
        let ν_kt := PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ + t • w))
        have hdf0 : ‖df ν_kt 0‖ ≤ ‖df m 0‖ + 1 := by
          have hd0 : dist (df ν_kt 0) (df m 0) < 1 := hball0 (x := (ν_kt, (0 : E))) <| by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hk t ht_Icc
          rw [dist_eq_norm] at hd0; linarith [norm_sub_norm_le (df ν_kt 0) (df m 0)]
        have hdf_t : ‖df ν_kt (y₀ + t • w)‖ ≤ ‖df m 0‖ + 1 + (K : ℝ) * (‖y₀‖ + ‖w‖) := by
          have hlip_t := (hdf_lip ν_kt).dist_le_mul (y₀ + t • w) 0
          rw [dist_eq_norm, dist_zero_right] at hlip_t
          have hyt : ‖y₀ + t • w‖ ≤ ‖y₀‖ + ‖w‖ := (norm_add_le _ _).trans (add_le_add_right
            (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_Icc.1]
                exact mul_le_of_le_one_left (norm_nonneg _) ht_Icc.2) _)
          have htri : ‖df ν_kt (y₀ + t • w)‖ ≤ ‖df ν_kt 0‖ + (K : ℝ) * ‖y₀ + t • w‖ := by
            linarith [norm_sub_norm_le (df ν_kt (y₀ + t • w)) (df ν_kt 0)]
          exact htri.trans (add_le_add hdf0 (mul_le_mul_of_nonneg_left hyt K.coe_nonneg))
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdf_t (norm_nonneg w))
      · refine .of_forall fun t ht ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at ht
        have hkt : Tendsto (fun k ↦ PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Θ k (y₀ +
          t • w)))
            atTop (𝓝 m) := Metric.tendsto_nhds.2 fun r hr ↦
          (hlaw_unif r hr).mono fun k hk ↦ hk t (Set.Ioc_subset_Icc_self ht)
        exact (Continuous.inner (hdf_cont.comp (continuous_id.prodMk continuous_const))
          continuous_const).tendsto m |>.comp hkt
    have hg0 : ∀ k, g_k k 0 = 0 := fun k ↦ by simp [g_k]
    have hlim_x0 : Tendsto (fun k ↦ g_k k x₀) atTop (𝓝 (f m x₀)) := by
      have h := hseg_lim 0 x₀; simp only [zero_add, hg0, sub_zero] at h; exact h
    have hlim_x0v : Tendsto (fun k ↦ g_k k (x₀ + v)) atTop (𝓝 (f m (x₀ + v))) := by
      have h := hseg_lim 0 (x₀ + v); simp only [zero_add, hg0, sub_zero] at h; exact h
    exact tendsto_nhds_unique (hlim_x0v.sub hlim_x0) (hseg_lim x₀ v)
  -- Spatial Fréchet derivative `HasFDerivAt (f m) (innerSL ℝ (df m x₀)) x₀`
  have hf_fderiv : ∀ (m : TauCeti.WassersteinSpace 2 E) (x₀ : E),
      HasFDerivAt (f m) (innerSL ℝ (df m x₀)) x₀ := by
    intro m x₀
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    let δ : ℝ := ε / ((K : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv_ball
    have hv_norm : ‖v‖ < δ := by simpa using Metric.mem_ball.1 hv_ball
    have hII : IntervalIntegrable (fun t : ℝ ↦ ⟪df m (x₀ + t • v), v⟫) volume 0 1 :=
      (Continuous.inner (hdf_cont.comp (continuous_const.prodMk
        (continuous_const.add (continuous_id.smul continuous_const))))
        continuous_const).intervalIntegrable 0 1
    rw [hf_line m x₀ v, show (innerSL ℝ (df m x₀)) v = ∫ _ in (0 : ℝ)..1, ⟪df m x₀, v⟫ by
        simp [innerSL_apply_apply, intervalIntegral.integral_const],
      ← intervalIntegral.integral_sub hII intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖v‖) fun t ht ↦ ?_).trans
      (by simp)
    rw [Set.uIoc_of_le zero_le_one] at ht; have ht_Icc := Set.Ioc_subset_Icc_self ht
    rw [← inner_sub_left]
    have hlip_v := (hdf_lip m).dist_le_mul (x₀ + t • v) x₀
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht_Icc.1] at hlip_v
    calc ‖⟪df m (x₀ + t • v) - df m x₀, v⟫‖
        ≤ ‖df m (x₀ + t • v) - df m x₀‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ ((K : ℝ) * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (hlip_v.trans (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg v) ht_Icc.2) K.coe_nonneg)) (norm_nonneg v)
      _ ≤ (((K : ℝ) + 1) * δ) * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) hv_norm.le (norm_nonneg v) (by positivity)) (norm_nonneg v)
      _ = ε * ‖v‖ := by dsimp [δ]; rw [mul_div_cancel₀ _ (by positivity)]
  -- Quadratic growth and integrability of `f m`
  have hf_quad : ∀ (m : TauCeti.WassersteinSpace 2 E) (x : E),
      |f m x| ≤ ‖df m 0‖ * ‖x‖ + (K : ℝ) * ‖x‖ ^ 2 := fun m x ↦ by
    have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖⟪df m (s • x), x⟫‖ ≤ ‖df m 0‖ * ‖x‖ + (K : ℝ) * ‖x‖ ^ 2 := by
      intro s hs; rw [Set.uIoc_of_le zero_le_one] at hs
      have hs_Icc := Set.Ioc_subset_Icc_self hs
      have hlip_s := (hdf_lip m).dist_le_mul (s • x) 0
      rw [dist_eq_norm, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs_Icc.1] at hlip_s
      have htri : ‖df m (s • x)‖ ≤ ‖df m 0‖ + (K : ℝ) * ‖x‖ :=
        (by linarith [norm_sub_norm_le (df m (s • x)) (df m 0)] :
            ‖df m (s • x)‖ ≤ ‖df m 0‖ + (K : ℝ) * (s * ‖x‖)).trans
          (add_le_add_right (mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_left (norm_nonneg x) hs_Icc.2) K.coe_nonneg) _)
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right htri (norm_nonneg x)).trans_eq (by ring))
    simpa [f, wassersteinRadialAntiderivative, Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hf_int : ∀ m ρ : TauCeti.WassersteinSpace 2 E,
      Integrable (f m) ((ρ : ProbabilityMeasure E) : Measure E) := fun m ρ ↦ by
    have h1 := ((PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace ρ).mono_exponent
      one_le_two).integrable le_rfl
    have h2 := (PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace ρ).integrable_sq
    exact ((h1.const_mul ‖df m 0‖).add (h2.const_mul (K : ℝ))).mono'
      (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_quad m x)
  -- Final step: `HasWassersteinLinearDeriv F f` via switching interpolation on `(Mμ × Mν) × U_law`
  refine ⟨hdf_lip, hf_cont, hf_fderiv, fun μ ν ↦ ?_⟩
  let Mμ := ((μ : ProbabilityMeasure E) : Measure E)
  let Mν := ((ν : ProbabilityMeasure E) : Measure E)
  let Mπ := Mμ.prod Mν
  let U_law : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U_law :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hcont_exp : ∀ ρ : TauCeti.WassersteinSpace 2 E,
      ContinuousOn (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x
        ∂((ρ : ProbabilityMeasure E) : Measure E)) (Set.Icc (0 : ℝ) 1) := by
    intro ρ
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image
      ((continuous_norm.comp (hdf_cont.comp ((continuous_wassersteinConvexComb.comp
        (continuous_id.prodMk (continuous_const (y := (μ, ν))))).prodMk
        (continuous_const (y := (0 : E)))))).continuousOn)
    have h1 := ((PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace ρ).mono_exponent
      one_le_two).integrable le_rfl
    have h2 := (PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace ρ).integrable_sq
    intro s₀ _
    refine MeasureTheory.continuousWithinAt_of_dominated
      (bound := fun x : E ↦ B₀ * ‖x‖ + (K : ℝ) * ‖x‖ ^ 2) ?_ ?_
      ((h1.const_mul B₀).add (h2.const_mul (K : ℝ)))
      (.of_forall fun _ ↦ (hf_cont.comp ((continuous_wassersteinConvexComb.comp
        (continuous_id.prodMk (continuous_const (y := (μ, ν))))).prodMk
        continuous_const)).continuousWithinAt)
    · filter_upwards [self_mem_nhdsWithin] with s _
      exact (hf_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact .of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (hf_quad (wassersteinConvexComb s μ ν) x).trans
          (add_le_add_left (mul_le_mul_of_nonneg_right (hB₀ ⟨s, hs, rfl⟩) (norm_nonneg x)) _)
  have hcont_diff : ContinuousOn
      (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mν -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mμ) (Set.Icc (0 : ℝ) 1) :=
    (hcont_exp ν).sub (hcont_exp μ)
  have hII_diff : IntervalIntegrable
      (fun s ↦ ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mν -
        ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mμ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      ((hcont_diff.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)
  refine ⟨fun s _ ↦ ⟨hf_int _ μ, hf_int _ ν⟩, hII_diff, ?_⟩
  obtain ⟨Φ, hΦ_meas, hΦ_law⟩ := exists_rv_of_uniform_Icc hunif (Mπ.prod U_law)
  let X : Ω → E := fun ω ↦ (Φ ω).1.1
  let Y : Ω → E := fun ω ↦ (Φ ω).1.2
  let U : Ω → ℝ := fun ω ↦ (Φ ω).2
  have hX_meas : Measurable X := (measurable_fst.comp measurable_fst).comp hΦ_meas
  have hY_meas : Measurable Y := (measurable_snd.comp measurable_fst).comp hΦ_meas
  have hU_meas : Measurable U := measurable_snd.comp hΦ_meas
  have hXY_law : P.map (Prod.fst ∘ Φ) = Mπ := by
    rw [← Measure.map_map measurable_fst hΦ_meas, hΦ_law, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hX_lp : MemLp X 2 P := by
    have hm : MemLp (fun x : E ↦ ‖x‖) 2 Mμ :=
      PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace μ
    have hX_law : P.map X = Mμ := by
      change P.map (Prod.fst ∘ (Prod.fst ∘ Φ)) = Mμ
      rw [← Measure.map_map measurable_fst (measurable_fst.comp hΦ_meas), hXY_law,
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [← hX_law] at hm
    exact (memLp_norm_iff hX_meas.aestronglyMeasurable).1
      ((memLp_map_measure_iff continuous_norm.aestronglyMeasurable hX_meas.aemeasurable).1 hm)
  have hY_lp : MemLp Y 2 P := by
    have hm : MemLp (fun x : E ↦ ‖x‖) 2 Mν :=
      PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace ν
    have hY_law : P.map Y = Mν := by
      change P.map (Prod.snd ∘ (Prod.fst ∘ Φ)) = Mν
      rw [← Measure.map_map measurable_snd (measurable_fst.comp hΦ_meas), hXY_law,
        Measure.map_snd_prod, measure_univ, one_smul]
    rw [← hY_law] at hm
    exact (memLp_norm_iff hY_meas.aestronglyMeasurable).1
      ((memLp_map_measure_iff continuous_norm.aestronglyMeasurable hY_meas.aemeasurable).1 hm)
  let S_lt : ℝ → Set Ω := fun s ↦ U ⁻¹' Set.Iio s
  have hS_meas : ∀ s, MeasurableSet (S_lt s) :=
    fun s ↦ (measurableSet_Iio (a := s)).preimage hU_meas
  let Z_fn : ℝ → Ω → E := fun s ω ↦ (S_lt s)ᶜ.indicator X ω + (S_lt s).indicator Y ω
  have hZ_mem : ∀ s, MemLp (Z_fn s) 2 P := fun s ↦
    (hX_lp.indicator (hS_meas s).compl.nullMeasurableSet).add
      (hY_lp.indicator (hS_meas s).nullMeasurableSet)
  let Z : ℝ → Lp E 2 P := fun s ↦ (hZ_mem s).toLp (Z_fn s)
  have hZ_law : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s) = wassersteinConvexComb s μ ν := by
    intro s hs
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [PaperLib.ProbabilityTheory.wassersteinLawOfLp_toLp,
      PaperLib.ProbabilityTheory.wassersteinLaw_toMeasure,
      wassersteinConvexComb_toMeasure_of_mem_Icc hs]
    ext B hB
    have hZ_meas : Measurable (Z_fn s) :=
      (hX_meas.indicator (hS_meas s).compl).add (hY_meas.indicator (hS_meas s))
    rw [Measure.map_apply hZ_meas hB]
    let E_set : Set ((E × E) × ℝ) :=
      {q | ((Set.Iio s)ᶜ.indicator (fun _ ↦ q.1.1) q.2 +
        (Set.Iio s).indicator (fun _ ↦ q.1.2) q.2) ∈ B}
    have hsplit : E_set = ((B ×ˢ Set.univ) ×ˢ (Set.Iio s)ᶜ) ∪ ((Set.univ ×ˢ B) ×ˢ Set.Iio s) := by
      ext ⟨⟨x, y⟩, u⟩
      change ((Set.Iio s)ᶜ.indicator (fun _ ↦ x) u + (Set.Iio s).indicator (fun _ ↦ y) u) ∈ B ↔
        ((x ∈ B ∧ True) ∧ u ∈ (Set.Iio s)ᶜ) ∨ ((True ∧ y ∈ B) ∧ u ∈ Set.Iio s)
      by_cases hu : u ∈ Set.Iio s
      · have hnot : u ∉ (Set.Iio s)ᶜ := fun hc ↦ hc hu
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_mem hu, zero_add]
        exact ⟨fun hy ↦ Or.inr ⟨⟨trivial, hy⟩, hu⟩,
          fun h ↦ h.elim (fun h1 ↦ (hnot h1.2).elim) (fun h2 ↦ h2.1.2)⟩
      · have hc : u ∈ (Set.Iio s)ᶜ := hu
        rw [Set.indicator_of_mem hc, Set.indicator_of_notMem hu, add_zero]
        exact ⟨fun hx ↦ Or.inl ⟨⟨hx, trivial⟩, hc⟩,
          fun h ↦ h.elim (fun h1 ↦ h1.1.1) (fun h2 ↦ (hu h2.2).elim)⟩
    have hE_meas : MeasurableSet E_set := by
      rw [hsplit]
      exact ((hB.prod MeasurableSet.univ).prod (measurableSet_Iio (a := s)).compl).union
        ((MeasurableSet.univ.prod hB).prod (measurableSet_Iio (a := s)))
    have hpre : Z_fn s ⁻¹' B = Φ ⁻¹' E_set := by
      ext ω; by_cases hω : (Φ ω).2 < s
      · simp [Z_fn, S_lt, X, Y, U, E_set, hω]
      · simp [Z_fn, S_lt, X, Y, U, E_set, hω, not_lt.1 hω]
    rw [hpre, ← Measure.map_apply hΦ_meas hE_meas, hΦ_law]
    have hdisj : Disjoint ((B ×ˢ (Set.univ : Set E)) ×ˢ (Set.Iio s)ᶜ)
        (((Set.univ : Set E) ×ˢ B) ×ˢ Set.Iio s) :=
      Set.disjoint_left.2 fun ⟨_, u⟩ h1 h2 ↦ h1.2 h2.2
    rw [hsplit, measure_union hdisj
        ((MeasurableSet.univ.prod hB).prod (measurableSet_Iio (a := s))),
      Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
    have hU1 : U_law (Set.Iio s) = ENNReal.ofReal s := by
      rw [Measure.restrict_apply measurableSet_Iio, show Set.Iio s ∩ Set.Icc 0 1 = Set.Ico 0 s by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hs.2⟩⟩,
        Real.volume_Ico, sub_zero]
    have hU2 : U_law (Set.Ici s) = ENNReal.ofReal (1 - s) := by
      rw [Measure.restrict_apply measurableSet_Ici,
        show Set.Ici s ∩ Set.Icc 0 1 = Set.Icc s 1 by
          ext u; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hs.1.trans h1, h2⟩⟩,
        Real.volume_Icc]
    simp [hU1, hU2, Mμ, Mν, mul_comm]
  have hU_Ico_int : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
      ∫ u, (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) u ∂U_law = b - a := fun a b ha hb hab ↦ by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply measurableSet_Ico,
      show Set.Ico a b ∩ Set.Icc 0 1 = Set.Ico a b by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
        exact ⟨fun h ↦ h.1, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ha.1.trans h1, h2.le.trans hb.2⟩⟩,
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  let D_sq : ℝ := ∫ p : E × E, ‖p.2 - p.1‖ ^ 2 ∂Mπ
  have hZ_sub_sq : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1, s₁ ≤ s₂ →
      ‖Z s₂ - Z s₁‖ ^ 2 = (s₂ - s₁) * D_sq := by
    intro s₁ hs₁ s₂ hs₂ hle
    let J : Set Ω := U ⁻¹' Set.Ico s₁ s₂
    have hdiff_pt : ∀ ω : Ω, Z_fn s₂ ω - Z_fn s₁ ω = J.indicator (Y - X) ω := fun ω ↦ by
      dsimp only [Z_fn, S_lt, J, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico, Pi.sub_apply]
      by_cases h1 : U ω < s₁
      · simp [h1, h1.trans_le hle]
      · by_cases h2 : U ω < s₂
        · simp [h1, h2, not_lt.1 h1]
        · simp [h1, h2]
    have hae_Zsub : ⇑(Z s₂ - Z s₁) =ᵐ[P] J.indicator (Y - X) := by
      filter_upwards [Lp.coeFn_sub (Z s₂) (Z s₁), (hZ_mem s₂).coeFn_toLp,
        (hZ_mem s₁).coeFn_toLp] with ω hsub h2 h1
      rw [hsub, Pi.sub_apply, h2, h1, hdiff_pt ω]
    let ψ : (E × E) × ℝ → ℝ :=
      fun q ↦ ‖q.1.2 - q.1.1‖ ^ 2 * (Set.Ico s₁ s₂).indicator (fun _ ↦ (1 : ℝ)) q.2
    have hnorm_sq1 : ‖Z s₂ - Z s₁‖ ^ 2 = ∫ ω, ψ (Φ ω) ∂P := by
      rw [(real_inner_self_eq_norm_sq (Z s₂ - Z s₁)).symm, L2.inner_def]
      refine integral_congr_ae (hae_Zsub.mono fun ω hω ↦ ?_)
      dsimp only [ψ]; rw [hω, real_inner_self_eq_norm_sq]
      by_cases hu : U ω ∈ Set.Ico s₁ s₂ <;> simp [J, X, Y, U, hu]
    have hψ_meas : AEStronglyMeasurable ψ (P.map Φ) := by
      rw [hΦ_law]
      have hsq : Continuous (fun q : (E × E) × ℝ ↦ ‖q.1.2 - q.1.1‖ ^ 2) :=
        (continuous_pow 2).comp
          (continuous_norm.comp ((continuous_snd.comp continuous_fst).sub
            (continuous_fst.comp continuous_fst)))
      exact (hsq.measurable.mul
        ((measurable_const.indicator measurableSet_Ico).comp measurable_snd)).aestronglyMeasurable
    rw [hnorm_sq1, ← integral_map hΦ_meas.aemeasurable hψ_meas, hΦ_law]
    exact (MeasureTheory.integral_prod_mul (μ := Mπ) (ν := U_law)
      (fun p : E × E ↦ ‖p.2 - p.1‖ ^ 2)
      ((Set.Ico s₁ s₂).indicator fun _ ↦ (1 : ℝ))).trans
      (by rw [hU_Ico_int s₁ s₂ hs₁ hs₂ hle, mul_comm])
  have hZ_cont : ContinuousOn Z (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro s₀ hs₀ ε hε
    let δ : ℝ := ε ^ 2 / (max 0 D_sq + 1)
    refine ⟨δ, div_pos (sq_pos_of_pos hε) (by positivity), fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist; rw [dist_eq_norm]
    have hsq : ‖Z s - Z s₀‖ ^ 2 ≤ |s - s₀| * D_sq := by
      rcases le_total s₀ s with hle | hle
      · rw [hZ_sub_sq s₀ hs₀ s hs hle, abs_of_nonneg (sub_nonneg.2 hle)]
      · rw [norm_sub_rev, hZ_sub_sq s hs s₀ hs₀ hle, abs_of_nonpos (sub_nonpos.2 hle)]
        linarith
    refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
    have hD_le : D_sq ≤ max 0 D_sq + 1 := by linarith [le_max_right 0 D_sq]
    calc ‖Z s - Z s₀‖ ^ 2 ≤ |s - s₀| * (max 0 D_sq + 1) :=
          hsq.trans (mul_le_mul_of_nonneg_left hD_le (abs_nonneg _))
      _ < δ * (max 0 D_sq + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
      _ = ε ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hlift_cont : Continuous (PaperLib.ProbabilityTheory.wassersteinLift P F) :=
    continuous_iff_continuousAt.2 fun θ ↦ (hF θ).choose_spec.continuousAt
  have hF_curve_cont :
      ContinuousOn (fun s ↦ F (wassersteinConvexComb s μ ν)) (Set.Icc (0 : ℝ) 1) := by
    have heq : Set.EqOn (fun s ↦ PaperLib.ProbabilityTheory.wassersteinLift P F (Z s))
        (fun s ↦ F (wassersteinConvexComb s μ ν)) (Set.Icc (0 : ℝ) 1) := fun s hs ↦ by
      simp [PaperLib.ProbabilityTheory.wassersteinLift_apply, hZ_law s hs]
    exact (hlift_cont.comp_continuousOn hZ_cont).congr heq.symm
  have hπ_cpl : TauCeti.IsCoupling Mπ Mμ Mν := TauCeti.isCoupling_prod Mμ Mν
  have hMπ_p1 : MemLp (fun p : E × E ↦ p.1) 2 Mπ :=
    (memLp_norm_iff measurable_fst.aestronglyMeasurable).1
      ((PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace μ).comp_measurePreserving
        hπ_cpl.measurePreserving_fst)
  have hMπ_p2 : MemLp (fun p : E × E ↦ p.2) 2 Mπ :=
    (memLp_norm_iff measurable_snd.aestronglyMeasurable).1
      ((PaperLib.ProbabilityTheory.memLp_norm_of_wassersteinSpace ν).comp_measurePreserving
        hπ_cpl.measurePreserving_snd)
  -- Reusable continuity of `τ ↦ ∫ p, ⟪df(law (Z₀ + τ • W), p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ`
  have hcont_Mπ_line : ∀ Z₀ W : Lp E 2 P, Continuous (fun τ : ℝ ↦
      ∫ p : E × E, ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z₀ + τ • W))
        (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ) := fun Z₀ W ↦ by
    rw [continuous_iff_continuousAt]; intro τ₀
    let T := max (|τ₀| + 1) 1
    obtain ⟨B_τ, hB_τ⟩ := isCompact_Icc.bddAbove_image
      ((continuous_norm.comp (hdf_cont.comp
        (((PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp P).comp
          (continuous_const.add (continuous_id.smul (continuous_const (y := W))))).prodMk
          (continuous_const (y := (0 : E)))))).continuousOn (s := Set.Icc (τ₀ - 1) (τ₀ + 1)))
    have hdom_τ : Integrable (fun p : E × E ↦
        (B_τ + (K : ℝ) * (‖p.1‖ + T * ‖p.2 - p.1‖)) * ‖p.2 - p.1‖) Mπ :=
      ((hMπ_p2.sub hMπ_p1).norm.integrable_mul
        ((memLp_const B_τ).add ((hMπ_p1.norm.add
          ((hMπ_p2.sub hMπ_p1).norm.const_mul T)).const_mul (K : ℝ)))).congr
        (.of_forall fun _ ↦ by dsimp; ring)
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun p : E × E ↦ (B_τ + (K : ℝ) * (‖p.1‖ + T * ‖p.2 - p.1‖)) * ‖p.2 - p.1‖)
      (.of_forall fun τ ↦ (Continuous.inner (hdf_cont.comp (continuous_const.prodMk
        (continuous_fst.add (continuous_const.smul (continuous_snd.sub continuous_fst)))))
        (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
      ?_ hdom_τ (.of_forall fun p ↦ (Continuous.inner
        (hdf_cont.comp (((PaperLib.ProbabilityTheory.continuous_wassersteinLawOfLp P).comp
          (continuous_const.add (continuous_id.smul continuous_const))).prodMk
          (continuous_const.add (continuous_id.smul continuous_const))))
        continuous_const).continuousAt)
    filter_upwards [Icc_mem_nhds (by linarith : τ₀ - 1 < τ₀) (by linarith : τ₀ < τ₀ + 1)] with τ hτ
    refine .of_forall fun p ↦ ?_
    let ν_τ := PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z₀ + τ • W)
    have hτ_T : |τ| ≤ T := (abs_le.2 ⟨by linarith [hτ.1, neg_abs_le τ₀],
      by linarith [hτ.2, le_abs_self τ₀]⟩).trans (le_max_left _ _)
    have hlip_p := (hdf_lip ν_τ).dist_le_mul (p.1 + τ • (p.2 - p.1)) 0
    rw [dist_eq_norm, dist_zero_right] at hlip_p
    have hp_norm : ‖p.1 + τ • (p.2 - p.1)‖ ≤ ‖p.1‖ + T * ‖p.2 - p.1‖ :=
      (norm_add_le _ _).trans (add_le_add_right
        (by rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hτ_T (norm_nonneg _)) _)
    have hdf_p : ‖df ν_τ (p.1 + τ • (p.2 - p.1))‖ ≤
        B_τ + (K : ℝ) * (‖p.1‖ + T * ‖p.2 - p.1‖) :=
      (by linarith [norm_sub_norm_le (df ν_τ (p.1 + τ • (p.2 - p.1))) (df ν_τ 0)] :
          ‖df ν_τ (p.1 + τ • (p.2 - p.1))‖ ≤ ‖df ν_τ 0‖ + (K : ℝ) * ‖p.1 + τ • (p.2 - p.1)‖).trans
        (add_le_add (hB_τ ⟨τ, hτ, rfl⟩) (mul_le_mul_of_nonneg_left hp_norm K.coe_nonneg))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdf_p (norm_nonneg _))
  -- Right-derivative on `Ioo 0 1`
  have hderiv_right : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun r ↦ F (wassersteinConvexComb r μ ν))
        (∫ x, f (wassersteinConvexComb s μ ν) x ∂Mν -
          ∫ x, f (wassersteinConvexComb s μ ν) x ∂Mμ) (Set.Ioi s) s := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hs
    let μ_s := wassersteinConvexComb s μ ν
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
    have htarget_eq : ∫ x, f μ_s x ∂Mν - ∫ x, f μ_s x ∂Mμ =
        ∫ τ in (0 : ℝ)..1, ∫ p : E × E, ⟪df μ_s (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ := by
      have hint_f1 : Integrable (fun p : E × E ↦ f μ_s p.2) Mπ := (hf_int μ_s ν).comp_snd Mμ
      have hint_f0 : Integrable (fun p : E × E ↦ f μ_s p.1) Mπ := (hf_int μ_s μ).comp_fst Mν
      have hexp_Mπ : ∫ x, f μ_s x ∂Mν - ∫ x, f μ_s x ∂Mμ =
          ∫ p : E × E, (f μ_s p.2 - f μ_s p.1) ∂Mπ := by
        rw [integral_sub hint_f1 hint_f0, integral_prod _ hint_f1, integral_prod _ hint_f0]
        simp [Measure.real]
      have hline_Mπ : ∀ p : E × E, f μ_s p.2 - f μ_s p.1 =
          ∫ τ in (0 : ℝ)..1, ⟪df μ_s (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ := fun p ↦ by
        simpa [add_sub_cancel] using hf_line μ_s p.1 (p.2 - p.1)
      have : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) 1)) :=
        ⟨by rw [Measure.restrict_apply_univ, Set.uIoc_of_le zero_le_one, Real.volume_Ioc]
            exact ENNReal.ofReal_lt_top⟩
      have hprod_int : Integrable
          (Function.uncurry fun (τ : ℝ) (p : E × E) ↦ ⟪df μ_s (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫)
          ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod Mπ) := by
        have hdom_Mπ : Integrable (fun p : E × E ↦
            (‖df μ_s 0‖ + (K : ℝ) * (‖p.1‖ + ‖p.2 - p.1‖)) * ‖p.2 - p.1‖) Mπ :=
          ((hMπ_p2.sub hMπ_p1).norm.integrable_mul
            ((memLp_const ‖df μ_s 0‖).add
              ((hMπ_p1.norm.add (hMπ_p2.sub hMπ_p1).norm).const_mul (K : ℝ)))).congr
            (.of_forall fun _ ↦ by dsimp; ring)
        have hmeas_prod : AEStronglyMeasurable
            (Function.uncurry fun (τ : ℝ) (p : E × E) ↦ ⟪df μ_s (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫)
            ((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod Mπ) :=
          (Continuous.inner (hdf_cont.comp (continuous_const.prodMk
            ((continuous_fst.comp continuous_snd).add
              (continuous_fst.smul ((continuous_snd.comp continuous_snd).sub
                (continuous_fst.comp continuous_snd))))))
            ((continuous_snd.comp continuous_snd).sub
              (continuous_fst.comp continuous_snd))).aestronglyMeasurable
        have hae_Ioc : ∀ᵐ q : ℝ × (E × E) ∂((volume.restrict (Set.uIoc (0 : ℝ) 1)).prod Mπ),
            q.1 ∈ Set.Icc (0 : ℝ) 1 :=
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst <| by
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with τ hτ
            rw [Set.uIoc_of_le zero_le_one] at hτ; exact Set.Ioc_subset_Icc_self hτ
        refine (hdom_Mπ.comp_snd _).mono' hmeas_prod (hae_Ioc.mono fun ⟨τ, p⟩ hτ ↦ ?_)
        dsimp only [Function.uncurry]
        have hlip_τ := (hdf_lip μ_s).dist_le_mul (p.1 + τ • (p.2 - p.1)) 0
        rw [dist_eq_norm, dist_zero_right] at hlip_τ
        have hpt_norm : ‖p.1 + τ • (p.2 - p.1)‖ ≤ ‖p.1‖ + ‖p.2 - p.1‖ :=
          (norm_add_le _ _).trans (add_le_add_right
            (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
                exact mul_le_of_le_one_left (norm_nonneg _) hτ.2) _)
        have hdf_τ : ‖df μ_s (p.1 + τ • (p.2 - p.1))‖ ≤
            ‖df μ_s 0‖ + (K : ℝ) * (‖p.1‖ + ‖p.2 - p.1‖) :=
          (by linarith [norm_sub_norm_le (df μ_s (p.1 + τ • (p.2 - p.1))) (df μ_s 0)] :
              ‖df μ_s (p.1 + τ • (p.2 - p.1))‖ ≤
                ‖df μ_s 0‖ + (K : ℝ) * ‖p.1 + τ • (p.2 - p.1)‖).trans
            (add_le_add_right (mul_le_mul_of_nonneg_left hpt_norm K.coe_nonneg) _)
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdf_τ (norm_nonneg _))
      rw [hexp_Mπ]; simp_rw [hline_Mπ]
      exact (intervalIntegral_integral_swap hprod_int).symm
    let Δ_mem : ∀ r : ℝ, MemLp ((U ⁻¹' Set.Ico s r).indicator (Y - X)) 2 P := fun r ↦
      (hY_lp.sub hX_lp).indicator
        (((measurableSet_Ico (a := s) (b := r)).preimage hU_meas).nullMeasurableSet)
    let Δ : ℝ → Lp E 2 P := fun r ↦ (Δ_mem r).toLp ((U ⁻¹' Set.Ico s r).indicator (Y - X))
    have hslope_eq : ∀ r ∈ Set.Ioo s 1,
        slope (fun r' ↦ F (wassersteinConvexComb r' μ ν)) s r =
          ∫ τ in (0 : ℝ)..1,
            ∫ p : E × E,
              ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ r))
                (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ := by
      intro r hr
      have hr_Icc : r ∈ Set.Icc (0 : ℝ) 1 := ⟨(hs.1.trans hr.1).le, hr.2.le⟩
      have hrs_pos : 0 < r - s := sub_pos.2 hr.1
      have hZ_add1 : Z s + (1 : ℝ) • Δ r = Z r := by
        rw [one_smul, Lp.ext_iff]
        filter_upwards [Lp.coeFn_add (Z s) (Δ r), (hZ_mem s).coeFn_toLp, (Δ_mem r).coeFn_toLp,
          (hZ_mem r).coeFn_toLp] with ω hadd hsω hΔω hrω
        rw [hadd, Pi.add_apply, hsω, hΔω, hrω]
        dsimp only [Z_fn, S_lt, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico, Pi.sub_apply]
        by_cases h1 : U ω < s
        · simp [h1, h1.trans hr.1]
        · by_cases h2 : U ω < r
          · simp [h1, h2, not_lt.1 h1]
          · simp [h1, h2]
      have hd_τ : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ PaperLib.ProbabilityTheory.wassersteinLift P F (Z s + t • Δ r))
            ((r - s) * ∫ p : E × E,
              ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ r))
                (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ) τ := by
        intro τ _
        let ν_rτ := PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ r)
        have h1 := hF.hasDerivAt_add_smul (Z s) (Δ r) τ
        have hint_val : ∫ ω, ⟪df ν_rτ ((Z s + τ • Δ r) ω), (Δ r) ω⟫ ∂P =
            (r - s) * ∫ p : E × E, ⟪df ν_rτ (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ := by
          let ψ_rτ : (E × E) × ℝ → ℝ := fun q ↦
            ⟪df ν_rτ (q.1.1 + τ • (q.1.2 - q.1.1)), q.1.2 - q.1.1⟫ *
              (Set.Ico s r).indicator (fun _ ↦ (1 : ℝ)) q.2
          have hae_pt : ∀ᵐ ω ∂P, ⟪df ν_rτ ((Z s + τ • Δ r) ω), (Δ r) ω⟫ = ψ_rτ (Φ ω) := by
            filter_upwards [Lp.coeFn_add (Z s) (τ • Δ r), Lp.coeFn_smul τ (Δ r),
              (hZ_mem s).coeFn_toLp, (Δ_mem r).coeFn_toLp] with ω hadd hsmul hZω hΔω
            dsimp only [Pi.add_apply, Pi.smul_apply, ψ_rτ] at hadd hsmul ⊢
            rw [hadd, hsmul, hZω, hΔω]
            by_cases hu : U ω ∈ Set.Ico s r
            · have hnot : ¬ U ω < s := not_lt.2 hu.1
              simp [Z_fn, S_lt, X, Y, U, hu, hnot]
            · simp [X, Y, U, hu]
          have hψ_meas : AEStronglyMeasurable ψ_rτ (P.map Φ) := by
            rw [hΦ_law]
            exact ((Continuous.inner (hdf_cont.comp (continuous_const.prodMk
              ((continuous_fst.comp continuous_fst).add
                (continuous_const.smul ((continuous_snd.comp continuous_fst).sub
                  (continuous_fst.comp continuous_fst))))))
              ((continuous_snd.comp continuous_fst).sub
                (continuous_fst.comp continuous_fst))).measurable.mul
              ((measurable_const.indicator measurableSet_Ico).comp
                measurable_snd)).aestronglyMeasurable
          rw [integral_congr_ae hae_pt, ← integral_map hΦ_meas.aemeasurable hψ_meas, hΦ_law]
          exact (MeasureTheory.integral_prod_mul (μ := Mπ) (ν := U_law)
            (fun p : E × E ↦ ⟪df ν_rτ (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫)
            ((Set.Ico s r).indicator fun _ ↦ (1 : ℝ))).trans
            (by rw [hU_Ico_int s r hs_Icc hr_Icc hr.1.le, mul_comm])
        rwa [hint_val] at h1
      have hftc := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_τ
        ((continuous_const.mul (hcont_Mπ_line (Z s) (Δ r))).intervalIntegrable 0 1)).symm
      rw [hZ_add1, zero_smul, add_zero, PaperLib.ProbabilityTheory.wassersteinLift_apply,
        PaperLib.ProbabilityTheory.wassersteinLift_apply, hZ_law r hr_Icc, hZ_law s hs_Icc,
        intervalIntegral.integral_const_mul] at hftc
      rw [slope_def_field, hftc, mul_div_cancel_left₀ _ hrs_pos.ne']
    rw [htarget_eq]
    refine Filter.tendsto_iff_seq_tendsto.2 fun rn hrn ↦ ?_
    have hrn_lim : Tendsto rn atTop (𝓝 s) := tendsto_nhds_of_tendsto_nhdsWithin hrn
    have hrn_gt : ∀ᶠ n in atTop, rn n ∈ Set.Ioo s 1 := by
      filter_upwards [eventually_mem_of_tendsto_nhdsWithin hrn,
        (tendsto_order.1 hrn_lim).2 1 hs.2] with n hn1 hn2
      exact ⟨hn1, hn2⟩
    have hΔ_lim : Tendsto (fun n ↦ Δ (rn n)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hev : ∀ᶠ n in atTop, ‖Δ (rn n) - 0‖ ^ 2 ≤ |rn n - s| * D_sq := by
        filter_upwards [hrn_gt] with n hn
        have hΔ_eq : Δ (rn n) - 0 = Z (rn n) - Z s := by
          rw [sub_zero, Lp.ext_iff]
          filter_upwards [(Δ_mem (rn n)).coeFn_toLp, Lp.coeFn_sub (Z (rn n)) (Z s),
            (hZ_mem (rn n)).coeFn_toLp, (hZ_mem s).coeFn_toLp] with ω h1 h2 h3 h4
          rw [h1, h2, Pi.sub_apply, h3, h4]
          dsimp only [Z_fn, S_lt, Set.mem_preimage, Set.mem_Iio, Set.mem_Ico, Pi.sub_apply]
          by_cases hs1 : U ω < s
          · simp [hs1, hs1.trans hn.1]
          · by_cases hs2 : U ω < rn n
            · simp [hs1, hs2, not_lt.1 hs1]
            · simp [hs1, hs2]
        rw [hΔ_eq, hZ_sub_sq s hs_Icc (rn n) ⟨(hs.1.trans hn.1).le, hn.2.le⟩ hn.1.le,
          abs_of_nonneg (sub_nonneg.2 hn.1.le)]
      have hsq0 : Tendsto (fun n ↦ ‖Δ (rn n) - 0‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _) hev <| by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hrn_lim).mul_const D_sq
      simpa using (Real.continuous_sqrt.tendsto 0).comp hsq0 |>.congr fun n ↦
        Real.sqrt_sq (norm_nonneg _)
    have hlaw_unif_rn : ∀ r0 > 0, ∀ᶠ n : ℕ in atTop, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        dist (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ (rn n))) μ_s < r0 := by
      intro r0 hr0
      filter_upwards [(tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.1 hΔ_lim)).2 r0 hr0]
        with n hn τ hτ
      have hdist_le : dist (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s +
        τ • Δ (rn n))) μ_s ≤
          ‖τ • Δ (rn n)‖ := by
        rw [show μ_s =
          PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s) from (hZ_law s hs_Icc).symm]
        simpa [dist_eq_norm] using
          (PaperLib.ProbabilityTheory.lipschitzWith_wassersteinLawOfLp P).dist_le_mul
            (Z s + τ • Δ (rn n)) (Z s)
      refine hdist_le.trans_lt ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt (by simpa using hn)
    obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.continuousAt_iff.1
      (hdf_cont.continuousAt (x := (μ_s, (0 : E)))) 1 one_pos
    have hdom_Mπ : Integrable (fun p : E × E ↦
        (‖df μ_s 0‖ + 1 + (K : ℝ) * (‖p.1‖ + ‖p.2 - p.1‖)) * ‖p.2 - p.1‖) Mπ :=
      ((hMπ_p2.sub hMπ_p1).norm.integrable_mul
        ((memLp_const (‖df μ_s 0‖ + 1)).add
          ((hMπ_p1.norm.add (hMπ_p2.sub hMπ_p1).norm).const_mul (K : ℝ)))).congr
        (.of_forall fun _ ↦ by dsimp; ring)
    have hpt_bound_rn : ∀ᶠ n in atTop, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ p : E × E,
        ‖⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ (rn n)))
            (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫‖ ≤
          (‖df μ_s 0‖ + 1 + (K : ℝ) * (‖p.1‖ + ‖p.2 - p.1‖)) * ‖p.2 - p.1‖ := by
      filter_upwards [hlaw_unif_rn δ_s hδ_s] with n hn τ hτ p
      let ν_nτ := PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ (rn n))
      have hdf0 : ‖df ν_nτ 0‖ ≤ ‖df μ_s 0‖ + 1 := by
        have hd0 : dist (df ν_nτ 0) (df μ_s 0) < 1 := hball_s (x := (ν_nτ, (0 : E))) <| by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hn τ hτ
        rw [dist_eq_norm] at hd0; linarith [norm_sub_norm_le (df ν_nτ 0) (df μ_s 0)]
      have hlip_p := (hdf_lip ν_nτ).dist_le_mul (p.1 + τ • (p.2 - p.1)) 0
      rw [dist_eq_norm, dist_zero_right] at hlip_p
      have hp_norm : ‖p.1 + τ • (p.2 - p.1)‖ ≤ ‖p.1‖ + ‖p.2 - p.1‖ :=
        (norm_add_le _ _).trans (add_le_add_right
          (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ.1]
              exact mul_le_of_le_one_left (norm_nonneg _) hτ.2) _)
      have hdf_p : ‖df ν_nτ (p.1 + τ • (p.2 - p.1))‖ ≤
          ‖df μ_s 0‖ + 1 + (K : ℝ) * (‖p.1‖ + ‖p.2 - p.1‖) :=
        (by linarith [norm_sub_norm_le (df ν_nτ (p.1 + τ • (p.2 - p.1))) (df ν_nτ 0)] :
            ‖df ν_nτ (p.1 + τ • (p.2 - p.1))‖ ≤
              ‖df ν_nτ 0‖ + (K : ℝ) * ‖p.1 + τ • (p.2 - p.1)‖).trans
          (add_le_add hdf0 (mul_le_mul_of_nonneg_left hp_norm K.coe_nonneg))
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdf_p (norm_nonneg _))
    have hint_lim : Tendsto
        (fun n ↦ ∫ τ in (0 : ℝ)..1, ∫ p : E × E,
          ⟪df (PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ (rn n)))
            (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ)
        atTop
        (𝓝 (∫ τ in (0 : ℝ)..1, ∫ p : E × E, ⟪df μ_s (p.1 + τ • (p.2 - p.1)), p.2 - p.1⟫ ∂Mπ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ ∫ p : E × E,
          (‖df μ_s 0‖ + 1 + (K : ℝ) * (‖p.1‖ + ‖p.2 - p.1‖)) * ‖p.2 - p.1‖ ∂Mπ)
        (.of_forall fun n ↦ (hcont_Mπ_line (Z s) (Δ (rn n))).aestronglyMeasurable) ?_
        intervalIntegrable_const ?_
      · filter_upwards [hpt_bound_rn] with n hn
        refine .of_forall fun τ hτ ↦ (norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_Mπ
            (.of_forall fun p ↦ ?_))
        rw [Set.uIoc_of_le zero_le_one] at hτ
        exact hn τ (Set.Ioc_subset_Icc_self hτ) p
      · refine .of_forall fun τ hτ ↦ ?_
        rw [Set.uIoc_of_le zero_le_one] at hτ
        have hτ_Icc := Set.Ioc_subset_Icc_self hτ
        have hn_law : Tendsto
            (fun n ↦ PaperLib.ProbabilityTheory.wassersteinLawOfLp P (Z s + τ • Δ (rn n)))
            atTop (𝓝 μ_s) := Metric.tendsto_nhds.2 fun r0 hr0 ↦
          (hlaw_unif_rn r0 hr0).mono fun n hn ↦ hn τ hτ_Icc
        exact tendsto_integral_filter_of_dominated_convergence
          (bound := fun p : E × E ↦ (‖df μ_s 0‖ + 1 + (K : ℝ) * (‖p.1‖ + ‖p.2 - p.1‖)) *
            ‖p.2 - p.1‖)
          (.of_forall fun _ ↦ (Continuous.inner (hdf_cont.comp (continuous_const.prodMk
            (continuous_fst.add (continuous_const.smul (continuous_snd.sub continuous_fst)))))
            (continuous_snd.sub continuous_fst)).aestronglyMeasurable)
          (hpt_bound_rn.mono fun _ hn ↦ .of_forall fun p ↦ hn τ hτ_Icc p) hdom_Mπ
          (.of_forall fun _ ↦ ((Continuous.inner (hdf_cont.comp
            (continuous_id.prodMk continuous_const)) continuous_const).tendsto μ_s).comp hn_law)
    exact hint_lim.congr' (hrn_gt.mono fun n hn ↦ (hslope_eq (rn n) hn).symm)
  have hftc_s := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one
    hF_curve_cont hderiv_right hII_diff
  rw [wassersteinConvexComb_one, wassersteinConvexComb_zero] at hftc_s
  exact hftc_s.symm

end Converse

end MeasureTheory
