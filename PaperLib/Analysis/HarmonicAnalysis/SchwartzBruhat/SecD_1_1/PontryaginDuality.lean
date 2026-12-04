module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.DualMap
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.FourierTransform
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.PlancherelMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import PaperLib.Analysis.Fourier.PontryaginTopology
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Convolution
import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.Plancherel
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Ring.Real
import TauCeti.MeasureTheory.Integral.PeakFunction

/-!
# Pontryagin Duality Theorem for Locally Compact Abelian Groups

This file proves the full Pontryagin duality theorem for an arbitrary Hausdorff locally compact
abelian group $G$ (without second-countability, $\sigma$-finiteness, or measurable-space hypotheses
in the duality theorem signatures):

1. **Injectivity and separation of points** (`PontryaginDual.exists_char_ne_one_of_ne_one`,
   `PontryaginDual.eval_injective`, `PontryaginDual.dualityPairing_separating`): continuous
   characters separate points of $G$, so the canonical evaluation homomorphism
   `PontryaginDual.eval G : G →ₜ* PontryaginDual (PontryaginDual G)` is injective and the duality
   pairing is separating in both arguments.
2. **Topological embedding and closed range** (`PontryaginDual.isInducing_eval`,
   `PontryaginDual.isClosed_range_eval`, `PontryaginDual.isClosedEmbedding_eval`): `eval G` is a
   topological embedding with closed range, proved via autocorrelation Bochner measures and inner
   regularity on `PontryaginDual G`.
3. **Surjectivity** (`PontryaginDual.eval_surjective`): `eval G` is surjective onto the double
   dual, proved by applying the Plancherel unitary equivalence on `PontryaginDual G`, Fourier
   Fubini, $C_0$ density of $\mathcal{F}_G(C_c(G))$, and $L^1$ local vanishing.
4. **Canonical topological group isomorphism and compact–discrete duality**
   (`PontryaginDual.bidualEquiv`, `PontryaginDual.compactSpace_iff_discreteTopology`,
   `PontryaginDual.discreteTopology_iff_compactSpace`): packages `eval G` as a continuous
   multiplicative isomorphism $G \simeqₜ* \widehat{\widehat{G}}$ natural in $G$ and deduces that
   $G$ is compact iff $\widehat{G}$ is discrete, and $G$ is discrete iff $\widehat{G}$ is compact.
5. **$C_0$ Fourier inversion corollary**
   (`MeasureTheory.Integrable.tendsto_cocompact_fourierTransform_eval`,
   `MeasureTheory.Integrable.fourierInversionC0`,
   `MeasureTheory.Integrable.fourierInversionC0_ae_eq`): combines Riemann–Lebesgue on the dual
   with `bidualEquiv` to bundle the inverse Fourier transform as an element of $C_0(G, \mathbb{C})$.
6. **Concrete non-vacuity witnesses** on `Circle`, `Multiplicative ℤ`, and `Multiplicative ℝ`.

## Main declarations

* `PontryaginDual.exists_char_ne_one_of_ne_one`, `PontryaginDual.eval_injective`,
  `PontryaginDual.dualityPairing_separating`: separation of points and injectivity of `eval G`.
* `PontryaginDual.isInducing_eval`, `PontryaginDual.isClosed_range_eval`,
  `PontryaginDual.isClosedEmbedding_eval`: `eval G` is a closed topological embedding.
* `PontryaginDual.eval_surjective`: surjectivity of `eval G` onto the double dual.
* `PontryaginDual.bidualEquiv`, `PontryaginDual.bidualEquiv_toContinuousMonoidHom`,
  `PontryaginDual.bidualEquiv_apply`, `PontryaginDual.bidualEquiv_apply_apply`,
  `PontryaginDual.bidualEquiv_symm_eval`, `PontryaginDual.eval_bidualEquiv_symm`,
  `PontryaginDual.bidualEquiv_naturality`, `PontryaginDual.bidualEquiv_mapEquiv`: canonical
  double-dual topological group isomorphism and its naturality API.
* `PontryaginDual.compactSpace_iff_discreteTopology`,
  `PontryaginDual.discreteTopology_iff_compactSpace`: compact–discrete duality.
* `MeasureTheory.Integrable.tendsto_cocompact_fourierTransform_eval`,
  `MeasureTheory.Integrable.tendsto_cocompact_fourierTransform_eval_inv`,
  `MeasureTheory.Integrable.fourierInversionC0`,
  `MeasureTheory.Integrable.fourierInversionC0_apply`,
  `MeasureTheory.Integrable.fourierInversionC0_ae_eq`,
  `MeasureTheory.Integrable.fourierInversionC0_eq_of_continuous`: $C_0$ Fourier inversion.
* `PontryaginDual.bidualEquiv_circle_nontrivial`,
  `PontryaginDual.discreteTopology_pontryaginDual_circle`,
  `PontryaginDual.compactSpace_pontryaginDual_multiplicativeInt`,
  `PontryaginDual.not_discreteTopology_pontryaginDual_multiplicativeReal`,
  `PontryaginDual.not_compactSpace_pontryaginDual_multiplicativeReal`: concrete witnesses.

## Source correspondence

Pontryagin duality theorem, compact–discrete duality, and $C_0$ Fourier inversion for arbitrary
Hausdorff locally compact abelian groups.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped CompactlySupported ENNReal Pointwise ZeroAtInfty

/-! ### Section 1: Private autocorrelation and analytic helpers -/

namespace PontryaginDual

section PrivateHelpers

private lemma eq_zero_of_norm_le_mul_pos {z : ℂ} {I : ℝ} (hI : 0 ≤ I)
    (h : ∀ ε > 0, ‖z‖ ≤ ε * I) : z = 0 := by
  refine norm_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg z))
  have hpos : 0 < I + 1 := by linarith
  have h1 := h (δ / (I + 1)) (div_pos hδ hpos)
  have h2 : δ / (I + 1) * I ≤ δ := by rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
  linarith

private lemma exists_bound_of_hasCompactSupport {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hfc : Continuous f) (hfs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuousOn hfc.continuousOn
  refine ⟨max C 0, le_max_right C 0, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left C 0)
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Given a neighborhood `U` of `1` in a locally compact Hausdorff abelian group `G` with regular
Haar measure `μ`, construct `f ∈ C_c(G, ℂ)` with `0 < ∫ ‖f‖² ∂μ` whose autocorrelation `f ∗ f̃`
vanishes everywhere outside `U`. -/
private theorem exists_autocorr_pos_and_zero_outside
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ f : G → ℂ, Continuous f ∧ HasCompactSupport f ∧
      0 < ∫ g, ‖f g‖ ^ 2 ∂μ ∧
      ∀ x ∉ U, groupConvolution μ f (groupInvolution f) x = 0 := by
  have hdiv : Tendsto (fun p : G × G ↦ p.1 * p.2⁻¹) (𝓝 (1, 1)) (𝓝 (1 : G)) := by
    have h : Tendsto (fun p : G × G ↦ p.1 * p.2⁻¹) (𝓝 (1, 1)) (𝓝 ((1 : G) * (1 : G)⁻¹)) :=
      continuousAt_fst.tendsto.mul continuousAt_snd.tendsto.inv
    simpa using h
  rw [nhds_prod_eq] at hdiv
  obtain ⟨W₁, hW₁, W₂, hW₂, hW₁₂⟩ := Filter.mem_prod_iff.mp (hdiv hU)
  let W : Set G := W₁ ∩ W₂
  have hW : W ∈ 𝓝 (1 : G) := Filter.inter_mem hW₁ hW₂
  obtain ⟨φ, -, hφW, hφ1⟩ := TauCeti.exists_nonneg_tsupport_subset_integral_eq_one μ hW
  let f : G → ℂ := fun g ↦ (φ g : ℂ)
  have hfc : Continuous f := Complex.continuous_ofReal.comp φ.continuous
  have hfs : HasCompactSupport f := φ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfW : tsupport f ⊆ W :=
    (tsupport_comp_subset Complex.ofReal_zero (φ : G → ℝ)).trans hφW
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, φ g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∫ g, φ g ∂μ = 0 := by simp [hall]
    linarith
  have hsq_s : HasCompactSupport (fun g ↦ ‖f g‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hfs fun g hg ↦
      subset_tsupport f fun h0 ↦ hg (by simp [h0])
  have hpos : 0 < ∫ g, ‖f g‖ ^ 2 ∂μ :=
    (hfc.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := g₀) hsq_s
      (fun _ ↦ sq_nonneg _) (by simp [f, hg₀])
  refine ⟨f, hfc, hfs, hpos, fun x hx ↦ ?_⟩
  rw [groupConvolution_apply]
  have hzero_int : ∀ y : G, f y * groupInvolution f (y⁻¹ * x) = 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport f
    · have hnot : (y⁻¹ * x)⁻¹ ∉ tsupport f := fun hmem ↦ by
        have h1 : y ∈ W₁ := (hfW hy).1
        have h2 : (y⁻¹ * x)⁻¹ ∈ W₂ := (hfW hmem).2
        have hxU : y * ((y⁻¹ * x)⁻¹)⁻¹ ∈ U := hW₁₂ (Set.mk_mem_prod h1 h2)
        rw [inv_inv, mul_inv_cancel_left] at hxU
        exact hx hxU
      rw [groupInvolution_apply, image_eq_zero_of_notMem_tsupport hnot, star_zero, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  simp_rw [hzero_int, integral_zero]

end PrivateHelpers

/-! ### Section 2: Injectivity of `eval G` and separating duality pairing -/

section Injectivity

/-- **Character separation of points**: on any Hausdorff locally compact abelian group `G`, every
non-identity element `g ≠ 1` admits a continuous character `χ : PontryaginDual G` with `χ g ≠ 1`.
-/
theorem exists_char_ne_one_of_ne_one {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] {g : G} (hg : g ≠ 1) :
    ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  have _ : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  have hU : ({g}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simpa [eq_comm] using hg)
  obtain ⟨f, hfc, hfs, hpos, hzero⟩ := exists_autocorr_pos_and_zero_outside μ hU
  by_contra hall
  push Not at hall
  have hconv_eq : groupConvolution μ f (groupInvolution f) g =
      groupConvolution μ f (groupInvolution f) 1 := by
    rw [groupConvolution_groupInvolution_eq_integral_plancherel μ hfc hfs g,
      groupConvolution_groupInvolution_eq_integral_plancherel μ hfc hfs 1]
    refine integral_congr_ae (.of_forall fun χ ↦ ?_)
    dsimp only
    have hχg : χ g⁻¹ = χ 1⁻¹ := by simp [hall χ]
    rw [hχg]
  have hg0 : groupConvolution μ f (groupInvolution f) g = 0 := hzero g (by simp)
  rw [hg0, groupConvolution_groupInvolution_one_eq_integral] at hconv_eq
  have hsq_s : HasCompactSupport (fun x ↦ ‖f x‖ ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact hfs fun x hx ↦
      subset_tsupport f fun h0 ↦ hx (by simp [h0])
  have hreal : (∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) ∂μ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm ((hfc.norm.pow 2).integrable_of_hasCompactSupport hsq_s)
  rw [hreal] at hconv_eq
  exact hpos.ne' (Complex.ofReal_injective hconv_eq.symm)

/-- **Injectivity of canonical evaluation**: for any Hausdorff locally compact abelian group `G`,
the canonical homomorphism `PontryaginDual.eval G : G →ₜ* PontryaginDual (PontryaginDual G)` is
injective. -/
theorem eval_injective (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Function.Injective (PontryaginDual.eval G) := by
  intro g₁ g₂ h
  by_contra hne
  have hdiv : g₁ * g₂⁻¹ ≠ 1 := fun h1 ↦ hne (mul_inv_eq_one.mp h1)
  obtain ⟨χ, hχ⟩ := exists_char_ne_one_of_ne_one hdiv
  have hχeq : χ g₁ = χ g₂ := DFunLike.congr_fun h χ
  exact hχ (by rw [_root_.map_mul, map_inv, hχeq, mul_inv_cancel])

/-- **Separating duality pairing**: on any Hausdorff locally compact abelian group `G`, the
canonical pairing `PontryaginDual.dualityPairing G` is separating in both arguments. -/
theorem dualityPairing_separating (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (∀ g : G, (∀ χ : PontryaginDual G, dualityPairing G (g, χ) = 1) → g = 1) ∧
      (∀ χ : PontryaginDual G, (∀ g : G, dualityPairing G (g, χ) = 1) → χ = 1) := by
  refine ⟨fun g hg ↦ ?_, fun χ hχ ↦ PontryaginDual.ext hχ⟩
  exact eval_injective G (PontryaginDual.ext fun χ ↦ by simpa using hg χ)

end Injectivity

/-! ### Section 3: Topological embedding and closed range of `eval G` -/

section EmbeddingAndClosedRange

/-- **Topological embedding of `eval G`**: for any locally compact abelian group `G`,
`PontryaginDual.eval G` induces the topology of `G` from `PontryaginDual (PontryaginDual G)`. -/
theorem isInducing_eval (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] :
    Topology.IsInducing (PontryaginDual.eval G) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  have _ : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  rw [IsTopologicalGroup.isInducing_iff_nhds_one]
  refine le_antisymm ?_ ?_
  · have hcont : ContinuousAt (eval G) 1 := (map_continuous (eval G)).continuousAt
    rw [← _root_.map_one (eval G)]
    exact hcont.tendsto.le_comap
  · intro U hU
    obtain ⟨f, hfc, hfs, hpos, hzero⟩ := exists_autocorr_pos_and_zero_outside μ hU
    let ν := autocorrMeasure μ hfc hfs
    have _ : ν.toMeasure.InnerRegular := autocorrMeasure_innerRegular μ hfc hfs
    set I : ℝ := ∫ g, ‖f g‖ ^ 2 ∂μ
    have hI_eq : ν.toMeasure.real Set.univ = I := autocorrMeasure_univ_real μ hfc hfs
    have h1_eq : groupConvolution μ f (groupInvolution f) 1 = (I : ℂ) := by
      rw [← hI_eq, autocorrMeasure_univ μ hfc hfs, groupConvolution_groupInvolution_one_eq_integral]
    obtain ⟨K, -, hK_comp, hK_diff⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
      (μ := ν.toMeasure) (measure_ne_top _ _)
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < I / 4)).ne'
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hKc_lt : ν.toMeasure.real Kᶜ < I / 4 := by
      have hdiff' : ν.toMeasure Kᶜ < ENNReal.ofReal (I / 4) := by
        simpa [Set.sdiff_eq, Set.univ_inter] using hK_diff
      rw [Measure.real, ← ENNReal.toReal_ofReal (show 0 ≤ I / 4 by positivity)]
      exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hdiff'
    let V : Set (PontryaginDual (PontryaginDual G)) :=
      PontryaginDual.compactBall (1 : PontryaginDual (PontryaginDual G)) K (1 / 2)
    have hV_nhds : V ∈ 𝓝 (1 : PontryaginDual (PontryaginDual G)) :=
      (isOpen_compactBall 1 hK_comp (1 / 2)).mem_nhds (self_mem_compactBall 1 K (by norm_num))
    refine Filter.mem_comap.mpr ⟨V, hV_nhds, fun x hxV ↦ ?_⟩
    by_contra hxU
    have hK_lt : ∀ χ ∈ K, ‖(χ x⁻¹ : ℂ) - 1‖ < 1 / 2 := fun χ hχ ↦ by
      have h1 : ‖(χ x : ℂ) - 1‖ < 1 / 2 := hxV χ hχ
      have hstar : (χ x⁻¹ : ℂ) - 1 = star ((χ x : ℂ) - 1) := by
        rw [map_inv, Circle.coe_inv_eq_conj, star_sub, star_one, RCLike.star_def]
      rw [hstar, norm_star]
      exact h1
    have hle2 : ∀ χ : PontryaginDual G, ‖(χ x⁻¹ : ℂ) - 1‖ ≤ 2 := fun χ ↦ by
      have htri := norm_sub_le (χ x⁻¹ : ℂ) (1 : ℂ)
      rw [Circle.norm_coe, norm_one] at htri
      linarith
    have hchar_cont : Continuous (fun χ : PontryaginDual G ↦ (χ x⁻¹ : ℂ)) :=
      continuous_subtype_val.comp (continuous_eval_const (F := G →ₜ* Circle) x⁻¹)
    have hchar_int : Integrable (fun χ : PontryaginDual G ↦ (χ x⁻¹ : ℂ)) ν.toMeasure :=
      (integrable_const (1 : ℝ)).mono' hchar_cont.aestronglyMeasurable
        (.of_forall fun χ ↦ by rw [Circle.norm_coe])
    have hdiff_int : Integrable (fun χ : PontryaginDual G ↦ (χ x⁻¹ : ℂ) - 1) ν.toMeasure :=
      hchar_int.sub (integrable_const (1 : ℂ))
    have hdiff_eq : groupConvolution μ f (groupInvolution f) x -
          groupConvolution μ f (groupInvolution f) 1 =
        ∫ χ, ((χ x⁻¹ : ℂ) - 1) ∂ν.toMeasure := by
      rw [← integral_inv_autocorrMeasure μ hfc hfs x, ← integral_inv_autocorrMeasure μ hfc hfs 1]
      have h1_int : (∫ χ, ((χ (1 : G)⁻¹ : Circle) : ℂ) ∂ν.toMeasure) =
          ∫ _ : PontryaginDual G, (1 : ℂ) ∂ν.toMeasure :=
        integral_congr_ae (.of_forall fun χ ↦ by simp)
      rw [h1_int, ← integral_sub hchar_int (integrable_const (1 : ℂ))]
    have hK_part : ‖∫ χ in K, ((χ x⁻¹ : ℂ) - 1) ∂ν.toMeasure‖ ≤ I * (1 / 2) := by
      calc ‖∫ χ in K, ((χ x⁻¹ : ℂ) - 1) ∂ν.toMeasure‖
          ≤ ∫ _ in K, (1 / 2 : ℝ) ∂ν.toMeasure :=
            norm_integral_le_of_norm_le (integrable_const _) <|
              (ae_restrict_iff' hK_meas).mpr (.of_forall fun χ hχ ↦ (hK_lt χ hχ).le)
        _ = ν.toMeasure.real K * (1 / 2) := by rw [setIntegral_const, smul_eq_mul]
        _ ≤ I * (1 / 2) := by
            gcongr
            rw [← hI_eq]
            exact measureReal_mono (subset_univ K)
    have hKc_part : ‖∫ χ in Kᶜ, ((χ x⁻¹ : ℂ) - 1) ∂ν.toMeasure‖ < (I / 4) * 2 := by
      calc ‖∫ χ in Kᶜ, ((χ x⁻¹ : ℂ) - 1) ∂ν.toMeasure‖
          ≤ ∫ _ in Kᶜ, (2 : ℝ) ∂ν.toMeasure :=
            norm_integral_le_of_norm_le (integrable_const _) (.of_forall hle2)
        _ = ν.toMeasure.real Kᶜ * 2 := by rw [setIntegral_const, smul_eq_mul]
        _ < (I / 4) * 2 := by gcongr
    have hnorm_lt : ‖groupConvolution μ f (groupInvolution f) x -
        groupConvolution μ f (groupInvolution f) 1‖ < I := by
      rw [hdiff_eq, ← integral_add_compl hK_meas hdiff_int]
      have hadd := norm_add_le (∫ χ in K, ((χ x⁻¹ : ℂ) - 1) ∂ν.toMeasure)
        (∫ χ in Kᶜ, ((χ x⁻¹ : ℂ) - 1) ∂ν.toMeasure)
      linarith
    rw [hzero x hxU, h1_eq, zero_sub, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hpos.le] at hnorm_lt
    exact lt_irrefl I hnorm_lt

/-- **Closedness of the range of `eval G`**: for any locally compact abelian group `G`,
the image `Set.range (PontryaginDual.eval G)` is closed in `PontryaginDual (PontryaginDual G)`. -/
theorem isClosed_range_eval (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] :
    IsClosed (Set.range (PontryaginDual.eval G)) := by
  let R : Set (PontryaginDual (PontryaginDual G)) := Set.range (eval G)
  rw [← closure_subset_iff_isClosed]
  intro y hy
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hcomap : K₀ ∈ Filter.comap (eval G) (𝓝 (1 : PontryaginDual (PontryaginDual G))) := by
    rwa [← (IsTopologicalGroup.isInducing_iff_nhds_one.mp (isInducing_eval G))]
  obtain ⟨U₀, hU₀_nhds, hU₀_sub⟩ := Filter.mem_comap.mp hcomap
  obtain ⟨U, hU_sub, hU_open, h1U⟩ := mem_nhds_iff.mp hU₀_nhds
  let K : Set (PontryaginDual (PontryaginDual G)) := eval G '' K₀
  have hK_closed : IsClosed K := (hK₀_comp.image (map_continuous (eval G))).isClosed
  have hUR_sub : U ∩ R ⊆ K := by
    rintro z ⟨hzU, g, rfl⟩
    exact ⟨g, hU₀_sub (hU_sub hzU), rfl⟩
  let N : Set (PontryaginDual (PontryaginDual G)) := (fun z ↦ z⁻¹ * y) ⁻¹' U
  have hN_open : IsOpen N := hU_open.preimage (continuous_inv.mul continuous_const)
  have hyN : y ∈ N := by simpa [N] using h1U
  obtain ⟨h, hhN, hhR⟩ := mem_closure_iff.mp hy N hN_open hyN
  obtain ⟨g₀, rfl⟩ := hhR
  let w : PontryaginDual (PontryaginDual G) := (eval G g₀)⁻¹ * y
  have hwU : w ∈ U := hhN
  have hw_clR : w ∈ closure R := by
    have hmaps : (fun z ↦ (eval G g₀)⁻¹ * z) '' R ⊆ R := by
      rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g₀⁻¹ * g, by rw [_root_.map_mul, map_inv]⟩
    exact closure_mono hmaps
      (image_closure_subset_closure_image (continuous_const_mul (eval G g₀)⁻¹)
        (Set.mem_image_of_mem _ hy))
  have hw_clK : w ∈ closure K := by
    rw [mem_closure_iff]
    intro O hO hwO
    obtain ⟨z, ⟨hzO, hzU⟩, hzR⟩ :=
      mem_closure_iff.mp hw_clR (O ∩ U) (hO.inter hU_open) ⟨hwO, hwU⟩
    exact ⟨z, hzO, hUR_sub ⟨hzU, hzR⟩⟩
  have hwK : w ∈ K := hK_closed.closure_eq ▸ hw_clK
  obtain ⟨g₁, -, hg₁⟩ := hwK
  refine ⟨g₀ * g₁, ?_⟩
  rw [_root_.map_mul, hg₁]
  simp [w]

/-- **Closed topological embedding of `eval G`**: for any Hausdorff locally compact abelian group
`G`, `PontryaginDual.eval G` is a closed embedding into `PontryaginDual (PontryaginDual G)`. -/
theorem isClosedEmbedding_eval (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Topology.IsClosedEmbedding (PontryaginDual.eval G) :=
  ⟨⟨isInducing_eval G, eval_injective G⟩, isClosed_range_eval G⟩

end EmbeddingAndClosedRange

/-! ### Section 4: Surjectivity of `eval G` -/

section Surjectivity

/-- **Surjectivity of canonical evaluation**: for any Hausdorff locally compact abelian group `G`,
the canonical homomorphism `PontryaginDual.eval G : G →ₜ* PontryaginDual (PontryaginDual G)` is
surjective. -/
theorem eval_surjective (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    Function.Surjective (PontryaginDual.eval G) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)
  have _ : BorelSpace (PontryaginDual G) := ⟨rfl⟩
  let _ : MeasurableSpace (PontryaginDual (PontryaginDual G)) :=
    borel (PontryaginDual (PontryaginDual G))
  have _ : BorelSpace (PontryaginDual (PontryaginDual G)) := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let μ_hat : Measure (PontryaginDual G) := plancherelMeasure μ
  let μ_hat_hat : Measure (PontryaginDual (PontryaginDual G)) := plancherelMeasure μ_hat
  by_contra hnot_surj
  have hex : ∃ α₀ : PontryaginDual (PontryaginDual G), α₀ ∉ Set.range (eval G) := by
    by_contra hall
    push Not at hall
    exact hnot_surj fun α ↦ hall α
  obtain ⟨α₀, hα₀⟩ := hex
  have hcompl_nhds : (Set.range (eval G))ᶜ ∈ 𝓝 α₀ :=
    (isClosed_range_eval G).isOpen_compl.mem_nhds hα₀
  have hU : (fun γ ↦ α₀ * γ) ⁻¹' (Set.range (eval G))ᶜ ∈
      𝓝 (1 : PontryaginDual (PontryaginDual G)) := by
    have hcont : ContinuousAt (fun γ : PontryaginDual (PontryaginDual G) ↦ α₀ * γ) 1 :=
      (continuous_const_mul α₀).continuousAt
    rw [ContinuousAt, mul_one] at hcont
    exact hcont hcompl_nhds
  obtain ⟨G_fun, hGc, hGs, hGpos, hGzero⟩ := exists_autocorr_pos_and_zero_outside μ_hat_hat hU
  let F_fun : PontryaginDual (PontryaginDual G) → ℂ := fun β ↦ G_fun (α₀⁻¹ * β)
  have hFc : Continuous F_fun := hGc.comp (continuous_const_mul α₀⁻¹)
  have hFs : HasCompactSupport F_fun := hGs.comp_homeomorph (Homeomorph.mulLeft α₀⁻¹)
  have hconv_shift : ∀ α : PontryaginDual (PontryaginDual G),
      groupConvolution μ_hat_hat F_fun (groupInvolution G_fun) α =
        groupConvolution μ_hat_hat G_fun (groupInvolution G_fun) (α₀⁻¹ * α) := fun α ↦ by
    rw [groupConvolution_apply, groupConvolution_apply,
      ← integral_mul_left_eq_self (fun β ↦ F_fun β * groupInvolution G_fun (β⁻¹ * α)) α₀]
    refine integral_congr_ae (.of_forall fun β ↦ ?_)
    simp only [F_fun, inv_mul_cancel_left, mul_inv_rev, mul_assoc]
  have hF₂ : MemLp F_fun 2 μ_hat_hat := hFc.memLp_of_hasCompactSupport hFs
  have hG₂ : MemLp G_fun 2 μ_hat_hat := hGc.memLp_of_hasCompactSupport hGs
  let Ueq := Lp.plancherelEquiv μ_hat
  let u : Lp ℂ 2 μ_hat := Ueq.symm (hF₂.toLp F_fun)
  let v : Lp ℂ 2 μ_hat := Ueq.symm (hG₂.toLp G_fun)
  let k : PontryaginDual G → ℂ := fun χ ↦ u χ * star (v χ)
  have hk_int : Integrable k μ_hat :=
    (L2.integrable_inner (𝕜 := ℂ) v u).congr (.of_forall fun χ ↦ by
      dsimp only [k]
      rw [RCLike.inner_apply', ← RCLike.star_def, mul_comm])
  have hft_k : ∀ α : PontryaginDual (PontryaginDual G),
      fourierTransform μ_hat k α =
        groupConvolution μ_hat_hat G_fun (groupInvolution G_fun) (α₀⁻¹ * α) := fun α ↦ by
    rw [Lp.fourierTransform_mul_star_eq_groupConvolution μ_hat u v α]
    have hu_ae : (Lp.plancherelEquiv μ_hat u : PontryaginDual (PontryaginDual G) → ℂ) =ᵐ[μ_hat_hat]
        F_fun := by
      have hu_eq : Lp.plancherelEquiv μ_hat u = hF₂.toLp F_fun := Ueq.apply_symm_apply _
      rw [hu_eq]
      exact hF₂.coeFn_toLp
    have hv_ae : groupInvolution (Lp.plancherelEquiv μ_hat v) =ᵐ[μ_hat_hat]
        groupInvolution G_fun := by
      have hv_eq : Lp.plancherelEquiv μ_hat v = hG₂.toLp G_fun := Ueq.apply_symm_apply _
      rw [hv_eq]
      filter_upwards [(Measure.measurePreserving_inv μ_hat_hat).quasiMeasurePreserving.ae_eq_comp
        hG₂.coeFn_toLp] with β hβ
      simp only [Function.comp_apply] at hβ
      simp only [groupInvolution_apply, hβ]
    rw [groupConvolution_congr_ae hu_ae hv_ae α, hconv_shift α]
  have hft_α₀_ne : fourierTransform μ_hat k α₀ ≠ 0 := by
    rw [hft_k α₀, inv_mul_cancel, groupConvolution_groupInvolution_one_eq_integral]
    have hsq_s : HasCompactSupport (fun β ↦ ‖G_fun β‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hGs fun β hβ ↦
        subset_tsupport G_fun fun h0 ↦ hβ (by simp [h0])
    have hreal : (∫ β, ((‖G_fun β‖ ^ 2 : ℝ) : ℂ) ∂μ_hat_hat) =
        ((∫ β, ‖G_fun β‖ ^ 2 ∂μ_hat_hat : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm ((hGc.norm.pow 2).integrable_of_hasCompactSupport hsq_s)
    rw [hreal]
    exact Complex.ofReal_ne_zero.mpr hGpos.ne'
  have hft_eval_zero : ∀ g : G, ∫ χ, k χ * (χ g : ℂ) ∂μ_hat = 0 := fun g ↦ by
    change fourierTransform μ_hat k (eval G g) = 0
    rw [hft_k (eval G g)]
    refine hGzero (α₀⁻¹ * eval G g) ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, mul_inv_cancel_left, not_not]
    exact ⟨g, rfl⟩
  have hft_orth : ∀ f : G → ℂ, Continuous f → HasCompactSupport f →
      ∫ χ, fourierTransform μ f χ * k χ ∂μ_hat = 0 := fun f hfc hfs ↦ by
    have hcomm : ∫ χ, fourierTransform μ f χ * k χ ∂μ_hat =
        ∫ χ, k χ * fourierTransform μ f χ ∂μ_hat :=
      integral_congr_ae (.of_forall fun χ ↦ mul_comm _ _)
    rw [hcomm, integral_fourierTransform_mul_eq_integral_mul_fourierTransform
      (hfc.integrable_of_hasCompactSupport hfs) hk_int]
    simp [hft_eval_zero]
  have hk_zero : k =ᵐ[μ_hat] 0 := by
    refine ae_eq_zero_of_forall_integral_mul_eq_zero_of_regular hk_int fun ψ hψc hψs ↦ ?_
    have hψ0 : Tendsto ψ (cocompact (PontryaginDual G)) (𝓝 0) :=
      tendsto_nhds_of_eventually_eq <|
        Filter.mem_of_superset (Filter.mem_cocompact.mpr ⟨tsupport ψ, hψs, Subset.rfl⟩)
          fun χ hχ ↦ image_eq_zero_of_notMem_tsupport hχ
    let Ψ : C₀(PontryaginDual G, ℂ) := ⟨⟨ψ, hψc⟩, hψ0⟩
    refine eq_zero_of_norm_le_mul_pos (I := ∫ χ, ‖k χ‖ ∂μ_hat)
      (integral_nonneg fun _ ↦ norm_nonneg _) fun ε hε ↦ ?_
    obtain ⟨F, hFball, f, hfc, hfs, hFf⟩ :=
      Metric.dense_iff.mp (dense_fourierTransformC0_compactSupport μ) Ψ ε hε
    have hdist : ∀ χ, ‖ψ χ - fourierTransform μ f χ‖ ≤ ε := fun χ ↦ by
      have h1 := BoundedContinuousFunction.norm_coe_le_norm (Ψ - F).toBCF χ
      rw [ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← dist_eq_norm, dist_comm] at h1
      have h2 : (Ψ - F).toBCF χ = ψ χ - fourierTransform μ f χ := by
        change ψ χ - F χ = ψ χ - fourierTransform μ f χ; rw [hFf χ]
      rw [h2] at h1
      exact h1.trans (Metric.mem_ball.mp hFball).le
    obtain ⟨C, -, hC⟩ := exists_bound_of_hasCompactSupport hψc hψs
    have hψk_int : Integrable (fun χ ↦ ψ χ * k χ) μ_hat :=
      (hk_int.norm.const_mul C).mono' (hψc.aestronglyMeasurable.mul hk_int.aestronglyMeasurable)
        (.of_forall fun χ ↦ by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC χ) (norm_nonneg _))
    have hfk_int : Integrable (fun χ ↦ fourierTransform μ f χ * k χ) μ_hat :=
      (hk_int.norm.const_mul (∫ x, ‖f x‖ ∂μ)).mono'
        ((continuous_fourierTransform
          (hfc.integrable_of_hasCompactSupport (μ := μ) hfs)).aestronglyMeasurable.mul
          hk_int.aestronglyMeasurable)
        (.of_forall fun χ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_fourierTransform_le μ f χ) (norm_nonneg _))
    have hsub : ∫ χ, ψ χ * k χ ∂μ_hat = ∫ χ, (ψ χ - fourierTransform μ f χ) * k χ ∂μ_hat := by
      rw [← sub_zero (∫ χ, ψ χ * k χ ∂μ_hat), ← hft_orth f hfc hfs,
        ← integral_sub hψk_int hfk_int]
      exact integral_congr_ae (.of_forall fun χ ↦ by dsimp only; ring)
    rw [hsub]
    calc ‖∫ χ, (ψ χ - fourierTransform μ f χ) * k χ ∂μ_hat‖
        ≤ ∫ χ, ε * ‖k χ‖ ∂μ_hat :=
          norm_integral_le_of_norm_le (hk_int.norm.const_mul ε) (.of_forall fun χ ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hdist χ) (norm_nonneg _))
      _ = ε * ∫ χ, ‖k χ‖ ∂μ_hat := integral_const_mul ε _
  exact hft_α₀_ne (by rw [fourierTransform_congr_ae hk_zero α₀, fourierTransform_zero])

end Surjectivity

/-! ### Section 5: Canonical double-dual isomorphism and compact–discrete duality -/

section DualityIsomorphism

/-- **Pontryagin Duality Theorem**: for every Hausdorff locally compact abelian group `G`, the
canonical evaluation map `g ↦ (χ ↦ χ g)` is a topological group isomorphism
`G ≃ₜ* PontryaginDual (PontryaginDual G)`. -/
@[expose]
def bidualEquiv (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] :
    G ≃ₜ* PontryaginDual (PontryaginDual G) :=
  let e := Equiv.ofBijective (eval G) ⟨eval_injective G, eval_surjective G⟩
  { toFun := eval G
    invFun := e.symm
    left_inv := e.left_inv
    right_inv := e.right_inv
    map_mul' := _root_.map_mul (eval G)
    continuous_toFun := map_continuous (eval G)
    continuous_invFun := by
      rw [(isInducing_eval G).continuous_iff]
      have hcomp : (eval G ∘ e.symm) = id := funext e.right_inv
      rw [hcomp]
      exact continuous_id }

/-- The underlying continuous homomorphism of `PontryaginDual.bidualEquiv G` is
`PontryaginDual.eval G`. -/
theorem bidualEquiv_toContinuousMonoidHom (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (bidualEquiv G : G →ₜ* PontryaginDual (PontryaginDual G)) = eval G := by
  rfl

section DualityIsomorphismAPI

variable {G H : Type*}
  [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]

/-- Evaluation of `PontryaginDual.bidualEquiv G` at `g : G` equals `PontryaginDual.eval G g`. -/
@[simp, grind =]
theorem bidualEquiv_apply (g : G) : bidualEquiv G g = eval G g := by
  rfl

/-- Double evaluation formula `(PontryaginDual.bidualEquiv G g) χ = χ g`. -/
@[grind =]
theorem bidualEquiv_apply_apply (g : G) (χ : PontryaginDual G) : bidualEquiv G g χ = χ g := by
  rfl

/-- Left inverse cancellation
`(PontryaginDual.bidualEquiv G).symm (PontryaginDual.eval G g) = g`. -/
@[simp]
theorem bidualEquiv_symm_eval (g : G) : (bidualEquiv G).symm (eval G g) = g :=
  (bidualEquiv G).symm_apply_apply g

/-- Right inverse cancellation
`PontryaginDual.eval G ((PontryaginDual.bidualEquiv G).symm α) = α`. -/
@[simp]
theorem eval_bidualEquiv_symm (α : PontryaginDual (PontryaginDual G)) :
    eval G ((bidualEquiv G).symm α) = α :=
  (bidualEquiv G).apply_symm_apply α

/-- **Naturality of `PontryaginDual.bidualEquiv`**: for every continuous homomorphism `φ : G →ₜ* H`
between Hausdorff locally compact abelian groups, the double dual map
`PontryaginDual.map (PontryaginDual.map φ)` intertwines `bidualEquiv G` and `bidualEquiv H`. -/
theorem bidualEquiv_naturality (φ : G →ₜ* H) (g : G) :
    PontryaginDual.map (PontryaginDual.map φ) (bidualEquiv G g) = bidualEquiv H (φ g) :=
  PontryaginDual.ext fun _ ↦ rfl

/-- **Isomorphism naturality of `PontryaginDual.bidualEquiv`**: for every continuous multiplicative
isomorphism `e : G ≃ₜ* H` between Hausdorff locally compact abelian groups,
`(bidualEquiv G).trans (mapEquiv (mapEquiv e)) = e.trans (bidualEquiv H)`. -/
theorem bidualEquiv_mapEquiv (e : G ≃ₜ* H) :
    (bidualEquiv G).trans (PontryaginDual.mapEquiv (PontryaginDual.mapEquiv e)) =
      e.trans (bidualEquiv H) :=
  ContinuousMulEquiv.ext fun _ ↦ PontryaginDual.ext fun _ ↦ rfl

end DualityIsomorphismAPI

/-- **Compact–discrete duality**: a Hausdorff locally compact abelian group `G` is compact if and
only if its Pontryagin dual `PontryaginDual G` is discrete. -/
theorem compactSpace_iff_discreteTopology (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    CompactSpace G ↔ DiscreteTopology (PontryaginDual G) :=
  compactSpace_iff_discreteTopology_of_continuousMulEquiv_doubleDual (bidualEquiv G)

/-- **Discrete–compact duality**: a Hausdorff locally compact abelian group `G` is discrete if and
only if its Pontryagin dual `PontryaginDual G` is compact. -/
theorem discreteTopology_iff_compactSpace (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    DiscreteTopology G ↔ CompactSpace (PontryaginDual G) :=
  discreteTopology_iff_compactSpace_of_continuousMulEquiv_doubleDual (bidualEquiv G)

end DualityIsomorphism

end PontryaginDual

/-! ### Section 6: $C_0(G, \mathbb{C})$ Fourier inversion corollary -/

namespace MeasureTheory

section C0FourierInversion

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace (PontryaginDual G)]
  [BorelSpace (PontryaginDual G)]

/-- **Riemann–Lebesgue lemma along `PontryaginDual.eval G`**: for an integrable function `k` on
`PontryaginDual G` with respect to a regular Haar measure `ν`, the dual Fourier transform evaluated
along `PontryaginDual.eval G` vanishes at infinity on `G`. -/
theorem Integrable.tendsto_cocompact_fourierTransform_eval {ν : Measure (PontryaginDual G)}
    [ν.IsHaarMeasure] [ν.Regular] {k : PontryaginDual G → ℂ} (hk : Integrable k ν) :
    Tendsto (fun x : G ↦ fourierTransform ν k (PontryaginDual.eval G x)) (cocompact G) (𝓝 0) :=
  hk.tendsto_cocompact_fourierTransform.comp
    (PontryaginDual.bidualEquiv G).toHomeomorph.map_cocompact.le

/-- **Riemann–Lebesgue lemma along `x ↦ PontryaginDual.eval G x⁻¹`**: for an integrable function
`k` on `PontryaginDual G` with respect to a regular Haar measure `ν`, the inverse dual Fourier
transform vanishes at infinity on `G`. -/
theorem Integrable.tendsto_cocompact_fourierTransform_eval_inv {ν : Measure (PontryaginDual G)}
    [ν.IsHaarMeasure] [ν.Regular] {k : PontryaginDual G → ℂ} (hk : Integrable k ν) :
    Tendsto (fun x : G ↦ fourierTransform ν k (PontryaginDual.eval G x⁻¹)) (cocompact G) (𝓝 0) :=
  hk.tendsto_cocompact_fourierTransform_eval.comp (Homeomorph.inv G).map_cocompact.le

end C0FourierInversion

section FourierInversionC0

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- The inverse Fourier transform of `f : G → ℂ` with
`fourierTransform μ f ∈ L¹(plancherelMeasure μ)`, bundled as an element of `C₀(G, ℂ)`. -/
@[expose]
def Integrable.fourierInversionC0 {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular] {f : G → ℂ}
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ)) : C₀(G, ℂ) where
  toFun x :=
    fourierTransform (plancherelMeasure μ) (fourierTransform μ f) (PontryaginDual.eval G x⁻¹)
  continuous_toFun :=
    (continuous_fourierTransform hf_hat).comp
      ((map_continuous (PontryaginDual.eval G)).comp continuous_inv)
  zero_at_infty' := Integrable.tendsto_cocompact_fourierTransform_eval_inv hf_hat

/-- Evaluation formula for `Integrable.fourierInversionC0`. -/
@[simp, grind =]
theorem Integrable.fourierInversionC0_apply {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ)) (x : G) :
    hf_hat.fourierInversionC0 x =
      fourierTransform (plancherelMeasure μ)
        (fourierTransform μ f) (PontryaginDual.eval G x⁻¹) := by
  rfl

/-- **$C_0$ Fourier inversion theorem (a.e. form)**: every `f ∈ L¹(G, μ)` whose Fourier transform is
integrable with respect to `plancherelMeasure μ` agrees `μ`-almost everywhere with the `C₀(G, ℂ)`
function `hf_hat.fourierInversionC0`. -/
theorem Integrable.fourierInversionC0_ae_eq {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ)
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ)) :
    f =ᵐ[μ] hf_hat.fourierInversionC0 :=
  hf.fourierInversion_ae hf_hat

/-- **$C_0$ Fourier inversion theorem (continuous form)**: every continuous `f ∈ L¹(G, μ)` whose
Fourier transform is integrable with respect to `plancherelMeasure μ` agrees everywhere with
`hf_hat.fourierInversionC0` (and in particular vanishes at infinity on `G`). -/
theorem Integrable.fourierInversionC0_eq_of_continuous {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf : Integrable f μ)
    (hf_hat : Integrable (fourierTransform μ f) (plancherelMeasure μ))
    (hfc : Continuous f) (x : G) :
    f x = hf_hat.fourierInversionC0 x :=
  hf.fourierInversion_of_continuous hf_hat hfc x

end FourierInversionC0

end MeasureTheory

/-! ### Section 7: Concrete non-vacuity witnesses -/

namespace PontryaginDual

section Witnesses

/-- Nontriviality witness: `PontryaginDual.bidualEquiv Circle` distinguishes `-1` and `1`. -/
theorem bidualEquiv_circle_nontrivial :
    bidualEquiv Circle (-1) ≠ bidualEquiv Circle 1 := by
  simpa using eval_circle_nontrivial

/-- Concrete compact–discrete witness: `PontryaginDual Circle` carries the discrete topology. -/
theorem discreteTopology_pontryaginDual_circle : DiscreteTopology (PontryaginDual Circle) :=
  (compactSpace_iff_discreteTopology Circle).mp inferInstance

/-- Concrete discrete–compact witness: `PontryaginDual (Multiplicative ℤ)` is compact. -/
theorem compactSpace_pontryaginDual_multiplicativeInt :
    CompactSpace (PontryaginDual (Multiplicative ℤ)) :=
  (discreteTopology_iff_compactSpace (Multiplicative ℤ)).mp inferInstance

/-- Concrete noncompact witness for the converse direction of compact–discrete duality:
`PontryaginDual (Multiplicative ℝ)` is not discrete because `Multiplicative ℝ` is not compact. -/
theorem not_discreteTopology_pontryaginDual_multiplicativeReal :
    ¬ DiscreteTopology (PontryaginDual (Multiplicative ℝ)) := by
  intro hdisc
  have hcomp : CompactSpace (Multiplicative ℝ) :=
    (compactSpace_iff_discreteTopology (Multiplicative ℝ)).mpr hdisc
  have _ : CompactSpace ℝ := hcomp
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) inferInstance

/-- Concrete nondiscrete witness for the converse direction of discrete–compact duality:
`PontryaginDual (Multiplicative ℝ)` is not compact because `Multiplicative ℝ` is not discrete. -/
theorem not_compactSpace_pontryaginDual_multiplicativeReal :
    ¬ CompactSpace (PontryaginDual (Multiplicative ℝ)) := by
  intro hcomp
  have hdisc : DiscreteTopology (Multiplicative ℝ) :=
    (discreteTopology_iff_compactSpace (Multiplicative ℝ)).mpr hcomp
  have _ : DiscreteTopology ℝ := hdisc
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (Set.mem_singleton 0)
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have h0 : ε / 2 = 0 := Set.mem_singleton_iff.mp (hball hmem)
  linarith

end Witnesses

end PontryaginDual
