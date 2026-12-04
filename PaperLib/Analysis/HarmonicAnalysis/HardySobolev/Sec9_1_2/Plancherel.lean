/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.DualGroup
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.DualSplitting
public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_1_2.ModulatedGroup
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Unitary Plancherel Transform and Intrinsic Weak Dual Derivatives on Modulated LCA Groups

This module constructs the unitary Plancherel isomorphism on an $\mathbb{R}_{>0}$-modulated
second-countable Hausdorff locally compact abelian group `G` and develops the intrinsic
distributional and classical differentiation theory along `ModulatedGroup.dualOneParam`:

1. **$L^1$ Pontryagin Fourier transform (`MeasureTheory.l1FourierTransform`)**:
   $\widehat{f}(\chi) = \int_G \overline{\chi(g)} f(g)\,d\mu(g)$, with $L^1$-bound, a.e.-congruence,
   and linearity.
2. **Unitary Plancherel isomorphism (`MeasureTheory.ModulatedGroup.plancherelₗᵢ`)**:
   `Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (M.plancherelMeasure μ τ)` built via `M.realSplit τ`, fiber-mass
   rescaling, compact-abelian Peter–Weyl expansion on `M.kernel`, fiberwise 1D $L^2$ Fourier
   transform on `ℝ`, dual rescaling, and `M.dualRealSplit τ`. It agrees a.e. with
   `l1FourierTransform μ` on `L¹ ∩ L²` and is a.e.-independent of the section `τ`.
3. **Intrinsic weak $k$-th derivatives (`MeasureTheory.ModulatedGroup.HasWeakDualDeriv`)**:
   defined section- and Fourier-independently by testing against `M.dualTestFunction χ₀ φ`; proved
   unique, linear, additive in order, and linked via Plancherel to multiplication by
   `(-(2π i) * log |·|_G)^k` with exact $L^2$-norm `(2π)^k * ‖(log |·|_G)^k * f‖`.
4. **Classical pointwise differentiation of `l1FourierTransform`** along `M.dualOneParam` under
   logarithmic moment integrability.

## Main declarations

* `MeasureTheory.l1FourierTransform`, `MeasureTheory.ModulatedGroup.plancherelₗᵢ`,
  `MeasureTheory.ModulatedGroup.coeFn_plancherelₗᵢ_eq_l1FourierTransform`,
  `MeasureTheory.ModulatedGroup.coeFn_plancherelₗᵢ_eq_of_section`
* `MeasureTheory.ModulatedGroup.dualTestFunction`, `MeasureTheory.ModulatedGroup.HasWeakDualDeriv`,
  `MeasureTheory.ModulatedGroup.HasWeakDualDeriv.unique`,
  `MeasureTheory.ModulatedGroup.hasWeakDualDeriv_plancherelₗᵢ_of_ae_eq`,
  `MeasureTheory.ModulatedGroup.norm_eq_of_hasWeakDualDeriv_plancherelₗᵢ`
* `MeasureTheory.ModulatedGroup.hasDerivAt_l1FourierTransform_dualOneParam`,
  `MeasureTheory.ModulatedGroup.dualDeriv_l1FourierTransform`,
  `MeasureTheory.ModulatedGroup.iteratedDualDeriv_l1FourierTransform`
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory SchwartzMap
open scoped NNReal ENNReal FourierTransform InnerProductSpace LineDeriv

namespace MeasureTheory

/-! ### The $L^1$ Pontryagin Fourier Transform -/

section L1Fourier

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [MeasurableSpace G]

/-- The $L^1$ Pontryagin Fourier transform of `f : G → ℂ` with respect to a measure `μ`,
defined at `χ : PontryaginDual G` by `∫ g, star (χ g : ℂ) * f g ∂μ`. -/
def l1FourierTransform (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) : ℂ :=
  ∫ g : G, star (χ g : ℂ) * f g ∂μ

/-- Unfolding lemma for `MeasureTheory.l1FourierTransform`. -/
theorem l1FourierTransform_def (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    l1FourierTransform μ f χ = ∫ g : G, star (χ g : ℂ) * f g ∂μ :=
  (rfl)

/-- The $L^1$ bound `‖l1FourierTransform μ f χ‖ ≤ ∫ g, ‖f g‖ ∂μ`. -/
theorem norm_l1FourierTransform_le (μ : Measure G) (f : G → ℂ) (χ : PontryaginDual G) :
    ‖l1FourierTransform μ f χ‖ ≤ ∫ g : G, ‖f g‖ ∂μ := by
  rw [l1FourierTransform_def]
  exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun g ↦ by
    dsimp only; rw [norm_mul, norm_star, Circle.norm_coe, one_mul]))

/-- Functions agreeing `μ`-almost everywhere have identical $L^1$ Pontryagin Fourier transforms. -/
theorem l1FourierTransform_congr_ae {μ : Measure G} {f₁ f₂ : G → ℂ} (h : f₁ =ᵐ[μ] f₂) :
    l1FourierTransform μ f₁ = l1FourierTransform μ f₂ :=
  funext fun χ ↦ integral_congr_ae (h.mono fun g hg ↦ by dsimp only; rw [hg])

/-- Multiplying an integrable function by `star (χ g : ℂ)` preserves integrability. -/
theorem integrable_star_char_mul [BorelSpace G] {μ : Measure G} {f : G → ℂ}
    (hf : Integrable f μ) (χ : PontryaginDual G) :
    Integrable (fun g : G ↦ star (χ g : ℂ) * f g) μ :=
  hf.norm.mono'
    (((continuous_star.comp (continuous_subtype_val.comp χ.continuous)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable)
    (ae_of_all _ fun g ↦ by rw [norm_mul, norm_star, Circle.norm_coe, one_mul])

/-- Additivity of `l1FourierTransform` on integrable functions. -/
theorem l1FourierTransform_add [BorelSpace G] {μ : Measure G} {f₁ f₂ : G → ℂ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (χ : PontryaginDual G) :
    l1FourierTransform μ (f₁ + f₂) χ =
      l1FourierTransform μ f₁ χ + l1FourierTransform μ f₂ χ := by
  rw [l1FourierTransform_def, l1FourierTransform_def, l1FourierTransform_def,
    ← integral_add (integrable_star_char_mul hf₁ χ) (integrable_star_char_mul hf₂ χ)]
  congr 1; ext g; simp [Pi.add_apply, mul_add]

/-- Scalar homogeneity of `l1FourierTransform`. -/
theorem l1FourierTransform_smul (μ : Measure G) (c : ℂ) (f : G → ℂ) (χ : PontryaginDual G) :
    l1FourierTransform μ (c • f) χ = c * l1FourierTransform μ f χ := by
  rw [l1FourierTransform_def, l1FourierTransform_def, ← integral_const_mul]
  congr 1; ext g; simp only [Pi.smul_apply, smul_eq_mul]; ring

end L1Fourier

/-! ### Private Building Blocks for the Product-Space Plancherel Isometry -/

namespace ModulatedGroup

private abbrev CountProdLp (ι : Type*) [MeasurableSpace ι] :=
  Lp ℂ 2 ((volume : Measure ℝ).prod (Measure.count : Measure ι))

section CountProdHelpers

variable {ι : Type*} [MeasurableSpace ι] [Countable ι]

private lemma ae_prod_count_iff {p : ℝ × ι → Prop} :
    (∀ᵐ z ∂((volume : Measure ℝ).prod (Measure.count : Measure ι)), p z) ↔
      ∀ i : ι, ∀ᵐ x ∂(volume : Measure ℝ), p (x, i) := by
  constructor
  · intro h i
    exact (Measure.ae_count_iff.mp (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h))) i
  · intro h
    choose s hs_sub _ hs_zero using fun i ↦ exists_measurable_superset_of_null (ae_iff.mp (h i))
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ i : ι, s i ×ˢ ({i} : Set ι))
      (fun ⟨x, i⟩ hnot ↦ Set.mem_iUnion.mpr ⟨i, hs_sub i hnot, Set.mem_singleton i⟩)
      (measure_iUnion_null fun i ↦ by rw [Measure.prod_prod, hs_zero i, zero_mul])

/-- The `i`-th fiber slice of `F ∈ L²(ℝ × ι, volume × count)` as an element of `L²(ℝ, volume)`. -/
private def countProdSlice (F : CountProdLp ι) (i : ι) : Lp ℂ 2 (volume : Measure ℝ) :=
  (have hswap : MemLp (fun q : ι × ℝ ↦ (F : ℝ × ι → ℂ) q.swap) 2
      ((Measure.count : Measure ι).prod (volume : Measure ℝ)) :=
    (Lp.memLp F).comp_measurePreserving Measure.measurePreserving_swap
   (Measure.ae_count_iff.mp hswap.ae_memLp_prod_right) i).toLp _

private lemma coeFn_countProdSlice (F : CountProdLp ι) (i : ι) :
    (countProdSlice F i : ℝ → ℂ) =ᵐ[volume] fun x ↦ (F : ℝ × ι → ℂ) (x, i) :=
  MemLp.coeFn_toLp _

private lemma countProdSlice_add (F₁ F₂ : CountProdLp ι) (i : ι) :
    countProdSlice (F₁ + F₂) i = countProdSlice F₁ i + countProdSlice F₂ i := by
  refine Lp.ext ?_
  filter_upwards [coeFn_countProdSlice (F₁ + F₂) i, coeFn_countProdSlice F₁ i,
    coeFn_countProdSlice F₂ i, Lp.coeFn_add (countProdSlice F₁ i) (countProdSlice F₂ i),
    ae_prod_count_iff.mp (Lp.coeFn_add F₁ F₂) i] with x h h1 h2 hsum hf
  rw [h, hsum, Pi.add_apply, h1, h2, hf, Pi.add_apply]

private lemma countProdSlice_smul (c : ℂ) (F : CountProdLp ι) (i : ι) :
    countProdSlice (c • F) i = c • countProdSlice F i := by
  refine Lp.ext ?_
  filter_upwards [coeFn_countProdSlice (c • F) i, coeFn_countProdSlice F i,
    Lp.coeFn_smul c (countProdSlice F i),
    ae_prod_count_iff.mp (Lp.coeFn_smul c F) i] with x h h1 hc hf
  rw [h, hc, Pi.smul_apply, h1, hf, Pi.smul_apply]

private lemma countProdSlice_sub (F₁ F₂ : CountProdLp ι) (i : ι) :
    countProdSlice (F₁ - F₂) i = countProdSlice F₁ i - countProdSlice F₂ i := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ F₂, countProdSlice_add, countProdSlice_smul,
    neg_one_smul, ← sub_eq_add_neg]

private lemma countProdSlice_zero (i : ι) : countProdSlice (0 : CountProdLp ι) i = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_countProdSlice (0 : CountProdLp ι) i,
    ae_prod_count_iff.mp (Lp.coeFn_zero ℂ 2 _) i,
    Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x h1 h2 h3
  rw [h1, h2, h3]; rfl

variable [DiscreteMeasurableSpace ι]

private lemma integral_prod_count_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ι → E}
    (hf : Integrable f ((volume : Measure ℝ).prod (Measure.count : Measure ι))) :
    ∫ p, f p ∂((volume : Measure ℝ).prod (Measure.count : Measure ι)) =
      ∑' i : ι, ∫ x : ℝ, f (x, i) := by
  have hswap : Integrable (fun q : ι × ℝ ↦ f q.swap)
      ((Measure.count : Measure ι).prod (volume : Measure ℝ)) := hf.swap
  have hleft : Integrable (fun i : ι ↦ ∫ x : ℝ, f (x, i)) (Measure.count : Measure ι) := by
    simpa only [Prod.swap_prod_mk] using hswap.integral_prod_left
  have hswap_eq := (Measure.measurePreserving_swap
    (μ := (Measure.count : Measure ι)) (ν := (volume : Measure ℝ))).integral_comp
    (MeasurableEquiv.prodComm (α := ι) (β := ℝ)).measurableEmbedding f
  have hcount := integral_countable hleft
  simp only [measureReal_def, Measure.count_singleton' (MeasurableSet.singleton _),
    ENNReal.toReal_one, one_smul] at hcount
  rw [← hswap_eq, integral_prod _ hswap]
  simpa only [Prod.swap_prod_mk] using hcount

private lemma tsum_norm_sq_countProdSlice (F : CountProdLp ι) :
    ∑' i : ι, ‖countProdSlice F i‖ ^ 2 = ‖F‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq F,
    integral_prod_count_eq_tsum ((Lp.memLp F).integrable_norm_pow two_ne_zero)]
  refine tsum_congr fun i ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((coeFn_countProdSlice F i).mono fun x hx ↦ by dsimp only; rw [hx])

private lemma summable_norm_sq_countProdSlice (F : CountProdLp ι) :
    Summable fun i : ι ↦ ‖countProdSlice F i‖ ^ 2 := by
  have hleft : Integrable (fun i : ι ↦ ∫ x : ℝ, ‖(F : ℝ × ι → ℂ) (x, i)‖ ^ 2)
      (Measure.count : Measure ι) := by
    simpa only [Function.comp_apply, Prod.swap_prod_mk] using
      ((Lp.memLp F).integrable_norm_pow two_ne_zero).swap.integral_prod_left
  refine (integrable_count_iff.mp hleft).congr fun i ↦ ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _), ← Lp.integral_norm_sq_eq_norm_sq]
  exact integral_congr_ae ((coeFn_countProdSlice F i).mono fun x hx ↦ by dsimp only; rw [hx])

private lemma eq_of_countProdSlice_eq {F₁ F₂ : CountProdLp ι}
    (h : ∀ i : ι, countProdSlice F₁ i = countProdSlice F₂ i) : F₁ = F₂ := by
  have hnorm : ‖F₁ - F₂‖ ^ 2 = 0 := by
    rw [← tsum_norm_sq_countProdSlice (F₁ - F₂)]; simp [countProdSlice_sub, h]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Reassemble a family `g : ι → Lp ℂ 2 volume` with summable squared norms into `CountProdLp ι`. -/
private lemma memLp_of_sliceFamily (g : ι → Lp ℂ 2 (volume : Measure ℝ))
    (hsum : Summable fun i : ι ↦ ‖g i‖ ^ 2) :
    MemLp (fun p : ℝ × ι ↦ (g p.2 : ℝ → ℂ) p.1) 2
      ((volume : Measure ℝ).prod (Measure.count : Measure ι)) := by
  let hfn : ι → ℝ → ℂ := fun i ↦ (Lp.aestronglyMeasurable (g i)).mk (g i)
  have hmeas_swap : Measurable (fun q : ι × ℝ ↦ hfn q.1 q.2) := fun s hs ↦ by
    have hpre : (fun q : ι × ℝ ↦ hfn q.1 q.2) ⁻¹' s = ⋃ i : ι, ({i} : Set ι) ×ˢ (hfn i ⁻¹' s) := by
      ext ⟨i, x⟩; simp
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦ (MeasurableSet.singleton i).prod
      ((Lp.aestronglyMeasurable (g i)).stronglyMeasurable_mk.measurable hs)
  have hae : (fun p : ℝ × ι ↦ hfn p.2 p.1) =ᵐ[
      (volume : Measure ℝ).prod (Measure.count : Measure ι)]
      fun p : ℝ × ι ↦ (g p.2 : ℝ → ℂ) p.1 :=
    ae_prod_count_iff.mpr fun i ↦ (Lp.aestronglyMeasurable (g i)).ae_eq_mk.symm
  have hasm : AEStronglyMeasurable (fun p : ℝ × ι ↦ (g p.2 : ℝ → ℂ) p.1)
      ((volume : Measure ℝ).prod (Measure.count : Measure ι)) :=
    (hmeas_swap.comp measurable_swap).stronglyMeasurable.aestronglyMeasurable.congr hae
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hasm]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  rw [lintegral_prod_symm _ (hasm.eNorm.pow_const 2), lintegral_count]
  have hterm : ∀ i : ι,
      ∫⁻ x : ℝ, ‖(g i : ℝ → ℂ) x‖ₑ ^ (2 : ℝ) ∂(volume : Measure ℝ) = ENNReal.ofReal (‖g i‖ ^ 2) :=
    fun i ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq (g i), ofReal_integral_eq_lintegral_ofReal
        ((Lp.memLp (g i)).integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  exact ENNReal.ofReal_lt_top

private lemma countProdSlice_of_sliceFamily (g : ι → Lp ℂ 2 (volume : Measure ℝ))
    (hsum : Summable fun i : ι ↦ ‖g i‖ ^ 2) (i : ι) :
    countProdSlice
      ((memLp_of_sliceFamily g hsum).toLp (fun p : ℝ × ι ↦ (g p.2 : ℝ → ℂ) p.1)) i = g i :=
  Lp.ext ((coeFn_countProdSlice _ i).trans
    (ae_prod_count_iff.mp (memLp_of_sliceFamily g hsum).coeFn_toLp i))

/-- Fiberwise 1D Fourier transform on `L²(ℝ × ι, volume × count)`. -/
private def fiberFourierₗᵢ : CountProdLp ι ≃ₗᵢ[ℂ] CountProdLp ι :=
  let hf : ∀ F : CountProdLp ι,
      Summable fun i ↦ ‖Lp.fourierTransformₗᵢ ℝ ℂ (countProdSlice F i)‖ ^ 2 := fun F ↦ by
    simpa only [LinearIsometryEquiv.norm_map] using summable_norm_sq_countProdSlice F
  let hb : ∀ F : CountProdLp ι,
      Summable fun i ↦ ‖(Lp.fourierTransformₗᵢ ℝ ℂ).symm (countProdSlice F i)‖ ^ 2 := fun F ↦ by
    simpa only [LinearIsometryEquiv.norm_map] using summable_norm_sq_countProdSlice F
  let fwd : CountProdLp ι → CountProdLp ι := fun F ↦
    (memLp_of_sliceFamily (fun i ↦ Lp.fourierTransformₗᵢ ℝ ℂ (countProdSlice F i)) (hf F)).toLp _
  let bwd : CountProdLp ι → CountProdLp ι := fun F ↦
    (memLp_of_sliceFamily
      (fun i ↦ (Lp.fourierTransformₗᵢ ℝ ℂ).symm (countProdSlice F i)) (hb F)).toLp _
  have hfs : ∀ F i, countProdSlice (fwd F) i = Lp.fourierTransformₗᵢ ℝ ℂ (countProdSlice F i) :=
    fun F i ↦ countProdSlice_of_sliceFamily _ (hf F) i
  have hbs : ∀ F i, countProdSlice (bwd F) i =
      (Lp.fourierTransformₗᵢ ℝ ℂ).symm (countProdSlice F i) :=
    fun F i ↦ countProdSlice_of_sliceFamily _ (hb F) i
  { toFun := fwd, invFun := bwd
    map_add' := fun F₁ F₂ ↦ eq_of_countProdSlice_eq fun i ↦ by
      rw [hfs, countProdSlice_add, countProdSlice_add, hfs, hfs, map_add]
    map_smul' := fun c F ↦ eq_of_countProdSlice_eq fun i ↦ by
      rw [RingHom.id_apply, hfs, countProdSlice_smul, countProdSlice_smul, hfs, map_smul]
    left_inv := fun F ↦ eq_of_countProdSlice_eq fun i ↦ by
      rw [hbs, hfs, LinearIsometryEquiv.symm_apply_apply]
    right_inv := fun F ↦ eq_of_countProdSlice_eq fun i ↦ by
      rw [hfs, hbs, LinearIsometryEquiv.apply_symm_apply]
    norm_map' := fun F ↦ by
      change ‖fwd F‖ = ‖F‖
      have hsq : ‖fwd F‖ ^ 2 = ‖F‖ ^ 2 := by
        rw [← tsum_norm_sq_countProdSlice (fwd F)]
        simp only [hfs, LinearIsometryEquiv.norm_map]
        exact tsum_norm_sq_countProdSlice F
      nlinarith [norm_nonneg (fwd F), norm_nonneg F] }

private lemma countProdSlice_fiberFourierₗᵢ (F : CountProdLp ι) (i : ι) :
    countProdSlice (fiberFourierₗᵢ F) i = Lp.fourierTransformₗᵢ ℝ ℂ (countProdSlice F i) :=
  countProdSlice_of_sliceFamily (fun j ↦ Lp.fourierTransformₗᵢ ℝ ℂ (countProdSlice F j))
    (by simpa only [LinearIsometryEquiv.norm_map] using summable_norm_sq_countProdSlice F) i

end CountProdHelpers

private abbrev CompactProdLp (K : Type*) [CommGroup K] [TopologicalSpace K] [CompactSpace K]
    [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] :=
  Lp ℂ 2 ((volume : Measure ℝ).prod (TauCeti.haarProb K))

section CompactFiberPeterWeyl

variable {K : Type*} [CommGroup K] [TopologicalSpace K] [CompactSpace K]

private lemma discreteMeasurableSpace_pontryaginDual_of_compact
    [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)] :
    DiscreteMeasurableSpace (PontryaginDual K) :=
  ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩

variable [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]

private lemma summable_norm_sq_hilbertBasis_repr (h : Lp ℂ 2 (TauCeti.haarProb K)) :
    Summable fun ψ : PontryaginDual K ↦ ‖(PontryaginDual.hilbertBasis K).repr h ψ‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
      ((PontryaginDual.hilbertBasis K).repr h).2

private lemma hilbertBasis_repr_toLp {f : K → ℂ} (hf : MemLp f 2 (TauCeti.haarProb K))
    (ψ : PontryaginDual K) :
    (PontryaginDual.hilbertBasis K).repr (hf.toLp f) ψ =
      ∫ k : K, star (ψ k : ℂ) * f k ∂TauCeti.haarProb K := by
  rw [PontryaginDual.hilbertBasis_repr_apply]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun k hk ↦ congrArg (star (ψ k : ℂ) * ·) hk)

variable [SecondCountableTopology K]

/-- For `F ∈ L²(ℝ × K)` and `ψ ∈ K̂`, the `ψ`-th Fourier coefficient fiber lies in `L²(ℝ)`. -/
private lemma memLp_fiberCoeff (F : CompactProdLp K) (ψ : PontryaginDual K) :
    MemLp (fun x : ℝ ↦ ∫ k : K, star (ψ k : ℂ) * (F : ℝ × K → ℂ) (x, k) ∂TauCeti.haarProb K)
      2 (volume : Measure ℝ) := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ ∫ k : K, star (ψ k : ℂ) * (F : ℝ × K → ℂ) (x, k) ∂TauCeti.haarProb K)
      (volume : Measure ℝ) :=
    ((continuous_star.comp (continuous_subtype_val.comp
      (ψ.continuous.comp continuous_snd))).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable F)).integral_prod_right'
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (((Lp.memLp F).integrable_norm_pow two_ne_zero).integral_prod_left).mono'
    (hmeas.norm.pow 2) ?_
  filter_upwards [(Lp.memLp F).ae_memLp_prod_right] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), ← hilbertBasis_repr_toLp hx ψ, ← MemLp.norm_toLp_sq hx,
    ← PontryaginDual.tsum_norm_sq_hilbertBasis_repr (hx.toLp _)]
  exact (summable_norm_sq_hilbertBasis_repr _).le_tsum ψ (fun _ _ ↦ sq_nonneg _)

private def fiberCoeffLp (F : CompactProdLp K) (ψ : PontryaginDual K) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_fiberCoeff F ψ).toLp _

private lemma coeFn_fiberCoeffLp (F : CompactProdLp K) (ψ : PontryaginDual K) :
    (fiberCoeffLp F ψ : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ∫ k : K, star (ψ k : ℂ) * (F : ℝ × K → ℂ) (x, k) ∂TauCeti.haarProb K :=
  MemLp.coeFn_toLp _

/-- Parseval's identity integrated over `ℝ`: fiber coefficient squared norms sum to `‖F‖ ^ 2`. -/
private lemma hasSum_norm_sq_fiberCoeffLp (F : CompactProdLp K) :
    HasSum (fun ψ : PontryaginDual K ↦ ‖fiberCoeffLp F ψ‖ ^ 2) (‖F‖ ^ 2) := by
  have : Countable (PontryaginDual K) := PontryaginDual.countable_of_secondCountable
  have hterm : ∀ ψ : PontryaginDual K, ENNReal.ofReal (‖fiberCoeffLp F ψ‖ ^ 2) =
      ∫⁻ x : ℝ, ENNReal.ofReal
        (‖∫ k : K, star (ψ k : ℂ) * (F : ℝ × K → ℂ) (x, k) ∂TauCeti.haarProb K‖ ^ 2)
        ∂(volume : Measure ℝ) := fun ψ ↦ by
    rw [fiberCoeffLp, MemLp.norm_toLp_sq (memLp_fiberCoeff F ψ)]
    exact ofReal_integral_eq_lintegral_ofReal
      ((memLp_fiberCoeff F ψ).integrable_norm_pow two_ne_zero) (ae_of_all _ fun _ ↦ sq_nonneg _)
  have htsum_enn :
      ∑' ψ : PontryaginDual K, ENNReal.ofReal (‖fiberCoeffLp F ψ‖ ^ 2) =
        ENNReal.ofReal (‖F‖ ^ 2) := by
    simp_rw [hterm]
    have hmeas_sq : ∀ ψ : PontryaginDual K, AEMeasurable
        (fun x : ℝ ↦ ENNReal.ofReal
          (‖∫ k : K, star (ψ k : ℂ) * (F : ℝ × K → ℂ) (x, k) ∂TauCeti.haarProb K‖ ^ 2))
        (volume : Measure ℝ) := fun ψ ↦
      ((memLp_fiberCoeff F ψ).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal
    rw [← lintegral_tsum hmeas_sq]
    have hparseval : ∀ᵐ x ∂(volume : Measure ℝ),
        (∑' ψ : PontryaginDual K, ENNReal.ofReal
          (‖∫ k : K, star (ψ k : ℂ) * (F : ℝ × K → ℂ) (x, k) ∂TauCeti.haarProb K‖ ^ 2)) =
          ENNReal.ofReal (∫ k : K, ‖(F : ℝ × K → ℂ) (x, k)‖ ^ 2 ∂TauCeti.haarProb K) := by
      filter_upwards [(Lp.memLp F).ae_memLp_prod_right] with x hx
      simp_rw [← hilbertBasis_repr_toLp hx]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
          (summable_norm_sq_hilbertBasis_repr _),
        PontryaginDual.tsum_norm_sq_hilbertBasis_repr, MemLp.norm_toLp_sq hx]
    rw [lintegral_congr_ae hparseval,
      ← ofReal_integral_eq_lintegral_ofReal
        (((Lp.memLp F).integrable_norm_pow two_ne_zero).integral_prod_left)
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _),
      ← integral_prod _ ((Lp.memLp F).integrable_norm_pow two_ne_zero),
      Lp.integral_norm_sq_eq_norm_sq F]
  have hsum : Summable fun ψ : PontryaginDual K ↦ ‖fiberCoeffLp F ψ‖ ^ 2 :=
    (ENNReal.summable_toReal (htsum_enn.symm ▸ ENNReal.ofReal_ne_top)).congr
      fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  have htsum : ∑' ψ : PontryaginDual K, ‖fiberCoeffLp F ψ‖ ^ 2 = ‖F‖ ^ 2 := by
    simpa only [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum,
      ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _)] using congrArg ENNReal.toReal htsum_enn
  exact htsum ▸ hsum.hasSum

variable [MeasurableSpace (PontryaginDual K)] [BorelSpace (PontryaginDual K)]

/-- Compact-fiber Peter–Weyl linear isometry `L²(ℝ × K) →ₗᵢ L²(ℝ × K̂)`. -/
private def compactFiberPeterWeylIsometry : CompactProdLp K →ₗᵢ[ℂ] CountProdLp (PontryaginDual K) :=
  have : Countable (PontryaginDual K) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual K) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  let toFun : CompactProdLp K → CountProdLp (PontryaginDual K) := fun F ↦
    (memLp_of_sliceFamily (fiberCoeffLp F) (hasSum_norm_sq_fiberCoeffLp F).summable).toLp _
  have hslice : ∀ F ψ, countProdSlice (toFun F) ψ = fiberCoeffLp F ψ := fun F ψ ↦
    countProdSlice_of_sliceFamily (fiberCoeffLp F) (hasSum_norm_sq_fiberCoeffLp F).summable ψ
  { toFun := toFun
    map_add' := fun F₁ F₂ ↦ eq_of_countProdSlice_eq fun ψ ↦ by
      rw [hslice, countProdSlice_add, hslice, hslice]
      refine Lp.ext ?_
      filter_upwards [coeFn_fiberCoeffLp (F₁ + F₂) ψ, coeFn_fiberCoeffLp F₁ ψ,
        coeFn_fiberCoeffLp F₂ ψ, Lp.coeFn_add (fiberCoeffLp F₁ ψ) (fiberCoeffLp F₂ ψ),
        Measure.ae_ae_of_ae_prod (Lp.coeFn_add F₁ F₂), (Lp.memLp F₁).ae_memLp_prod_right,
        (Lp.memLp F₂).ae_memLp_prod_right] with x h h1 h2 hsum hfx hx1 hx2
      rw [h, hsum, Pi.add_apply, h1, h2,
        ← integral_add (integrable_star_char_mul (hx1.integrable one_le_two) ψ)
          (integrable_star_char_mul (hx2.integrable one_le_two) ψ)]
      exact integral_congr_ae (hfx.mono fun k hk ↦
        (congrArg (star (ψ k : ℂ) * ·) hk).trans (mul_add _ _ _))
    map_smul' := fun c F ↦ eq_of_countProdSlice_eq fun ψ ↦ by
      rw [RingHom.id_apply, hslice, countProdSlice_smul, hslice]
      refine Lp.ext ?_
      filter_upwards [coeFn_fiberCoeffLp (c • F) ψ, coeFn_fiberCoeffLp F ψ,
        Lp.coeFn_smul c (fiberCoeffLp F ψ),
        Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c F)] with x h h1 hsm hfx
      rw [h, hsm, Pi.smul_apply, smul_eq_mul, h1, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hfx] with k hk
      rw [hk, Pi.smul_apply, smul_eq_mul]; ring
    norm_map' := fun F ↦ by
      change ‖toFun F‖ = ‖F‖
      have hsq : ‖toFun F‖ ^ 2 = ‖F‖ ^ 2 := by
        rw [← tsum_norm_sq_countProdSlice (toFun F)]
        simp only [hslice]
        exact (hasSum_norm_sq_fiberCoeffLp F).tsum_eq
      nlinarith [norm_nonneg (toFun F), norm_nonneg F] }

private lemma countProdSlice_compactFiberPeterWeylIsometry
    [Countable (PontryaginDual K)] [DiscreteMeasurableSpace (PontryaginDual K)]
    (F : CompactProdLp K) (ψ : PontryaginDual K) :
    countProdSlice (compactFiberPeterWeylIsometry F) ψ = fiberCoeffLp F ψ :=
  countProdSlice_of_sliceFamily (fiberCoeffLp F) (hasSum_norm_sq_fiberCoeffLp F).summable ψ

/-- On a pure tensor `φ(x) * ψ₀(k)`, `compactFiberPeterWeylIsometry` produces the Kronecker delta
supported on the `ψ₀`-fiber with slice `φ`. -/
private lemma countProdSlice_compactFiberPeterWeylIsometry_prodMul
    [Countable (PontryaginDual K)] [DiscreteMeasurableSpace (PontryaginDual K)]
    (φ : Lp ℂ 2 (volume : Measure ℝ)) (ψ₀ ψ : PontryaginDual K) :
    (ψ = ψ₀ →
      countProdSlice (compactFiberPeterWeylIsometry (Lp.prodMul φ (PontryaginDual.charLp ψ₀))) ψ =
        φ) ∧
    (ψ ≠ ψ₀ →
      countProdSlice (compactFiberPeterWeylIsometry (Lp.prodMul φ (PontryaginDual.charLp ψ₀))) ψ =
        0) := by
  classical
  have horth : ∫ k : K, star (ψ k : ℂ) * (ψ₀ k : ℂ) ∂TauCeti.haarProb K =
      if ψ = ψ₀ then 1 else 0 := by
    rw [← orthonormal_iff_ite.mp PontryaginDual.orthonormal_charLp ψ ψ₀, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [PontryaginDual.coeFn_charLp ψ, PontryaginDual.coeFn_charLp ψ₀] with k h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]; rfl
  have hbase :
      (countProdSlice (compactFiberPeterWeylIsometry (Lp.prodMul φ (PontryaginDual.charLp ψ₀))) ψ :
        ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (φ : ℝ → ℂ) x * ∫ k : K, star (ψ k : ℂ) * (ψ₀ k : ℂ) ∂TauCeti.haarProb K := by
    rw [countProdSlice_compactFiberPeterWeylIsometry]
    filter_upwards [coeFn_fiberCoeffLp (Lp.prodMul φ (PontryaginDual.charLp ψ₀)) ψ,
      Measure.ae_ae_of_ae_prod (Lp.coeFn_prodMul φ (PontryaginDual.charLp ψ₀))] with x hx hprod
    rw [hx, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hprod, PontryaginDual.coeFn_charLp ψ₀] with k hk hψ₀
    rw [hk, hψ₀]; ring
  exact ⟨fun h ↦ Lp.ext (hbase.mono fun x hx ↦ by
      dsimp only at hx; rw [hx, horth, ite_eq_left h, mul_one]),
    fun h ↦ Lp.ext (by
      filter_upwards [hbase, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hz
      rw [hx, horth, ite_eq_right h, mul_zero, hz]; rfl)⟩

private lemma compactFiberPeterWeylIsometry_surjective :
    Function.Surjective (compactFiberPeterWeylIsometry (K := K)) := by
  have : Countable (PontryaginDual K) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual K) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  have hcomplete : IsComplete
      (LinearMap.range (compactFiberPeterWeylIsometry (K := K)).toLinearMap :
        Set (CountProdLp (PontryaginDual K))) := by
    simpa only [LinearMap.coe_range, LinearIsometry.coe_toLinearMap] using
      (compactFiberPeterWeylIsometry (K := K)).isometry.isUniformInducing.isComplete_range
  have : CompleteSpace (LinearMap.range (compactFiberPeterWeylIsometry (K := K)).toLinearMap) :=
    hcomplete.completeSpace_coe
  have htop : LinearMap.range (compactFiberPeterWeylIsometry (K := K)).toLinearMap = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
    intro G hG
    rw [Submodule.mem_bot]
    refine eq_of_countProdSlice_eq fun ψ₀ ↦ ?_
    rw [countProdSlice_zero]
    let φ := countProdSlice G ψ₀
    let Tφ := compactFiberPeterWeylIsometry (Lp.prodMul φ (PontryaginDual.charLp ψ₀))
    have hinner0 : inner ℂ Tφ G = 0 := hG Tφ ⟨Lp.prodMul φ (PontryaginDual.charLp ψ₀), rfl⟩
    have hinner_eq : inner ℂ Tφ G = inner ℂ φ φ := by
      classical
      rw [MeasureTheory.L2.inner_def,
        integral_prod_count_eq_tsum (L2.integrable_inner (𝕜 := ℂ) Tφ G)]
      have hterm : ∀ ψ : PontryaginDual K,
          ∫ x : ℝ, inner ℂ ((Tφ : ℝ × PontryaginDual K → ℂ) (x, ψ))
            ((G : ℝ × PontryaginDual K → ℂ) (x, ψ)) =
            if ψ = ψ₀ then inner ℂ φ φ else 0 := fun ψ ↦ by
        have heq : ∫ x : ℝ, inner ℂ ((Tφ : ℝ × PontryaginDual K → ℂ) (x, ψ))
            ((G : ℝ × PontryaginDual K → ℂ) (x, ψ)) =
            inner ℂ (countProdSlice Tφ ψ) (countProdSlice G ψ) := by
          rw [MeasureTheory.L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_countProdSlice Tφ ψ, coeFn_countProdSlice G ψ] with x h1 h2
          rw [h1, h2]
        rw [heq]
        split_ifs with h
        · rw [(countProdSlice_compactFiberPeterWeylIsometry_prodMul φ ψ₀ ψ).1 h, h]
        · rw [(countProdSlice_compactFiberPeterWeylIsometry_prodMul φ ψ₀ ψ).2 h, inner_zero_left]
      simp_rw [hterm]; rw [tsum_ite_eq]
    exact inner_self_eq_zero.mp (hinner_eq.symm.trans hinner0)
  intro G
  change G ∈ LinearMap.range (compactFiberPeterWeylIsometry (K := K)).toLinearMap
  rw [htop]; trivial

/-- Compact-fiber Peter–Weyl unitary equivalence `L²(ℝ × K) ≃ₗᵢ L²(ℝ × K̂)`. -/
private def compactFiberPeterWeylₗᵢ : CompactProdLp K ≃ₗᵢ[ℂ] CountProdLp (PontryaginDual K) :=
  LinearIsometryEquiv.ofSurjective compactFiberPeterWeylIsometry
    compactFiberPeterWeylIsometry_surjective

private lemma countProdSlice_compactFiberPeterWeylₗᵢ
    [Countable (PontryaginDual K)] [DiscreteMeasurableSpace (PontryaginDual K)]
    (F : CompactProdLp K) (ψ : PontryaginDual K) :
    countProdSlice (compactFiberPeterWeylₗᵢ F) ψ = fiberCoeffLp F ψ := by
  have hcoe : compactFiberPeterWeylₗᵢ F = compactFiberPeterWeylIsometry F :=
    congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) F
  rw [hcoe, countProdSlice_compactFiberPeterWeylIsometry]

end CompactFiberPeterWeyl

section PlancherelIsometry

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- Rescaling isometry `L²(c • ν) ≃ₗᵢ L²(ν)` multiplying functions by `√(c.toReal)`. -/
private def smulMeasureL2Isometry {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : Lp ℂ 2 (c • ν) ≃ₗᵢ[ℂ] Lp ℂ 2 ν :=
  have heq : c • ν = ν.withDensity (fun _ ↦ ENNReal.ofReal c.toReal) := by
    rw [withDensity_const, ENNReal.ofReal_toReal hctop]
  (TauCeti.castLpₗᵢ (𝕜 := ℂ) heq).trans
    (TauCeti.weightL2Isometry ℂ ν (fun _ ↦ c.toReal)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_pos hc0 hctop) aemeasurable_const)

private lemma coeFn_smulMeasureL2Isometry {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (f : Lp ℂ 2 (c • ν)) :
    (smulMeasureL2Isometry ν hc0 hctop f : α → ℂ) =ᵐ[ν]
      fun x ↦ (√c.toReal : ℂ) * (f : α → ℂ) x := by
  have heq : c • ν = ν.withDensity (fun _ ↦ ENNReal.ofReal c.toReal) := by
    rw [withDensity_const, ENNReal.ofReal_toReal hctop]
  filter_upwards [TauCeti.coeFn_weightL2Isometry ℂ ν (fun _ ↦ c.toReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_pos hc0 hctop) aemeasurable_const
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) heq f)] with x hx
  change ((TauCeti.weightL2Isometry ℂ ν (fun _ ↦ c.toReal) _ _
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) heq f) : Lp ℂ 2 ν) : α → ℂ) x = _
  rw [hx, TauCeti.coeFn_castLpₗᵢ, Complex.real_smul]

private lemma ae_of_ae_smul {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) {p : α → Prop} (h : ∀ᵐ x ∂(c • ν), p x) : ∀ᵐ x ∂ν, p x := by
  rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero] at h
  exact ae_iff.mpr (h.resolve_left hc0)

private lemma ae_of_ae_eq {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : μ = ν) {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂ν, p x :=
  h ▸ hp

private lemma star_circle_exp_eq (a : ℝ) :
    star (Circle.exp a : ℂ) = Complex.exp (-(a : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring

omit [MeasurableSpace G] [BorelSpace G] in
private lemma secondCountable_kernel (M : ModulatedGroup G) :
    SecondCountableTopology M.kernel :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

omit [SecondCountableTopology G] in
private lemma physProductMeasure_eq_smul (M : ModulatedGroup G) (μ : Measure G) :
    (volume : Measure ℝ).prod (M.fiberHaarMeasure μ) =
      (M.fiberHaarMass μ) • ((volume : Measure ℝ).prod (TauCeti.haarProb M.kernel)) := by
  rw [M.fiberHaarMeasure_def, Measure.prod_smul_right]

omit [BorelSpace G] in
private lemma dualProductMeasure_eq_smul (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] (μ : Measure G) :
    (M.fiberHaarMass μ)⁻¹ •
      ((volume : Measure ℝ).prod (Measure.count : Measure (PontryaginDual M.kernel))) =
      M.dualProductMeasure μ := by
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  rw [M.dualProductMeasure_def, Measure.prod_smul_right]

/-- Pullback isometry `Lp ℂ 2 μ ≃ₗᵢ CompactProdLp M.kernel` rescaling by `√(fiberHaarMass)`. -/
private def realSplitL2Equiv (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    (τ : M.Section) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] CompactProdLp M.kernel :=
  (Lp.compMeasurePreservingₗᵢEquiv ℂ (M.measurePreserving_realSplit_symm μ τ)
    (M.measurePreserving_realSplit μ τ)
    (Filter.Eventually.of_forall fun g ↦ (M.realSplit τ).symm_apply_apply g)).trans
    ((TauCeti.castLpₗᵢ (𝕜 := ℂ) (physProductMeasure_eq_smul M μ)).trans
      (smulMeasureL2Isometry _ (M.fiberHaarMass_ne_zero μ) (M.fiberHaarMass_ne_top μ)))

private lemma coeFn_realSplitL2Equiv (M : ModulatedGroup G) (μ : Measure G) [μ.IsHaarMeasure]
    (τ : M.Section) (f : Lp ℂ 2 μ) :
    (realSplitL2Equiv M μ τ f : ℝ × M.kernel → ℂ) =ᵐ[
      (volume : Measure ℝ).prod (TauCeti.haarProb M.kernel)]
      fun p ↦ (√(M.fiberHaarMass μ).toReal : ℂ) * (f : G → ℂ) ((M.realSplit τ).symm p) := by
  let e1 := Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := 2) ℂ
    (M.measurePreserving_realSplit_symm μ τ) (M.measurePreserving_realSplit μ τ)
    (Filter.Eventually.of_forall fun g ↦ (M.realSplit τ).symm_apply_apply g)
  have hsmul := coeFn_smulMeasureL2Isometry ((volume : Measure ℝ).prod (TauCeti.haarProb M.kernel))
    (M.fiberHaarMass_ne_zero μ) (M.fiberHaarMass_ne_top μ)
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (physProductMeasure_eq_smul M μ) (e1 f))
  have hcomp_ae := ae_of_ae_smul (M.fiberHaarMass_ne_zero μ)
    (ae_of_ae_eq (physProductMeasure_eq_smul M μ)
      (Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (M.measurePreserving_realSplit_symm μ τ)
        (M.measurePreserving_realSplit μ τ)
        (Filter.Eventually.of_forall fun g ↦ (M.realSplit τ).symm_apply_apply g) f))
  filter_upwards [hsmul, hcomp_ae] with p hp1 hp2
  change (smulMeasureL2Isometry ((volume : Measure ℝ).prod (TauCeti.haarProb M.kernel))
    (M.fiberHaarMass_ne_zero μ) (M.fiberHaarMass_ne_top μ)
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (physProductMeasure_eq_smul M μ) (e1 f)) : ℝ × M.kernel → ℂ) p = _
  rw [hp1, TauCeti.coeFn_castLpₗᵢ, hp2, Function.comp_apply]

variable [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- Dual-side pullback isometry `CountProdLp K̂ ≃ₗᵢ Lp ℂ 2 (M.plancherelMeasure μ τ)`. -/
private def dualRealSplitL2Equiv (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) :
    CountProdLp (PontryaginDual M.kernel) ≃ₗᵢ[ℂ] Lp ℂ 2 (M.plancherelMeasure μ τ) :=
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  ((smulMeasureL2Isometry _ (ENNReal.inv_ne_zero.mpr (M.fiberHaarMass_ne_top μ))
      (ENNReal.inv_ne_top.mpr (M.fiberHaarMass_ne_zero μ))).symm.trans
    (TauCeti.castLpₗᵢ (𝕜 := ℂ) (dualProductMeasure_eq_smul M μ))).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ (M.measurePreserving_dualRealSplit μ τ)
      (M.measurePreserving_dualRealSplit_symm μ τ)
      (Filter.Eventually.of_forall fun p ↦ (M.dualRealSplit τ).apply_symm_apply p))

omit [BorelSpace G] in
private lemma coeFn_dualRealSplitL2Equiv_symm (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section)
    (F : Lp ℂ 2 (M.plancherelMeasure μ τ)) :
    ((dualRealSplitL2Equiv M μ τ).symm F : ℝ × PontryaginDual M.kernel → ℂ) =ᵐ[
      (volume : Measure ℝ).prod (Measure.count : Measure (PontryaginDual M.kernel))]
      fun p ↦ ((√(M.fiberHaarMass μ).toReal)⁻¹ : ℂ) *
        (F : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm p) := by
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  have hinv0 := ENNReal.inv_ne_zero.mpr (M.fiberHaarMass_ne_top μ)
  have hinvtop := ENNReal.inv_ne_top.mpr (M.fiberHaarMass_ne_zero μ)
  let e3 := Lp.compMeasurePreservingₗᵢEquiv (E := ℂ) (p := 2) ℂ
    (M.measurePreserving_dualRealSplit μ τ) (M.measurePreserving_dualRealSplit_symm μ τ)
    (Filter.Eventually.of_forall fun p ↦ (M.dualRealSplit τ).apply_symm_apply p)
  have hsmul := coeFn_smulMeasureL2Isometry
    ((volume : Measure ℝ).prod (Measure.count : Measure (PontryaginDual M.kernel))) hinv0 hinvtop
    ((TauCeti.castLpₗᵢ (𝕜 := ℂ) (dualProductMeasure_eq_smul M μ)).symm (e3.symm F))
  have hcomp_ae := ae_of_ae_smul hinv0 (ae_of_ae_eq (dualProductMeasure_eq_smul M μ).symm
    (Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ (M.measurePreserving_dualRealSplit μ τ)
      (M.measurePreserving_dualRealSplit_symm μ τ)
      (Filter.Eventually.of_forall fun p ↦ (M.dualRealSplit τ).apply_symm_apply p) F))
  filter_upwards [hsmul, hcomp_ae] with p hp1 hp2
  change (smulMeasureL2Isometry _ hinv0 hinvtop
    ((TauCeti.castLpₗᵢ (𝕜 := ℂ) (dualProductMeasure_eq_smul M μ)).symm (e3.symm F)) :
    ℝ × PontryaginDual M.kernel → ℂ) p = _
  rw [hp1, TauCeti.castLpₗᵢ_symm, TauCeti.coeFn_castLpₗᵢ, hp2, ENNReal.toReal_inv, Real.sqrt_inv,
    Complex.ofReal_inv, Function.comp_apply]

/-- **The unitary Plancherel linear isometry equivalence**
`Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (M.plancherelMeasure μ τ)` on a modulated locally compact abelian group
`G`, built by composing `realSplit`, fiber-mass rescaling, compact-abelian Peter–Weyl expansion on
`M.kernel`, fiberwise one-dimensional $L^2$ Fourier transform on `ℝ`, dual rescaling, and
`dualRealSplit`. -/
noncomputable def plancherelₗᵢ (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) :
    Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 (M.plancherelMeasure μ τ) :=
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual M.kernel) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  ((realSplitL2Equiv M μ τ).trans compactFiberPeterWeylₗᵢ).trans
    (fiberFourierₗᵢ.trans (dualRealSplitL2Equiv M μ τ))

/-- Plancherel norm identity: `M.plancherelₗᵢ μ τ` preserves the $L^2$ norm. -/
theorem norm_plancherelₗᵢ (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (f : Lp ℂ 2 μ) :
    ‖M.plancherelₗᵢ μ τ f‖ = ‖f‖ :=
  (M.plancherelₗᵢ μ τ).norm_map f

/-- Parseval inner-product identity: `M.plancherelₗᵢ μ τ` preserves the $L^2$ inner product. -/
theorem inner_plancherelₗᵢ (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (f g : Lp ℂ 2 μ) :
    inner ℂ (M.plancherelₗᵢ μ τ f) (M.plancherelₗᵢ μ τ g) = inner ℂ f g :=
  (M.plancherelₗᵢ μ τ).inner_map_map f g

/-- Fiberwise description of `plancherelₗᵢ`. -/
private lemma countProdSlice_dualRealSplitL2Equiv_symm_plancherelₗᵢ (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    [Countable (PontryaginDual M.kernel)] [DiscreteMeasurableSpace (PontryaginDual M.kernel)]
    [SecondCountableTopology M.kernel]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (f : Lp ℂ 2 μ)
    (ψ : PontryaginDual M.kernel) :
    countProdSlice ((dualRealSplitL2Equiv M μ τ).symm (M.plancherelₗᵢ μ τ f)) ψ =
      Lp.fourierTransformₗᵢ ℝ ℂ (fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ) := by
  have hsymm : (dualRealSplitL2Equiv M μ τ).symm (M.plancherelₗᵢ μ τ f) =
      fiberFourierₗᵢ (compactFiberPeterWeylₗᵢ (realSplitL2Equiv M μ τ f)) :=
    (dualRealSplitL2Equiv M μ τ).symm_apply_apply _
  rw [hsymm, countProdSlice_fiberFourierₗᵢ, countProdSlice_compactFiberPeterWeylₗᵢ]

/-- **Agreement of the unitary Plancherel transform with the $L^1$ Fourier integral on `L¹ ∩ L²`.**
If `f ∈ L²(μ)` is also integrable with respect to `μ`, then `M.plancherelₗᵢ μ τ f` agrees almost
everywhere with `l1FourierTransform μ f`. -/
theorem coeFn_plancherelₗᵢ_eq_l1FourierTransform (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section)
    (f : Lp ℂ 2 μ) (hf : Integrable (f : G → ℂ) μ) :
    (M.plancherelₗᵢ μ τ f : PontryaginDual G → ℂ) =ᵐ[M.plancherelMeasure μ τ]
      l1FourierTransform μ (f : G → ℂ) := by
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual M.kernel) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  have hsplit_int_prob : Integrable (fun p : ℝ × M.kernel ↦ (f : G → ℂ) ((M.realSplit τ).symm p))
      ((volume : Measure ℝ).prod (TauCeti.haarProb M.kernel)) := by
    have h1 := ((M.measurePreserving_realSplit_symm μ τ).integrable_comp_emb
      (M.realSplit τ).symm.toMeasurableEquiv.measurableEmbedding).mpr hf
    rw [physProductMeasure_eq_smul] at h1
    exact (integrable_smul_measure (M.fiberHaarMass_ne_zero μ) (M.fiberHaarMass_ne_top μ)).mp h1
  have hslice_ae : ∀ ψ : PontryaginDual M.kernel, ∀ᵐ ξ : ℝ,
      (M.plancherelₗᵢ μ τ f : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ)) =
        l1FourierTransform μ (f : G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ)) := fun ψ ↦ by
    let gψ : ℝ → ℂ := fun x ↦ ∫ k : M.kernel, star (ψ k : ℂ) *
      ((√(M.fiberHaarMass μ).toReal : ℂ) * (f : G → ℂ) ((M.realSplit τ).symm (x, k)))
      ∂TauCeti.haarProb M.kernel
    have hgψ_ae : (fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ : ℝ → ℂ) =ᵐ[volume] gψ := by
      filter_upwards [coeFn_fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ,
        Measure.ae_ae_of_ae_prod (coeFn_realSplitL2Equiv M μ τ f)] with x hx1 hx2
      rw [hx1]
      exact integral_congr_ae (hx2.mono fun k hk ↦ congrArg (star (ψ k : ℂ) * ·) hk)
    have hprod_char_int : Integrable (fun p : ℝ × M.kernel ↦ star (ψ p.2 : ℂ) *
        ((√(M.fiberHaarMass μ).toReal : ℂ) * (f : G → ℂ) ((M.realSplit τ).symm p)))
        ((volume : Measure ℝ).prod (TauCeti.haarProb M.kernel)) := by
      have hmul := hsplit_int_prob.const_mul (√(M.fiberHaarMass μ).toReal : ℂ)
      refine hmul.norm.mono' (((Complex.continuous_conj.comp (continuous_subtype_val.comp
        (ψ.continuous.comp continuous_snd))).aestronglyMeasurable).mul hmul.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ by rw [norm_mul, norm_star, Circle.norm_coe, one_mul])
    have hgψ_mem : MemLp gψ 2 (volume : Measure ℝ) :=
      (Lp.memLp (fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ)).ae_eq hgψ_ae
    have hfour_ae : (Lp.fourierTransformₗᵢ ℝ ℂ
        (fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ) : ℝ → ℂ) =ᵐ[volume] 𝓕 gψ := by
      rw [← Lp.ext (hgψ_mem.coeFn_toLp.trans hgψ_ae.symm)]
      exact hprod_char_int.integral_prod_left.coeFn_fourier_toLp hgψ_mem
    filter_upwards [ae_prod_count_iff.mp (coeFn_dualRealSplitL2Equiv_symm M μ τ
        (M.plancherelₗᵢ μ τ f)) ψ,
      coeFn_countProdSlice ((dualRealSplitL2Equiv M μ τ).symm (M.plancherelₗᵢ μ τ f)) ψ,
      hfour_ae] with ξ hξ1 hξ2 hξ3
    have hF_eq : (M.plancherelₗᵢ μ τ f : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ)) =
        (√(M.fiberHaarMass μ).toReal : ℂ) * 𝓕 gψ ξ := by
      have hval : ((√(M.fiberHaarMass μ).toReal)⁻¹ : ℂ) *
          (M.plancherelₗᵢ μ τ f : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ)) =
          𝓕 gψ ξ := by
        rw [← hξ1, ← hξ2, countProdSlice_dualRealSplitL2Equiv_symm_plancherelₗᵢ, hξ3]
      have := congrArg ((√(M.fiberHaarMass μ).toReal : ℂ) * ·) hval
      rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr (M.fiberHaarMass_toReal_pos μ)).ne',
        Complex.ofReal_one, one_mul] at this
      exact this
    have hprod_exp_int : Integrable (fun p : ℝ × M.kernel ↦
        star (((M.dualRealSplit τ).symm (ξ, ψ) ((M.realSplit τ).symm p) : Circle) : ℂ) *
          (f : G → ℂ) ((M.realSplit τ).symm p))
        ((volume : Measure ℝ).prod (TauCeti.haarProb M.kernel)) :=
      hsplit_int_prob.norm.mono' ((Complex.continuous_conj.comp (continuous_subtype_val.comp
        (((M.dualRealSplit τ).symm (ξ, ψ)).continuous.comp
          (M.realSplit τ).symm.continuous))).aestronglyMeasurable.mul
        hsplit_int_prob.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun _ ↦ by rw [norm_mul, norm_star, Circle.norm_coe, one_mul])
    have hl1_eq : l1FourierTransform μ (f : G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ)) =
        ((M.fiberHaarMass μ).toReal : ℂ) * ∫ x : ℝ, (∫ k : M.kernel,
          star (((M.dualRealSplit τ).symm (ξ, ψ) ((M.realSplit τ).symm (x, k)) : Circle) : ℂ) *
            (f : G → ℂ) ((M.realSplit τ).symm (x, k)) ∂TauCeti.haarProb M.kernel) := by
      have hcomp := (M.measurePreserving_realSplit_symm μ τ).integral_comp
        (M.realSplit τ).symm.toMeasurableEquiv.measurableEmbedding
        (fun g ↦ star (((M.dualRealSplit τ).symm (ξ, ψ) g : Circle) : ℂ) * (f : G → ℂ) g)
      rw [l1FourierTransform_def, ← hcomp, physProductMeasure_eq_smul, integral_smul_measure]
      simpa only [Complex.real_smul] using
        congrArg ((M.fiberHaarMass μ).toReal • ·) (integral_prod _ hprod_exp_int)
    rw [hF_eq, hl1_eq, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [gψ]
    rw [smul_eq_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only
    rw [M.dualRealSplit_symm_apply_realSplit_symm, Circle.coe_mul, star_mul', star_circle_exp_eq]
    have harg : (-(↑(2 * Real.pi * ξ * x) : ℂ) * Complex.I) =
        ↑(-2 * Real.pi * x * ξ) * Complex.I := by
      push_cast; ring
    have hsq : (√(M.fiberHaarMass μ).toReal : ℂ) * (√(M.fiberHaarMass μ).toReal : ℂ) =
        ((M.fiberHaarMass μ).toReal : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (M.fiberHaarMass_toReal_pos μ).le]
    rw [harg, ← hsq]; ring
  have hprod_ae : ∀ᵐ p ∂M.dualProductMeasure μ,
      (M.plancherelₗᵢ μ τ f : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm p) =
        l1FourierTransform μ (f : G → ℂ) ((M.dualRealSplit τ).symm p) :=
    dualProductMeasure_eq_smul M μ ▸ Measure.ae_smul_measure (ae_prod_count_iff.mpr hslice_ae) _
  filter_upwards [(M.measurePreserving_dualRealSplit μ τ).quasiMeasurePreserving.ae_eq_comp
    hprod_ae] with χ hχ
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply] using hχ

/-- **Section independence of `plancherelₗᵢ`.** For any two continuous sections `τ₁, τ₂`, the
unitary Plancherel transforms `M.plancherelₗᵢ μ τ₁ f` and `M.plancherelₗᵢ μ τ₂ f` agree almost
everywhere on `PontryaginDual G`. -/
theorem coeFn_plancherelₗᵢ_eq_of_section (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ₁ τ₂ : M.Section) (f : Lp ℂ 2 μ) :
    (M.plancherelₗᵢ μ τ₁ f : PontryaginDual G → ℂ) =ᵐ[M.plancherelMeasure μ τ₁]
      (M.plancherelₗᵢ μ τ₂ f : PontryaginDual G → ℂ) := by
  have hmeas_eq := M.plancherelMeasure_eq_of_section μ τ₂ τ₁
  let T₁ := (M.plancherelₗᵢ μ τ₁).toContinuousLinearEquiv.toContinuousLinearMap
  let T₂ :=
    ((TauCeti.castLpₗᵢ (𝕜 := ℂ) hmeas_eq).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (M.plancherelₗᵢ μ τ₂).toContinuousLinearEquiv.toContinuousLinearMap
  have hT_eq : T₁ f = T₂ f := congrFun
    (DenseRange.equalizer (Lp.simpleFunc.denseRange (E := ℂ) (p := 2) (μ := μ) ENNReal.ofNat_ne_top)
      T₁.continuous T₂.continuous (funext fun s ↦ by
        have hs_int : Integrable ((s : Lp ℂ 2 μ) : G → ℂ) μ :=
          ((SimpleFunc.memLp_iff_integrable two_ne_zero ENNReal.ofNat_ne_top).mp
            (Lp.simpleFunc.memLp s)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun s)
        refine Lp.ext ?_
        filter_upwards [M.coeFn_plancherelₗᵢ_eq_l1FourierTransform μ τ₁ (s : Lp ℂ 2 μ) hs_int,
          ae_of_ae_eq hmeas_eq
            (M.coeFn_plancherelₗᵢ_eq_l1FourierTransform μ τ₂ (s : Lp ℂ 2 μ) hs_int)] with χ h1 h2
        change (M.plancherelₗᵢ μ τ₁ (s : Lp ℂ 2 μ) : PontryaginDual G → ℂ) χ =
          (TauCeti.castLpₗᵢ (𝕜 := ℂ) hmeas_eq (M.plancherelₗᵢ μ τ₂ (s : Lp ℂ 2 μ)) :
            PontryaginDual G → ℂ) χ
        rw [TauCeti.coeFn_castLpₗᵢ, h1, h2])) f
  filter_upwards [Lp.ext_iff.mp hT_eq] with χ hχ
  simpa only [T₁, T₂, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    TauCeti.coeFn_castLpₗᵢ] using hχ

end PlancherelIsometry

/-! ### Intrinsic Weak $k$-th Derivative Along `dualOneParam` -/

section WeakDualDeriv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G]

/-- Intrinsic Schwartz test function on `PontryaginDual G` supported on the connected component
of `χ₀`, sending `χ₀ * M.dualOneParam (Multiplicative.ofAdd t)` to `φ t` and `0` elsewhere. -/
noncomputable def dualTestFunction (M : ModulatedGroup G)
    (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ) (χ : PontryaginDual G) : ℂ := by
  classical
  exact if h : ∃ t : ℝ, χ = χ₀ * M.dualOneParam (Multiplicative.ofAdd t) then φ h.choose else 0

/-- Unfolding lemma for `ModulatedGroup.dualTestFunction`. -/
theorem dualTestFunction_def (M : ModulatedGroup G)
    (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ) (χ : PontryaginDual G) :
    M.dualTestFunction χ₀ φ χ = by
      classical
      exact if h : ∃ t : ℝ, χ = χ₀ * M.dualOneParam (Multiplicative.ofAdd t) then
        φ h.choose
      else 0 :=
  (rfl)

/-- Evaluation of `M.dualTestFunction χ₀ φ` along the canonical orbit of `χ₀`. -/
@[simp]
theorem dualTestFunction_mul_dualOneParam (M : ModulatedGroup G)
    (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ) (t : ℝ) :
    M.dualTestFunction χ₀ φ (χ₀ * M.dualOneParam (Multiplicative.ofAdd t)) = φ t := by
  classical
  rw [M.dualTestFunction_def]
  have hex : ∃ s : ℝ, χ₀ * M.dualOneParam (Multiplicative.ofAdd t) =
      χ₀ * M.dualOneParam (Multiplicative.ofAdd s) := ⟨t, rfl⟩
  rw [dite_eq_left hex, Multiplicative.ofAdd.injective
    (M.dualOneParam_injective (mul_left_cancel hex.choose_spec).symm)]

/-- Classical directional derivative of `M.dualTestFunction χ₀ φ` along `M.dualOneParam`. -/
theorem dualDeriv_dualTestFunction (M : ModulatedGroup G)
    (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ) (χ : PontryaginDual G) :
    M.dualDeriv (M.dualTestFunction χ₀ φ) χ =
      M.dualTestFunction χ₀ (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ) φ) χ := by
  classical
  rw [M.dualDeriv_def]
  by_cases h : ∃ t : ℝ, χ = χ₀ * M.dualOneParam (Multiplicative.ofAdd t)
  · obtain ⟨t₀, rfl⟩ := h
    rw [M.dualTestFunction_mul_dualOneParam]
    have hfun : (fun s : ℝ ↦ M.dualTestFunction χ₀ φ
        (χ₀ * M.dualOneParam (Multiplicative.ofAdd t₀) *
          M.dualOneParam (Multiplicative.ofAdd s))) = fun s : ℝ ↦ φ (s + t₀) := by
      ext s
      rw [mul_assoc, ← map_mul, ← ofAdd_add, add_comm t₀ s, M.dualTestFunction_mul_dualOneParam]
    rw [hfun, deriv_comp_add_const (φ : ℝ → ℂ) t₀ 0, zero_add]
    change deriv (φ : ℝ → ℂ) t₀ = (∂_{(1 : ℝ)} φ) t₀
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  · rw [M.dualTestFunction_def, dite_eq_right h]
    have hzero : (fun s : ℝ ↦ M.dualTestFunction χ₀ φ
        (χ * M.dualOneParam (Multiplicative.ofAdd s))) = fun _ ↦ 0 := by
      ext s
      rw [M.dualTestFunction_def]
      refine dite_eq_right fun ⟨r, hr⟩ ↦ h ⟨r - s, ?_⟩
      have := congrArg (· * (M.dualOneParam (Multiplicative.ofAdd s))⁻¹) hr
      simp only [mul_inv_cancel_right] at this
      rw [this, mul_assoc, ← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
    rw [hzero, deriv_const]

/-- In splitting coordinates `(ξ, ψ)`, `M.dualTestFunction χ₀ φ` is supported on the fiber
`ψ = (M.dualRealSplit τ χ₀).2` and equals the translate `ξ ↦ φ (ξ - (M.dualRealSplit τ χ₀).1)`. -/
theorem dualTestFunction_dualRealSplit_symm
    (M : ModulatedGroup G) (τ : M.Section)
    (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ) (ξ : ℝ) (ψ : PontryaginDual M.kernel) :
    M.dualTestFunction χ₀ φ ((M.dualRealSplit τ).symm (ξ, ψ)) = by
      classical
      exact if ψ = (M.dualRealSplit τ χ₀).2 then φ (ξ - (M.dualRealSplit τ χ₀).1) else 0 := by
  classical
  split_ifs with hψ
  · have heq : (M.dualRealSplit τ).symm (ξ, ψ) =
        χ₀ * M.dualOneParam (Multiplicative.ofAdd (ξ - (M.dualRealSplit τ χ₀).1)) := by
      apply (M.dualRealSplit τ).injective
      rw [Homeomorph.apply_symm_apply, M.dualRealSplit_mul_dualOneParam]
      exact Prod.ext (by ring) hψ
    rw [heq, M.dualTestFunction_mul_dualOneParam]
  · rw [M.dualTestFunction_def]
    refine dite_eq_right fun ⟨t, ht⟩ ↦ hψ ?_
    simpa only [Homeomorph.apply_symm_apply, M.dualRealSplit_mul_dualOneParam] using
      congrArg (fun χ ↦ (M.dualRealSplit τ χ).2) ht

/-- **Intrinsic weak $k$-th derivative along `M.dualOneParam`.** A function `H ∈ L²(ν)` is a weak
$k$-th derivative of `F ∈ L²(ν)` along `M.dualOneParam` if for every base character `χ₀` and every
Schwartz test function `φ : 𝓢(ℝ, ℂ)`,
`∫ H * dualTestFunction χ₀ φ ∂ν = (-1)^k * ∫ F * dualTestFunction χ₀ (∂₁^[k] φ) ∂ν`. -/
def HasWeakDualDeriv (M : ModulatedGroup G) [MeasurableSpace (PontryaginDual G)]
    (ν : Measure (PontryaginDual G)) (k : ℕ) (F H : Lp ℂ 2 ν) : Prop :=
  ∀ (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ),
    ∫ χ, (H : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ φ χ ∂ν =
      (-1 : ℂ) ^ k *
        ∫ χ, (F : PontryaginDual G → ℂ) χ *
          M.dualTestFunction χ₀ ((LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ))^[k] φ) χ ∂ν

/-- Unfolding lemma for `ModulatedGroup.HasWeakDualDeriv`. -/
theorem hasWeakDualDeriv_def (M : ModulatedGroup G) [MeasurableSpace (PontryaginDual G)]
    (ν : Measure (PontryaginDual G)) (k : ℕ) (F H : Lp ℂ 2 ν) :
    M.HasWeakDualDeriv ν k F H ↔
      ∀ (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ),
        ∫ χ, (H : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ φ χ ∂ν =
          (-1 : ℂ) ^ k *
            ∫ χ, (F : PontryaginDual G → ℂ) χ *
              M.dualTestFunction χ₀ ((LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ))^[k] φ) χ ∂ν :=
  Iff.rfl

/-- Every `F ∈ L²(ν)` is its own weak 0-th dual derivative. -/
theorem HasWeakDualDeriv.zero (M : ModulatedGroup G) [MeasurableSpace (PontryaginDual G)]
    {ν : Measure (PontryaginDual G)} (F : Lp ℂ 2 ν) : M.HasWeakDualDeriv ν 0 F F := by
  intro χ₀ φ; simp

/-- Scalar linearity of `HasWeakDualDeriv`. -/
theorem HasWeakDualDeriv.smul {M : ModulatedGroup G} [MeasurableSpace (PontryaginDual G)]
    {ν : Measure (PontryaginDual G)} {k : ℕ} {F H : Lp ℂ 2 ν}
    (h : M.HasWeakDualDeriv ν k F H) (c : ℂ) : M.HasWeakDualDeriv ν k (c • F) (c • H) := by
  intro χ₀ φ
  have hpull : ∀ (U : Lp ℂ 2 ν) (ψ : SchwartzMap ℝ ℂ),
      ∫ χ, ((c • U : Lp ℂ 2 ν) : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ ψ χ ∂ν =
        c * ∫ χ, (U : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ ψ χ ∂ν := fun U ψ ↦ by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c U] with χ hχ
    rw [hχ, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hpull H φ, hpull F _, h χ₀ φ]; ring

/-- Negation of `HasWeakDualDeriv`. -/
theorem HasWeakDualDeriv.neg {M : ModulatedGroup G} [MeasurableSpace (PontryaginDual G)]
    {ν : Measure (PontryaginDual G)} {k : ℕ} {F H : Lp ℂ 2 ν}
    (h : M.HasWeakDualDeriv ν k F H) : M.HasWeakDualDeriv ν k (-F) (-H) := by
  simpa only [neg_one_smul] using h.smul (-1 : ℂ)

/-- Composition of weak dual derivatives: a weak `m`-th derivative of a weak `k`-th derivative is
a weak `(k + m)`-th derivative. -/
theorem HasWeakDualDeriv.trans {M : ModulatedGroup G} [MeasurableSpace (PontryaginDual G)]
    {ν : Measure (PontryaginDual G)} {k m : ℕ} {F H₁ H₂ : Lp ℂ 2 ν}
    (h1 : M.HasWeakDualDeriv ν k F H₁) (h2 : M.HasWeakDualDeriv ν m H₁ H₂) :
    M.HasWeakDualDeriv ν (k + m) F H₂ := by
  intro χ₀ φ
  rw [h2 χ₀ φ, h1 χ₀ ((LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ))^[m] φ), ← mul_assoc,
    ← pow_add, add_comm m k, ← Function.iterate_add_apply]

section PlancherelWeakDeriv

variable [MeasurableSpace G] [SecondCountableTopology G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

/-- `M.dualTestFunction χ₀ φ` is square-integrable against `M.plancherelMeasure μ τ`, so its
product with any `F ∈ L²(M.plancherelMeasure μ τ)` is integrable. -/
private lemma integrable_mul_dualTestFunction (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section)
    (F : Lp ℂ 2 (M.plancherelMeasure μ τ)) (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ) :
    Integrable (fun χ ↦ (F : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ φ χ)
      (M.plancherelMeasure μ τ) := by
  classical
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual M.kernel) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  let ψ₀ := (M.dualRealSplit τ χ₀).2
  let φshift : SchwartzMap ℝ ℂ := φ.compSubConstCLM ℂ (M.dualRealSplit τ χ₀).1
  have hmem_slice : MemLp (fun p : ℝ × PontryaginDual M.kernel ↦
      if p.2 = ψ₀ then φshift p.1 else 0) 2
      ((volume : Measure ℝ).prod (Measure.count : Measure (PontryaginDual M.kernel))) := by
    let g : PontryaginDual M.kernel → Lp ℂ 2 (volume : Measure ℝ) :=
      fun ψ ↦ if ψ = ψ₀ then φshift.toLp 2 else 0
    have hsum : Summable fun ψ : PontryaginDual M.kernel ↦ ‖g ψ‖ ^ 2 :=
      summable_of_ne_finset_zero (s := {ψ₀}) fun ψ hψ ↦ by
        simp [g, Finset.mem_singleton.not.mp hψ]
    refine (memLp_of_sliceFamily g hsum).ae_eq (ae_prod_count_iff.mpr fun ψ ↦ ?_)
    by_cases hψ : ψ = ψ₀
    · simp only [g, hψ, ↓reduceIte]; exact (φshift.memLp 2).coeFn_toLp
    · simp only [g, hψ, ↓reduceIte]; exact Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)
  have hmem_dual : MemLp (fun p : ℝ × PontryaginDual M.kernel ↦
      M.dualTestFunction χ₀ φ ((M.dualRealSplit τ).symm p)) 2 (M.dualProductMeasure μ) := by
    refine ((dualProductMeasure_eq_smul M μ ▸ hmem_slice.smul_measure
      (ENNReal.inv_ne_top.mpr (M.fiberHaarMass_ne_zero μ)))).ae_eq
      (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [M.dualTestFunction_dualRealSplit_symm τ χ₀ φ p.1 p.2]; rfl
  have hmem_test : MemLp (M.dualTestFunction χ₀ φ) 2 (M.plancherelMeasure μ τ) :=
    (hmem_dual.comp_measurePreserving (M.measurePreserving_dualRealSplit μ τ)).ae_eq
      (Filter.Eventually.of_forall fun χ ↦ by
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply])
  exact (Lp.memLp F).integrable_mul hmem_test

/-- Evaluation of `∫ F * dualTestFunction χ₀ φ ∂plancherelMeasure` in terms of the fiberwise
tempered distribution pairing on the `ψ = (M.dualRealSplit τ χ₀).2` slice. -/
private lemma integral_mul_dualTestFunction_eq (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    [Countable (PontryaginDual M.kernel)] [DiscreteMeasurableSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section)
    (F : Lp ℂ 2 (M.plancherelMeasure μ τ)) (χ₀ : PontryaginDual G) (φ : SchwartzMap ℝ ℂ) :
    ∫ χ, (F : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ φ χ ∂M.plancherelMeasure μ τ =
      ((√(M.fiberHaarMass μ).toReal)⁻¹ : ℂ) *
        ((countProdSlice ((dualRealSplitL2Equiv M μ τ).symm F) (M.dualRealSplit τ χ₀).2 :
          𝓢'(ℝ, ℂ)) (φ.compSubConstCLM ℂ (M.dualRealSplit τ χ₀).1)) := by
  classical
  let ψ₀ := (M.dualRealSplit τ χ₀).2
  let φshift : SchwartzMap ℝ ℂ := φ.compSubConstCLM ℂ (M.dualRealSplit τ χ₀).1
  have hint_prod : Integrable
      (fun p : ℝ × PontryaginDual M.kernel ↦
        (F : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm p) *
          M.dualTestFunction χ₀ φ ((M.dualRealSplit τ).symm p))
      ((volume : Measure ℝ).prod (Measure.count : Measure (PontryaginDual M.kernel))) := by
    have h1 := ((M.measurePreserving_dualRealSplit_symm μ τ).integrable_comp_emb
      (M.dualRealSplit τ).symm.toMeasurableEquiv.measurableEmbedding).mpr
      (integrable_mul_dualTestFunction M μ τ F χ₀ φ)
    rw [← dualProductMeasure_eq_smul M μ] at h1
    exact (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (M.fiberHaarMass_ne_top μ))
      (ENNReal.inv_ne_top.mpr (M.fiberHaarMass_ne_zero μ))).mp h1
  have hterm : ∀ ψ : PontryaginDual M.kernel,
      ∫ ξ : ℝ, (F : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ)) *
        M.dualTestFunction χ₀ φ ((M.dualRealSplit τ).symm (ξ, ψ)) =
        if ψ = ψ₀ then
          ∫ ξ : ℝ, (F : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ₀)) * φshift ξ
        else 0 := fun ψ ↦ by
    split_ifs with hψ
    · subst hψ
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
      dsimp only; rw [M.dualTestFunction_dualRealSplit_symm, ite_eq_left rfl]; rfl
    · exact (integral_congr_ae (ae_of_all _ fun ξ ↦ by
        rw [M.dualTestFunction_dualRealSplit_symm, ite_eq_right hψ, mul_zero])).trans
        (integral_zero _ _)
  have hslice_int :
      ((countProdSlice ((dualRealSplitL2Equiv M μ τ).symm F) ψ₀ : 𝓢'(ℝ, ℂ)) φshift) =
        ((√(M.fiberHaarMass μ).toReal)⁻¹ : ℂ) *
          ∫ ξ : ℝ, (F : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ₀)) * φshift ξ := by
    rw [Lp.toTemperedDistribution_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_countProdSlice ((dualRealSplitL2Equiv M μ τ).symm F) ψ₀,
      ae_prod_count_iff.mp (coeFn_dualRealSplitL2Equiv_symm M μ τ F) ψ₀] with ξ h1 h2
    rw [h1, h2, smul_eq_mul]; ring
  have hcomp := (M.measurePreserving_dualRealSplit_symm μ τ).integral_comp
    (M.dualRealSplit τ).symm.toMeasurableEquiv.measurableEmbedding
    (fun χ ↦ (F : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ φ χ)
  have hval :
      ∫ χ, (F : PontryaginDual G → ℂ) χ * M.dualTestFunction χ₀ φ χ ∂M.plancherelMeasure μ τ =
        ((M.fiberHaarMass μ).toReal : ℂ)⁻¹ *
          ∫ ξ : ℝ, (F : PontryaginDual G → ℂ) ((M.dualRealSplit τ).symm (ξ, ψ₀)) * φshift ξ := by
    rw [← hcomp, ← dualProductMeasure_eq_smul M μ, integral_smul_measure, ENNReal.toReal_inv,
      Complex.real_smul, Complex.ofReal_inv, integral_prod_count_eq_tsum hint_prod]
    simp_rw [hterm, tsum_ite_eq]
  rw [hval, hslice_int, ← mul_assoc]
  congr 1
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (M.fiberHaarMass_toReal_pos μ).le]

/-- `compSubConstCLM` commutes with `LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ)`. -/
private lemma lineDerivOp_compSubConstCLM (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    ∂_{(1 : ℝ)} (φ.compSubConstCLM ℂ a) = (∂_{(1 : ℝ)} φ).compSubConstCLM ℂ a := by
  ext x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv,
    SchwartzMap.compSubConstCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    fderiv_apply_one_eq_deriv]
  exact deriv_comp_sub_const (φ : ℝ → ℂ) a x

private lemma iterate_lineDerivOp_compSubConstCLM (k : ℕ) (a : ℝ) (φ : SchwartzMap ℝ ℂ) :
    ((LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ))^[k] φ).compSubConstCLM ℂ a =
      (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ))^[k] (φ.compSubConstCLM ℂ a) := by
  induction k generalizing φ with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    rw [ih]; congr 1
    simpa only [LineDeriv.lineDerivOpCLM_apply] using (lineDerivOp_compSubConstCLM a φ).symm

private lemma iterate_lineDerivOp_tempered_apply (k : ℕ) (T : 𝓢'(ℝ, ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    ((LineDeriv.lineDerivOpCLM ℝ (𝓢'(ℝ, ℂ)) (1 : ℝ))^[k] T) φ =
      (-1 : ℂ) ^ k * T ((LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ))^[k] φ) := by
  induction k generalizing T φ with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', LineDeriv.lineDerivOpCLM_apply,
      TemperedDistribution.lineDerivOp_apply_apply, map_neg, ih, Function.iterate_succ_apply,
      pow_succ]
    change -((-1 : ℂ) ^ n * T ((LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ))^[n]
      (LineDeriv.lineDerivOpCLM ℝ 𝓢(ℝ, ℂ) (1 : ℝ) φ))) = _
    ring

/-- **Fiberwise characterization of `HasWeakDualDeriv`**: `H` is a weak $k$-th dual derivative of
`F` if and only if on every fiber `ψ : PontryaginDual M.kernel`, the tempered distribution of the
`ψ`-slice of `H` equals `∂₁^[k]` of the `ψ`-slice of `F`. -/
private lemma hasWeakDualDeriv_iff_slice (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    [Countable (PontryaginDual M.kernel)] [DiscreteMeasurableSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (k : ℕ)
    (F H : Lp ℂ 2 (M.plancherelMeasure μ τ)) :
    M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k F H ↔
      ∀ ψ : PontryaginDual M.kernel,
        (countProdSlice ((dualRealSplitL2Equiv M μ τ).symm H) ψ : 𝓢'(ℝ, ℂ)) =
          (LineDeriv.lineDerivOpCLM ℝ (𝓢'(ℝ, ℂ)) (1 : ℝ))^[k]
            (countProdSlice ((dualRealSplitL2Equiv M μ τ).symm F) ψ : 𝓢'(ℝ, ℂ)) := by
  have hsqrt_ne : ((√(M.fiberHaarMass μ).toReal)⁻¹ : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_inv]
    exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr
      (M.fiberHaarMass_toReal_pos μ)).ne')
  constructor
  · intro h ψ; ext φ
    have h0 := h ((M.dualRealSplit τ).symm (0, ψ)) φ
    rw [integral_mul_dualTestFunction_eq M μ τ H, integral_mul_dualTestFunction_eq M μ τ F] at h0
    simp only [Homeomorph.apply_symm_apply, SchwartzMap.compSubConstCLM_zero,
      ContinuousLinearMap.id_apply] at h0
    rw [iterate_lineDerivOp_tempered_apply]
    exact mul_left_cancel₀ hsqrt_ne (h0.trans (by ring))
  · intro h χ₀ φ
    rw [integral_mul_dualTestFunction_eq M μ τ H, integral_mul_dualTestFunction_eq M μ τ F,
      h (M.dualRealSplit τ χ₀).2, iterate_lineDerivOp_tempered_apply,
      iterate_lineDerivOp_compSubConstCLM]
    ring

/-- Additivity of `HasWeakDualDeriv` on `M.plancherelMeasure μ τ`. -/
theorem HasWeakDualDeriv.add {M : ModulatedGroup G}
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    {μ : Measure G} [μ.IsHaarMeasure] {τ : M.Section} {k : ℕ}
    {F₁ F₂ H₁ H₂ : Lp ℂ 2 (M.plancherelMeasure μ τ)}
    (h1 : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k F₁ H₁)
    (h2 : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k F₂ H₂) :
    M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k (F₁ + F₂) (H₁ + H₂) := by
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual M.kernel) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  rw [hasWeakDualDeriv_iff_slice M μ τ] at h1 h2 ⊢
  intro ψ
  rw [map_add, map_add, countProdSlice_add, countProdSlice_add, Lp.toTemperedDistribution_add,
    Lp.toTemperedDistribution_add, h1 ψ, h2 ψ]
  ext φ; simp only [add_apply, iterate_lineDerivOp_tempered_apply]; ring

/-- Subtraction of `HasWeakDualDeriv` on `M.plancherelMeasure μ τ`. -/
theorem HasWeakDualDeriv.sub {M : ModulatedGroup G}
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    {μ : Measure G} [μ.IsHaarMeasure] {τ : M.Section} {k : ℕ}
    {F₁ F₂ H₁ H₂ : Lp ℂ 2 (M.plancherelMeasure μ τ)}
    (h1 : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k F₁ H₁)
    (h2 : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k F₂ H₂) :
    M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k (F₁ - F₂) (H₁ - H₂) := by
  simpa only [sub_eq_add_neg] using h1.add h2.neg

/-- **Uniqueness of the weak $k$-th dual derivative** on `Lp ℂ 2 (M.plancherelMeasure μ τ)`. -/
theorem HasWeakDualDeriv.unique {M : ModulatedGroup G}
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    {μ : Measure G} [μ.IsHaarMeasure] {τ : M.Section} {k : ℕ}
    {F H₁ H₂ : Lp ℂ 2 (M.plancherelMeasure μ τ)}
    (h1 : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k F H₁)
    (h2 : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k F H₂) : H₁ = H₂ := by
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual M.kernel) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  rw [hasWeakDualDeriv_iff_slice M μ τ] at h1 h2
  apply (dualRealSplitL2Equiv M μ τ).symm.injective
  refine eq_of_countProdSlice_eq fun ψ ↦ ?_
  let u₁ := countProdSlice ((dualRealSplitL2Equiv M μ τ).symm H₁) ψ
  let u₂ := countProdSlice ((dualRealSplitL2Equiv M μ τ).symm H₂) ψ
  refine Lp.ext (Lp.ae_eq_of_toTemperedDistribution_apply_eq u₁
    ((Lp.memLp u₂).locallyIntegrable one_le_two) fun φ ↦ ?_)
  rw [show (u₁ : 𝓢'(ℝ, ℂ)) = (u₂ : 𝓢'(ℝ, ℂ)) by rw [h1 ψ, h2 ψ],
    Lp.toTemperedDistribution_apply]

private lemma iterate_lineDerivOp_fourier_eq (k : ℕ) (T : 𝓢'(ℝ, ℂ)) :
    (LineDeriv.lineDerivOpCLM ℝ (𝓢'(ℝ, ℂ)) (1 : ℝ))^[k] (𝓕 T) =
      𝓕 (((-(2 * Real.pi * Complex.I)) ^ k) •
        TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ ((x : ℂ) ^ k)) T) := by
  have htg_id : (fun x : ℝ ↦ (x : ℂ)).HasTemperateGrowth := Complex.ofRealCLM.hasTemperateGrowth
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_smul]
    congr 1; ext φ; rw [TemperedDistribution.smulLeftCLM_apply_apply]; congr 1; ext x
    rw [SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const 1), one_smul]
  | succ n ih =>
    have htg_pow : (fun x : ℝ ↦ (x : ℂ) ^ n).HasTemperateGrowth := htg_id.pow n
    have htg_mul : (fun x : ℝ ↦ (x : ℂ) * (x : ℂ) ^ n).HasTemperateGrowth := htg_id.mul htg_pow
    rw [Function.iterate_succ_apply', ih, LineDeriv.lineDerivOpCLM_apply,
      TemperedDistribution.lineDerivOp_fourier_eq]
    congr 1; ext φ
    simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply, pow_succ', mul_smul]
    congr 3; ext x
    have hinner : (inner ℝ x (1 : ℝ) : ℝ) = x := by simp
    rw [SchwartzMap.smulLeftCLM_apply_apply htg_pow,
      SchwartzMap.smulLeftCLM_apply_apply htg_mul,
      SchwartzMap.smulLeftCLM_apply_apply
        (by fun_prop : (fun y : ℝ ↦ (inner ℝ y (1 : ℝ) : ℂ)).HasTemperateGrowth), hinner]
    simp only [smul_eq_mul]; ring

/-- **Plancherel differentiation theorem.** If `f, g ∈ L²(μ)` satisfy
`g(x) = (log |x|_G)^k * f(x)` almost everywhere, then `M.plancherelₗᵢ μ τ f` has weak $k$-th
derivative `(-(2 * Real.pi * Complex.I)) ^ k • M.plancherelₗᵢ μ τ g` along `M.dualOneParam`. -/
theorem hasWeakDualDeriv_plancherelₗᵢ_of_ae_eq [BorelSpace G] (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (k : ℕ) (f g : Lp ℂ 2 μ)
    (hfg : (g : G → ℂ) =ᵐ[μ] fun x ↦ ((Real.log (M.normReal x) : ℂ) ^ k) * (f : G → ℂ) x) :
    M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k (M.plancherelₗᵢ μ τ f)
      (((-(2 * Real.pi * Complex.I)) ^ k) • M.plancherelₗᵢ μ τ g) := by
  have : SecondCountableTopology M.kernel := secondCountable_kernel M
  have : Countable (PontryaginDual M.kernel) := PontryaginDual.countable_of_secondCountable
  have : DiscreteMeasurableSpace (PontryaginDual M.kernel) :=
    discreteMeasurableSpace_pontryaginDual_of_compact
  rw [hasWeakDualDeriv_iff_slice M μ τ]
  intro ψ
  rw [map_smul, countProdSlice_smul, Lp.toTemperedDistribution_smul,
    countProdSlice_dualRealSplitL2Equiv_symm_plancherelₗᵢ,
    countProdSlice_dualRealSplitL2Equiv_symm_plancherelₗᵢ]
  change ((-(2 * Real.pi * Complex.I)) ^ k) •
      ((𝓕 (fiberCoeffLp (realSplitL2Equiv M μ τ g) ψ) : Lp ℂ 2 (volume : Measure ℝ)) :
        𝓢'(ℝ, ℂ)) =
    (LineDeriv.lineDerivOpCLM ℝ (𝓢'(ℝ, ℂ)) (1 : ℝ))^[k]
      ((𝓕 (fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ) : Lp ℂ 2 (volume : Measure ℝ)) :
        𝓢'(ℝ, ℂ))
  rw [← Lp.fourier_toTemperedDistribution_eq, ← Lp.fourier_toTemperedDistribution_eq,
    iterate_lineDerivOp_fourier_eq, FourierTransform.fourier_smul]
  congr 2
  have htg_pow : (fun x : ℝ ↦ (x : ℂ) ^ k).HasTemperateGrowth :=
    Complex.ofRealCLM.hasTemperateGrowth.pow k
  have hfg_prod : ∀ᵐ p ∂((volume : Measure ℝ).prod (TauCeti.haarProb M.kernel)),
      (realSplitL2Equiv M μ τ g : ℝ × M.kernel → ℂ) p =
        ((p.1 : ℂ) ^ k) * (realSplitL2Equiv M μ τ f : ℝ × M.kernel → ℂ) p := by
    have hcomp_prob := ae_of_ae_smul (M.fiberHaarMass_ne_zero μ)
      (ae_of_ae_eq (physProductMeasure_eq_smul M μ)
        ((M.measurePreserving_realSplit_symm μ τ).quasiMeasurePreserving.ae_eq_comp hfg))
    filter_upwards [coeFn_realSplitL2Equiv M μ τ g, coeFn_realSplitL2Equiv M μ τ f,
      hcomp_prob] with p hpg hpf hrel
    have hrel' : (g : G → ℂ) ((M.realSplit τ).symm p) =
        ((Real.log (M.normReal ((M.realSplit τ).symm p)) : ℂ) ^ k) *
          (f : G → ℂ) ((M.realSplit τ).symm p) := hrel
    rw [hpg, hpf, hrel', M.normReal_realSplit_symm, Real.log_exp]; ring
  have hcoeff_ae : (fiberCoeffLp (realSplitL2Equiv M μ τ g) ψ : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ ((x : ℂ) ^ k) * (fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ : ℝ → ℂ) x := by
    filter_upwards [coeFn_fiberCoeffLp (realSplitL2Equiv M μ τ g) ψ,
      coeFn_fiberCoeffLp (realSplitL2Equiv M μ τ f) ψ, Measure.ae_ae_of_ae_prod hfg_prod]
      with x hxg hxf hxrel
    rw [hxg, hxf, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hxrel] with m hm
    rw [hm]; ring
  ext φ
  rw [Lp.toTemperedDistribution_apply, Lp.smulLeftCLM_toTemperedDistribution_apply htg_pow]
  refine integral_congr_ae ?_
  filter_upwards [hcoeff_ae] with x hx
  rw [hx, smul_eq_mul, smul_eq_mul, smul_eq_mul]

/-- **Exact $L^2$-norm of the weak $k$-th dual derivative via Plancherel**: if `f, g ∈ L²(μ)`
satisfy `g(x) = (log |x|_G)^k * f(x)` a.e. and `H` is a weak $k$-th dual derivative of
`M.plancherelₗᵢ μ τ f`, then `‖H‖ = (2 * Real.pi) ^ k * ‖g‖`. -/
theorem norm_eq_of_hasWeakDualDeriv_plancherelₗᵢ [BorelSpace G] (M : ModulatedGroup G)
    [MeasurableSpace (PontryaginDual M.kernel)] [BorelSpace (PontryaginDual M.kernel)]
    (μ : Measure G) [μ.IsHaarMeasure] (τ : M.Section) (k : ℕ)
    (f g : Lp ℂ 2 μ) (H : Lp ℂ 2 (M.plancherelMeasure μ τ))
    (hfg : (g : G → ℂ) =ᵐ[μ] fun x ↦ ((Real.log (M.normReal x) : ℂ) ^ k) * (f : G → ℂ) x)
    (hH : M.HasWeakDualDeriv (M.plancherelMeasure μ τ) k (M.plancherelₗᵢ μ τ f) H) :
    ‖H‖ = (2 * Real.pi) ^ k * ‖g‖ := by
  have heq : H = ((-(2 * Real.pi * Complex.I)) ^ k) • M.plancherelₗᵢ μ τ g :=
    hH.unique (M.hasWeakDualDeriv_plancherelₗᵢ_of_ae_eq μ τ k f g hfg)
  rw [heq, norm_smul, M.norm_plancherelₗᵢ, norm_pow, norm_neg, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_I, mul_one]

end PlancherelWeakDeriv

end WeakDualDeriv

/-! ### Classical Pointwise Differentiation of `l1FourierTransform` Along `dualOneParam` -/

section ClassicalL1Differentiation

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Pointwise differentiability of `l1FourierTransform μ f` along `M.dualOneParam`**: when both
`f` and `g ↦ (log |g|_G) * f g` are `μ`-integrable, the curve
`t ↦ l1FourierTransform μ f (χ * M.dualOneParam (Multiplicative.ofAdd t))` is differentiable at
every `t₀ : ℝ`, with derivative
`l1FourierTransform μ (fun g ↦ -(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g)
  (χ * M.dualOneParam (Multiplicative.ofAdd t₀))`. -/
theorem hasDerivAt_l1FourierTransform_dualOneParam (M : ModulatedGroup G)
    (μ : Measure G) (f : G → ℂ) (hf : Integrable f μ)
    (hlog : Integrable (fun g : G ↦ (Real.log (M.normReal g) : ℂ) * f g) μ)
    (χ : PontryaginDual G) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ l1FourierTransform μ f (χ * M.dualOneParam (Multiplicative.ofAdd t)))
      (l1FourierTransform μ
        (fun g : G ↦ -(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g)
        (χ * M.dualOneParam (Multiplicative.ofAdd t₀))) t₀ := by
  let F : ℝ → G → ℂ := fun t g ↦
    star (((χ * M.dualOneParam (Multiplicative.ofAdd t)) g : Circle) : ℂ) * f g
  let F' : ℝ → G → ℂ := fun t g ↦
    star (((χ * M.dualOneParam (Multiplicative.ofAdd t)) g : Circle) : ℂ) *
      (-(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g)
  have hmul_int : Integrable
      (fun g : G ↦ -(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g) μ := by
    simpa only [mul_assoc] using hlog.const_mul (-(2 * Real.pi * Complex.I))
  let bound : G → ℝ := fun g ↦ (2 * Real.pi) * ‖(Real.log (M.normReal g) : ℂ) * f g‖
  have hbound : ∀ᵐ g ∂μ, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t g‖ ≤ bound g :=
    Filter.Eventually.of_forall fun g t _ ↦ by
      dsimp only [F', bound]
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul, mul_assoc, norm_mul, norm_neg, norm_mul,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
  have hdiff : ∀ᵐ g ∂μ, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (F · g) (F' t g) t :=
    Filter.Eventually.of_forall fun g t _ ↦ by
      let c : ℂ := -(2 * Real.pi * (Real.log (M.normReal g) : ℂ) * Complex.I)
      have hchar : ∀ s : ℝ,
          star (((χ * M.dualOneParam (Multiplicative.ofAdd s)) g : Circle) : ℂ) =
            Complex.exp (c * (s : ℂ)) * star (χ g : ℂ) := fun s ↦ by
        rw [PontryaginDual.mul_apply, Circle.coe_mul, star_mul', M.dualOneParam_apply,
          toAdd_ofAdd, star_circle_exp_eq, mul_comm]
        congr 1; congr 1; dsimp only [c]; push_cast; ring
      have hfun : (fun s : ℝ ↦ F s g) =
          fun s : ℝ ↦ Complex.exp (c * (s : ℂ)) * (star (χ g : ℂ) * f g) := by
        ext s; dsimp only [F]; rw [hchar s, mul_assoc]
      rw [hfun]
      have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      convert (hlin.cexp.mul_const (star (χ g : ℂ) * f g)) using 1
      dsimp only [F', c]; rw [hchar t]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦
      (integrable_star_char_mul hf
        (χ * M.dualOneParam (Multiplicative.ofAdd t))).aestronglyMeasurable)
    (integrable_star_char_mul hf (χ * M.dualOneParam (Multiplicative.ofAdd t₀)))
    (integrable_star_char_mul hmul_int
      (χ * M.dualOneParam (Multiplicative.ofAdd t₀))).aestronglyMeasurable
    hbound (hlog.norm.const_mul (2 * Real.pi)) hdiff).2

/-- **First-order classical dual derivative of `l1FourierTransform`**:
`M.dualDeriv (l1FourierTransform μ f) χ` equals the $L^1$ Fourier transform of
`g ↦ -(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g`. -/
theorem dualDeriv_l1FourierTransform (M : ModulatedGroup G)
    (μ : Measure G) (f : G → ℂ) (hf : Integrable f μ)
    (hlog : Integrable (fun g : G ↦ (Real.log (M.normReal g) : ℂ) * f g) μ)
    (χ : PontryaginDual G) :
    M.dualDeriv (l1FourierTransform μ f) χ =
      l1FourierTransform μ
        (fun g : G ↦ -(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g) χ := by
  rw [M.dualDeriv_def]
  simpa only [ofAdd_zero, map_one, mul_one] using
    (M.hasDerivAt_l1FourierTransform_dualOneParam μ f hf hlog χ 0).deriv

/-- **Iterated $k$-th classical dual derivative of `l1FourierTransform`**: if
`g ↦ (log |g|_G)^j * f g` is `μ`-integrable for every `0 ≤ j ≤ k`, then
`(M.dualDeriv^[k]) (l1FourierTransform μ f) χ =
  l1FourierTransform μ (fun g ↦ (-(2 * Real.pi * Complex.I) * log |g|_G)^k * f g) χ`. -/
theorem iteratedDualDeriv_l1FourierTransform (M : ModulatedGroup G)
    (μ : Measure G) (f : G → ℂ) (k : ℕ)
    (hint : ∀ j ≤ k, Integrable (fun g : G ↦ ((Real.log (M.normReal g) : ℂ) ^ j) * f g) μ)
    (χ : PontryaginDual G) :
    (M.dualDeriv^[k]) (l1FourierTransform μ f) χ =
      l1FourierTransform μ
        (fun g : G ↦ ((-(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ)) ^ k) * f g)
        χ := by
  induction k generalizing f χ with
  | zero => simp
  | succ n ih =>
    have hf : Integrable f μ := by
      simpa only [pow_zero, one_mul] using hint 0 (Nat.zero_le _)
    have hlog : Integrable (fun g : G ↦ (Real.log (M.normReal g) : ℂ) * f g) μ := by
      simpa only [pow_one] using hint 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hstep : M.dualDeriv (l1FourierTransform μ f) =
        l1FourierTransform μ
          (fun g : G ↦ -(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g) :=
      funext fun χ' ↦ M.dualDeriv_l1FourierTransform μ f hf hlog χ'
    rw [Function.iterate_succ_apply, hstep]
    have hint' : ∀ j ≤ n, Integrable
        (fun g : G ↦ ((Real.log (M.normReal g) : ℂ) ^ j) *
          (-(2 * Real.pi * Complex.I) * (Real.log (M.normReal g) : ℂ) * f g)) μ := fun j hj ↦
      ((hint (j + 1) (Nat.succ_le_succ hj)).const_mul (-(2 * Real.pi * Complex.I))).congr
        (Filter.Eventually.of_forall fun g ↦ by dsimp only; rw [pow_succ]; ring)
    rw [ih _ hint' χ]
    congr 1; ext g; rw [pow_succ]; ring

end ClassicalL1Differentiation

end ModulatedGroup

end MeasureTheory
