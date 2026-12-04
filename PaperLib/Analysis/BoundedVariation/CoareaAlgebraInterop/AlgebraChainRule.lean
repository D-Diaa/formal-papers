/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring
public import TauCeti.Analysis.BoundedVariation.Perimeter
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Sobolev.W1p.Basic

import TauCeti.Analysis.BoundedVariation.Approximation
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Composition
import TauCeti.Analysis.BoundedVariation.Convolution
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.BoundedVariation.OneDimensional.Comparison
import TauCeti.Analysis.BoundedVariation.Sobolev.Sharp
import TauCeti.Analysis.Convolution.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.LpSeminorm.LayerCake
import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Interoperability Bridge: BV Banach Algebras, Chain Rules, Reciprocals, and Sobolev–Coarea

This module bridges classical pointwise bounded-variation Banach algebras
(`PaperLib.Analysis.BoundedVariation.BanachAlgebra.Ring`) with distributional bounded variation,
coarea, isoperimetric, and `W^{1,1}` Sobolev theory (`TauCeti`) on finite-dimensional real inner
product spaces `E` equipped with an additive Haar measure `μ`:

- **`BV ∩ L^∞` product rules & Banach-algebra interoperability**: distributional Leibniz product
  variation bound `|D(u v)|(Ω) ≤ M_u |Dv|(Ω) + M_v |Du|(Ω)`, `MemBV` multiplication closure,
  exact-constant submultiplicativity of the `L^∞ + TV` algebra norm, and a 1D comparison bridge
  from `BoundedVariationFun ℝ ℝ`.
- **Lipschitz composition stability & clamped chain rules**: functorial Lipschitz postcomposition
  on `BoundedVariationFun` and `TauCeti.BV`, global variation contraction `TV(Φ ∘ u) ≤ K TV(u)`,
  and an interval-restricted `[a, b]` chain rule for locally Lipschitz maps.
- **Reciprocal & quotient variation bounds**: distributional bound
  `|D(u⁻¹)|(Ω) ≤ δ⁻² |Du|(Ω)` for uniformly separated functions `|u| ≥ δ > 0` (even across sign
  changes), `MemBV` closure on finite-measure domains, classical Wiener–BV inversion over normed
  division rings, and the distributional quotient variation bound for `u / v`.
- **Coarea equivalence of isoperimetric, `BV`, and `W^{1,1}` inequalities**: `List.TFAE` bridge
  for all `1 ≤ p < ∞` and `K ≥ 0`, together with its sharp-constant Euclidean realization for
  `p = n / (n - 1)`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Analysis.BoundedVariation.bvCompLipschitzFun`: functorial postcomposition of
  `BoundedVariationFun α E` by a globally `K`-Lipschitz map `Φ : E → F`.
* `PaperLib.Analysis.BoundedVariation.bvCompLipschitz`: postcomposition of `TauCeti.BV μ Ω` by a
  globally `K`-Lipschitz scalar map `Φ : ℝ → ℝ` with `Φ 0 = 0`.

## Main results

* `PaperLib.Analysis.BoundedVariation.totalVariationOn_mul_le_of_ae_abs_le`,
  `PaperLib.Analysis.BoundedVariation.memBV_mul_of_ae_abs_le`,
  `PaperLib.Analysis.BoundedVariation.bvProduct_variation_le_banachAlgebra`,
  `PaperLib.Analysis.BoundedVariation.boundedVariationFun_totalVariationOn_le`,
  `PaperLib.Analysis.BoundedVariation.boundedVariationFun_mul_totalVariationOn_le`:
  `BV ∩ L^∞` product rules, Banach-algebra submultiplicativity, and 1D comparison bridges.
* `PaperLib.Analysis.BoundedVariation.variation_bvCompLipschitzFun_le`,
  `PaperLib.Analysis.BoundedVariation.lipschitzComp_bv_variation_le`,
  `PaperLib.Analysis.BoundedVariation.totalVariationOn_comp_lipschitzOn_Icc_le`:
  global and interval-restricted Lipschitz chain-rule variation bounds.
* `PaperLib.Analysis.BoundedVariation.bvInverse_variation_bound_awayFromZero`,
  `PaperLib.Analysis.BoundedVariation.memBV_inv_of_awayFromZero`,
  `PaperLib.Analysis.BoundedVariation.bvFunInverse_variation_bound_awayFromZero`,
  `PaperLib.Analysis.BoundedVariation.bv_div_variation_le_awayFromZero`:
  distributional and Banach-algebra reciprocal and quotient variation bounds away from zero.
* `PaperLib.Analysis.BoundedVariation.isoperimetric_coarea_sobolev_one_bridge`,
  `PaperLib.Analysis.BoundedVariation.sharp_isoperimetric_bv_sobolev_one_bridge`:
  coarea equivalence of isoperimetric, `BV`, and `W^{1,1}` Sobolev inequalities and its sharp
  Euclidean realization.

## References

* [L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*][afp2000] (2000), Oxford University Press, doi:10.1093/oso/9780198502456.001.0001.
* [L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition][evansgariepy2015] (2015), CRC Press, doi:10.1201/b18333.
* [H. Federer and W. H. Fleming, *Normal and Integral Currents*][federerfleming1960], Annals of
  Mathematics (1960), doi:10.2307/1970227.
* [G. Leoni, *A First Course in Sobolev Spaces*][leoni2017] (2017), American Mathematical Society,
  doi:10.1090/gsm/181.
* [J. J. Moreau and M. Valadier, *A chain rule involving vector functions of bounded
  variation*][moreauvaladier1987], Journal of Functional Analysis (1987),
  doi:10.1016/0022-1236(87)90029-2.
* [A. I. Vol'pert, *The Spaces BV and Quasilinear Equations*][volpert1967], Mathematics of the
  USSR-Sbornik (1967), doi:10.1070/sm1967v002n02abeh002340.
-/

public section

noncomputable section

namespace PaperLib.Analysis.BoundedVariation

open MeasureTheory Filter Metric Set TopologicalSpace Module
open scoped ENNReal NNReal Topology Convolution

/-! ### Section 1: `BV ∩ L^∞` Product Rules and Banach-Algebra Interoperability -/

section ProductAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private lemma exists_locallyIntegrable_abs_le_ae_eq {u : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ M) :
    ∃ u' : E → ℝ, LocallyIntegrable u' μ ∧ (∀ x, |u' x| ≤ M) ∧ u' =ᵐ[μ.restrict Ω] u := by
  let umk := hu.aestronglyMeasurable.mk u
  have humk : u =ᵐ[μ.restrict Ω] umk := hu.aestronglyMeasurable.ae_eq_mk
  let u' : E → ℝ := (Ω : Set E).indicator fun x ↦ max (-M) (min (umk x) M)
  have hmeas : StronglyMeasurable u' :=
    ((measurable_const.max (hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable.min
      measurable_const)).indicator Ω.isOpen.measurableSet).stronglyMeasurable
  have hbdd : ∀ x, |u' x| ≤ M := fun x ↦ by
    by_cases hx : x ∈ (Ω : Set E)
    · simp only [u', indicator_of_mem hx, abs_le]
      exact ⟨by linarith [le_max_left (-M) (min (umk x) M)],
        max_le (by linarith) (min_le_right _ _)⟩
    · simp only [u', indicator_of_notMem hx, abs_zero]
      exact hM0
  have hloc : LocallyIntegrable u' μ := by
    intro x
    obtain ⟨s, hs_nhds, hs_fin⟩ := μ.finiteAt_nhds x
    have hfin_s : IsFiniteMeasure (μ.restrict s) :=
      ⟨by simpa [Measure.restrict_apply_univ] using hs_fin⟩
    exact ⟨s, hs_nhds, (memLp_top_of_bound hmeas.aestronglyMeasurable.restrict M
      (ae_of_all _ fun y ↦ by simpa [Real.norm_eq_abs] using hbdd y)).integrable le_top⟩
  have hae : u' =ᵐ[μ.restrict Ω] u := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, humk, hM] with x hxΩ hmk hxM
    have hclamp : max (-M) (min (umk x) M) = u x := by
      rw [← hmk, min_eq_left (abs_le.mp hxM).2, max_eq_right (abs_le.mp hxM).1]
    simpa [u', indicator_of_mem hxΩ] using hclamp
  exact ⟨u', hloc, hbdd, hae⟩

private lemma abs_normed_convolution_le (φ : ContDiffBump (0 : E)) {w : E → ℝ}
    {M : ℝ} (hM : ∀ x, |w x| ≤ M) (x : E) :
    |(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w) x| ≤ M := by
  have hconv_eq : (φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w) x =
      ∫ y, φ.normed μ y * w (x - y) ∂μ := by
    simp [convolution_lsmul, smul_eq_mul]
  rw [hconv_eq, ← Real.norm_eq_abs]
  have hint : Integrable (fun y ↦ φ.normed μ y * M) μ := φ.integrable_normed.mul_const M
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    ∫ y, ‖φ.normed μ y * w (x - y)‖ ∂μ ≤ ∫ y, φ.normed μ y * M ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint
        (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed y), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM (x - y)) (φ.nonneg_normed y)
    _ = (∫ y, φ.normed μ y ∂μ) * M := integral_mul_const M (φ.normed μ)
    _ = M := by rw [φ.integral_normed, one_mul]

private theorem totalVariationOn_mul_le_of_ContDiff {u v : E → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) {M_u M_v : ℝ}
    (hMu : ∀ x, |u x| ≤ M_u) (hMv : ∀ x, |v x| ≤ M_v) :
    TauCeti.totalVariationOn μ Ω (u * v) ≤
      ENNReal.ofReal M_u * TauCeti.totalVariationOn μ Ω v +
        ENNReal.ofReal M_v * TauCeti.totalVariationOn μ Ω u := by
  have hL {w : E → ℝ} (hw : ContDiff ℝ 1 w) :
      TauCeti.totalVariationOn μ Ω w = ∫⁻ x in Ω, ‖fderiv ℝ w x‖ₑ ∂μ :=
    hw.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv
  have huv_cd : ContDiff ℝ 1 (u * v) := hu.mul hv
  rw [show (u * v : E → ℝ) = fun x ↦ u x * v x from rfl] at huv_cd ⊢
  rw [hL huv_cd, hL hv, hL hu,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (f := fun x ↦ ENNReal.ofReal M_u * ‖fderiv ℝ v x‖ₑ)
      (measurable_const.mul (hv.continuous_fderiv one_ne_zero).measurable.eNorm)]
  refine lintegral_mono fun x ↦ ?_
  have hdu := hu.differentiable one_ne_zero x
  have hdv := hv.differentiable one_ne_zero x
  have hmul : fderiv ℝ (fun y ↦ u y * v y) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
    fderiv_mul hdu hdv
  rw [hmul]
  calc
    ‖u x • fderiv ℝ v x + v x • fderiv ℝ u x‖ₑ ≤
        ‖u x • fderiv ℝ v x‖ₑ + ‖v x • fderiv ℝ u x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _ = ‖u x‖ₑ * ‖fderiv ℝ v x‖ₑ + ‖v x‖ₑ * ‖fderiv ℝ u x‖ₑ := by
        rw [eNorm_smul, eNorm_smul]
    _ ≤ ENNReal.ofReal M_u * ‖fderiv ℝ v x‖ₑ + ENNReal.ofReal M_v * ‖fderiv ℝ u x‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        gcongr
        · exact hMu x
        · exact hMv x

private theorem totalVariationOn_mul_le_of_closedBall_subset {Ω' : Opens E} {r : ℝ}
    (hr : 0 < r) (hΩ : ∀ x ∈ Ω', closedBall x r ⊆ Ω)
    {u v : E → ℝ} (hu : LocallyIntegrable u μ) (hv : LocallyIntegrable v μ)
    {M_u M_v : ℝ} (hMu : ∀ x, |u x| ≤ M_u) (hMv : ∀ x, |v x| ≤ M_v) :
    TauCeti.totalVariationOn μ Ω' (u * v) ≤
      ENNReal.ofReal M_u * TauCeti.totalVariationOn μ Ω v +
        ENNReal.ofReal M_v * TauCeti.totalVariationOn μ Ω u := by
  -- Step 1: set up smooth bump mollifications `mol u n` and `mol v n`.
  let φ : ℕ → ContDiffBump (0 : E) := fun n ↦
    ⟨1 / (n + 2), 1 / (n + 1), by positivity, by gcongr; norm_num⟩
  have hφ : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let mol : (E → ℝ) → ℕ → E → ℝ :=
    fun w n ↦ (φ n).normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w
  have hsmooth {w : E → ℝ} (hw : LocallyIntegrable w μ) (n : ℕ) : ContDiff ℝ 1 (mol w n) :=
    (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hw
  have huv_loc : LocallyIntegrableOn (u * v) Ω' μ :=
    (hu.mul_bdd hv.aestronglyMeasurable (C := M_v) (ae_of_all _ fun x ↦ by
      simpa [Real.norm_eq_abs] using hMv x)).locallyIntegrableOn _
  -- Step 2: show `mol u n * mol v n → u * v` in `L¹_loc(Ω')`.
  have hlim (K : Set E) (hK : IsCompact K) (_ : K ⊆ Ω') :
      Tendsto (fun n ↦ ∫⁻ x in K, ‖(mol u n * mol v n) x - (u * v) x‖ₑ ∂μ) atTop (𝓝 0) := by
    have hlim_u := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hu hK
    have hlim_v := TauCeti.tendsto_setLIntegral_enorm_normed_convolution_sub hφ hv hK
    have hscale_u := ENNReal.Tendsto.const_mul hlim_u (a := ENNReal.ofReal M_v)
      (Or.inr ENNReal.ofReal_ne_top)
    have hscale_v := ENNReal.Tendsto.const_mul hlim_v (a := ENNReal.ofReal M_u)
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at hscale_u hscale_v
    have hsum := hscale_v.add hscale_u
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ zero_le) fun n ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left' (f := fun x ↦ ENNReal.ofReal M_u * ‖mol v n x - v x‖ₑ)
        (aemeasurable_const.mul ((hsmooth hv n).continuous.aestronglyMeasurable.sub
          hv.aestronglyMeasurable).restrict.eNorm)]
    refine lintegral_mono fun x ↦ ?_
    have hdecomp : mol u n x * mol v n x - u x * v x =
        mol u n x * (mol v n x - v x) + (mol u n x - u x) * v x := by ring
    have h1 : ‖mol u n x * (mol v n x - v x)‖ₑ ≤ ENNReal.ofReal M_u * ‖mol v n x - v x‖ₑ := by
      rw [eNorm_mul, Real.eNorm_eq_ofReal_abs]
      gcongr
      exact abs_normed_convolution_le (φ n) hMu x
    have h2 : ‖(mol u n x - u x) * v x‖ₑ ≤ ENNReal.ofReal M_v * ‖mol u n x - u x‖ₑ := by
      rw [eNorm_mul, mul_comm ‖mol u n x - u x‖ₑ, Real.eNorm_eq_ofReal_abs]
      gcongr
      exact hMv x
    calc
      ‖(mol u n * mol v n) x - (u * v) x‖ₑ =
          ‖mol u n x * (mol v n x - v x) + (mol u n x - u x) * v x‖ₑ := by
        simp only [Pi.mul_apply, hdecomp]
      _ ≤ ‖mol u n x * (mol v n x - v x)‖ₑ + ‖(mol u n x - u x) * v x‖ₑ := eNorm_add_le _ _
      _ ≤ ENNReal.ofReal M_u * ‖mol v n x - v x‖ₑ + ENNReal.ofReal M_v * ‖mol u n x - u x‖ₑ :=
        add_le_add h1 h2
  -- Step 3: pass to the limit via BV lower semicontinuity and mollifier variation bounds.
  have hlsc : TauCeti.totalVariationOn μ Ω' (u * v) ≤
      liminf (fun n ↦ TauCeti.totalVariationOn μ Ω' (mol u n * mol v n)) atTop :=
    TauCeti.totalVariationOn_le_liminf
      (.of_forall fun n ↦
        ((hsmooth hu n).mul (hsmooth hv n)).continuous.locallyIntegrable.locallyIntegrableOn _)
      huv_loc hlim
  have hsmall : ∀ᶠ n in atTop, (φ n).rOut ≤ r := hφ.eventually (ge_mem_nhds hr)
  refine hlsc.trans ((liminf_le_liminf (hsmall.mono fun n hn ↦ ?_)).trans_eq (liminf_const _))
  have hball (x : E) (hx : x ∈ Ω') : closedBall x (φ n).rOut ⊆ Ω :=
    (closedBall_subset_closedBall hn).trans (hΩ x hx)
  refine (totalVariationOn_mul_le_of_ContDiff (hsmooth hu n) (hsmooth hv n)
    (abs_normed_convolution_le (φ n) hMu)
    (abs_normed_convolution_le (φ n) hMv)).trans ?_
  gcongr
  · exact (φ n).totalVariationOn_normed_convolution_le (hv.locallyIntegrableOn _) hball
  · exact (φ n).totalVariationOn_normed_convolution_le (hu.locallyIntegrableOn _) hball

/-- **Distributional `BV ∩ L^∞` product variation bound.** If `u, v` are locally integrable on `Ω`
with `|u x| ≤ M_u` and `|v x| ≤ M_v` `μ.restrict Ω`-almost everywhere (`0 ≤ M_u, M_v`), then
`|D(u v)|(Ω) ≤ M_u |Dv|(Ω) + M_v |Du|(Ω)`. -/
theorem totalVariationOn_mul_le_of_ae_abs_le {u v : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (hv : LocallyIntegrableOn v Ω μ)
    {M_u M_v : ℝ} (hMu0 : 0 ≤ M_u) (hMv0 : 0 ≤ M_v)
    (hMu : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ M_u) (hMv : ∀ᵐ x ∂μ.restrict Ω, |v x| ≤ M_v) :
    TauCeti.totalVariationOn μ Ω (u * v) ≤
      ENNReal.ofReal M_u * TauCeti.totalVariationOn μ Ω v +
        ENNReal.ofReal M_v * TauCeti.totalVariationOn μ Ω u := by
  obtain ⟨u', hu'_loc, hu'_bdd, hu'_ae⟩ := exists_locallyIntegrable_abs_le_ae_eq hu hMu0 hMu
  obtain ⟨v', hv'_loc, hv'_bdd, hv'_ae⟩ := exists_locallyIntegrable_abs_le_ae_eq hv hMv0 hMv
  rw [← TauCeti.totalVariationOn_congr_ae (hu'_ae.mul hv'_ae),
    ← TauCeti.totalVariationOn_congr_ae hu'_ae, ← TauCeti.totalVariationOn_congr_ae hv'_ae]
  refine TauCeti.totalVariationOn_le_iff.mpr fun φ hφ ↦ ?_
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport.isCompact
  obtain ⟨δ, hδ, hKΩ⟩ := hK.exists_cthickening_subset_open Ω.isOpen φ.tsupport_subset
  let Ω' : Opens E := ⟨thickening (δ / 2) (tsupport φ), isOpen_thickening⟩
  have hsub : tsupport φ ⊆ Ω' := self_subset_thickening (half_pos hδ) _
  have hball (x : E) (hx : x ∈ Ω') : closedBall x (δ / 2) ⊆ Ω :=
    (closedBall_subset_cthickening hx _).trans <|
      (cthickening_thickening_subset (half_pos hδ).le _ _).trans (by rwa [add_halves])
  exact (TauCeti.ofReal_integral_le_totalVariationOn_of_tsupport_subset φ hφ hsub).trans
    (totalVariationOn_mul_le_of_closedBall_subset (half_pos hδ) hball hu'_loc hv'_loc
      hu'_bdd hv'_bdd)

/-- **Closedness of `MemBV` under `L^∞`-bounded multiplication.** -/
theorem memBV_mul_of_ae_abs_le {u v : E → ℝ}
    (hu : TauCeti.MemBV μ Ω u) (hv : TauCeti.MemBV μ Ω v)
    {M_u M_v : ℝ} (hMu0 : 0 ≤ M_u) (hMv0 : 0 ≤ M_v)
    (hMu : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ M_u) (hMv : ∀ᵐ x ∂μ.restrict Ω, |v x| ≤ M_v) :
    TauCeti.MemBV μ Ω (u * v) := by
  have hint : IntegrableOn (u * v) Ω μ := by
    refine Integrable.bdd_mul (c := M_u) hv.integrableOn hu.integrableOn.aestronglyMeasurable ?_
    filter_upwards [hMu] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hvar : TauCeti.totalVariationOn μ Ω (u * v) < ∞ := by
    refine (totalVariationOn_mul_le_of_ae_abs_le hu.integrableOn.locallyIntegrableOn
      hv.integrableOn.locallyIntegrableOn hMu0 hMv0 hMu hMv).trans_lt ?_
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.totalVariationOn_lt_top,
       ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.totalVariationOn_lt_top⟩
  exact TauCeti.memBV_iff.mpr ⟨hint, hvar⟩

/-- **Submultiplicative `BV ∩ L^∞` Banach-algebra product variation bridge.** If `u, v ∈ MemBV μ Ω`
with `|u| ≤ M_u` and `|v| ≤ M_v` a.e. on `Ω` (`0 ≤ M_u, M_v`), then `u * v ∈ MemBV μ Ω`, its
real variation obeys the Leibniz bound `|D(u v)|(Ω) ≤ M_u |Dv|(Ω) + M_v |Du|(Ω)`, and the
`L^∞ + TV` Banach-algebra norm is exact-constant submultiplicative:
`M_u M_v + |D(u v)|(Ω) ≤ (M_u + |Du|(Ω)) (M_v + |Dv|(Ω))`. -/
theorem bvProduct_variation_le_banachAlgebra {u v : E → ℝ}
    (hu : TauCeti.MemBV μ Ω u) (hv : TauCeti.MemBV μ Ω v)
    {M_u M_v : ℝ} (hMu0 : 0 ≤ M_u) (hMv0 : 0 ≤ M_v)
    (hMu : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ M_u) (hMv : ∀ᵐ x ∂μ.restrict Ω, |v x| ≤ M_v) :
    TauCeti.MemBV μ Ω (u * v) ∧
      (TauCeti.totalVariationOn μ Ω (u * v)).toReal ≤
        M_u * (TauCeti.totalVariationOn μ Ω v).toReal +
          M_v * (TauCeti.totalVariationOn μ Ω u).toReal ∧
      M_u * M_v + (TauCeti.totalVariationOn μ Ω (u * v)).toReal ≤
        (M_u + (TauCeti.totalVariationOn μ Ω u).toReal) *
          (M_v + (TauCeti.totalVariationOn μ Ω v).toReal) := by
  have huv := memBV_mul_of_ae_abs_le hu hv hMu0 hMv0 hMu hMv
  have h1 : ENNReal.ofReal M_u * TauCeti.totalVariationOn μ Ω v ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.totalVariationOn_lt_top.ne
  have h2 : ENNReal.ofReal M_v * TauCeti.totalVariationOn μ Ω u ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.totalVariationOn_lt_top.ne
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)
    (totalVariationOn_mul_le_of_ae_abs_le hu.integrableOn.locallyIntegrableOn
      hv.integrableOn.locallyIntegrableOn hMu0 hMv0 hMu hMv)
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hMu0, ENNReal.toReal_ofReal hMv0] at htr
  refine ⟨huv, htr, ?_⟩
  nlinarith [ENNReal.toReal_nonneg (a := TauCeti.totalVariationOn μ Ω u),
    ENNReal.toReal_nonneg (a := TauCeti.totalVariationOn μ Ω v)]

/-- **One-dimensional `BoundedVariationFun`-to-distributional bridge.** Any element
`f : BoundedVariationFun ℝ ℝ` has distributional variation on every open `Ω ⊆ ℝ` bounded by its
Banach-algebra variation: `totalVariationOn volume Ω f ≤ ENNReal.ofReal f.variation`. -/
theorem boundedVariationFun_totalVariationOn_le (f : BoundedVariationFun ℝ ℝ) (Ω : Opens ℝ) :
    TauCeti.totalVariationOn volume Ω f ≤ ENNReal.ofReal f.variation := by
  rw [f.boundedVariationOn.totalVariationOn_eq_variation_vectorMeasure Ω,
    BoundedVariationFun.ofReal_variation]
  exact (measure_mono (subset_univ (Ω : Set ℝ))).trans
    f.boundedVariationOn.variation_vectorMeasure_univ_le

/-- **Product bridge between `BoundedVariationFun ℝ ℝ` and distributional variation.** For
`f, g : BoundedVariationFun ℝ ℝ` and any open `Ω ⊆ ℝ`,
`totalVariationOn volume Ω (f * g) ≤ ENNReal.ofReal (f.supNorm * g.variation + ...)` . -/
theorem boundedVariationFun_mul_totalVariationOn_le (f g : BoundedVariationFun ℝ ℝ)
    (Ω : Opens ℝ) :
    TauCeti.totalVariationOn volume Ω (⇑(f * g)) ≤
      ENNReal.ofReal (f.supNorm * g.variation + g.supNorm * f.variation) :=
  (boundedVariationFun_totalVariationOn_le (f * g) Ω).trans
    (ENNReal.ofReal_le_ofReal (BoundedVariationFun.variation_mul_le f g))

end ProductAlgebra

/-! ### Section 2: Lipschitz Composition Stability and Clamped Chain Rules -/

section LipschitzComposition

variable {α : Type*} [LinearOrder α]

/-- Functorial postcomposition of a classical `BoundedVariationFun α E` with a globally
`K`-Lipschitz map `Φ : E → F`. -/
@[expose] def bvCompLipschitzFun {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Φ : E → F) {K : ℝ≥0} (hΦ : LipschitzWith K Φ) (f : BoundedVariationFun α E) :
    BoundedVariationFun α F :=
  ⟨Φ ∘ ⇑f, hΦ.comp_boundedVariationOn f.boundedVariationOn⟩

/-- Pointwise evaluation of `bvCompLipschitzFun`. -/
@[simp]
theorem bvCompLipschitzFun_apply {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (Φ : E → F) {K : ℝ≥0} (hΦ : LipschitzWith K Φ) (f : BoundedVariationFun α E) (x : α) :
    bvCompLipschitzFun Φ hΦ f x = Φ (f x) :=
  rfl

/-- Global variation stability for `bvCompLipschitzFun`:
`(bvCompLipschitzFun Φ hΦ f).variation ≤ K * f.variation`. -/
theorem variation_bvCompLipschitzFun_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (Φ : E → F) {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (f : BoundedVariationFun α E) :
    (bvCompLipschitzFun Φ hΦ f).variation ≤ (K : ℝ) * f.variation := by
  have hev : eVariationOn (⇑(bvCompLipschitzFun Φ hΦ f)) univ ≤
      (K : ℝ≥0∞) * eVariationOn f univ :=
    hΦ.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ f _)
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top f.boundedVariationOn) hev
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ← BoundedVariationFun.variation_def,
    ← BoundedVariationFun.variation_def] at htr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- Postcomposition of `TauCeti.BV μ Ω` by a `K`-Lipschitz scalar map `Φ : ℝ → ℝ` with
`Φ 0 = 0`. -/
def bvCompLipschitz (Φ : ℝ → ℝ) {K : ℝ≥0} (hΦ : LipschitzWith K Φ) (hΦ0 : Φ 0 = 0)
    (u : TauCeti.BV μ Ω) : TauCeti.BV μ Ω :=
  TauCeti.BV.ofFunction (Φ ∘ u) (u.memBV.comp_lipschitz hΦ hΦ0)

/-- Almost-everywhere evaluation formula for `bvCompLipschitz`. -/
theorem coeFn_bvCompLipschitz_ae (Φ : ℝ → ℝ) {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (hΦ0 : Φ 0 = 0) (u : TauCeti.BV μ Ω) :
    (bvCompLipschitz Φ hΦ hΦ0 u : E → ℝ) =ᵐ[μ.restrict Ω] Φ ∘ u :=
  TauCeti.BV.coeFn_ofFunction _ _

/-- **Lipschitz composition stability in `TauCeti.BV μ Ω`.** For any `K`-Lipschitz `Φ : ℝ → ℝ`
with `Φ 0 = 0` and `u : TauCeti.BV μ Ω`, both the extended and real total variations obey
`TV(Φ ∘ u) ≤ Lip(Φ) · TV(u)`. -/
theorem lipschitzComp_bv_variation_le (Φ : ℝ → ℝ) {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (hΦ0 : Φ 0 = 0) (u : TauCeti.BV μ Ω) :
    TauCeti.totalVariationOn μ Ω (bvCompLipschitz Φ hΦ hΦ0 u) ≤
        (K : ℝ≥0∞) * TauCeti.totalVariationOn μ Ω u ∧
      (TauCeti.totalVariationOn μ Ω (bvCompLipschitz Φ hΦ hΦ0 u)).toReal ≤
        (K : ℝ) * (TauCeti.totalVariationOn μ Ω u).toReal := by
  have hev : TauCeti.totalVariationOn μ Ω (bvCompLipschitz Φ hΦ hΦ0 u) ≤
      (K : ℝ≥0∞) * TauCeti.totalVariationOn μ Ω u := by
    rw [bvCompLipschitz, TauCeti.BV.totalVariationOn_ofFunction]
    exact TauCeti.totalVariationOn_comp_lipschitz_le u.integrableOn.locallyIntegrableOn hΦ
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top u.totalVariationOn_lt_top.ne) hev
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at htr
  exact ⟨hev, htr⟩

/-- **Interval-restricted Lipschitz composition bound.** If `u` is locally integrable on `Ω` with
values a.e. in `[a, b]` (`a ≤ b`) and `Φ : ℝ → ℝ` is `K`-Lipschitz on `[a, b]`, then
`|D(Φ ∘ u)|(Ω) ≤ K · |Du|(Ω)` without requiring global Lipschitz continuity of `Φ`. -/
theorem totalVariationOn_comp_lipschitzOn_Icc_le {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    {a b : ℝ} (hab : a ≤ b) {Φ : ℝ → ℝ} {K : ℝ≥0} (hΦ : LipschitzOnWith K Φ (Icc a b))
    (hu_mem : ∀ᵐ x ∂μ.restrict Ω, u x ∈ Icc a b) :
    TauCeti.totalVariationOn μ Ω (Φ ∘ u) ≤ (K : ℝ≥0∞) * TauCeti.totalVariationOn μ Ω u := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min t b)
  let Φc : ℝ → ℝ := Φ ∘ clamp
  have hclamp_mem (t : ℝ) : clamp t ∈ Icc a b :=
    ⟨le_max_left a _, max_le hab (min_le_right _ _)⟩
  have hclamp_lip : LipschitzWith 1 clamp :=
    (LipschitzWith.id.min_const b).const_max a
  have hΦc_lip : LipschitzWith K Φc := by
    rw [← lipschitzOnWith_univ]
    simpa [Φc] using (hΦ.comp (hclamp_lip.lipschitzOnWith (s := univ)) fun x _ ↦ hclamp_mem x)
  have hae : Φc ∘ u =ᵐ[μ.restrict Ω] Φ ∘ u := by
    filter_upwards [hu_mem] with x hx
    simp only [Function.comp_apply, Φc, clamp, min_eq_left hx.2, max_eq_right hx.1]
  rw [← TauCeti.totalVariationOn_congr_ae hae]
  exact TauCeti.totalVariationOn_comp_lipschitz_le hu hΦc_lip

end LipschitzComposition

/-! ### Section 3: Reciprocal and Quotient Variation Bounds for Uniformly Separated Functions -/

section ReciprocalVariation

private def invTrunc (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then t / δ ^ 2 else t⁻¹

private lemma invTrunc_eq_inv_of_le_abs {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ |t|) :
    invTrunc δ t = t⁻¹ := by
  dsimp [invTrunc]
  split_ifs with h
  · have hEq : |t| = δ := le_antisymm h ht
    rcases abs_eq hδ.le |>.mp hEq with rfl | rfl
    · field_simp [hδ.ne']
    · field_simp [hδ.ne']
  · rfl

private lemma invTrunc_eq_div_of_abs_le {δ t : ℝ} (ht : |t| ≤ δ) :
    invTrunc δ t = t / δ ^ 2 := by
  simp [invTrunc, ht]

private lemma abs_invTrunc_sub_le_of_le_abs {δ a b : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (ha : δ ≤ |a|) (hb : δ ≤ |b|) :
    |invTrunc δ b - invTrunc δ a| ≤ (δ ^ 2)⁻¹ * (b - a) := by
  have ha0 : a ≠ 0 := abs_pos.mp (hδ.trans_le ha)
  have hb0 : b ≠ 0 := abs_pos.mp (hδ.trans_le hb)
  have hab_pos : 0 < |a * b| := by
    rw [abs_mul]
    exact mul_pos (hδ.trans_le ha) (hδ.trans_le hb)
  have hsq : δ ^ 2 ≤ |a * b| := by
    rw [sq, abs_mul]
    exact mul_le_mul ha hb hδ.le (abs_nonneg a)
  rw [invTrunc_eq_inv_of_le_abs hδ ha, invTrunc_eq_inv_of_le_abs hδ hb,
    show b⁻¹ - a⁻¹ = (a - b) / (a * b) by field_simp [ha0, hb0],
    abs_div, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, div_le_iff₀ hab_pos]
  calc b - a = (δ ^ 2)⁻¹ * (b - a) * δ ^ 2 := by field_simp [hδ.ne']
    _ ≤ (δ ^ 2)⁻¹ * (b - a) * |a * b| :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) (sub_nonneg.mpr hab))

private lemma abs_invTrunc_sub_le_of_abs_le {δ a b : ℝ} (hab : a ≤ b)
    (ha : |a| ≤ δ) (hb : |b| ≤ δ) :
    |invTrunc δ b - invTrunc δ a| ≤ (δ ^ 2)⁻¹ * (b - a) := by
  rw [invTrunc_eq_div_of_abs_le ha, invTrunc_eq_div_of_abs_le hb,
    show b / δ ^ 2 - a / δ ^ 2 = (δ ^ 2)⁻¹ * (b - a) by ring,
    abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab))]

private lemma lipschitzWith_invTrunc {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal ((δ ^ 2)⁻¹)) (invTrunc δ) := by
  have hK0 : 0 ≤ (δ ^ 2)⁻¹ := by positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hK0]
  have hstep : ∀ a b : ℝ, a ≤ b → |invTrunc δ b - invTrunc δ a| ≤ (δ ^ 2)⁻¹ * (b - a) := by
    intro a b hab
    by_cases ha : |a| ≤ δ
    · by_cases hb : |b| ≤ δ
      · exact abs_invTrunc_sub_le_of_abs_le hab ha hb
      · have hb_gt : δ < b := by
          have hba : -δ ≤ b := (abs_le.mp ha).1.trans hab
          by_contra hle
          exact hb (abs_le.mpr ⟨hba, not_lt.mp hle⟩)
        have h1 := abs_invTrunc_sub_le_of_abs_le (abs_le.mp ha).2 ha (by rw [abs_of_pos hδ])
        have h2 := abs_invTrunc_sub_le_of_le_abs hδ hb_gt.le (by rw [abs_of_pos hδ])
          (by rw [abs_of_pos (hδ.trans hb_gt)]; exact hb_gt.le)
        calc |invTrunc δ b - invTrunc δ a|
            = |(invTrunc δ b - invTrunc δ δ) + (invTrunc δ δ - invTrunc δ a)| := by ring_nf
          _ ≤ |invTrunc δ b - invTrunc δ δ| + |invTrunc δ δ - invTrunc δ a| := abs_add_le _ _
          _ ≤ (δ ^ 2)⁻¹ * (b - δ) + (δ ^ 2)⁻¹ * (δ - a) := add_le_add h2 h1
          _ = (δ ^ 2)⁻¹ * (b - a) := by ring
    · by_cases hb : |b| ≤ δ
      · have ha_lt : a < -δ := by
          have hab' : a ≤ δ := hab.trans (abs_le.mp hb).2
          by_contra hge
          exact ha (abs_le.mpr ⟨not_lt.mp hge, hab'⟩)
        have h1 := abs_invTrunc_sub_le_of_le_abs hδ ha_lt.le
          (by rw [abs_of_neg (ha_lt.trans (neg_lt_zero.mpr hδ))]; linarith)
          (by rw [abs_neg, abs_of_pos hδ])
        have h2 := abs_invTrunc_sub_le_of_abs_le (abs_le.mp hb).1
          (by rw [abs_neg, abs_of_pos hδ]) hb
        calc |invTrunc δ b - invTrunc δ a|
            = |(invTrunc δ b - invTrunc δ (-δ)) + (invTrunc δ (-δ) - invTrunc δ a)| := by
                ring_nf
          _ ≤ |invTrunc δ b - invTrunc δ (-δ)| + |invTrunc δ (-δ) - invTrunc δ a| :=
                abs_add_le _ _
          _ ≤ (δ ^ 2)⁻¹ * (b - (-δ)) + (δ ^ 2)⁻¹ * (-δ - a) := add_le_add h2 h1
          _ = (δ ^ 2)⁻¹ * (b - a) := by ring
      · exact abs_invTrunc_sub_le_of_le_abs hδ hab (le_of_not_ge ha) (le_of_not_ge hb)
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (invTrunc δ x) (invTrunc δ y),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hstep x y hxy
  · rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep y x hyx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- **Distributional reciprocal variation bound for uniformly separated functions.** If `u` is
locally integrable on `Ω` and `0 < δ ≤ |u x|` `μ.restrict Ω`-a.e., then
`|D(u⁻¹)|(Ω) ≤ δ⁻² · |Du|(Ω)` (even if `u` changes sign across jumps). -/
theorem bvInverse_variation_bound_awayFromZero {u : E → ℝ} (hu : LocallyIntegrableOn u Ω μ)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᵐ x ∂μ.restrict Ω, δ ≤ |u x|) :
    TauCeti.totalVariationOn μ Ω (fun x ↦ (u x)⁻¹) ≤
      ENNReal.ofReal ((δ ^ 2)⁻¹) * TauCeti.totalVariationOn μ Ω u := by
  have hae : (fun x ↦ invTrunc δ (u x)) =ᵐ[μ.restrict Ω] fun x ↦ (u x)⁻¹ :=
    hsep.mono fun x hx ↦ invTrunc_eq_inv_of_le_abs hδ hx
  rw [← TauCeti.totalVariationOn_congr_ae hae]
  have hcomp := TauCeti.totalVariationOn_comp_lipschitz_le hu (lipschitzWith_invTrunc hδ)
  have hcoe : ((Real.toNNReal ((δ ^ 2)⁻¹) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((δ ^ 2)⁻¹) := rfl
  rwa [hcoe] at hcomp

/-- **`MemBV` closure for reciprocals of uniformly separated functions on finite-measure
domains.** -/
theorem memBV_inv_of_awayFromZero {u : E → ℝ} (hu : TauCeti.MemBV μ Ω u)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ᵐ x ∂μ.restrict Ω, δ ≤ |u x|) (hfin : μ Ω ≠ ∞) :
    TauCeti.MemBV μ Ω (fun x ↦ (u x)⁻¹) := by
  have hvar : TauCeti.totalVariationOn μ Ω (fun x ↦ (u x)⁻¹) < ∞ :=
    (bvInverse_variation_bound_awayFromZero hu.integrableOn.locallyIntegrableOn hδ hsep).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.totalVariationOn_lt_top)
  have hint : IntegrableOn (fun x ↦ (u x)⁻¹) Ω μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ (u x)⁻¹) (μ.restrict Ω) :=
      hu.integrableOn.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable
    have hbdd : ∀ᵐ x ∂μ.restrict Ω, ‖(u x)⁻¹‖ ≤ δ⁻¹ :=
      hsep.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_inv]
        exact inv_anti₀ hδ hx
    have hfin_r : IsFiniteMeasure (μ.restrict Ω) :=
      ⟨lt_top_iff_ne_top.mpr (by simpa [Measure.restrict_apply_univ] using hfin)⟩
    exact (memLp_top_of_bound hmeas δ⁻¹ hbdd).integrable le_top
  exact TauCeti.memBV_iff.mpr ⟨hint, hvar⟩

/-- **Wiener–BV reciprocal bound in `BoundedVariationFun α D`.** Over any normed division ring
`D`, if `0 < δ ≤ ‖f x‖` everywhere, then `f` is a unit in `BoundedVariationFun α D` with
`(Ring.inverse f).variation ≤ δ⁻² · f.variation`. -/
theorem bvFunInverse_variation_bound_awayFromZero {α D : Type*} [LinearOrder α]
    [NormedDivisionRing D] {f : BoundedVariationFun α D} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x, δ ≤ ‖f x‖) :
    IsUnit f ∧
      ∃ U : (BoundedVariationFun α D)ˣ,
        (U : BoundedVariationFun α D) = f ∧
          (↑U⁻¹ : BoundedVariationFun α D).variation ≤ (δ ^ 2)⁻¹ * f.variation := by
  have hne : ∀ x, f x ≠ 0 := fun x ↦ norm_pos_iff.mp (hδ.trans_le (hsep x))
  let u : α → Dˣ := fun x ↦ Units.mk0 (f x) (hne x)
  have hu : ∀ x, (u x : D) = f x := fun _ ↦ rfl
  have hM : ∀ x, ‖(↑(u x)⁻¹ : D)‖ ≤ δ⁻¹ := fun x ↦ by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv]
    exact inv_anti₀ hδ (hsep x)
  let U := BoundedVariationFun.unitOfPointwise f u hu hM
  refine ⟨U.isUnit, U, rfl, ?_⟩
  have hvar : (↑U⁻¹ : BoundedVariationFun α D).variation ≤ (δ⁻¹) ^ 2 * f.variation := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.boundedVariationOn)
      (eVariationOn_units_inv_le (s := univ) (fun x _ ↦ hu x) (fun x _ ↦ hM x))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg δ⁻¹),
      ← BoundedVariationFun.variation_def] at htr
    have hinv_coe : (⇑(↑U⁻¹ : BoundedVariationFun α D) : α → D) = fun x ↦ (↑(u x)⁻¹ : D) := rfl
    rwa [BoundedVariationFun.variation_def, hinv_coe]
  simpa only [inv_pow] using hvar

/-- **Quotient variation bound for uniformly separated denominators.** If `u, v` are locally
integrable on `Ω` with `|u| ≤ M` and `0 < δ ≤ |v|` a.e. on `Ω`, then
`|D(u / v)|(Ω) ≤ δ⁻¹ |Du|(Ω) + M δ⁻² |Dv|(Ω)`. -/
theorem bv_div_variation_le_awayFromZero {u v : E → ℝ}
    (hu : LocallyIntegrableOn u Ω μ) (hv : LocallyIntegrableOn v Ω μ)
    {M δ : ℝ} (hM0 : 0 ≤ M) (hδ : 0 < δ)
    (hMu : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ M) (hsep : ∀ᵐ x ∂μ.restrict Ω, δ ≤ |v x|) :
    TauCeti.totalVariationOn μ Ω (fun x ↦ u x / v x) ≤
      ENNReal.ofReal δ⁻¹ * TauCeti.totalVariationOn μ Ω u +
        ENNReal.ofReal (M * (δ ^ 2)⁻¹) * TauCeti.totalVariationOn μ Ω v := by
  have hv_inv_loc : LocallyIntegrableOn (fun x ↦ (v x)⁻¹) Ω μ := by
    have hae : (fun x ↦ invTrunc δ (v x)) =ᵐ[μ.restrict Ω] fun x ↦ (v x)⁻¹ :=
      hsep.mono fun x hx ↦ invTrunc_eq_inv_of_le_abs hδ hx
    exact (hv.comp_lipschitz (lipschitzWith_invTrunc hδ)).congr hae
  have hv_inv_bdd : ∀ᵐ x ∂μ.restrict Ω, |(v x)⁻¹| ≤ δ⁻¹ :=
    hsep.mono fun x hx ↦ by rw [abs_inv]; exact inv_anti₀ hδ hx
  have hmul := totalVariationOn_mul_le_of_ae_abs_le hu hv_inv_loc hM0 (inv_nonneg.mpr hδ.le)
    hMu hv_inv_bdd
  have hinv := bvInverse_variation_bound_awayFromZero hv hδ hsep
  have hdiv_eq : (fun x ↦ u x / v x) = u * fun x ↦ (v x)⁻¹ := by
    ext x; simp [div_eq_mul_inv]
  rw [hdiv_eq]
  refine hmul.trans ?_
  rw [add_comm]
  refine add_le_add_right ?_ _
  calc
    ENNReal.ofReal M * TauCeti.totalVariationOn μ Ω (fun x ↦ (v x)⁻¹) ≤
        ENNReal.ofReal M * (ENNReal.ofReal (δ ^ 2)⁻¹ * TauCeti.totalVariationOn μ Ω v) := by
      gcongr
    _ = ENNReal.ofReal (M * (δ ^ 2)⁻¹) * TauCeti.totalVariationOn μ Ω v := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hM0]

end ReciprocalVariation

/-! ### Section 4: Coarea Equivalence of Isoperimetric, `BV`, and `W^{1,1}` Inequalities -/

section IsoperimetricSobolevBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Coarea equivalence between isoperimetric, `BV`, and `W^{1,1}` Gagliardo–Nirenberg
inequalities.** For any additive Haar measure `μ` on a finite-dimensional real inner product space
`E`, any exponent `1 ≤ p < ∞` (`p : ℝ≥0`, `1 ≤ p`), and any constant `K : ℝ≥0`, the following three
statements are equivalent:
1. *(Isoperimetric)* `μ(s)^(1/p) ≤ K · P(s; E)` for every null-measurable `s` with `μ(s) < ∞`;
2. *(BV Sobolev)* `‖u‖_p ≤ K · |Du|(E)` for every `u ∈ L¹(μ)`;
3. *(`W^{1,1}` Sobolev)* `‖u‖_p ≤ K · ‖∇u‖_1` for every `u ∈ W^{1,1}(E)`. -/
theorem isoperimetric_coarea_sobolev_one_bridge {p K : ℝ≥0} (hp : 1 ≤ p) :
    List.TFAE
      [∀ s : Set E, NullMeasurableSet s μ → μ s ≠ ∞ →
          μ s ^ (1 / (p : ℝ)) ≤ (K : ℝ≥0∞) * TauCeti.perimeter μ ⊤ s,
       ∀ u : E → ℝ, Integrable u μ →
          eLpNorm u p μ ≤ (K : ℝ≥0∞) * TauCeti.totalVariationOn μ ⊤ u,
       ∀ u : TauCeti.W1p μ ⊤ 1,
          eLpNorm (TauCeti.W1p.value u) p (μ.restrict (⊤ : Opens E)) ≤
            (K : ℝ≥0∞) * eLpNorm (TauCeti.W1p.gradient u) 1 (μ.restrict (⊤ : Opens E))] := by
  have hp1 : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hp0 : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  tfae_have 1 → 2 := by
    intro hIso u hu
    have hlayer := TauCeti.eLpNorm_le_lintegral_measure_norm_gt hu.aestronglyMeasurable hp1
      ENNReal.coe_ne_top
    have hlevel (t : ℝ) (ht : 0 < t) :
        μ {x | t < ‖u x‖} ^ (1 / (p : ℝ)) ≤
          (K : ℝ≥0∞) * TauCeti.perimeter μ ⊤ {x | t < ‖u x‖} := by
      refine hIso _ (nullMeasurableSet_lt aemeasurable_const hu.norm.aemeasurable) ?_
      exact (hu.norm.measure_gt_lt_top ht).ne
    have hvar : TauCeti.totalVariationOn μ ⊤ (fun x ↦ ‖u x‖) ≤
        TauCeti.totalVariationOn μ ⊤ u := by
      simpa only [Function.comp_def, ENNReal.coe_one, one_mul] using
        TauCeti.totalVariationOn_comp_lipschitz_le (hu.locallyIntegrable.locallyIntegrableOn ⊤)
          (lipschitzWith_one_norm : LipschitzWith 1 (norm : ℝ → ℝ))
    calc
      eLpNorm u p μ ≤ ∫⁻ t in Ioi (0 : ℝ), μ {x | t < ‖u x‖} ^ (1 / (p : ℝ)) := by
        simpa using hlayer
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), (K : ℝ≥0∞) * TauCeti.perimeter μ ⊤ {x | t < ‖u x‖} :=
        setLIntegral_mono' measurableSet_Ioi hlevel
      _ = (K : ℝ≥0∞) * ∫⁻ t in Ioi (0 : ℝ), TauCeti.perimeter μ ⊤ {x | t < ‖u x‖} :=
        lintegral_const_mul' (K : ℝ≥0∞) _ ENNReal.coe_ne_top
      _ ≤ (K : ℝ≥0∞) * ∫⁻ t : ℝ, TauCeti.perimeter μ ⊤ {x | t < ‖u x‖} :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
      _ = (K : ℝ≥0∞) * TauCeti.totalVariationOn μ ⊤ (fun x ↦ ‖u x‖) := by
        rw [TauCeti.totalVariationOn_eq_lintegral_perimeter
          (hu.norm.locallyIntegrable.locallyIntegrableOn ⊤)]
      _ ≤ (K : ℝ≥0∞) * TauCeti.totalVariationOn μ ⊤ u := by gcongr
  tfae_have 2 → 3 := by
    intro hBV u
    have hu_int : Integrable (TauCeti.W1p.value u : E → ℝ) μ :=
      memLp_one_iff_integrable.mp (TauCeti.W1p.memLp_value u)
    have hw := (TauCeti.W1p.hasWeakFDerivOn u).totalVariationOn_eq_setLIntegral_enorm
    have hgrad_eq : TauCeti.totalVariationOn μ ⊤ (TauCeti.W1p.value u) =
        eLpNorm (TauCeti.W1p.gradient u) 1 (μ.restrict (⊤ : Opens E)) := by
      rw [hw, eLpNorm_one_eq_lintegral_eNorm
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u))]
      refine setLIntegral_congr_fun MeasurableSet.univ fun x _ ↦ ?_
      rw [← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]
    have hres : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
      rw [Opens.coe_top, Measure.restrict_univ]
    rw [congrArg (fun ν ↦ eLpNorm (TauCeti.W1p.value u : E → ℝ) p ν) hres, ← hgrad_eq]
    exact hBV (TauCeti.W1p.value u) hu_int
  tfae_have 3 → 1 := by
    intro hW s hs hμs
    -- Step 1: approximate `s.indicator 1` strictly in `L¹` and total variation by `C_c^∞` maps.
    have hint : Integrable (s.indicator (1 : E → ℝ)) μ :=
      (integrable_indicator_iff₀ hs).mpr (integrableOn_const hμs)
    obtain ⟨w, hw_prop, hw_L1, hw_tv⟩ := hint.exists_contDiff_hasCompactSupport_strict_approximation
    -- Step 2: apply the `W^{1,1}` Sobolev inequality to each smooth approximant `w n`.
    have hbound (n : ℕ) : eLpNorm (w n) p μ ≤ (K : ℝ≥0∞) * TauCeti.totalVariationOn μ ⊤ (w n) := by
      have hw1 : ContDiff ℝ 1 (w n) := (hw_prop n).1.of_le (by simp)
      obtain ⟨v, hv_val, hv_grad, -, -⟩ :=
        TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := μ) (p := 1)
          hw1 (hw_prop n).2
      have hv_in := hW v
      have hres : μ.restrict ((⊤ : Opens E) : Set E) = μ := by
        rw [Opens.coe_top, Measure.restrict_univ]
      have hval_norm : eLpNorm (TauCeti.W1p.value v) p (μ.restrict (⊤ : Opens E)) =
          eLpNorm (w n) p μ :=
        (congrArg (fun ν ↦ eLpNorm (TauCeti.W1p.value v : E → ℝ) p ν) hres).trans
          (eLpNorm_congr_ae hv_val)
      have hgrad_norm : eLpNorm (TauCeti.W1p.gradient v) 1 (μ.restrict (⊤ : Opens E)) =
          TauCeti.totalVariationOn μ ⊤ (w n) := by
        have hgrad_m : eLpNorm (TauCeti.W1p.gradient v) 1 (μ.restrict (⊤ : Opens E)) =
            eLpNorm (gradient (w n)) 1 μ :=
          (congrArg (fun ν ↦ eLpNorm (TauCeti.W1p.gradient v : E → E) 1 ν) hres).trans
            (eLpNorm_congr_ae hv_grad)
        rw [hgrad_m, eLpNorm_one_eq_lintegral_eNorm
            ((hw1.continuous_gradient one_ne_zero).aestronglyMeasurable),
          hw1.locallyLipschitz.locallyLipschitzOn.totalVariationOn_eq_setLIntegral_enorm_fderiv]
        rw [Opens.coe_top, Measure.restrict_univ]
        refine lintegral_congr fun x ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, TauCeti.norm_gradient_eq_norm_fderiv]
      rwa [hval_norm, hgrad_norm] at hv_in
    -- Step 3: extract an a.e.-convergent subsequence and pass to the limit via Fatou's lemma.
    have hdiff_meas (n : ℕ) : AEStronglyMeasurable (w n - s.indicator (1 : E → ℝ)) μ :=
      (hw_prop n).1.continuous.aestronglyMeasurable.sub hint.aestronglyMeasurable
    have heLp1 : Tendsto (fun n ↦ eLpNorm (w n - s.indicator (1 : E → ℝ)) 1 μ) atTop (𝓝 0) := by
      refine hw_L1.congr fun n ↦ ?_
      rw [eLpNorm_one_eq_lintegral_eNorm (hdiff_meas n)]
      rfl
    obtain ⟨ns, hns_mono, hae⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero heLp1).exists_seq_tendsto_ae
    have hlim_rhs : Tendsto (fun n ↦ (K : ℝ≥0∞) * TauCeti.totalVariationOn μ ⊤ (w (ns n)))
        atTop (𝓝 ((K : ℝ≥0∞) * TauCeti.perimeter μ ⊤ s)) := by
      rw [TauCeti.perimeter_def]
      exact ENNReal.Tendsto.const_mul (hw_tv.comp hns_mono.tendsto_atTop)
        (Or.inr ENNReal.coe_ne_top)
    have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := (p : ℝ≥0∞))
      (fun n ↦ (hw_prop (ns n)).1.continuous.aestronglyMeasurable)
      (s.indicator (1 : E → ℝ)) hint.aestronglyMeasurable hae
    have hind_norm : eLpNorm (s.indicator (1 : E → ℝ)) p μ = μ s ^ (1 / (p : ℝ)) := by
      rw [show s.indicator (1 : E → ℝ) = s.indicator (fun _ ↦ (1 : ℝ)) from rfl]
      simpa [one_div] using
        eLpNorm_indicator_const (μ := μ) (c := (1 : ℝ)) hs hp0 ENNReal.coe_ne_top
    rw [hind_norm] at hfatou
    exact hfatou.trans ((liminf_le_liminf (.of_forall fun n ↦ hbound (ns n))).trans_eq
      hlim_rhs.liminf_eq)
  tfae_finish

/-- **Sharp-constant realization of the isoperimetric–`BV`–`W^{1,1}` bridge.** In dimension
`n ≥ 2` with `p = n / (n - 1)` (`NNReal.HolderConjugate (finrank ℝ E) p`) and Lebesgue `volume`,
the sharp constant `K = (n ω_n^(1/n))⁻¹` satisfies all three inequalities of
`isoperimetric_coarea_sobolev_one_bridge`. -/
theorem sharp_isoperimetric_bv_sobolev_one_bridge {p : ℝ≥0}
    (hp : NNReal.HolderConjugate (finrank ℝ E) p) :
    let K : ℝ≥0 :=
      (Real.toNNReal ((finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹))⁻¹
    (∀ s : Set E, NullMeasurableSet s volume → volume s ≠ ∞ →
        volume s ^ (1 / (p : ℝ)) ≤ (K : ℝ≥0∞) * TauCeti.perimeter volume ⊤ s) ∧
      (∀ u : E → ℝ, Integrable u volume →
        eLpNorm u p volume ≤ (K : ℝ≥0∞) * TauCeti.totalVariationOn volume ⊤ u) ∧
      (∀ u : TauCeti.W1p volume ⊤ 1,
        eLpNorm (TauCeti.W1p.value u) p ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) ≤
          (K : ℝ≥0∞) * eLpNorm (TauCeti.W1p.gradient u) 1
            ((volume : Measure E).restrict ((⊤ : Opens E) : Set E))) := by
  let C : ℝ := (finrank ℝ E : ℝ) * volume.real (ball (0 : E) 1) ^ (finrank ℝ E : ℝ)⁻¹
  let K : ℝ≥0 := (Real.toNNReal C)⁻¹
  have hn_pos : 0 < (finrank ℝ E : ℝ) := by exact_mod_cast hp.pos
  have hball_pos : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume (nonempty_ball.mpr one_pos)).ne'
      isBounded_ball.measure_lt_top.ne
  have hC_pos : 0 < C := by positivity
  have hK_coe : (K : ℝ≥0∞) = (ENNReal.ofReal C)⁻¹ := by
    rw [show K = (Real.toNNReal C)⁻¹ from rfl, ENNReal.coe_inv (Real.toNNReal_pos.mpr hC_pos).ne']
    rfl
  have hBV : ∀ u : E → ℝ, Integrable u volume →
      eLpNorm u p volume ≤ (K : ℝ≥0∞) * TauCeti.totalVariationOn volume ⊤ u := fun u hu ↦ by
    rw [hK_coe]
    exact TauCeti.eLpNorm_le_inv_mul_totalVariationOn hu hp
  have hp1 : 1 ≤ p := hp.symm.lt.le
  have htfae := isoperimetric_coarea_sobolev_one_bridge (μ := (volume : Measure E)) (K := K) hp1
  exact ⟨(htfae.out 2 1).mp hBV, hBV, (htfae.out 2 3).mp hBV⟩

end IsoperimetricSobolevBridge

/-! ### Section 5: Non-Vacuity Check -/

section NonVacuityWitnesses

-- Non-vacuity check for `BV` products, Lipschitz composition, and uniformly separated reciprocals
-- via `u(x) = 1 + max 0 (min x 1)` on `Ω = (0, 1)` and `f(x) = 1 + (1 + x^2)⁻¹` in `BV(ℝ, ℝ)`.
example :
    let u : ℝ → ℝ := fun x ↦ 1 + max 0 (min x 1)
    let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
    TauCeti.MemBV volume Ω u ∧
      TauCeti.totalVariationOn volume Ω (fun x ↦ (u x)⁻¹) ≤
        ENNReal.ofReal ((1 ^ 2 : ℝ)⁻¹) * TauCeti.totalVariationOn volume Ω u ∧
      IsUnit BoundedVariationFun.shiftedInvOneAddSqBV ∧
      ∃ U : (BoundedVariationFun ℝ ℝ)ˣ,
        (U : BoundedVariationFun ℝ ℝ) = BoundedVariationFun.shiftedInvOneAddSqBV ∧
          (↑U⁻¹ : BoundedVariationFun ℝ ℝ).variation ≤
            ((1 : ℝ) ^ 2)⁻¹ * BoundedVariationFun.shiftedInvOneAddSqBV.variation := by
  let u : ℝ → ℝ := fun x ↦ 1 + max 0 (min x 1)
  let Ω : Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  have hu_cont : Continuous u :=
    continuous_const.add (continuous_const.max (continuous_id.min continuous_const))
  have hu_int : IntegrableOn u Ω volume := by
    have hbdd : ∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ 2 := ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      have h0 : 0 ≤ max (0 : ℝ) (min x 1) := le_max_left 0 _
      have h1 : max (0 : ℝ) (min x 1) ≤ 1 := max_le zero_le_one (min_le_right x 1)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ω : Set ℝ)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      change volume (Ioo (0 : ℝ) 1) < ⊤
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    exact (memLp_top_of_bound hu_cont.aestronglyMeasurable.restrict 2 hbdd).integrable le_top
  have hu_lip_global : LipschitzWith 1 u := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [u, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub]
    exact ((LipschitzWith.id.min_const 1).const_max 0).dist_le_mul x y |> fun h ↦ by
      simpa [Real.dist_eq] using h
  have hu_lip : LocallyLipschitzOn Ω u := hu_lip_global.locallyLipschitz.locallyLipschitzOn
  have hu_tv_lt : TauCeti.totalVariationOn volume Ω u < ∞ := by
    rw [hu_lip.totalVariationOn_eq_setLIntegral_enorm_fderiv]
    refine (setLIntegral_mono' Ω.isOpen.measurableSet (g :=
      fun _ ↦ (1 : ℝ≥0∞)) fun x _ ↦ ?_).trans_lt ?_
    · change ‖fderiv ℝ u x‖ₑ ≤ 1
      simpa [← ofReal_norm] using
        ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hu_lip_global (x₀ := x))
    · rw [setLIntegral_const, one_mul, Opens.coe_mk, Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
  have hu_BV : TauCeti.MemBV volume Ω u := TauCeti.memBV_iff.mpr ⟨hu_int, hu_tv_lt⟩
  have hsep : ∀ᵐ x ∂volume.restrict Ω, (1 : ℝ) ≤ |u x| := by
    refine ae_of_all _ fun x ↦ ?_
    have h0 : 0 ≤ max (0 : ℝ) (min x 1) := le_max_left 0 _
    rw [abs_of_nonneg (by linarith)]; linarith
  have hinv_tv := bvInverse_variation_bound_awayFromZero hu_int.locallyIntegrableOn zero_lt_one hsep
  have hsep_bv : ∀ x : ℝ, (1 : ℝ) ≤ ‖BoundedVariationFun.shiftedInvOneAddSqBV x‖ := fun x ↦ by
    rw [BoundedVariationFun.shiftedInvOneAddSqBV_apply, Real.norm_of_nonneg (by positivity)]
    linarith [inv_nonneg.mpr (by positivity : 0 ≤ 1 + x ^ 2)]
  obtain ⟨his, U, hU_eq, hU_var⟩ :=
    bvFunInverse_variation_bound_awayFromZero one_pos hsep_bv
  exact ⟨hu_BV, hinv_tv, his, U, hU_eq, hU_var⟩

end NonVacuityWitnesses

end PaperLib.Analysis.BoundedVariation

end
