module

public import PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator
public import PaperLib.Analysis.PDE.CaffarelliSilvestre.WeakSolutions
public import PaperLib.Analysis.Sobolev.WeightedSpace.Basic
public import PaperLib.Analysis.Sobolev.WeightedSpace.Local

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

/-!
# Bridge from Weak Weighted Sobolev Solutions to Neumann-Tested Distributional Solutions

General bridge theorems proving that on any open set `U ⊆ ℝ^{N+1}` (`-1 < a`), every genuine weak
`H¹_loc(|x_{N+1}|^a dx)` solution of `L_a u = 0`, supersolution `L_a u ≤ 0`, or weak
surface-measure solution `L_a u = g H^N ⌞ (thinEmbed '' K)` satisfies the corresponding
Neumann-tested (`∂_N φ = 0` on `{x_{N+1} = 0}`) distributional formulation from
`PaperLib.Analysis.PDE.CaffarelliSilvestre.Operator`:

- `IsWeakLaHarmonic.isNeumannDistributionalLaHarmonic`
- `IsWeakLaSupersol.isNeumannDistributionalLaSupersol`
- `SatisfiesWeakSurfaceMeasureLa.satisfiesNeumannSurfaceMeasureLa`
- `not_isWeakLaHarmonic_neg_verticalCoord_sq`: strictness witness separating weak
  `L_a`-supersolutions from weak `L_a`-harmonic functions.

## References

- L. Caffarelli and L. Silvestre, *An Extension Problem Related to the Fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), no. 7–9, 1245–1260,
  `doi:10.1080/03605300600987306`.
- E. B. Fabes, C. E. Kenig, and R. P. Serapioni, *The local regularity of solutions of degenerate
  elliptic equations*, Comm. Partial Differential Equations 7 (1982), no. 1, 77–116,
  `doi:10.1080/03605308208820218`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter Laplacian MeasureTheory Metric Set TauCeti TopologicalSpace WeightedSobolev
open PaperLib.Analysis.PDE (partialDeriv partialDeriv_def partialDeriv_apply partialDeriv_zero
  laplacian_eq_sum_partialDeriv_of_contDiffAt)
open scoped _root_.ContDiff Distributions Gradient InnerProductSpace Topology

section WeakToNeumannBridge

variable {N : ℕ}

private lemma hasDerivAt_comp_splitVec {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (x' : EuclideanSpace ℝ (Fin N)) (t : ℝ) (hu : DifferentiableAt ℝ u (splitVec x' t)) :
    HasDerivAt (fun s : ℝ ↦ u (splitVec x' s))
      (partialDeriv (Fin.last N) u (splitVec x' t)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ splitVec x' s) (EuclideanSpace.single (Fin.last N) 1) t := by
    have hfun : (fun s : ℝ ↦ splitVec x' s) =
        fun s : ℝ ↦ thinEmbed x' + s • EuclideanSpace.single (Fin.last N) 1 := by
      ext s j; exact Fin.lastCases (by simp [thinEmbed_def])
        (fun i ↦ by simp [thinEmbed_def, Fin.castSucc_ne_last]) j
    rw [hfun]
    simpa only [one_smul, id_eq] using
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single (Fin.last N) (1 : ℝ))).const_add
        (thinEmbed x')
  exact hu.hasFDerivAt.comp_hasDerivAt t hline


private lemma abs_le_mul_of_deriv_bound {f f' : ℝ → ℝ} {R C t : ℝ} (hR : 0 ≤ R) (hf0 : f 0 = 0)
    (hderiv : ∀ s ∈ Icc (-R) R, HasDerivAt f (f' s) s)
    (hbound : ∀ s ∈ Icc (-R) R, |f' s| ≤ C) (ht : t ∈ Icc (-R) R) : |f t| ≤ C * |t| := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (-R) R)
    (fun s hs ↦ (hderiv s hs).hasDerivWithinAt) (fun s hs ↦ by simpa using hbound s hs)
    (convex_Icc _ _) ⟨by linarith, hR⟩ ht
  simpa [hf0, Real.norm_eq_abs] using hmv


private lemma isCompact_splitBox (R : ℝ) :
    IsCompact {y : EuclideanSpace ℝ (Fin (N + 1)) |
      ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} := by
  have hEq : {y : EuclideanSpace ℝ (Fin (N + 1)) |
      ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} =
      splitVecCLE '' (closedBall (0 : EuclideanSpace ℝ (Fin N)) R ×ˢ Icc (-R) R) := by
    ext y; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(horizontalProj y, verticalCoord y),
        ⟨by simpa [mem_closedBall_zero_iff] using h1, abs_le.mp h2⟩,
        splitVec_horizontalProj_verticalCoord y⟩,
      fun ⟨⟨_, _⟩, ⟨h1, h2⟩, h⟩ ↦ h ▸ ⟨by simpa [mem_closedBall_zero_iff] using h1,
        by simpa [abs_le] using h2⟩⟩
  rw [hEq]; exact ((isCompact_closedBall 0 R).prod isCompact_Icc).image splitVecCLE.continuous


private lemma integrable_abs_rpow_on_compact {a : ℝ} (ha : -1 < a)
    {K : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hK : IsCompact K) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) K volume := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let R : ℝ := max R₀ 1; have hR0 : 0 ≤ R := by positivity
  have hKsub : K ⊆ {y | ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} := fun y hy ↦ by
    have hnorm : ‖y‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left _ _)
    exact ⟨(norm_horizontalProj_le y).trans hnorm, (abs_verticalCoord_le_norm y).trans hnorm⟩
  have hmeas : AEStronglyMeasurable (K.indicator fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      |verticalCoord x| ^ a) volume :=
    ((continuous_abs.comp continuous_verticalCoord).measurable.pow_const
      a).aestronglyMeasurable.indicator
      hK.measurableSet
  refine (integrable_indicator_iff hK.measurableSet).mp ?_
  refine integrable_of_box_rpow_bound (R := R) (M := 1) ha hR0 hmeas
    (fun x hx ↦ indicator_of_notMem (fun hm ↦ hx (hKsub hm)) _)
    fun x _ _ _ ↦ ?_
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a), one_mul]
  · rw [indicator_of_notMem hxK, norm_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg _) a)


private lemma partialDeriv_eq_inner_gradient {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (_hf : DifferentiableAt ℝ f x) (i : Fin d) :
    partialDeriv i f x = ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  rw [partialDeriv_apply, ← toDual_gradient]
  rfl

private lemma hasCompactSupport_partialDeriv {d : ℕ} (i : Fin d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : HasCompactSupport g) :
    HasCompactSupport (partialDeriv i g) := by
  rw [partialDeriv_def]
  exact HasCompactSupport.comp_left (g := fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦
    L (EuclideanSpace.single i 1)) (hsupp.fderiv ℝ) rfl

private lemma gradient_eq_zero_of_notMem_tsupport {φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} (hx : x ∉ tsupport φ) : gradient φ x = 0 :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).injective <| by
    rw [toDual_gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero]

private lemma integrableOn_weighted_of_memLp {N : ℕ} {a : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hK : IsCompact K)
    [IsFiniteMeasure ((weightedLebesgue fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      |verticalCoord x| ^ a).restrict K)]
    {f : EuclideanSpace ℝ (Fin (N + 1)) → E}
    (hf : MemLp f 2 ((weightedLebesgue fun x ↦ |verticalCoord x| ^ a).restrict K)) :
    IntegrableOn (fun x ↦ |verticalCoord x| ^ a • f x) K volume := by
  have hw_ae : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) volume :=
    ((continuous_abs.comp continuous_verticalCoord).measurable.pow_const a).aestronglyMeasurable
  have hw_nn : ∀ᵐ x : EuclideanSpace ℝ (Fin (N + 1)) ∂volume, (0 : ℝ) ≤ |verticalCoord x| ^ a :=
    ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) a
  have h1 : Integrable (K.indicator f) (weightedLebesgue fun x ↦ |verticalCoord x| ^ a) :=
    (integrable_indicator_iff hK.measurableSet).mpr (hf.integrable one_le_two)
  rw [integrable_weightedLebesgue_iff hw_ae hw_nn] at h1
  have h2 : (fun x ↦ |verticalCoord x| ^ a • K.indicator f x) =
      K.indicator (fun x ↦ |verticalCoord x| ^ a • f x) := funext fun x ↦ by
    by_cases hx : x ∈ K <;> simp [hx]
  rwa [h2, integrable_indicator_iff hK.measurableSet] at h1

private lemma rpow_sq_add_sq_tendsto {a t : ℝ} (ht : t ≠ 0) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ (t ^ 2 + (ε n) ^ 2) ^ (a / 2)) atTop (𝓝 (|t| ^ a)) := by
  have ht2 : Tendsto (fun n ↦ t ^ 2 + (ε n) ^ 2) atTop (𝓝 (t ^ 2)) := by
    simpa using tendsto_const_nhds.add (hε.pow 2)
  have h1 := ht2.rpow (tendsto_const_nhds (x := a / 2)) (Or.inl (pow_ne_zero 2 ht))
  have hsq : (t ^ 2) ^ (a / 2) = |t| ^ a := by
    rw [← sq_abs t, show |t| ^ 2 = |t| ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
      ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ two_ne_zero]
  exact hsq ▸ h1

private lemma rpow_sq_add_sq_le {a R t e : ℝ} (ht : t ≠ 0) (htR : |t| ≤ R) (he : 0 < e)
    (he1 : e ≤ 1) :
    (t ^ 2 + e ^ 2) ^ (a / 2) ≤ max ((R ^ 2 + 1) ^ (a / 2)) 1 * (1 + |t| ^ a) := by
  let C : ℝ := max ((R ^ 2 + 1) ^ (a / 2)) 1
  have hC : 0 ≤ C := by positivity
  have hbase : 0 < t ^ 2 + e ^ 2 := by positivity
  by_cases ha0 : 0 ≤ a
  · have hle : t ^ 2 + e ^ 2 ≤ R ^ 2 + 1 := by
      have ht2 : t ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs t]; exact sq_le_sq' (by linarith [abs_nonneg t]) htR
      linarith [pow_le_one₀ (n := 2) he.le he1]
    calc (t ^ 2 + e ^ 2) ^ (a / 2) ≤ (R ^ 2 + 1) ^ (a / 2) :=
          Real.rpow_le_rpow hbase.le hle (by positivity)
      _ ≤ C * 1 := by simp [C]
      _ ≤ C * (1 + |t| ^ a) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) a)) hC
  · push Not at ha0
    have hpow : (t ^ 2 + e ^ 2) ^ (a / 2) ≤ (t ^ 2) ^ (a / 2) :=
      Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero ht) (by linarith [sq_nonneg e]) (by linarith)
    have hsq : (t ^ 2) ^ (a / 2) = |t| ^ a := by
      rw [← sq_abs t, show |t| ^ 2 = |t| ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ two_ne_zero]
    calc (t ^ 2 + e ^ 2) ^ (a / 2) ≤ 1 * |t| ^ a := by rw [one_mul, ← hsq]; exact hpow
      _ ≤ C * (1 + |t| ^ a) := mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_nonneg (abs_nonneg _) a) hC


private lemma integrable_and_integral_mul_caffarelliSilvestreOp_eq_neg_weighted_inner
    {a : ℝ} (ha : -1 < a) {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU : IsOpen U)
    {u φ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    (hu : MemWeightedH1LocLa a U u) (hφ : IsVerticallyNeumannTestFun U φ) :
    Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume ∧
      Integrable (fun x ↦ |verticalCoord x| ^ a *
        ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ) volume ∧
      ∫ x, u x * caffarelliSilvestreOp a φ x =
        -∫ x, |verticalCoord x| ^ a *
          ⟪locWeakGrad ⟨interior U, isOpen_interior⟩ u x, gradient φ x⟫_ℝ := by
  let Ω : Opens (EuclideanSpace ℝ (Fin (N + 1))) := ⟨interior U, isOpen_interior⟩
  let g := locWeakGrad Ω u
  have hdg : HasWeakFDerivOn volume Ω u (fun x ↦ innerSL ℝ (g x)) := hu.hasWeakFDerivOn
  let K : Set (EuclideanSpace ℝ (Fin (N + 1))) := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ interior U := by simpa [hU.interior_eq] using hφ.2.2.1
  obtain ⟨R₀, hR₀⟩ := hφ.2.1.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (N + 1)))
  let R : ℝ := max R₀ 1; have hR0 : 0 ≤ R := by positivity
  have hts_box : K ⊆ {y | ‖horizontalProj y‖ ≤ R ∧ |verticalCoord y| ≤ R} := fun y hy ↦ by
    have hnorm : ‖y‖ ≤ R := (mem_closedBall_zero_iff.mp (hR₀ hy)).trans (le_max_left _ _)
    exact ⟨(norm_horizontalProj_le y).trans hnorm, (abs_verticalCoord_le_norm y).trans hnorm⟩
  have hφ2 : ContDiff ℝ 2 φ := hφ.1.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  obtain ⟨M₁φ, M₂φ, _, _, hhlφ, hvdφ⟩ := exists_box_bound_of_contDiff_two hφ2 hφ.2.2.2 a R
  have hw_m : Measurable (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ |verticalCoord x| ^ a) :=
    (continuous_abs.comp continuous_verticalCoord).measurable.pow_const a
  have hfin_inst : IsFiniteMeasure ((weightedLebesgue fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      |verticalCoord x| ^ a).restrict K) := by
    refine ⟨?_⟩
    have hint := integrable_abs_rpow_on_compact (N := N) ha hK
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, weightedLebesgue_def,
      withDensity_apply _ hK.measurableSet]
    exact (lintegral_mono fun x ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt
      hint.hasFiniteIntegral
  obtain ⟨g₀, hdg₀, hloc⟩ := hu
  have hgae : g =ᵐ[volume.restrict (interior U)] g₀ := locWeakGrad_ae_eq_of_hasWeakFDerivOn hdg₀
  have hggK : MemLp g 2 ((weightedLebesgue fun x ↦ |verticalCoord x| ^ a).restrict K) := by
    refine (hloc K hK hKU).2.ae_eq ?_
    rw [weightedLebesgue_def, MeasureTheory.restrict_withDensity' K]
    exact Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
      (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hKU hgae))
  have hwu_K : IntegrableOn (fun x ↦ |verticalCoord x| ^ a * u x) K volume := by
    simpa [smul_eq_mul] using integrableOn_weighted_of_memLp hK (hloc K hK hKU).1
  have hwg_K : IntegrableOn (fun x ↦ |verticalCoord x| ^ a • g x) K volume :=
    integrableOn_weighted_of_memLp hK hggK
  have hi_uK : IntegrableOn u K volume :=
    (hdg.locallyIntegrableOn.mono_set hKU).integrableOn_isCompact hK
  have hvan_op : ∀ x ∉ K, caffarelliSilvestreOp a φ x = 0 := fun x hx ↦ by
    simp [caffarelliSilvestreOp_def, horizontalLaplacian_eq_zero_of_notMem_tsupport hx,
      weightedVerticalDiv_eq_zero_of_notMem_tsupport a hx]
  have hcop_ae : AEStronglyMeasurable (caffarelliSilvestreOp a φ) volume :=
    (hw_m.mul (continuous_horizontalLaplacian hφ2).measurable).aestronglyMeasurable.add
      (aestronglyMeasurable_weightedVerticalDiv a hφ2)
  have hi_op : Integrable (fun x ↦ u x * caffarelliSilvestreOp a φ x) volume := by
    refine IntegrableOn.integrable_of_ae_notMem_eq_zero ?_
      (Eventually.of_forall fun x hx ↦ by rw [hvan_op x hx, mul_zero])
    refine (hwu_K.norm.const_mul (M₁φ + M₂φ)).mono'
      (hi_uK.aestronglyMeasurable.mul (hcop_ae.mono_measure Measure.restrict_le_self)) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet,
      ae_restrict_of_ae ae_verticalCoord_ne_zero] with x hxK hne
    have hbox := hts_box hxK
    have hle : |caffarelliSilvestreOp a φ x| ≤ (M₁φ + M₂φ) * |verticalCoord x| ^ a := by
      rw [caffarelliSilvestreOp_def]
      calc |(|verticalCoord x| ^ a * horizontalLaplacian φ x + weightedVerticalDiv a φ x)|
          ≤ |verticalCoord x| ^ a * |horizontalLaplacian φ x| + |weightedVerticalDiv a φ x| := by
            simpa [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a)] using
              abs_add_le (|verticalCoord x| ^ a * horizontalLaplacian φ x)
                (weightedVerticalDiv a φ x)
        _ ≤ |verticalCoord x| ^ a * M₁φ + M₂φ * |verticalCoord x| ^ a :=
            add_le_add (mul_le_mul_of_nonneg_left (hhlφ x hbox.1 hbox.2)
              (Real.rpow_nonneg (abs_nonneg _) a)) (hvdφ x hbox.1 hbox.2 hne)
        _ = (M₁φ + M₂φ) * |verticalCoord x| ^ a := by ring
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a)]
    calc |u x| * |caffarelliSilvestreOp a φ x|
        ≤ |u x| * ((M₁φ + M₂φ) * |verticalCoord x| ^ a) :=
          mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = (M₁φ + M₂φ) * (|verticalCoord x| ^ a * |u x|) := by ring
  have hgφ_cont : Continuous (gradient φ) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).symm.continuous.comp
      (hφ1.continuous_fderiv one_ne_zero)
  obtain ⟨Mgrad, hMgrad⟩ := hK.exists_bound_of_continuousOn hgφ_cont.continuousOn
  have hi_grad : Integrable (fun x ↦ |verticalCoord x| ^ a * ⟪g x, gradient φ x⟫_ℝ) volume := by
    refine IntegrableOn.integrable_of_ae_notMem_eq_zero ?_
      (Eventually.of_forall fun x hx ↦ by
        rw [gradient_eq_zero_of_notMem_tsupport hx, inner_zero_right, mul_zero])
    refine (hwg_K.norm.const_mul (max Mgrad 0)).mono'
      ((hwg_K.aestronglyMeasurable.inner
        (hgφ_cont.continuousOn.aestronglyMeasurable hK.measurableSet)).congr
        (Eventually.of_forall fun x ↦ real_inner_smul_left _ _ _)) ?_
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hxK
    rw [Real.norm_eq_abs, ← real_inner_smul_left]
    exact (abs_real_inner_le_norm _ _).trans <| by
      rw [mul_comm (max Mgrad 0)]
      exact mul_le_mul_of_nonneg_left ((hMgrad x hxK).trans (le_max_left _ _)) (norm_nonneg _)
  have hi_gK : IntegrableOn g K volume := by
    have hg_deriv : IntegrableOn (fun x ↦ innerSL ℝ (g x)) K volume :=
      (hdg.locallyIntegrableOn_deriv.mono_set hKU).integrableOn_isCompact hK
    let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).symm
    have heq : g = fun x ↦ T (innerSL ℝ (g x)) := funext fun x ↦
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))).symm_apply_apply (g x)).symm
    rw [heq]; exact T.toContinuousLinearMap.integrable_comp hg_deriv
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hε_le : ∀ n : ℕ, ε n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let w : ℕ → EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun n x ↦ (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2)
  have hbase_pos : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin (N + 1))),
      0 < verticalCoord x ^ 2 + (ε n) ^ 2 := fun n x ↦ by have := hε_pos n; positivity
  have hw_cd : ∀ n, ContDiff ℝ ∞ (w n) := fun n ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)).contDiff.pow 2).add contDiff_const).rpow
      contDiff_const fun x ↦ (hbase_pos n x).ne'
  have hw_pd : ∀ n j x, partialDeriv j (w n) x =
      if j = Fin.last N then
        a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1)
      else 0 := fun n j x ↦ by
    let L : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) (Fin.last N)
    have hfd1 : HasFDerivAt (fun y ↦ verticalCoord y ^ 2 + (ε n) ^ 2)
        ((2 * verticalCoord x) • L) x := by
      have h0 := (L.hasFDerivAt (x := x)).pow 2
      have h1 : HasFDerivAt (fun y ↦ verticalCoord y ^ 2) ((2 * verticalCoord x) • L) x := by
        rwa [show (2 • L x ^ (2 - 1)) • L = (2 * verticalCoord x) • L by
          ext v; simp [L, verticalCoord_def, nsmul_eq_mul]] at h0
      exact h1.add_const ((ε n) ^ 2)
    have hfd2 : HasFDerivAt (w n)
        (((a / 2) * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1)) •
          ((2 * verticalCoord x) • L)) x := hfd1.rpow_const (Or.inl (hbase_pos n x).ne')
    rw [partialDeriv_apply, hfd2.fderiv]
    change ((a / 2) * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1)) *
      ((2 * verticalCoord x) * (EuclideanSpace.single j (1 : ℝ)) (Fin.last N)) = _
    rw [PiLp.single_apply]
    by_cases hj : j = Fin.last N
    · subst hj; simp; ring
    · simp [hj, Ne.symm hj]
  have hθ_ts : ∀ (n : ℕ) (i : Fin (N + 1)),
      tsupport (fun x ↦ w n x * partialDeriv i φ x) ⊆ K := fun n i ↦
    (tsupport_mul_subset_right (f := w n) (g := partialDeriv i φ)).trans <|
      closure_minimal (fun x hx ↦ by
        by_contra hnot
        exact hx (by rw [partialDeriv_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp hnot),
          partialDeriv_zero])) (isClosed_tsupport φ)
  have heq_n : ∀ n : ℕ,
      ∫ x, u x * (w n x * Δ φ x +
        a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
          partialDeriv (Fin.last N) φ x) =
      -∫ x, w n x * ⟪g x, gradient φ x⟫_ℝ := fun n ↦ by
    let θ : Fin (N + 1) → EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
      fun i x ↦ w n x * partialDeriv i φ x
    have hθ_cd : ∀ i, ContDiff ℝ ∞ (θ i) := fun i ↦
      (hw_cd n).mul (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ.1 (m := ∞) (by simp) i)
    have hpd_θ : ∀ i x, partialDeriv i (θ i) x =
        w n x * partialDeriv i (partialDeriv i φ) x +
          partialDeriv i (w n) x * partialDeriv i φ x := fun i x ↦ by
      rw [partialDeriv_fun_mul i ((hw_cd n).differentiable (by simp) x)
        ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num)
          i).differentiable (by simp) x)]
      ring
    have hi_lhs : ∀ i : Fin (N + 1), Integrable (fun x ↦ u x * partialDeriv i (θ i) x) volume :=
      fun i ↦ (hi_uK.mul_continuousOn ((PaperLib.Analysis.PDE.ContDiff.partialDeriv
        ((hθ_cd i).of_le (by simp)) (m := 0) le_rfl i).continuous.continuousOn)
        hK).integrable_of_ae_notMem_eq_zero (Eventually.of_forall fun x hx ↦ by
          have hnot : x ∉ tsupport (θ i) := fun hm ↦ hx (hθ_ts n i hm)
          rw [partialDeriv_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp hnot),
            partialDeriv_zero, mul_zero])
    have hi_rhs : ∀ i : Fin (N + 1),
        Integrable (fun x ↦ w n x * (g x i * partialDeriv i φ x)) volume := fun i ↦ by
      have hcont : Continuous (fun x ↦ w n x * partialDeriv i φ x) :=
        (hw_cd n).continuous.mul (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ1 (m := 0)
          le_rfl i).continuous
      have hi_gi : IntegrableOn (fun x ↦ g x i) K volume :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hi_gK
      refine ((hi_gi.mul_continuousOn hcont.continuousOn hK).congr_fun
        (fun x _ ↦ by dsimp only; ring) hK.measurableSet).integrable_of_ae_notMem_eq_zero
        (Eventually.of_forall fun x hx ↦ ?_)
      rw [partialDeriv_congr_nhds i (notMem_tsupport_iff_eventuallyEq.mp hx),
        partialDeriv_zero, mul_zero, mul_zero]
    have hibp : ∀ i : Fin (N + 1),
        ∫ x, u x * partialDeriv i (θ i) x = -∫ x, w n x * (g x i * partialDeriv i φ x) := fun i ↦ by
      let ψ : 𝓓(Ω, ℝ) := ⟨θ i, hθ_cd i, (hasCompactSupport_partialDeriv i hφ.2.1).mul_left,
        (hθ_ts n i).trans hKU⟩
      have h := (hasWeakFDerivOn_iff.1 hdg
        (EuclideanSpace.single i (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul ψ
      have hl : (fun x ↦ lineDeriv ℝ (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) x
          (EuclideanSpace.single i (1 : ℝ)) • u x) = fun x ↦ u x * partialDeriv i (θ i) x :=
        funext fun x ↦ by
          change lineDeriv ℝ (θ i) x (EuclideanSpace.single i (1 : ℝ)) * u x = _
          rw [((hθ_cd i).differentiable (by simp) x).lineDeriv_eq_fderiv, partialDeriv_apply]; ring
      have hr : (fun x ↦ (ψ : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) x •
          innerSL ℝ (g x) (EuclideanSpace.single i (1 : ℝ))) =
          fun x ↦ w n x * (g x i * partialDeriv i φ x) := funext fun x ↦ by
        change θ i x * inner ℝ (g x) (EuclideanSpace.single i (1 : ℝ)) = _
        rw [PiLp.inner_apply]; simp [θ, PiLp.single_apply]; ring
      rwa [hl, hr] at h
    have hsum_lhs : (fun x ↦ u x * (w n x * Δ φ x +
        a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
          partialDeriv (Fin.last N) φ x)) =
        fun x ↦ ∑ i : Fin (N + 1), u x * partialDeriv i (θ i) x := funext fun x ↦ by
      rw [← Finset.mul_sum, Fin.sum_univ_castSucc]
      simp_rw [hpd_θ, hw_pd]
      have hzero_cast : ∀ j : Fin N, (if j.castSucc = Fin.last N then
          a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) else 0) = 0 :=
        fun j ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_ne_last j)
      simp_rw [hzero_cast, zero_mul, add_zero]
      simp only [↓reduceIte]
      rw [← Finset.mul_sum, laplacian_eq_sum_partialDeriv_of_contDiffAt hφ2.contDiffAt,
        Fin.sum_univ_castSucc]
      ring
    have hsum_rhs : (fun x ↦ w n x * ⟪g x, gradient φ x⟫_ℝ) =
        fun x ↦ ∑ i : Fin (N + 1), w n x * (g x i * partialDeriv i φ x) := funext fun x ↦ by
      rw [← Finset.mul_sum, PiLp.inner_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hgi : partialDeriv i φ x = gradient φ x i := by
        rw [partialDeriv_eq_inner_gradient (hφ1.differentiable one_ne_zero x) i, PiLp.inner_apply]
        simp [PiLp.single_apply]
      rw [hgi]; simp [mul_comm]
    rw [hsum_lhs, hsum_rhs, integral_finsetSum Finset.univ fun i _ ↦ hi_lhs i,
      integral_finsetSum Finset.univ fun i _ ↦ hi_rhs i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hibp i
  let C_a : ℝ := max ((R ^ 2 + 1) ^ (a / 2)) 1
  have hCa_nn : 0 ≤ C_a := by positivity
  have hΔ_eq : Δ φ = fun x ↦ ∑ j : Fin (N + 1), partialDeriv j (partialDeriv j φ) x :=
    funext fun x ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hφ2.contDiffAt
  have hΔ_cont : Continuous (Δ φ) := by
    rw [hΔ_eq]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv
        (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num) j)
        (m := 0) (by norm_num) j).continuous
  have hΔ_van : ∀ x ∉ K, Δ φ x = 0 := fun x hx ↦ by
    rw [hΔ_eq]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hnh : partialDeriv j φ =ᶠ[𝓝 x] 0 :=
      ((isClosed_tsupport φ).isOpen_compl.eventually_mem hx).mono fun y hy ↦ by
        rw [partialDeriv_congr_nhds j (notMem_tsupport_iff_eventuallyEq.mp hy), partialDeriv_zero]
        rfl
    rw [partialDeriv_congr_nhds j hnh, partialDeriv_zero]
  obtain ⟨MΔ, hMΔ⟩ := (isCompact_splitBox R).exists_bound_of_continuousOn hΔ_cont.continuousOn
  have hdd_cont : Continuous (partialDeriv (Fin.last N) (partialDeriv (Fin.last N) φ)) :=
    (PaperLib.Analysis.PDE.ContDiff.partialDeriv
      (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num) (Fin.last N))
      (m := 0) (by norm_num) (Fin.last N)).continuous
  obtain ⟨Mdd, hMdd⟩ := (isCompact_splitBox R).exists_bound_of_continuousOn hdd_cont.continuousOn
  let C_lhs : ℝ := C_a * (max MΔ 0 + |a| * max Mdd 0)
  let bound_lhs : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    K.indicator fun x ↦ C_lhs * ((1 + |verticalCoord x| ^ a) * |u x|)
  have hbound_lhs_int : Integrable bound_lhs volume :=
    IntegrableOn.integrable_indicator
      ((IntegrableOn.congr_fun (hi_uK.norm.add hwu_K.norm) (fun x _ ↦ by
        dsimp; simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a)]; ring)
        hK.measurableSet).const_mul C_lhs) hK.measurableSet
  let F_lhs : ℕ → EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun n x ↦
    u x * (w n x * Δ φ x +
      a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
        partialDeriv (Fin.last N) φ x)
  have hlim_lhs : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F_lhs n x) atTop
      (𝓝 (u x * caffarelliSilvestreOp a φ x)) := by
    filter_upwards [ae_verticalCoord_ne_zero] with x hne
    have hw_lim : Tendsto (fun n ↦ w n x) atTop (𝓝 (|verticalCoord x| ^ a)) :=
      rpow_sq_add_sq_tendsto hne hε_lim
    have hw1_lim : Tendsto (fun n ↦ (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1)) atTop
        (𝓝 (|verticalCoord x| ^ a / verticalCoord x ^ 2)) := by
      have hpos2 : verticalCoord x ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have ht2 : Tendsto (fun n ↦ verticalCoord x ^ 2 + (ε n) ^ 2) atTop
          (𝓝 (verticalCoord x ^ 2)) := by simpa using tendsto_const_nhds.add (hε_lim.pow 2)
      have h1 := ht2.rpow (tendsto_const_nhds (x := a / 2 - 1)) (Or.inl hpos2)
      have hsq : (verticalCoord x ^ 2) ^ (a / 2 - 1) =
          |verticalCoord x| ^ a / verticalCoord x ^ 2 := by
        rw [Real.rpow_sub_one hpos2, ← sq_abs (verticalCoord x),
          show |verticalCoord x| ^ 2 = |verticalCoord x| ^ (2 : ℝ)
            from (Real.rpow_natCast _ 2).symm,
          ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ two_ne_zero]
      exact hsq ▸ h1
    have hlim_eq : u x * (|verticalCoord x| ^ a * Δ φ x +
        a * verticalCoord x * (|verticalCoord x| ^ a / verticalCoord x ^ 2) *
          partialDeriv (Fin.last N) φ x) = u x * caffarelliSilvestreOp a φ x := by
      rw [caffarelliSilvestreOp_eq_of_verticalCoord_ne_zero hφ2.contDiffAt hne]
      congr 1; field_simp [hne]
    rw [← hlim_eq]
    exact tendsto_const_nhds.mul ((hw_lim.mul tendsto_const_nhds).add
      ((tendsto_const_nhds.mul hw1_lim).mul tendsto_const_nhds))
  have hF_lhs_m : ∀ n, AEStronglyMeasurable (F_lhs n) volume := fun n ↦ by
    have h1 : Continuous (fun x ↦ (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1)) :=
      ((continuous_verticalCoord.pow 2).add continuous_const).rpow continuous_const
        fun x ↦ Or.inl (hbase_pos n x).ne'
    have hcont : Continuous (fun x ↦ w n x * Δ φ x +
        a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
          partialDeriv (Fin.last N) φ x) :=
      ((hw_cd n).continuous.mul hΔ_cont).add (((continuous_const.mul continuous_verticalCoord).mul
        h1).mul (PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ1 (m := 0) le_rfl
        (Fin.last N)).continuous)
    refine (hi_uK.mul_continuousOn hcont.continuousOn hK).integrable_of_ae_notMem_eq_zero
      (Eventually.of_forall fun x hx ↦ ?_) |>.aestronglyMeasurable
    have hpd0 : partialDeriv (Fin.last N) φ x = 0 := by
      rw [partialDeriv_congr_nhds (Fin.last N) (notMem_tsupport_iff_eventuallyEq.mp hx),
        partialDeriv_zero]
    simp [hΔ_van x hx, hpd0]
  have hF_lhs_bound : ∀ n, ∀ᵐ x ∂volume, ‖F_lhs n x‖ ≤ bound_lhs x := fun n ↦ by
    filter_upwards [ae_verticalCoord_ne_zero] with x hne
    by_cases hxK : x ∈ K
    · dsimp only [bound_lhs]; rw [indicator_of_mem hxK]
      have hbox := hts_box hxK
      have hpdN_le : |partialDeriv (Fin.last N) φ x| ≤ max Mdd 0 * |verticalCoord x| := by
        have hmv := abs_le_mul_of_deriv_bound
          (f := fun s ↦ partialDeriv (Fin.last N) φ (splitVec (horizontalProj x) s))
          (f' := fun s ↦ partialDeriv (Fin.last N) (partialDeriv (Fin.last N) φ)
            (splitVec (horizontalProj x) s))
          (R := R) (C := max Mdd 0) ((abs_nonneg _).trans hbox.2)
          (by simpa [← thinEmbed_def] using hφ.2.2.2 _)
          (fun s _ ↦ hasDerivAt_comp_splitVec (horizontalProj x) s
            ((PaperLib.Analysis.PDE.ContDiff.partialDeriv hφ2 (m := 1) (by norm_num)
              (Fin.last N)).differentiable (by simp) _))
          (fun s hs ↦ (hMdd _ ⟨by simpa using hbox.1, by simpa [abs_le] using hs⟩).trans
            (le_max_left _ _)) (abs_le.mp hbox.2)
        simpa [splitVec_horizontalProj_verticalCoord] using hmv
      have hw_le := rpow_sq_add_sq_le (a := a) hne hbox.2 (hε_pos n) (hε_le n)
      have hΔ_le : |Δ φ x| ≤ max MΔ 0 := (hMΔ x hbox).trans (le_max_left _ _)
      have hbase_rpow_pos : 0 < (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) :=
        Real.rpow_pos_of_pos (hbase_pos n x) _
      have hterm2 : |a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
          partialDeriv (Fin.last N) φ x| ≤ |a| * max Mdd 0 * w n x := by
        calc |a * verticalCoord x * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
              partialDeriv (Fin.last N) φ x|
            = |a| * |verticalCoord x| * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
                |partialDeriv (Fin.last N) φ x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hbase_rpow_pos.le]
          _ ≤ |a| * |verticalCoord x| * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) *
                (max Mdd 0 * |verticalCoord x|) := by gcongr
          _ = |a| * max Mdd 0 *
                (verticalCoord x ^ 2 * (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1)) := by
              rw [← sq_abs (verticalCoord x)]; ring
          _ ≤ |a| * max Mdd 0 *
                ((verticalCoord x ^ 2 + (ε n) ^ 2) *
                  (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1)) := by
              gcongr; linarith [sq_nonneg (ε n)]
          _ = |a| * max Mdd 0 * w n x := by
              rw [Real.rpow_sub_one (hbase_pos n x).ne' (a / 2), mul_div_cancel₀ _
                (hbase_pos n x).ne']
      have hw_nn : 0 ≤ w n x := (Real.rpow_pos_of_pos (hbase_pos n x) _).le
      have hsum_le : |w n x * Δ φ x + a * verticalCoord x *
          (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) * partialDeriv (Fin.last N) φ x| ≤
          C_lhs * (1 + |verticalCoord x| ^ a) := by
        calc |w n x * Δ φ x + a * verticalCoord x *
              (verticalCoord x ^ 2 + (ε n) ^ 2) ^ (a / 2 - 1) * partialDeriv (Fin.last N) φ x|
            ≤ w n x * max MΔ 0 + |a| * max Mdd 0 * w n x := by
              refine (abs_add_le _ _).trans (add_le_add ?_ hterm2)
              rw [abs_mul, abs_of_nonneg hw_nn]; exact mul_le_mul_of_nonneg_left hΔ_le hw_nn
          _ = (max MΔ 0 + |a| * max Mdd 0) * w n x := by ring
          _ ≤ (max MΔ 0 + |a| * max Mdd 0) * (C_a * (1 + |verticalCoord x| ^ a)) := by gcongr
          _ = C_lhs * (1 + |verticalCoord x| ^ a) := by dsimp [C_lhs]; ring
      rw [Real.norm_eq_abs, abs_mul]
      calc |u x| * _ ≤ |u x| * (C_lhs * (1 + |verticalCoord x| ^ a)) :=
            mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
        _ = C_lhs * ((1 + |verticalCoord x| ^ a) * |u x|) := by ring
    · dsimp only [bound_lhs]; rw [indicator_of_notMem hxK]
      have hpd0 : partialDeriv (Fin.last N) φ x = 0 := by
        rw [partialDeriv_congr_nhds (Fin.last N) (notMem_tsupport_iff_eventuallyEq.mp hxK),
          partialDeriv_zero]
      simp [F_lhs, hΔ_van x hxK, hpd0]
  have htend_lhs : Tendsto (fun n ↦ ∫ x, F_lhs n x) atTop
      (𝓝 (∫ x, u x * caffarelliSilvestreOp a φ x)) :=
    tendsto_integral_of_dominated_convergence bound_lhs hF_lhs_m hbound_lhs_int
      hF_lhs_bound hlim_lhs
  let C_rhs : ℝ := C_a * max Mgrad 0
  let bound_rhs : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    K.indicator fun x ↦ C_rhs * ((1 + |verticalCoord x| ^ a) * ‖g x‖)
  have hbound_rhs_int : Integrable bound_rhs volume :=
    IntegrableOn.integrable_indicator
      ((IntegrableOn.congr_fun (hi_gK.norm.add hwg_K.norm) (fun x _ ↦ by
        dsimp; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) a)]; ring)
        hK.measurableSet).const_mul C_rhs) hK.measurableSet
  let F_rhs : ℕ → EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
    fun n x ↦ w n x * ⟪g x, gradient φ x⟫_ℝ
  have hF_rhs_bound : ∀ n, ∀ᵐ x ∂volume, ‖F_rhs n x‖ ≤ bound_rhs x := fun n ↦ by
    filter_upwards [ae_verticalCoord_ne_zero] with x hne
    by_cases hxK : x ∈ K
    · dsimp only [bound_rhs]; rw [indicator_of_mem hxK, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_pos_of_pos (hbase_pos n x) _).le]
      have hle1 := rpow_sq_add_sq_le (a := a) hne (hts_box hxK).2 (hε_pos n) (hε_le n)
      have hle2 : |⟪g x, gradient φ x⟫_ℝ| ≤ max Mgrad 0 * ‖g x‖ :=
        (abs_real_inner_le_norm _ _).trans <| by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right
            ((hMgrad x hxK).trans (le_max_left _ _)) (norm_nonneg _)
      calc w n x * |⟪g x, gradient φ x⟫_ℝ|
          ≤ (C_a * (1 + |verticalCoord x| ^ a)) * (max Mgrad 0 * ‖g x‖) :=
            mul_le_mul hle1 hle2 (abs_nonneg _) (mul_nonneg hCa_nn (by positivity))
        _ = C_rhs * ((1 + |verticalCoord x| ^ a) * ‖g x‖) := by dsimp [C_rhs]; ring
    · dsimp only [bound_rhs]; rw [indicator_of_notMem hxK]
      simp only [F_rhs, gradient_eq_zero_of_notMem_tsupport hxK, inner_zero_right, mul_zero,
        norm_zero, le_rfl]
  have hF_rhs_m : ∀ n, AEStronglyMeasurable (F_rhs n) volume := fun n ↦ by
    have hloc_m : AEStronglyMeasurable (F_rhs n) (volume.restrict K) :=
      ((hw_cd n).continuous.continuousOn.aestronglyMeasurable hK.measurableSet).mul
        (hi_gK.aestronglyMeasurable.inner
          (hgφ_cont.continuousOn.aestronglyMeasurable hK.measurableSet))
    exact (IntegrableOn.integrable_of_ae_notMem_eq_zero
      (hbound_rhs_int.integrableOn.mono' hloc_m (ae_restrict_of_ae (hF_rhs_bound n)))
      (Eventually.of_forall fun x hx ↦ by
        simp only [F_rhs, gradient_eq_zero_of_notMem_tsupport hx, inner_zero_right,
          mul_zero])).aestronglyMeasurable
  have hlim_rhs : ∀ᵐ x ∂volume, Tendsto (fun n ↦ F_rhs n x) atTop
      (𝓝 (|verticalCoord x| ^ a * ⟪g x, gradient φ x⟫_ℝ)) := by
    filter_upwards [ae_verticalCoord_ne_zero] with x hne
    exact (rpow_sq_add_sq_tendsto (a := a) hne hε_lim).mul tendsto_const_nhds
  have htend_rhs : Tendsto (fun n ↦ -∫ x, F_rhs n x) atTop
      (𝓝 (-∫ x, |verticalCoord x| ^ a * ⟪g x, gradient φ x⟫_ℝ)) :=
    (tendsto_integral_of_dominated_convergence bound_rhs hF_rhs_m hbound_rhs_int
      hF_rhs_bound hlim_rhs).neg
  rw [show (fun n ↦ ∫ x, F_lhs n x) = fun n ↦ -∫ x, F_rhs n x from funext heq_n] at htend_lhs
  exact ⟨hi_op, hi_grad, tendsto_nhds_unique htend_lhs htend_rhs⟩

/-- On an open set `U` with `-1 < a`, every weak `L_a`-harmonic function in
`H¹_loc(U, |x_{N+1}|^a dx)` is Neumann-tested distributionally `L_a`-harmonic on `U`. -/
theorem IsWeakLaHarmonic.isNeumannDistributionalLaHarmonic {a : ℝ} (ha : -1 < a)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : IsWeakLaHarmonic a U u) :
    IsNeumannDistributionalLaHarmonic a U u := fun φ hφ ↦ by
  obtain ⟨hiL, _, heq⟩ :=
    integrable_and_integral_mul_caffarelliSilvestreOp_eq_neg_weighted_inner ha hU hu.1 hφ
  have hts : tsupport φ ⊆ interior U := by simpa [hU.interior_eq] using hφ.2.2.1
  exact ⟨hiL, heq.trans (by rw [(hu.2 φ hφ.1 hφ.2.1 hts).2, neg_zero])⟩

/-- On an open set `U` with `-1 < a`, every weak `L_a`-supersolution in
`H¹_loc(U, |x_{N+1}|^a dx)` is a Neumann-tested distributional `L_a`-supersolution on `U`. -/
theorem IsWeakLaSupersol.isNeumannDistributionalLaSupersol {a : ℝ} (ha : -1 < a)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ} (hu : IsWeakLaSupersol a U u) :
    IsNeumannDistributionalLaSupersol a U u := fun φ hφ hnn ↦ by
  obtain ⟨hiL, _, heq⟩ :=
    integrable_and_integral_mul_caffarelliSilvestreOp_eq_neg_weighted_inner ha hU hu.1 hφ
  have hts : tsupport φ ⊆ interior U := by simpa [hU.interior_eq] using hφ.2.2.1
  exact ⟨hiL, by rw [heq, neg_nonpos]; exact (hu.2 φ hφ.1 hφ.2.1 hts hnn).2⟩

/-- On an open set `U` with `-1 < a`, every weak surface-measure solution
`L_a u = g H^N ⌞ (thinEmbed '' K)` satisfies the Neumann-tested surface-measure equation on `U`. -/
theorem SatisfiesWeakSurfaceMeasureLa.satisfiesNeumannSurfaceMeasureLa {a : ℝ} (ha : -1 < a)
    {U : Set (EuclideanSpace ℝ (Fin (N + 1)))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin (N + 1)) → ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : SatisfiesWeakSurfaceMeasureLa a U u K g) :
    SatisfiesNeumannSurfaceMeasureLa a U u K g := fun φ hφ ↦ by
  obtain ⟨hiL, _, heq⟩ :=
    integrable_and_integral_mul_caffarelliSilvestreOp_eq_neg_weighted_inner ha hU hu.1 hφ
  have hts : tsupport φ ⊆ interior U := by simpa [hU.interior_eq] using hφ.2.2.1
  obtain ⟨_, his, hweq⟩ := hu.2 φ hφ.1 hφ.2.1 hts
  exact ⟨hiL, his, heq.trans (by rw [hweq, neg_neg])⟩

/-- The vertically even supersolution `u(x) = -x_{N+1}²` is NOT weakly `L_a`-harmonic when
`-1 < a`. -/
theorem not_isWeakLaHarmonic_neg_verticalCoord_sq {a : ℝ} (ha : -1 < a) :
    ¬ IsWeakLaHarmonic a Set.univ
        (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦ -(verticalCoord x) ^ 2) :=
  fun h ↦ not_isNeumannDistributionalLaHarmonic_neg_verticalCoord_sq ha
    (h.isNeumannDistributionalLaHarmonic ha isOpen_univ)


end WeakToNeumannBridge

end PaperLib.Analysis.PDE.CaffarelliSilvestre
