/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CStarAlgebra.CStarModule.MoorePenrose
public import PaperLib.Analysis.CStarAlgebra.CStarModule.StandardModule
public import PaperLib.Analysis.Spectral.GeneralizedDrazin.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

/-!
# Reduced Minimum Modulus and Semi-Regular Operators

This module develops the reduced minimum modulus $\gamma(T)$ of a bounded linear operator between
normed spaces, proves the closed-range characterization
$0 < \gamma(T) \iff \overline{\mathrm{ran}(T)} = \mathrm{ran}(T)$ on Banach spaces via quotient
operators and Banach's open mapping theorem, establishes the exact Hilbert $C^*$-module distance
and Moore–Penrose formulas $\mathrm{dist}(x, \ker T) = \|T^\dagger T x\|$ and
$\gamma(T) = \|T^\dagger\|^{-1}$, and proves the Mbekhta–Aiena hyperrange surjectivity,
perturbation stability, and connected-component hyperrange-constancy theorems for semi-regular
adjointable endomorphisms on complete Hilbert $C^*$-modules. All results are proved sorry-free
under standard Lean axioms.

## Main definitions

* `PaperLib.ContinuousLinearMap.extendedReducedMinModulus`: the extended reduced minimum modulus
  $\gamma(T) \in [0, \infty]$ of `T : X →L[𝕜] Y`.
* `PaperLib.ContinuousLinearMap.IsSemiRegular` and
  `PaperLib.ContinuousLinearMap.semiRegularResolvent`: semi-regularity (closed range and
  $\ker T \subseteq \mathrm{ran}(T^n)$ for all $n \ge 1$) and the semi-regular resolvent
  $\mathrm{reg}(T)$.
* `PaperLib.CStarModule.AdjointableEnd.reducedMinModulus`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular`,
  `PaperLib.CStarModule.AdjointableEnd.hyperrange`, and
  `PaperLib.CStarModule.AdjointableEnd.semiRegularResolvent`: bridges on `AdjointableEnd A E`.

## Main results

* `PaperLib.ContinuousLinearMap.extendedReducedMinModulus_zero`,
  `PaperLib.ContinuousLinearMap.extendedReducedMinModulus_mul_infDist_le`,
  `PaperLib.ContinuousLinearMap.extendedReducedMinModulus_ne_top_of_ne_zero`,
  `PaperLib.ContinuousLinearMap.extendedReducedMinModulus_eq_sInf_dist_one`, and
  `PaperLib.ContinuousLinearMap.extendedReducedMinModulus_pos_iff_isClosed_range`: quotient
  inequalities, unit-distance characterization over `[RCLike 𝕜]`, and closed-range positivity on
  Banach spaces.
* `PaperLib.CStarModule.AdjointableEnd.infDist_ker_eq_norm_moorePenrose_mul_self`,
  `PaperLib.CStarModule.AdjointableEnd.reducedMinModulus_eq_inv_norm_moorePenrose`, and
  `PaperLib.CStarModule.AdjointableEnd.toReal_reducedMinModulus_eq_inv_norm_moorePenrose`: exact
  quotient distance to $\ker T$ and Moore–Penrose inverse-norm formula
  $\gamma(T) = \|T^\dagger\|^{-1}$.
* `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.isClosedRange_pow`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.isClosed_hyperrange`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.mapsTo_moorePenrose_hyperrange`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.map_hyperrange_eq`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.sub_smul_isSemiRegular`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.reducedMinModulus_sub_smul_ge`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.hyperrange_le_hyperrange_sub_smul`,
  `PaperLib.CStarModule.AdjointableEnd.IsSemiRegular.hyperrange_sub_smul_eq`,
  `PaperLib.CStarModule.AdjointableEnd.isOpen_semiRegularResolvent`, and
  `PaperLib.CStarModule.AdjointableEnd.hyperrange_sub_smul_eq_of_isPreconnected`: Mbekhta–Aiena
  semi-regular stability and connected-component hyperrange invariance.
* `PaperLib.CStarModule.AdjointableEnd.isSemiRegular_rightShift`,
  `PaperLib.CStarModule.AdjointableEnd.reducedMinModulus_rightShift`,
  `PaperLib.CStarModule.AdjointableEnd.hyperrange_rightShift`,
  `PaperLib.CStarModule.AdjointableEnd.isSemiRegular_leftShift`,
  `PaperLib.CStarModule.AdjointableEnd.reducedMinModulus_leftShift`, and
  `PaperLib.CStarModule.AdjointableEnd.hyperrange_leftShift`: unilateral shift witnesses on
  `PaperLib.CStarModule.StandardModule A ℕ`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Grundlehren Math. Wiss. 132, Springer,
  1995, doi:10.1007/978-3-642-66282-9.
* M. Mbekhta, *Généralisation de la décomposition de Kato aux opérateurs paranormaux et
  spectraux*, Glasgow Math. J. 29 (1987), 159–175, doi:10.1017/S0017089500006807.
* P. Aiena, *Fredholm and Local Spectral Theory, with Applications to Multipliers*, Kluwer
  Academic Publishers, 2004, doi:10.1007/1-4020-2525-4.
* E. C. Lance, *Hilbert C*-Modules: A Toolkit for Operator Algebraists*, London Math. Soc.
  Lecture Note Ser. 210, Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511526206.
* Q. Xu and L. Sheng, *Positive semi-definite matrices of adjointable operators on Hilbert
  C*-modules*, Linear Algebra Appl. 428 (2008), 992–1000, doi:10.1016/j.laa.2007.08.035.
-/

public section

open Filter Topology
open scoped ENNReal NNReal InnerProductSpace ComplexOrder CStarAlgebra

/-! ### 1. Reduced Minimum Modulus and Closed-Range Criterion on Banach Spaces -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section ReducedMinModulus

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

private lemma infDist_ker_eq_zero_iff (T : X →L[𝕜] Y) (x : X) :
    Metric.infDist x (T.ker : Set X) = 0 ↔ x ∈ T.ker := by
  have hne : (T.ker : Set X).Nonempty := ⟨0, T.ker.zero_mem⟩
  simpa only [SetLike.mem_coe] using (T.isClosed_ker.mem_iff_infDist_zero hne).symm

private lemma infDist_ker_pos_iff (T : X →L[𝕜] Y) (x : X) :
    0 < Metric.infDist x (T.ker : Set X) ↔ x ∉ T.ker := by
  have hne : (T.ker : Set X).Nonempty := ⟨0, T.ker.zero_mem⟩
  simpa only [SetLike.mem_coe] using (T.isClosed_ker.notMem_iff_infDist_pos hne).symm

private lemma coe_nnnorm_eq_ofReal {E : Type*} [SeminormedAddCommGroup E] (z : E) :
    (‖z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖z‖ :=
  (ofReal_norm z).symm

private lemma norm_mk_quotKer_eq_infDist (T : X →L[𝕜] Y) (x : X) :
    ‖(Submodule.Quotient.mk x : X ⧸ T.ker)‖ = Metric.infDist x (T.ker : Set X) := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist ⟨0, T.ker.zero_mem⟩).mpr fun z hz ↦ ?_
    have hmk : (Submodule.Quotient.mk (x - z) : X ⧸ T.ker) = Submodule.Quotient.mk x := by
      rw [Submodule.Quotient.eq, sub_sub_cancel_left]
      exact T.ker.neg_mem hz
    rw [← hmk, dist_eq_norm]
    exact Submodule.Quotient.norm_mk_le T.ker (x - z)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨m, hm_eq, hm_lt⟩ :=
      Submodule.Quotient.norm_mk_lt (Submodule.Quotient.mk x : X ⧸ T.ker) hε
    have hmem : x - m ∈ (T.ker : Set X) := by
      rw [SetLike.mem_coe, ← Submodule.Quotient.eq]
      exact hm_eq.symm
    calc Metric.infDist x (T.ker : Set X)
        ≤ dist x (x - m) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖m‖ := by rw [dist_eq_norm, sub_sub_cancel]
      _ ≤ ‖(Submodule.Quotient.mk x : X ⧸ T.ker)‖ + ε := hm_lt.le

private lemma infDist_ker_smul (T : X →L[𝕜] Y) (c : 𝕜) (x : X) :
    Metric.infDist (c • x) (T.ker : Set X) = ‖c‖ * Metric.infDist x (T.ker : Set X) := by
  rw [← norm_mk_quotKer_eq_infDist T (c • x), ← norm_mk_quotKer_eq_infDist T x,
    Submodule.Quotient.mk_smul, norm_smul]

/-- The extended reduced minimum modulus $\gamma(T) = \inf\{\|T x\| / \mathrm{dist}(x, \ker T) :
x \notin \ker T\} \in [0, \infty]$ of a bounded linear operator `T : X →L[𝕜] Y`. Over `ℝ` or `ℂ`
(and any `[RCLike 𝕜]`), this coincides with
`sInf ((fun x ↦ (‖T x‖₊ : ℝ≥0∞)) '' {x | Metric.infDist x (T.ker : Set X) = 1})`. -/
@[expose]
noncomputable def extendedReducedMinModulus (T : X →L[𝕜] Y) : ℝ≥0∞ :=
  sInf ((fun x : X ↦ (‖T x‖₊ : ℝ≥0∞) / ENNReal.ofReal (Metric.infDist x (T.ker : Set X))) ''
    {x : X | x ∉ T.ker})

theorem extendedReducedMinModulus_def (T : X →L[𝕜] Y) :
    extendedReducedMinModulus T =
      sInf ((fun x : X ↦ (‖T x‖₊ : ℝ≥0∞) / ENNReal.ofReal (Metric.infDist x (T.ker : Set X))) ''
        {x : X | x ∉ T.ker}) := (rfl)

/-- The extended reduced minimum modulus of the zero operator is `⊤`. -/
@[simp]
theorem extendedReducedMinModulus_zero : extendedReducedMinModulus (0 : X →L[𝕜] Y) = ⊤ := by
  rw [extendedReducedMinModulus_def]
  have hempty : {x : X | x ∉ (0 : X →L[𝕜] Y).ker} = ∅ := by
    ext x
    simp
  rw [hempty, Set.image_empty, sInf_empty]

/-- Fundamental quotient inequality: `γ(T) * dist(x, ker T) ≤ ‖T x‖` in `ℝ≥0∞`. -/
theorem extendedReducedMinModulus_mul_infDist_le (T : X →L[𝕜] Y) (x : X) :
    extendedReducedMinModulus T * ENNReal.ofReal (Metric.infDist x (T.ker : Set X)) ≤
      ENNReal.ofReal ‖T x‖ := by
  by_cases hx : x ∈ T.ker
  · have hd0 : Metric.infDist x (T.ker : Set X) = 0 := (infDist_ker_eq_zero_iff T x).mpr hx
    simp [hd0]
  · have hd_pos : 0 < Metric.infDist x (T.ker : Set X) := (infDist_ker_pos_iff T x).mpr hx
    have hle : extendedReducedMinModulus T ≤
        (‖T x‖₊ : ℝ≥0∞) / ENNReal.ofReal (Metric.infDist x (T.ker : Set X)) := by
      rw [extendedReducedMinModulus_def]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    calc extendedReducedMinModulus T * ENNReal.ofReal (Metric.infDist x (T.ker : Set X))
        ≤ ((‖T x‖₊ : ℝ≥0∞) / ENNReal.ofReal (Metric.infDist x (T.ker : Set X))) *
            ENNReal.ofReal (Metric.infDist x (T.ker : Set X)) :=
          mul_le_mul_of_nonneg_right hle zero_le
      _ = (‖T x‖₊ : ℝ≥0∞) :=
          ENNReal.div_mul_cancel (by positivity) ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ‖T x‖ := (ofReal_norm (T x)).symm

/-- For any nonzero bounded operator `T : X →L[𝕜] Y`, `extendedReducedMinModulus T ≠ ⊤`. -/
theorem extendedReducedMinModulus_ne_top_of_ne_zero {T : X →L[𝕜] Y} (hT : T ≠ 0) :
    extendedReducedMinModulus T ≠ ⊤ := by
  have hx : ∃ x : X, x ∉ T.ker := by
    by_contra hall
    push Not at hall
    apply hT
    ext x
    exact hall x
  obtain ⟨x, hx⟩ := hx
  have hd_pos : 0 < Metric.infDist x (T.ker : Set X) := (infDist_ker_pos_iff T x).mpr hx
  have hle : extendedReducedMinModulus T ≤
      (‖T x‖₊ : ℝ≥0∞) / ENNReal.ofReal (Metric.infDist x (T.ker : Set X)) := by
    rw [extendedReducedMinModulus_def]
    exact sInf_le (Set.mem_image_of_mem _ hx)
  exact ne_top_of_le_ne_top
    (ENNReal.div_ne_top ENNReal.coe_ne_top (by positivity)) hle

/-- Real-valued quotient inequality: when `T ≠ 0`, `γ(T).toReal * dist(x, ker T) ≤ ‖T x‖`. -/
theorem toReal_extendedReducedMinModulus_mul_infDist_le {T : X →L[𝕜] Y} (hT : T ≠ 0) (x : X) :
    (extendedReducedMinModulus T).toReal * Metric.infDist x (T.ker : Set X) ≤ ‖T x‖ := by
  have hne : extendedReducedMinModulus T ≠ ⊤ :=
    extendedReducedMinModulus_ne_top_of_ne_zero hT
  have hmul :
      ENNReal.ofReal ((extendedReducedMinModulus T).toReal * Metric.infDist x (T.ker : Set X)) ≤
        ENNReal.ofReal ‖T x‖ := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]
    exact extendedReducedMinModulus_mul_infDist_le T x
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg (T x))).mp hmul

/-- **Closed-range characterization**: on Banach spaces `X, Y`,
`0 < extendedReducedMinModulus T` if and only if `T` has norm-closed range. -/
theorem extendedReducedMinModulus_pos_iff_isClosed_range [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) :
    0 < extendedReducedMinModulus T ↔ IsClosed (T.range : Set Y) := by
  by_cases hT : T = 0
  · subst hT
    rw [extendedReducedMinModulus_zero]
    have hrange : ((0 : X →L[𝕜] Y).range : Set Y) = {0} := by
      ext y
      simp
    rw [hrange]
    exact iff_of_true ENNReal.zero_lt_top isClosed_singleton
  · have hker_closed : IsClosed (T.ker : Set X) := T.isClosed_ker
    let _ : NormedAddCommGroup (X ⧸ T.ker) :=
      Submodule.Quotient.normedAddCommGroup (hS := hker_closed) T.ker
    let qT : (X ⧸ T.ker) →L[𝕜] Y := T.ker.liftQL T le_rfl
    have hqT_apply : ∀ x : X, qT (Submodule.Quotient.mk x) = T x := fun _ ↦ rfl
    have hqT_inj : Function.Injective qT := by
      intro q₁ q₂ hq
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q₁
      obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q₂
      rw [Submodule.Quotient.eq]
      rw [hqT_apply, hqT_apply, ← sub_eq_zero, ← map_sub] at hq
      exact hq
    have hqT_range : qT.range = T.range := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨Submodule.Quotient.mk x, rfl⟩
    have hnorm_mk : ∀ x : X, ‖(Submodule.Quotient.mk x : X ⧸ T.ker)‖ =
        Metric.infDist x (T.ker : Set X) :=
      fun x ↦ norm_mk_quotKer_eq_infDist T x
    constructor
    · intro hpos
      have hne : extendedReducedMinModulus T ≠ ⊤ :=
        extendedReducedMinModulus_ne_top_of_ne_zero hT
      have hc_pos : 0 < (extendedReducedMinModulus T).toReal :=
        ENNReal.toReal_pos hpos.ne' hne
      have hbound : ∀ q : X ⧸ T.ker,
          (extendedReducedMinModulus T).toReal * ‖q‖ ≤ ‖qT q‖ := by
        intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T.ker q
        rw [hnorm_mk x, hqT_apply x]
        exact toReal_extendedReducedMinModulus_mul_infDist_le hT x
      have hanti : AntilipschitzWith ((extendedReducedMinModulus T).toReal⁻¹).toNNReal qT := by
        refine AddMonoidHomClass.antilipschitz_of_bound qT fun q ↦ ?_
        have hle : ‖q‖ ≤ (extendedReducedMinModulus T).toReal⁻¹ * ‖qT q‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]
          exact hbound q
        simpa [Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le)] using hle
      have hcomplete : IsComplete (qT.range : Set Y) :=
        (hanti.isUniformInducing qT.uniformContinuous).isComplete_range
      rw [← hqT_range]
      exact hcomplete.isClosed
    · intro hclosed
      have hqT_closed : IsClosed (qT.range : Set Y) := hqT_range ▸ hclosed
      let _ : CompleteSpace qT.range := hqT_closed.completeSpace_coe
      let qT₀ : (X ⧸ T.ker) →L[𝕜] qT.range := qT.codRestrict qT.range fun q ↦ ⟨q, rfl⟩
      have hsurj : Function.Surjective qT₀ := by
        rintro ⟨y, q, hq⟩
        exact ⟨q, Subtype.ext hq⟩
      obtain ⟨C, hC_pos, hC⟩ := qT₀.exists_preimage_norm_le hsurj
      have hq_le : ∀ q : X ⧸ T.ker, ‖q‖ ≤ C * ‖qT q‖ := fun q ↦ by
        obtain ⟨q', hq', hnorm⟩ := hC ⟨qT q, ⟨q, rfl⟩⟩
        have hqq' : q' = q := hqT_inj (congrArg Subtype.val hq')
        subst hqq'
        exact hnorm
      have hCinv : ENNReal.ofReal C⁻¹ ≤ extendedReducedMinModulus T := by
        rw [extendedReducedMinModulus_def]
        refine le_sInf ?_
        rintro _ ⟨x, hxker, rfl⟩
        have hd_pos : 0 < Metric.infDist x (T.ker : Set X) := (infDist_ker_pos_iff T x).mpr hxker
        have hle_real : C⁻¹ ≤ ‖T x‖ / Metric.infDist x (T.ker : Set X) := by
          rw [le_div_iff₀ hd_pos, inv_mul_eq_div, div_le_iff₀ hC_pos, mul_comm]
          simpa [hnorm_mk x, hqT_apply x] using hq_le (Submodule.Quotient.mk x)
        calc ENNReal.ofReal C⁻¹
            ≤ ENNReal.ofReal (‖T x‖ / Metric.infDist x (T.ker : Set X)) :=
              ENNReal.ofReal_le_ofReal hle_real
          _ = (‖T x‖₊ : ℝ≥0∞) / ENNReal.ofReal (Metric.infDist x (T.ker : Set X)) := by
              rw [ENNReal.ofReal_div_of_pos hd_pos, ofReal_norm]
              rfl
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC_pos)) hCinv

end ReducedMinModulus

section ReducedMinModulusRCLike

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Over any `[RCLike 𝕜]` (in particular `ℝ` and `ℂ`), `extendedReducedMinModulus T` equals the
infimum of `‖T x‖` over the quotient-unit sphere
`{x : X | Metric.infDist x (T.ker : Set X) = 1}`. -/
theorem extendedReducedMinModulus_eq_sInf_dist_one (T : X →L[𝕜] Y) :
    extendedReducedMinModulus T =
      sInf ((fun x : X ↦ (‖T x‖₊ : ℝ≥0∞)) '' {x : X | Metric.infDist x (T.ker : Set X) = 1}) := by
  rw [extendedReducedMinModulus_def]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, hx1, rfl⟩
    have hx1' : Metric.infDist x (T.ker : Set X) = 1 := Set.mem_ofPred_eq.mp hx1
    have hxker : x ∉ T.ker := (infDist_ker_pos_iff T x).mp (hx1' ▸ zero_lt_one)
    refine (sInf_le (Set.mem_image_of_mem _ hxker)).trans_eq ?_
    simp only [hx1', ENNReal.ofReal_one, div_one]
  · refine le_sInf ?_
    rintro _ ⟨x, hxker, rfl⟩
    have hd_pos : 0 < Metric.infDist x (T.ker : Set X) := (infDist_ker_pos_iff T x).mpr hxker
    let c : 𝕜 := ((Metric.infDist x (T.ker : Set X))⁻¹ : ℝ)
    have hc_norm : ‖c‖ = (Metric.infDist x (T.ker : Set X))⁻¹ := by
      rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hd_pos)]
    have hcx1 : Metric.infDist (c • x) (T.ker : Set X) = 1 := by
      rw [infDist_ker_smul T, hc_norm, inv_mul_cancel₀ hd_pos.ne']
    refine (sInf_le (Set.mem_image_of_mem _ hcx1)).trans_eq ?_
    have hnorm : (‖T (c • x)‖₊ : ℝ≥0∞) = ENNReal.ofReal (‖c‖ * ‖T x‖) := by
      rw [coe_nnnorm_eq_ofReal, map_smul, norm_smul]
    rw [hnorm, hc_norm, ← div_eq_inv_mul, ENNReal.ofReal_div_of_pos hd_pos, ofReal_norm]
    rfl

end ReducedMinModulusRCLike

/-! ### 2. Semi-Regular Operators and Semi-Regular Resolvent -/

section SemiRegular

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma toLinearMap_pow_eq (T : X →L[𝕜] X) (n : ℕ) :
    (T ^ n).toLinearMap = T.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, toLinearMap_mul, ih]

/-- A bounded linear operator `T : X →L[𝕜] X` is *semi-regular* if `T.range` is norm-closed in
`X` and `T.ker ≤ LinearMap.range (T.toLinearMap ^ n)` for all `n ≥ 1`. -/
@[expose]
def IsSemiRegular (T : X →L[𝕜] X) : Prop :=
  IsClosed (T.range : Set X) ∧ ∀ n : ℕ, 1 ≤ n → T.ker ≤ LinearMap.range (T.toLinearMap ^ n)

theorem isSemiRegular_def (T : X →L[𝕜] X) :
    IsSemiRegular T =
      (IsClosed (T.range : Set X) ∧
        ∀ n : ℕ, 1 ≤ n → T.ker ≤ LinearMap.range (T.toLinearMap ^ n)) := (rfl)

@[grind =]
theorem isSemiRegular_iff {T : X →L[𝕜] X} :
    IsSemiRegular T ↔
      IsClosed (T.range : Set X) ∧
        ∀ n : ℕ, 1 ≤ n → T.ker ≤ LinearMap.range (T.toLinearMap ^ n) := (Iff.rfl)

/-- A semi-regular operator has norm-closed range. -/
theorem IsSemiRegular.isClosed_range {T : X →L[𝕜] X} (hT : IsSemiRegular T) :
    IsClosed (T.range : Set X) := hT.1

/-- For a semi-regular operator `T`, `T.ker ≤ LinearMap.range (T.toLinearMap ^ n)` for `n ≥ 1`. -/
theorem IsSemiRegular.ker_le_range_pow {T : X →L[𝕜] X} (hT : IsSemiRegular T) {n : ℕ}
    (hn : 1 ≤ n) : T.ker ≤ LinearMap.range (T.toLinearMap ^ n) := hT.2 n hn

/-- For a semi-regular operator `T`, `T.ker ≤ T.hyperrange`. -/
theorem IsSemiRegular.ker_le_hyperrange {T : X →L[𝕜] X} (hT : IsSemiRegular T) :
    T.ker ≤ T.hyperrange := by
  intro x hx
  rw [_root_.ContinuousLinearMap.mem_hyperrange_iff]
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨x, rfl⟩
  · obtain ⟨y, hy⟩ := hT.ker_le_range_pow hn hx
    refine ⟨y, ?_⟩
    change (T ^ n).toLinearMap y = x
    rw [toLinearMap_pow_eq]
    exact hy

/-- Characterization of semi-regularity via closed range and `T.ker ≤ T.hyperrange`. -/
theorem isSemiRegular_iff_ker_le_hyperrange {T : X →L[𝕜] X} :
    IsSemiRegular T ↔ IsClosed (T.range : Set X) ∧ T.ker ≤ T.hyperrange := by
  refine ⟨fun hT ↦ ⟨hT.isClosed_range, hT.ker_le_hyperrange⟩, fun ⟨hclosed, hle⟩ ↦ ?_⟩
  refine isSemiRegular_iff.mpr ⟨hclosed, fun n _ x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := _root_.ContinuousLinearMap.mem_hyperrange_iff.mp (hle hx) n
  refine ⟨y, ?_⟩
  rw [← toLinearMap_pow_eq]
  exact hy

/-- Every surjective bounded linear operator is semi-regular. -/
theorem isSemiRegular_of_surjective {T : X →L[𝕜] X} (hT : Function.Surjective T) :
    IsSemiRegular T := by
  have hpow : ∀ m : ℕ, Function.Surjective (T ^ m) := by
    intro m
    induction m with
    | zero => exact Function.surjective_id
    | succ k ih =>
      rw [pow_succ']
      exact hT.comp ih
  refine isSemiRegular_iff.mpr ⟨?_, fun n _ x _ ↦ ?_⟩
  · have hrange : (T.range : Set X) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun y ↦ hT y
    rw [hrange]
    exact isClosed_univ
  · obtain ⟨y, hy⟩ := hpow n x
    refine ⟨y, ?_⟩
    rw [← toLinearMap_pow_eq]
    exact hy

/-- Every injective bounded linear operator with closed range is semi-regular. -/
theorem isSemiRegular_of_injective_of_isClosed_range {T : X →L[𝕜] X}
    (hinj : Function.Injective T) (hclosed : IsClosed (T.range : Set X)) :
    IsSemiRegular T := by
  refine isSemiRegular_iff.mpr ⟨hclosed, fun n _ x hx ↦ ?_⟩
  have hx0 : x = 0 := hinj (by simpa [LinearMap.mem_ker] using hx)
  subst hx0
  exact Submodule.zero_mem _

/-- The zero operator is semi-regular if and only if the space `X` is a subsingleton. -/
theorem isSemiRegular_zero_iff : IsSemiRegular (0 : X →L[𝕜] X) ↔ Subsingleton X := by
  constructor
  · intro h0
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ LinearMap.range ((0 : X →L[𝕜] X).toLinearMap ^ 1) :=
      h0.ker_le_range_pow le_rfl (by simp)
    have hy : y ∈ LinearMap.range ((0 : X →L[𝕜] X).toLinearMap ^ 1) :=
      h0.ker_le_range_pow le_rfl (by simp)
    simp only [pow_one, toLinearMap_zero, LinearMap.range_zero, Submodule.mem_bot] at hx hy
    rw [hx, hy]
  · intro _
    exact isSemiRegular_of_surjective fun y ↦ ⟨0, Subsingleton.elim _ _⟩

/-- The *semi-regular resolvent* `reg(T) = {λ ∈ 𝕜 : T - λ • 1 is semi-regular}`. -/
@[expose]
def semiRegularResolvent (T : X →L[𝕜] X) : Set 𝕜 :=
  {lam : 𝕜 | IsSemiRegular (T - lam • (1 : X →L[𝕜] X))}

theorem semiRegularResolvent_def (T : X →L[𝕜] X) :
    semiRegularResolvent T = {lam : 𝕜 | IsSemiRegular (T - lam • (1 : X →L[𝕜] X))} := (rfl)

@[simp, grind =]
theorem mem_semiRegularResolvent_iff {T : X →L[𝕜] X} {lam : 𝕜} :
    lam ∈ semiRegularResolvent T ↔ IsSemiRegular (T - lam • (1 : X →L[𝕜] X)) := (Iff.rfl)

end SemiRegular

end PaperLib.ContinuousLinearMap

/-! ### 3. Exact Moore--Penrose Formula and Semi-Regular Stability on Hilbert `C*`-Modules -/

namespace PaperLib.CStarModule.AdjointableEnd

open _root_.CStarModule

section Bridges

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Reduced minimum modulus of an adjointable endomorphism `T : AdjointableEnd A E`. -/
noncomputable abbrev reducedMinModulus (T : AdjointableEnd A E) : ℝ≥0∞ :=
  ContinuousLinearMap.extendedReducedMinModulus T.toContinuousLinearMap

/-- Semi-regularity of an adjointable endomorphism `T : AdjointableEnd A E`. -/
noncomputable abbrev IsSemiRegular (T : AdjointableEnd A E) : Prop :=
  ContinuousLinearMap.IsSemiRegular T.toContinuousLinearMap

/-- Hyperrange $\mathcal{R}^\infty(T)$ of an adjointable endomorphism `T : AdjointableEnd A E`. -/
noncomputable abbrev hyperrange (T : AdjointableEnd A E) : Submodule ℂ E :=
  T.toContinuousLinearMap.hyperrange

/-- Semi-regular resolvent $\mathrm{reg}(T)$ of an adjointable endomorphism `T`. -/
noncomputable abbrev semiRegularResolvent (T : AdjointableEnd A E) : Set ℂ :=
  ContinuousLinearMap.semiRegularResolvent T.toContinuousLinearMap

private lemma toContinuousLinearMap_pow_eq (T : AdjointableEnd A E) (n : ℕ) :
    (T ^ n).toContinuousLinearMap = T.toContinuousLinearMap ^ n :=
  AdjointableMap.toContinuousLinearMapAlgHom.map_pow T n

private lemma range_toContinuousLinearMap_eq (T : AdjointableEnd A E) :
    (T.toContinuousLinearMap.range : Set E) = Set.range ⇑T := by
  ext y
  simp [LinearMap.mem_range, AdjointableMap.toContinuousLinearMap_apply]

/-- Bridge characterization of semi-regularity on `AdjointableEnd A E`. -/
theorem isSemiRegular_iff_ker_le_range_pow {T : AdjointableEnd A E} :
    IsSemiRegular T ↔
      IsClosed (Set.range ⇑T) ∧
        ∀ n : ℕ, 1 ≤ n →
          T.toContinuousLinearMap.ker ≤
            LinearMap.range (T.toContinuousLinearMap.toLinearMap ^ n) := by
  rw [IsSemiRegular, ContinuousLinearMap.isSemiRegular_iff, range_toContinuousLinearMap_eq]

/-- A semi-regular adjointable endomorphism has closed range. -/
theorem IsSemiRegular.isClosedRange {T : AdjointableEnd A E} (hT : IsSemiRegular T) :
    IsClosedRange T := by
  rw [isClosedRange_iff, ← range_toContinuousLinearMap_eq]
  exact hT.isClosed_range

/-- Membership characterization for `AdjointableEnd.hyperrange`. -/
theorem mem_hyperrange_iff {T : AdjointableEnd A E} {x : E} :
    x ∈ hyperrange T ↔ ∀ n : ℕ, ∃ y : E, (T ^ n) y = x := by
  rw [hyperrange, _root_.ContinuousLinearMap.mem_hyperrange_iff]
  refine forall_congr' fun n ↦ exists_congr fun y ↦ ?_
  rw [← AdjointableMap.toContinuousLinearMap_apply, toContinuousLinearMap_pow_eq]

/-- Membership characterization for `AdjointableEnd.semiRegularResolvent`. -/
theorem mem_semiRegularResolvent_iff {T : AdjointableEnd A E} {lam : ℂ} :
    lam ∈ semiRegularResolvent T ↔ IsSemiRegular (T - lam • 1) := by
  rw [semiRegularResolvent, ContinuousLinearMap.mem_semiRegularResolvent_iff, IsSemiRegular,
    AdjointableMap.toContinuousLinearMap_sub, AdjointableMap.toContinuousLinearMap_smul,
    AdjointableMap.toContinuousLinearMap_one]

end Bridges

section CompleteHilbertModule

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- On a complete Hilbert $C^*$-module `E`, the distance from `x : E` to `ker T` for a
closed-range operator `T : AdjointableEnd A E` equals `‖(moorePenrose T * T) x‖`. -/
theorem infDist_ker_eq_norm_moorePenrose_mul_self {T : AdjointableEnd A E} (hT : IsClosedRange T)
    (x : E) :
    Metric.infDist x (T.toContinuousLinearMap.ker : Set E) = ‖(moorePenrose T * T) x‖ := by
  let P : AdjointableEnd A E := moorePenrose T * T
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  have hTP : T * P = T := by
    change T * (moorePenrose T * T) = T
    rw [← mul_assoc, hmp.1]
  have hP_idem : P * P = P := by
    calc P * P = (moorePenrose T * T * moorePenrose T) * T := by
          simp only [P, mul_assoc]
      _ = moorePenrose T * T := by rw [hmp.2.1]
  have hP_sa : star P = P := hmp.2.2.2
  have hker_mem : x - P x ∈ (T.toContinuousLinearMap.ker : Set E) := by
    rw [SetLike.mem_coe, LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
      AdjointableMap.toContinuousLinearMap_apply, map_sub, ← AdjointableMap.mul_apply, hTP,
      sub_self]
  refine le_antisymm ?_ ?_
  · calc Metric.infDist x (T.toContinuousLinearMap.ker : Set E)
        ≤ dist x (x - P x) := Metric.infDist_le_dist_of_mem hker_mem
      _ = ‖P x‖ := by rw [dist_eq_norm, sub_sub_cancel]
  · refine (Metric.le_infDist ⟨0, T.toContinuousLinearMap.ker.zero_mem⟩).mpr fun z hz ↦ ?_
    have hTz : T z = 0 := by
      simpa [LinearMap.mem_ker, AdjointableMap.toContinuousLinearMap_apply] using hz
    have hPz : P z = 0 := by
      change moorePenrose T (T z) = 0
      rw [hTz, map_zero]
    let w : E := (1 - P) x - z
    have hPw : P w = 0 := by
      dsimp [w]
      rw [map_sub, map_sub, ← AdjointableMap.mul_apply, hP_idem, sub_self, hPz, sub_zero]
    have horth₁ : ⟪P x, w⟫_A = 0 := by
      rw [P.inner_map_left, ← AdjointableMap.star_apply, hP_sa, hPw,
        _root_.CStarModule.inner_zero_right]
    have horth₂ : ⟪w, P x⟫_A = 0 := by
      rw [← star_inner, horth₁, star_zero]
    have hsplit : x - z = P x + w := by
      dsimp [w]
      abel
    have hpyth : ⟪x - z, x - z⟫_A = ⟪P x, P x⟫_A + ⟪w, w⟫_A := by
      rw [hsplit, _root_.CStarModule.inner_add_left, _root_.CStarModule.inner_add_right,
        _root_.CStarModule.inner_add_right, horth₁, horth₂, add_zero, zero_add]
    have hle_inner : ⟪P x, P x⟫_A ≤ ⟪x - z, x - z⟫_A := by
      rw [hpyth]
      exact le_add_of_nonneg_right inner_self_nonneg
    have hsq : ‖P x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
      rw [_root_.CStarModule.norm_sq_eq A, _root_.CStarModule.norm_sq_eq A]
      exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_inner inner_self_nonneg
    rw [dist_eq_norm]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- **Exact Moore--Penrose formula**: for a nonzero closed-range operator
`T : AdjointableEnd A E`, `reducedMinModulus T = (‖moorePenrose T‖₊ : ℝ≥0∞)⁻¹`. -/
theorem reducedMinModulus_eq_inv_norm_moorePenrose {T : AdjointableEnd A E} (hT : IsClosedRange T)
    (hT0 : T ≠ 0) :
    reducedMinModulus T = ((‖moorePenrose T‖₊ : ℝ≥0∞)⁻¹) := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isMoorePenroseInverse
  have hTd0 : moorePenrose T ≠ 0 := fun h0 ↦ hT0 <| by
    calc T = T * moorePenrose T * T := hmp.1.symm
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hTd_pos : 0 < ‖moorePenrose T‖ := norm_pos_iff.mpr hTd0
  have hlower : ((‖moorePenrose T‖₊ : ℝ≥0∞)⁻¹) ≤ reducedMinModulus T := by
    rw [reducedMinModulus, ContinuousLinearMap.extendedReducedMinModulus_def]
    refine le_sInf ?_
    rintro _ ⟨x, hxker, rfl⟩
    have hd_pos : 0 < Metric.infDist x (T.toContinuousLinearMap.ker : Set E) :=
      (ContinuousLinearMap.infDist_ker_pos_iff T.toContinuousLinearMap x).mpr hxker
    have hd_le : Metric.infDist x (T.toContinuousLinearMap.ker : Set E) ≤
        ‖moorePenrose T‖ * ‖T x‖ := by
      rw [infDist_ker_eq_norm_moorePenrose_mul_self hT x, AdjointableMap.mul_apply]
      exact (moorePenrose T).le_opNorm (T x)
    have hreal : ‖moorePenrose T‖⁻¹ ≤
        ‖T.toContinuousLinearMap x‖ / Metric.infDist x (T.toContinuousLinearMap.ker : Set E) := by
      rw [le_div_iff₀ hd_pos, inv_mul_eq_div, div_le_iff₀ hTd_pos, mul_comm]
      simpa [AdjointableMap.toContinuousLinearMap_apply] using hd_le
    calc ((‖moorePenrose T‖₊ : ℝ≥0∞)⁻¹)
        = ENNReal.ofReal ‖moorePenrose T‖⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hTd_pos, ofReal_norm]
          rfl
      _ ≤ ENNReal.ofReal
            (‖T.toContinuousLinearMap x‖ /
              Metric.infDist x (T.toContinuousLinearMap.ker : Set E)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (‖T.toContinuousLinearMap x‖₊ : ℝ≥0∞) /
            ENNReal.ofReal (Metric.infDist x (T.toContinuousLinearMap.ker : Set E)) := by
          rw [ENNReal.ofReal_div_of_pos hd_pos, ofReal_norm]
          rfl
  have hgamma_pos : 0 < reducedMinModulus T :=
    lt_of_lt_of_le (ENNReal.inv_pos.mpr ENNReal.coe_ne_top) hlower
  have hT_clm0 : T.toContinuousLinearMap ≠ 0 := fun h0 ↦ hT0 <| by
    ext x
    simpa [AdjointableMap.toContinuousLinearMap_apply] using DFunLike.congr_fun h0 x
  have hgamma_ne_top : reducedMinModulus T ≠ ⊤ :=
    ContinuousLinearMap.extendedReducedMinModulus_ne_top_of_ne_zero hT_clm0
  have hgamma_real_pos : 0 < (reducedMinModulus T).toReal :=
    ENNReal.toReal_pos hgamma_pos.ne' hgamma_ne_top
  have hnorm_le : ‖moorePenrose T‖ ≤ (reducedMinModulus T).toReal⁻¹ := by
    refine (moorePenrose T).opNorm_le_bound (inv_nonneg.mpr hgamma_real_pos.le) fun y ↦ ?_
    set w : E := moorePenrose T y
    by_cases hw0 : w = 0
    · rw [hw0, norm_zero]
      positivity
    · have hPw : (moorePenrose T * T) w = w := by
        change (moorePenrose T * T * moorePenrose T) y = moorePenrose T y
        rw [hmp.2.1]
      have hd_w : Metric.infDist w (T.toContinuousLinearMap.ker : Set E) = ‖w‖ := by
        rw [infDist_ker_eq_norm_moorePenrose_mul_self hT w, hPw]
      have hmul : (reducedMinModulus T).toReal * ‖w‖ ≤ ‖T w‖ := by
        simpa [hd_w, AdjointableMap.toContinuousLinearMap_apply] using
          ContinuousLinearMap.toReal_extendedReducedMinModulus_mul_infDist_le hT_clm0 w
      let Q : AdjointableEnd A E := T * moorePenrose T
      have hQ_idem : Q * Q = Q := by
        calc Q * Q = (T * moorePenrose T * T) * moorePenrose T := by simp only [Q, mul_assoc]
          _ = T * moorePenrose T := by rw [hmp.1]
      have hQ_sa : star Q = Q := hmp.2.2.1
      have horth : ⟪Q y, (1 - Q) y⟫_A = 0 := by
        rw [Q.inner_map_left, ← AdjointableMap.star_apply, hQ_sa, ← AdjointableMap.mul_apply,
          mul_sub, mul_one, hQ_idem, sub_self, AdjointableMap.zero_apply,
          _root_.CStarModule.inner_zero_right]
      have horth' : ⟪(1 - Q) y, Q y⟫_A = 0 := by
        rw [← star_inner, horth, star_zero]
      have hsplit : y = Q y + (1 - Q) y := by
        rw [AdjointableMap.sub_apply', AdjointableMap.one_apply, add_sub_cancel]
      have hpyth : ⟪y, y⟫_A = ⟪Q y, Q y⟫_A + ⟪(1 - Q) y, (1 - Q) y⟫_A := by
        conv_lhs => rw [hsplit]
        rw [_root_.CStarModule.inner_add_left, _root_.CStarModule.inner_add_right,
          _root_.CStarModule.inner_add_right, horth, horth', add_zero, zero_add]
      have hQy_le : ‖Q y‖ ≤ ‖y‖ := by
        have hle_inner : ⟪Q y, Q y⟫_A ≤ ⟪y, y⟫_A := by
          rw [hpyth]
          exact le_add_of_nonneg_right inner_self_nonneg
        have hsq : ‖Q y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [_root_.CStarModule.norm_sq_eq A, _root_.CStarModule.norm_sq_eq A]
          exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_inner inner_self_nonneg
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq
      have hTw_le : ‖T w‖ ≤ ‖y‖ := by
        simpa [w, Q, AdjointableMap.mul_apply] using hQy_le
      rw [le_inv_mul_iff₀ hgamma_real_pos]
      exact hmul.trans hTw_le
  have hupper : reducedMinModulus T ≤ ((‖moorePenrose T‖₊ : ℝ≥0∞)⁻¹) := by
    rw [ENNReal.le_inv_iff_mul_le]
    have hcoe : (‖moorePenrose T‖₊ : ℝ≥0∞) ≤ (reducedMinModulus T)⁻¹ := by
      calc (‖moorePenrose T‖₊ : ℝ≥0∞)
          = ENNReal.ofReal ‖moorePenrose T‖ := (ofReal_norm (moorePenrose T)).symm
        _ ≤ ENNReal.ofReal (reducedMinModulus T).toReal⁻¹ := ENNReal.ofReal_le_ofReal hnorm_le
        _ = (reducedMinModulus T)⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos hgamma_real_pos, ENNReal.ofReal_toReal hgamma_ne_top]
    calc reducedMinModulus T * (‖moorePenrose T‖₊ : ℝ≥0∞)
        ≤ reducedMinModulus T * (reducedMinModulus T)⁻¹ :=
          mul_le_mul_of_nonneg_left hcoe zero_le
      _ = 1 := ENNReal.mul_inv_cancel hgamma_pos.ne' hgamma_ne_top
  exact le_antisymm hupper hlower

/-- Real-valued Moore--Penrose formula: for a nonzero closed-range operator `T`,
`(reducedMinModulus T).toReal = ‖moorePenrose T‖⁻¹`. -/
theorem toReal_reducedMinModulus_eq_inv_norm_moorePenrose {T : AdjointableEnd A E}
    (hT : IsClosedRange T) (hT0 : T ≠ 0) :
    (reducedMinModulus T).toReal = ‖moorePenrose T‖⁻¹ := by
  rw [reducedMinModulus_eq_inv_norm_moorePenrose hT hT0, ENNReal.toReal_inv,
    ENNReal.coe_toReal, AdjointableMap.norm_def]
  rfl

private lemma mapsTo_moorePenrose_range_pow_succ {T : AdjointableEnd A E} (hT : IsSemiRegular T)
    (n : ℕ) :
    Set.MapsTo (moorePenrose T) (Set.range ⇑(T ^ (n + 1))) (Set.range ⇑(T ^ n)) := by
  rintro _ ⟨z, rfl⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨moorePenrose T ((T ^ 1) z), rfl⟩
  · have hmp := (StarRing.isMoorePenroseInverse_iff.mp hT.isClosedRange.isMoorePenroseInverse).1
    have hker : moorePenrose T ((T ^ (n + 1)) z) - (T ^ n) z ∈
        T.toContinuousLinearMap.ker := by
      rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
        AdjointableMap.toContinuousLinearMap_apply, map_sub, sub_eq_zero]
      rw [pow_succ']
      change (T * moorePenrose T * T) ((T ^ n) z) = T ((T ^ n) z)
      rw [hmp]
    obtain ⟨w, hw⟩ := hT.ker_le_range_pow hn hker
    have hlin : (T.toContinuousLinearMap.toLinearMap ^ n) w = (T ^ n) w := by
      rw [← ContinuousLinearMap.toLinearMap_pow_eq,
        ← AdjointableMap.toContinuousLinearMap_apply, toContinuousLinearMap_pow_eq]
      rfl
    have hw' : (T ^ n) w = moorePenrose T ((T ^ (n + 1)) z) - (T ^ n) z :=
      hlin.symm.trans hw
    refine ⟨w + z, ?_⟩
    rw [map_add, hw', sub_add_cancel]

/-- For a semi-regular operator `T : AdjointableEnd A E`, every power `T ^ n` has closed range. -/
theorem IsSemiRegular.isClosedRange_pow {T : AdjointableEnd A E} (hT : IsSemiRegular T) (n : ℕ) :
    IsClosedRange (T ^ n) := by
  induction n with
  | zero =>
    rw [isClosedRange_iff, pow_zero]
    have h1 : Set.range ⇑(1 : AdjointableEnd A E) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ ⟨x, rfl⟩
    rw [h1]
    exact isClosed_univ
  | succ n ih =>
    rw [isClosedRange_iff]
    have hset : Set.range ⇑(T ^ (n + 1)) =
        Set.range ⇑T ∩ (moorePenrose T) ⁻¹' (Set.range ⇑(T ^ n)) := by
      ext y
      constructor
      · intro hy
        refine ⟨?_, mapsTo_moorePenrose_range_pow_succ hT n hy⟩
        obtain ⟨z, rfl⟩ := hy
        rw [pow_succ']
        exact ⟨(T ^ n) z, rfl⟩
      · rintro ⟨hyT, hyMP⟩
        obtain ⟨w, hw⟩ := hyMP
        refine ⟨w, ?_⟩
        rw [pow_succ', AdjointableMap.mul_apply, hw]
        exact apply_moorePenrose_of_mem_range hT.isClosedRange hyT
    rw [hset]
    exact (isClosedRange_iff.mp hT.isClosedRange).inter
      ((isClosedRange_iff.mp ih).preimage (moorePenrose T).toContinuousLinearMap.continuous)

/-- The hyperrange $\mathcal{R}^\infty(T)$ of a semi-regular operator `T` is norm-closed. -/
theorem IsSemiRegular.isClosed_hyperrange {T : AdjointableEnd A E} (hT : IsSemiRegular T) :
    IsClosed (hyperrange T : Set E) := by
  have hset : (hyperrange T : Set E) = ⋂ n : ℕ, Set.range ⇑(T ^ n) := by
    ext x
    rw [SetLike.mem_coe, Set.mem_iInter, mem_hyperrange_iff]
    exact forall_congr' fun n ↦ by simp [Set.mem_range]
  rw [hset]
  exact isClosed_iInter fun n ↦ isClosedRange_iff.mp (hT.isClosedRange_pow n)

/-- For a semi-regular operator `T`, `moorePenrose T` leaves `hyperrange T` invariant. -/
theorem IsSemiRegular.mapsTo_moorePenrose_hyperrange {T : AdjointableEnd A E}
    (hT : IsSemiRegular T) :
    Set.MapsTo (moorePenrose T) (hyperrange T) (hyperrange T) := by
  intro y hy
  rw [SetLike.mem_coe, mem_hyperrange_iff] at hy ⊢
  intro n
  exact mapsTo_moorePenrose_range_pow_succ hT n (hy (n + 1))

/-- For a semi-regular operator `T`, `T` maps `hyperrange T` surjectively onto itself:
`(hyperrange T).map T.toContinuousLinearMap.toLinearMap = hyperrange T`. -/
theorem IsSemiRegular.map_hyperrange_eq {T : AdjointableEnd A E} (hT : IsSemiRegular T) :
    (hyperrange T).map T.toContinuousLinearMap.toLinearMap = hyperrange T := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact T.toContinuousLinearMap.mapsTo_hyperrange hx
  · intro y hy
    refine ⟨moorePenrose T y, hT.mapsTo_moorePenrose_hyperrange hy, ?_⟩
    have hyT : y ∈ Set.range ⇑T := by
      simpa using mem_hyperrange_iff.mp hy 1
    exact apply_moorePenrose_of_mem_range hT.isClosedRange hyT

/-- Elementwise hyperrange surjectivity: every `x ∈ hyperrange T` has a preimage in
`hyperrange T`. -/
theorem IsSemiRegular.exists_mem_hyperrange_apply_eq {T : AdjointableEnd A E}
    (hT : IsSemiRegular T) {x : E} (hx : x ∈ hyperrange T) :
    ∃ y ∈ hyperrange T, T y = x := by
  have hx' : x ∈ (hyperrange T).map T.toContinuousLinearMap.toLinearMap := by
    rw [hT.map_hyperrange_eq]
    exact hx
  obtain ⟨y, hy, hyx⟩ := hx'
  exact ⟨y, hy, hyx⟩

private lemma norm_lam_mul_moorePenrose_lt_one {T : AdjointableEnd A E} (hT : IsSemiRegular T)
    (hT0 : T ≠ 0) {lam : ℂ} (hlam : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T) :
    ‖lam • moorePenrose T‖ < 1 := by
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isClosedRange.isMoorePenroseInverse
  have hTd0 : moorePenrose T ≠ 0 := fun h0 ↦ hT0 <| by
    calc T = T * moorePenrose T * T := hmp.1.symm
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hTd_pos : 0 < ‖moorePenrose T‖ := norm_pos_iff.mpr hTd0
  rw [reducedMinModulus_eq_inv_norm_moorePenrose hT.isClosedRange hT0] at hlam
  have hlt : ‖lam‖ < ‖moorePenrose T‖⁻¹ := by
    rw [← ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr hTd_pos),
      ENNReal.ofReal_inv_of_pos hTd_pos, ofReal_norm, ofReal_norm]
    exact hlam
  rw [norm_smul, ← lt_div_iff₀ hTd_pos, div_eq_mul_inv, one_mul]
  exact hlt

private lemma hyperrange_sub_smul_invariant_data {T : AdjointableEnd A E} (hT : IsSemiRegular T)
    (hT0 : T ≠ 0) {lam : ℂ} (hlam : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T) :
    let K : AdjointableEnd A E := lam • moorePenrose T
    ‖K‖ < 1 ∧
      let R : AdjointableEnd A E :=
        ↑(Units.oneSub K (norm_lam_mul_moorePenrose_lt_one hT hT0 hlam))⁻¹
      ‖R‖ ≤ (1 - ‖lam‖ * ‖moorePenrose T‖)⁻¹ ∧
      Set.MapsTo R (hyperrange T) (hyperrange T) := by
  have hK : ‖lam • moorePenrose T‖ < 1 := norm_lam_mul_moorePenrose_lt_one hT hT0 hlam
  let K : AdjointableEnd A E := lam • moorePenrose T
  let u := Units.oneSub K hK
  let R : AdjointableEnd A E := ↑u⁻¹
  refine ⟨hK, ?_, ?_⟩
  · have hR_eq : R = ∑' n : ℕ, K ^ n := by
      change ↑(Units.oneSub K hK)⁻¹ = ∑' n : ℕ, K ^ n
      rfl
    have h1_le : ‖(1 : AdjointableEnd A E)‖ ≤ 1 := by
      have hsq : ‖(1 : AdjointableEnd A E)‖ * ‖(1 : AdjointableEnd A E)‖ =
          ‖(1 : AdjointableEnd A E)‖ := by
        simpa [star_one, one_mul] using
          (CStarRing.norm_star_mul_self (x := (1 : AdjointableEnd A E))).symm
      rcases eq_or_lt_of_le (norm_nonneg (1 : AdjointableEnd A E)) with h0 | hpos
      · rw [← h0]; exact zero_le_one
      · exact le_of_eq ((mul_eq_right₀ hpos.ne').mp hsq)
    have hbound := tsum_geometric_le_of_norm_lt_one K hK
    have hnormK : ‖K‖ = ‖lam‖ * ‖moorePenrose T‖ := norm_smul lam (moorePenrose T)
    rw [← hR_eq, hnormK] at hbound
    linarith
  · intro y hy
    have hsum : Summable fun n : ℕ ↦ K ^ n := summable_geometric_of_norm_lt_one hK
    let evalY : AdjointableEnd A E →L[ℂ] E :=
      LinearMap.mkContinuous
        { toFun := fun S ↦ S y
          map_add' := fun S₁ S₂ ↦ rfl
          map_smul' := fun c S ↦ rfl }
        ‖y‖ fun S ↦ by simpa [mul_comm] using S.le_opNorm y
    have hRy : R y = ∑' n : ℕ, (K ^ n) y := by
      have hR_eq : R = ∑' n : ℕ, K ^ n := rfl
      change evalY R = ∑' n : ℕ, evalY (K ^ n)
      rw [hR_eq]
      exact evalY.map_tsum hsum
    have hpow_mem : ∀ n : ℕ, (K ^ n) y ∈ hyperrange T := by
      intro n
      induction n with
      | zero => simpa using hy
      | succ n ih =>
        rw [pow_succ', AdjointableMap.mul_apply]
        change (lam • moorePenrose T) ((K ^ n) y) ∈ hyperrange T
        rw [AdjointableMap.smul_apply']
        exact (hyperrange T).smul_mem lam (hT.mapsTo_moorePenrose_hyperrange ih)
    rw [hRy]
    have hsum_y : Summable fun n : ℕ ↦ (K ^ n) y := evalY.summable hsum
    exact hT.isClosed_hyperrange.mem_of_tendsto hsum_y.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun n ↦ Submodule.sum_mem _ fun i _ ↦ hpow_mem i)

private lemma stability_aux {T : AdjointableEnd A E} (hT : IsSemiRegular T) (hT0 : T ≠ 0)
    {lam : ℂ} (hlam : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T) :
    IsSemiRegular (T - lam • 1) ∧
      reducedMinModulus T - (‖lam‖₊ : ℝ≥0∞) ≤ reducedMinModulus (T - lam • 1) ∧
      hyperrange T ≤ hyperrange (T - lam • 1) := by
  obtain ⟨hK, hR_norm, hR_inv⟩ := hyperrange_sub_smul_invariant_data hT hT0 hlam
  let K : AdjointableEnd A E := lam • moorePenrose T
  let u := Units.oneSub K (norm_lam_mul_moorePenrose_lt_one hT hT0 hlam)
  let R : AdjointableEnd A E := ↑u⁻¹
  have hu_val : (u : AdjointableEnd A E) = 1 - K := rfl
  have hKR : (1 - K) * R = 1 := by rw [← hu_val]; exact u.mul_inv
  have hRK : R * (1 - K) = 1 := by rw [← hu_val]; exact u.inv_mul
  have hhyper_sub : hyperrange T ≤ hyperrange (T - lam • 1) := by
    have hstep : ∀ y ∈ hyperrange T, ∃ z ∈ hyperrange T, (T - lam • 1) z = y := by
      intro y hy
      have hRy_mem : R y ∈ hyperrange T := hR_inv hy
      have hRy_range : R y ∈ Set.range ⇑T := by
        simpa using mem_hyperrange_iff.mp hRy_mem 1
      refine ⟨moorePenrose T (R y), hT.mapsTo_moorePenrose_hyperrange hRy_mem, ?_⟩
      calc (T - lam • 1) (moorePenrose T (R y))
          = T (moorePenrose T (R y)) - lam • moorePenrose T (R y) := by
            rw [AdjointableMap.sub_apply', AdjointableMap.smul_apply', AdjointableMap.one_apply]
        _ = R y - K (R y) := by
            rw [apply_moorePenrose_of_mem_range hT.isClosedRange hRy_range]
            rfl
        _ = ((1 - K) * R) y := by
            rw [AdjointableMap.mul_apply, AdjointableMap.sub_apply', AdjointableMap.one_apply]
        _ = y := by rw [hKR, AdjointableMap.one_apply]
    have hpow_step : ∀ n : ℕ, ∀ y ∈ hyperrange T,
        ∃ w : E, ((T - lam • 1) ^ n) w = y := by
      intro n
      induction n with
      | zero => intro y _; exact ⟨y, rfl⟩
      | succ n ih =>
        intro y hy
        obtain ⟨z, hz, hzy⟩ := hstep y hy
        obtain ⟨w, hw⟩ := ih z hz
        exact ⟨w, by rw [pow_succ', AdjointableMap.mul_apply, hw, hzy]⟩
    intro y hy
    rw [mem_hyperrange_iff]
    exact fun n ↦ hpow_step n y hy
  have hker_le : (T - lam • 1).toContinuousLinearMap.ker ≤ hyperrange T := by
    intro x hx
    have hTx : T x = lam • x := by
      rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
        AdjointableMap.toContinuousLinearMap_apply, AdjointableMap.sub_apply',
        AdjointableMap.smul_apply', AdjointableMap.one_apply, sub_eq_zero] at hx
      exact hx
    by_cases hlam0 : lam = 0
    · subst hlam0
      rw [zero_smul] at hTx
      exact hT.ker_le_hyperrange (by simpa [LinearMap.mem_ker,
        AdjointableMap.toContinuousLinearMap_apply] using hTx)
    · rw [mem_hyperrange_iff]
      intro n
      have hpowx : (T ^ n) x = lam ^ n • x := by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', AdjointableMap.mul_apply, ih, map_smul, hTx, smul_smul, mul_comm,
            ← pow_succ']
      refine ⟨(lam ^ n)⁻¹ • x, ?_⟩
      rw [map_smul, hpowx, smul_smul, inv_mul_cancel₀ (pow_ne_zero n hlam0), one_smul]
  have hmp := StarRing.isMoorePenroseInverse_iff.mp hT.isClosedRange.isMoorePenroseInverse
  have hTd0 : moorePenrose T ≠ 0 := fun h0 ↦ hT0 <| by
    calc T = T * moorePenrose T * T := hmp.1.symm
      _ = 0 := by rw [h0, mul_zero, zero_mul]
  have hTd_pos : 0 < ‖moorePenrose T‖ := norm_pos_iff.mpr hTd0
  have hgamma_eq : reducedMinModulus T = (‖moorePenrose T‖₊ : ℝ≥0∞)⁻¹ :=
    reducedMinModulus_eq_inv_norm_moorePenrose hT.isClosedRange hT0
  have hdiff_pos : 0 < ‖moorePenrose T‖⁻¹ - ‖lam‖ := by
    have h1 : ‖lam‖ * ‖moorePenrose T‖ < 1 := by simpa [K, norm_smul] using hK
    rw [sub_pos, ← one_div, lt_div_iff₀ hTd_pos]
    exact h1
  have hdist_bound : ∀ x : E,
      (‖moorePenrose T‖⁻¹ - ‖lam‖) *
        Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E) ≤
        ‖(T - lam • 1) x‖ := by
    intro x
    let P : AdjointableEnd A E := moorePenrose T * T
    let u₀ : E := (1 - P) x
    have hTu₀ : T u₀ = 0 := by
      have hTP : T * P = T := by
        change T * (moorePenrose T * T) = T
        rw [← mul_assoc, hmp.1]
      dsimp [u₀]
      rw [map_sub, ← AdjointableMap.mul_apply, hTP, sub_self]
    have hu₀_hyper : u₀ ∈ hyperrange T :=
      hT.ker_le_hyperrange (by
        simpa [LinearMap.mem_ker, AdjointableMap.toContinuousLinearMap_apply] using hTu₀)
    let w : E := R u₀
    have hw_hyper : w ∈ hyperrange T := hR_inv hu₀_hyper
    have hw_range : w ∈ Set.range ⇑T := by
      simpa using mem_hyperrange_iff.mp hw_hyper 1
    have h1Kw : (1 - K) w = u₀ := by
      change ((1 - K) * R) u₀ = u₀
      rw [hKR, AdjointableMap.one_apply]
    have hw_ker : w ∈ ((T - lam • 1).toContinuousLinearMap.ker : Set E) := by
      have hw_eq : w = u₀ + lam • moorePenrose T w := by
        have := h1Kw
        rw [AdjointableMap.sub_apply', AdjointableMap.one_apply] at this
        have hKw : K w = lam • moorePenrose T w := by
          simp [K, AdjointableMap.smul_apply']
        rw [hKw] at this
        exact eq_add_of_sub_eq this
      have hTw : T w = lam • w := by
        calc T w = T (u₀ + lam • moorePenrose T w) := congrArg T hw_eq
          _ = T u₀ + lam • T (moorePenrose T w) := by rw [map_add, map_smul]
          _ = lam • w := by
              rw [hTu₀, zero_add, apply_moorePenrose_of_mem_range hT.isClosedRange hw_range]
      rw [SetLike.mem_coe, LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
        AdjointableMap.toContinuousLinearMap_apply, AdjointableMap.sub_apply',
        AdjointableMap.smul_apply', AdjointableMap.one_apply, hTw, sub_self]
    have h1Kxw : (1 - K) (x - w) = moorePenrose T ((T - lam • 1) x) := by
      rw [map_sub, h1Kw, AdjointableMap.sub_apply', AdjointableMap.one_apply]
      have hKx : K x = lam • moorePenrose T x := by simp [K, AdjointableMap.smul_apply']
      have hu₀_eq : u₀ = x - moorePenrose T (T x) := rfl
      rw [hKx, hu₀_eq, AdjointableMap.sub_apply', AdjointableMap.smul_apply',
        AdjointableMap.one_apply, map_sub, map_smul]
      abel
    have hxw : x - w = R (moorePenrose T ((T - lam • 1) x)) := by
      calc x - w = (R * (1 - K)) (x - w) := by rw [hRK, AdjointableMap.one_apply]
        _ = R ((1 - K) (x - w)) := rfl
        _ = R (moorePenrose T ((T - lam • 1) x)) := congrArg R h1Kxw
    have hnorm_xw : ‖x - w‖ ≤
        (1 - ‖lam‖ * ‖moorePenrose T‖)⁻¹ * ‖moorePenrose T‖ * ‖(T - lam • 1) x‖ := by
      rw [hxw]
      calc ‖R (moorePenrose T ((T - lam • 1) x))‖
          ≤ ‖R‖ * ‖moorePenrose T ((T - lam • 1) x)‖ := R.le_opNorm _
        _ ≤ ‖R‖ * (‖moorePenrose T‖ * ‖(T - lam • 1) x‖) :=
            mul_le_mul_of_nonneg_left ((moorePenrose T).le_opNorm _) (norm_nonneg _)
        _ ≤ (1 - ‖lam‖ * ‖moorePenrose T‖)⁻¹ * (‖moorePenrose T‖ * ‖(T - lam • 1) x‖) :=
            mul_le_mul_of_nonneg_right hR_norm (by positivity)
        _ = (1 - ‖lam‖ * ‖moorePenrose T‖)⁻¹ * ‖moorePenrose T‖ * ‖(T - lam • 1) x‖ := by ring
    have hcoeff : (1 - ‖lam‖ * ‖moorePenrose T‖)⁻¹ * ‖moorePenrose T‖ =
        (‖moorePenrose T‖⁻¹ - ‖lam‖)⁻¹ := by
      have hsub : 1 - ‖lam‖ * ‖moorePenrose T‖ =
          (‖moorePenrose T‖⁻¹ - ‖lam‖) * ‖moorePenrose T‖ := by
        rw [sub_mul, inv_mul_cancel₀ hTd_pos.ne']
      rw [hsub, mul_inv, mul_assoc, inv_mul_cancel₀ hTd_pos.ne', mul_one]
    have hdist_le : Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E) ≤
        (‖moorePenrose T‖⁻¹ - ‖lam‖)⁻¹ * ‖(T - lam • 1) x‖ := by
      calc Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E)
          ≤ dist x w := Metric.infDist_le_dist_of_mem hw_ker
        _ = ‖x - w‖ := dist_eq_norm x w
        _ ≤ (‖moorePenrose T‖⁻¹ - ‖lam‖)⁻¹ * ‖(T - lam • 1) x‖ := hcoeff ▸ hnorm_xw
    calc (‖moorePenrose T‖⁻¹ - ‖lam‖) *
          Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E)
        ≤ (‖moorePenrose T‖⁻¹ - ‖lam‖) * ((‖moorePenrose T‖⁻¹ - ‖lam‖)⁻¹ * ‖(T - lam • 1) x‖) :=
          mul_le_mul_of_nonneg_left hdist_le hdiff_pos.le
      _ = ‖(T - lam • 1) x‖ := by
          rw [← mul_assoc, mul_inv_cancel₀ hdiff_pos.ne', one_mul]
  have hsub_eq : reducedMinModulus T - (‖lam‖₊ : ℝ≥0∞) =
      ENNReal.ofReal (‖moorePenrose T‖⁻¹ - ‖lam‖) := by
    rw [hgamma_eq, ENNReal.ofReal_sub _ (norm_nonneg _), ENNReal.ofReal_inv_of_pos hTd_pos,
      ofReal_norm, ofReal_norm]
    rfl
  have hgamma_ge : reducedMinModulus T - (‖lam‖₊ : ℝ≥0∞) ≤ reducedMinModulus (T - lam • 1) := by
    rw [hsub_eq, reducedMinModulus, ContinuousLinearMap.extendedReducedMinModulus_def]
    refine le_sInf ?_
    rintro _ ⟨x, hxker, rfl⟩
    have hd_pos : 0 < Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E) :=
      (ContinuousLinearMap.infDist_ker_pos_iff (T - lam • 1).toContinuousLinearMap x).mpr hxker
    have hreal : ‖moorePenrose T‖⁻¹ - ‖lam‖ ≤
        ‖(T - lam • 1).toContinuousLinearMap x‖ /
          Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E) := by
      rw [le_div_iff₀ hd_pos]
      simpa [AdjointableMap.toContinuousLinearMap_apply] using hdist_bound x
    calc ENNReal.ofReal (‖moorePenrose T‖⁻¹ - ‖lam‖)
        ≤ ENNReal.ofReal
            (‖(T - lam • 1).toContinuousLinearMap x‖ /
              Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E)) :=
          ENNReal.ofReal_le_ofReal hreal
      _ = (‖(T - lam • 1).toContinuousLinearMap x‖₊ : ℝ≥0∞) /
            ENNReal.ofReal
              (Metric.infDist x ((T - lam • 1).toContinuousLinearMap.ker : Set E)) := by
          rw [ENNReal.ofReal_div_of_pos hd_pos, ofReal_norm]
          rfl
  have hgamma_lam_pos : 0 < reducedMinModulus (T - lam • 1) :=
    lt_of_lt_of_le (hsub_eq ▸ ENNReal.ofReal_pos.mpr hdiff_pos) hgamma_ge
  have hclosed_lam : IsClosed ((T - lam • 1).toContinuousLinearMap.range : Set E) :=
    (ContinuousLinearMap.extendedReducedMinModulus_pos_iff_isClosed_range
      (T - lam • 1).toContinuousLinearMap).mp hgamma_lam_pos
  have hsemi_lam : IsSemiRegular (T - lam • 1) := by
    rw [IsSemiRegular, ContinuousLinearMap.isSemiRegular_iff_ker_le_hyperrange]
    exact ⟨hclosed_lam, hker_le.trans hhyper_sub⟩
  exact ⟨hsemi_lam, hgamma_ge, hhyper_sub⟩

/-- **Mbekhta--Aiena perturbation stability**: if `T : AdjointableEnd A E` is semi-regular and
`(‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T`, then `T - lam • 1` is semi-regular. -/
theorem IsSemiRegular.sub_smul_isSemiRegular {T : AdjointableEnd A E} (hT : IsSemiRegular T)
    {lam : ℂ} (hlam : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T) :
    IsSemiRegular (T - lam • 1) := by
  by_cases hT0 : T = 0
  · subst hT0
    have hsub : Subsingleton E := ContinuousLinearMap.isSemiRegular_zero_iff.mp hT
    have h0 : (0 : AdjointableEnd A E) - lam • 1 = 0 := by
      ext x; exact Subsingleton.elim _ _
    rwa [h0]
  · exact (stability_aux hT hT0 hlam).1

/-- **Reduced minimum modulus lower bound under perturbation**: if `T` is semi-regular and
`(‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T`, then
`reducedMinModulus T - (‖lam‖₊ : ℝ≥0∞) ≤ reducedMinModulus (T - lam • 1)`. -/
theorem IsSemiRegular.reducedMinModulus_sub_smul_ge {T : AdjointableEnd A E}
    (hT : IsSemiRegular T) {lam : ℂ} (hlam : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T) :
    reducedMinModulus T - (‖lam‖₊ : ℝ≥0∞) ≤ reducedMinModulus (T - lam • 1) := by
  by_cases hT0 : T = 0
  · subst hT0
    have hsub : Subsingleton E := ContinuousLinearMap.isSemiRegular_zero_iff.mp hT
    have h0 : (0 : AdjointableEnd A E) - lam • 1 = 0 := by
      ext x; exact Subsingleton.elim _ _
    rw [h0]
    exact tsub_le_self
  · exact (stability_aux hT hT0 hlam).2.1

/-- **Hyperrange inclusion under small perturbations**: if `T` is semi-regular and
`(‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T`, then `hyperrange T ≤ hyperrange (T - lam • 1)`. -/
theorem IsSemiRegular.hyperrange_le_hyperrange_sub_smul {T : AdjointableEnd A E}
    (hT : IsSemiRegular T) {lam : ℂ} (hlam : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T) :
    hyperrange T ≤ hyperrange (T - lam • 1) := by
  by_cases hT0 : T = 0
  · subst hT0
    have hsub : Subsingleton E := ContinuousLinearMap.isSemiRegular_zero_iff.mp hT
    have h0 : (0 : AdjointableEnd A E) - lam • 1 = 0 := by
      ext x; exact Subsingleton.elim _ _
    rw [h0]
  · exact (stability_aux hT hT0 hlam).2.2

/-- **Hyperrange constancy on half-radius disks**: if `T` is semi-regular and
`2 * (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T`, then `hyperrange (T - lam • 1) = hyperrange T`. -/
theorem IsSemiRegular.hyperrange_sub_smul_eq {T : AdjointableEnd A E} (hT : IsSemiRegular T)
    {lam : ℂ} (hlam : 2 * (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T) :
    hyperrange (T - lam • 1) = hyperrange T := by
  have hlam1 : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T := by
    have hle : (‖lam‖₊ : ℝ≥0∞) ≤ 2 * (‖lam‖₊ : ℝ≥0∞) := by
      calc (‖lam‖₊ : ℝ≥0∞) = 1 * (‖lam‖₊ : ℝ≥0∞) := (one_mul _).symm
        _ ≤ 2 * (‖lam‖₊ : ℝ≥0∞) := mul_le_mul_of_nonneg_right one_le_two zero_le
    exact lt_of_le_of_lt hle hlam
  have h1 : hyperrange T ≤ hyperrange (T - lam • 1) := hT.hyperrange_le_hyperrange_sub_smul hlam1
  have hT_lam : IsSemiRegular (T - lam • 1) := hT.sub_smul_isSemiRegular hlam1
  have hlam_neg : (‖-lam‖₊ : ℝ≥0∞) < reducedMinModulus (T - lam • 1) := by
    rw [nnNorm_neg]
    have hlt : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus T - (‖lam‖₊ : ℝ≥0∞) := by
      by_cases htop : reducedMinModulus T = ⊤
      · rw [htop, ENNReal.top_sub ENNReal.coe_ne_top]
        exact ENNReal.coe_lt_top
      · have htoReal : 2 * ‖lam‖ < (reducedMinModulus T).toReal := by
          have h2 : ENNReal.ofReal (2 * ‖lam‖) = 2 * (‖lam‖₊ : ℝ≥0∞) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_norm]
            rfl
          rw [← ENNReal.ofReal_toReal htop, ← h2] at hlam
          exact (ENNReal.ofReal_lt_ofReal_iff
            (ENNReal.toReal_pos (lt_of_le_of_lt zero_le hlam1).ne' htop)).mp hlam
        have hnorm0 : 0 ≤ ‖lam‖ := norm_nonneg lam
        rw [← ENNReal.ofReal_toReal htop, ContinuousLinearMap.coe_nnnorm_eq_ofReal,
          ← ENNReal.ofReal_sub _ hnorm0, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        linarith
    exact lt_of_lt_of_le hlt (hT.reducedMinModulus_sub_smul_ge hlam1)
  have h2 : hyperrange (T - lam • 1) ≤ hyperrange T := by
    have hsub := hT_lam.hyperrange_le_hyperrange_sub_smul hlam_neg
    rwa [neg_smul, sub_neg_eq_add, sub_add_cancel] at hsub
  exact le_antisymm h2 h1

private lemma exists_ball_semiRegular_and_hyperrange_eq {T : AdjointableEnd A E} {mu : ℂ}
    (hmu : mu ∈ semiRegularResolvent T) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball mu r ⊆ semiRegularResolvent T ∧
      ∀ lam ∈ Metric.ball mu r, hyperrange (T - lam • 1) = hyperrange (T - mu • 1) := by
  have hS : IsSemiRegular (T - mu • 1) := mem_semiRegularResolvent_iff.mp hmu
  have hpos : 0 < reducedMinModulus (T - mu • 1) :=
    (ContinuousLinearMap.extendedReducedMinModulus_pos_iff_isClosed_range _).mpr hS.isClosed_range
  let m : ℝ≥0∞ := min 1 (reducedMinModulus (T - mu • 1))
  have hm_pos : 0 < m := lt_min zero_lt_one hpos
  have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  let r : ℝ := m.toReal / 2
  have hr_pos : 0 < r := half_pos (ENNReal.toReal_pos hm_pos.ne' hm_ne_top)
  have htwo_lt : ∀ lam ∈ Metric.ball mu r,
      2 * (‖lam - mu‖₊ : ℝ≥0∞) < reducedMinModulus (T - mu • 1) := by
    intro lam hlam
    rw [Metric.mem_ball, Complex.dist_eq] at hlam
    have hlt_r : (‖lam - mu‖₊ : ℝ≥0∞) < ENNReal.ofReal r := by
      rw [ContinuousLinearMap.coe_nnnorm_eq_ofReal]
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hlam
    have h2r : 2 * ENNReal.ofReal r = m := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      dsimp [r]
      rw [mul_div_cancel₀ _ (by norm_num), ENNReal.ofReal_toReal hm_ne_top]
    calc 2 * (‖lam - mu‖₊ : ℝ≥0∞)
        < 2 * ENNReal.ofReal r := by
          simpa [mul_comm] using
            ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) two_ne_zero ENNReal.ofNat_ne_top hlt_r
      _ = m := h2r
      _ ≤ reducedMinModulus (T - mu • 1) := min_le_right _ _
  refine ⟨r, hr_pos, ?_, ?_⟩
  · intro lam hlam
    have htwo := htwo_lt lam hlam
    have hlam1 : (‖lam - mu‖₊ : ℝ≥0∞) < reducedMinModulus (T - mu • 1) := by
      have hle : (‖lam - mu‖₊ : ℝ≥0∞) ≤ 2 * (‖lam - mu‖₊ : ℝ≥0∞) := by
        calc (‖lam - mu‖₊ : ℝ≥0∞) = 1 * (‖lam - mu‖₊ : ℝ≥0∞) := (one_mul _).symm
          _ ≤ 2 * (‖lam - mu‖₊ : ℝ≥0∞) := mul_le_mul_of_nonneg_right one_le_two zero_le
      exact lt_of_le_of_lt hle htwo
    rw [mem_semiRegularResolvent_iff,
      show T - lam • (1 : AdjointableEnd A E) = (T - mu • 1) - (lam - mu) • 1 by
        rw [sub_smul, sub_sub_sub_cancel_right]]
    exact hS.sub_smul_isSemiRegular hlam1
  · intro lam hlam
    rw [show T - lam • (1 : AdjointableEnd A E) = (T - mu • 1) - (lam - mu) • 1 by
      rw [sub_smul, sub_sub_sub_cancel_right]]
    exact hS.hyperrange_sub_smul_eq (htwo_lt lam hlam)

/-- The semi-regular resolvent `semiRegularResolvent T` is an open subset of `ℂ`. -/
theorem isOpen_semiRegularResolvent (T : AdjointableEnd A E) :
    IsOpen (semiRegularResolvent T) := by
  rw [Metric.isOpen_iff]
  intro mu hmu
  obtain ⟨r, hr, hball, _⟩ := exists_ball_semiRegular_and_hyperrange_eq hmu
  exact ⟨r, hr, hball⟩

/-- **Connected-component hyperrange constancy**: on any preconnected subset `Ω ⊆
semiRegularResolvent T`, the hyperrange `hyperrange (T - lam • 1)` is constant in `lam ∈ Ω`. -/
theorem hyperrange_sub_smul_eq_of_isPreconnected (T : AdjointableEnd A E) {Ω : Set ℂ}
    (hΩ : Ω ⊆ semiRegularResolvent T) (hconn : IsPreconnected Ω) {lam lam₀ : ℂ}
    (hlam : lam ∈ Ω) (hlam₀ : lam₀ ∈ Ω) :
    hyperrange (T - lam • 1) = hyperrange (T - lam₀ • 1) := by
  let U : Set ℂ :=
    {z : ℂ | z ∈ semiRegularResolvent T ∧ hyperrange (T - z • 1) = hyperrange (T - lam₀ • 1)}
  let V : Set ℂ :=
    {z : ℂ | z ∈ semiRegularResolvent T ∧ hyperrange (T - z • 1) ≠ hyperrange (T - lam₀ • 1)}
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    intro mu ⟨hmu, hmu_eq⟩
    obtain ⟨r, hr, hball, hconst⟩ := exists_ball_semiRegular_and_hyperrange_eq hmu
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, (hconst z hz).trans hmu_eq⟩⟩
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro mu ⟨hmu, hmu_ne⟩
    obtain ⟨r, hr, hball, hconst⟩ := exists_ball_semiRegular_and_hyperrange_eq hmu
    exact ⟨r, hr, fun z hz ↦ ⟨hball hz, by rwa [hconst z hz]⟩⟩
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z ⟨_, hz1⟩ ⟨_, hz2⟩
    exact hz2 hz1
  have hsub : Ω ⊆ U ∪ V := fun z hz ↦ by
    by_cases heq : hyperrange (T - z • 1) = hyperrange (T - lam₀ • 1)
    · exact Or.inl ⟨hΩ hz, heq⟩
    · exact Or.inr ⟨hΩ hz, heq⟩
  have hne : (Ω ∩ U).Nonempty := ⟨lam₀, hlam₀, hΩ hlam₀, rfl⟩
  exact (hconn.subset_left_of_subset_union hU_open hV_open hdisj hsub hne hlam).2

end CompleteHilbertModule

/-! ### 4. Unilateral Shift Witnesses on `StandardModule A ℕ` -/

section ShiftWitnesses

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

section PrivateShiftHelpers

private noncomputable local instance instNormedAddCommGroupStd :
    NormedAddCommGroup (StandardModule A ℕ) := StandardModule.instNormedAddCommGroup
private noncomputable local instance instNormedSpaceStd :
    NormedSpace ℂ (StandardModule A ℕ) := StandardModule.instNormedSpaceComplex
private noncomputable local instance instCStarModuleStd :
    CStarModule A (StandardModule A ℕ) := StandardModule.instCStarModule
private local instance instCompleteSpaceStd :
    CompleteSpace (StandardModule A ℕ) := StandardModule.instCompleteSpace
private noncomputable local instance instZeroEndStd :
    Zero (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instZero
private noncomputable local instance instOneEndStd :
    One (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instOne
private noncomputable local instance instMulEndStd :
    Mul (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instMul
private noncomputable local instance instPowNatEndStd :
    Pow (AdjointableEnd A (StandardModule A ℕ)) ℕ := AdjointableMap.instPowNat
private noncomputable local instance instAddCommGroupEndStd :
    AddCommGroup (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instAddCommGroup
private noncomputable local instance instNormedAddCommGroupEndStd :
    NormedAddCommGroup (AdjointableEnd A (StandardModule A ℕ)) :=
  AdjointableMap.instNormedAddCommGroup
private noncomputable local instance instNormedSpaceEndStd :
    NormedSpace ℂ (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instNormedSpaceComplex
private noncomputable local instance instRingEndStd :
    Ring (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instRing
private noncomputable local instance instNormedRingEndStd :
    NormedRing (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instNormedRing
private noncomputable local instance instStarEndStd :
    Star (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instStar
private noncomputable local instance instStarRingEndStd :
    StarRing (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instStarRing
private noncomputable local instance instCStarRingEndStd :
    CStarRing (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instCStarRing

private lemma isMoorePenroseInverse_rightShift_leftShift :
    StarRing.IsMoorePenroseInverse
      (StandardModule.rightShift A) (StandardModule.leftShift A) := by
  rw [StarRing.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_assoc, StandardModule.leftShift_mul_rightShift, mul_one]
  · rw [StandardModule.leftShift_mul_rightShift, one_mul]
  · rw [star_mul, StandardModule.star_leftShift, StandardModule.star_rightShift]
  · rw [StandardModule.leftShift_mul_rightShift, star_one]

private lemma isMoorePenroseInverse_leftShift_rightShift :
    StarRing.IsMoorePenroseInverse
      (StandardModule.leftShift A) (StandardModule.rightShift A) := by
  have h := StarRing.isMoorePenroseInverse_iff.mp
    (isMoorePenroseInverse_rightShift_leftShift (A := A))
  exact StarRing.isMoorePenroseInverse_iff.mpr ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end PrivateShiftHelpers

/-- The Moore--Penrose inverse of `StandardModule.rightShift A` is
`StandardModule.leftShift A`. -/
theorem moorePenrose_rightShift :
    moorePenrose (StandardModule.rightShift A) = StandardModule.leftShift A :=
  (eq_moorePenrose_of_isMoorePenroseInverse isMoorePenroseInverse_rightShift_leftShift).symm

/-- The Moore--Penrose inverse of `StandardModule.leftShift A` is
`StandardModule.rightShift A`. -/
theorem moorePenrose_leftShift :
    moorePenrose (StandardModule.leftShift A) = StandardModule.rightShift A :=
  (eq_moorePenrose_of_isMoorePenroseInverse isMoorePenroseInverse_leftShift_rightShift).symm

/-- The unilateral right shift `StandardModule.rightShift A` is semi-regular. -/
theorem isSemiRegular_rightShift : IsSemiRegular (StandardModule.rightShift A) := by
  have hclosed : IsClosedRange (StandardModule.rightShift A) :=
    isClosedRange_iff_isMoorePenroseInvertible.mpr
      ⟨StandardModule.leftShift A, isMoorePenroseInverse_rightShift_leftShift⟩
  have hinj : Function.Injective (StandardModule.rightShift A).toContinuousLinearMap := by
    intro a b hab
    have := congrArg (StandardModule.leftShift A) hab
    simpa only [AdjointableMap.toContinuousLinearMap_apply, ← AdjointableMap.mul_apply,
      StandardModule.leftShift_mul_rightShift, AdjointableMap.one_apply] using this
  exact ContinuousLinearMap.isSemiRegular_of_injective_of_isClosed_range hinj
    (by simpa [range_toContinuousLinearMap_eq] using isClosedRange_iff.mp hclosed)

/-- The unilateral left shift `StandardModule.leftShift A` is semi-regular. -/
theorem isSemiRegular_leftShift : IsSemiRegular (StandardModule.leftShift A) :=
  ContinuousLinearMap.isSemiRegular_of_surjective fun y ↦ by
    obtain ⟨x, hx⟩ := StandardModule.leftShift_surjective y
    exact ⟨x, hx⟩

/-- The hyperrange of `StandardModule.rightShift A` is `⊥`. -/
theorem hyperrange_rightShift : hyperrange (StandardModule.rightShift A) = ⊥ := by
  let _ : NormedAddCommGroup (StandardModule A ℕ) := StandardModule.instNormedAddCommGroup
  let _ : NormedSpace ℂ (StandardModule A ℕ) := StandardModule.instNormedSpaceComplex
  let _ : Ring (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instRing
  have hpow_zero : ∀ (n : ℕ) (y : StandardModule A ℕ) (k : ℕ),
      k < n → ((StandardModule.rightShift A ^ n) y) k = 0 := by
    intro n
    induction n with
    | zero => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro y k hk
      rw [pow_succ', AdjointableMap.mul_apply]
      cases k with
      | zero => exact StandardModule.rightShift_apply_zero _
      | succ m =>
        rw [StandardModule.rightShift_apply_succ]
        exact ih y m (Nat.succ_lt_succ_iff.mp hk)
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  ext k
  obtain ⟨y, hy⟩ := mem_hyperrange_iff.mp hx (k + 1)
  rw [← hy, hpow_zero (k + 1) y k (Nat.lt_succ_self k), StandardModule.zero_apply]

/-- The hyperrange of `StandardModule.leftShift A` is `⊤`. -/
theorem hyperrange_leftShift : hyperrange (StandardModule.leftShift A) = ⊤ := by
  let _ : NormedAddCommGroup (StandardModule A ℕ) := StandardModule.instNormedAddCommGroup
  let _ : NormedSpace ℂ (StandardModule A ℕ) := StandardModule.instNormedSpaceComplex
  let _ : Ring (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instRing
  rw [eq_top_iff]
  intro x _
  rw [mem_hyperrange_iff]
  intro n
  have hpow : StandardModule.leftShift A ^ n * StandardModule.rightShift A ^ n = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc StandardModule.leftShift A ^ (n + 1) * StandardModule.rightShift A ^ (n + 1)
          = StandardModule.leftShift A ^ n *
              (StandardModule.leftShift A * StandardModule.rightShift A) *
              StandardModule.rightShift A ^ n := by
            rw [pow_succ, pow_succ']; simp only [mul_assoc]
        _ = StandardModule.leftShift A ^ n * StandardModule.rightShift A ^ n := by
            rw [StandardModule.leftShift_mul_rightShift, mul_one]
        _ = 1 := ih
  refine ⟨(StandardModule.rightShift A ^ n) x, ?_⟩
  change (StandardModule.leftShift A ^ n * StandardModule.rightShift A ^ n) x = x
  rw [hpow, AdjointableMap.one_apply]

section NontrivialAlgebra

variable [Nontrivial A]

section PrivateNontrivialHelpers

private noncomputable local instance instNormedAddCommGroupStd' :
    NormedAddCommGroup (StandardModule A ℕ) := StandardModule.instNormedAddCommGroup
private noncomputable local instance instNormedSpaceStd' :
    NormedSpace ℂ (StandardModule A ℕ) := StandardModule.instNormedSpaceComplex
private noncomputable local instance instNormedAddCommGroupEndStd' :
    NormedAddCommGroup (AdjointableEnd A (StandardModule A ℕ)) :=
  AdjointableMap.instNormedAddCommGroup
private noncomputable local instance instNormedRingEndStd' :
    NormedRing (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instNormedRing
private noncomputable local instance instStarEndStd' :
    Star (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instStar
private noncomputable local instance instStarRingEndStd' :
    StarRing (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instStarRing
private noncomputable local instance instCStarRingEndStd' :
    CStarRing (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instCStarRing

private lemma norm_rightShift_eq_one : ‖StandardModule.rightShift A‖ = 1 := by
  refine le_antisymm ?_ ?_
  · exact (StandardModule.rightShift A).opNorm_le_bound zero_le_one fun a ↦ by
      rw [StandardModule.norm_rightShift_apply, one_mul]
  · obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
    let x := StandardModule.singleMap A ℕ 0 a₀
    have hx_pos : 0 < ‖x‖ := by
      rw [StandardModule.norm_singleMap_apply]
      exact norm_pos_iff.mpr ha₀
    have hle := (StandardModule.rightShift A).le_opNorm x
    rw [StandardModule.norm_rightShift_apply] at hle
    exact (le_mul_iff_one_le_left hx_pos).mp hle

private lemma norm_leftShift_eq_one : ‖StandardModule.leftShift A‖ = 1 := by
  rw [← StandardModule.star_rightShift, norm_star, norm_rightShift_eq_one]

private lemma rightShift_ne_zero : StandardModule.rightShift A ≠ 0 := by
  intro h0
  have h1 := norm_rightShift_eq_one (A := A)
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

private lemma leftShift_ne_zero : StandardModule.leftShift A ≠ 0 := by
  intro h0
  have h1 := norm_leftShift_eq_one (A := A)
  rw [h0, norm_zero] at h1
  exact zero_ne_one h1

end PrivateNontrivialHelpers

/-- Over any nontrivial `C*`-algebra `A`, `reducedMinModulus (rightShift A) = 1`. -/
theorem reducedMinModulus_rightShift :
    reducedMinModulus (StandardModule.rightShift A) = 1 := by
  rw [reducedMinModulus_eq_inv_norm_moorePenrose isSemiRegular_rightShift.isClosedRange
    rightShift_ne_zero, moorePenrose_rightShift]
  have hnn : ‖StandardModule.leftShift A‖₊ = 1 := by
    ext
    exact norm_leftShift_eq_one
  simp [hnn]

/-- Over any nontrivial `C*`-algebra `A`, `reducedMinModulus (leftShift A) = 1`. -/
theorem reducedMinModulus_leftShift :
    reducedMinModulus (StandardModule.leftShift A) = 1 := by
  rw [reducedMinModulus_eq_inv_norm_moorePenrose isSemiRegular_leftShift.isClosedRange
    leftShift_ne_zero, moorePenrose_leftShift]
  have hnn : ‖StandardModule.rightShift A‖₊ = 1 := by
    ext
    exact norm_rightShift_eq_one
  simp [hnn]

/-- On `StandardModule A ℕ` (over any nontrivial `A`), the open unit disk `Metric.ball 0 1` lies
in `semiRegularResolvent (rightShift A)`, and `hyperrange (rightShift A - lam • 1) = ⊥` for
all `lam ∈ Metric.ball 0 1`. -/
theorem ball_subset_semiRegularResolvent_rightShift :
    Metric.ball (0 : ℂ) 1 ⊆ semiRegularResolvent (StandardModule.rightShift A) ∧
      ∀ lam ∈ Metric.ball (0 : ℂ) 1,
        hyperrange (StandardModule.rightShift A - lam • 1) = ⊥ := by
  let _ : NormedAddCommGroup (StandardModule A ℕ) := StandardModule.instNormedAddCommGroup
  let _ : NormedSpace ℂ (StandardModule A ℕ) := StandardModule.instNormedSpaceComplex
  let _ : AddCommGroup (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instAddCommGroup
  let _ : Module ℂ (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instModuleComplex
  have hball : Metric.ball (0 : ℂ) 1 ⊆ semiRegularResolvent (StandardModule.rightShift A) := by
    intro lam hlam
    rw [Metric.mem_ball, dist_zero_right] at hlam
    have hlt : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus (StandardModule.rightShift A) := by
      rw [reducedMinModulus_rightShift, ENNReal.coe_lt_one_iff]
      exact hlam
    exact mem_semiRegularResolvent_iff.mpr (isSemiRegular_rightShift.sub_smul_isSemiRegular hlt)
  refine ⟨hball, fun lam hlam ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have heq := hyperrange_sub_smul_eq_of_isPreconnected (StandardModule.rightShift A) hball
    (convex_ball (0 : ℂ) 1).isPreconnected hlam h0
  simpa [hyperrange_rightShift] using heq

/-- On `StandardModule A ℕ` (over any nontrivial `A`), the open unit disk `Metric.ball 0 1` lies
in `semiRegularResolvent (leftShift A)`, and `hyperrange (leftShift A - lam • 1) = ⊤` for
all `lam ∈ Metric.ball 0 1`. -/
theorem ball_subset_semiRegularResolvent_leftShift :
    Metric.ball (0 : ℂ) 1 ⊆ semiRegularResolvent (StandardModule.leftShift A) ∧
      ∀ lam ∈ Metric.ball (0 : ℂ) 1,
        hyperrange (StandardModule.leftShift A - lam • 1) = ⊤ := by
  let _ : NormedAddCommGroup (StandardModule A ℕ) := StandardModule.instNormedAddCommGroup
  let _ : NormedSpace ℂ (StandardModule A ℕ) := StandardModule.instNormedSpaceComplex
  let _ : AddCommGroup (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instAddCommGroup
  let _ : Module ℂ (AdjointableEnd A (StandardModule A ℕ)) := AdjointableMap.instModuleComplex
  have hball : Metric.ball (0 : ℂ) 1 ⊆ semiRegularResolvent (StandardModule.leftShift A) := by
    intro lam hlam
    rw [Metric.mem_ball, dist_zero_right] at hlam
    have hlt : (‖lam‖₊ : ℝ≥0∞) < reducedMinModulus (StandardModule.leftShift A) := by
      rw [reducedMinModulus_leftShift, ENNReal.coe_lt_one_iff]
      exact hlam
    exact mem_semiRegularResolvent_iff.mpr (isSemiRegular_leftShift.sub_smul_isSemiRegular hlt)
  refine ⟨hball, fun lam hlam ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have heq := hyperrange_sub_smul_eq_of_isPreconnected (StandardModule.leftShift A) hball
    (convex_ball (0 : ℂ) 1).isPreconnected hlam h0
  simpa [hyperrange_leftShift] using heq

end NontrivialAlgebra

end ShiftWitnesses

end PaperLib.CStarModule.AdjointableEnd
