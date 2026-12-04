/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import PaperLib.Analysis.Complex.HardySpace.HankelOperator
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Fourier.Hardy.Compact
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Analysis.Normed.Module.Quotient
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Sarason's Algebra $H^\infty(\mathbb{T}) + C(\mathbb{T})$, Nehari, and Hartman's Theorem

This module develops Sarason's closed subalgebra $H^\infty(\mathbb{T}) + C(\mathbb{T})$ of
$L^\infty(\mathbb{T})$ on `UnitAddCircle`, Nehari's theorem on best analytic approximation,
Hartman's characterization of compact Hankel operators, and non-finite-rank compact witnesses
under standard Lean axioms.

## Main declarations

* `AddCircle.continuousCircleSubalgebra`, `AddCircle.isClosed_continuousCircleSubalgebra`,
  `AddCircle.exists_mem_hardy_inf_continuousCircleSubalgebra_norm_sub_lt`: continuous symbols and
  Fejér distance lemma.
* `AddCircle.norm_integral_mul_fourier_one_mul_le_norm_hardyHankel`,
  `AddCircle.norm_integral_mul_fourier_one_mul_polynomial_le`,
  `AddCircle.norm_integral_mul_le_norm_hardyHankel_of_mem_H10`,
  `AddCircle.exists_mem_hardyMultiplierAlgebra_norm_sub_eq_norm_hardyHankel`,
  `AddCircle.norm_hardyHankel_eq_sInf`: Nehari's theorem and Hankel norm distance formula.
* `AddCircle.sarasonAlgebra`, `AddCircle.sarasonAlgebra_def`, `AddCircle.mem_sarasonAlgebra_iff`,
  `AddCircle.sarasonAlgebra_eq_sup`, `AddCircle.isClosed_sarasonAlgebra`: closedness and
  subalgebra structure of $H^\infty(\mathbb{T}) + C(\mathbb{T})$.
* `AddCircle.isCompactOperator_hankel_iff_mem_sarasonAlgebra`,
  `AddCircle.isCompactOperator_hardyHankel_iff_mem_sarasonAlgebra`: Hartman's theorem.
* `AddCircle.isCompactOperator_hardyHankel_continuousMap`,
  `AddCircle.fourierLp_neg_one_mem_sarasonAlgebra_not_hardy`, `AddCircle.expISinCircle`,
  `AddCircle.expISinCircle_apply`, `AddCircle.norm_expISinCircle_apply`,
  `AddCircle.not_isRationalCircleFunction_expISinCircle`,
  `AddCircle.isCompactOperator_and_not_hasFiniteRange_hardyHankel_expISinCircle`: sharpness
  witnesses separating compact Hankel operators from finite-rank ones.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace

namespace AddCircle
open TauCeti

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

/-! ### Continuous circle subalgebra and Fejér distance lemma -/

section ContinuousSubalgebra

/-- Embedding `C(UnitAddCircle, ℂ)` into `L^∞(𝕋)` via `ContinuousMap.toLp` is an isometry. -/
theorem norm_continuousMap_toLp_unitAddCircle (f : C(UnitAddCircle, ℂ)) :
    ‖ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f‖ = ‖f‖ := by
  rw [ContinuousMap.toLp_def,
    congrArg (fun T : (UnitAddCircle →ᵇ ℂ) →L[ℂ] Lp ℂ ∞ μT ↦ T _)
      (BoundedContinuousFunction.toLp_top_eq_toLpTop (α := UnitAddCircle) (E := ℂ)
        (𝕜 := ℂ) μT),
    BoundedContinuousFunction.norm_toLpTop]
  exact (ContinuousMap.linearIsometryBoundedOfCompact UnitAddCircle ℂ ℂ).norm_map f

private lemma continuousMap_toLp_one :
    ContinuousMap.toLp ∞ μT ℂ (1 : C(UnitAddCircle, ℂ)) = 1 := Lp.ext <| by
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT (1 : C(UnitAddCircle, ℂ)),
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t ht h1
  rw [ht, ContinuousMap.one_apply, h1, Pi.one_apply]

private lemma continuousMap_toLp_mul (f g : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp ∞ μT ℂ (f * g) =
      ContinuousMap.toLp ∞ μT ℂ f * ContinuousMap.toLp ∞ μT ℂ g := Lp.ext <| by
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT (f * g),
    Lp.coeFn_mul (ContinuousMap.toLp ∞ μT ℂ f) (ContinuousMap.toLp ∞ μT ℂ g),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT f,
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT g] with t hfg hmul hf hg
  rw [hfg, ContinuousMap.mul_apply, hmul, Pi.mul_apply, hf, hg]

private lemma continuousMap_toLp_algebraMap (c : ℂ) :
    ContinuousMap.toLp ∞ μT ℂ (algebraMap ℂ C(UnitAddCircle, ℂ) c) =
      algebraMap ℂ (Lp ℂ ∞ μT) c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, continuousMap_toLp_one,
    ← Algebra.algebraMap_eq_smul_one]

/-- The closed subalgebra $C(\mathbb{T}) \subset L^\infty(\mathbb{T})$ of essentially bounded
classes possessing a continuous representative on `UnitAddCircle`. -/
def continuousCircleSubalgebra :
    Subalgebra ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) where
  carrier := {a | ∃ f : C(UnitAddCircle, ℂ),
    a = ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f}
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f * g, (continuousMap_toLp_mul f g).symm⟩
  one_mem' := ⟨1, continuousMap_toLp_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨f + g, (map_add (ContinuousMap.toLp ∞ μT ℂ) f g).symm⟩
  zero_mem' := ⟨0, (map_zero (ContinuousMap.toLp ∞ μT ℂ)).symm⟩
  algebraMap_mem' c :=
    ⟨algebraMap ℂ C(UnitAddCircle, ℂ) c, (continuousMap_toLp_algebraMap c).symm⟩

/-- Unapplied definitional equality for `AddCircle.continuousCircleSubalgebra`. -/
theorem continuousCircleSubalgebra_def :
    (continuousCircleSubalgebra : Set (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) =
      Set.range (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ) := by
  ext a; simp only [SetLike.mem_coe, Set.mem_range]; constructor
  · rintro ⟨f, rfl⟩; exact ⟨f, rfl⟩
  · rintro ⟨f, rfl⟩; exact ⟨f, rfl⟩

/-- Membership characterization for `AddCircle.continuousCircleSubalgebra`. -/
@[simp, grind =] theorem mem_continuousCircleSubalgebra_iff
    (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    a ∈ continuousCircleSubalgebra ↔
      ∃ f : C(UnitAddCircle, ℂ),
        a = ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f := Iff.rfl

/-- Every continuous circle function defines an element of
`AddCircle.continuousCircleSubalgebra`. -/
theorem continuousMap_toLp_mem_continuousCircleSubalgebra (f : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f ∈
      continuousCircleSubalgebra :=
  ⟨f, rfl⟩

/-- `AddCircle.continuousCircleSubalgebra` is closed in $L^\infty(\mathbb{T})$. -/
theorem isClosed_continuousCircleSubalgebra :
    IsClosed (continuousCircleSubalgebra : Set (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) := by
  rw [continuousCircleSubalgebra_def]
  have hisom : Isometry (ContinuousMap.toLp ∞ μT ℂ) :=
    AddMonoidHomClass.isometry_of_norm _ norm_continuousMap_toLp_unitAddCircle
  exact hisom.isClosedEmbedding.isClosed_range

/-- Every $L^\infty$ Fourier monomial belongs to `AddCircle.continuousCircleSubalgebra`. -/
theorem fourierLp_mem_continuousCircleSubalgebra (k : ℤ) :
    fourierLp (T := 1) ∞ k ∈ continuousCircleSubalgebra :=
  ⟨fourier k, rfl⟩

private lemma circleCesaroMean_congr_ae {N : ℕ} {u v : UnitAddCircle → ℂ}
    (huv : u =ᵐ[μT] v) (x : UnitAddCircle) :
    circleCesaroMean N u x = circleCesaroMean N v x := by
  simp_rw [circleCesaroMean_apply, circlePartialSum_apply, fourierCoeff_congr_ae huv]

private lemma circleCesaroMean_sub_apply (N : ℕ) {u v : UnitAddCircle → ℂ}
    (hu : Integrable u μT) (hv : Integrable v μT) (x : UnitAddCircle) :
    circleCesaroMean N (u - v) x = circleCesaroMean N u x - circleCesaroMean N v x := by
  rw [circleCesaroMean_eq_circleConv N (hu.sub hv), circleCesaroMean_eq_circleConv N hu,
    circleCesaroMean_eq_circleConv N hv,
    circleConv_sub_right_of_continuous_left (continuous_circleFejerKernel N) hu hv, Pi.sub_apply]

private lemma circleCesaroMeanLp_eq_toLp (N : ℕ) (f : Lp ℂ ∞ μT) :
    circleCesaroMeanLp ∞ N f =
      ContinuousMap.toLp ∞ μT ℂ ⟨circleCesaroMean N (⇑f), continuous_circleCesaroMean N (⇑f)⟩ :=
  Lp.ext <| by
    let g : C(UnitAddCircle, ℂ) :=
      ⟨circleCesaroMean N (⇑f), continuous_circleCesaroMean N (⇑f)⟩
    filter_upwards [coeFn_circleCesaroMeanLp ∞ N f,
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT g] with t ht1 ht2
    rw [ht1, ht2]
    rfl

private lemma circleCesaroMeanLp_toLp_unitAddCircle (N : ℕ) (f : C(UnitAddCircle, ℂ)) :
    circleCesaroMeanLp ∞ N (ContinuousMap.toLp ∞ μT ℂ f) =
      ContinuousMap.toLp ∞ μT ℂ (circleCesaroMeanContinuousMap N f) := Lp.ext <| by
  filter_upwards [coeFn_circleCesaroMeanLp ∞ N (ContinuousMap.toLp ∞ μT ℂ f),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT (circleCesaroMeanContinuousMap N f)] with
    t ht hcm
  rw [ht, hcm, coe_circleCesaroMeanContinuousMap]
  exact circleCesaroMean_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT f) t

private lemma circleCesaroMeanLp_sub_toLp (N : ℕ) (f : C(UnitAddCircle, ℂ)) (h : Lp ℂ ∞ μT) :
    circleCesaroMeanLp ∞ N (ContinuousMap.toLp ∞ μT ℂ f - h) =
      ContinuousMap.toLp ∞ μT ℂ (circleCesaroMeanContinuousMap N f) -
        circleCesaroMeanLp ∞ N h := by
  rw [← circleCesaroMeanLp_toLp_unitAddCircle N f]
  refine Lp.ext ?_
  filter_upwards [coeFn_circleCesaroMeanLp ∞ N (ContinuousMap.toLp ∞ μT ℂ f - h),
    Lp.coeFn_sub (circleCesaroMeanLp ∞ N (ContinuousMap.toLp ∞ μT ℂ f))
      (circleCesaroMeanLp ∞ N h),
    coeFn_circleCesaroMeanLp ∞ N (ContinuousMap.toLp ∞ μT ℂ f),
    coeFn_circleCesaroMeanLp ∞ N h] with t hsub hcoe hf hh
  rw [hsub, hcoe, Pi.sub_apply, hf, hh,
    circleCesaroMean_congr_ae (Lp.coeFn_sub (ContinuousMap.toLp ∞ μT ℂ f) h),
    circleCesaroMean_sub_apply N
      ((Lp.memLp _).integrable le_top) ((Lp.memLp _).integrable le_top)]

private lemma circleCesaroMeanLp_mem_hardyMultiplierAlgebra (N : ℕ) {h : Lp ℂ ∞ μT}
    (hh : h ∈ hardyMultiplierAlgebra) :
    circleCesaroMeanLp ∞ N h ∈ hardyMultiplierAlgebra := by
  rw [mem_hardyMultiplierAlgebra_iff]
  intro n hn
  rw [fourierCoeff_congr_ae (coeFn_circleCesaroMeanLp ∞ N h)]
  have hfun : circleCesaroMean N (⇑h) = ∑ k ∈ Finset.Ioo (-(N : ℤ)) N,
      fun t : UnitAddCircle ↦ (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff (⇑h) k) *
        fourier k t := by
    ext t; rw [circleCesaroMean_eq_sum]; simp only [Finset.sum_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hint : ∀ k ∈ Finset.Ioo (-(N : ℤ)) N, Integrable (fun t : UnitAddCircle ↦
      (((1 - |(k : ℝ)| / N : ℝ) : ℂ) * fourierCoeff (⇑h) k) * fourier k t) μT :=
    fun k _ ↦ (continuous_const.mul (fourier k).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [hfun, congr_fun (fourierCoeff.sum _ _ hint) n, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  split_ifs with hkn
  · subst hkn; rw [(mem_hardyMultiplierAlgebra_iff h).mp hh n hn, mul_zero, mul_one]
  · rw [mul_zero]

/-- **Fejér distance lemma** for continuous symbols: for any $f \in C(\mathbb{T})$,
$h \in H^\infty(\mathbb{T})$, and $\varepsilon > 0$, there exists an analytic continuous symbol
$a \in H^\infty(\mathbb{T}) \cap C(\mathbb{T})$ satisfying
$\|f - a\|_\infty < \|f - h\|_\infty + \varepsilon$. -/
theorem exists_mem_hardy_inf_continuousCircleSubalgebra_norm_sub_lt
    (f : C(UnitAddCircle, ℂ)) (h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    (hh : h ∈ TauCeti.hardyMultiplierAlgebra) (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ TauCeti.hardyMultiplierAlgebra ⊓ continuousCircleSubalgebra,
      ‖ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f - a‖ <
        ‖ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f - h‖ + ε := by
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (tendsto_norm_circleCesaroMeanContinuousMap_sub f) ε hε
  have hN' : ‖circleCesaroMeanContinuousMap N f - f‖ < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_norm] using hN N le_rfl
  let a := circleCesaroMeanLp ∞ N h
  refine ⟨a, ⟨circleCesaroMeanLp_mem_hardyMultiplierAlgebra N hh,
    ⟨⟨circleCesaroMean N (⇑h), continuous_circleCesaroMean N (⇑h)⟩,
      circleCesaroMeanLp_eq_toLp N h⟩⟩, ?_⟩
  have h1 : ‖ContinuousMap.toLp ∞ μT ℂ f -
      ContinuousMap.toLp ∞ μT ℂ (circleCesaroMeanContinuousMap N f)‖ < ε := by
    rw [← map_sub, norm_continuousMap_toLp_unitAddCircle, norm_sub_rev]; exact hN'
  have h2 : ‖ContinuousMap.toLp ∞ μT ℂ (circleCesaroMeanContinuousMap N f) - a‖ ≤
      ‖ContinuousMap.toLp ∞ μT ℂ f - h‖ := by
    rw [← circleCesaroMeanLp_sub_toLp N f h]; exact norm_circleCesaroMeanLp_le ∞ N _
  linarith [norm_sub_le_norm_sub_add_norm_sub (ContinuousMap.toLp ∞ μT ℂ f)
    (ContinuousMap.toLp ∞ μT ℂ (circleCesaroMeanContinuousMap N f)) a]

end ContinuousSubalgebra

/-! ### Nehari's Theorem -/

section Nehari

private lemma star_compMeasurePreserving_neg_mem_hardySubmodule (h : HardySpace) :
    star (Lp.compMeasurePreserving (fun x ↦ -x) (Measure.measurePreserving_neg μT)
      (h : Lp ℂ 2 μT)) ∈ hardySubmodule := by
  rw [mem_hardySubmodule_iff]
  intro n hn
  rw [Lp.fourierCoeff_star, Lp.fourierCoeff_compMeasurePreserving_neg, neg_neg,
    HardySpace.fourierCoeff_eq_zero h hn, star_zero]

private def hardyReflectConj (h : HardySpace) : HardySpace :=
  ⟨star (Lp.compMeasurePreserving (fun x ↦ -x) (Measure.measurePreserving_neg μT)
    (h : Lp ℂ 2 μT)), star_compMeasurePreserving_neg_mem_hardySubmodule h⟩

private lemma norm_hardyReflectConj (h : HardySpace) : ‖hardyReflectConj h‖ = ‖h‖ := by
  rw [← Submodule.norm_coe, ← Submodule.norm_coe h]
  change ‖star (Lp.compMeasurePreserving (fun x ↦ -x) (Measure.measurePreserving_neg μT)
    (h : Lp ℂ 2 μT))‖ = ‖(h : Lp ℂ 2 μT)‖
  rw [norm_star, Lp.norm_compMeasurePreserving]

private lemma hardyFlip_symm_hardyReflectConj (h : HardySpace) :
    (hardyFlip.symm (hardyReflectConj h) : Lp ℂ 2 μT) =
      fourierLp (T := 1) ∞ (-1) • star (h : Lp ℂ 2 μT) := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  refine Lp.ext (((Lp.memLp _).integrable h12).ae_eq_of_forall_fourierCoeff_eq
    ((Lp.memLp _).integrable h12) fun n ↦ ?_)
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [(mem_hardySubmodule_orthogonal_iff _).mp (hardyFlip.symm (hardyReflectConj h)).property k,
      fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star,
      HardySpace.fourierCoeff_eq_zero h (by omega), star_zero]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
    have hnk : n = -(k : ℤ) - 1 := by omega
    rw [hnk, ← negativeHardyBasis_repr _ k, negativeHardyBasis_repr_hardyFlip_symm,
      hardyBasis_repr]
    dsimp only [hardyReflectConj]
    rw [Lp.fourierCoeff_star, Lp.fourierCoeff_compMeasurePreserving_neg, neg_neg,
      fourierCoeff_fourierLp_smul, Lp.fourierCoeff_star]
    congr 2
    omega

/-- Bilinear Hardy pairing bound for Hankel operators: for all $h_1, h_2 \in H^2(\mathbb{T})$,
$\|\int \varphi(t) e_1(t) h_1(t) h_2(t)\,dt\| \le \|H_\varphi\| \|h_1\| \|h_2\|$. -/
theorem norm_integral_mul_fourier_one_mul_le_norm_hardyHankel
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (h₁ h₂ : TauCeti.HardySpace) :
    ‖∫ t, φ t * (fourier (T := 1) 1 t *
        (h₁ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t *
        (h₂ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t)
      ∂AddCircle.haarAddCircle (T := 1)‖ ≤ ‖hardyHankel φ‖ * ‖h₁‖ * ‖h₂‖ := by
  have hid : ⟪hardyReflectConj h₁, hardyHankel φ h₂⟫_ℂ =
      ∫ t, φ t * (fourier (T := 1) 1 t * (h₁ : Lp ℂ 2 μT) t * (h₂ : Lp ℂ 2 μT) t) ∂μT := by
    rw [hardyHankel_apply,
      ← hardyFlip.symm.inner_map_map (hardyReflectConj h₁) (hardyFlip (hankel φ h₂)),
      LinearIsometryEquiv.symm_apply_apply, hankel_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    rw [L2.inner_def, Lp.multiplicationOperator_apply, hardyFlip_symm_hardyReflectConj h₁]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp_smul (T := 1) (-1) (star (h₁ : Lp ℂ 2 μT)),
      Lp.coeFn_star (h₁ : Lp ℂ 2 μT), Lp.coeFn_lpSMul (r := 2) φ (h₂ : Lp ℂ 2 μT)] with
      t h1 hst h2
    rw [h1, hst, Pi.star_apply, h2, Pi.smul_apply', smul_eq_mul]
    simp only [RCLike.inner_apply, map_mul, ← Complex.star_def, star_star]
    rw [Complex.star_def, ← fourier_neg, neg_neg]
    ring
  rw [← hid]
  calc
    ‖⟪hardyReflectConj h₁, hardyHankel φ h₂⟫_ℂ‖
        ≤ ‖hardyReflectConj h₁‖ * ‖hardyHankel φ h₂‖ := norm_inner_le_norm _ _
    _ ≤ ‖h₁‖ * (‖hardyHankel φ‖ * ‖h₂‖) := by
        rw [norm_hardyReflectConj]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖hardyHankel φ‖ * ‖h₁‖ * ‖h₂‖ := by ring

private lemma norm_sub_eq_norm_one_sub_conj_mul {z α : ℂ} (hz : ‖z‖ = 1) :
    ‖z - α‖ = ‖1 - starRingEnd ℂ α * z‖ := by
  have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hz
    rw [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith
  have hsq : Complex.normSq (z - α) = Complex.normSq (1 - starRingEnd ℂ α * z) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (1 - α.re ^ 2 - α.im ^ 2) * hz2
  have hnorm2 : ‖z - α‖ ^ 2 = ‖1 - starRingEnd ℂ α * z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, hsq]
  nlinarith [norm_nonneg (z - α), norm_nonneg (1 - starRingEnd ℂ α * z)]

private lemma norm_blaschke_factor_eq_one {z α : ℂ} (hz : ‖z‖ = 1) (hα : ‖α‖ < 1) :
    ‖(z - α) / (1 - starRingEnd ℂ α * z)‖ = 1 := by
  have hden : 1 - starRingEnd ℂ α * z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have hnorm := congrArg norm h
    rw [norm_one, norm_mul, Complex.norm_conj, hz, mul_one] at hnorm
    linarith
  rw [norm_div, norm_sub_eq_norm_one_sub_conj_mul hz, div_self (norm_ne_zero_iff.mpr hden)]

private lemma norm_multiset_prod_eq_one {M : Multiset ℂ} (hM : ∀ x ∈ M, ‖x‖ = 1) :
    ‖M.prod‖ = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | @cons a M ih =>
    rw [Multiset.prod_cons, norm_mul, hM a (Multiset.mem_cons_self _ _),
      ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx), one_mul]

private lemma differentiableAt_multiset_prod {ι : Type*} (M : Multiset ι) (f : ι → ℂ → ℂ)
    (w : ℂ) (hf : ∀ α ∈ M, DifferentiableAt ℂ (f α) w) :
    DifferentiableAt ℂ (fun z ↦ (M.map (fun α ↦ f α z)).prod) w := by
  induction M using Multiset.induction_on with
  | empty =>
    simpa only [Multiset.map_zero, Multiset.prod_zero] using differentiableAt_const (1 : ℂ)
  | @cons α M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hf α (Multiset.mem_cons_self _ _)).mul
      (ih fun β hβ ↦ hf β (Multiset.mem_cons_of_mem hβ))

private def blaschkeRadialSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma blaschkeRadialSeq_pos (n : ℕ) : 0 < blaschkeRadialSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [blaschkeRadialSeq]; linarith

private lemma blaschkeRadialSeq_lt_one (n : ℕ) : blaschkeRadialSeq n < 1 :=
  sub_lt_self 1 (by positivity)

private lemma tendsto_blaschkeRadialSeq : Tendsto blaschkeRadialSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).congr fun n ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

private lemma continuousOn_to_hardyMultiplierAlgebra {F : ℂ → ℂ}
    (hc : ContinuousOn F (Metric.closedBall 0 1))
    (hd : DifferentiableOn ℂ F (Metric.ball 0 1)) :
    ContinuousMap.toLp ∞ μT ℂ ⟨fun t : UnitAddCircle ↦ F (AddCircle.toCircle t : ℂ),
      hc.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
        fun _ ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩ ∈
      hardyMultiplierAlgebra := by
  obtain ⟨M, hM⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn hc
  let fC : C(UnitAddCircle, ℂ) := ⟨fun t ↦ F (AddCircle.toCircle t : ℂ),
    hc.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
      fun _ ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
  refine (mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae hd
    (fun w hw ↦ hM w (ball_subset_closedBall hw)) blaschkeRadialSeq_pos blaschkeRadialSeq_lt_one
    tendsto_blaschkeRadialSeq ?_).1
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT fC] with t ht
  rw [ht]
  change Tendsto (fun n ↦ F ((blaschkeRadialSeq n : ℂ) * (AddCircle.toCircle t : ℂ))) atTop
    (𝓝 (F (AddCircle.toCircle t : ℂ)))
  have hmem : (AddCircle.toCircle t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le
  have htend : Tendsto (fun n ↦ (blaschkeRadialSeq n : ℂ) * (AddCircle.toCircle t : ℂ)) atTop
      (𝓝[Metric.closedBall (0 : ℂ) 1] (AddCircle.toCircle t : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using ((Complex.continuous_ofReal.tendsto 1).comp
          tendsto_blaschkeRadialSeq).mul_const (AddCircle.toCircle t : ℂ),
        Eventually.of_forall fun n ↦ by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg
            (blaschkeRadialSeq_pos n).le, Circle.norm_coe, mul_one]
          exact (blaschkeRadialSeq_lt_one n).le⟩
  exact (hc (AddCircle.toCircle t : ℂ) hmem).tendsto.comp htend

/-- **Analytic Polynomial $H^1_0$ Factorization Bound**: for any polynomial $Q \in \mathbb{C}[z]$,
letting $P(t) = e_1(t) Q(e_1(t))$,
$\|\int \varphi(t) P(t)\,dt\| \le \|H_\varphi\| \int \|P(t)\|\,dt$. -/
theorem norm_integral_mul_fourier_one_mul_polynomial_le
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (Q : Polynomial ℂ) :
    ‖∫ t, φ t * (fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ))
      ∂AddCircle.haarAddCircle (T := 1)‖ ≤
      ‖hardyHankel φ‖ * ∫ t, ‖fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ)‖
        ∂AddCircle.haarAddCircle (T := 1) := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  let Min : Multiset ℂ := Q.roots.filter (fun α : ℂ ↦ ‖α‖ < 1)
  let Mout : Multiset ℂ := Q.roots.filter (fun α : ℂ ↦ 1 ≤ ‖α‖)
  have hroots : Min + Mout = Q.roots := by
    have h := Multiset.filter_add_not (fun α : ℂ ↦ ‖α‖ < 1) Q.roots
    simpa only [Min, Mout, not_lt] using h
  let B : ℂ → ℂ := fun z ↦ (Min.map (fun α ↦ (z - α) / (1 - starRingEnd ℂ α * z))).prod
  let R : Polynomial ℂ := Polynomial.C Q.leadingCoeff *
    (Min.map (fun α ↦ 1 - Polynomial.C (starRingEnd ℂ α) * Polynomial.X)).prod *
    (Mout.map (fun α ↦ Polynomial.X - Polynomial.C α)).prod
  have hden_ne {α z : ℂ} (hα : ‖α‖ < 1) (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
      1 - starRingEnd ℂ α * z ≠ 0 := by
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    exact sub_ne_zero.mpr fun h ↦ by
      have hnorm := congrArg norm h
      rw [norm_one, norm_mul, Complex.norm_conj] at hnorm
      nlinarith [norm_nonneg α, norm_nonneg z]
  have hReval (w : ℂ) : R.eval w = Q.leadingCoeff *
      (Min.map (fun α ↦ 1 - starRingEnd ℂ α * w)).prod *
      (Mout.map (fun α ↦ w - α)).prod := by
    simp only [R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X]
  have hBR {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) : B z * R.eval z = Q.eval z := by
    have hprod_in_aux : ∀ S : Multiset ℂ, (∀ α ∈ S, ‖α‖ < 1) →
        (S.map (fun α ↦ (z - α) / (1 - starRingEnd ℂ α * z))).prod *
          (S.map (fun α ↦ 1 - starRingEnd ℂ α * z)).prod =
        (S.map (fun α ↦ z - α)).prod := by
      intro S hS
      induction S using Multiset.induction_on with
      | empty => simp
      | @cons α M ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        have h1 : 1 - starRingEnd ℂ α * z ≠ 0 :=
          hden_ne (hS α (Multiset.mem_cons_self _ _)) hz
        calc
          ((z - α) / (1 - starRingEnd ℂ α * z) *
              (M.map (fun β ↦ (z - β) / (1 - starRingEnd ℂ β * z))).prod) *
              ((1 - starRingEnd ℂ α * z) *
                (M.map (fun β ↦ 1 - starRingEnd ℂ β * z)).prod)
              = ((z - α) / (1 - starRingEnd ℂ α * z) * (1 - starRingEnd ℂ α * z)) *
                ((M.map (fun β ↦ (z - β) / (1 - starRingEnd ℂ β * z))).prod *
                  (M.map (fun β ↦ 1 - starRingEnd ℂ β * z)).prod) := by ring
          _ = (z - α) * (M.map (fun β ↦ z - β)).prod := by
              rw [div_mul_cancel₀ _ h1, ih fun β hβ ↦ hS β (Multiset.mem_cons_of_mem hβ)]
    have hprod_in : B z * (Min.map (fun α ↦ 1 - starRingEnd ℂ α * z)).prod =
        (Min.map (fun α ↦ z - α)).prod :=
      hprod_in_aux Min fun α hα ↦ (Multiset.mem_filter.mp hα).2
    have hsplit := (IsAlgClosed.splits Q).eval_eq_prod_roots z
    rw [← hroots, Multiset.map_add, Multiset.prod_add] at hsplit
    calc
      B z * R.eval z
          = Q.leadingCoeff * (B z * (Min.map (fun α ↦ 1 - starRingEnd ℂ α * z)).prod) *
            (Mout.map (fun α ↦ z - α)).prod := by rw [hReval z]; ring
      _ = Q.leadingCoeff * ((Min.map (fun α ↦ z - α)).prod *
            (Mout.map (fun α ↦ z - α)).prod) := by rw [hprod_in]; ring
      _ = Q.eval z := hsplit.symm
  have hB_norm {z : ℂ} (hz : ‖z‖ = 1) : ‖B z‖ = 1 := by
    refine norm_multiset_prod_eq_one fun r hr ↦ ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hr
    exact norm_blaschke_factor_eq_one hz (Multiset.mem_filter.mp hα).2
  have hB_diff_at {w : ℂ} (hw : w ∈ Metric.closedBall (0 : ℂ) 1) :
      DifferentiableAt ℂ B w := by
    refine differentiableAt_multiset_prod Min (fun α z ↦ (z - α) / (1 - starRingEnd ℂ α * z)) w
      fun α hα ↦ (differentiableAt_id.sub_const α).div
        ((differentiableAt_const 1).sub (differentiableAt_id.const_mul _))
        (hden_ne (Multiset.mem_filter.mp hα).2 hw)
  have hB_contOn : ContinuousOn B (Metric.closedBall 0 1) := fun w hw ↦
    (hB_diff_at hw).continuousAt.continuousWithinAt
  have hB_diffOn : DifferentiableOn ℂ B (Metric.ball 0 1) := fun w hw ↦
    (hB_diff_at (ball_subset_closedBall hw)).differentiableWithinAt
  let bC : C(UnitAddCircle, ℂ) := ⟨fun t ↦ B (AddCircle.toCircle t : ℂ),
    hB_contOn.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
      fun _ ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
  let bInf : Lp ℂ ∞ μT := ContinuousMap.toLp ∞ μT ℂ bC
  have hbInf_mem : bInf ∈ hardyMultiplierAlgebra :=
    continuousOn_to_hardyMultiplierAlgebra hB_contOn hB_diffOn
  have hR_ne {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : R.eval w ≠ 0 := by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    rw [hReval w]
    refine mul_ne_zero (mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ) ?_) ?_
    · intro h0
      obtain ⟨α, hα, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      exact hden_ne (Multiset.mem_filter.mp hα).2 (ball_subset_closedBall hw) hr0
    · intro h0
      obtain ⟨α, hα, hr0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
      have hα1 : 1 ≤ ‖α‖ := (Multiset.mem_filter.mp hα).2
      rw [sub_eq_zero.mp hr0] at hw1; linarith
  have hstep {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
      ‖∫ t, φ t * (fourier (T := 1) 1 t * B (AddCircle.toCircle t : ℂ) *
          R.eval ((r : ℂ) * (AddCircle.toCircle t : ℂ))) ∂μT‖ ≤
        ‖hardyHankel φ‖ * ∫ t, ‖R.eval ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT := by
    have hr_pos : 0 < 1 / r := by positivity
    have hsc : IsSimplyConnected (Metric.ball (0 : ℂ) (1 / r)) :=
      (convex_ball (0 : ℂ) (1 / r)).isSimplyConnected (Metric.nonempty_ball.mpr hr_pos)
    let Rr : ℂ → ℂ := fun z ↦ R.eval ((r : ℂ) * z)
    have hRr_diff : DifferentiableOn ℂ Rr (Metric.ball 0 (1 / r)) :=
      (R.differentiable.comp (differentiable_id.const_mul (r : ℂ))).differentiableOn
    have hRr_ne : (0 : ℂ) ∉ Rr '' Metric.ball 0 (1 / r) := by
      rintro ⟨z, hz, hz0⟩
      rw [mem_ball_zero_iff] at hz
      have hmem : (r : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        exact (mul_lt_mul_of_pos_left hz hr0).trans_eq (mul_one_div_cancel hr0.ne')
      exact hR_ne hmem hz0
    obtain ⟨S, hS_diff, hS_sq⟩ :=
      TauCeti.exists_differentiableOn_pow_eq hsc Metric.isOpen_ball hRr_diff hRr_ne two_ne_zero
    have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) (1 / r) := fun z hz ↦ by
      rw [mem_closedBall_zero_iff] at hz; rw [mem_ball_zero_iff]
      exact hz.trans_lt (one_lt_one_div hr0 hr1)
    have hS_contOn : ContinuousOn S (Metric.closedBall 0 1) := (hS_diff.mono hsub).continuousOn
    have hS_diffOn : DifferentiableOn ℂ S (Metric.ball 0 1) :=
      hS_diff.mono (ball_subset_closedBall.trans hsub)
    let sC : C(UnitAddCircle, ℂ) := ⟨fun t ↦ S (AddCircle.toCircle t : ℂ),
      hS_contOn.comp_continuous (continuous_subtype_val.comp AddCircle.continuous_toCircle)
        fun _ ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩
    let sInf : Lp ℂ ∞ μT := ContinuousMap.toLp ∞ μT ℂ sC
    have hsInf_mem : sInf ∈ hardyMultiplierAlgebra :=
      continuousOn_to_hardyMultiplierAlgebra hS_contOn hS_diffOn
    let h₁ : HardySpace :=
      ⟨lpInftyToLpTwo sInf, (mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule sInf).mp hsInf_mem⟩
    let h₂ : HardySpace := ⟨lpInftyToLpTwo (bInf * sInf),
      (mem_hardyMultiplierAlgebra_iff_mem_hardySubmodule (bInf * sInf)).mp
        (mul_mem hbInf_mem hsInf_mem)⟩
    have h1_ae : ∀ᵐ t ∂μT, (h₁ : Lp ℂ 2 μT) t = S (AddCircle.toCircle t : ℂ) := by
      filter_upwards [coeFn_lpInftyToLpTwo sInf,
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT sC] with t ht1 ht2
      exact ht1.trans ht2
    have h2_ae : ∀ᵐ t ∂μT,
        (h₂ : Lp ℂ 2 μT) t = B (AddCircle.toCircle t : ℂ) * S (AddCircle.toCircle t : ℂ) := by
      filter_upwards [coeFn_lpInftyToLpTwo (bInf * sInf), Lp.coeFn_mul bInf sInf,
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT bC,
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT sC] with t h2a hmul hba hsa
      rw [h2a, hmul, Pi.mul_apply, hba, hsa]; rfl
    have hsq (t : UnitAddCircle) : S (AddCircle.toCircle t : ℂ) ^ 2 =
        R.eval ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
      hS_sq (hsub (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le))
    have h1_sq : ‖h₁‖ ^ 2 = ∫ t, ‖R.eval ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT := by
      rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq (h₁ : Lp ℂ 2 μT)]
      refine integral_congr_ae (h1_ae.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, ← norm_pow, hsq t]
    have h2_sq : ‖h₂‖ ^ 2 = ‖h₁‖ ^ 2 := by
      rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq (h₂ : Lp ℂ 2 μT), h1_sq]
      refine integral_congr_ae (h2_ae.mono fun t ht ↦ ?_)
      dsimp only; rw [ht, norm_mul, hB_norm (Circle.norm_coe _), one_mul, ← norm_pow, hsq t]
    have h12_eq : ‖h₁‖ * ‖h₂‖ = ∫ t, ‖R.eval ((r : ℂ) * (AddCircle.toCircle t : ℂ))‖ ∂μT := by
      have hnorm : ‖h₂‖ = ‖h₁‖ := by nlinarith [norm_nonneg h₁, norm_nonneg h₂]
      rw [hnorm, ← sq, h1_sq]
    have hpair := norm_integral_mul_fourier_one_mul_le_norm_hardyHankel φ h₁ h₂
    rw [mul_assoc ‖hardyHankel φ‖ ‖h₁‖ ‖h₂‖, h12_eq] at hpair
    have hint_eq : ∫ t, φ t * (fourier (T := 1) 1 t *
        (h₁ : Lp ℂ 2 μT) t * (h₂ : Lp ℂ 2 μT) t) ∂μT =
        ∫ t, φ t * (fourier (T := 1) 1 t * B (AddCircle.toCircle t : ℂ) *
          R.eval ((r : ℂ) * (AddCircle.toCircle t : ℂ))) ∂μT := by
      refine integral_congr_ae ?_
      filter_upwards [h1_ae, h2_ae] with t ht1 ht2
      rw [ht1, ht2, ← hsq t]; ring
    rwa [hint_eq] at hpair
  obtain ⟨CR, hCR⟩ := isCompact_closedBall (0 : ℂ) 1 |>.exists_bound_of_continuousOn
    R.continuous.continuousOn
  have hCR_nonneg : 0 ≤ CR :=
    (norm_nonneg (R.eval 0)).trans (hCR 0 (mem_closedBall_self zero_le_one))
  let F_lhs : ℕ → UnitAddCircle → ℂ := fun n t ↦
    φ t * (fourier (T := 1) 1 t * B (AddCircle.toCircle t : ℂ) *
      R.eval ((blaschkeRadialSeq n : ℂ) * (AddCircle.toCircle t : ℂ)))
  let F_rhs : ℕ → UnitAddCircle → ℝ := fun n t ↦
    ‖R.eval ((blaschkeRadialSeq n : ℂ) * (AddCircle.toCircle t : ℂ))‖
  have hmem_rad (n : ℕ) (t : UnitAddCircle) :
      (blaschkeRadialSeq n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_mul,
      Complex.norm_of_nonneg (blaschkeRadialSeq_pos n).le, Circle.norm_coe, mul_one]
    exact (blaschkeRadialSeq_lt_one n).le
  have ht_eval (t : UnitAddCircle) : Tendsto (fun n ↦
      R.eval ((blaschkeRadialSeq n : ℂ) * (AddCircle.toCircle t : ℂ))) atTop
      (𝓝 (R.eval (AddCircle.toCircle t : ℂ))) :=
    (R.continuous.tendsto _).comp <| by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp
        tendsto_blaschkeRadialSeq).mul_const (AddCircle.toCircle t : ℂ)
  have hlim_lhs : Tendsto (fun n ↦ ‖∫ t, F_lhs n t ∂μT‖) atTop
      (𝓝 ‖∫ t, φ t * (fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ)) ∂μT‖) := by
    refine Continuous.tendsto continuous_norm _ |>.comp ?_
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖φ‖ * CR) (fun n ↦ ?_)
      (integrable_const _) (fun n ↦ ?_) ?_
    · have hcont : Continuous fun t : UnitAddCircle ↦
          fourier (T := 1) 1 t * B (AddCircle.toCircle t : ℂ) *
            R.eval ((blaschkeRadialSeq n : ℂ) * (AddCircle.toCircle t : ℂ)) :=
        ((fourier 1).continuous.mul (hB_contOn.comp_continuous
          (continuous_subtype_val.comp AddCircle.continuous_toCircle)
          fun _ ↦ mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)).mul
          (R.continuous.comp (continuous_const.mul
            (continuous_subtype_val.comp AddCircle.continuous_toCircle)))
      exact (Lp.aestronglyMeasurable φ).mul hcont.aestronglyMeasurable
    · filter_upwards [Lp.ae_norm_le_norm_top φ] with t ht
      dsimp only [F_lhs]
      rw [norm_mul, norm_mul, norm_mul, fourier_apply, Circle.norm_coe,
        hB_norm (Circle.norm_coe _), one_mul, one_mul]
      exact mul_le_mul ht (hCR _ (hmem_rad n t)) (norm_nonneg _) (norm_nonneg φ)
    · refine Eventually.of_forall fun t ↦ ?_
      have hQ_eq : φ t * (fourier (T := 1) 1 t * B (AddCircle.toCircle t : ℂ) *
          R.eval (AddCircle.toCircle t : ℂ)) =
          φ t * (fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ)) := by
        rw [mul_assoc (fourier (T := 1) 1 t),
          hBR (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le)]
      exact hQ_eq ▸ ((tendsto_const_nhds.mul (ht_eval t)).const_mul _).congr fun _ ↦ rfl
  have hlim_rhs : Tendsto (fun n ↦ ‖hardyHankel φ‖ * ∫ t, F_rhs n t ∂μT) atTop
      (𝓝 (‖hardyHankel φ‖ * ∫ t, ‖fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ)‖
        ∂μT)) := by
    refine tendsto_const_nhds.mul <| tendsto_integral_of_dominated_convergence (fun _ ↦ CR)
      (fun n ↦ (R.continuous.comp (continuous_const.mul
        (continuous_subtype_val.comp AddCircle.continuous_toCircle))).norm.aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun t ↦ by
        dsimp only [F_rhs]; rw [norm_norm]; exact hCR _ (hmem_rad n t))
      (Eventually.of_forall fun t ↦ ?_)
    have hnorm_eq : ‖R.eval (AddCircle.toCircle t : ℂ)‖ =
        ‖fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ)‖ := by
      rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul,
        ← hBR (mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le), norm_mul,
        hB_norm (Circle.norm_coe _), one_mul]
    rw [← hnorm_eq]; exact (continuous_norm.tendsto _).comp (ht_eval t)
  exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs fun n ↦
    hstep (blaschkeRadialSeq_pos n) (blaschkeRadialSeq_lt_one n)

private lemma fourier_natCast_eq_toCircle_pow (k : ℕ) (t : UnitAddCircle) :
    fourier (T := 1) (k : ℤ) t = (AddCircle.toCircle t : ℂ) ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero, fourier_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, fourier_one, pow_succ]

/-- Extension of the Hankel pairing bound to all $f \in H^1_0(\mathbb{T})$:
if $\widehat{f}(n) = 0$ for all $n \le 0$, then
$\|\int \varphi(t) f(t)\,dt\| \le \|H_\varphi\| \|f\|_1$. -/
theorem norm_integral_mul_le_norm_hardyHankel_of_mem_H10
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))
    {f : Lp ℂ 1 (AddCircle.haarAddCircle (T := 1))}
    (hf : ∀ n : ℤ, n ≤ 0 → fourierCoeff f n = 0) :
    ‖∫ t, φ t * f t ∂AddCircle.haarAddCircle (T := 1)‖ ≤ ‖hardyHankel φ‖ * ‖f‖ := by
  let Λ : StrongDual ℂ (Lp ℂ 1 μT) := MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ μT φ
  have hbound (N : ℕ) : ‖Λ (circleCesaroMeanLp 1 N f)‖ ≤ ‖hardyHankel φ‖ * ‖f‖ := by
    let Q : Polynomial ℂ := ∑ m ∈ Finset.range N, Polynomial.monomial m
      ((((1 - |((m + 1 : ℕ) : ℝ)| / N : ℝ) : ℂ) * fourierCoeff (⇑f) ((m + 1 : ℕ) : ℤ)))
    have hcm_eq (t : UnitAddCircle) :
        circleCesaroMean N (⇑f) t = fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp [Q]
      rw [circleCesaroMean_eq_sum]
      have hsub : Finset.Ioo (-(N : ℤ)) N =
          (Finset.Icc (-(N : ℤ) + 1) 0) ∪ (Finset.Ico (1 : ℤ) N) := by
        ext k; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.Icc (-(N : ℤ) + 1) 0) (Finset.Ico (1 : ℤ) N) :=
        Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hk1 hk2; omega
      rw [hsub, Finset.sum_union hdisj,
        Finset.sum_eq_zero fun k hk ↦ by
          rw [hf k (Finset.mem_Icc.mp hk).2, smul_zero, smul_zero], zero_add]
      have himg : Finset.Ico (1 : ℤ) N =
          (Finset.range (N - 1)).image (fun m : ℕ ↦ ((m + 1 : ℕ) : ℤ)) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]; constructor
        · rintro ⟨hk1, hkN⟩
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k - 1)
          exact ⟨m, by omega, by omega⟩
        · rintro ⟨m, hm, rfl⟩; omega
      rw [himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      simp only [Q, Polynomial.eval_finsetSum, Finset.mul_sum]
      have hlast : (((1 - |((N - 1 + 1 : ℕ) : ℝ)| / N : ℝ) : ℂ) *
            fourierCoeff (⇑f) ((N - 1 + 1 : ℕ) : ℤ)) *
          (AddCircle.toCircle t : ℂ) ^ (N - 1) = 0 := by
        rw [show N - 1 + 1 = N by omega, abs_of_nonneg (Nat.cast_nonneg N),
          div_self (Nat.cast_ne_zero.mpr hN.ne'), sub_self, Complex.ofReal_zero, zero_mul,
          zero_mul]
      rw [show Finset.range N = insert (N - 1) (Finset.range (N - 1)) by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, Finset.range_add_one],
        Finset.sum_insert Finset.notMem_range_self, Polynomial.eval_monomial, hlast, mul_zero,
        zero_add]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Polynomial.eval_monomial, smul_eq_mul, smul_eq_mul]
      simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
        show (m : ℤ) + 1 = 1 + (m : ℤ) by omega, fourier_add, fourier_natCast_eq_toCircle_pow]
      push_cast; ring
    have hL1_int : Λ (circleCesaroMeanLp 1 N f) =
        ∫ t, φ t * (fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ)) ∂μT := by
      rw [MeasureTheory.Lp.dualOneEquivSigmaFinite_apply]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_circleCesaroMeanLp 1 N f] with t ht
      rw [ht, hcm_eq t]
    have hnorm_cm : ∫ t, ‖fourier (T := 1) 1 t * Q.eval (AddCircle.toCircle t : ℂ)‖ ∂μT =
        ‖circleCesaroMeanLp 1 N f‖ := by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_circleCesaroMeanLp 1 N f] with t ht
      rw [ht, hcm_eq t]
    rw [hL1_int]
    refine (norm_integral_mul_fourier_one_mul_polynomial_le φ Q).trans ?_
    rw [hnorm_cm]
    exact mul_le_mul_of_nonneg_left
      (norm_circleCesaroMeanLp_le 1 N f) (norm_nonneg (hardyHankel φ))
  have htend : Tendsto (fun N ↦ ‖Λ (circleCesaroMeanLp 1 N f)‖) atTop (𝓝 ‖Λ f‖) :=
    (continuous_norm.tendsto _).comp (Λ.continuous.tendsto f |>.comp
      (tendsto_circleCesaroMeanLp 1 ENNReal.one_ne_top f))
  have hres := le_of_tendsto htend (Eventually.of_forall hbound)
  rwa [MeasureTheory.Lp.dualOneEquivSigmaFinite_apply] at hres

/-- **Nehari's theorem**: for every $\varphi \in L^\infty(\mathbb{T})$, there exists an analytic
multiplier $h \in H^\infty(\mathbb{T})$ achieving the Hankel norm
$\|\varphi - h\|_\infty = \|H_\varphi\|$. -/
theorem exists_mem_hardyMultiplierAlgebra_norm_sub_eq_norm_hardyHankel
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ∃ h ∈ TauCeti.hardyMultiplierAlgebra, ‖φ - h‖ = ‖hardyHankel φ‖ := by
  let H10 : Submodule ℂ (Lp ℂ 1 μT) :=
    { carrier := {f | ∀ n : ℤ, n ≤ 0 → fourierCoeff f n = 0}
      zero_mem' := fun n _ ↦ by
        rw [fourierCoeff_congr_ae (Lp.coeFn_zero ℂ 1 μT)]; simp [fourierCoeff]
      add_mem' := fun {f g} hf hg n hn ↦ by
        rw [fourierCoeff_congr_ae (Lp.coeFn_add f g),
          congrFun (fourierCoeff.add ((Lp.memLp f).integrable le_rfl)
            ((Lp.memLp g).integrable le_rfl)) n, Pi.add_apply, hf n hn, hg n hn, add_zero]
      smul_mem' := fun c {f} hf n hn ↦ by
        rw [fourierCoeff_congr_ae (Lp.coeFn_smul c f),
          fourierCoeff.const_smul (⇑f) c n, hf n hn, smul_zero] }
  let Λ₀ : StrongDual ℂ H10 :=
    (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ μT φ).comp H10.subtypeL
  have hΛ₀_le : ‖Λ₀‖ ≤ ‖hardyHankel φ‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hardyHankel φ)) fun f ↦ ?_
    change ‖MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ μT φ (f : Lp ℂ 1 μT)‖ ≤
      ‖hardyHankel φ‖ * ‖f‖
    rw [MeasureTheory.Lp.dualOneEquivSigmaFinite_apply, ← Submodule.norm_coe f]
    exact norm_integral_mul_le_norm_hardyHankel_of_mem_H10 φ f.property
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq H10 Λ₀
  let ψ : Lp ℂ ∞ μT := (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ μT).symm Λ
  let h : Lp ℂ ∞ μT := φ - ψ
  have hh_mem : h ∈ hardyMultiplierAlgebra := by
    rw [mem_hardyMultiplierAlgebra_iff]
    intro n hn
    let fk : Lp ℂ 1 μT := fourierLp (T := 1) 1 (-n)
    have hfk_mem : fk ∈ H10 := fun m hm ↦ by
      change fourierCoeff (fourierLp (T := 1) 1 (-n)) m = 0
      rw [fourierCoeff_fourierLp, ite_eq_right_iff.mpr (by omega)]
    have heq := hΛ_ext ⟨fk, hfk_mem⟩
    change Λ fk = MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ μT φ fk at heq
    rw [← MeasureTheory.Lp.integral_dualOneEquivSigmaFinite_symm_mul Λ fk,
      MeasureTheory.Lp.dualOneEquivSigmaFinite_apply] at heq
    have hfc_eq (g : Lp ℂ ∞ μT) : ∫ t, g t * fk t ∂μT = fourierCoeff g n := by
      rw [fourierCoeff]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_fourierLp (T := 1) 1 (-n)] with t hft
      rw [hft, smul_eq_mul, mul_comm]
    have hfc_ψφ : fourierCoeff ψ n = fourierCoeff φ n := by
      rw [← hfc_eq ψ, ← hfc_eq φ]; exact heq
    rw [fourierCoeff_congr_ae (Lp.coeFn_sub φ ψ), fourierCoeff]
    have hsub : (fun t ↦ fourier (T := 1) (-n) t • (⇑φ - ⇑ψ) t) =
        fun t ↦ fourier (T := 1) (-n) t • φ t - fourier (T := 1) (-n) t • ψ t := by
      ext t; rw [Pi.sub_apply, smul_sub]
    rw [hsub, integral_sub (((Lp.memLp φ).integrable le_top).fourier_smul _)
      (((Lp.memLp ψ).integrable le_top).fourier_smul _)]
    change fourierCoeff φ n - fourierCoeff ψ n = 0
    rw [hfc_ψφ, sub_self]
  refine ⟨h, hh_mem, le_antisymm ?_ ?_⟩
  · rw [show φ - h = ψ by simp [h],
      (MeasureTheory.Lp.dualOneEquivSigmaFinite ℂ μT).symm.norm_map Λ, hΛ_norm]
    exact hΛ₀_le
  · have hH0 : hardyHankel h = 0 :=
      (hardyHankel_eq_zero_iff h).mpr ((mem_hardyMultiplierAlgebra_iff h).mp hh_mem)
    calc ‖hardyHankel φ‖ = ‖hardyHankel (φ - h)‖ := by simp only [map_sub, hH0, sub_zero]
      _ ≤ ‖φ - h‖ := norm_hardyHankel_le (φ - h)

/-- **Nehari distance formula**: the operator norm of `hardyHankel φ` equals the $L^\infty$
distance from $\varphi$ to $H^\infty(\mathbb{T})$. -/
theorem norm_hardyHankel_eq_sInf (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    ‖hardyHankel φ‖ =
      sInf ((fun h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) ↦ ‖φ - h‖) ''
        (TauCeti.hardyMultiplierAlgebra : Set (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))))) := by
  obtain ⟨h₀, hh₀, hnorm⟩ := exists_mem_hardyMultiplierAlgebra_norm_sub_eq_norm_hardyHankel φ
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖φ - 0‖, 0, zero_mem _, rfl⟩ ?_
    rintro _ ⟨h, hh, rfl⟩
    have hH0 : hardyHankel h = 0 :=
      (hardyHankel_eq_zero_iff h).mpr ((mem_hardyMultiplierAlgebra_iff h).mp hh)
    calc ‖hardyHankel φ‖ = ‖hardyHankel (φ - h)‖ := by simp only [map_sub, hH0, sub_zero]
      _ ≤ ‖φ - h‖ := norm_hardyHankel_le (φ - h)
  · rw [← hnorm]
    exact csInf_le ⟨0, by rintro _ ⟨h, _, rfl⟩; exact norm_nonneg _⟩ ⟨h₀, hh₀, rfl⟩

end Nehari

/-! ### Sarason's algebra $H^\infty(\mathbb{T}) + C(\mathbb{T})$ -/

section SarasonAlgebra

private def sarasonSubmodule : Submodule ℂ (Lp ℂ ∞ μT) :=
  TauCeti.hardyMultiplierAlgebra.toSubmodule ⊔ continuousCircleSubalgebra.toSubmodule

private lemma mem_sarasonSubmodule_iff (φ : Lp ℂ ∞ μT) :
    φ ∈ sarasonSubmodule ↔
      ∃ h ∈ TauCeti.hardyMultiplierAlgebra, ∃ f ∈ continuousCircleSubalgebra, φ = h + f := by
  rw [sarasonSubmodule, Submodule.mem_sup]
  exact ⟨fun ⟨h, hh, f, hf, hEq⟩ ↦ ⟨h, hh, f, hf, hEq.symm⟩,
    fun ⟨h, hh, f, hf, hEq⟩ ↦ ⟨h, hh, f, hf, hEq.symm⟩⟩

private lemma isClosed_sarasonSubmodule : IsClosed (sarasonSubmodule : Set (Lp ℂ ∞ μT)) := by
  let H : Submodule ℂ (Lp ℂ ∞ μT) := TauCeti.hardyMultiplierAlgebra.toSubmodule
  let C : Submodule ℂ (Lp ℂ ∞ μT) := continuousCircleSubalgebra.toSubmodule
  have hH_closed : IsClosed (H : Set (Lp ℂ ∞ μT)) := isClosed_hardyMultiplierAlgebra
  have hC_closed : IsClosed (C : Set (Lp ℂ ∞ μT)) := isClosed_continuousCircleSubalgebra
  have : CompleteSpace C := hC_closed.completeSpace_coe
  let I : Submodule ℂ C := H.comap C.subtype
  have : IsClosed (I : Set C) := hH_closed.preimage continuous_subtype_val
  have hker : I ≤ (H.mkQL.comp C.subtypeL).ker := fun x hx ↦
    (Submodule.Quotient.mk_eq_zero H).mpr hx
  let qmap : C ⧸ I →L[ℂ] Lp ℂ ∞ μT ⧸ H := I.liftQL (H.mkQL.comp C.subtypeL) hker
  have hq_apply (z : C) : qmap (I.mkQ z) = H.mkQL (z : Lp ℂ ∞ μT) := by simp [qmap]
  have hmk_zero {y : Lp ℂ ∞ μT} (hy : y ∈ H) : H.mkQL y = 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero H).mpr hy]
  have hq_norm_le : ‖qmap‖ ≤ 1 := (I.norm_liftQL_le _ hker).trans
    ((H.norm_mkQL_comp_le C.subtypeL).trans (Submodule.norm_subtypeL_le C))
  have hq_isom : Isometry qmap := by
    refine AddMonoidHomClass.isometry_of_norm qmap fun z ↦ ?_
    obtain ⟨x, rfl⟩ := I.mkQ_surjective z
    refine le_antisymm ((qmap.le_opNorm (I.mkQ x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hq_norm_le)) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨m, hm_eq, hm_norm⟩ :=
      Submodule.Quotient.norm_mk_lt (H.mkQL (x : Lp ℂ ∞ μT)) (half_pos hε)
    let h : Lp ℂ ∞ μT := (x : Lp ℂ ∞ μT) - m
    have hh : h ∈ TauCeti.hardyMultiplierAlgebra := by
      change h ∈ H
      rw [← Submodule.Quotient.mk_eq_zero H, ← H.mkQ_apply, map_sub]
      simp only [Submodule.mkQ_apply, Submodule.mkQL_apply] at hm_eq ⊢
      rw [hm_eq, sub_self]
    obtain ⟨f, hf⟩ := x.property
    obtain ⟨a, ha, ha_norm⟩ :=
      exists_mem_hardy_inf_continuousCircleSubalgebra_norm_sub_lt f h hh (ε / 2) (half_pos hε)
    let a' : C := ⟨a, ha.2⟩
    have ha'I : a' ∈ I := ha.1
    have hmk_eq : I.mkQ x = I.mkQ (x - a') := by
      rw [map_sub]; simp only [Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero I).mpr ha'I, sub_zero]
    rw [hq_apply, hmk_eq]
    refine le_of_lt <| calc
      ‖I.mkQ (x - a')‖ ≤ ‖x - a'‖ := Submodule.Quotient.norm_mk_le I (x - a')
      _ = ‖ContinuousMap.toLp ∞ μT ℂ f - a‖ := by rw [← hf]; rfl
      _ < ‖ContinuousMap.toLp ∞ μT ℂ f - h‖ + ε / 2 := ha_norm
      _ = ‖m‖ + ε / 2 := by rw [← hf, sub_sub_cancel]
      _ < (‖H.mkQL (x : Lp ℂ ∞ μT)‖ + ε / 2) + ε / 2 := by linarith
      _ = ‖H.mkQL (x : Lp ℂ ∞ μT)‖ + ε := by ring
  have hpre : (sarasonSubmodule : Set (Lp ℂ ∞ μT)) = H.mkQL ⁻¹' (Set.range qmap) := by
    ext φ
    simp only [SetLike.mem_coe, Set.mem_preimage, Set.mem_range, mem_sarasonSubmodule_iff]
    constructor
    · rintro ⟨h, hh, f, hf, rfl⟩
      refine ⟨I.mkQ ⟨f, hf⟩, ?_⟩
      rw [hq_apply, map_add, hmk_zero hh, zero_add]
    · rintro ⟨z, hz⟩
      obtain ⟨f, rfl⟩ := I.mkQ_surjective z
      have hsub : φ - (f : Lp ℂ ∞ μT) ∈ H := by
        rw [← Submodule.Quotient.mk_eq_zero H, ← H.mkQ_apply, ← H.mkQL_apply, map_sub, ← hz,
          hq_apply, sub_self]
      exact ⟨φ - (f : Lp ℂ ∞ μT), hsub, (f : Lp ℂ ∞ μT), f.property, (sub_add_cancel _ _).symm⟩
  rw [hpre]
  exact hq_isom.isClosedEmbedding.isClosed_range.preimage H.mkQL.continuous

private lemma fourierCoeff_sub_lpTwo (a b : Lp ℂ 2 μT) (r : ℤ) :
    fourierCoeff (a - b) r = fourierCoeff a r - fourierCoeff b r := by
  rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, inner_sub_right,
    ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
    fourierBasis_repr, fourierBasis_repr]

private lemma fourierCoeff_mul_fourierLp (a : Lp ℂ ∞ μT) (k n : ℤ) :
    fourierCoeff (a * fourierLp (T := 1) ∞ k) n = fourierCoeff a (n - k) := by
  rw [← fourierCoeff_lpInftyToLpTwo, ← fourierCoeff_lpInftyToLpTwo a]
  have heq : lpInftyToLpTwo (a * fourierLp (T := 1) ∞ k) =
      fourierLp (T := 1) ∞ k • lpInftyToLpTwo a := Lp.ext <| by
    filter_upwards [coeFn_lpInftyToLpTwo (a * fourierLp (T := 1) ∞ k),
      Lp.coeFn_mul a (fourierLp (T := 1) ∞ k), coeFn_fourierLp_smul (T := 1) k (lpInftyToLpTwo a),
      coeFn_fourierLp (T := 1) ∞ k, coeFn_lpInftyToLpTwo a] with t h1 hmul hsmul hf ha
    rw [h1, hmul, Pi.mul_apply, hf, hsmul, ha, mul_comm]
  rw [heq, fourierCoeff_fourierLp_smul]

private lemma fourierCoeff_lpInfty_sum_fourierLp (m : ℕ) (c : ℕ → ℂ) (s : ℤ) :
    fourierCoeff (∑ j ∈ Finset.range m, c j • fourierLp (T := 1) ∞ (j : ℤ) : Lp ℂ ∞ μT) s =
      if 0 ≤ s ∧ s < m then c s.toNat else 0 := by
  rw [← fourierCoeff_lpInftyToLpTwo, map_sum, ← fourierBasis_repr, map_sum]
  simp only [map_smul, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, fourierBasis_repr, fourierCoeff_lpInftyToLpTwo, fourierCoeff_fourierLp]
  split_ifs with hs
  · rw [Finset.sum_eq_single s.toNat]
    · rw [Int.toNat_of_nonneg hs.1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
    · exact fun j _ hjn ↦ by rw [ite_eq_right_iff.mpr (by omega), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h
  · exact Finset.sum_eq_zero fun j hj ↦ by
      have := Finset.mem_range.mp hj; rw [ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma mul_fourierLp_mem_sarasonSubmodule {h : Lp ℂ ∞ μT}
    (hh : h ∈ TauCeti.hardyMultiplierAlgebra) (k : ℤ) :
    h * fourierLp (T := 1) ∞ k ∈ sarasonSubmodule := by
  rcases le_or_gt 0 k with hk | hk
  · exact Submodule.mem_sup_left
      (TauCeti.hardyMultiplierAlgebra.mul_mem hh
        ((fourierLp_mem_hardyMultiplierAlgebra_iff k).mpr hk))
  · let m : ℕ := (-k).toNat
    have hkm : k = -(m : ℤ) := by omega
    let p : Lp ℂ ∞ μT :=
      ∑ j ∈ Finset.range m, fourierCoeff (⇑h) (j : ℤ) • fourierLp (T := 1) ∞ (j : ℤ)
    have hpC : p ∈ continuousCircleSubalgebra := Subalgebra.sum_mem _ fun j _ ↦
      Subalgebra.smul_mem _ (fourierLp_mem_continuousCircleSubalgebra (j : ℤ)) _
    have hpmC : p * fourierLp (T := 1) ∞ k ∈ continuousCircleSubalgebra :=
      continuousCircleSubalgebra.mul_mem hpC (fourierLp_mem_continuousCircleSubalgebra k)
    have hhpH : (h - p) * fourierLp (T := 1) ∞ k ∈ TauCeti.hardyMultiplierAlgebra := by
      rw [mem_hardyMultiplierAlgebra_iff]
      intro n hn
      rw [fourierCoeff_mul_fourierLp, hkm, sub_neg_eq_add, ← fourierCoeff_lpInftyToLpTwo, map_sub,
        fourierCoeff_sub_lpTwo, fourierCoeff_lpInftyToLpTwo, fourierCoeff_lpInftyToLpTwo,
        fourierCoeff_lpInfty_sum_fourierLp]
      rcases lt_or_ge (n + m) 0 with hnm | hnm
      · rw [(mem_hardyMultiplierAlgebra_iff h).mp hh (n + m) hnm,
          ite_eq_right_iff.mpr (by omega), sub_zero]
      · have hnm_lt : n + (m : ℤ) < m := by omega
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hnm, hnm_lt⟩ hnot),
          Int.toNat_of_nonneg hnm, sub_self]
    rw [show h * fourierLp (T := 1) ∞ k =
      (h - p) * fourierLp (T := 1) ∞ k + p * fourierLp (T := 1) ∞ k by ring]
    exact sarasonSubmodule.add_mem (Submodule.mem_sup_left hhpH) (Submodule.mem_sup_right hpmC)

private lemma mul_mem_sarasonSubmodule_left {h f : Lp ℂ ∞ μT}
    (hh : h ∈ TauCeti.hardyMultiplierAlgebra) (hf : f ∈ continuousCircleSubalgebra) :
    h * f ∈ sarasonSubmodule := by
  obtain ⟨g, rfl⟩ := hf
  let mulMap : C(UnitAddCircle, ℂ) →L[ℂ] Lp ℂ ∞ μT :=
    (ContinuousLinearMap.mul ℂ (Lp ℂ ∞ μT) h).comp (ContinuousMap.toLp ∞ μT ℂ)
  let M : Submodule ℂ C(UnitAddCircle, ℂ) := sarasonSubmodule.comap (mulMap : _ →ₗ[ℂ] Lp ℂ ∞ μT)
  have hspan : Submodule.span ℂ (Set.range (fourier (T := 1))) ≤ M := by
    rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact mul_fourierLp_mem_sarasonSubmodule hh k
  have htop := Submodule.topologicalClosure_minimal _ hspan
    (isClosed_sarasonSubmodule.preimage mulMap.continuous)
  rw [span_fourier_closure_eq_top, top_le_iff] at htop
  exact (htop ▸ Submodule.mem_top : g ∈ M)

private lemma mul_mem_sarasonSubmodule {a b : Lp ℂ ∞ μT}
    (ha : a ∈ sarasonSubmodule) (hb : b ∈ sarasonSubmodule) :
    a * b ∈ sarasonSubmodule := by
  rw [mem_sarasonSubmodule_iff] at ha hb
  rcases ha with ⟨h₁, hh₁, f₁, hf₁, rfl⟩; rcases hb with ⟨h₂, hh₂, f₂, hf₂, rfl⟩
  rw [show (h₁ + f₁) * (h₂ + f₂) = (h₁ * h₂ + f₁ * f₂) + (h₁ * f₂ + h₂ * f₁) by ring]
  exact sarasonSubmodule.add_mem
    (sarasonSubmodule.add_mem
      (Submodule.mem_sup_left (TauCeti.hardyMultiplierAlgebra.mul_mem hh₁ hh₂))
      (Submodule.mem_sup_right (continuousCircleSubalgebra.mul_mem hf₁ hf₂)))
    (sarasonSubmodule.add_mem
      (mul_mem_sarasonSubmodule_left hh₁ hf₂) (mul_mem_sarasonSubmodule_left hh₂ hf₁))

/-- **Sarason's algebra** $H^\infty(\mathbb{T}) + C(\mathbb{T})$ as a closed subalgebra of
$L^\infty(\mathbb{T})$. -/
def sarasonAlgebra : Subalgebra ℂ (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) where
  carrier := (sarasonSubmodule : Set (Lp ℂ ∞ μT))
  mul_mem' := mul_mem_sarasonSubmodule
  one_mem' := Submodule.mem_sup_left TauCeti.hardyMultiplierAlgebra.one_mem
  add_mem' := sarasonSubmodule.add_mem
  zero_mem' := sarasonSubmodule.zero_mem
  algebraMap_mem' c := Submodule.mem_sup_left (TauCeti.hardyMultiplierAlgebra.algebraMap_mem c)

/-- Unapplied definitional equality for `AddCircle.sarasonAlgebra`. -/
theorem sarasonAlgebra_def :
    (sarasonAlgebra : Set (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) =
      {φ | ∃ h ∈ TauCeti.hardyMultiplierAlgebra,
        ∃ f ∈ continuousCircleSubalgebra, φ = h + f} := by
  ext φ; exact mem_sarasonSubmodule_iff φ

/-- Membership characterization for `AddCircle.sarasonAlgebra`. -/
@[simp, grind =] theorem mem_sarasonAlgebra_iff
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    φ ∈ sarasonAlgebra ↔
      ∃ h ∈ TauCeti.hardyMultiplierAlgebra, ∃ f ∈ continuousCircleSubalgebra, φ = h + f :=
  mem_sarasonSubmodule_iff φ

/-- `AddCircle.sarasonAlgebra` equals the subalgebra supremum
`TauCeti.hardyMultiplierAlgebra ⊔ AddCircle.continuousCircleSubalgebra`. -/
theorem sarasonAlgebra_eq_sup :
    sarasonAlgebra = TauCeti.hardyMultiplierAlgebra ⊔ continuousCircleSubalgebra := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro φ hφ; obtain ⟨h, hh, f, hf, rfl⟩ := (mem_sarasonAlgebra_iff φ).mp hφ
    exact add_mem (Algebra.mem_sup_left hh) (Algebra.mem_sup_right hf)
  · exact fun h hh ↦ (mem_sarasonAlgebra_iff h).mpr ⟨h, hh, 0, zero_mem _, (add_zero h).symm⟩
  · exact fun f hf ↦ (mem_sarasonAlgebra_iff f).mpr ⟨0, zero_mem _, f, hf, (zero_add f).symm⟩

/-- `AddCircle.sarasonAlgebra` is closed in $L^\infty(\mathbb{T})$. -/
theorem isClosed_sarasonAlgebra :
    IsClosed (sarasonAlgebra : Set (Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))) :=
  isClosed_sarasonSubmodule

/-- Every analytic multiplier $h \in H^\infty(\mathbb{T})$ lies in `AddCircle.sarasonAlgebra`. -/
theorem mem_sarasonAlgebra_of_mem_hardyMultiplierAlgebra
    {h : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hh : h ∈ TauCeti.hardyMultiplierAlgebra) :
    h ∈ sarasonAlgebra :=
  (mem_sarasonAlgebra_iff h).mpr ⟨h, hh, 0, zero_mem _, (add_zero h).symm⟩

/-- Every continuous $L^\infty$ symbol lies in `AddCircle.sarasonAlgebra`. -/
theorem mem_sarasonAlgebra_of_mem_continuousCircleSubalgebra
    {f : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))} (hf : f ∈ continuousCircleSubalgebra) :
    f ∈ sarasonAlgebra :=
  (mem_sarasonAlgebra_iff f).mpr ⟨0, zero_mem _, f, hf, (zero_add f).symm⟩

/-- Every continuous circle function defines an element of `AddCircle.sarasonAlgebra`. -/
theorem continuousMap_toLp_mem_sarasonAlgebra (f : C(UnitAddCircle, ℂ)) :
    ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f ∈ sarasonAlgebra :=
  mem_sarasonAlgebra_of_mem_continuousCircleSubalgebra
    (continuousMap_toLp_mem_continuousCircleSubalgebra f)

/-- Every $L^\infty$ Fourier monomial belongs to `AddCircle.sarasonAlgebra`. -/
theorem fourierLp_mem_sarasonAlgebra (k : ℤ) :
    fourierLp (T := 1) ∞ k ∈ sarasonAlgebra :=
  mem_sarasonAlgebra_of_mem_continuousCircleSubalgebra
    (fourierLp_mem_continuousCircleSubalgebra k)

end SarasonAlgebra

/-! ### Hartman's Theorem -/

section Hartman

private lemma hardyHankel_fourierLp_natCast_mul (n : ℕ) (φ : Lp ℂ ∞ μT) :
    hardyHankel (fourierLp (T := 1) ∞ (n : ℤ) * φ) =
      hardyHankel φ ∘L toeplitz (fourierLp (T := 1) ∞ (n : ℤ)) := by
  ext f : 1; apply Subtype.ext; congr 1; apply Subtype.ext
  simp only [hardyHankel_apply, hankel_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Lp.multiplicationOperator_apply]
  rw [coe_toeplitz_fourierLp_natCast_apply n f, mul_comm (fourierLp (T := 1) ∞ (n : ℤ)) φ]
  have hmul := congrArg (fun M ↦ M (f : Lp ℂ 2 μT))
    (Lp.multiplicationOperator_comp_multiplicationOperator (E := ℂ) φ
      (fourierLp (T := 1) ∞ (n : ℤ)))
  simp only [ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply] at hmul
  rw [hmul]

private lemma adjoint_hardyHankel_fourierLp_natCast_mul (n : ℕ) (φ : Lp ℂ ∞ μT) :
    toeplitz (fourierLp (T := 1) ∞ (-(n : ℤ))) ∘L ContinuousLinearMap.adjoint (hardyHankel φ) =
      ContinuousLinearMap.adjoint (hardyHankel (fourierLp (T := 1) ∞ (n : ℤ) * φ)) := by
  refine ContinuousLinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, toeplitz_fourierLp_neg,
    ContinuousLinearMap.adjoint_inner_right (toeplitz (fourierLp (T := 1) ∞ (n : ℤ))) x _,
    ContinuousLinearMap.adjoint_inner_right (hardyHankel φ) _ y,
    ContinuousLinearMap.adjoint_inner_right (hardyHankel (fourierLp (T := 1) ∞ (n : ℤ) * φ)) x y,
    hardyHankel_fourierLp_natCast_mul, ContinuousLinearMap.comp_apply]

private lemma norm_fourierLp_le_one (k : ℤ) : ‖fourierLp (T := 1) ∞ k‖ ≤ 1 := by
  change ‖ContinuousMap.toLp ∞ μT ℂ (fourier k)‖ ≤ 1
  rw [norm_continuousMap_toLp_unitAddCircle]
  exact (ContinuousMap.norm_le _ zero_le_one).mpr fun t ↦ by rw [fourier_apply, Circle.norm_coe]

private lemma fourierLp_neg_mul_fourierLp (k : ℤ) :
    fourierLp (T := 1) ∞ (-k) * fourierLp (T := 1) ∞ k = 1 := Lp.ext <| by
  filter_upwards [Lp.coeFn_mul (fourierLp (T := 1) ∞ (-k)) (fourierLp (T := 1) ∞ k),
    coeFn_fourierLp (T := 1) ∞ (-k), coeFn_fourierLp (T := 1) ∞ k,
    Lp.coeFn_one (E := ℂ) (μ := μT)] with t hmul hn hk h1
  rw [hmul, Pi.mul_apply, hn, hk, fourier_neg_mul_fourier, h1, Pi.one_apply]

private lemma tendsto_toeplitz_fourierLp_neg_apply (x : HardySpace) :
    Tendsto (fun n : ℕ ↦ toeplitz (fourierLp (T := 1) ∞ (-(n : ℤ))) x) atTop (𝓝 0) := by
  let A : ℕ → HardySpace →L[ℂ] HardySpace := fun n ↦ toeplitz (fourierLp (T := 1) ∞ (-(n : ℤ)))
  have hA_norm (n : ℕ) : ‖A n‖ ≤ 1 :=
    (norm_toeplitz_le _).trans (norm_fourierLp_le_one (-(n : ℤ)))
  have hbasis (n k : ℕ) (hn : k < n) : A n (hardyBasis k) = 0 := by
    refine hardyBasis.repr.injective ?_; ext i
    simp only [A, map_zero, lp.coeFn_zero, Pi.zero_apply, hardyBasis_repr_toeplitz_apply,
      coe_hardyBasis, fourierCoeff_smul_fourierBasis, fourierCoeff_fourierLp]
    exact ite_eq_right_iff.mpr (by omega)
  have hspan : ∀ y ∈ Submodule.span ℂ (Set.range hardyBasis), ∀ᶠ n in atTop, A n y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, rfl⟩ := hz
      exact eventually_atTop.mpr ⟨k + 1, fun n hn ↦ hbasis n k hn⟩
    | zero => exact Eventually.of_forall fun _ ↦ map_zero _
    | add u v _ _ hu hv =>
      exact (hu.and hv).mono fun n ⟨hu', hv'⟩ ↦ by rw [map_add, hu', hv', add_zero]
    | smul c u _ hu => exact hu.mono fun n hu' ↦ by rw [map_smul, hu', smul_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense : Dense (Submodule.span ℂ (Set.range hardyBasis) : Set HardySpace) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hardyBasis.dense_span
  obtain ⟨y, hy_mem, hy_dist⟩ := hdense.exists_dist_lt x (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hspan y hy_mem)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_zero_right]
  calc ‖A n x‖ = ‖A n (x - y) + A n y‖ := by rw [← map_add, sub_add_cancel]
    _ = ‖A n (x - y)‖ := by rw [hN n hn, add_zero]
    _ ≤ ‖A n‖ * ‖x - y‖ := (A n).le_opNorm _
    _ ≤ 1 * dist x y := mul_le_mul (hA_norm n) (by rw [dist_eq_norm]) (norm_nonneg _) zero_le_one
    _ < ε := by linarith

/-- **Hartman's theorem** for `AddCircle.hardyHankel`: `hardyHankel φ` is a compact operator if
and only if $\varphi \in H^\infty(\mathbb{T}) + C(\mathbb{T})$. -/
theorem isCompactOperator_hardyHankel_iff_mem_sarasonAlgebra
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCompactOperator (hardyHankel φ) ↔ φ ∈ sarasonAlgebra := by
  constructor
  · intro hK
    let A : ℕ → HardySpace →L[ℂ] HardySpace := fun n ↦ toeplitz (fourierLp (T := 1) ∞ (-(n : ℤ)))
    have hcomp := ContinuousLinearMap.tendsto_comp_zero_of_isCompactOperator (l := atTop)
      (fun n : ℕ ↦ (norm_toeplitz_le _).trans (norm_fourierLp_le_one (-(n : ℤ))))
      tendsto_toeplitz_fourierLp_neg_apply (ContinuousLinearMap.adjoint (hardyHankel φ))
      hK.adjoint
    have hnorm_lim :
        Tendsto (fun n : ℕ ↦ ‖hardyHankel (fourierLp (T := 1) ∞ (n : ℤ) * φ)‖) atTop (𝓝 0) := by
      refine (tendsto_norm_zero.comp hcomp).congr fun n ↦ ?_
      change ‖A n ∘L ContinuousLinearMap.adjoint (hardyHankel φ)‖ = _
      rw [adjoint_hardyHankel_fourierLp_natCast_mul n φ, LinearIsometryEquiv.norm_map]
    choose h hh hnorm using fun n : ℕ ↦
      exists_mem_hardyMultiplierAlgebra_norm_sub_eq_norm_hardyHankel
        (fourierLp (T := 1) ∞ (n : ℤ) * φ)
    have hlim : Tendsto (fun n : ℕ ↦ fourierLp (T := 1) ∞ (-(n : ℤ)) * h n) atTop (𝓝 φ) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm_lim
          (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have hmul_eq : fourierLp (T := 1) ∞ (-(n : ℤ)) * h n - φ =
          -(fourierLp (T := 1) ∞ (-(n : ℤ)) * (fourierLp (T := 1) ∞ (n : ℤ) * φ - h n)) := by
        calc fourierLp (T := 1) ∞ (-(n : ℤ)) * h n - φ
            = fourierLp (T := 1) ∞ (-(n : ℤ)) * h n -
                (fourierLp (T := 1) ∞ (-(n : ℤ)) * fourierLp (T := 1) ∞ (n : ℤ)) * φ := by
              rw [fourierLp_neg_mul_fourierLp, one_mul]
          _ = _ := by ring
      rw [hmul_eq, norm_neg]
      exact (norm_mul_le _ _).trans <| (mul_le_mul (norm_fourierLp_le_one _) (hnorm n).le
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact isClosed_sarasonAlgebra.mem_of_tendsto hlim <| Eventually.of_forall fun n ↦
      mul_mem (fourierLp_mem_sarasonAlgebra (-(n : ℤ)))
        (mem_sarasonAlgebra_of_mem_hardyMultiplierAlgebra (hh n))
  · intro hφ
    obtain ⟨h, hh, f, hf, rfl⟩ := (mem_sarasonAlgebra_iff φ).mp hφ
    obtain ⟨fC, rfl⟩ := (mem_continuousCircleSubalgebra_iff f).mp hf
    have hh0 : hardyHankel h = 0 :=
      (hardyHankel_eq_zero_iff h).mpr ((mem_hardyMultiplierAlgebra_iff h).mp hh)
    rw [map_add, hh0, zero_add, isCompactOperator_hardyHankel_iff]
    exact TauCeti.isCompactOperator_hankel_toLp fC

/-- **Hartman's theorem** for `TauCeti.hankel`: `hankel φ` is a compact operator if and only if
$\varphi \in H^\infty(\mathbb{T}) + C(\mathbb{T})$. -/
theorem isCompactOperator_hankel_iff_mem_sarasonAlgebra
    (φ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) :
    IsCompactOperator (hankel φ) ↔ φ ∈ sarasonAlgebra :=
  (isCompactOperator_hardyHankel_iff φ).symm.trans
    (isCompactOperator_hardyHankel_iff_mem_sarasonAlgebra φ)

end Hartman

/-! ### Concrete Non-Degenerate Witnesses and Sharpness -/

section Sharpness

/-- Every continuous symbol induces a compact Hardy-valued Hankel operator. -/
theorem isCompactOperator_hardyHankel_continuousMap (f : C(UnitAddCircle, ℂ)) :
    IsCompactOperator
      (hardyHankel (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ f)) :=
  (isCompactOperator_hardyHankel_iff_mem_sarasonAlgebra _).mpr
    (continuousMap_toLp_mem_sarasonAlgebra f)

/-- The symbol $e_{-1}$ belongs to Sarason's algebra $H^\infty(\mathbb{T}) + C(\mathbb{T})$ but
not to $H^\infty(\mathbb{T})$, witnessing $H^\infty(\mathbb{T}) \subsetneq
H^\infty(\mathbb{T}) + C(\mathbb{T})$. -/
theorem fourierLp_neg_one_mem_sarasonAlgebra_not_hardy :
    fourierLp (T := 1) ∞ (-1) ∈ sarasonAlgebra ∧
      fourierLp (T := 1) ∞ (-1) ∉ TauCeti.hardyMultiplierAlgebra :=
  ⟨fourierLp_mem_sarasonAlgebra (-1),
    (fourierLp_mem_hardyMultiplierAlgebra_iff (-1)).not.mpr (by omega)⟩

/-- The unimodular smooth circle function $t \mapsto \exp(i \sin(2\pi t))$, written in terms of
Fourier monomials as $\exp\bigl((e_1(t) - e_{-1}(t))/2\bigr)$. -/
@[expose] def expISinCircle : C(UnitAddCircle, ℂ) :=
  ⟨fun t ↦ Complex.exp ((fourier (T := 1) 1 t - fourier (T := 1) (-1) t) / 2),
    (((fourier (T := 1) 1).continuous.sub
      (fourier (T := 1) (-1)).continuous).div_const 2).cexp⟩

/-- Pointwise evaluation formula for `AddCircle.expISinCircle`. -/
@[simp] theorem expISinCircle_apply (t : UnitAddCircle) :
    expISinCircle t = Complex.exp ((fourier (T := 1) 1 t - fourier (T := 1) (-1) t) / 2) := rfl

private lemma expISinCircle_coe (x : ℝ) :
    expISinCircle (x : UnitAddCircle) =
      Complex.exp ((Real.sin (2 * Real.pi * x) : ℂ) * Complex.I) := by
  rw [expISinCircle_apply, fourier_one_coe_apply, fourier_neg_one_coe_apply, div_one]
  congr 1; push_cast; ring

/-- `AddCircle.expISinCircle` is unimodular everywhere on `UnitAddCircle`. -/
theorem norm_expISinCircle_apply (t : UnitAddCircle) : ‖expISinCircle t‖ = 1 := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep t
  change ‖expISinCircle (x : UnitAddCircle)‖ = 1
  rw [expISinCircle_coe]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma two_mul_fourierCoeff_expISinCircle (n : ℤ) :
    2 * (n : ℂ) * fourierCoeff (⇑expISinCircle) n =
      fourierCoeff (⇑expISinCircle) (n - 1) + fourierCoeff (⇑expISinCircle) (n + 1) := by
  let g₁ : ℝ → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I * (n : ℂ)) * (x : ℂ))
  let g₂ : ℝ → ℂ := fun x ↦ Complex.exp ((Real.sin (2 * Real.pi * x) : ℂ) * Complex.I)
  let F : ℝ → ℂ := fun x ↦ g₁ x * g₂ x
  have hF_eq (x : ℝ) : F x = fourier (T := 1) (-n) (x : UnitAddCircle) *
      expISinCircle (x : UnitAddCircle) := by
    dsimp only [F, g₁, g₂]; rw [fourier_coe_apply, expISinCircle_coe]; congr 2; push_cast; ring
  have hg₁ (x : ℝ) : HasDerivAt g₁ (g₁ x * (-(2 * Real.pi * Complex.I * (n : ℂ)))) x := by
    simpa only [id, Complex.ofReal_one, mul_one] using
      ((hasDerivAt_id x).ofReal_comp.const_mul (-(2 * Real.pi * Complex.I * (n : ℂ)))).cexp
  have hg₂ (x : ℝ) : HasDerivAt g₂
      (g₂ x * (((2 * Real.pi * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) * Complex.I)) x :=
    ((((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul (2 * Real.pi))).congr_deriv
        (by simp; ring)).ofReal_comp.mul_const Complex.I).cexp
  let F' : ℝ → ℂ := fun x ↦
    2 * Real.pi * Complex.I * (-(n : ℂ) + (Real.cos (2 * Real.pi * x) : ℂ)) * F x
  have hF_deriv (x : ℝ) : HasDerivAt F (F' x) x := by
    refine ((hg₁ x).mul (hg₂ x)).congr_deriv ?_; dsimp only [F', F]; push_cast; ring
  have hF_cont : Continuous F :=
    (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (expISinCircle.continuous.comp (AddCircle.continuous_mk' 1))).congr fun x ↦ (hF_eq x).symm
  have hF'_cont : Continuous F' :=
    (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).mul hF_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
    (hF'_cont.intervalIntegrable 0 1)
  have hF10 : F 1 - F 0 = 0 := by
    rw [hF_eq 1, hF_eq 0, AddCircle.coe_period, AddCircle.coe_zero, sub_self]
  have hfactor : (∫ x in (0 : ℝ)..1, F' x) = (2 * Real.pi * Complex.I) *
      ∫ x in (0 : ℝ)..1, (-(n : ℂ) + (Real.cos (2 * Real.pi * x) : ℂ)) * F x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp only [F']; ring
  rw [hF10, hfactor] at hftc
  have hint_zero : ∫ x in (0 : ℝ)..1,
      (-(n : ℂ) + (Real.cos (2 * Real.pi * x) : ℂ)) * F x = 0 :=
    (mul_eq_zero.mp hftc).resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hint_mode (k : ℤ) : IntervalIntegrable (fun x : ℝ ↦
      fourier (T := 1) k (x : UnitAddCircle) * expISinCircle (x : UnitAddCircle)) volume 0 1 :=
    (((fourier k).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (expISinCircle.continuous.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  have hfc_eq (k : ℤ) : ∫ x in (0 : ℝ)..1,
      fourier (T := 1) (-k) (x : UnitAddCircle) * expISinCircle (x : UnitAddCircle) =
      fourierCoeff (⇑expISinCircle) k := by
    rw [fourierCoeff_eq_intervalIntegral (⇑expISinCircle) k 0, zero_add, one_div_one,
      one_smul]; rfl
  have hintegrand (x : ℝ) : (-(n : ℂ) + (Real.cos (2 * Real.pi * x) : ℂ)) * F x =
      (-(n : ℂ) * F x) + (1 / 2 : ℂ) *
        (fourier (T := 1) (-(n - 1)) (x : UnitAddCircle) * expISinCircle (x : UnitAddCircle)) +
      (1 / 2 : ℂ) * (fourier (T := 1) (-(n + 1)) (x : UnitAddCircle) *
        expISinCircle (x : UnitAddCircle)) := by
    have hcos : (Real.cos (2 * Real.pi * x) : ℂ) =
        (fourier (T := 1) 1 (x : UnitAddCircle) +
          fourier (T := 1) (-1) (x : UnitAddCircle)) / 2 := by
      rw [fourier_one_coe_apply, fourier_neg_one_coe_apply, div_one]; ring
    have hm1 : fourier (T := 1) 1 (x : UnitAddCircle) *
        fourier (T := 1) (-n) (x : UnitAddCircle) =
        fourier (T := 1) (-(n - 1)) (x : UnitAddCircle) := by
      rw [← fourier_add, show (1 : ℤ) + -n = -(n - 1) by omega]
    have hp1 : fourier (T := 1) (-1) (x : UnitAddCircle) *
        fourier (T := 1) (-n) (x : UnitAddCircle) =
        fourier (T := 1) (-(n + 1)) (x : UnitAddCircle) := by
      rw [← fourier_add, show (-1 : ℤ) + -n = -(n + 1) by omega]
    rw [hcos, hF_eq x]
    linear_combination (1 / 2 : ℂ) * expISinCircle (x : UnitAddCircle) * (hm1 + hp1)
  rw [intervalIntegral.integral_congr (fun x _ ↦ hintegrand x),
    intervalIntegral.integral_add (((hF_cont.intervalIntegrable 0 1).const_mul _).add
      ((hint_mode _).const_mul _)) ((hint_mode _).const_mul _),
    intervalIntegral.integral_add ((hF_cont.intervalIntegrable 0 1).const_mul _)
      ((hint_mode _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_congr (fun x _ ↦ hF_eq x),
    hfc_eq n, hfc_eq (n - 1), hfc_eq (n + 1)] at hint_zero
  linear_combination -2 * hint_zero

private lemma eventually_fourierCoeff_neg_eq_zero_of_poly_rel
    (d M : ℕ) (hM : 1 ≤ M) (c : ℕ → ℂ) (hcd : c d ≠ 0)
    (hrel : ∀ m : ℕ, M ≤ m →
      ∑ k ∈ Finset.range (d + 1), c k * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k) = 0) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → fourierCoeff (⇑expISinCircle) (-(m : ℤ)) = 0 := by
  induction d generalizing M c with
  | zero =>
    refine ⟨M, fun m hm ↦ ?_⟩
    have h0 := hrel m hm
    rw [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left hcd
  | succ d ih =>
    let c' : ℕ → ℂ := fun j ↦ ((j + 1 : ℕ) : ℂ) * c (j + 1)
    refine ih (M + 2) (by omega) c'
      (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)) hcd) fun m' hm' ↦ ?_
    let m : ℕ := m' - 1
    have hcomb : ∑ k ∈ Finset.range (d + 2),
        c k * (2 * (-(m : ℤ) - k : ℂ) * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k) +
          2 * (m : ℂ) * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k)) = 0 := by
      have h1 : ∀ k ∈ Finset.range (d + 2),
          c k * (2 * (-(m : ℤ) - k : ℂ) * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k) +
            2 * (m : ℂ) * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k)) =
          c k * fourierCoeff (⇑expISinCircle) (-((m + 1 : ℕ) : ℤ) - k) +
          c k * fourierCoeff (⇑expISinCircle) (-((m - 1 : ℕ) : ℤ) - k) +
          (2 * (m : ℂ)) * (c k * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k)) := fun k _ ↦ by
        have hrec := two_mul_fourierCoeff_expISinCircle (-(m : ℤ) - k)
        rw [show (-(m : ℤ) - k - 1 : ℤ) = -((m + 1 : ℕ) : ℤ) - k by omega,
          show (-(m : ℤ) - k + 1 : ℤ) = -((m - 1 : ℕ) : ℤ) - k by omega,
          show ((-(m : ℤ) - k : ℤ) : ℂ) = -(m : ℂ) - k by push_cast; ring] at hrec
        linear_combination c k * hrec
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hrel (m + 1) (by omega), hrel (m - 1) (by omega), hrel m (by omega),
        add_zero, mul_zero, add_zero]
    have hshift : -2 * ∑ j ∈ Finset.range (d + 1),
        c' j * fourierCoeff (⇑expISinCircle) (-(m' : ℤ) - j) =
        ∑ k ∈ Finset.range (d + 2),
          c k * (2 * (-(m : ℤ) - k : ℂ) * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k) +
            2 * (m : ℂ) * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k)) := by
      rw [Finset.sum_range_succ' _ (d + 1), show c 0 * (2 * (-(m : ℤ) - ((0 : ℕ) : ℂ)) *
          fourierCoeff (⇑expISinCircle) (-(m : ℤ) - (0 : ℕ)) +
          2 * (m : ℂ) * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - (0 : ℕ))) = 0 by
        simp only [Nat.cast_zero, sub_zero]; push_cast; ring, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c']
      rw [show (m' : ℤ) = (m : ℤ) + 1 by omega,
        show -((m : ℤ) + 1) - j = -(m : ℤ) - ((j + 1 : ℕ) : ℤ) by omega]
      push_cast; ring
    rw [← hshift] at hcomb
    exact (mul_eq_zero.mp hcomb).resolve_left (by norm_num)

private lemma sum_fourierLp_smul_lpTwo (s : Finset ℕ) (c : ℕ → ℂ) (g : Lp ℂ 2 μT) :
    (∑ k ∈ s, c k • fourierLp (T := 1) ∞ (k : ℤ)) • g =
      ∑ k ∈ s, c k • (fourierLp (T := 1) ∞ (k : ℤ) • g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← Lp.multiplicationOperator_apply]
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, Finset.sum_insert hks, ← Lp.multiplicationOperator_apply,
      Lp.multiplicationOperator_add, Lp.multiplicationOperator_smul, add_apply, smul_apply,
      Lp.multiplicationOperator_apply, Lp.multiplicationOperator_apply, ih]

/-- The anti-analytic projection of `AddCircle.expISinCircle` is not a rational circle
function. -/
theorem not_isRationalCircleFunction_expISinCircle :
    ¬ IsRationalCircleFunction ((1 - hardySubmodule.starProjection)
      (lpInftyToLpTwo (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        expISinCircle))) := by
  intro hrat
  rw [isRationalCircleFunction_iff] at hrat
  rcases hrat with ⟨p, q, hq_ne, hgae⟩
  let fInf : Lp ℂ ∞ μT := ContinuousMap.toLp ∞ μT ℂ expISinCircle
  let g : Lp ℂ 2 μT := (1 - hardySubmodule.starProjection) (lpInftyToLpTwo fInf)
  let polyLp : Polynomial ℂ → Lp ℂ ∞ μT := fun r ↦
    ∑ k ∈ Finset.range (r.natDegree + 1), r.coeff k • fourierLp (T := 1) ∞ (k : ℤ)
  have hpoly_ae (r : Polynomial ℂ) :
      ∀ᵐ t : UnitAddCircle ∂μT, polyLp r t = r.eval (AddCircle.toCircle t : ℂ) := by
    have hsum : ∀ s : Finset ℕ, ∀ᵐ t : UnitAddCircle ∂μT,
        (∑ k ∈ s, r.coeff k • fourierLp (T := 1) ∞ (k : ℤ) : Lp ℂ ∞ μT) t =
          ∑ k ∈ s, r.coeff k * (AddCircle.toCircle t : ℂ) ^ k := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ ∞ μT] with t ht
        rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
      | insert k s hks ih =>
        filter_upwards [Lp.coeFn_add (r.coeff k • fourierLp (T := 1) ∞ (k : ℤ))
            (∑ j ∈ s, r.coeff j • fourierLp (T := 1) ∞ (j : ℤ)),
          Lp.coeFn_smul (r.coeff k) (fourierLp (T := 1) ∞ (k : ℤ)),
          coeFn_fourierLp (T := 1) ∞ (k : ℤ), ih] with t hadd hsmul hfour hs
        rw [Finset.sum_insert hks, Finset.sum_insert hks, hadd, Pi.add_apply, hsmul,
          Pi.smul_apply, hfour, fourier_natCast_eq_toCircle_pow, smul_eq_mul, hs]
    filter_upwards [hsum (Finset.range (r.natDegree + 1))] with t ht
    simpa only [polyLp, Polynomial.eval_eq_sum_range] using ht
  have hq_nz : ∀ᵐ t : UnitAddCircle ∂μT, q.eval (AddCircle.toCircle t : ℂ) ≠ 0 := by
    rw [ae_iff]; classical
    have : Nontrivial UnitAddCircle := ⟨⟨0, ↑(1 / 2 : ℝ), fun h ↦ by
      have hf := fourier_add_half_inv_index (T := 1) (n := 1) one_ne_zero zero_lt_one 0
      norm_num [← h, fourier_eval_zero] at hf⟩⟩
    have hinj : Function.Injective (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      Subtype.val_injective.comp (AddCircle.injective_toCircle (T := 1) one_ne_zero)
    exact Set.Finite.measure_zero
      ((q.roots.toFinset.finite_toSet.preimage hinj.injOn).subset fun t ht ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at ht
        simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset,
          Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def, ht]) μT
  have hqg_eq : polyLp q • g = lpInftyToLpTwo (polyLp p) := Lp.ext <| by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (polyLp q) g, hpoly_ae q,
      coeFn_lpInftyToLpTwo (polyLp p), hpoly_ae p, hgae, hq_nz] with t hsmul hqt hp2 hpt hgt hqnz
    rw [hsmul, Pi.smul_apply', smul_eq_mul, hqt, hgt, mul_div_cancel₀ _ hqnz, hp2, hpt]
  have hqg_mem : polyLp q • g ∈ hardySubmodule := by
    rw [hqg_eq, mem_hardySubmodule_iff]
    intro n hn; rw [fourierCoeff_lpInftyToLpTwo]
    exact (fourierCoeff_lpInfty_sum_fourierLp _ _ n).trans (ite_eq_right_iff.mpr (by omega))
  have hg_fc {r : ℤ} (hr : r < 0) : fourierCoeff g r = fourierCoeff (⇑expISinCircle) r := by
    let pH : HardySpace := ⟨hardySubmodule.starProjection (lpInftyToLpTwo fInf),
      Submodule.starProjection_apply_mem _ _⟩
    have hsub : g = lpInftyToLpTwo fInf - (pH : Lp ℂ 2 μT) := rfl
    rw [hsub, fourierCoeff_sub_lpTwo, HardySpace.fourierCoeff_eq_zero pH hr, sub_zero,
      fourierCoeff_lpInftyToLpTwo]
    exact congrFun
      (fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μT expISinCircle)) r
  have hrel (m : ℕ) (hm : 1 ≤ m) :
      ∑ k ∈ Finset.range (q.natDegree + 1),
        q.coeff k * fourierCoeff (⇑expISinCircle) (-(m : ℤ) - k) = 0 := by
    have h0 := (mem_hardySubmodule_iff _).mp hqg_mem (-(m : ℤ)) (by omega)
    rw [sum_fourierLp_smul_lpTwo, ← fourierBasis_repr, HilbertBasis.repr_apply_apply,
      inner_sum] at h0
    simp_rw [inner_smul_right, ← HilbertBasis.repr_apply_apply, fourierBasis_repr,
      fourierCoeff_fourierLp_smul] at h0
    rw [← h0]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hg_fc (by omega)]
  obtain ⟨N, hN⟩ := eventually_fourierCoeff_neg_eq_zero_of_poly_rel q.natDegree 1 le_rfl
    q.coeff (Polynomial.leadingCoeff_ne_zero.mpr hq_ne) hrel
  have hall_zero : ∀ n : ℤ, fourierCoeff (⇑expISinCircle) n = 0 := by
    have hge (t : ℕ) : fourierCoeff (⇑expISinCircle) (-(N : ℤ) + t) = 0 := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        rcases t with _ | t
        · simpa using hN N le_rfl
        · have hrec := two_mul_fourierCoeff_expISinCircle (-(N : ℤ) + t)
          have htm1 : fourierCoeff (⇑expISinCircle) (-(N : ℤ) + t - 1) = 0 := by
            rcases t with _ | t'
            · rw [Nat.cast_zero, add_zero, show -(N : ℤ) - 1 = -((N + 1 : ℕ) : ℤ) by omega]
              exact hN (N + 1) (by omega)
            · rw [show -(N : ℤ) + ((t' + 1 : ℕ) : ℤ) - 1 = -(N : ℤ) + (t' : ℤ) by omega]
              exact ih t' (by omega)
          rw [ih t (by omega), htm1, mul_zero, zero_add] at hrec
          rw [show -(N : ℤ) + ((t + 1 : ℕ) : ℤ) = -(N : ℤ) + t + 1 by omega]; exact hrec.symm
    intro n
    rcases le_or_gt (-(N : ℤ)) n with hn | hn
    · obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n + N)
      rw [show n = -(N : ℤ) + t by omega]; exact hge t
    · rw [show n = -((-n).toNat : ℤ) by omega]; exact hN (-n).toNat (by omega)
  have hf0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero expISinCircle hall_zero
  have hnorm1 := norm_expISinCircle_apply 0
  rw [hf0, ContinuousMap.zero_apply, norm_zero] at hnorm1
  exact zero_ne_one hnorm1

/-- `AddCircle.expISinCircle` induces a compact Hardy-valued Hankel operator that does **not**
have finite-dimensional range, showing that compact Hankel operators strictly extend finite-rank
Hankel operators. -/
theorem isCompactOperator_and_not_hasFiniteRange_hardyHankel_expISinCircle :
    IsCompactOperator
        (hardyHankel (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ expISinCircle)) ∧
      ¬ (hardyHankel (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ expISinCircle) :
        HardySpace →ₗ[ℂ] HardySpace).HasFiniteRange :=
  ⟨isCompactOperator_hardyHankel_continuousMap expISinCircle,
    (hasFiniteRange_hardyHankel_iff_isRationalCircleFunction _).not.mpr
      not_isRationalCircleFunction_expISinCircle⟩

end Sharpness

end AddCircle
