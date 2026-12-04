/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Analytic.Gevrey.ParametricCalculus

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parametric Gevrey Maps and Abstract Dimension Truncation

This module develops anisotropic parametric Gevrey regularity on the countable parameter cube
`[-1/2, 1/2]^ℕ`, finite-dimensional multivariate tail Taylor expansion, and the abstract
dimension truncation theorem achieving the rate `s^(-2 / p + 1)` in both weak (dual) and strong
(Bochner norm) forms.

## Main definitions

- `PaperLib.Gevrey.IsParametricGevrey`: anisotropic `(s, β)`-Gevrey regularity on `paramCube`.
- `PaperLib.Gevrey.tailRay`: linear interpolation ray from `truncateParam s y` to
  `truncateParam M y`.
- `PaperLib.Gevrey.dimTruncOrder`, `PaperLib.Gevrey.dimTruncConstI`,
  `PaperLib.Gevrey.dimTruncConstII`, `PaperLib.Gevrey.dimTruncConst`: explicit Taylor
  truncation order `⌈1 / (1 - p)⌉` and positive dimension truncation constants.

## Main results

- `PaperLib.Gevrey.IsParametricGevrey.comp_continuousLinearMap`,
  `PaperLib.Gevrey.IsParametricGevrey.tendsto_truncateParam`,
  `PaperLib.Gevrey.IsParametricGevrey.integrable`,
  `PaperLib.Gevrey.IsParametricGevrey.integrable_truncateParam`: linear map composition,
  anchored convergence of truncations, and Bochner integrability under `paramMeasure`.
- `PaperLib.Gevrey.tail_taylor_expansion`: finite-dimensional multivariate tail Taylor expansion
  with integral remainder.
- `PaperLib.Gevrey.dimTruncConst_pos`, `PaperLib.Gevrey.abstract_dimension_truncation_dual`,
  `PaperLib.Gevrey.abstract_dimension_truncation`: positivity of the truncation constant and
  abstract dimension truncation bounds in dual and Bochner norm forms.
- `PaperLib.Gevrey.isParametricGevrey_coord_zero`,
  `PaperLib.Gevrey.not_isParametricGevrey_abs_coord_zero`: positive and negative non-vacuity
  witnesses for `IsParametricGevrey`.

## References

- L. Boutet de Monvel and P. Krée, *Pseudo-differential operators and Gevrey classes*,
  Ann. Inst. Fourier **17** (1967), no. 1, 295–323.
- R. W. Braun, R. Meise, and B. A. Taylor, *Ultradifferentiable functions and Fourier analysis*,
  Results Math. **17** (1990), no. 3–4, 206–237.
- A. B. Ferrari and E. S. Titi, *Gevrey regularity for nonlinear analytic parabolic equations*,
  Comm. Partial Differential Equations **23** (1998), no. 1–2, 424–448.
- L. Rodino, *Linear Partial Differential Operators in Gevrey Spaces*, World Scientific, 1993.
- L. Hörmander, *The Analysis of Linear Partial Differential Operators I*,
  Classics in Mathematics, Springer, 2003.
-/

public section

open MeasureTheory Filter Topology Set
open scoped BigOperators Nat ENNReal Interval ContDiff

namespace PaperLib.Gevrey

/-! ### Parametric Gevrey regularity -/

section ParametricGevrey

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Anisotropic parametric `(s, β)`-Gevrey regularity on `paramCube = [-1/2, 1/2]^ℕ`:
every finite-coordinate section is `C^∞` on `finParamCube m`, every mixed partial derivative
`paramPartialDeriv ν g` is continuous on `paramCube`, and
`‖paramPartialDeriv ν g y‖ ≤ C * ρ ^ |ν| * (|ν|!) ^ s * β ^ ν` for all `ν : ℕ →₀ ℕ` and
`y ∈ paramCube`. -/
@[expose]
def IsParametricGevrey (s C ρ : ℝ) (β : ℕ → ℝ) (g : (ℕ → ℝ) → X) : Prop :=
  HasSmoothParamSections g ∧
    (∀ ν : ℕ →₀ ℕ, ContinuousOn (paramPartialDeriv ν g) paramCube) ∧
    (∀ ν : ℕ →₀ ℕ, ∀ y ∈ paramCube,
      ‖paramPartialDeriv ν g y‖ ≤
        C * ρ ^ order ν * ((order ν).factorial : ℝ) ^ s * weightPow β ν)

lemma isParametricGevrey_def (s C ρ : ℝ) (β : ℕ → ℝ) (g : (ℕ → ℝ) → X) :
    IsParametricGevrey s C ρ β g =
      (HasSmoothParamSections g ∧
        (∀ ν : ℕ →₀ ℕ, ContinuousOn (paramPartialDeriv ν g) paramCube) ∧
        (∀ ν : ℕ →₀ ℕ, ∀ y ∈ paramCube,
          ‖paramPartialDeriv ν g y‖ ≤
            C * ρ ^ order ν * ((order ν).factorial : ℝ) ^ s * weightPow β ν)) := rfl

@[grind =]
lemma isParametricGevrey_iff {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X} :
    IsParametricGevrey s C ρ β g ↔
      HasSmoothParamSections g ∧
        (∀ ν : ℕ →₀ ℕ, ContinuousOn (paramPartialDeriv ν g) paramCube) ∧
        (∀ ν : ℕ →₀ ℕ, ∀ y ∈ paramCube,
          ‖paramPartialDeriv ν g y‖ ≤
            C * ρ ^ order ν * ((order ν).factorial : ℝ) ^ s * weightPow β ν) := Iff.rfl

lemma IsParametricGevrey.hasSmoothParamSections {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) : HasSmoothParamSections g := hg.1

lemma IsParametricGevrey.continuousOn_paramPartialDeriv {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) (ν : ℕ →₀ ℕ) :
    ContinuousOn (paramPartialDeriv ν g) paramCube := hg.2.1 ν

lemma IsParametricGevrey.continuousOn {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) : ContinuousOn g paramCube := by
  simpa [show paramPartialDeriv 0 g = g from funext (paramPartialDeriv_zero g)] using hg.2.1 0

lemma IsParametricGevrey.norm_paramPartialDeriv_le {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) (ν : ℕ →₀ ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    ‖paramPartialDeriv ν g y‖ ≤
      C * ρ ^ order ν * ((order ν).factorial : ℝ) ^ s * weightPow β ν := hg.2.2 ν y hy

lemma IsParametricGevrey.norm_le {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) {y : ℕ → ℝ} (hy : y ∈ paramCube) : ‖g y‖ ≤ C := by
  simpa using hg.2.2 0 y hy

lemma IsParametricGevrey.nonneg_C {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) : 0 ≤ C :=
  (norm_nonneg _).trans (hg.norm_le zero_mem_paramCube)

/-- Post-composition with a continuous linear map `L : X →L[ℝ] Y` preserves `IsParametricGevrey`,
scaling `C` by `‖L‖`. -/
theorem IsParametricGevrey.comp_continuousLinearMap {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) (L : X →L[ℝ] Y) :
    IsParametricGevrey s (‖L‖ * C) ρ β (L ∘ g) := by
  refine ⟨fun m y hy ↦ L.contDiff.comp_contDiffOn (hg.1 m y hy), fun ν ↦ ?_, fun ν y hy ↦ ?_⟩
  · exact (L.continuous.comp_continuousOn (hg.2.1 ν)).congr
      fun y hy ↦ paramPartialDeriv_comp_continuousLinearMap L hg.1 ν hy
  · rw [paramPartialDeriv_comp_continuousLinearMap L hg.1 ν hy]
    calc ‖L (paramPartialDeriv ν g y)‖ ≤ ‖L‖ * ‖paramPartialDeriv ν g y‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (C * ρ ^ order ν * ((order ν).factorial : ℝ) ^ s * weightPow β ν) :=
          mul_le_mul_of_nonneg_left (hg.2.2 ν y hy) (norm_nonneg L)
      _ = ‖L‖ * C * ρ ^ order ν * ((order ν).factorial : ℝ) ^ s * weightPow β ν := by ring

/-- Pointwise anchored convergence of finite-dimensional truncations for parametric Gevrey maps. -/
theorem IsParametricGevrey.tendsto_truncateParam {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    Tendsto (fun m : ℕ ↦ g (truncateParam m y)) atTop (𝓝 (g y)) :=
  (hg.continuousOn y hy).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_truncateParam_self y, Eventually.of_forall fun m ↦ truncateParam_mem_paramCube m hy⟩

/-- Every parametric Gevrey map is Bochner integrable with respect to `paramMeasure`. -/
theorem IsParametricGevrey.integrable {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) : Integrable g paramMeasure := by
  refine Integrable.of_bound (by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_paramCube]
    exact hg.continuousOn.aestronglyMeasurable_of_isCompact isCompact_paramCube
      measurableSet_paramCube) C ?_
  filter_upwards [ae_mem_paramCube] with y hy using hg.norm_le hy

/-- Every finite-dimensional truncation `y ↦ g (truncateParam m y)` of a parametric Gevrey map
is Bochner integrable with respect to `paramMeasure`. -/
theorem IsParametricGevrey.integrable_truncateParam {s C ρ : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hg : IsParametricGevrey s C ρ β g) (m : ℕ) :
    Integrable (fun y ↦ g (truncateParam m y)) paramMeasure := by
  refine Integrable.of_bound (by
    rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_paramCube]
    exact (hg.continuousOn.comp (continuous_truncateParam m).continuousOn
      fun _ hy ↦ truncateParam_mem_paramCube m hy).aestronglyMeasurable_of_isCompact
      isCompact_paramCube measurableSet_paramCube) C ?_
  filter_upwards [ae_mem_paramCube] with y hy using hg.norm_le (truncateParam_mem_paramCube m hy)

end ParametricGevrey

/-! ### Multivariate tail Taylor expansion -/

section TailTaylor

/-- Linear interpolation ray from `truncateParam s y` (`t = 0`) to `truncateParam M y` (`t = 1`). -/
@[expose]
def tailRay (s M : ℕ) (y : ℕ → ℝ) (t : ℝ) : ℕ → ℝ :=
  fun j ↦ if j < s then y j else if j < M then t * y j else 0

lemma tailRay_zero (s M : ℕ) (y : ℕ → ℝ) : tailRay s M y 0 = truncateParam s y := by
  ext j; by_cases hjs : j < s
  · simp [tailRay, hjs]
  · simp [tailRay, hjs, Nat.not_lt.mp hjs]

lemma tailRay_one {s M : ℕ} (hsM : s ≤ M) (y : ℕ → ℝ) :
    tailRay s M y 1 = truncateParam M y := by
  ext j; by_cases hjs : j < s
  · simp [tailRay, hjs, lt_of_lt_of_le hjs hsM]
  · by_cases hjM : j < M
    · simp [tailRay, hjs, hjM]
    · simp [tailRay, hjs, hjM, Nat.not_lt.mp hjM]

lemma tailRay_mem_paramCube {s M : ℕ} {y : ℕ → ℝ} (hy : y ∈ paramCube) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : tailRay s M y t ∈ paramCube :=
  mem_paramCube.mpr fun j ↦ by
    by_cases hjs : j < s
    · simpa [tailRay, hjs] using mem_paramCube.mp hy j
    · by_cases hjM : j < M
      · simp only [tailRay, hjs, hjM, ↓reduceIte, Set.mem_Icc]
        have hmul : |t * y j| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_nonneg ht.1]
          nlinarith [ht.2, abs_nonneg (y j), abs_le_half_of_mem_paramCube hy j]
        rw [abs_le] at hmul; exact ⟨by linarith [hmul.1], hmul.2⟩
      · simp only [tailRay, hjs, hjM, ↓reduceIte]; norm_num

private lemma paramSection_tailRay_eq {s M : ℕ} (hsM : s ≤ M) (y : ℕ → ℝ) (t : ℝ) :
    paramSection M 0 (fun i : Fin M ↦ if i.1 < s then y i.1 else t * y i.1) = tailRay s M y t := by
  ext j; by_cases hjM : j < M
  · rw [paramSection_apply_of_lt hjM]; by_cases hjs : j < s <;> simp [tailRay, hjs, hjM]
  · simp [paramSection_apply_of_ge (Nat.not_lt.mp hjM), tailRay, show ¬ j < s by omega, hjM]

private lemma contDiffOn_comp_tailRay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g) {s M : ℕ} (hsM : s ≤ M)
    {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ g (tailRay s M y t)) (Set.Icc (0 : ℝ) 1) := by
  let γ : ℝ → (Fin M → ℝ) := fun t i ↦ if i.1 < s then y i.1 else t * y i.1
  have hγ_smooth : ContDiff ℝ ∞ γ := contDiff_pi.mpr fun i ↦ by
    by_cases his : i.1 < s
    · simpa [γ, his] using contDiff_const
    · simpa [γ, his] using contDiff_id.mul contDiff_const
  have hγ_maps : MapsTo γ (Set.Icc (0 : ℝ) 1) (finParamCube M) := fun t ht ↦
    mem_finParamCube.mpr fun i ↦ by
      have hmem := mem_paramCube.mp (tailRay_mem_paramCube (s := s) (M := M) hy ht) i.1
      by_cases his : i.1 < s
      · simpa [γ, tailRay, his] using hmem
      · simpa [γ, tailRay, his, i.2] using hmem
  have heq : (fun t : ℝ ↦ g (tailRay s M y t)) = (fun z : Fin M → ℝ ↦ g (paramSection M 0 z)) ∘ γ :=
    funext fun t ↦ congrArg g (paramSection_tailRay_eq hsM y t).symm
  rw [heq]; exact (hg M 0 zero_mem_paramCube).comp hγ_smooth.contDiffOn hγ_maps

private lemma derivWithin_comp_tailRay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g) {s M : ℕ} (hsM : s ≤ M)
    {y : ℕ → ℝ} (hy : y ∈ paramCube) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun u : ℝ ↦ g (tailRay s M y u)) (Set.Icc (0 : ℝ) 1) t =
      ∑ j ∈ Finset.Ico s M, y j • paramCoordDeriv j g (tailRay s M y t) := by
  let γ : ℝ → (Fin M → ℝ) := fun u i ↦ if i.1 < s then y i.1 else u * y i.1
  let v : Fin M → ℝ := fun i ↦ if i.1 < s then 0 else y i.1
  have hγ_deriv : HasDerivAt γ v t := hasDerivAt_pi.mpr fun i ↦ by
    by_cases his : i.1 < s
    · simpa [γ, v, his] using hasDerivAt_const t (y i.1)
    · simpa [γ, v, his] using (hasDerivAt_id t).mul_const (y i.1)
  have hγ_maps : MapsTo γ (Set.Icc (0 : ℝ) 1) (finParamCube M) := fun u hu ↦
    mem_finParamCube.mpr fun i ↦ by
      have hmem := mem_paramCube.mp (tailRay_mem_paramCube (s := s) (M := M) hy hu) i.1
      by_cases his : i.1 < s
      · simpa [γ, tailRay, his] using hmem
      · simpa [γ, tailRay, his, i.2] using hmem
  set Φ : (Fin M → ℝ) → X := fun z ↦ g (paramSection M 0 z)
  have hcomp := (((hg M 0 zero_mem_paramCube) (γ t) (hγ_maps ht)).differentiableWithinAt
    (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t hγ_deriv.hasDerivWithinAt hγ_maps
  have hΦγ : (fun u : ℝ ↦ g (tailRay s M y u)) = Φ ∘ γ :=
    funext fun u ↦ congrArg g (paramSection_tailRay_eq hsM y u).symm
  rw [hΦγ, hcomp.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht),
    show v = ∑ i : Fin M, v i • Pi.single (M := fun _ : Fin M ↦ ℝ) i 1 from
      funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
  have hterm : ∀ i : Fin M,
      fderivWithin ℝ Φ (finParamCube M) (γ t) (v i • Pi.single (M := fun _ : Fin M ↦ ℝ) i 1) =
        if s ≤ i.1 then y i.1 • paramCoordDeriv i.1 g (tailRay s M y t) else 0 := fun i ↦ by
    rw [map_smul]
    by_cases his : i.1 < s
    · simp [v, his, show ¬ s ≤ i.1 by omega]
    · rw [ite_eq_left (Nat.not_lt.mp his)]; simp only [v, his, ↓reduceIte]; congr 1
      rw [← paramSection_tailRay_eq hsM y t]
      exact (paramCoordDeriv_eq_fderivWithin hg i.2 zero_mem_paramCube (hγ_maps ht)).symm
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_filter]
  rcases eq_or_lt_of_le hsM with rfl | hlt
  · rw [Finset.Ico_self, Finset.sum_empty]
    exact Finset.sum_eq_zero fun i hi ↦
      absurd (Finset.mem_filter.mp hi).2 (not_le_of_gt i.2)
  · refine Finset.sum_nbij' (fun i : Fin M ↦ i.1)
      (fun j ↦ if h : j < M then ⟨j, h⟩ else ⟨0, by omega⟩)
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
      (fun j hj ↦ by have := Finset.mem_Ico.mp hj; simp [this.2, this.1])
      (fun i _ ↦ by simp [i.2])
      (fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).2]) (fun _ _ ↦ rfl)

private lemma sum_finsuppAntidiag_succ_eq {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (S : Finset ℕ) (y : ℕ → ℝ) (c : (ℕ →₀ ℕ) → X) (ℓ : ℕ) :
    ∑ j ∈ S, ∑ μ ∈ Finset.finsuppAntidiag S ℓ,
        (weightPow y (μ + Finsupp.single j 1) / (factorial μ : ℝ)) • c (μ + Finsupp.single j 1) =
      ((ℓ + 1 : ℕ) : ℝ) •
        ∑ ν ∈ Finset.finsuppAntidiag S (ℓ + 1), (weightPow y ν / (factorial ν : ℝ)) • c ν := by
  have hfiber :
      ∑ ν ∈ Finset.finsuppAntidiag S (ℓ + 1), ∑ j ∈ S,
        (if 0 < ν j then (weightPow y ν / (factorial (ν - Finsupp.single j 1) : ℝ)) • c ν
          else 0) =
      ∑ j ∈ S, ∑ μ ∈ Finset.finsuppAntidiag S ℓ,
        (weightPow y (μ + Finsupp.single j 1) / (factorial μ : ℝ)) •
          c (μ + Finsupp.single j 1) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter]
    have hle_of_pos : ∀ {ν : ℕ →₀ ℕ}, 0 < ν j → Finsupp.single j (1 : ℕ) ≤ ν := fun hpos i ↦ by
      by_cases hi : i = j
      · subst hi; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hi]; exact Nat.zero_le _
    refine Finset.sum_nbij' (fun ν ↦ ν - Finsupp.single j 1) (fun μ ↦ μ + Finsupp.single j 1)
      (fun ν hν ↦ ?_) (fun μ hμ ↦ ?_)
      (fun ν hν ↦ tsub_add_cancel_of_le (hle_of_pos (Finset.mem_filter.mp hν).2))
      (fun μ _ ↦ by ext i; simp)
      (fun ν hν ↦ by rw [tsub_add_cancel_of_le (hle_of_pos (Finset.mem_filter.mp hν).2)])
    · simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hν
      rw [Finset.mem_finsuppAntidiag]
      have hsupp : (ν - Finsupp.single j (1 : ℕ)).support ⊆ S := Finsupp.support_tsub.trans hν.1.2
      have hord : order (ν - Finsupp.single j 1) = ℓ := by
        rw [order_sub (hle_of_pos hν.2), (order_eq_sum_of_support_subset hν.1.2).trans hν.1.1,
          order_single]; omega
      exact ⟨(order_eq_sum_of_support_subset hsupp).symm.trans hord, hsupp⟩
    · rw [Finset.mem_finsuppAntidiag] at hμ
      simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag]
      have hsupp : (μ + Finsupp.single j (1 : ℕ)).support ⊆ S := fun i hi ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hi) with h1 | h2
        · exact hμ.2 h1
        · rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
      have hord : order (μ + Finsupp.single j 1) = ℓ + 1 := by
        rw [order_add, order_eq_sum_of_support_subset hμ.2, hμ.1, order_single]
      exact ⟨⟨(order_eq_sum_of_support_subset hsupp).symm.trans hord, hsupp⟩, by simp⟩
  rw [← hfiber, Finset.smul_sum]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
  rw [Finset.mem_finsuppAntidiag] at hν
  have hfac_rel : ∀ j ∈ S,
      (if 0 < ν j then (weightPow y ν / (factorial (ν - Finsupp.single j 1) : ℝ)) • c ν else 0) =
        ((ν j : ℝ) * (weightPow y ν / (factorial ν : ℝ))) • c ν := fun j hj ↦ by
    by_cases hpos : 0 < ν j
    · rw [ite_eq_left hpos]; congr 1
      have hsub_fac : factorial ν = ν j * factorial (ν - Finsupp.single j (1 : ℕ)) := by
        rw [factorial_eq_prod_of_support_subset hν.2,
          factorial_eq_prod_of_support_subset (Finsupp.support_tsub.trans hν.2),
          ← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ _ hj, ← mul_assoc]
        have hrest : ∏ i ∈ S.erase j, (ν i).factorial =
            ∏ i ∈ S.erase j, ((ν - Finsupp.single j (1 : ℕ)) i).factorial :=
          Finset.prod_congr rfl fun i hi ↦ by
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi),
              Nat.sub_zero]
        rw [hrest]; congr 1; rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        exact (Nat.mul_factorial_pred hpos.ne').symm
      rw [hsub_fac, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr (factorial_ne_zero _), Nat.cast_ne_zero.mpr hpos.ne']
    · simp [show ν j = 0 by omega]
  rw [Finset.sum_congr rfl hfac_rel, ← Finset.sum_smul, ← Finset.sum_mul,
    show (∑ j ∈ S, (ν j : ℝ)) = ((ℓ + 1 : ℕ) : ℝ) by exact_mod_cast hν.1, smul_smul]

private lemma iteratedDerivWithin_comp_tailRay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : (ℕ → ℝ) → X} (hg : HasSmoothParamSections g) {s M : ℕ} (hsM : s ≤ M)
    {y : ℕ → ℝ} (hy : y ∈ paramCube) (ℓ : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin ℓ (fun u : ℝ ↦ g (tailRay s M y u)) (Set.Icc (0 : ℝ) 1) t =
        (ℓ.factorial : ℝ) •
          ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ,
            (weightPow y ν / (factorial ν : ℝ)) • paramPartialDeriv ν g (tailRay s M y t) := by
  induction ℓ generalizing g with
  | zero => intro t _; simp [Finset.finsuppAntidiag_zero]
  | succ ℓ ih =>
    intro t ht
    rw [iteratedDerivWithin_succ',
      iteratedDerivWithin_congr (fun u hu ↦ derivWithin_comp_tailRay hg hsM hy hu) ht,
      show (fun u : ℝ ↦ ∑ j ∈ Finset.Ico s M, y j • paramCoordDeriv j g (tailRay s M y u)) =
        ∑ j ∈ Finset.Ico s M, fun u : ℝ ↦ y j • paramCoordDeriv j g (tailRay s M y u) from
        funext fun _ ↦ by simp,
      iteratedDerivWithin_sum (f := fun j u ↦ y j • paramCoordDeriv j g (tailRay s M y u))
        ht (uniqueDiffOn_Icc (by norm_num)) fun j _ ↦
          ((contDiffOn_const.smul (contDiffOn_comp_tailRay (hg.coordDeriv j) hsM hy)) t ht).of_le
            (by simp)]
    have hstep_j : ∀ j ∈ Finset.Ico s M,
        iteratedDerivWithin ℓ (fun u : ℝ ↦ y j • paramCoordDeriv j g (tailRay s M y u))
          (Set.Icc (0 : ℝ) 1) t =
        (ℓ.factorial : ℝ) •
          ∑ μ ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ,
            (weightPow y (μ + Finsupp.single j 1) / (factorial μ : ℝ)) •
              paramPartialDeriv (μ + Finsupp.single j 1) g (tailRay s M y t) := fun j _ ↦ by
      change iteratedDerivWithin ℓ (y j • fun u : ℝ ↦ paramCoordDeriv j g (tailRay s M y u))
        (Set.Icc (0 : ℝ) 1) t = _
      rw [iteratedDerivWithin_const_smul ht (uniqueDiffOn_Icc (by norm_num)) (y j)
        (((contDiffOn_comp_tailRay (hg.coordDeriv j) hsM hy) t ht).of_le (by simp)),
        ih (hg.coordDeriv j) t ht, smul_comm, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun μ _ ↦ ?_)
      rw [smul_smul, weightPow_add, weightPow_single, pow_one,
        paramPartialDeriv_add_single_one hg μ j (tailRay_mem_paramCube hy ht),
        paramPartialDeriv_def,
        paramPartialDerivAux_coordDeriv hg _ μ j (tailRay_mem_paramCube hy ht)]
      congr 1; ring
    rw [Finset.sum_congr rfl hstep_j, ← Finset.smul_sum,
      sum_finsuppAntidiag_succ_eq (Finset.Ico s M) y
        (fun ν ↦ paramPartialDeriv ν g (tailRay s M y t)) ℓ, smul_smul]
    congr 1; rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]

/-- **Finite-dimensional multivariate tail Taylor expansion**:
for a scalar function `F : (ℕ → ℝ) → ℝ` with smooth finite-coordinate sections, `s ≤ M`,
order `k : ℕ`, and `y ∈ paramCube`, `F (truncateParam M y) - F (truncateParam s y)` equals the
degree-`k` tail Taylor polynomial about `truncateParam s y` plus the exact `(k+1)`-st order
integral remainder. -/
theorem tail_taylor_expansion {F : (ℕ → ℝ) → ℝ} (hF : HasSmoothParamSections F)
    {s M : ℕ} (hsM : s ≤ M) (k : ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    F (truncateParam M y) - F (truncateParam s y) =
      (∑ ℓ ∈ Finset.Icc 1 k,
        ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ,
          (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (truncateParam s y)) +
      (k + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
        ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) (k + 1),
          (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (tailRay s M y t) := by
  let h : ℝ → ℝ := fun t ↦ F (tailRay s M y t)
  have htaylor := taylor_integral_remainder (f := h) (x := 1) (x₀ := 0) (n := k) (by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (contDiffOn_comp_tailRay hF hsM hy).of_le (by simp))
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htaylor
  have hpoly : taylorWithinEval h k (Set.Icc (0 : ℝ) 1) 0 1 =
      F (truncateParam s y) +
        ∑ ℓ ∈ Finset.Icc 1 k, ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ,
          (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (truncateParam s y) := by
    rw [taylor_within_apply, Finset.sum_range_succ',
      show (((0 : ℕ).factorial : ℝ)⁻¹ * (1 - 0) ^ 0) •
        iteratedDerivWithin 0 h (Set.Icc (0 : ℝ) 1) 0 = F (truncateParam s y) by
        simp [h, tailRay_zero], add_comm]
    refine congrArg (F (truncateParam s y) + ·) <| Finset.sum_nbij' (fun j ↦ j + 1) (fun ℓ ↦ ℓ - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega))
      (fun _ _ ↦ by omega) (fun ℓ hℓ ↦ by have := Finset.mem_Icc.mp hℓ; omega) fun j _ ↦ ?_
    have hderiv := iteratedDerivWithin_comp_tailRay hF hsM hy (j + 1) 0 (by norm_num)
    simp only [smul_eq_mul, sub_zero, one_pow, mul_one, tailRay_zero] at hderiv ⊢
    rw [hderiv, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
      one_mul]
  have hrem :
      ∫ t in (0 : ℝ)..1, ((1 - t) ^ k / (k.factorial : ℝ)) •
          iteratedDerivWithin (k + 1) h (Set.Icc (0 : ℝ) 1) t =
      (k + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
          ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) (k + 1),
            (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (tailRay s M y t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hderiv := iteratedDerivWithin_comp_tailRay hF hsM hy (k + 1) t ht
    simp only [smul_eq_mul] at hderiv ⊢
    rw [hderiv, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  rw [show h 1 = F (truncateParam M y) by simp [h, tailRay_one hsM], hpoly, hrem] at htaylor
  linarith

end TailTaylor

/-! ### Abstract dimension truncation theorem -/

section DimensionTruncation

/-- Taylor truncation order `k = ⌈1 / (1 - p)⌉` for `0 < p < 1`. -/
@[expose]
noncomputable def dimTruncOrder (p : ℝ) : ℕ := Nat.ceil (1 / (1 - p))

lemma dimTruncOrder_def (p : ℝ) : dimTruncOrder p = Nat.ceil (1 / (1 - p)) := rfl

lemma two_le_dimTruncOrder {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 2 ≤ dimTruncOrder p := by
  have hgt : (1 : ℝ) < 1 / (1 - p) := by rw [one_lt_div (sub_pos.mpr hp1)]; linarith
  exact Nat.lt_ceil.mpr (by exact_mod_cast hgt)

lemma dimTruncOrder_exponent_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ((dimTruncOrder p + 1 : ℕ) : ℝ) * (-1 / p + 1) ≤ -2 / p + 1 := by
  have hk : 1 / (1 - p) ≤ (dimTruncOrder p : ℝ) := Nat.le_ceil _
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hk1 : (2 - p) / (1 - p) ≤ (dimTruncOrder p : ℝ) + 1 := by
    have : (2 - p) / (1 - p) = 1 / (1 - p) + 1 := by field_simp [h1p.ne']; ring
    linarith
  have hmul : (2 - p) / p ≤ ((dimTruncOrder p : ℝ) + 1) * ((1 - p) / p) := by
    calc (2 - p) / p = ((2 - p) / (1 - p)) * ((1 - p) / p) := by field_simp [h1p.ne', hp0.ne']
      _ ≤ ((dimTruncOrder p : ℝ) + 1) * ((1 - p) / p) :=
          mul_le_mul_of_nonneg_right hk1 (div_nonneg h1p.le hp0.le)
  have heq1 : ((dimTruncOrder p + 1 : ℕ) : ℝ) * (-1 / p + 1) =
      -(((dimTruncOrder p : ℝ) + 1) * ((1 - p) / p)) := by push_cast; field_simp [hp0.ne']; ring
  have heq2 : -2 / p + 1 = -((2 - p) / p) := by field_simp [hp0.ne']; ring
  rw [heq1, heq2]; linarith

/-- Explicit constant `C_I` bounding the centered Taylor-polynomial contribution `I_s`. -/
@[expose]
noncomputable def dimTruncConstI (s_y C_g ρ_g p : ℝ) (β : ℕ → ℝ) : ℝ :=
  let k := dimTruncOrder p
  let M_I := if h : (Finset.Icc 2 k).Nonempty then
    (Finset.Icc 2 k).sup' h fun ℓ ↦ (ℓ.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ ℓ else 0
  max C_g 0 * M_I * (Real.exp (Real.exp (β 0) * (∑' j : ℕ, β j ^ p) ^ (2 / p)) - 1)

/-- Explicit constant `C_{II}` bounding the Taylor-remainder contribution `II_s`. -/
@[expose]
noncomputable def dimTruncConstII (s_y C_g ρ_g p : ℝ) (β : ℕ → ℝ) : ℝ :=
  let k := dimTruncOrder p
  max C_g 0 * (((k + 1).factorial : ℝ) ^ (s_y - 1)) * (max ρ_g 0 / 2) ^ (k + 1) *
    ((∑' j : ℕ, β j ^ p) ^ (1 / p)) ^ (k + 1)

/-- Explicit positive dimension truncation constant `C_DT = C_I + C_{II} + 1` depending only on
`s_y, C_g, ρ_g, p, β` and independent of the truncation dimension `s`. -/
@[expose]
noncomputable def dimTruncConst (s_y C_g ρ_g p : ℝ) (β : ℕ → ℝ) : ℝ :=
  dimTruncConstI s_y C_g ρ_g p β + dimTruncConstII s_y C_g ρ_g p β + 1

lemma dimTruncConst_def (s_y C_g ρ_g p : ℝ) (β : ℕ → ℝ) :
    dimTruncConst s_y C_g ρ_g p β =
      dimTruncConstI s_y C_g ρ_g p β + dimTruncConstII s_y C_g ρ_g p β + 1 := rfl

lemma dimTruncConstI_nonneg (s_y C_g ρ_g p : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j) :
    0 ≤ dimTruncConstI s_y C_g ρ_g p β := by
  dsimp only [dimTruncConstI]
  have hM : 0 ≤ if h : (Finset.Icc 2 (dimTruncOrder p)).Nonempty then
      (Finset.Icc 2 (dimTruncOrder p)).sup' h fun ℓ ↦
        (ℓ.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ ℓ else 0 := by
    split_ifs with h
    · obtain ⟨ℓ, hℓ⟩ := h
      exact le_trans (by positivity) (Finset.le_sup' (f := fun ℓ ↦
        (ℓ.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ ℓ) hℓ)
    · exact le_rfl
  have hS : 0 ≤ ∑' j : ℕ, β j ^ p := tsum_nonneg fun j ↦ Real.rpow_nonneg (hβ j) p
  have hexp : 0 ≤ Real.exp (Real.exp (β 0) * (∑' j : ℕ, β j ^ p) ^ (2 / p)) - 1 := by
    have : 0 ≤ Real.exp (β 0) * (∑' j : ℕ, β j ^ p) ^ (2 / p) := by positivity
    linarith [Real.add_one_le_exp (Real.exp (β 0) * (∑' j : ℕ, β j ^ p) ^ (2 / p))]
  exact mul_nonneg (mul_nonneg (le_max_right _ _) hM) hexp

lemma dimTruncConstII_nonneg (s_y C_g ρ_g p : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j) :
    0 ≤ dimTruncConstII s_y C_g ρ_g p β := by
  dsimp only [dimTruncConstII]
  have hS : 0 ≤ ∑' j : ℕ, β j ^ p := tsum_nonneg fun j ↦ Real.rpow_nonneg (hβ j) p
  positivity

/-- The explicit dimension truncation constant is strictly positive. -/
theorem dimTruncConst_pos (s_y C_g ρ_g p : ℝ) {β : ℕ → ℝ} (hβ : ∀ j, 0 ≤ β j) :
    0 < dimTruncConst s_y C_g ρ_g p β := by
  rw [dimTruncConst_def]
  linarith [dimTruncConstI_nonneg s_y C_g ρ_g p hβ, dimTruncConstII_nonneg s_y C_g ρ_g p hβ]

private lemma abs_weightPow_le_half_pow {y : ℕ → ℝ} (hy : y ∈ paramCube) (ν : ℕ →₀ ℕ) :
    |weightPow y ν| ≤ (1 / 2 : ℝ) ^ order ν := by
  rw [weightPow_def, order_def, Finsupp.prod, Finsupp.sum, Finset.abs_prod]
  calc ∏ j ∈ ν.support, |y j ^ ν j|
      = ∏ j ∈ ν.support, |y j| ^ ν j := Finset.prod_congr rfl fun _ _ ↦ abs_pow _ _
    _ ≤ ∏ j ∈ ν.support, (1 / 2 : ℝ) ^ ν j :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (abs_nonneg _) _)
          fun j _ ↦ pow_le_pow_left₀ (abs_nonneg _) (abs_le_half_of_mem_paramCube hy j) _
    _ = (1 / 2 : ℝ) ^ (∑ j ∈ ν.support, ν j) := Finset.prod_pow_eq_pow_sum _ _ _

private lemma integral_one_sub_pow_zero_one (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = (k + 1 : ℝ)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ -((1 - u) ^ (k + 1) / (k + 1 : ℝ))) ((1 - t) ^ k) t := fun t _ ↦ by
    have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    convert ((hsub.pow (k + 1)).div_const (k + 1 : ℝ)).neg using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_const.sub continuous_id).pow k).intervalIntegrable 0 1)]
  simp [one_div]

private lemma sum_Ico_rpow_le_stechkin {p q : ℝ} (hp0 : 0 < p) (hpq : p < q) {β : ℕ → ℝ}
    (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j) (hsumm : Summable fun j ↦ β j ^ p)
    {s M : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M) :
    ∑ j ∈ Finset.Ico s M, β j ^ q ≤
      (∑' j : ℕ, β j ^ p) ^ (q / p) * (s : ℝ) ^ (-q / p + 1) := by
  have hq_summ : Summable fun j : ℕ ↦ β (s + j) ^ q := by
    simpa [add_comm] using
      (summable_nat_add_iff s).mpr (summable_rpow_of_antitone hp0 hpq hanti hβ0 hsumm)
  rw [show ∑ j ∈ Finset.Ico s M, β j ^ q = ∑ j ∈ Finset.range (M - s), β (s + j) ^ q from
    Finset.sum_nbij' (fun j ↦ j - s) (fun j ↦ s + j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
      (fun j hj ↦ Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j hj ↦ by have := Finset.mem_Ico.mp hj; omega) (fun _ _ ↦ by omega)
      (fun j hj ↦ by have := Finset.mem_Ico.mp hj; congr 2; omega)]
  calc ∑ j ∈ Finset.range (M - s), β (s + j) ^ q
      ≤ ∑' j : ℕ, β (s + j) ^ q := hq_summ.sum_le_tsum _ fun _ _ ↦ Real.rpow_nonneg (hβ0 _) q
    _ ≤ (∑' j : ℕ, β j ^ p) ^ (q / p) * (s : ℝ) ^ (-(q / p) + 1) :=
        stechkin_inequality hp0 hpq hanti hβ0 hsumm hs
    _ = (∑' j : ℕ, β j ^ p) ^ (q / p) * (s : ℝ) ^ (-q / p + 1) := by rw [neg_div]

private lemma paramPartialDeriv_abs_le_max {s_y C_g ρ_g : ℝ} {β : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (hβ0 : ∀ j, 0 ≤ β j) (hF : IsParametricGevrey s_y C_g ρ_g β F)
    (ν : ℕ →₀ ℕ) {y : ℕ → ℝ} (hy : y ∈ paramCube) :
    |paramPartialDeriv ν F y| ≤
      max C_g 0 * (max ρ_g 0) ^ order ν * ((order ν).factorial : ℝ) ^ s_y * weightPow β ν := by
  have hC0 : 0 ≤ C_g := hF.nonneg_C
  rw [max_eq_left hC0]
  by_cases hρ0 : 0 ≤ ρ_g
  · rw [max_eq_left hρ0]; simpa [Real.norm_eq_abs] using hF.norm_paramPartialDeriv_le ν hy
  · have hbound : |paramPartialDeriv ν F y| ≤
        C_g * ρ_g ^ order ν * ((order ν).factorial : ℝ) ^ s_y * weightPow β ν := by
      simpa [Real.norm_eq_abs] using hF.norm_paramPartialDeriv_le ν hy
    rw [max_eq_right (le_of_not_ge hρ0)]
    by_cases hord0 : order ν = 0
    · rw [hord0] at hbound ⊢; simpa using hbound
    · refine hbound.trans ?_
      by_cases hCzero : C_g = 0
      · simp [hCzero]
      · by_cases hw0 : weightPow β ν = 0
        · simp [hw0]
        · have hne_ν : ν ≠ 0 := fun h0 ↦ hord0 (by rw [h0, order_zero])
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne_ν
          have hβj_pos : 0 < β j := by
            by_contra hle; apply hw0
            rw [weightPow_def, Finsupp.prod]
            refine Finset.prod_eq_zero hj ?_
            rw [le_antisymm (not_lt.mp hle) (hβ0 j), zero_pow (Finsupp.mem_support_iff.mp hj)]
          have h1 := hF.norm_paramPartialDeriv_le (Finsupp.single j 1) hy
          simp only [Real.norm_eq_abs, order_single, pow_one, Nat.factorial_one, Nat.cast_one,
            Real.one_rpow, mul_one, weightPow_single] at h1
          have hneg : C_g * ρ_g * β j < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (lt_of_le_of_ne hC0 (Ne.symm hCzero))
              (lt_of_not_ge hρ0)) hβj_pos
          linarith [abs_nonneg (paramPartialDeriv (Finsupp.single j 1) F y)]

private lemma integrable_weightPow_mul_partialDeriv {s_y C_g ρ_g : ℝ} {β : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (hβ0 : ∀ j, 0 ≤ β j) (hF : IsParametricGevrey s_y C_g ρ_g β F) (s : ℕ) (ν : ℕ →₀ ℕ) :
    Integrable (fun y ↦ (weightPow y ν / (factorial ν : ℝ)) *
      paramPartialDeriv ν F (truncateParam s y)) paramMeasure := by
  have hw : Continuous fun y : ℕ → ℝ ↦ weightPow y ν / (factorial ν : ℝ) := by
    have heq : (fun y : ℕ → ℝ ↦ weightPow y ν / (factorial ν : ℝ)) =
        fun y ↦ (∏ j ∈ ν.support, (y j) ^ (ν j)) / (factorial ν : ℝ) :=
      funext fun y ↦ by rw [weightPow_def, Finsupp.prod]
    rw [heq]; fun_prop
  refine Integrable.of_bound (by
      rw [← Measure.restrict_eq_self_of_ae_mem ae_mem_paramCube]
      exact (hw.continuousOn.mul ((hF.continuousOn_paramPartialDeriv ν).comp
        (continuous_truncateParam s).continuousOn fun _ hy ↦ truncateParam_mem_paramCube s hy))
        |>.aestronglyMeasurable_of_isCompact isCompact_paramCube measurableSet_paramCube)
    (((1 / 2 : ℝ) ^ order ν / (factorial ν : ℝ)) *
      (max C_g 0 * (max ρ_g 0) ^ order ν * ((order ν).factorial : ℝ) ^ s_y * weightPow β ν)) ?_
  filter_upwards [ae_mem_paramCube] with y hy
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ factorial ν)]
  exact mul_le_mul (div_le_div_of_nonneg_right (abs_weightPow_le_half_pow hy ν) (by positivity))
    (paramPartialDeriv_abs_le_max hβ0 hF ν (truncateParam_mem_paramCube s hy))
    (abs_nonneg _) (by positivity)

private lemma scalar_dim_trunc_partI_bound {s_y C_g ρ_g p : ℝ} {β : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j)
    (hsumm : Summable fun j ↦ β j ^ p) (hF : IsParametricGevrey s_y C_g ρ_g β F)
    {s M : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M) :
    |∫ y, (∑ ℓ ∈ Finset.Icc 1 (dimTruncOrder p),
      ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ,
        (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (truncateParam s y))
      ∂paramMeasure| ≤ dimTruncConstI s_y C_g ρ_g p β * (s : ℝ) ^ (-2 / p + 1) := by
  set k := dimTruncOrder p
  have hk2 : 2 ≤ k := two_le_dimTruncOrder hp0 hp1
  let term : (ℕ →₀ ℕ) → (ℕ → ℝ) → ℝ := fun ν y ↦
    (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (truncateParam s y)
  let filt (ℓ : ℕ) :=
    (Finset.finsuppAntidiag (Finset.Ico s M) ℓ).filter (fun ν ↦ ∀ j ∈ Finset.Ico s M, ν j ≠ 1)
  change |∫ y, (∑ ℓ ∈ Finset.Icc 1 k, ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ, term ν y)
    ∂paramMeasure| ≤ _
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun ν _ ↦
    integrable_weightPow_mul_partialDeriv hβ0 hF s ν,
    Finset.sum_congr rfl fun _ _ ↦ integral_finsetSum _ fun ν _ ↦
      integrable_weightPow_mul_partialDeriv hβ0 hF s ν]
  have hvanish : ∀ (ℓ : ℕ) (ν : ℕ →₀ ℕ), ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ →
      (∃ j ∈ Finset.Ico s M, ν j = 1) → ∫ y, term ν y ∂paramMeasure = 0 := by
    intro ℓ ν hν ⟨j₀, hj₀, hνj₀⟩
    have hpull : term ν = fun y ↦ (factorial ν : ℝ)⁻¹ *
        (weightPow y ν * paramPartialDeriv ν F (truncateParam s y)) :=
      funext fun _ ↦ by dsimp only [term]; ring
    have h0 := integral_weightPow_mul_truncate_eq_zero (Finset.mem_finsuppAntidiag.mp hν).2
      j₀ hj₀ hνj₀ (hF.continuousOn_paramPartialDeriv ν)
    rw [hpull, integral_const_mul, h0, mul_zero]
  have hℓ1_zero : ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) 1,
      ∫ y, term ν y ∂paramMeasure = 0 := Finset.sum_eq_zero fun ν hν ↦ hvanish 1 ν hν <| by
    rw [Finset.mem_finsuppAntidiag] at hν
    have hne : ν ≠ 0 := fun h0 ↦ by rw [h0] at hν; simp at hν
    obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
    have := apply_le_order ν j
    have hord : order ν = 1 := (order_eq_sum_of_support_subset hν.2).trans hν.1
    have hpos : 0 < ν j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
    exact ⟨j, hν.2 hj, by omega⟩
  rw [show Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), hℓ1_zero, zero_add]
  have hfilt : ∀ ℓ ∈ Finset.Icc 2 k,
      ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ, ∫ y, term ν y ∂paramMeasure =
      ∑ ν ∈ filt ℓ, ∫ y, term ν y ∂paramMeasure := fun ℓ _ ↦ by
    dsimp only [filt]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    split_ifs with hno1
    · rfl
    · push Not at hno1; exact hvanish ℓ ν hν hno1
  rw [Finset.sum_congr rfl hfilt]
  have hne_Icc : (Finset.Icc 2 k).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩⟩
  set M_I := (Finset.Icc 2 k).sup' hne_Icc fun ℓ ↦ (ℓ.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ ℓ
  have hM_I_nn : 0 ≤ M_I := le_trans (by positivity) (Finset.le_sup' (f := fun ℓ ↦
    (ℓ.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ ℓ) (Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩))
  have hsum_le : |∑ ℓ ∈ Finset.Icc 2 k, ∑ ν ∈ filt ℓ, ∫ y, term ν y ∂paramMeasure| ≤
      max C_g 0 * M_I * ∑ ℓ ∈ Finset.Icc 2 k, ∑ ν ∈ filt ℓ, weightPow β ν / (factorial ν : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ν hν ↦ ?_
    have hν' := Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp hν).1
    have hord : order ν = ℓ := (order_eq_sum_of_support_subset hν'.2).trans hν'.1
    have hae : ∀ᵐ y ∂paramMeasure,
        ‖term ν y‖ ≤ max C_g 0 * M_I * (weightPow β ν / (factorial ν : ℝ)) := by
      filter_upwards [ae_mem_paramCube] with y hy
      rw [Real.norm_eq_abs]; dsimp only [term]
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ factorial ν)]
      have hw := abs_weightPow_le_half_pow hy ν
      have hfb := paramPartialDeriv_abs_le_max hβ0 hF ν (truncateParam_mem_paramCube s hy)
      rw [hord] at hw hfb
      have hMle : (ℓ.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ ℓ ≤ M_I :=
        Finset.le_sup' (f := fun m ↦ (m.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ m) hℓ
      calc |weightPow y ν| / (factorial ν : ℝ) * |paramPartialDeriv ν F (truncateParam s y)|
          ≤ ((1 / 2 : ℝ) ^ ℓ / (factorial ν : ℝ)) *
              (max C_g 0 * (max ρ_g 0) ^ ℓ * (ℓ.factorial : ℝ) ^ s_y * weightPow β ν) :=
            mul_le_mul (div_le_div_of_nonneg_right hw (by positivity)) hfb
              (abs_nonneg _) (by positivity)
        _ = max C_g 0 * ((ℓ.factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ ℓ) *
              (weightPow β ν / (factorial ν : ℝ)) := by rw [div_pow, div_pow, one_pow]; ring
        _ ≤ max C_g 0 * M_I * (weightPow β ν / (factorial ν : ℝ)) := by
            have hwnn : 0 ≤ weightPow β ν / (factorial ν : ℝ) :=
              div_nonneg (weightPow_nonneg hβ0 ν) (by positivity)
            gcongr
    simpa [Real.norm_eq_abs, Measure.real_def] using norm_integral_le_of_norm_le_const hae
  have htail2 : ∑ j ∈ Finset.Ico s M, β j ^ 2 ≤
      (∑' j : ℕ, β j ^ p) ^ (2 / p) * (s : ℝ) ^ (-2 / p + 1) := by
    simpa [Real.rpow_two] using
      sum_Ico_rpow_le_stechkin (q := 2) hp0 (by linarith) hanti hβ0 hsumm hs hsM
  set α : ℝ := (s : ℝ) ^ (-2 / p + 1)
  set T : ℝ := Real.exp (β 0) * (∑' j : ℕ, β j ^ p) ^ (2 / p)
  have hα1 : α ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hs) (by
    have : 1 < 2 / p := by rw [one_lt_div hp0]; linarith
    rw [neg_div]; linarith)
  have hexp_le : Real.exp (Real.exp (β 0) * ∑ j ∈ Finset.Ico s M, β j ^ 2) - 1 ≤
      α * (Real.exp T - 1) :=
    (sub_le_sub_right (Real.exp_le_exp.mpr <| by
      calc Real.exp (β 0) * ∑ j ∈ Finset.Ico s M, β j ^ 2
          ≤ Real.exp (β 0) * ((∑' j : ℕ, β j ^ p) ^ (2 / p) * α) :=
            mul_le_mul_of_nonneg_left htail2 (Real.exp_pos _).le
        _ = α * T := by ring) 1).trans (exp_mul_sub_one_le (by positivity) hα1)
  calc _ ≤ max C_g 0 * M_I * (Real.exp (Real.exp (β 0) * ∑ j ∈ Finset.Ico s M, β j ^ 2) - 1) :=
        hsum_le.trans <| mul_le_mul_of_nonneg_left
          (sum_noOne_weightPow_div_factorial_le k (Finset.Ico s M)
            (fun j _ ↦ hβ0 j) (fun j _ ↦ hanti (Nat.zero_le j)))
          (mul_nonneg (le_max_right _ _) hM_I_nn)
    _ ≤ max C_g 0 * M_I * (α * (Real.exp T - 1)) :=
        mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (le_max_right _ _) hM_I_nn)
    _ = dimTruncConstI s_y C_g ρ_g p β * α := by
        simp only [dimTruncConstI, dite_eq_left hne_Icc, k, M_I, T]; ring

private lemma scalar_dim_trunc_partII_bound {s_y C_g ρ_g p : ℝ} {β : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j)
    (hsumm : Summable fun j ↦ β j ^ p) (hF : IsParametricGevrey s_y C_g ρ_g β F)
    {s M : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M) :
    |∫ y, ((dimTruncOrder p + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ dimTruncOrder p *
      ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) (dimTruncOrder p + 1),
        (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (tailRay s M y t))
      ∂paramMeasure| ≤ dimTruncConstII s_y C_g ρ_g p β * (s : ℝ) ^ (-2 / p + 1) := by
  set k := dimTruncOrder p
  let R (y : ℕ → ℝ) (t : ℝ) : ℝ :=
    ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) (k + 1),
      (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (tailRay s M y t)
  have htail1 : ∑ j ∈ Finset.Ico s M, β j ≤
      (∑' j : ℕ, β j ^ p) ^ (1 / p) * (s : ℝ) ^ (-1 / p + 1) := by
    simpa [Real.rpow_one] using
      sum_Ico_rpow_le_stechkin (q := 1) hp0 hp1 hanti hβ0 hsumm hs hsM
  set B_II : ℝ :=
    max C_g 0 * (((k + 1).factorial : ℝ) ^ s_y) * (max ρ_g 0 / 2) ^ (k + 1) *
      ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) (k + 1), weightPow β ν / (factorial ν : ℝ)
  have hrem_pt : ∀ᵐ y ∂paramMeasure,
      ‖(k + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ k * R y t‖ ≤ B_II := by
    filter_upwards [ae_mem_paramCube] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
    have hbound_t : ∀ᵐ t ∂volume, t ∈ Set.Ioc (0 : ℝ) 1 →
        ‖(1 - t) ^ k * R y t‖ ≤ (1 - t) ^ k * B_II := Eventually.of_forall fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) k)]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (pow_nonneg (sub_nonneg.mpr ht.2) k)
      rw [show B_II = ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) (k + 1),
          max C_g 0 * (((k + 1).factorial : ℝ) ^ s_y) * (max ρ_g 0 / 2) ^ (k + 1) *
            (weightPow β ν / (factorial ν : ℝ)) from Finset.mul_sum _ _ _]
      refine Finset.sum_le_sum fun ν hν ↦ ?_
      have hν' := Finset.mem_finsuppAntidiag.mp hν
      have hord : order ν = k + 1 := (order_eq_sum_of_support_subset hν'.2).trans hν'.1
      rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ factorial ν)]
      have hw := abs_weightPow_le_half_pow hy ν
      have hfb := paramPartialDeriv_abs_le_max hβ0 hF ν
        (tailRay_mem_paramCube (s := s) (M := M) hy ⟨ht.1.le, ht.2⟩)
      rw [hord] at hw hfb
      calc |weightPow y ν| / (factorial ν : ℝ) * |paramPartialDeriv ν F (tailRay s M y t)|
          ≤ ((1 / 2 : ℝ) ^ (k + 1) / (factorial ν : ℝ)) *
              (max C_g 0 * (max ρ_g 0) ^ (k + 1) * ((k + 1).factorial : ℝ) ^ s_y * weightPow β ν) :=
            mul_le_mul (div_le_div_of_nonneg_right hw (by positivity)) hfb
              (abs_nonneg _) (by positivity)
        _ = max C_g 0 * (((k + 1).factorial : ℝ) ^ s_y) * (max ρ_g 0 / 2) ^ (k + 1) *
              (weightPow β ν / (factorial ν : ℝ)) := by rw [div_pow, div_pow, one_pow]; ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
      (by norm_num) hbound_t
      ((((continuous_const.sub continuous_id).pow k).mul continuous_const).intervalIntegrable 0 1)
    rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const,
      integral_one_sub_pow_zero_one] at hint_le
    calc (k + 1 : ℝ) * _ ≤ (k + 1 : ℝ) * ((k + 1 : ℝ)⁻¹ * B_II) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = B_II := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  have hB_le : B_II ≤ dimTruncConstII s_y C_g ρ_g p β * (s : ℝ) ^ (-2 / p + 1) := by
    dsimp only [B_II, dimTruncConstII]; rw [sum_weightPow_div_factorial_finsuppAntidiag]
    have hrpow_div : (((k + 1).factorial : ℝ) ^ s_y) / ((k + 1).factorial : ℝ) =
        ((k + 1).factorial : ℝ) ^ (s_y - 1) := by
      rw [Real.rpow_sub (Nat.cast_pos.mpr (Nat.factorial_pos _)), Real.rpow_one]
    have hpow_le : (∑ j ∈ Finset.Ico s M, β j) ^ (k + 1) ≤
        ((∑' j : ℕ, β j ^ p) ^ (1 / p)) ^ (k + 1) * (s : ℝ) ^ (-2 / p + 1) := by
      have hS_nn : 0 ≤ (∑' j : ℕ, β j ^ p) ^ (1 / p) :=
        Real.rpow_nonneg (tsum_nonneg fun j ↦ Real.rpow_nonneg (hβ0 j) p) _
      calc (∑ j ∈ Finset.Ico s M, β j) ^ (k + 1)
          ≤ ((∑' j : ℕ, β j ^ p) ^ (1 / p) * (s : ℝ) ^ (-1 / p + 1)) ^ (k + 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hβ0 j) htail1 (k + 1)
        _ = ((∑' j : ℕ, β j ^ p) ^ (1 / p)) ^ (k + 1) *
              (s : ℝ) ^ (((k + 1 : ℕ) : ℝ) * (-1 / p + 1)) := by
            rw [mul_pow, ← Real.rpow_natCast ((s : ℝ) ^ (-1 / p + 1)) (k + 1),
              ← Real.rpow_mul (Nat.cast_nonneg s), mul_comm (-1 / p + 1)]
        _ ≤ ((∑' j : ℕ, β j ^ p) ^ (1 / p)) ^ (k + 1) * (s : ℝ) ^ (-2 / p + 1) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs)
                (dimTruncOrder_exponent_le hp0 hp1)) (pow_nonneg hS_nn _)
    calc max C_g 0 * ((k + 1).factorial : ℝ) ^ s_y * (max ρ_g 0 / 2) ^ (k + 1) *
            ((∑ j ∈ Finset.Ico s M, β j) ^ (k + 1) / ((k + 1).factorial : ℝ))
        = max C_g 0 * (((k + 1).factorial : ℝ) ^ s_y / ((k + 1).factorial : ℝ)) *
            (max ρ_g 0 / 2) ^ (k + 1) * (∑ j ∈ Finset.Ico s M, β j) ^ (k + 1) := by ring
      _ = max C_g 0 * ((k + 1).factorial : ℝ) ^ (s_y - 1) * (max ρ_g 0 / 2) ^ (k + 1) *
            (∑ j ∈ Finset.Ico s M, β j) ^ (k + 1) := by rw [hrpow_div]
      _ ≤ max C_g 0 * ((k + 1).factorial : ℝ) ^ (s_y - 1) * (max ρ_g 0 / 2) ^ (k + 1) *
            (((∑' j : ℕ, β j ^ p) ^ (1 / p)) ^ (k + 1) * (s : ℝ) ^ (-2 / p + 1)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  have hB_int :
      |∫ y, ((k + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ k * R y t) ∂paramMeasure| ≤ B_II := by
    simpa [Real.norm_eq_abs, Measure.real_def] using norm_integral_le_of_norm_le_const hrem_pt
  exact hB_int.trans hB_le

private lemma scalar_finite_dim_trunc_bound {s_y C_g ρ_g p : ℝ} {β : ℕ → ℝ} {F : (ℕ → ℝ) → ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j)
    (hsumm : Summable fun j ↦ β j ^ p) (hF : IsParametricGevrey s_y C_g ρ_g β F)
    {s M : ℕ} (hs : 1 ≤ s) (hsM : s ≤ M) :
    |∫ y, (F (truncateParam M y) - F (truncateParam s y)) ∂paramMeasure| ≤
      (dimTruncConstI s_y C_g ρ_g p β + dimTruncConstII s_y C_g ρ_g p β) *
        (s : ℝ) ^ (-2 / p + 1) := by
  set k := dimTruncOrder p
  let polyTerm : (ℕ → ℝ) → ℝ := fun y ↦
    ∑ ℓ ∈ Finset.Icc 1 k, ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) ℓ,
      (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (truncateParam s y)
  let remTerm : (ℕ → ℝ) → ℝ := fun y ↦
    (k + 1 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ k *
      ∑ ν ∈ Finset.finsuppAntidiag (Finset.Ico s M) (k + 1),
        (weightPow y ν / (factorial ν : ℝ)) * paramPartialDeriv ν F (tailRay s M y t)
  have hpt : ∀ᵐ y ∂paramMeasure,
      F (truncateParam M y) - F (truncateParam s y) = polyTerm y + remTerm y := by
    filter_upwards [ae_mem_paramCube] with y hy using
      tail_taylor_expansion hF.hasSmoothParamSections hsM k hy
  have hpoly_int : Integrable polyTerm paramMeasure :=
    integrable_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun ν _ ↦
      integrable_weightPow_mul_partialDeriv hβ0 hF s ν
  have hrem_int : Integrable remTerm paramMeasure :=
    (((hF.integrable_truncateParam M).sub (hF.integrable_truncateParam s)).sub hpoly_int).congr
      (by filter_upwards [hpt] with y hy; simp only [Pi.sub_apply]; linarith)
  rw [integral_congr_ae hpt, integral_add hpoly_int hrem_int]
  calc |(∫ y, polyTerm y ∂paramMeasure) + ∫ y, remTerm y ∂paramMeasure|
      ≤ |∫ y, polyTerm y ∂paramMeasure| + |∫ y, remTerm y ∂paramMeasure| := abs_add_le _ _
    _ ≤ dimTruncConstI s_y C_g ρ_g p β * (s : ℝ) ^ (-2 / p + 1) +
          dimTruncConstII s_y C_g ρ_g p β * (s : ℝ) ^ (-2 / p + 1) :=
        add_le_add (scalar_dim_trunc_partI_bound hp0 hp1 hanti hβ0 hsumm hF hs hsM)
          (scalar_dim_trunc_partII_bound hp0 hp1 hanti hβ0 hsumm hF hs hsM)
    _ = _ := by ring

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Abstract dimension truncation theorem (dual form)**: for a parametric `(s_y, β)`-Gevrey map
`g : (ℕ → ℝ) → X` with `0 < p < 1`, nonnegative non-increasing `β ∈ ℓ^p(ℕ)`, any continuous linear
functional `G : StrongDual ℝ X`, and any truncation dimension `s ≥ 1`, the weak truncation error
satisfies `|∫ y, G (g y - g (truncateParam s y)) ∂paramMeasure| ≤ C_DT * ‖G‖ * s^(-2/p + 1)`
with `C_DT = dimTruncConst s_y C_g ρ_g p β > 0`. -/
theorem abstract_dimension_truncation_dual {s_y C_g ρ_g p : ℝ} {β : ℕ → ℝ} {g : (ℕ → ℝ) → X}
    (hp0 : 0 < p) (hp1 : p < 1) (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j)
    (hsumm : Summable fun j ↦ β j ^ p) (hg : IsParametricGevrey s_y C_g ρ_g β g)
    (G : StrongDual ℝ X) {s : ℕ} (hs : 1 ≤ s) :
    |∫ y, G (g y - g (truncateParam s y)) ∂paramMeasure| ≤
      dimTruncConst s_y C_g ρ_g p β * ‖G‖ * (s : ℝ) ^ (-2 / p + 1) := by
  let F : (ℕ → ℝ) → ℝ := G ∘ g
  have hF : IsParametricGevrey s_y (‖G‖ * C_g) ρ_g β F := hg.comp_continuousLinearMap G
  have hconst_scale :
      dimTruncConstI s_y (‖G‖ * C_g) ρ_g p β + dimTruncConstII s_y (‖G‖ * C_g) ρ_g p β ≤
        dimTruncConst s_y C_g ρ_g p β * ‖G‖ := by
    have hmax : max (‖G‖ * C_g) 0 = ‖G‖ * max C_g 0 := by
      rw [max_eq_left (mul_nonneg (norm_nonneg G) hg.nonneg_C), max_eq_left hg.nonneg_C]
    have hI : dimTruncConstI s_y (‖G‖ * C_g) ρ_g p β =
        ‖G‖ * dimTruncConstI s_y C_g ρ_g p β := by simp only [dimTruncConstI, hmax]; ring
    have hII : dimTruncConstII s_y (‖G‖ * C_g) ρ_g p β =
        ‖G‖ * dimTruncConstII s_y C_g ρ_g p β := by simp only [dimTruncConstII, hmax]; ring
    rw [hI, hII, dimTruncConst_def]; nlinarith [norm_nonneg G]
  have htend_int :
      Tendsto (fun M : ℕ ↦ ∫ y, (F (truncateParam M y) - F (truncateParam s y)) ∂paramMeasure)
        atTop (𝓝 (∫ y, (F y - F (truncateParam s y)) ∂paramMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (‖G‖ * C_g))
      (fun M ↦ ((hF.integrable_truncateParam M).sub
        (hF.integrable_truncateParam s)).aestronglyMeasurable)
      (integrable_const _) (fun M ↦ ?_) ?_
    · filter_upwards [ae_mem_paramCube] with y hy
      calc ‖F (truncateParam M y) - F (truncateParam s y)‖
          ≤ ‖F (truncateParam M y)‖ + ‖F (truncateParam s y)‖ := norm_sub_le _ _
        _ ≤ ‖G‖ * C_g + ‖G‖ * C_g :=
            add_le_add (hF.norm_le (truncateParam_mem_paramCube M hy))
              (hF.norm_le (truncateParam_mem_paramCube s hy))
        _ = 2 * (‖G‖ * C_g) := by ring
    · filter_upwards [ae_mem_paramCube] with y hy using
        (hF.tendsto_truncateParam hy).sub_const (F (truncateParam s y))
  have hev : ∀ᶠ M in atTop,
      |∫ y, (F (truncateParam M y) - F (truncateParam s y)) ∂paramMeasure| ≤
        dimTruncConst s_y C_g ρ_g p β * ‖G‖ * (s : ℝ) ^ (-2 / p + 1) := by
    filter_upwards [eventually_ge_atTop s] with M hM using
      (scalar_finite_dim_trunc_bound hp0 hp1 hanti hβ0 hsumm hF hs hM).trans
        (mul_le_mul_of_nonneg_right hconst_scale (by positivity))
  simpa [F, map_sub] using le_of_tendsto (continuous_abs.continuousAt.tendsto.comp htend_int) hev

/-- **Abstract dimension truncation theorem (Bochner norm form)**: under the hypotheses of
`abstract_dimension_truncation_dual` with `[CompleteSpace X]`,
`‖∫ y, (g y - g (truncateParam s y)) ∂paramMeasure‖ ≤ dimTruncConst s_y C_g ρ_g p β * s^(-2/p + 1)`
with the exact same explicit constant `dimTruncConst s_y C_g ρ_g p β > 0`. -/
theorem abstract_dimension_truncation [CompleteSpace X] {s_y C_g ρ_g p : ℝ} {β : ℕ → ℝ}
    {g : (ℕ → ℝ) → X} (hp0 : 0 < p) (hp1 : p < 1) (hanti : Antitone β) (hβ0 : ∀ j, 0 ≤ β j)
    (hsumm : Summable fun j ↦ β j ^ p) (hg : IsParametricGevrey s_y C_g ρ_g β g)
    {s : ℕ} (hs : 1 ≤ s) :
    ‖∫ y, (g y - g (truncateParam s y)) ∂paramMeasure‖ ≤
      dimTruncConst s_y C_g ρ_g p β * (s : ℝ) ^ (-2 / p + 1) := by
  have hint : Integrable (fun y ↦ g y - g (truncateParam s y)) paramMeasure :=
    hg.integrable.sub (hg.integrable_truncateParam s)
  obtain ⟨G, hGnorm, hGeq⟩ := exists_dual_vector'' ℝ
    (∫ y, (g y - g (truncateParam s y)) ∂paramMeasure)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hGeq
  have habs : ‖∫ y, (g y - g (truncateParam s y)) ∂paramMeasure‖ =
      |∫ y, G (g y - g (truncateParam s y)) ∂paramMeasure| := by
    rw [G.integral_comp_comm hint, hGeq, abs_of_nonneg (norm_nonneg _)]
  have h1 : ‖∫ y, (g y - g (truncateParam s y)) ∂paramMeasure‖ ≤
      dimTruncConst s_y C_g ρ_g p β * ‖G‖ * (s : ℝ) ^ (-2 / p + 1) := by
    rw [habs]; exact abstract_dimension_truncation_dual hp0 hp1 hanti hβ0 hsumm hg G hs
  calc ‖∫ y, (g y - g (truncateParam s y)) ∂paramMeasure‖
      ≤ dimTruncConst s_y C_g ρ_g p β * ‖G‖ * (s : ℝ) ^ (-2 / p + 1) := h1
    _ ≤ dimTruncConst s_y C_g ρ_g p β * 1 * (s : ℝ) ^ (-2 / p + 1) := by
        have hC := (dimTruncConst_pos s_y C_g ρ_g p hβ0).le; gcongr
    _ = dimTruncConst s_y C_g ρ_g p β * (s : ℝ) ^ (-2 / p + 1) := by ring

end DimensionTruncation

/-! ### Non-vacuity witnesses -/

/-- Positive non-vacuity witness: the coordinate projection `y ↦ y 0` is parametrically Gevrey
for `s = 1`, `C = 1`, `ρ = 1`, and `β j = (1 / 2) ^ j`. -/
theorem isParametricGevrey_coord_zero :
    IsParametricGevrey 1 1 1 (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) (fun y : ℕ → ℝ ↦ y 0) := by
  classical
  have hsec : HasSmoothParamSections (fun y : ℕ → ℝ ↦ y 0) := fun m y _ ↦ by
    by_cases hm : 0 < m
    · rw [show (fun z : Fin m → ℝ ↦ paramSection m y z 0) = fun z ↦ z ⟨0, hm⟩ from
        funext fun _ ↦ paramSection_apply_of_lt hm]
      exact (contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) ⟨0, hm⟩).contDiffOn
    · rw [show (fun z : Fin m → ℝ ↦ paramSection m y z 0) = fun _ ↦ y 0 from
        funext fun _ ↦ paramSection_apply_of_ge (Nat.not_lt.mp hm)]
      exact contDiffOn_const
  have hiter_const : ∀ (k : ℕ) (c : ℝ) (t : ℝ), t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) →
      iteratedDerivWithin (k + 1) (fun _ : ℝ ↦ c) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) t = 0 := by
    intro k c t ht
    rw [iteratedDerivWithin_succ',
      iteratedDerivWithin_congr (fun r hr ↦ (hasDerivWithinAt_const r _ c).derivWithin
        (uniqueDiffOn_Icc (by norm_num) r hr)) ht]
    cases k <;> simp
  have haux : ∀ (m : ℕ) (ν : ℕ →₀ ℕ) (y : ℕ → ℝ), y ∈ paramCube →
      paramPartialDerivAux (m + 1) ν (fun u : ℕ → ℝ ↦ u 0) y =
        if ∀ j ∈ Finset.Ico 1 (m + 1), ν j = 0 then
          (if ν 0 = 0 then y 0 else if ν 0 = 1 then 1 else 0) else 0 := by
    intro m ν; induction m with
    | zero =>
      intro y hy
      rw [paramPartialDerivAux_succ, paramPartialDerivAux_zero, paramCoordIterDeriv_def,
        show (fun t : ℝ ↦ Function.update y 0 t 0) = id from funext fun t ↦ by simp]
      simp only [Finset.Ico_self, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]
      rcases h0 : ν 0 with _ | k
      · simp
      · rcases k with _ | k'
        · simp only [zero_add, one_ne_zero, ↓reduceIte, iteratedDerivWithin_one]
          exact (hasDerivAt_id (y 0)).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (by norm_num) (y 0) (mem_paramCube.mp hy 0))
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            show k' + 1 + 1 ≠ 1 by omega]
          rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr (fun r hr ↦
            (hasDerivAt_id r).hasDerivWithinAt.derivWithin
              (uniqueDiffOn_Icc (by norm_num) r hr)) (mem_paramCube.mp hy 0)]
          exact hiter_const k' 1 (y 0) (mem_paramCube.mp hy 0)
    | succ m ih =>
      intro y hy
      rw [paramPartialDerivAux_succ, paramCoordIterDeriv_def,
        iteratedDerivWithin_congr (fun t ht ↦ ih _ (update_mem_paramCube hy (m + 1) ht))
          (mem_paramCube.mp hy (m + 1))]
      have hupd0 : ∀ t : ℝ, Function.update y (m + 1) t 0 = y 0 := fun _ ↦
        Function.update_of_ne (by omega) _ _
      simp_rw [hupd0]
      rcases hν : ν (m + 1) with _ | k
      · simp only [iteratedDerivWithin_zero]
        have hiff : (∀ j ∈ Finset.Ico 1 (m + 1), ν j = 0) ↔
            (∀ j ∈ Finset.Ico 1 (m + 1 + 1), ν j = 0) :=
          ⟨fun h j hj ↦ by
            have := Finset.mem_Ico.mp hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp this.2) with hlt | rfl
            · exact h j (Finset.mem_Ico.mpr ⟨this.1, hlt⟩)
            · exact hν,
          fun h j hj ↦ h j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
            Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)⟩
        by_cases h1 : ∀ j ∈ Finset.Ico 1 (m + 1), ν j = 0
        · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
        · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
      · rw [hiter_const k _ (y (m + 1)) (mem_paramCube.mp hy (m + 1)),
          ite_eq_right fun h ↦ by
            have := h (m + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩); omega]
  have hderiv : ∀ ν : ℕ →₀ ℕ, ∀ y ∈ paramCube,
      paramPartialDeriv ν (fun u : ℕ → ℝ ↦ u 0) y =
        if ν = 0 then y 0 else if ν = Finsupp.single 0 1 then 1 else 0 := by
    intro ν y hy
    rw [paramPartialDeriv_def, haux (ν.support.sup id) ν y hy]
    have hall : (∀ j ∈ Finset.Ico 1 (ν.support.sup id + 1), ν j = 0) ↔ (∀ j ≠ 0, ν j = 0) :=
      ⟨fun h j hj ↦ by
        by_contra hne
        have hle : j ≤ ν.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hne)
        change id j ≤ _ at hle; simp only [id_eq] at hle
        exact hne (h j (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)),
      fun h j hj ↦ h j (by have := (Finset.mem_Ico.mp hj).1; omega)⟩
    by_cases h0 : ν = 0
    · subst h0; simp
    · by_cases h1 : ν = Finsupp.single 0 1
      · subst h1
        rw [ite_eq_left (hall.mpr fun j hj ↦ Finsupp.single_eq_of_ne hj)]
        simp
      · rw [ite_eq_right h0, ite_eq_right h1]
        split_ifs with ha hν0 hν1
        · exfalso; exact h0 <| Finsupp.ext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simpa using hν0
            · simpa using hall.mp ha j hj
        · exfalso; exact h1 <| Finsupp.ext fun j ↦ by
            by_cases hj : j = 0
            · subst hj; simp [hν1]
            · rw [Finsupp.single_eq_of_ne hj]; exact hall.mp ha j hj
        · rfl
        · rfl
  refine ⟨hsec, fun ν ↦ ?_, fun ν y hy ↦ ?_⟩
  · exact (show ContinuousOn (fun y : ℕ → ℝ ↦
        if ν = 0 then y 0 else if ν = Finsupp.single 0 1 then (1 : ℝ) else 0) paramCube by
      split_ifs
      · exact (continuous_apply 0).continuousOn
      · exact continuousOn_const
      · exact continuousOn_const).congr fun y hy ↦ hderiv ν y hy
  · rw [hderiv ν y hy]
    split_ifs with h0 h1
    · subst h0; simp
      linarith [abs_le_half_of_mem_paramCube hy 0]
    · subst h1; simp
    · rw [norm_zero]
      have hwnn : 0 ≤ weightPow (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) ν :=
        weightPow_nonneg (fun j ↦ by positivity) ν
      positivity

/-- Negative non-vacuity witness: `y ↦ |y 0|` is not parametrically Gevrey for any
parameters `s, C, ρ, β`, since its 1-dimensional section fails to be differentiable at `0`. -/
theorem not_isParametricGevrey_abs_coord_zero (s C ρ : ℝ) (β : ℕ → ℝ) :
    ¬ IsParametricGevrey s C ρ β (fun y : ℕ → ℝ ↦ |y 0|) := by
  intro h
  have hline : ContDiffOn ℝ ∞ (fun t : ℝ ↦ |t|) (Set.Icc (-1 / 2 : ℝ) (1 / 2)) := by
    let γ : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t
    have heq : (fun t : ℝ ↦ |t|) = (fun z : Fin 1 → ℝ ↦ |paramSection 1 0 z 0|) ∘ γ :=
      funext fun t ↦ by simp [γ, paramSection_apply_of_lt]
    rw [heq]
    exact (h.1 1 0 zero_mem_paramCube).comp (contDiff_pi.mpr fun _ ↦ contDiff_id).contDiffOn
      fun t ht ↦ mem_finParamCube.mpr fun _ ↦ ht
  exact not_differentiableAt_abs_zero
    ((hline.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds (by norm_num) (by norm_num)))

end PaperLib.Gevrey
