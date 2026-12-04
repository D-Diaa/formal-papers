/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PolyharmonicParabolic.Kernel
public import PaperLib.Analysis.PDE.PolyharmonicParabolic.SchwartzConvolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.Curry

/-!
# Polyharmonic Heat Evolution Operator

Develops the linear polyharmonic heat flow `(g, t, x) ↦ (K_{m,t} ⋆ g)(x)` on a finite-dimensional
real inner product space `E`, under standard Lean axioms, building on the fundamental solution
`polyharmonicKernel` and the Schwartz convolution calculus `schwartzConv`.

## Main definitions

* `PaperLib.PolyharmonicParabolic.iteratedLaplacianCLM`: continuous linear representation of the
  `m`-fold iterated Laplacian `Δ^m` as a functional on `2m`-linear maps `E [×(2 * m)]→L[ℝ] ℝ`.
* `PaperLib.PolyharmonicParabolic.polyharmonicFlow`: the linear polyharmonic heat evolution
  `polyharmonicFlow m hm g t x = schwartzConv (polyharmonicKernel E hm ht) g x` for `t > 0`,
  extended by `g x` for `t ≤ 0`.

## Main results

* `PaperLib.PolyharmonicParabolic.iteratedLaplacian_eq_iteratedLaplacianCLM`,
  `PaperLib.PolyharmonicParabolic.norm_iteratedLaplacian_le_of_contDiffAt`,
  `PaperLib.PolyharmonicParabolic.uniformContinuous_iteratedLaplacian_of_uniformContinuous`,
  `PaperLib.PolyharmonicParabolic.continuousOn_iteratedLaplacian_of_continuousOn`: representation,
  pointwise norm bound, uniform continuity, and joint continuity transfer for `Δ^m`.
* `PaperLib.PolyharmonicParabolic.abs_polyharmonicFlow_le`,
  `PaperLib.PolyharmonicParabolic.polyharmonicFlow_semigroup`,
  `PaperLib.PolyharmonicParabolic.contDiff_polyharmonicFlow`,
  `PaperLib.PolyharmonicParabolic.norm_iteratedFDeriv_polyharmonicFlow_le`,
  `PaperLib.PolyharmonicParabolic.norm_iteratedFDeriv_polyharmonicFlow_le_of_lipschitz`: sup-norm
  stability, semigroup law, infinite spatial smoothing, and quantitative decay of spatial
  derivatives for bounded measurable and globally Lipschitz initial data.
* `PaperLib.PolyharmonicParabolic.tendsto_polyharmonicFlow_zero_uniform`,
  `PaperLib.PolyharmonicParabolic.abs_polyharmonicFlow_sub_le_log`,
  `PaperLib.PolyharmonicParabolic.uniformContinuousOn_polyharmonicFlow_time`,
  `PaperLib.PolyharmonicParabolic.continuousOn_polyharmonicFlow`: uniform convergence to bounded
  uniformly continuous initial data at `t = 0`, logarithmic time-increment estimate, and joint
  space-time continuity on `E × [0, ∞)`.
* `PaperLib.PolyharmonicParabolic.contDiff_polyharmonicFlow_of_contDiff`,
  `PaperLib.PolyharmonicParabolic.iteratedFDeriv_polyharmonicFlow_of_contDiff`,
  `PaperLib.PolyharmonicParabolic.norm_iteratedFDeriv_polyharmonicFlow_le_of_contDiff`,
  `PaperLib.PolyharmonicParabolic.uniformContinuous_iteratedFDeriv_polyharmonicFlow_of_contDiff`,
  `PaperLib.PolyharmonicParabolic.iteratedLaplacian_polyharmonicFlow_of_contDiff`,
  `PaperLib.PolyharmonicParabolic.continuousOn_iteratedLaplacian_polyharmonicFlow_of_buc`:
  propagation of `C^k_b` and `BUC^k` regularity and commutation with `Δ^m`.
* `PaperLib.PolyharmonicParabolic.exists_integrable_domination_polyharmonicKernel`,
  `exists_integrable_domination_iteratedLaplacian_polyharmonicKernel` (in
  `PaperLib.PolyharmonicParabolic`), `PaperLib.PolyharmonicParabolic.hasDerivAt_polyharmonicFlow`,
  `PaperLib.PolyharmonicParabolic.polyharmonicFlow_sub_eq_integral`: uniform integrable
  majorants on compact time intervals `[a, b] ⊂ (0, ∞)` and the parabolic differential and
  integral evolution equations `∂_t u = -(-1)^m Δ^m u`.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*][hormander2003], Classics in Mathematics, Springer, Berlin, 2003,
  Chapters 4 and 7.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter MeasureTheory Real
open scoped ContDiff Laplacian SchwartzMap Topology

/-! ### 1. Continuous Linear Representation of the Iterated Laplacian -/

section IteratedLaplacianCLM

/-- Continuous linear functional on `E [×(2 * m)]→L[ℝ] ℝ` representing the `m`-fold iterated
Laplacian `Δ^m g x` as a linear function of `iteratedFDeriv ℝ (2 * m) g x`. -/
def iteratedLaplacianCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (m : ℕ) → (E [×(2 * m)]→L[ℝ] ℝ) →L[ℝ] ℝ
  | 0 => (continuousMultilinearCurryFin0 ℝ E ℝ).toContinuousLinearEquiv.toContinuousLinearMap
  | m + 1 =>
      let prev := iteratedLaplacianCLM E m
      let traceMap :
          (E [×(2 * m)]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) →L[ℝ] (E [×(2 * m)]→L[ℝ] ℝ) :=
        ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (2 * m) ↦ E)
          (E →L[ℝ] E →L[ℝ] ℝ) ℝ TauCeti.traceL
      let curry1 :
          (E [×(2 * m + 1)]→L[ℝ] (E →L[ℝ] ℝ)) →L[ℝ]
            (E [×(2 * m)]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)) :=
        (continuousMultilinearCurryRightEquiv' ℝ (2 * m) E
          (E →L[ℝ] ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
      let curry2 :
          (E [×(2 * m + 1 + 1)]→L[ℝ] ℝ) →L[ℝ] (E [×(2 * m + 1)]→L[ℝ] (E →L[ℝ] ℝ)) :=
        (continuousMultilinearCurryRightEquiv' ℝ (2 * m + 1) E
          ℝ).toContinuousLinearEquiv.toContinuousLinearMap
      let reidx : (E [×(2 * (m + 1))]→L[ℝ] ℝ) →L[ℝ] (E [×(2 * m + 1 + 1)]→L[ℝ] ℝ) :=
        (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          (finCongr (by omega : 2 * (m + 1) = 2 * m + 1 + 1))).toContinuousLinearEquiv
            |>.toContinuousLinearMap
      prev.comp (traceMap.comp (curry1.comp (curry2.comp reidx)))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma domDomCongr_finCongr_iteratedFDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℕ} (h : a = b) (g : E → F) (x : E) :
    (iteratedFDeriv ℝ a g x).domDomCongr (finCongr h) = iteratedFDeriv ℝ b g x := by
  subst h
  ext v
  simp

/-- Representation of `InnerProductSpace.iteratedLaplacian m g x` via `iteratedLaplacianCLM` when
`g` is `C^{2m}` at `x`. -/
theorem iteratedLaplacian_eq_iteratedLaplacianCLM {m : ℕ} {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ (2 * m : ℕ) g x) :
    InnerProductSpace.iteratedLaplacian m g x =
      iteratedLaplacianCLM E m (iteratedFDeriv ℝ (2 * m) g x) := by
  induction m generalizing g with
  | zero =>
    simp [InnerProductSpace.iteratedLaplacian_zero, iteratedLaplacianCLM]
  | succ m ih =>
    have hle_lap : ((2 * m : ℕ) : WithTop ℕ∞) + 2 ≤ ((2 * (m + 1) : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show 2 * m + 2 ≤ 2 * (m + 1) by omega)
    have hΔg : ContDiffAt ℝ (2 * m : ℕ) (Δ g) x := hg.laplacian hle_lap
    have hle_1 : ((2 * m + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((2 * (m + 1) : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show (2 * m + 1) + 1 ≤ 2 * (m + 1) by omega)
    have hle_2 : ((2 * m : ℕ) : WithTop ℕ∞) + 1 ≤ ((2 * m + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (show 2 * m + 1 ≤ 2 * m + 1 by omega)
    have hf1 : ContDiffAt ℝ (2 * m + 1 : ℕ) (fderiv ℝ g) x := hg.fderiv_right hle_1
    have hf2 : ContDiffAt ℝ (2 * m : ℕ) (fderiv ℝ (fderiv ℝ g)) x := hf1.fderiv_right hle_2
    have hΔ_eq : Δ g = TauCeti.traceL ∘ fderiv ℝ (fderiv ℝ g) :=
      funext (TauCeti.laplacian_eq_traceL g)
    have hcomp : iteratedFDeriv ℝ (2 * m) (Δ g) x =
        TauCeti.traceL.compContinuousMultilinearMap
          (iteratedFDeriv ℝ (2 * m) (fderiv ℝ (fderiv ℝ g)) x) := by
      rw [hΔ_eq]
      exact ContinuousLinearMap.iteratedFDeriv_comp_left TauCeti.traceL hf2 le_rfl
    have hstep1 :
        continuousMultilinearCurryRightEquiv' ℝ (2 * m) E (E →L[ℝ] ℝ)
          (iteratedFDeriv ℝ (2 * m + 1) (fderiv ℝ g) x) =
        iteratedFDeriv ℝ (2 * m) (fderiv ℝ (fderiv ℝ g)) x := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hstep2 :
        continuousMultilinearCurryRightEquiv' ℝ (2 * m + 1) E ℝ
          (iteratedFDeriv ℝ (2 * m + 1 + 1) g x) =
        iteratedFDeriv ℝ (2 * m + 1) (fderiv ℝ g) x := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    have hreidx :
        (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          (finCongr (by omega : 2 * (m + 1) = 2 * m + 1 + 1)))
          (iteratedFDeriv ℝ (2 * (m + 1)) g x) =
        iteratedFDeriv ℝ (2 * m + 1 + 1) g x := by
      rw [ContinuousMultilinearMap.domDomCongrₗᵢ_apply]
      exact domDomCongr_finCongr_iteratedFDeriv (by omega) g x
    rw [InnerProductSpace.iteratedLaplacian_succ', ih hΔg, hcomp]
    change iteratedLaplacianCLM E m
        (TauCeti.traceL.compContinuousMultilinearMap
          (iteratedFDeriv ℝ (2 * m) (fderiv ℝ (fderiv ℝ g)) x)) =
      iteratedLaplacianCLM E m
        ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin (2 * m) ↦ E)
          (E →L[ℝ] E →L[ℝ] ℝ) ℝ TauCeti.traceL)
          ((continuousMultilinearCurryRightEquiv' ℝ (2 * m) E (E →L[ℝ] ℝ))
            ((continuousMultilinearCurryRightEquiv' ℝ (2 * m + 1) E ℝ)
              ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
                (finCongr (by omega : 2 * (m + 1) = 2 * m + 1 + 1)))
                (iteratedFDeriv ℝ (2 * (m + 1)) g x)))))
    rw [hreidx, hstep2, hstep1, ContinuousLinearMap.compContinuousMultilinearMapL_apply]

/-- Pointwise operator-norm bound for `InnerProductSpace.iteratedLaplacian m g x` in terms of
`iteratedFDeriv ℝ (2 * m) g x`. -/
theorem norm_iteratedLaplacian_le_of_contDiffAt {m : ℕ} {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ (2 * m : ℕ) g x) :
    |InnerProductSpace.iteratedLaplacian m g x| ≤
      ‖iteratedLaplacianCLM E m‖ * ‖iteratedFDeriv ℝ (2 * m) g x‖ := by
  rw [iteratedLaplacian_eq_iteratedLaplacianCLM hg, ← Real.norm_eq_abs]
  exact (iteratedLaplacianCLM E m).le_opNorm _

/-- If `g` is globally `C^{2m}` and its `2m`-th Fréchet derivative is uniformly continuous, then
`InnerProductSpace.iteratedLaplacian m g` is uniformly continuous. -/
theorem uniformContinuous_iteratedLaplacian_of_uniformContinuous {m : ℕ} {g : E → ℝ}
    (hg : ContDiff ℝ (2 * m : ℕ) g)
    (huc : UniformContinuous (iteratedFDeriv ℝ (2 * m) g)) :
    UniformContinuous (InnerProductSpace.iteratedLaplacian m g) := by
  have hfun : InnerProductSpace.iteratedLaplacian m g =
      iteratedLaplacianCLM E m ∘ iteratedFDeriv ℝ (2 * m) g := by
    ext x
    exact iteratedLaplacian_eq_iteratedLaplacianCLM hg.contDiffAt
  rw [hfun]
  exact (iteratedLaplacianCLM E m).uniformContinuous.comp huc

/-- Joint continuity transfer for `InnerProductSpace.iteratedLaplacian` along a family `u` on
`s ⊆ E × ℝ`. -/
theorem continuousOn_iteratedLaplacian_of_continuousOn {m : ℕ} {u : E → ℝ → ℝ}
    {s : Set (E × ℝ)}
    (hcd : ∀ p ∈ s, ContDiffAt ℝ (2 * m : ℕ) (fun z ↦ u z p.2) p.1)
    (huc : ContinuousOn (fun p : E × ℝ ↦ iteratedFDeriv ℝ (2 * m) (fun z ↦ u z p.2) p.1) s) :
    ContinuousOn
      (fun p : E × ℝ ↦ InnerProductSpace.iteratedLaplacian m (fun z ↦ u z p.2) p.1) s :=
  ((iteratedLaplacianCLM E m).continuous.comp_continuousOn huc).congr fun p hp ↦
    iteratedLaplacian_eq_iteratedLaplacianCLM (hcd p hp)

end IteratedLaplacianCLM

/-! ### 2. Linear Polyharmonic Heat Evolution `polyharmonicFlow` -/

section FlowDef

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Linear polyharmonic heat evolution operator of order `m ≥ 1`, given for `t > 0` by
convolution with the polyharmonic heat kernel `K_{m,t}` and extended by `g x` for `t ≤ 0`. -/
def polyharmonicFlow (m : ℕ) (hm : 1 ≤ m) (g : E → ℝ) (t : ℝ) (x : E) : ℝ :=
  if ht : 0 < t then schwartzConv (polyharmonicKernel E hm ht) g x else g x

/-- Definitional formula for `polyharmonicFlow`. -/
theorem polyharmonicFlow_def {m : ℕ} (hm : 1 ≤ m) (g : E → ℝ) (t : ℝ) (x : E) :
    polyharmonicFlow m hm g t x =
      if ht : 0 < t then schwartzConv (polyharmonicKernel E hm ht) g x else g x := by
  rfl

/-- At `t = 0`, `polyharmonicFlow` evaluates to the initial datum `g`. -/
@[simp]
theorem polyharmonicFlow_zero {m : ℕ} (hm : 1 ≤ m) (g : E → ℝ) (x : E) :
    polyharmonicFlow m hm g 0 x = g x := by
  simp [polyharmonicFlow_def]

/-- For `t > 0`, `polyharmonicFlow m hm g t` equals
`schwartzConv (polyharmonicKernel E hm ht) g`. -/
theorem polyharmonicFlow_of_pos {m : ℕ} (hm : 1 ≤ m) (g : E → ℝ) {t : ℝ} (ht : 0 < t)
    (x : E) :
    polyharmonicFlow m hm g t x = schwartzConv (polyharmonicKernel E hm ht) g x := by
  rw [polyharmonicFlow_def, dite_eq_left ht]

/-- For `t ≤ 0`, `polyharmonicFlow m hm g t` equals `g`. -/
theorem polyharmonicFlow_of_nonpos {m : ℕ} (hm : 1 ≤ m) (g : E → ℝ) {t : ℝ} (ht : t ≤ 0)
    (x : E) :
    polyharmonicFlow m hm g t x = g x := by
  rw [polyharmonicFlow_def, dite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]

/-- Uniform sup-norm stability of `polyharmonicFlow` for `t ≥ 0` when `|g y| ≤ M` everywhere. -/
theorem abs_polyharmonicFlow_le {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    |polyharmonicFlow m hm g t x| ≤
      (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [polyharmonicFlow_zero]
    calc |g x| ≤ M := hM x
      _ = 1 * M := (one_mul M).symm
      _ ≤ (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * M :=
          mul_le_mul_of_nonneg_right
            (one_le_integral_abs_polyharmonicKernel hm zero_lt_one) hM0
  · rw [polyharmonicFlow_of_pos hm g ht_pos x, ← integral_abs_polyharmonicKernel hm ht_pos]
    exact abs_schwartzConv_le (polyharmonicKernel E hm ht_pos) hM x

/-- Semigroup property for `polyharmonicFlow`: `S(t)(S(s) g) = S(t + s) g` for `t, s > 0` and
bounded strongly measurable initial data `g`. -/
theorem polyharmonicFlow_semigroup {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) {t s : ℝ} (ht : 0 < t)
    (hs : 0 < s) (x : E) :
    polyharmonicFlow m hm (polyharmonicFlow m hm g s) t x =
      polyharmonicFlow m hm g (t + s) x := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have hts : 0 < t + s := add_pos ht hs
  have hflow_s : polyharmonicFlow m hm g s = schwartzConv (polyharmonicKernel E hm hs) g :=
    funext fun y ↦ polyharmonicFlow_of_pos hm g hs y
  rw [polyharmonicFlow_of_pos hm _ ht x, polyharmonicFlow_of_pos hm g hts x, hflow_s,
    schwartzConv_apply, schwartzConv_apply]
  let Kt := polyharmonicKernel E hm ht
  let Ks := polyharmonicKernel E hm hs
  let F : E → E → ℝ := fun y z ↦ Kt (x - y) * (Ks (y - z) * g z)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) := by
    have hKt : Continuous (fun p : E × E ↦ Kt (x - p.1)) :=
      Kt.continuous.comp (continuous_const.sub continuous_fst)
    have hKs : Continuous (fun p : E × E ↦ Ks (p.1 - p.2)) :=
      Ks.continuous.comp (continuous_fst.sub continuous_snd)
    exact (hKt.aestronglyMeasurable).mul
      ((hKs.aestronglyMeasurable).mul hg.comp_snd)
  have hmaj_int :
      Integrable (fun p : E × E ↦ M * (|Kt (x - p.1)| * |Ks (p.1 - p.2)|))
        (volume.prod volume) := by
    have hmaj_cont : Continuous (fun p : E × E ↦ M * (|Kt (x - p.1)| * |Ks (p.1 - p.2)|)) :=
      continuous_const.mul
        (((Kt.continuous.comp (continuous_const.sub continuous_fst)).abs).mul
          ((Ks.continuous.comp (continuous_fst.sub continuous_snd)).abs))
    rw [integrable_prod_iff hmaj_cont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y ↦ ?_, ?_⟩
    · have hKs_y : Integrable (fun z : E ↦ |Ks (y - z)|) volume :=
        (Ks.integrable (μ := volume)).abs.comp_sub_left y
      exact (hKs_y.const_mul |Kt (x - y)|).const_mul M |>.congr
        (Filter.Eventually.of_forall fun z ↦ by ring)
    · have hconst : ∀ y : E,
          ∫ z : E, ‖M * (|Kt (x - y)| * |Ks (y - z)|)‖ =
            (M * ∫ w : E, |Ks w|) * |Kt (x - y)| := fun y ↦ by
        simp_rw [Real.norm_of_nonneg (mul_nonneg hM0 (mul_nonneg (abs_nonneg _) (abs_nonneg _))),
          MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_left_eq_self (fun w : E ↦ |Ks w|) volume y]
        ring
      have hKt_int : Integrable (fun y : E ↦ (M * ∫ w : E, |Ks w|) * |Kt (x - y)|) volume :=
        ((Kt.integrable (μ := volume)).abs.comp_sub_left x).const_mul _
      exact hKt_int.congr (Filter.Eventually.of_forall fun y ↦ (hconst y).symm)
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine hmaj_int.mono' hF_meas (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp [Function.uncurry, F]
    rw [abs_mul, abs_mul]
    calc |Kt (x - p.1)| * (|Ks (p.1 - p.2)| * |g p.2|)
        ≤ |Kt (x - p.1)| * (|Ks (p.1 - p.2)| * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM p.2) (abs_nonneg _))
            (abs_nonneg _)
      _ = M * (|Kt (x - p.1)| * |Ks (p.1 - p.2)|) := by ring
  calc
    ∫ y : E, Kt (x - y) * schwartzConv Ks g y
        = ∫ y : E, ∫ z : E, F y z := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [schwartzConv_apply, ← MeasureTheory.integral_const_mul]
    _ = ∫ z : E, ∫ y : E, F y z := MeasureTheory.integral_integral_swap hF_int
    _ = ∫ z : E, polyharmonicKernel E hm hts (x - z) * g z := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
          have hF_z : (fun y : E ↦ F y z) = fun y : E ↦ (Kt (x - y) * Ks (y - z)) * g z := by
            ext y
            dsimp [F]
            ring
          dsimp only
          rw [hF_z, MeasureTheory.integral_mul_const]
          congr 1
          have hconv :
              (∫ y : E, Kt (x - y) * Ks (y - z)) =
                ∫ u : E, Kt u * Ks ((x - z) - u) := by
            rw [← MeasureTheory.integral_sub_left_eq_self
              (fun u : E ↦ Kt u * Ks ((x - z) - u)) volume x]
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            dsimp only
            have hsub : (x - z) - (x - y) = y - z := by abel
            rw [hsub]
          rw [hconv]
          have hker := polyharmonicKernel_convolution (E := E) hm ht hs (x - z)
          rw [MeasureTheory.convolution_def] at hker
          simpa [Kt, Ks] using hker

end FlowDef

/-! ### 3. Regularity, Derivative Decay, and Time Continuity -/

section RegularityAndContinuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `t > 0` and bounded strongly measurable `g`, `polyharmonicFlow m hm g t` is `C^∞`. -/
theorem contDiff_polyharmonicFlow {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (polyharmonicFlow m hm g t) := by
  have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht) g :=
    funext fun x ↦ polyharmonicFlow_of_pos hm g ht x
  rw [hflow]
  exact contDiff_schwartzConv (polyharmonicKernel E hm ht) hg hM

/-- For `t > 0` and bounded strongly measurable `g`, every spatial Fréchet derivative of
`polyharmonicFlow m hm g t` is uniformly continuous on `E`. -/
theorem uniformContinuous_iteratedFDeriv_polyharmonicFlow {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ}
    {M : ℝ} (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) {t : ℝ} (ht : 0 < t)
    (j : ℕ) :
    UniformContinuous (iteratedFDeriv ℝ j (polyharmonicFlow m hm g t)) := by
  have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht) g :=
    funext fun x ↦ polyharmonicFlow_of_pos hm g ht x
  rw [hflow]
  exact uniformContinuous_iteratedFDeriv_schwartzConv (polyharmonicKernel E hm ht) hg hM j

/-- Quantitative `t^{-j/(2m)}` decay bound on spatial derivatives of `polyharmonicFlow` for
bounded strongly measurable initial data. -/
theorem norm_iteratedFDeriv_polyharmonicFlow_le {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) {t : ℝ} (ht : 0 < t)
    (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (polyharmonicFlow m hm g t) x‖ ≤
      t ^ (-(j : ℝ) / (2 * m)) *
        (∫ z : E, ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) * M := by
  have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht) g :=
    funext fun y ↦ polyharmonicFlow_of_pos hm g ht y
  rw [hflow, ← integral_norm_iteratedFDeriv_polyharmonicKernel hm ht j]
  exact norm_iteratedFDeriv_schwartzConv_le (polyharmonicKernel E hm ht) hg hM j x

/-- Cancellation decay bound `t^{-(j-1)/(2m)}` on positive-order spatial derivatives of
`polyharmonicFlow` for bounded globally Lipschitz initial data. -/
theorem norm_iteratedFDeriv_polyharmonicFlow_le_of_lipschitz {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ}
    {M L : ℝ} {j : ℕ} (hj : 1 ≤ j) (hM : ∀ y, |g y| ≤ M) (hL : 0 ≤ L)
    (hg : ∀ a b : E, |g a - g b| ≤ L * ‖a - b‖) {t : ℝ} (ht : 0 < t) (x : E) :
    ‖iteratedFDeriv ℝ j (polyharmonicFlow m hm g t) x‖ ≤
      t ^ (-((j : ℝ) - 1) / (2 * m)) *
        (L * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) := by
  have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht) g :=
    funext fun y ↦ polyharmonicFlow_of_pos hm g ht y
  rw [hflow]
  have h := norm_iteratedFDeriv_schwartzConv_le_of_lipschitz (polyharmonicKernel E hm ht) hj hM hL
    hg x
  rw [integral_norm_mul_norm_iteratedFDeriv_polyharmonicKernel hm ht j] at h
  calc ‖iteratedFDeriv ℝ j (schwartzConv (polyharmonicKernel E hm ht) g) x‖
      ≤ L * (t ^ (-((j : ℝ) - 1) / (2 * m)) *
          ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) := h
    _ = t ^ (-((j : ℝ) - 1) / (2 * m)) *
          (L * ∫ z : E, ‖z‖ * ‖iteratedFDeriv ℝ j (polyharmonicKernel E hm zero_lt_one) z‖) := by
        ring

/-- Uniform convergence of `polyharmonicFlow m hm g t` to `g` as `t → 0⁺` for bounded uniformly
continuous initial data `g`. -/
theorem tendsto_polyharmonicFlow_zero_uniform {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hg : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Ico (0 : ℝ) δ, ∀ x : E, |polyharmonicFlow m hm g t x - g x| < ε := by
  obtain ⟨δr, hδr_pos, hδr⟩ := tendsto_rescaled_schwartzConv_of_uniformContinuous
    (integral_polyharmonicKernel (E := E) hm zero_lt_one) hM hg hε
  refine ⟨δr ^ (2 * m), pow_pos hδr_pos (2 * m), fun t ht x ↦ ?_⟩
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · simpa using hε
  · set r : ℝ := t ^ (1 / (2 * m : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos ht_pos _
    have hpow_inv : (δr ^ (2 * m)) ^ (1 / (2 * m : ℝ)) = δr := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hδr_pos.le]
      rw [show ((2 * m : ℕ) : ℝ) * (1 / (2 * m : ℝ)) = 1 by push_cast; field_simp,
        Real.rpow_one]
    have hr_lt : r < δr := by
      rw [← hpow_inv]
      exact Real.rpow_lt_rpow ht_pos.le ht.2 (by positivity)
    rw [polyharmonicFlow_of_pos hm g ht_pos x, schwartzConv_eq_integral_sub]
    have hcongr :
        (∫ y : E, polyharmonicKernel E hm ht_pos y * g (x - y)) =
          ∫ y : E,
            (r ^ (-(Module.finrank ℝ E : ℝ)) *
              polyharmonicKernel E hm zero_lt_one (r⁻¹ • y)) * g (x - y) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [polyharmonicKernel_scaling hm ht_pos y]
    rw [hcongr]
    exact hδr r ⟨hr_pos, hr_lt⟩ x

/-- Logarithmic time-increment bound for `polyharmonicFlow` when `0 < t₁ ≤ t₂`. -/
theorem abs_polyharmonicFlow_sub_le_log {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) (x : E) :
    |polyharmonicFlow m hm g t₂ x - polyharmonicFlow m hm g t₁ x| ≤
      M * (∫ z : E, |(-1 : ℝ) ^ m *
          InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|) *
        Real.log (t₂ / t₁) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  have ht₂ : 0 < t₂ := ht₁.trans_le ht₁₂
  rw [polyharmonicFlow_of_pos hm g ht₂ x, polyharmonicFlow_of_pos hm g ht₁ x,
    schwartzConv_apply, schwartzConv_apply]
  have hi₂ := integrable_schwartzConv_integrand (ψ := polyharmonicKernel E hm ht₂) hg hM x
  have hi₁ := integrable_schwartzConv_integrand (ψ := polyharmonicKernel E hm ht₁) hg hM x
  rw [← MeasureTheory.integral_sub hi₂ hi₁]
  have hsub_eq :
      (fun y : E ↦
        polyharmonicKernel E hm ht₂ (x - y) * g y -
          polyharmonicKernel E hm ht₁ (x - y) * g y) =
      fun y : E ↦
        (polyharmonicKernel E hm ht₂ (x - y) - polyharmonicKernel E hm ht₁ (x - y)) * g y := by
    ext y
    ring
  rw [hsub_eq]
  have hi_diff :
      Integrable (fun y : E ↦
        (polyharmonicKernel E hm ht₂ (x - y) - polyharmonicKernel E hm ht₁ (x - y)) * g y)
        volume :=
    (hi₂.sub hi₁).congr (Filter.Eventually.of_forall fun y ↦ by dsimp [Pi.sub_apply]; ring)
  have hi_ker :
      Integrable (fun y : E ↦
        M * |polyharmonicKernel E hm ht₂ (x - y) - polyharmonicKernel E hm ht₁ (x - y)|)
        volume :=
    ((((polyharmonicKernel E hm ht₂).integrable.sub
      (polyharmonicKernel E hm ht₁).integrable).abs).comp_sub_left x).const_mul M
  have hle_int :
      |∫ y : E,
          (polyharmonicKernel E hm ht₂ (x - y) - polyharmonicKernel E hm ht₁ (x - y)) * g y| ≤
        M * ∫ z : E,
          |polyharmonicKernel E hm ht₂ z - polyharmonicKernel E hm ht₁ z| := by
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun z : E ↦ |polyharmonicKernel E hm ht₂ z - polyharmonicKernel E hm ht₁ z|) volume x,
      ← MeasureTheory.integral_const_mul]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hi_diff.norm hi_ker fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
  refine hle_int.trans ?_
  have hk := integral_abs_polyharmonicKernel_sub_le (E := E) hm ht₁ ht₁₂
  calc M * ∫ z : E, |polyharmonicKernel E hm ht₂ z - polyharmonicKernel E hm ht₁ z|
      ≤ M * ((∫ z : E, |(-1 : ℝ) ^ m *
            InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|) *
          Real.log (t₂ / t₁)) := mul_le_mul_of_nonneg_left hk hM0
    _ = M * (∫ z : E, |(-1 : ℝ) ^ m *
            InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|) *
          Real.log (t₂ / t₁) := by ring

/-- Uniform-in-`x` time continuity of `polyharmonicFlow` on `[0, ∞)` for bounded uniformly
continuous initial data `g`. -/
theorem uniformContinuousOn_polyharmonicFlow_time {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hg : UniformContinuous g) :
    ∀ t₀ ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ t ≥ (0 : ℝ), |t - t₀| < δ → ∀ x : E,
      |polyharmonicFlow m hm g t x - polyharmonicFlow m hm g t₀ x| < ε := by
  intro t₀ ht₀ ε hε
  rcases ht₀.eq_or_lt with rfl | ht₀_pos
  · obtain ⟨δ, hδ_pos, hδ⟩ := tendsto_polyharmonicFlow_zero_uniform hm hM hg hε
    refine ⟨δ, hδ_pos, fun t ht hlt x ↦ ?_⟩
    have ht_mem : t ∈ Set.Ico (0 : ℝ) δ := ⟨ht, by simpa [abs_of_nonneg ht] using hlt⟩
    simpa using hδ t ht_mem x
  · have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
    set C : ℝ := M * ∫ z : E, |(-1 : ℝ) ^ m *
      InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one) z|
    have hC0 : 0 ≤ C := mul_nonneg hM0 (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _)
    set η : ℝ := Real.exp (ε / (C + 1)) - 1
    have hη_pos : 0 < η := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    refine ⟨min (t₀ / 2) ((t₀ / 2) * η), lt_min (half_pos ht₀_pos) (by positivity),
      fun t _ hlt x ↦ ?_⟩
    have hlt1 : |t - t₀| < t₀ / 2 := lt_of_lt_of_le hlt (min_le_left _ _)
    have hlt2 : |t - t₀| < (t₀ / 2) * η := lt_of_lt_of_le hlt (min_le_right _ _)
    have ht_pos : t₀ / 2 < t := by linarith [(abs_sub_lt_iff.mp hlt1).2]
    set t₁ : ℝ := min t t₀
    set t₂ : ℝ := max t t₀
    have ht₁_ge : t₀ / 2 ≤ t₁ := le_min ht_pos.le (by linarith)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀_pos) ht₁_ge
    have ht₁₂ : t₁ ≤ t₂ := min_le_max
    have hdiff_eq : |polyharmonicFlow m hm g t x - polyharmonicFlow m hm g t₀ x| =
        |polyharmonicFlow m hm g t₂ x - polyharmonicFlow m hm g t₁ x| := by
      dsimp only [t₁, t₂]
      rcases le_total t t₀ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_sub_comm]
      · rw [min_eq_right hle, max_eq_left hle]
    have hsub_t : t₂ - t₁ = |t - t₀| := by
      dsimp only [t₁, t₂]
      rcases le_total t t₀ with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      · rw [min_eq_right hle, max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]
    have hratio : t₂ / t₁ < Real.exp (ε / (C + 1)) := by
      have h1 : t₂ - t₁ < t₁ * η :=
        hsub_t.symm ▸ hlt2.trans_le (mul_le_mul_of_nonneg_right ht₁_ge hη_pos.le)
      rw [div_lt_iff₀ ht₁_pos]
      dsimp [η] at h1
      linarith
    have hlog_lt : Real.log (t₂ / t₁) < ε / (C + 1) := by
      have hratio_pos : 0 < t₂ / t₁ := div_pos (ht₁_pos.trans_le ht₁₂) ht₁_pos
      exact (Real.log_lt_iff_lt_exp hratio_pos).mpr hratio
    have hbound := abs_polyharmonicFlow_sub_le_log hm hg.continuous.aestronglyMeasurable hM
      ht₁_pos ht₁₂ x
    rw [hdiff_eq]
    calc |polyharmonicFlow m hm g t₂ x - polyharmonicFlow m hm g t₁ x|
        ≤ C * Real.log (t₂ / t₁) := hbound
      _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hlog_lt.le hC0
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < C + 1)]
        nlinarith

/-- Joint space-time continuity of `(x, t) ↦ polyharmonicFlow m hm g t x` on `E × [0, ∞)` for
bounded uniformly continuous initial data `g`. -/
theorem continuousOn_polyharmonicFlow {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hM : ∀ y, |g y| ≤ M) (hg : UniformContinuous g) :
    ContinuousOn (fun p : E × ℝ ↦ polyharmonicFlow m hm g p.2 p.1) (Set.univ ×ˢ Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, t₀⟩ hp₀ ε hε
  have ht₀ : 0 ≤ t₀ := hp₀.2
  obtain ⟨δt, hδt_pos, hδt⟩ :=
    uniformContinuousOn_polyharmonicFlow_time hm hM hg t₀ ht₀ (ε / 2) (half_pos hε)
  have huc_x : UniformContinuous (fun x : E ↦ polyharmonicFlow m hm g t₀ x) := by
    rcases ht₀.eq_or_lt with rfl | ht₀_pos
    · simpa using hg
    · have hflow : (fun x : E ↦ polyharmonicFlow m hm g t₀ x) =
          schwartzConv (polyharmonicKernel E hm ht₀_pos) g :=
        funext fun x ↦ polyharmonicFlow_of_pos hm g ht₀_pos x
      rw [hflow]
      exact uniformContinuous_schwartzConv hg.continuous.aestronglyMeasurable hM
  obtain ⟨δx, hδx_pos, hδx⟩ := Metric.uniformContinuous_iff.mp huc_x (ε / 2) (half_pos hε)
  refine ⟨min δt δx, lt_min hδt_pos hδx_pos, fun ⟨x, t⟩ hp hdist ↦ ?_⟩
  have hdx : dist x x₀ < δx := (le_max_left (dist x x₀) (dist t t₀)).trans_lt
    (hdist.trans_le (min_le_right _ _))
  have hdt : |t - t₀| < δt := by
    rw [← Real.dist_eq]
    exact (le_max_right (dist x x₀) (dist t t₀)).trans_lt (hdist.trans_le (min_le_left _ _))
  have h1 : |polyharmonicFlow m hm g t x - polyharmonicFlow m hm g t₀ x| < ε / 2 :=
    hδt t hp.2 hdt x
  have h2 : |polyharmonicFlow m hm g t₀ x - polyharmonicFlow m hm g t₀ x₀| < ε / 2 := by
    simpa [Real.dist_eq] using hδx hdx
  rw [Real.dist_eq]
  linarith [abs_sub_le (polyharmonicFlow m hm g t x) (polyharmonicFlow m hm g t₀ x)
    (polyharmonicFlow m hm g t₀ x₀)]

end RegularityAndContinuity

/-! ### 4. Smooth Bounded Data and Commutation with `Δ^m` -/

section SmoothFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Propagation of `C^k` regularity along `polyharmonicFlow` for `t ≥ 0` when `g ∈ C^k_b`. -/
theorem contDiff_polyharmonicFlow_of_contDiff {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {k : ℕ}
    (hg : ContDiff ℝ k g) (hbd : ∀ i ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ k (polyharmonicFlow m hm g t) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : polyharmonicFlow m hm g 0 = g := funext fun x ↦ polyharmonicFlow_zero hm g x
    rw [h0]
    exact hg
  · obtain ⟨M₀, hM₀⟩ := hbd 0 (Nat.zero_le k)
    have hM₀' : ∀ y, |g y| ≤ M₀ := fun y ↦ by simpa [norm_iteratedFDeriv_zero] using hM₀ y
    exact (contDiff_polyharmonicFlow hm hg.continuous.aestronglyMeasurable hM₀' ht_pos).of_le
      (mod_cast le_top)

/-- Derivative pass-through for `polyharmonicFlow m hm g t` when `t ≥ 0` and `g ∈ C^k_b`. -/
theorem iteratedFDeriv_polyharmonicFlow_of_contDiff {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {k j : ℕ}
    (hg : ContDiff ℝ k g) (hbd : ∀ i ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M)
    (hj : j ≤ k) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    iteratedFDeriv ℝ j (polyharmonicFlow m hm g t) x =
      if ht0 : 0 < t then
        ∫ y : E, polyharmonicKernel E hm ht0 y • iteratedFDeriv ℝ j g (x - y)
      else iteratedFDeriv ℝ j g x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : polyharmonicFlow m hm g 0 = g := funext fun y ↦ polyharmonicFlow_zero hm g y
    rw [h0, dite_eq_right_iff.mpr (by norm_num)]
  · rw [dite_eq_left ht_pos]
    have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht_pos) g :=
      funext fun y ↦ polyharmonicFlow_of_pos hm g ht_pos y
    rw [hflow]
    exact iteratedFDeriv_schwartzConv_of_contDiff (polyharmonicKernel E hm ht_pos) hg hbd hj x

/-- Uniform-in-time `C^k_b` derivative bound for `polyharmonicFlow` when `t ≥ 0` and `g ∈ C^k_b`. -/
theorem norm_iteratedFDeriv_polyharmonicFlow_le_of_contDiff {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ}
    {k j : ℕ} (hg : ContDiff ℝ k g) (hbd : ∀ i ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M)
    (hj : j ≤ k) {Mj : ℝ} (hMj : ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ Mj) {t : ℝ} (ht : 0 ≤ t)
    (x : E) :
    ‖iteratedFDeriv ℝ j (polyharmonicFlow m hm g t) x‖ ≤
      (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * Mj := by
  have hMj0 : 0 ≤ Mj := (norm_nonneg _).trans (hMj 0)
  rw [iteratedFDeriv_polyharmonicFlow_of_contDiff hm hg hbd hj ht x]
  split_ifs with ht0
  · rw [← integral_abs_polyharmonicKernel hm ht0, ← MeasureTheory.integral_mul_const]
    have hj_cont : Continuous (iteratedFDeriv ℝ j g) :=
      hg.continuous_iteratedFDeriv (by exact_mod_cast hj)
    have hint_norm :
        Integrable (fun y : E ↦
          polyharmonicKernel E hm ht0 y • iteratedFDeriv ℝ j g (x - y)) volume := by
      refine (((polyharmonicKernel E hm ht0).integrable.norm).mul_const Mj).mono'
        ((polyharmonicKernel E hm ht0).continuous.aestronglyMeasurable.smul
          (hj_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun y ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hMj (x - y)) (abs_nonneg _)
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hint_norm.norm
        ((polyharmonicKernel E hm ht0).integrable.abs.mul_const Mj) fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hMj (x - y)) (abs_nonneg _)
  · calc ‖iteratedFDeriv ℝ j g x‖ ≤ Mj := hMj x
      _ = 1 * Mj := (one_mul Mj).symm
      _ ≤ (∫ z : E, |polyharmonicKernel E hm zero_lt_one z|) * Mj :=
          mul_le_mul_of_nonneg_right (one_le_integral_abs_polyharmonicKernel hm zero_lt_one) hMj0

/-- Preservation of `BUC^k` uniform continuity along `polyharmonicFlow` for `t ≥ 0`. -/
theorem uniformContinuous_iteratedFDeriv_polyharmonicFlow_of_contDiff {m : ℕ} (hm : 1 ≤ m)
    {g : E → ℝ} {k : ℕ} (hg : ContDiff ℝ k g)
    (hbd : ∀ i ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M)
    (huc : UniformContinuous (iteratedFDeriv ℝ k g)) {t : ℝ} (ht : 0 ≤ t) :
    UniformContinuous (iteratedFDeriv ℝ k (polyharmonicFlow m hm g t)) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : polyharmonicFlow m hm g 0 = g := funext fun x ↦ polyharmonicFlow_zero hm g x
    rw [h0]
    exact huc
  · have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht_pos) g :=
      funext fun x ↦ polyharmonicFlow_of_pos hm g ht_pos x
    rw [hflow]
    exact uniformContinuous_iteratedFDeriv_schwartzConv_of_contDiff
      (polyharmonicKernel E hm ht_pos) hg hbd k

/-- Commutation of `Δ^m` with `polyharmonicFlow` for `t ≥ 0` and `g ∈ C^{2m}_b`. -/
theorem iteratedLaplacian_polyharmonicFlow_of_contDiff {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ}
    (hg : ContDiff ℝ (2 * m) g) (hbd : ∀ j ≤ 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) (x : E) :
    InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g t) x =
      polyharmonicFlow m hm (InnerProductSpace.iteratedLaplacian m g) t x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · have h0 : polyharmonicFlow m hm g 0 = g := funext fun y ↦ polyharmonicFlow_zero hm g y
    rw [h0, polyharmonicFlow_zero]
  · have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht_pos) g :=
      funext fun y ↦ polyharmonicFlow_of_pos hm g ht_pos y
    rw [polyharmonicFlow_of_pos hm _ ht_pos x, hflow]
    exact iteratedLaplacian_schwartzConv_of_contDiff (polyharmonicKernel E hm ht_pos) hg hbd x

/-- Joint space-time continuity of `Δ^m u(t, x)` on `E × [0, ∞)` when `g ∈ BUC^{2m}`. -/
theorem continuousOn_iteratedLaplacian_polyharmonicFlow_of_buc {m : ℕ} (hm : 1 ≤ m)
    {g : E → ℝ} (hg : ContDiff ℝ (2 * m) g)
    (hbd : ∀ j ≤ 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M)
    (huc : UniformContinuous (iteratedFDeriv ℝ (2 * m) g)) :
    ContinuousOn
      (fun p : E × ℝ ↦ InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g p.2) p.1)
      (Set.univ ×ˢ Set.Ici 0) := by
  have hg0 : ContDiff ℝ (0 + 2 * m) g := by simpa using hg
  have hbd0 : ∀ j ≤ 0 + 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M := fun j hj ↦
    hbd j (by simpa using hj)
  obtain ⟨M, hM⟩ := exists_bound_iteratedFDeriv_iteratedLaplacian (k := 0) hg0 hbd0 0 le_rfl
  have hM' : ∀ y : E, |InnerProductSpace.iteratedLaplacian m g y| ≤ M := fun y ↦ by
    simpa [norm_iteratedFDeriv_zero] using hM y
  have hg2m : ContDiff ℝ (2 * m : ℕ) g := by simpa using hg
  have huc_lap : UniformContinuous (InnerProductSpace.iteratedLaplacian m g) :=
    uniformContinuous_iteratedLaplacian_of_uniformContinuous hg2m huc
  have hcont := continuousOn_polyharmonicFlow hm hM' huc_lap
  refine hcont.congr fun p hp ↦ ?_
  exact iteratedLaplacian_polyharmonicFlow_of_contDiff hm hg hbd hp.2 p.1

end SmoothFlow

/-! ### 5. Domination Helpers and Parabolic Evolution Equation -/

section TimeEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma rpow_inv_two_mul_pow_ke {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    (t ^ (1 / (2 * m : ℝ))) ^ (2 * m) = t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  rw [show (1 / (2 * m : ℝ)) * ((2 * m : ℕ) : ℝ) = 1 by push_cast; field_simp, Real.rpow_one]

private lemma iteratedLaplacian_polyharmonicKernel_scaling_ke {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : 0 < t) (x : E) :
    InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) x =
      (t ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * t⁻¹ *
        InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one)
          ((t ^ (1 / (2 * m : ℝ)))⁻¹ • x) := by
  set r : ℝ := t ^ (1 / (2 * m : ℝ))
  set c : ℝ := r ^ (-(Module.finrank ℝ E : ℝ))
  have hfun : (polyharmonicKernel E hm ht : E → ℝ) =
      c • fun y : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • y) := by
    funext y
    exact polyharmonicKernel_scaling hm ht y
  have hcd : ContDiffAt ℝ (2 * m : ℕ)
      (fun y : E ↦ polyharmonicKernel E hm zero_lt_one (r⁻¹ • y)) x := by
    have hK1 := ((polyharmonicKernel E hm zero_lt_one).smooth ⊤).comp
      (contDiff_const.smul contDiff_id : ContDiff ℝ ∞ fun y : E ↦ r⁻¹ • y)
    exact (hK1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [hfun, (InnerProductSpace.iteratedLaplacian_smul_nhds c hcd).eq_of_nhds, Pi.smul_apply,
    InnerProductSpace.iteratedLaplacian_comp_smul_right m r⁻¹ (polyharmonicKernel E hm zero_lt_one)]
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, inv_pow, rpow_inv_two_mul_pow_ke hm ht]
  ring

private lemma exists_integrable_domination_schwartz_rescaled (ψ : 𝓢(E, ℝ)) {m : ℕ}
    (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ w : E → ℝ, Integrable w volume ∧
      ∀ s ∈ Set.Icc a b, ∀ z : E,
        (s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) *
          |ψ ((s ^ (1 / (2 * m : ℝ)))⁻¹ • z)| ≤ w z := by
  set p : ℕ := (volume : Measure E).integrablePower
  set S : ℝ := (Finset.Iic (p, 0)).sup (fun n ↦ SchwartzMap.seminorm ℝ n.1 n.2) ψ
  set rMin : ℝ := a ^ (1 / (2 * m : ℝ))
  set rMax : ℝ := b ^ (1 / (2 * m : ℝ))
  have hrMin_pos : 0 < rMin := Real.rpow_pos_of_pos ha _
  set C : ℝ := (rMin ^ Module.finrank ℝ E)⁻¹ * ((max 1 rMax) ^ p * (2 ^ p * S))
  refine ⟨fun z ↦ C * (1 + ‖z‖) ^ (-(p : ℝ)),
    (Measure.integrable_pow_neg_integrablePower volume).const_mul C, fun s hs z ↦ ?_⟩
  have hs_pos : 0 < s := ha.trans_le hs.1
  set r : ℝ := s ^ (1 / (2 * m : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hs_pos _
  have hr_ge : rMin ≤ r := Real.rpow_le_rpow ha.le hs.1 (by positivity)
  have hr_le : r ≤ rMax := Real.rpow_le_rpow hs_pos.le hs.2 (by positivity)
  have hr_dim : r ^ (-(Module.finrank ℝ E : ℝ)) ≤ (rMin ^ Module.finrank ℝ E)⁻¹ := by
    rw [Real.rpow_neg hr_pos.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hrMin_pos _) (pow_le_pow_left₀ hrMin_pos.le hr_ge _)
  have hcomp : 1 + ‖z‖ ≤ max 1 rMax * (1 + ‖r⁻¹ • z‖) := by
    have hnorm : ‖z‖ ≤ rMax * ‖r⁻¹ • z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr_pos).le]
      calc ‖z‖ = (r * r⁻¹) * ‖z‖ := by rw [mul_inv_cancel₀ hr_pos.ne', one_mul]
        _ ≤ (rMax * r⁻¹) * ‖z‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le (by positivity))
              (norm_nonneg z)
        _ = rMax * (r⁻¹ * ‖z‖) := mul_assoc _ _ _
    have hm1 : 1 ≤ max 1 rMax := le_max_left 1 rMax
    have hm2 : rMax ≤ max 1 rMax := le_max_right 1 rMax
    calc 1 + ‖z‖ ≤ 1 + rMax * ‖r⁻¹ • z‖ := add_le_add_right hnorm 1
      _ ≤ max 1 rMax + max 1 rMax * ‖r⁻¹ • z‖ :=
          add_le_add hm1 (mul_le_mul_of_nonneg_right hm2 (norm_nonneg _))
      _ = max 1 rMax * (1 + ‖r⁻¹ • z‖) := by ring
  have hz_pos : 0 < 1 + ‖z‖ := by positivity
  have hdecay := ψ.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (p, 0)) le_rfl le_rfl (r⁻¹ • z)
  have hψ_le : |ψ (r⁻¹ • z)| ≤ ((max 1 rMax) ^ p * (2 ^ p * S)) * (1 + ‖z‖) ^ (-(p : ℝ)) := by
    rw [Real.rpow_neg hz_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc |ψ (r⁻¹ • z)| * (1 + ‖z‖) ^ p
        ≤ |ψ (r⁻¹ • z)| * (max 1 rMax * (1 + ‖r⁻¹ • z‖)) ^ p := by
          gcongr
      _ = (max 1 rMax) ^ p * ((1 + ‖r⁻¹ • z‖) ^ p * |ψ (r⁻¹ • z)|) := by
          rw [mul_pow]
          ring
      _ ≤ (max 1 rMax) ^ p * (2 ^ p * S) :=
          mul_le_mul_of_nonneg_left
            (by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hdecay)
            (pow_nonneg (le_max_of_le_right (Real.rpow_nonneg (ha.trans_le hab).le _)) p)
  calc r ^ (-(Module.finrank ℝ E : ℝ)) * |ψ (r⁻¹ • z)|
      ≤ (rMin ^ Module.finrank ℝ E)⁻¹ *
          (((max 1 rMax) ^ p * (2 ^ p * S)) * (1 + ‖z‖) ^ (-(p : ℝ))) :=
        mul_le_mul hr_dim hψ_le (abs_nonneg _) (by positivity)
    _ = C * (1 + ‖z‖) ^ (-(p : ℝ)) := by
        dsimp [C]
        ring

/-- Uniform integrable domination of `|polyharmonicKernel E hm s z|` over compact time
intervals `s ∈ [a, b] ⊂ (0, ∞)`. -/
theorem exists_integrable_domination_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    ∃ w : E → ℝ, Integrable w volume ∧
      ∀ s (hs : s ∈ Set.Icc a b) (z : E),
        |polyharmonicKernel E hm (ha.trans_le hs.1) z| ≤ w z := by
  obtain ⟨w, hw_int, hw⟩ :=
    exists_integrable_domination_schwartz_rescaled (polyharmonicKernel E hm zero_lt_one) hm ha hab
  refine ⟨w, hw_int, fun s hs z ↦ ?_⟩
  have hs_pos : 0 < s := ha.trans_le hs.1
  rw [polyharmonicKernel_scaling hm hs_pos z, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hs_pos _) _)]
  exact hw s hs z

/-- Uniform integrable domination of `|Δ^m polyharmonicKernel E hm s z|` over compact time
intervals `s ∈ [a, b] ⊂ (0, ∞)`. -/
theorem exists_integrable_domination_iteratedLaplacian_polyharmonicKernel {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ w : E → ℝ, Integrable w volume ∧
      ∀ s (hs : s ∈ Set.Icc a b) (z : E),
        |InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm (ha.trans_le hs.1)) z| ≤
          w z := by
  let ψ : 𝓢(E, ℝ) := Laplacian.laplacian^[m] (polyharmonicKernel E hm zero_lt_one)
  obtain ⟨w, hw_int, hw⟩ := exists_integrable_domination_schwartz_rescaled ψ hm ha hab
  refine ⟨fun z ↦ a⁻¹ * w z, hw_int.const_mul a⁻¹, fun s hs z ↦ ?_⟩
  have hs_pos : 0 < s := ha.trans_le hs.1
  have hr_pos : 0 < s ^ (1 / (2 * m : ℝ)) := Real.rpow_pos_of_pos hs_pos _
  have hrc_pos : 0 < (s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) :=
    Real.rpow_pos_of_pos hr_pos _
  have hψ_eq :
      InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm zero_lt_one)
        ((s ^ (1 / (2 * m : ℝ)))⁻¹ • z) = ψ ((s ^ (1 / (2 * m : ℝ)))⁻¹ • z) :=
    (iterate_laplacian_schwartz_apply m (polyharmonicKernel E hm zero_lt_one) _).symm
  rw [iteratedLaplacian_polyharmonicKernel_scaling_ke hm hs_pos z, hψ_eq, abs_mul, abs_mul,
    abs_of_pos hrc_pos, abs_of_pos (inv_pos.mpr hs_pos)]
  have hs_inv : s⁻¹ ≤ a⁻¹ := inv_anti₀ ha hs.1
  have hw_nonneg : 0 ≤
      (s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) *
        |ψ ((s ^ (1 / (2 * m : ℝ)))⁻¹ • z)| :=
    mul_nonneg hrc_pos.le (abs_nonneg _)
  calc ((s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * s⁻¹) *
        |ψ ((s ^ (1 / (2 * m : ℝ)))⁻¹ • z)|
      = s⁻¹ * ((s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) *
          |ψ ((s ^ (1 / (2 * m : ℝ)))⁻¹ • z)|) := by ring
    _ ≤ a⁻¹ * w z := mul_le_mul hs_inv (hw s hs z) hw_nonneg (inv_pos.mpr ha).le

/-- Parabolic differential equation for `polyharmonicFlow`: for `t > 0`, `x ∈ E`, and bounded
strongly measurable initial data `g`, `∂_t u(t, x) = -(-1)^m Δ^m u(t, x)`. -/
theorem hasDerivAt_polyharmonicFlow {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) {t : ℝ} (ht : 0 < t)
    (x : E) :
    HasDerivAt (fun s ↦ polyharmonicFlow m hm g s x)
      (-((-1 : ℝ) ^ m *
        InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g t) x))
      t := by
  obtain ⟨w, hw_int, hw⟩ := exists_integrable_domination_iteratedLaplacian_polyharmonicKernel
    (E := E) hm (half_pos ht) (by linarith : t / 2 ≤ 3 * t / 2)
  let F : ℝ → E → ℝ := fun s y ↦
    (if hs : 0 < s then polyharmonicKernel E hm hs (x - y) else 0) * g y
  let F' : ℝ → E → ℝ := fun s y ↦
    (if hs : 0 < s then
      -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hs) (x - y))
    else 0) * g y
  have hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (F s) volume :=
    Filter.Eventually.of_forall fun s ↦ by
      by_cases hs : 0 < s
      · have heq : F s = fun y ↦ polyharmonicKernel E hm hs (x - y) * g y := by
          ext y
          simp [F, hs]
        rw [heq]
        exact (((polyharmonicKernel E hm hs).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hg
      · have heq : F s = 0 := by
          ext y
          simp [F, hs]
        rw [heq]
        exact aestronglyMeasurable_zero
  have hF_int : Integrable (F t) volume := by
    have heq : F t = fun y ↦ polyharmonicKernel E hm ht (x - y) * g y := by
      ext y
      simp [F, ht]
    rw [heq]
    exact integrable_schwartzConv_integrand hg hM x
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    let ψt : 𝓢(E, ℝ) := Laplacian.laplacian^[m] (polyharmonicKernel E hm ht)
    have heq : F' t = fun y ↦ (-((-1 : ℝ) ^ m * ψt (x - y))) * g y := by
      ext y
      simp [F', ht, ψt, iterate_laplacian_schwartz_apply]
    rw [heq]
    have hcont : Continuous (fun y : E ↦ -((-1 : ℝ) ^ m * ψt (x - y))) :=
      (continuous_const.mul (ψt.continuous.comp (continuous_const.sub continuous_id))).neg
    exact hcont.aestronglyMeasurable.mul hg
  have h_bound : ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball t (t / 2), ‖F' s y‖ ≤ w (x - y) * M := by
    refine Filter.Eventually.of_forall fun y s hs ↦ ?_
    have hdist : |s - t| < t / 2 := by simpa [Real.dist_eq] using hs
    have hs_Icc : s ∈ Set.Icc (t / 2) (3 * t / 2) :=
      ⟨by linarith [(abs_sub_lt_iff.mp hdist).2], by linarith [(abs_sub_lt_iff.mp hdist).1]⟩
    have hs_pos : 0 < s := (half_pos ht).trans_le hs_Icc.1
    dsimp only [F']
    rw [dite_eq_left hs_pos, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_pow, abs_neg,
      abs_one, one_pow, one_mul]
    exact mul_le_mul (hw s hs_Icc (x - y)) (hM y) (abs_nonneg _)
      ((abs_nonneg _).trans (hw s hs_Icc (x - y)))
  have h_diff : ∀ᵐ y ∂volume, ∀ s ∈ Metric.ball t (t / 2), HasDerivAt (F · y) (F' s y) s := by
    refine Filter.Eventually.of_forall fun y s hs ↦ ?_
    have hdist : |s - t| < t / 2 := by simpa [Real.dist_eq] using hs
    have hs_pos : 0 < s := by linarith [(abs_sub_lt_iff.mp hdist).2]
    have hd := (hasDerivAt_polyharmonicKernel_time (E := E) hm hs_pos (x - y)).mul_const (g y)
    simpa [F, F', hs_pos] using hd
  have hG := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos ht))
    hF_meas hF_int hF'_meas h_bound ((hw_int.comp_sub_left x).mul_const M) h_diff).2
  have hF'_eq : ∫ y : E, F' t y =
      -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g t) x) := by
    have heq : F' t = fun y ↦ (-((-1 : ℝ) ^ m)) *
        (InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm ht) (x - y) * g y) := by
      ext y
      simp only [F', dite_eq_left ht]
      ring
    have hflow : polyharmonicFlow m hm g t = schwartzConv (polyharmonicKernel E hm ht) g :=
      funext fun y ↦ polyharmonicFlow_of_pos hm g ht y
    rw [heq, MeasureTheory.integral_const_mul, hflow,
      iteratedLaplacian_schwartzConv_eq_integral (polyharmonicKernel E hm ht) hg hM m x]
    ring
  rw [hF'_eq] at hG
  refine hG.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t (half_pos ht)] with s hs
  have hdist : |s - t| < t / 2 := by simpa [Real.dist_eq] using hs
  have hs_pos : 0 < s := by linarith [(abs_sub_lt_iff.mp hdist).2]
  rw [polyharmonicFlow_of_pos hm g hs_pos x, schwartzConv_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [F, hs_pos]

/-- Integral evolution identity for `polyharmonicFlow` on `[t₁, t₂] ⊂ (0, ∞)`:
`u(t₂, x) - u(t₁, x) = ∫ s in t₁..t₂, -(-1)^m Δ^m u(s, x)`. -/
theorem polyharmonicFlow_sub_eq_integral {m : ℕ} (hm : 1 ≤ m) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (ht₁₂ : t₁ ≤ t₂) (x : E) :
    polyharmonicFlow m hm g t₂ x - polyharmonicFlow m hm g t₁ x =
      ∫ s in t₁..t₂,
        -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g s) x) := by
  obtain ⟨w, hw_int, hw⟩ := exists_integrable_domination_iteratedLaplacian_polyharmonicKernel
    (E := E) hm ht₁ ht₁₂
  let ψ₁ : 𝓢(E, ℝ) := Laplacian.laplacian^[m] (polyharmonicKernel E hm zero_lt_one)
  let G : ℝ → E → ℝ := fun s y ↦
    if hs : 0 < s then
      InnerProductSpace.iteratedLaplacian m (polyharmonicKernel E hm hs) (x - y) * g y
    else 0
  have hG_meas : ∀ s ∈ Set.Icc t₁ t₂, AEStronglyMeasurable (G s) volume := fun s hs ↦ by
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    let ψs : 𝓢(E, ℝ) := Laplacian.laplacian^[m] (polyharmonicKernel E hm hs_pos)
    have heq : G s = fun y ↦ ψs (x - y) * g y := by
      ext y
      simp [G, hs_pos, ψs, iterate_laplacian_schwartz_apply]
    rw [heq]
    exact ((ψs.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hg
  have hG_bound : ∀ s ∈ Set.Icc t₁ t₂, ∀ᵐ y ∂volume, ‖G s y‖ ≤ w (x - y) * M := fun s hs ↦
    Filter.Eventually.of_forall fun y ↦ by
      have hs_pos : 0 < s := ht₁.trans_le hs.1
      dsimp only [G]
      rw [dite_eq_left hs_pos, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hw s hs (x - y)) (hM y) (abs_nonneg _)
        ((abs_nonneg _).trans (hw s hs (x - y)))
  have hG_cont : ∀ᵐ y ∂volume, ContinuousOn (fun s ↦ G s y) (Set.Icc t₁ t₂) :=
    Filter.Eventually.of_forall fun y ↦ by
      let H : ℝ → ℝ := fun s ↦
        (s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ)) * s⁻¹ *
          ψ₁ ((s ^ (1 / (2 * m : ℝ)))⁻¹ • (x - y)) * g y
      have hH_cont : ContinuousOn H (Set.Icc t₁ t₂) := by
        have hid : ContinuousOn (fun s : ℝ ↦ s) (Set.Icc t₁ t₂) := continuousOn_id
        have hne : ∀ s ∈ Set.Icc t₁ t₂, s ≠ 0 := fun s hs ↦ (ht₁.trans_le hs.1).ne'
        have hr : ContinuousOn (fun s : ℝ ↦ s ^ (1 / (2 * m : ℝ))) (Set.Icc t₁ t₂) :=
          hid.rpow_const fun s hs ↦ Or.inl (hne s hs)
        have hrc : ContinuousOn (fun s : ℝ ↦
            (s ^ (1 / (2 * m : ℝ))) ^ (-(Module.finrank ℝ E : ℝ))) (Set.Icc t₁ t₂) :=
          hr.rpow_const fun s hs ↦ Or.inl (Real.rpow_pos_of_pos (ht₁.trans_le hs.1) _).ne'
        have hrinv : ContinuousOn (fun s : ℝ ↦ (s ^ (1 / (2 * m : ℝ)))⁻¹) (Set.Icc t₁ t₂) :=
          hr.inv₀ fun s hs ↦ (Real.rpow_pos_of_pos (ht₁.trans_le hs.1) _).ne'
        exact (((hrc.mul (hid.inv₀ hne)).mul
          (ψ₁.continuous.comp_continuousOn (hrinv.smul continuousOn_const))).mul
          continuousOn_const)
      refine hH_cont.congr fun s hs ↦ ?_
      have hs_pos : 0 < s := ht₁.trans_le hs.1
      dsimp only [G, H]
      rw [dite_eq_left hs_pos, iteratedLaplacian_polyharmonicKernel_scaling_ke hm hs_pos (x - y),
        iterate_laplacian_schwartz_apply]
  have hint_cont : ContinuousOn (fun s ↦ ∫ y : E, G s y) (Set.Icc t₁ t₂) :=
    MeasureTheory.continuousOn_of_dominated hG_meas hG_bound
      ((hw_int.comp_sub_left x).mul_const M) hG_cont
  have hflow_cont : ContinuousOn (fun s : ℝ ↦
      -((-1 : ℝ) ^ m * InnerProductSpace.iteratedLaplacian m (polyharmonicFlow m hm g s) x))
      (Set.Icc t₁ t₂) := by
    refine ((continuousOn_const (c := (-1 : ℝ) ^ m)).mul hint_cont).neg.congr fun s hs ↦ ?_
    have hs_pos : 0 < s := ht₁.trans_le hs.1
    have hflow : polyharmonicFlow m hm g s = schwartzConv (polyharmonicKernel E hm hs_pos) g :=
      funext fun y ↦ polyharmonicFlow_of_pos hm g hs_pos y
    rw [hflow,
      iteratedLaplacian_schwartzConv_eq_integral (polyharmonicKernel E hm hs_pos) hg hM m x]
    congr 2
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp [G, hs_pos]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ polyharmonicFlow m hm g s x) ?_
    (hflow_cont.intervalIntegrable_of_Icc ht₁₂)).symm
  intro s hs
  rw [Set.uIcc_of_le ht₁₂] at hs
  exact hasDerivAt_polyharmonicFlow hm hg hM (ht₁.trans_le hs.1) x

end TimeEquation

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` exercising the polyharmonic heat evolution
and parabolic PDE identity. -/
example :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      (∀ x, u 0 x = Real.sin (x 0)) ∧
      (∀ t > (0 : ℝ), ContDiff ℝ ∞ (u t)) ∧
      (∀ t > (0 : ℝ), ∀ x,
        HasDerivAt (fun s ↦ u s x)
          (-((-1 : ℝ) ^ 1 * InnerProductSpace.iteratedLaplacian 1 (u t) x)) t) := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (x 0)
  have hg_cont : Continuous g :=
    Real.continuous_sin.comp ((EuclideanSpace.proj (0 : Fin 1)).continuous)
  have hg_M : ∀ y, |g y| ≤ 1 := fun y ↦ Real.abs_sin_le_one (y 0)
  refine ⟨polyharmonicFlow 1 (le_refl 1) g, fun x ↦ polyharmonicFlow_zero (le_refl 1) g x,
    fun t ht ↦ contDiff_polyharmonicFlow (le_refl 1) hg_cont.aestronglyMeasurable hg_M ht,
    fun t ht x ↦ hasDerivAt_polyharmonicFlow (le_refl 1) hg_cont.aestronglyMeasurable hg_M ht x⟩

end PaperLib.PolyharmonicParabolic
