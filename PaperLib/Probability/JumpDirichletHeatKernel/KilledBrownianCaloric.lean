/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.JumpDirichletHeatKernel.ConeExteriorBoundary

import PaperLib.Probability.JumpDirichletHeatKernel.BrownianBallMoments
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# Killed Brownian Semigroup, Caloric Regularity, and Parabolic Uniqueness on Smooth Cones

For every open set `D ⊆ ℝᵈ` (`d ≥ 1`) and measurable integrable datum `f : ℝᵈ → ℝ`, this module
defines `ProbabilityTheory.killedBrownianSemigroupFn d D f t x` as
`∫ y in D, p_D(t, x, y) f(y)` (extended by `0` for `t ≤ 0`) and establishes:

1. Joint continuity on `(0, ∞) × D` (`continuousOn_killedBrownianSemigroupFn`) and uniform
   spatial decay on `[0, T]` (`exists_abs_killedBrownianSemigroupFn_le`).
2. Interior `C²` spatial regularity, time differentiability, and `(1 / 2) Δ u = ∂_t u`
   (`contDiffOn_killedBrownianSemigroupFn`, `hasDerivAt_killedBrownianSemigroupFn`,
   `laplacian_killedBrownianSemigroupFn_eq`), splitting `p_D` via Dynkin–Hunt into the Gaussian
   convolution `K_{t/2} ⋆ (D.indicator f)` minus a smooth first-exit boundary potential.
3. Parabolic uniqueness and semigroup representation on `[0, T] × closure (openConeOfSphere Ω)`
   (`eqOn_of_caloric_openConeOfSphere`, `eqOn_killedBrownianSemigroupFn_of_caloric`).

## Main declarations

* `ProbabilityTheory.killedBrownianSemigroupFn`
* `ProbabilityTheory.continuousOn_killedBrownianSemigroupFn`
* `ProbabilityTheory.exists_abs_killedBrownianSemigroupFn_le`
* `ProbabilityTheory.contDiffOn_killedBrownianSemigroupFn`
* `ProbabilityTheory.hasDerivAt_killedBrownianSemigroupFn`
* `ProbabilityTheory.laplacian_killedBrownianSemigroupFn_eq`
* `ProbabilityTheory.eqOn_of_caloric_openConeOfSphere`
* `ProbabilityTheory.eqOn_killedBrownianSemigroupFn_of_caloric`
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace ProbabilityTheory

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### Section 1: Killed Brownian Semigroup Function -/

section SemigroupDef

/-- Killed Brownian semigroup function on `D ⊆ ℝᵈ`: for `0 < t`,
`∫ y in D, stableKilledKernel d 2 D t x y * f y`, extended by `0` for `t ≤ 0`. -/
def killedBrownianSemigroupFn (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if 0 < t then ∫ y in D, stableKilledKernel d 2 D t x y * f y else 0

/-- Definitional unfolding of `killedBrownianSemigroupFn`. -/
theorem killedBrownianSemigroupFn_def (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    killedBrownianSemigroupFn d D f t x =
      if 0 < t then ∫ y in D, stableKilledKernel d 2 D t x y * f y else 0 := by
  dsimp only [killedBrownianSemigroupFn]

/-- For `0 < t`, `killedBrownianSemigroupFn d D f t x` is the killed integral over `D`. -/
@[simp]
theorem killedBrownianSemigroupFn_of_pos {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    killedBrownianSemigroupFn d D f t x = ∫ y in D, stableKilledKernel d 2 D t x y * f y := by
  simp [killedBrownianSemigroupFn_def, ht]

/-- `killedBrownianSemigroupFn` vanishes for nonpositive times `t ≤ 0`. -/
@[simp]
theorem killedBrownianSemigroupFn_of_nonpos {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {t : ℝ} (ht : t ≤ 0) (x : EuclideanSpace ℝ (Fin d)) :
    killedBrownianSemigroupFn d D f t x = 0 := by
  simp [killedBrownianSemigroupFn_def, not_lt.mpr ht]

/-- `killedBrownianSemigroupFn` vanishes outside `D`. -/
@[simp]
theorem killedBrownianSemigroupFn_of_notMem {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    killedBrownianSemigroupFn d D f t x = 0 := by
  simp [killedBrownianSemigroupFn_def, stableKilledKernel_of_notMem d 2 D t (Or.inl hx)]

end SemigroupDef

/-! ### Section 2: Joint Continuity and Cobounded Decay -/

section ContinuityAndDecay

private lemma integrable_gaussianWholeSpaceKernel {d : ℕ} {t : ℝ} (ht : 0 < t) (x : Euc d) :
    Integrable (fun y ↦ gaussianWholeSpaceKernel t x y) volume := by
  rw [show (fun y ↦ gaussianWholeSpaceKernel t x y) = fun y ↦ TauCeti.heatKernel (t / 2) (y - x)
    from funext fun y ↦ by
      rw [gaussianWholeSpaceKernel_of_pos ht, ← TauCeti.heatKernel_neg, neg_sub]]
  exact (TauCeti.integrable_heatKernel (E := Euc d) (half_pos ht)).comp_sub_right x

private lemma exp_neg_sq_div_le_inv {r t A : ℝ} (ht : 0 < t) (hA : 0 < A)
    (harg : A * (4 * t) ≤ r ^ 2) : Real.exp (-(r ^ 2 / (4 * t))) ≤ 1 / A := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hA (((le_div_iff₀ (by positivity : 0 < 4 * t)).mpr harg).trans
    (by linarith [Real.add_one_le_exp (r ^ 2 / (4 * t))]))

/-- Joint continuity of `(t, x) ↦ killedBrownianSemigroupFn d D f t x` on `(0, ∞) × D` when
`D` is open and `f` is measurable and integrable on `D`. -/
theorem continuousOn_killedBrownianSemigroupFn (d : ℕ) (_hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_int : IntegrableOn f D volume) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      killedBrownianSemigroupFn d D f q.1 q.2) (Ioi 0 ×ˢ D) := by
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩; change 0 < t₀ at ht₀
  let C : ℝ := isotropicStableKernel d 2 (t₀ / 2) 0 0
  have hc : ContinuousAt (fun q : ℝ × Euc d ↦
      ∫ y in D, stableKilledKernel d 2 D q.1 q.2 y * f y) (t₀, x₀) := by
    refine continuousAt_of_dominated (bound := fun y ↦ C * ‖f y‖)
      (Filter.Eventually.of_forall fun ⟨t, x⟩ ↦ ?_) ?_ (hf_int.norm.const_mul C) ?_
    · by_cases ht : 0 < t
      · exact ((measurable_stableKilledKernel_right zero_lt_two le_rfl hD ht x
          ).aestronglyMeasurable.restrict).mul hf_meas.restrict
      · simpa [stableKilledKernel_of_nonpos d 2 D (not_lt.mp ht) x] using
          aestronglyMeasurable_const
    · filter_upwards [(isOpen_Ioi.prod isOpen_univ).mem_nhds
        (⟨half_lt_self ht₀, trivial⟩ : (t₀, x₀) ∈ Ioi (t₀ / 2) ×ˢ Set.univ)]
        with ⟨t, x⟩ ⟨ht_half, _⟩
      refine Filter.Eventually.of_forall fun y ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg (stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)]
      exact mul_le_mul_of_nonneg_right ((stableKilledKernel_le_ambient D t x y).trans <|
        (isotropicStableKernel_le_onDiag zero_lt_two le_rfl t x y).trans <|
          isotropicStableKernel_onDiag_antitone zero_lt_two le_rfl (half_pos ht₀) ht_half.le)
        (norm_nonneg (f y))
    · filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
      have hkc := (continuousOn_stableKilledKernel (d := d) zero_lt_two le_rfl hD).continuousAt
        (x := (t₀, x₀, y)) ((isOpen_Ioi.prod (hD.prod hD)).mem_nhds ⟨ht₀, hx₀, hy⟩)
      exact (hkc.comp (x := (t₀, x₀))
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt).mul
        continuousAt_const
  exact (hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds (⟨ht₀, trivial⟩ : (t₀, x₀) ∈ Ioi (0 : ℝ) ×ˢ Set.univ))
    fun ⟨t, x⟩ ⟨ht, _⟩ ↦ killedBrownianSemigroupFn_of_pos ht x)).continuousWithinAt

/-- Uniform spatial decay on `[0, T]` for `killedBrownianSemigroupFn` when `f` is bounded on
`D` with bounded support inside `D`. -/
theorem exists_abs_killedBrownianSemigroupFn_le {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {M b : ℝ}
    (hb : 0 ≤ b) (hf_bdd : ∀ y ∈ D, |f y| ≤ M) (hf_supp : ∀ y ∈ D, b < ‖y‖ → f y = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      R ≤ ‖x‖ → |killedBrownianSemigroupFn d D f t x| ≤ ε := by
  intro ε hε; by_cases hM : M ≤ 0
  · refine ⟨1, zero_lt_one, fun t _ x _ ↦ ?_⟩
    rcases le_or_gt t 0 with ht_le | ht_pos
    · simpa [killedBrownianSemigroupFn_of_nonpos _ _ ht_le] using hε.le
    · rw [killedBrownianSemigroupFn_of_pos ht_pos, setIntegral_eq_zero_of_forall_eq_zero
        fun y hy ↦ by simp [abs_nonpos_iff.mp ((hf_bdd y hy).trans hM)], abs_zero]; exact hε.le
  · push Not at hM
    let T₁ := T + 1; let A := M * (2 : ℝ) ^ ((d : ℝ) / 2) / ε
    let R := max (2 * b + 1) (Real.sqrt (16 * T₁ * A) + 1); have hA : 0 < A := by positivity
    refine ⟨R, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun t ht x hxR ↦ ?_⟩
    rcases le_or_gt t 0 with ht_le | ht_pos
    · simpa [killedBrownianSemigroupFn_of_nonpos _ _ ht_le] using hε.le
    · rw [killedBrownianSemigroupFn_of_pos ht_pos]
      by_cases hD : IsOpen D
      · by_cases hint : IntegrableOn (fun y ↦ stableKilledKernel d 2 D t x y * f y) D volume
        · let S : Set (Euc d) := {y | R / 2 ≤ ‖y - x‖}; let g := gaussianWholeSpaceKernel t x
          have hS : MeasurableSet S :=
            (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
          let bound : Euc d → ℝ := S.indicator (fun y ↦ M * g y)
          have hint_b : Integrable bound volume :=
            ((integrable_gaussianWholeSpaceKernel ht_pos x).const_mul M).indicator hS
          have hbd_nn : ∀ y, 0 ≤ bound y := Set.indicator_nonneg fun _ _ ↦
            mul_nonneg hM.le (gaussianWholeSpaceKernel_nonneg t x _)
          have hnorm_le : ‖∫ y in D, stableKilledKernel d 2 D t x y * f y‖ ≤
              ∫ y in D, bound y := by
            refine norm_integral_le_of_norm_le hint_b.integrableOn ?_
            filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
            rw [norm_mul,
              Real.norm_of_nonneg (stableKilledKernel_nonneg zero_lt_two le_rfl D t x y)]
            by_cases hyb : b < ‖y‖
            · simpa [hf_supp y hy hyb] using hbd_nn y
            · push Not at hyb
              have hyx : R / 2 ≤ ‖y - x‖ := by
                have htri := norm_add_le (x - y) y; rw [sub_add_cancel, norm_sub_rev] at htri
                linarith [le_max_left (2 * b + 1) (Real.sqrt (16 * T₁ * A) + 1)]
              rw [show bound y = M * g y from Set.indicator_of_mem hyx _, Real.norm_eq_abs,
                mul_comm M]
              exact mul_le_mul (by simpa [isotropicStableKernel_two] using
                stableKilledKernel_le_ambient (α := 2) D t x y)
                (hf_bdd y hy) (abs_nonneg _) (gaussianWholeSpaceKernel_nonneg t x y)
          have harg : A * (4 * t) ≤ (R / 2) ^ 2 := by
            have hR_sq : 16 * T₁ * A < R ^ 2 := by
              nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 16 * T₁ * A),
                Real.sqrt_nonneg (16 * T₁ * A),
                le_max_right (2 * b + 1) (Real.sqrt (16 * T₁ * A) + 1)]
            nlinarith [ht.2, show (R / 2) ^ 2 = R ^ 2 / 4 by ring]
          exact ((Real.norm_eq_abs _).symm.trans_le (hnorm_le.trans
            ((setIntegral_le_integral hint_b (Filter.Eventually.of_forall hbd_nn)).trans_eq
              (by rw [integral_indicator hS, integral_const_mul])))).trans
            ((mul_le_mul_of_nonneg_left ((gaussianWholeSpaceKernel_tail_le ht_pos
              (by positivity) x).trans (mul_le_mul_of_nonneg_left
              (exp_neg_sq_div_le_inv ht_pos hA harg) (by positivity))) hM.le).trans_eq
              (by dsimp [A]; field_simp))
        · rw [integral_undef hint, abs_zero]; exact hε.le
      · rw [setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ by
            simp [stableKilledKernel_of_not_isOpen d 2 hD], abs_zero]; exact hε.le

end ContinuityAndDecay

/-! ### Section 3: Parabolic Smoothness and the Caloric Equation -/

section CaloricRegularity

private lemma stableExitTime_lt_ofReal_iff {d : ℕ} {α t : ℝ} (ht : 0 < t)
    {D : Set (Euc d)} {ω : StablePathSpace d} :
    stableExitTime d α D ω < ENNReal.ofReal t ↔
      stableExitTime d α D ω < ⊤ ∧ (stableExitTime d α D ω).toReal < t :=
  ⟨fun hlt ↦ ⟨lt_trans hlt ENNReal.ofReal_lt_top, ENNReal.toReal_lt_of_lt_ofReal hlt⟩,
   fun ⟨htop, hlt⟩ ↦ by
     rw [← ENNReal.ofReal_toReal htop.ne]; exact (ENNReal.ofReal_lt_ofReal_iff ht).mpr hlt⟩

private lemma stronglyMeasurable_integral_stablePathMeasure_finDim {d : ℕ} {α C : ℝ}
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {F : StablePathSpace d → G} (hF : StronglyMeasurable F) (hFb : ∀ ω, ‖F ω‖ ≤ C) :
    StronglyMeasurable (fun z : Euc d ↦ ∫ ω, F ω ∂(stablePathMeasure d α z)) := by
  let b := Module.finBasis ℝ G
  let ℓ : Fin (Module.finrank ℝ G) → (G →L[ℝ] ℝ) := fun i ↦ (b.coord i).toContinuousLinearMap
  have hbdd : ∀ i ω, ‖ℓ i (F ω)‖ ≤ ‖ℓ i‖ * max C 0 := fun i ω ↦ ((ℓ i).le_opNorm (F ω)).trans
    (mul_le_mul_of_nonneg_left ((hFb ω).trans (le_max_left C 0)) (norm_nonneg _))
  have hrep : (fun z : Euc d ↦ ∫ ω, F ω ∂(stablePathMeasure d α z)) =
      fun z ↦ ∑ i, (∫ ω, ℓ i (F ω) ∂(stablePathMeasure d α z)) • b i := by
    ext z; rw [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (b.sum_repr (F ω)).symm)]
    change (∫ ω, ∑ i, ℓ i (F ω) • b i ∂stablePathMeasure d α z) = _
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const ((‖ℓ i‖ * max C 0) * ‖b i‖)).mono'
      (((ℓ i).continuous.comp_stronglyMeasurable hF).smul_const (b i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hbdd i ω) (norm_nonneg _))]
    exact Finset.sum_congr rfl fun i _ ↦ integral_smul_const _ (b i)
  rw [hrep]; exact Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (measurable_integral_stablePathMeasure
      ((ℓ i).continuous.comp_stronglyMeasurable hF).measurable
      (hbdd i)).stronglyMeasurable.smul_const (b i)

private lemma stronglyMeasurable_indicator_comp_finDim {α G X : Type*} [MeasurableSpace α]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {U : Set X} (hU : IsOpen U) {S : Set α} (hS : MeasurableSet S)
    {φ : α → X} (hφ : Measurable φ) (hφU : ∀ a ∈ S, φ a ∈ U) {K : X → G} (hK : ContinuousOn K U) :
    StronglyMeasurable (S.indicator (fun a ↦ K (φ a))) := by
  classical
  let b := Module.finBasis ℝ G
  let ℓ : Fin (Module.finrank ℝ G) → (G →L[ℝ] ℝ) := fun i ↦ (b.coord i).toContinuousLinearMap
  rw [show S.indicator (fun a ↦ K (φ a)) =
      fun a ↦ ∑ i, (S.indicator (fun a ↦ ℓ i (K (φ a))) a) • b i by
    ext a; by_cases ha : a ∈ S
    · simp only [Set.indicator_of_mem ha]; exact (b.sum_repr (K (φ a))).symm
    · simp [Set.indicator_of_notMem ha]]
  refine Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  let kᵢ : X → ℝ := fun p ↦ if p ∈ U then ℓ i (K p) else 0
  have hkᵢ : Measurable kᵢ := measurable_of_continuousOn_isOpen hU
    (((ℓ i).continuous.comp_continuousOn hK).congr fun p hp ↦ by simp [kᵢ, hp])
    fun p hp ↦ by simp [kᵢ, hp]
  rw [show S.indicator (fun a ↦ ℓ i (K (φ a))) = S.indicator (fun a ↦ kᵢ (φ a)) from by
    ext a; by_cases ha : a ∈ S <;> simp [ha, kᵢ, hφU]]
  exact ((hkᵢ.comp hφ).indicator hS).stronglyMeasurable.smul_const (b i)

private def innerL (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] E →L[ℝ] ℝ where
  toFun := innerSL ℝ; map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp
  cont := (innerSL ℝ).continuous

private lemma continuousOn_heatKernel_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ContinuousOn (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) (Ioi (0 : ℝ) ×ˢ Set.univ) := by
  rw [show (fun p : ℝ × E ↦ TauCeti.heatKernel p.1 p.2) = fun p ↦
      (4 * Real.pi * p.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-‖p.2‖ ^ 2 / (4 * p.1))
    from funext fun p ↦ TauCeti.heatKernel_apply p.1 p.2]
  exact (ContinuousOn.rpow_const (Continuous.continuousOn (by fun_prop))
    fun p hp ↦ Or.inl (by have hp1 : 0 < p.1 := hp.1; positivity)).mul
    (Real.continuous_exp.comp_continuousOn (ContinuousOn.div
      (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
      fun p hp ↦ by have hp1 : 0 < p.1 := hp.1; positivity))

private lemma fderiv_heatKernel_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℝ) (z : E) :
    fderiv ℝ (TauCeti.heatKernel u) z = (-(2 * u)⁻¹ * TauCeti.heatKernel u z) • innerL E z := by
  by_cases hu : u = 0
  · subst hu; simp [show TauCeti.heatKernel (0 : ℝ) = fun (_ : E) ↦
      (4 * Real.pi * (0 : ℝ)) ^ (-(Module.finrank ℝ E : ℝ) / 2) from
      funext fun w ↦ by rw [TauCeti.heatKernel_apply]; simp]
  · have hnorm_sq : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (2 • innerL E z) z :=
      ((hasFDerivAt_id z).norm_sq).congr_fderiv (by ext v; simp [innerL])
    have hdiv : HasFDerivAt (fun w : E ↦ -‖w‖ ^ 2 / (4 * u)) ((-(2 * u)⁻¹) • innerL E z) z := by
      convert hnorm_sq.const_mul (-(4 * u)⁻¹) using 1
      · ext w; ring
      · ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        field_simp [hu]; ring
    have hfd := (hdiv.exp.const_mul ((4 * Real.pi * u) ^ (-(Module.finrank ℝ E : ℝ) / 2))).fderiv
    rw [show (fun w : E ↦ (4 * Real.pi * u) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖w‖ ^ 2 / (4 * u))) = TauCeti.heatKernel u from
      funext fun w ↦ (TauCeti.heatKernel_apply u w).symm] at hfd
    rw [hfd]; ext v; simp only [TauCeti.heatKernel_apply, smul_apply, smul_eq_mul]; ring

private lemma fderiv_fderiv_heatKernel_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : ℝ) (z : E) :
    fderiv ℝ (fderiv ℝ (TauCeti.heatKernel u)) z =
      (-(2 * u)⁻¹ * TauCeti.heatKernel u z) • innerL E +
        ((((2 * u)⁻¹ ^ 2 * TauCeti.heatKernel u z) • innerL E z).smulRight (innerL E z)) := by
  have hK_diff : DifferentiableAt ℝ (TauCeti.heatKernel (E := E) u) z :=
    ((TauCeti.contDiff_heatKernel (E := E) u (k := 2)).differentiable (by simp)).differentiableAt
  rw [show fderiv ℝ (TauCeti.heatKernel (E := E) u) =
      (fun w : E ↦ -(2 * u)⁻¹ * TauCeti.heatKernel (E := E) u w) • ⇑(innerL E) from
      funext fun w ↦ fderiv_heatKernel_eq (E := E) u w,
    ((hK_diff.hasFDerivAt.const_mul (-(2 * u)⁻¹)).smul (innerL E).hasFDerivAt).fderiv,
    fderiv_heatKernel_eq (E := E) u z]
  ext v w
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

private lemma continuousOn_fderiv_heatKernel_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (TauCeti.heatKernel p.1) p.2)
      (Ioi (0 : ℝ) ×ˢ Set.univ) := by
  rw [show (fun p : ℝ × E ↦ fderiv ℝ (TauCeti.heatKernel p.1) p.2) =
      fun p ↦ (-(2 * p.1)⁻¹ * TauCeti.heatKernel p.1 p.2) • innerL E p.2 from
    funext fun p ↦ fderiv_heatKernel_eq p.1 p.2]
  exact ((ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
    fun p hp ↦ by have hp1 : 0 < p.1 := hp.1; positivity).neg.mul
    continuousOn_heatKernel_prod).smul ((innerL E).continuous.comp continuous_snd).continuousOn

private lemma continuousOn_fderiv2_heatKernel_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (fderiv ℝ (TauCeti.heatKernel p.1)) p.2)
      (Ioi (0 : ℝ) ×ˢ Set.univ) := by
  rw [show (fun p : ℝ × E ↦ fderiv ℝ (fderiv ℝ (TauCeti.heatKernel p.1)) p.2) =
      fun p ↦ (-(2 * p.1)⁻¹ * TauCeti.heatKernel p.1 p.2) • innerL E +
        ((((2 * p.1)⁻¹ ^ 2 * TauCeti.heatKernel p.1 p.2) • innerL E p.2).smulRight
          (innerL E p.2)) from funext fun p ↦ fderiv_fderiv_heatKernel_eq p.1 p.2]
  have hinv : ContinuousOn (fun p : ℝ × E ↦ (2 * p.1)⁻¹) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
      fun p hp ↦ by have hp1 : 0 < p.1 := hp.1; positivity
  have h_in : ContinuousOn (fun p : ℝ × E ↦ innerL E p.2) (Ioi (0 : ℝ) ×ˢ Set.univ) :=
    ((innerL E).continuous.comp continuous_snd).continuousOn
  let sR := (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
  exact (ContinuousOn.smul (hinv.neg.mul continuousOn_heatKernel_prod) continuousOn_const).add
    (sR.comp_continuousOn
      ((((hinv.pow 2).mul continuousOn_heatKernel_prod).smul h_in).prodMk h_in))

private lemma exists_heatKernel_offDiag_decay {d : ℕ} (m : ℕ) {r T₀ : ℝ}
    (hr : 0 < r) (hT₀ : 0 < T₀) :
    ∃ B > 0, ∀ u ∈ Ioc (0 : ℝ) T₀, ∀ z : Euc d,
      r ≤ ‖z‖ → ‖iteratedFDeriv ℝ m (TauCeti.heatKernel u) z‖ ≤ B * u ^ 2 := by
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedFDeriv_heatKernel_le_rpow_mul_exp (E := Euc d) m
  let k : ℕ := d + m + 4; let C₀ : ℝ := max C 1; let e : ℝ := (k : ℝ) - ((d : ℝ) + m) / 2 - 2
  have he_nn : 0 ≤ e := by dsimp [e, k]; push_cast; linarith
  have hC₀ : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  refine ⟨C₀ * (k.factorial : ℝ) * (8 / r ^ 2) ^ k * T₀ ^ e, by positivity, fun u hu z hz ↦ ?_⟩
  have hu_pos : 0 < u := hu.1; have hbase := hC u hu_pos z
  rw [finrank_euclideanSpace_fin] at hbase
  have hexp : Real.exp (-‖z‖ ^ 2 / (8 * u)) ≤ (k.factorial : ℝ) * (8 / r ^ 2) ^ k * u ^ k := by
    have hp : (r ^ 2 / (8 * u)) ^ k / (k.factorial : ℝ) ≤ Real.exp (‖z‖ ^ 2 / (8 * u)) :=
      (Real.pow_div_factorial_le_exp _ (by positivity) k).trans (Real.exp_le_exp.mpr (by gcongr))
    rw [show -‖z‖ ^ 2 / (8 * u) = -(‖z‖ ^ 2 / (8 * u)) by ring, Real.exp_neg]
    exact (inv_anti₀ (by positivity) hp).trans_eq (by rw [div_pow, div_pow, mul_pow]; field_simp)
  have hup : u ^ (-(d + m : ℝ) / 2) * u ^ k ≤ u ^ 2 * T₀ ^ e := by
    rw [← Real.rpow_natCast u k, ← Real.rpow_add hu_pos,
      show -((d : ℝ) + m) / 2 + k = 2 + e by dsimp [e]; ring, Real.rpow_add hu_pos,
      show (u : ℝ) ^ (2 : ℝ) = u ^ (2 : ℕ) by norm_cast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu_pos.le hu.2 he_nn) (sq_nonneg u)
  exact ((hbase.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left C 1)
    (Real.rpow_nonneg hu_pos.le _)) hexp (Real.exp_pos _).le (by positivity))).trans_eq
    (by ring)).trans ((mul_le_mul_of_nonneg_left hup
      (by positivity : 0 ≤ C₀ * (k.factorial : ℝ) * (8 / r ^ 2) ^ k)).trans_eq (by ring))

private def exitLoc (d : ℕ) (D : Set (Euc d)) (ω : StablePathSpace d) : Euc d :=
  stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω

private def exitHit (d : ℕ) (D : Set (Euc d)) (ω : StablePathSpace d) (s : ℝ) : Prop :=
  stableExitTime d 2 D ω < ⊤ ∧ (stableExitTime d 2 D ω).toReal < s ∧ exitLoc d D ω ∉ D

private def exitHeat {G : Type*} [Zero G] (d : ℕ) (D : Set (Euc d))
    (K : ℝ → Euc d → G) (ω : StablePathSpace d) (s : ℝ) (x : Euc d) : G :=
  @ite _ (exitHit d D ω s) (Classical.propDecidable _)
    (K ((s - (stableExitTime d 2 D ω).toReal) / 2) (x - exitLoc d D ω)) 0

private def exitHeatT (d : ℕ) (D : Set (Euc d)) (ω : StablePathSpace d) (s : ℝ) (x : Euc d) :
    ℝ := (1 / 2 : ℝ) * TauCeti.traceL
  (exitHeat d D (fun u z ↦ fderiv ℝ (fderiv ℝ (TauCeti.heatKernel u)) z) ω s x)

private lemma exitHeat_of_hit {G : Type*} [Zero G] {d : ℕ} {D : Set (Euc d)}
    {K : ℝ → Euc d → G} {ω : StablePathSpace d} {s : ℝ} {x : Euc d} (h : exitHit d D ω s) :
    exitHeat d D K ω s x = K ((s - (stableExitTime d 2 D ω).toReal) / 2) (x - exitLoc d D ω) := by
  dsimp only [exitHeat]; split_ifs; rfl

private lemma exitHeat_of_not_hit {G : Type*} [Zero G] {d : ℕ} {D : Set (Euc d)}
    {K : ℝ → Euc d → G} {ω : StablePathSpace d} {s : ℝ} {x : Euc d} (h : ¬ exitHit d D ω s) :
    exitHeat d D K ω s x = 0 := by dsimp only [exitHeat]; split_ifs; rfl

private def exitI {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (d : ℕ)
    (D : Set (Euc d)) (K : ℝ → Euc d → G) (s : ℝ) (x y : Euc d) : G :=
  ∫ ω, exitHeat d D K ω s x ∂(stablePathMeasure d 2 y)

private def exitIT (d : ℕ) (D : Set (Euc d)) (s : ℝ) (x y : Euc d) : ℝ :=
  ∫ ω, exitHeatT d D ω s x ∂(stablePathMeasure d 2 y)

private def exitPotential (d : ℕ) (D : Set (Euc d)) (f : Euc d → ℝ) (s : ℝ) (x : Euc d) : ℝ :=
  ∫ y in D, f y • exitI d D TauCeti.heatKernel s x y

private def convHeat (d : ℕ) (D : Set (Euc d)) (f : Euc d → ℝ) (s : ℝ) (x : Euc d) : ℝ :=
  MeasureTheory.convolution (TauCeti.heatKernel (s / 2)) (D.indicator f)
    (ContinuousLinearMap.lsmul ℝ ℝ) volume x

private lemma measurable_exitLoc (d : ℕ) (D : Set (Euc d)) : Measurable (exitLoc d D) :=
  (measurable_uncurry_stablePathEval d 2).comp
    ((measurable_stableExitTime d 2 D).ennreal_toReal.prodMk measurable_id)

private lemma measurableSet_exitHit {d : ℕ} {D : Set (Euc d)} (hD : IsOpen D) (s : ℝ) :
    MeasurableSet {ω | exitHit d D ω s} :=
  ((measurable_stableExitTime d 2 D) measurableSet_Iio).inter
    ((((measurable_stableExitTime d 2 D).ennreal_toReal) measurableSet_Iio).inter
      ((measurable_exitLoc d D) hD.measurableSet.compl))

private lemma stronglyMeasurable_exitHeat {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {D : Set (Euc d)} (hD : IsOpen D) (s : ℝ)
    (x : Euc d) {K : ℝ → Euc d → G}
    (hK : ContinuousOn (fun p : ℝ × Euc d ↦ K p.1 p.2) (Ioi (0 : ℝ) ×ˢ Set.univ)) :
    StronglyMeasurable (fun ω ↦ exitHeat d D K ω s x) := by
  let S : Set (StablePathSpace d) := {ω | exitHit d D ω s}
  rw [show (fun ω ↦ exitHeat d D K ω s x) =
      S.indicator (fun ω ↦ K ((s - (stableExitTime d 2 D ω).toReal) / 2) (x - exitLoc d D ω))
    from by ext ω; by_cases hω : ω ∈ S
            · rw [Set.indicator_of_mem hω, exitHeat_of_hit hω]
            · rw [Set.indicator_of_notMem hω, exitHeat_of_not_hit hω]]
  exact stronglyMeasurable_indicator_comp_finDim (isOpen_Ioi.prod isOpen_univ)
    (measurableSet_exitHit hD s)
    (((measurable_const.sub (measurable_stableExitTime d 2 D).ennreal_toReal).div_const 2).prodMk
      (measurable_const.sub (measurable_exitLoc d D)))
    (fun ω hω ↦ ⟨mem_Ioi.mpr (by dsimp; linarith [hω.2.1]), trivial⟩) hK

private lemma dist_exitLoc_ge_of_ball_subset {d : ℕ} {D : Set (Euc d)} {x₀ x : Euc d} {r : ℝ}
    (hball : Metric.ball x₀ (2 * r) ⊆ D) (hx : x ∈ Metric.ball x₀ r) {ω : StablePathSpace d}
    (hnot : exitLoc d D ω ∉ D) : r ≤ ‖x - exitLoc d D ω‖ := by
  have h1 : 2 * r ≤ ‖exitLoc d D ω - x₀‖ := by
    rw [← dist_eq_norm, ← not_lt]; exact fun h ↦ hnot (hball h)
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h2 : ‖exitLoc d D ω - x₀‖ ≤ ‖x - exitLoc d D ω‖ + ‖x - x₀‖ := by
    rw [norm_sub_rev x]; simpa using norm_add_le (exitLoc d D ω - x) (x - x₀)
  linarith

private lemma hasFDerivAt_exitHeat {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {D : Set (Euc d)} {K : ℝ → Euc d → G} {K' : ℝ → Euc d → Euc d →L[ℝ] G}
    (hK : ∀ u z, HasFDerivAt (K u) (K' u z) z) (ω : StablePathSpace d) (s : ℝ) (x : Euc d) :
    HasFDerivAt (fun z ↦ exitHeat d D K ω s z) (exitHeat d D K' ω s x) x := by
  by_cases hω : exitHit d D ω s
  · rw [show (fun z ↦ exitHeat d D K ω s z) = fun z ↦
        K ((s - (stableExitTime d 2 D ω).toReal) / 2) (z - exitLoc d D ω) from
      funext fun _ ↦ exitHeat_of_hit hω, exitHeat_of_hit hω]
    simpa [Function.comp_def] using (hK _ _).comp x ((hasFDerivAt_id x).sub_const _)
  · rw [show (fun z ↦ exitHeat d D K ω s z) = fun _ ↦ 0 from
      funext fun _ ↦ exitHeat_of_not_hit hω, exitHeat_of_not_hit hω]; exact hasFDerivAt_const 0 x

private lemma continuousAt_exitHeat2 {d : ℕ} (D : Set (Euc d)) (ω : StablePathSpace d)
    (s : ℝ) (x : Euc d) : ContinuousAt (fun z ↦
      exitHeat d D (fun u w ↦ fderiv ℝ (fderiv ℝ (TauCeti.heatKernel u)) w) ω s z) x := by
  by_cases hω : exitHit d D ω s
  · rw [show (fun z ↦ exitHeat d D (fun u w ↦
        fderiv ℝ (fderiv ℝ (TauCeti.heatKernel u)) w) ω s z) = fun z ↦
        fderiv ℝ (fderiv ℝ (TauCeti.heatKernel ((s - (stableExitTime d 2 D ω).toReal) / 2)))
          (z - exitLoc d D ω) from funext fun _ ↦ exitHeat_of_hit hω]
    exact (continuousOn_fderiv2_heatKernel_prod.continuousAt
      (x := ((s - (stableExitTime d 2 D ω).toReal) / 2, x - exitLoc d D ω))
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨half_pos (sub_pos.mpr hω.2.1), trivial⟩)).comp
      (f := fun z ↦ ((s - (stableExitTime d 2 D ω).toReal) / 2, z - exitLoc d D ω))
      (continuousAt_const.prodMk (continuousAt_id.sub continuousAt_const))
  · rw [show (fun z ↦ exitHeat d D (fun u w ↦
        fderiv ℝ (fderiv ℝ (TauCeti.heatKernel u)) w) ω s z) = fun _ ↦ 0 from
      funext fun _ ↦ exitHeat_of_not_hit hω]; exact continuousAt_const

private lemma hasDerivAt_exitHeat0 {d : ℕ} {D : Set (Euc d)} {x₀ : Euc d} {r t₀ B₀ : ℝ}
    (hB₀_pos : 0 < B₀) (hball : Metric.ball x₀ (2 * r) ⊆ D)
    (hB₀ : ∀ u ∈ Ioc (0 : ℝ) t₀, ∀ z : Euc d, r ≤ ‖z‖ → |TauCeti.heatKernel u z| ≤ B₀ * u ^ 2)
    (ω : StablePathSpace d) {s : ℝ} (hs : s ∈ Ioo (t₀ / 2) (2 * t₀))
    {x : Euc d} (hx : x ∈ Metric.ball x₀ r) :
    HasDerivAt (fun σ ↦ exitHeat d D TauCeti.heatKernel ω σ x) (exitHeatT d D ω s x) s := by
  by_cases hbase : stableExitTime d 2 D ω < ⊤ ∧ exitLoc d D ω ∉ D
  · set τ₀ : ℝ := (stableExitTime d 2 D ω).toReal
    have hdist : r ≤ ‖x - exitLoc d D ω‖ := dist_exitLoc_ge_of_ball_subset hball hx hbase.2
    rcases lt_trichotomy s τ₀ with hs_lt | hs_eq | hs_gt
    · have hnot : ¬ exitHit d D ω s := fun h ↦ not_lt.mpr hs_lt.le h.2.1
      rw [show exitHeatT d D ω s x = 0 by simp [exitHeatT, exitHeat_of_not_hit hnot]]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (isOpen_Iio.mem_nhds hs_lt) fun _ hσ ↦ exitHeat_of_not_hit fun h ↦ not_lt.mpr hσ.le h.2.1)
    · have hnot : ¬ exitHit d D ω s := fun h ↦ by dsimp [exitHit] at h; linarith [h.2.1, hs_eq]
      rw [show exitHeatT d D ω s x = 0 by simp [exitHeatT, exitHeat_of_not_hit hnot],
        hasDerivAt_iff_tendsto_slope_zero]
      have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, ‖h⁻¹ • (exitHeat d D TauCeti.heatKernel ω (s + h) x -
          exitHeat d D TauCeti.heatKernel ω s x)‖ ≤ B₀ * |h| := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds
          (⟨by linarith [hs.1], by linarith [hs.2]⟩ : (0 : ℝ) ∈ Ioo (t₀ / 2 - s) (2 * t₀ - s)))]
          with h hh
        rw [exitHeat_of_not_hit hnot, sub_zero, smul_eq_mul, norm_mul, norm_inv,
          Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hh_pos : 0 < h
        · have hu : (s + h - τ₀) / 2 ∈ Ioc (0 : ℝ) t₀ :=
            ⟨by linarith [hs_eq], by linarith [hs.1, hs.2, hh.2, hs_eq]⟩
          rw [exitHeat_of_hit ⟨hbase.1, by linarith [hs_eq], hbase.2⟩, abs_of_pos hh_pos]
          have hk := hB₀ _ hu _ hdist
          rw [show ((s + h - τ₀) / 2) ^ 2 = h ^ 2 / 4 by rw [hs_eq]; ring] at hk
          exact (mul_le_mul_of_nonneg_left hk (by positivity)).trans (by
            rw [show h⁻¹ * (B₀ * (h ^ 2 / 4)) = B₀ * h / 4 by field_simp]
            linarith [mul_pos hB₀_pos hh_pos])
        · rw [exitHeat_of_not_hit fun hc ↦ hh_pos (by dsimp [exitHit] at hc; linarith [hc.2.1,
            hs_eq]), abs_zero, mul_zero]; positivity
      exact squeeze_zero_norm' hev (by
        simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul B₀).mono_left nhdsWithin_le_nhds)
    · have hk := (TauCeti.hasDerivAt_heatKernel (half_pos (sub_pos.mpr hs_gt))
        (x - exitLoc d D ω)).comp s (((hasDerivAt_id s).sub_const τ₀).div_const 2)
      rw [show Laplacian.laplacian (TauCeti.heatKernel ((s - τ₀) / 2) : Euc d → ℝ)
          (x - exitLoc d D ω) * (1 / 2) = exitHeatT d D ω s x by
        rw [TauCeti.laplacian_eq_traceL, exitHeatT, exitHeat_of_hit ⟨hbase.1, hs_gt, hbase.2⟩]
        simp only [τ₀]; ring] at hk
      exact hk.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hs_gt)
        fun _ hσ ↦ exitHeat_of_hit ⟨hbase.1, hσ, hbase.2⟩)
  · rw [show (fun σ ↦ exitHeat d D TauCeti.heatKernel ω σ x) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ exitHeat_of_not_hit fun h ↦ hbase ⟨h.1, h.2.2⟩, show exitHeatT d D ω s x = 0
      by simp [exitHeatT, exitHeat_of_not_hit fun h ↦ hbase ⟨h.1, h.2.2⟩]]
    exact hasDerivAt_const s (0 : ℝ)

private lemma norm_exitHeat_le {d : ℕ} {G : Type*} [NormedAddCommGroup G] {D : Set (Euc d)}
    {x₀ : Euc d} {r t₀ B : ℝ} (hB_pos : 0 < B) {K : ℝ → Euc d → G}
    (hB : ∀ u ∈ Ioc (0 : ℝ) t₀, ∀ z : Euc d, r ≤ ‖z‖ → ‖K u z‖ ≤ B * u ^ 2)
    (hball : Metric.ball x₀ (2 * r) ⊆ D) (ω : StablePathSpace d)
    {s : ℝ} (hs : s ∈ Ioo (t₀ / 2) (2 * t₀)) {x : Euc d} (hx : x ∈ Metric.ball x₀ r) :
    ‖exitHeat d D K ω s x‖ ≤ B * t₀ ^ 2 := by
  by_cases hω : exitHit d D ω s
  · have hu : (s - (stableExitTime d 2 D ω).toReal) / 2 ∈ Ioc (0 : ℝ) t₀ := by
      have hτ₀_nn : 0 ≤ (stableExitTime d 2 D ω).toReal := ENNReal.toReal_nonneg
      dsimp only [exitHit] at hω; constructor <;> linarith [hω.2.1, hs.2]
    rw [exitHeat_of_hit hω]
    exact (hB _ hu _ (dist_exitLoc_ge_of_ball_subset hball hx hω.2.2)).trans
      (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hu.1, hu.2]) hu.2) hB_pos.le)
  · rw [exitHeat_of_not_hit hω, norm_zero]; positivity

private lemma killedBrownianSemigroupFn_eq_conv_sub_exitPotential {d : ℕ}
    {D : Set (Euc d)} (hD : IsOpen D) {f : Euc d → ℝ} (hf_int : IntegrableOn f D volume)
    {s : ℝ} (hs : 0 < s) {x : Euc d} (hx : x ∈ D)
    (hint_ep : IntegrableOn (fun y ↦ f y • exitI d D TauCeti.heatKernel s x y) D volume) :
    killedBrownianSemigroupFn d D f s x = convHeat d D f s x - exitPotential d D f s x := by
  rw [killedBrownianSemigroupFn_of_pos hs]
  have hker_eq : ∀ y ∈ D, stableKilledKernel d 2 D s x y * f y =
      TauCeti.heatKernel (s / 2) (x - y) * f y - f y • exitI d D TauCeti.heatKernel s x y := by
    intro y hy
    rw [stableKilledKernel_symm zero_lt_two le_rfl hD hs x y,
      stableKilledKernel_of_mem d 2 hD hs hy hx, isotropicStableKernel_two,
      gaussianWholeSpaceKernel_of_pos hs, ← TauCeti.heatKernel_neg, neg_sub]
    have hm : MeasurableSet {ω | stableExitTime d 2 D ω < ENNReal.ofReal s} :=
      (measurable_stableExitTime d 2 D) measurableSet_Iio
    have hint_ω : (∫ ω in {ω | stableExitTime d 2 D ω < ENNReal.ofReal s},
        gaussianWholeSpaceKernel (s - (stableExitTime d 2 D ω).toReal)
          (stablePathEval d 2 (stableExitTime d 2 D ω).toReal ω) x
        ∂(stablePathMeasure d 2 y)) = exitI d D TauCeti.heatKernel s x y := by
      dsimp only [exitI]; rw [← integral_indicator hm]; refine integral_congr_ae ?_
      filter_upwards [stableExitTime_ae_eval_notMem zero_lt_two le_rfl hD y] with ω hω
      by_cases hmem : stableExitTime d 2 D ω < ENNReal.ofReal s
      · obtain ⟨htop, hlt⟩ := (stableExitTime_lt_ofReal_iff hs).mp hmem
        rw [Set.indicator_of_mem hmem, exitHeat_of_hit ⟨htop, hlt, hω htop⟩, exitLoc,
          gaussianWholeSpaceKernel_of_pos (sub_pos.mpr hlt), ← TauCeti.heatKernel_neg, neg_sub]
      · rw [Set.indicator_of_notMem hmem,
          exitHeat_of_not_hit fun h ↦ hmem ((stableExitTime_lt_ofReal_iff hs).mpr ⟨h.1, h.2.1⟩)]
    rw [hint_ω, sub_mul, smul_eq_mul, mul_comm (f y)]
  have hint_conv : IntegrableOn (fun y ↦ TauCeti.heatKernel (s / 2) (x - y) * f y) D volume :=
    (hf_int.norm.const_mul ((4 * Real.pi * (s / 2)) ^ (-(Module.finrank ℝ (Euc d) : ℝ) / 2))
      ).mono' ((((TauCeti.contDiff_heatKernel (s / 2) (k := 2)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
        hf_int.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos (half_pos hs) _).le]
        exact mul_le_mul_of_nonneg_right (TauCeti.heatKernel_le (half_pos hs) _) (norm_nonneg _))
  have hconv_eq : ∫ y in D, TauCeti.heatKernel (s / 2) (x - y) * f y = convHeat d D f s x := by
    rw [← integral_indicator hD.measurableSet]; simp_rw [Set.indicator_mul_right]
    have hsub := integral_sub_left_eq_self
      (fun y ↦ TauCeti.heatKernel (s / 2) (x - y) * D.indicator f y) volume x
    simp only [sub_sub_cancel] at hsub; rw [← hsub]; rfl
  rw [setIntegral_congr_fun hD.measurableSet hker_eq, integral_sub hint_conv hint_ep, hconv_eq]
  rfl

private lemma stronglyMeasurable_and_norm_le_exitI {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] {F : StablePathSpace d → G} {C : ℝ}
    (hF : StronglyMeasurable F) (hFb : ∀ ω, ‖F ω‖ ≤ C) :
    StronglyMeasurable (fun y : Euc d ↦ ∫ ω, F ω ∂(stablePathMeasure d 2 y)) ∧
      ∀ y, ‖∫ ω, F ω ∂(stablePathMeasure d 2 y)‖ ≤ C :=
  ⟨stronglyMeasurable_integral_stablePathMeasure_finDim hF hFb, fun y ↦ by
    simpa [MeasureTheory.probReal_univ] using norm_integral_le_of_norm_le_const
      (μ := stablePathMeasure d 2 y) (Filter.Eventually.of_forall hFb)⟩

private lemma exitI_spec {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {D : Set (Euc d)} (hD : IsOpen D) {x₀ : Euc d} {r t₀ B : ℝ}
    (hB_pos : 0 < B) {K : ℝ → Euc d → G}
    (hK : ContinuousOn (fun p : ℝ × Euc d ↦ K p.1 p.2) (Ioi (0 : ℝ) ×ˢ Set.univ))
    (hB : ∀ u ∈ Ioc (0 : ℝ) t₀, ∀ z : Euc d, r ≤ ‖z‖ → ‖K u z‖ ≤ B * u ^ 2)
    (hball : Metric.ball x₀ (2 * r) ⊆ D) {s : ℝ} (hs : s ∈ Ioo (t₀ / 2) (2 * t₀))
    {x : Euc d} (hx : x ∈ Metric.ball x₀ r) :
    (∀ ω, ‖exitHeat d D K ω s x‖ ≤ B * t₀ ^ 2) ∧
      (StronglyMeasurable (exitI d D K s x) ∧ ∀ y, ‖exitI d D K s x y‖ ≤ B * t₀ ^ 2) :=
  let hbd := fun ω ↦ norm_exitHeat_le hB_pos hB hball ω hs hx
  ⟨hbd, stronglyMeasurable_and_norm_le_exitI (stronglyMeasurable_exitHeat hD s x hK) hbd⟩

private lemma aestronglyMeasurable_smul_exitI {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {D : Set (Euc d)} {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {g : Euc d → G} (hg : StronglyMeasurable g) :
    AEStronglyMeasurable (fun y ↦ f y • g y) (volume.restrict D) :=
  hf_meas.restrict.smul hg.aestronglyMeasurable.restrict

private lemma integrableOn_smul_exitI {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {D : Set (Euc d)} {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_int : IntegrableOn f D volume)
    {g : Euc d → G} (hg : StronglyMeasurable g) {C : ℝ} (hgb : ∀ y, ‖g y‖ ≤ C) :
    IntegrableOn (fun y ↦ f y • g y) D volume :=
  (hf_int.norm.const_mul C).mono' (aestronglyMeasurable_smul_exitI hf_meas hg)
    (Filter.Eventually.of_forall fun y ↦ by
      rw [norm_smul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hgb y) (norm_nonneg _))

private lemma hasFDerivAt_exitI {d : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x₀ : Euc d} {r K₀ K₁ : ℝ} {F : StablePathSpace d → Euc d → G}
    {F' : StablePathSpace d → Euc d → (Euc d →L[ℝ] G)}
    (hFm : ∀ z, StronglyMeasurable (fun ω ↦ F ω z))
    (hF'm : ∀ z, StronglyMeasurable (fun ω ↦ F' ω z))
    (h0 : ∀ ω, ∀ x ∈ Metric.ball x₀ r, ‖F ω x‖ ≤ K₀)
    (h1 : ∀ ω, ∀ z ∈ Metric.ball x₀ r, ‖F' ω z‖ ≤ K₁) (hfd : ∀ ω z, HasFDerivAt (F ω) (F' ω z) z)
    {x : Euc d} (hx : x ∈ Metric.ball x₀ r) (y : Euc d) :
    HasFDerivAt (fun z ↦ ∫ ω, F ω z ∂(stablePathMeasure d 2 y))
      (∫ ω, F' ω x ∂(stablePathMeasure d 2 y)) x :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.isOpen_ball.mem_nhds hx)
    (F := fun z ω ↦ F ω z) (F' := fun z ω ↦ F' ω z) (bound := fun _ ↦ K₁)
    (Filter.Eventually.of_forall fun z ↦ (hFm z).aestronglyMeasurable)
    ((integrable_const K₀).mono' (hFm x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ h0 ω x hx))
    (hF'm x).aestronglyMeasurable (Filter.Eventually.of_forall fun ω z hz ↦ h1 ω z hz)
    (integrable_const K₁) (Filter.Eventually.of_forall fun ω z _ ↦ hfd ω z)

private lemma hasFDerivAt_setIntegral_smul {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {D : Set (Euc d)} {f : Euc d → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hf_int : IntegrableOn f D volume)
    {x₀ : Euc d} {r K₀ K₁ : ℝ} {I₀ : Euc d → Euc d → G} {I₁ : Euc d → Euc d → (Euc d →L[ℝ] G)}
    (hI₀ : ∀ z ∈ Metric.ball x₀ r, StronglyMeasurable (I₀ z) ∧ ∀ y, ‖I₀ z y‖ ≤ K₀)
    (hI₁ : ∀ z ∈ Metric.ball x₀ r, StronglyMeasurable (I₁ z) ∧ ∀ y, ‖I₁ z y‖ ≤ K₁)
    (hfd : ∀ z ∈ Metric.ball x₀ r, ∀ y, HasFDerivAt (fun w ↦ I₀ w y) (I₁ z y) z)
    {x : Euc d} (hx : x ∈ Metric.ball x₀ r) :
    HasFDerivAt (fun z ↦ ∫ y in D, f y • I₀ z y) (∫ y in D, f y • I₁ x y) x :=
  hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.isOpen_ball.mem_nhds hx)
    (F := fun z y ↦ f y • I₀ z y) (F' := fun z y ↦ f y • I₁ z y)
    (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        exact aestronglyMeasurable_smul_exitI hf_meas (hI₀ z hz).1)
    (integrableOn_smul_exitI hf_meas hf_int (hI₀ x hx).1 (hI₀ x hx).2)
    (aestronglyMeasurable_smul_exitI hf_meas (hI₁ x hx).1)
    (by filter_upwards with y z hz; rw [norm_smul, mul_comm K₁]
        exact mul_le_mul_of_nonneg_left ((hI₁ z hz).2 y) (norm_nonneg _))
    (hf_int.norm.const_mul K₁)
    (Filter.Eventually.of_forall fun y z hz ↦ (hfd z hz y).const_smul (f y))

private lemma contDiffOn_two_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ : E} {r : ℝ} {J₀ : E → ℝ} {J₁ : E → E →L[ℝ] ℝ} {J₂ : E → E →L[ℝ] E →L[ℝ] ℝ}
    (h0 : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt J₀ (J₁ x) x)
    (h1 : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt J₁ (J₂ x) x)
    (h2 : ContinuousOn J₂ (Metric.ball x₀ r)) : ContDiffOn ℝ 2 J₀ (Metric.ball x₀ r) := by
  have hfd1 : ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (fderiv ℝ J₀) (J₂ x) x := fun x hx ↦
    (h1 x hx).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx) fun z hz ↦ (h0 z hz).fderiv)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  refine ⟨fun x hx ↦ (h0 x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball, contDiffOn_zero]
  exact ⟨fun x hx ↦ (hfd1 x hx).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by decide), h2.congr fun x hx ↦ (hfd1 x hx).fderiv⟩

private lemma local_caloric_exitPotential {d : ℕ} {D : Set (Euc d)} (hD : IsOpen D)
    {f : Euc d → ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_int : IntegrableOn f D volume)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {x₀ : Euc d} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x₀ (2 * r) ⊆ D) :
    (∀ s ∈ Ioo (t₀ / 2) (2 * t₀), ∀ x ∈ Metric.ball x₀ r,
      IntegrableOn (fun y ↦ f y • exitI d D TauCeti.heatKernel s x y) D volume) ∧
    ContDiffOn ℝ 2 (exitPotential d D f t₀) (Metric.ball x₀ r) ∧
    HasDerivAt (fun s ↦ exitPotential d D f s x₀)
      ((1 / 2 : ℝ) * Laplacian.laplacian (exitPotential d D f t₀) x₀) t₀ := by
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_heatKernel_offDiag_decay (d := d) 0 hr ht₀
  obtain ⟨B₁, hB₁_pos, hB₁⟩ := exists_heatKernel_offDiag_decay (d := d) 1 hr ht₀
  obtain ⟨B₂, hB₂_pos, hB₂⟩ := exists_heatKernel_offDiag_decay (d := d) 2 hr ht₀
  let E := Euc d; let B := Metric.ball x₀ r; let J := Ioo (t₀ / 2) (2 * t₀)
  let K1 : ℝ → E → E →L[ℝ] ℝ := fun u z ↦ fderiv ℝ (TauCeti.heatKernel u) z
  let K2 : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ := fun u z ↦ fderiv ℝ (fderiv ℝ (TauCeti.heatKernel u)) z
  let tr : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ := TauCeti.traceL
  have hB₀' : ∀ u ∈ Ioc (0 : ℝ) t₀, ∀ z : E, r ≤ ‖z‖ → |TauCeti.heatKernel u z| ≤ B₀ * u ^ 2 :=
    fun u hu z hz ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB₀ u hu z hz
  let hsm0 s x := stronglyMeasurable_exitHeat hD s x continuousOn_heatKernel_prod
  let hsm1 s x := stronglyMeasurable_exitHeat hD s x (K := K1) continuousOn_fderiv_heatKernel_prod
  let hsm2 s x :=
    stronglyMeasurable_exitHeat hD s x (K := K2) continuousOn_fderiv2_heatKernel_prod
  have hsp0 (s : ℝ) (hs : s ∈ J) (x : E) (hx : x ∈ B) := exitI_spec hD hB₀_pos
    continuousOn_heatKernel_prod (fun u hu z hz ↦ (Real.norm_eq_abs _).trans_le (hB₀' u hu z hz))
    hball hs hx
  have hsp1 (s : ℝ) (hs : s ∈ J) (x : E) (hx : x ∈ B) := exitI_spec hD hB₁_pos
    continuousOn_fderiv_heatKernel_prod (K := K1)
    (fun u hu z hz ↦ by simpa [K1, norm_iteratedFDeriv_one] using hB₁ u hu z hz) hball hs hx
  have hsp2 (s : ℝ) (hs : s ∈ J) (x : E) (hx : x ∈ B) := exitI_spec hD hB₂_pos
    continuousOn_fderiv2_heatKernel_prod (K := K2) (fun u hu z hz ↦ by
      simpa [K2, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] using hB₂ u hu z hz)
    hball hs hx
  let Kt := (1 / 2 : ℝ) * ‖tr‖ * (B₂ * t₀ ^ 2)
  have hbdT : ∀ ω, ∀ s ∈ J, ∀ x ∈ B, ‖exitHeatT d D ω s x‖ ≤ Kt := fun ω s hs x hx ↦ by
    simp only [exitHeatT, norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left ((tr.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((hsp2 s hs x hx).1 ω) (norm_nonneg _))) (by positivity)).trans_eq (by dsimp [Kt]; ring)
  have hIT_p : ∀ s ∈ J, ∀ x ∈ B,
      StronglyMeasurable (exitIT d D s x) ∧ ∀ y, ‖exitIT d D s x y‖ ≤ Kt := fun s hs x hx ↦
    stronglyMeasurable_and_norm_le_exitI ((tr.continuous.comp_stronglyMeasurable
      (hsm2 s x)).const_mul _) (hbdT · s hs x hx)
  have hint_ep : ∀ s ∈ J, ∀ x ∈ B,
      IntegrableOn (fun y ↦ f y • exitI d D TauCeti.heatKernel s x y) D volume :=
    fun s hs x hx ↦ integrableOn_smul_exitI hf_meas hf_int (hsp0 s hs x hx).2.1
      (hsp0 s hs x hx).2.2
  have ht₀_mem : t₀ ∈ J := ⟨half_lt_self ht₀, lt_two_mul_self ht₀⟩
  have hx₀_mem : x₀ ∈ B := Metric.mem_ball_self hr
  have hI0_fd : ∀ x ∈ B, ∀ y,
      HasFDerivAt (fun z ↦ exitI d D TauCeti.heatKernel t₀ z y) (exitI d D K1 t₀ x y) x :=
    fun x hx y ↦ hasFDerivAt_exitI (hsm0 t₀) (hsm1 t₀) (fun ω z hz ↦ (hsp0 t₀ ht₀_mem z hz).1 ω)
      (fun ω z hz ↦ (hsp1 t₀ ht₀_mem z hz).1 ω) (hasFDerivAt_exitHeat (fun u z ↦
        ((TauCeti.contDiff_heatKernel u (k := 2)).differentiable (by simp) z).hasFDerivAt)
        · t₀) hx y
  have hI1_fd : ∀ x ∈ B, ∀ y,
      HasFDerivAt (fun z ↦ exitI d D K1 t₀ z y) (exitI d D K2 t₀ x y) x := fun x hx y ↦
    hasFDerivAt_exitI (hsm1 t₀) (hsm2 t₀) (fun ω z hz ↦ (hsp1 t₀ ht₀_mem z hz).1 ω)
      (fun ω z hz ↦ (hsp2 t₀ ht₀_mem z hz).1 ω) (hasFDerivAt_exitHeat (fun u z ↦
        (((TauCeti.contDiff_heatKernel u (k := 2)).contDiffAt.fderiv_right
          (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt) · t₀) hx y
  have hI2_cont : ∀ x ∈ B, ∀ y, ContinuousAt (fun z ↦ exitI d D K2 t₀ z y) x := fun x hx y ↦
    continuousAt_of_dominated (bound := fun _ ↦ B₂ * t₀ ^ 2)
      (Filter.Eventually.of_forall fun z ↦ (hsm2 t₀ z).aestronglyMeasurable)
      (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
          exact Filter.Eventually.of_forall fun ω ↦ (hsp2 t₀ ht₀_mem z hz).1 ω)
      (integrable_const _) (Filter.Eventually.of_forall fun ω ↦ continuousAt_exitHeat2 D ω t₀ x)
  have hI0_td : ∀ s ∈ J, ∀ y,
      HasDerivAt (fun σ ↦ exitI d D TauCeti.heatKernel σ x₀ y) (exitIT d D s x₀ y) s :=
    fun s hs y ↦ (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds hs)
      (F := fun σ ω ↦ exitHeat d D TauCeti.heatKernel ω σ x₀)
      (F' := fun σ ω ↦ exitHeatT d D ω σ x₀) (bound := fun _ ↦ Kt)
      (Filter.Eventually.of_forall fun σ ↦ (hsm0 σ x₀).aestronglyMeasurable)
      ((integrable_const (B₀ * t₀ ^ 2)).mono' (hsm0 s x₀).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ (hsp0 s hs x₀ hx₀_mem).1 ω))
      ((tr.continuous.comp_stronglyMeasurable (hsm2 s x₀)).const_mul _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω σ hσ ↦ hbdT ω σ hσ x₀ hx₀_mem) (integrable_const Kt)
      (Filter.Eventually.of_forall fun ω σ hσ ↦
        hasDerivAt_exitHeat0 hB₀_pos hball hB₀' ω hσ hx₀_mem)).2
  let J1 : E → E →L[ℝ] ℝ := fun x ↦ ∫ y in D, f y • exitI d D K1 t₀ x y
  let J2 : E → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ ∫ y in D, f y • exitI d D K2 t₀ x y
  have hJ0_fd : ∀ x ∈ B, HasFDerivAt (exitPotential d D f t₀) (J1 x) x := fun x hx ↦
    hasFDerivAt_setIntegral_smul hf_meas hf_int (fun z hz ↦ (hsp0 t₀ ht₀_mem z hz).2)
      (fun z hz ↦ (hsp1 t₀ ht₀_mem z hz).2) hI0_fd hx
  have hJ1_fd : ∀ x ∈ B, HasFDerivAt J1 (J2 x) x := fun x hx ↦
    hasFDerivAt_setIntegral_smul hf_meas hf_int (fun z hz ↦ (hsp1 t₀ ht₀_mem z hz).2)
      (fun z hz ↦ (hsp2 t₀ ht₀_mem z hz).2) hI1_fd hx
  have hJ2_cont : ContinuousOn J2 B := fun x hx ↦ (continuousAt_of_dominated
    (F := fun z y ↦ f y • exitI d D K2 t₀ z y) (bound := fun y ↦ (B₂ * t₀ ^ 2) * ‖f y‖)
    (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        exact aestronglyMeasurable_smul_exitI hf_meas (hsp2 t₀ ht₀_mem z hz).2.1)
    (by filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz; filter_upwards with y
        rw [norm_smul, mul_comm (B₂ * t₀ ^ 2)]
        exact mul_le_mul_of_nonneg_left ((hsp2 t₀ ht₀_mem z hz).2.2 y) (norm_nonneg _))
    (hf_int.norm.const_mul _) (Filter.Eventually.of_forall fun y ↦
      (continuousAt_const : ContinuousAt (fun _ ↦ f y) x).smul (hI2_cont x hx y))
    ).continuousWithinAt
  have hJ_td : HasDerivAt (fun s ↦ exitPotential d D f s x₀)
      (∫ y in D, f y • exitIT d D t₀ x₀ y) t₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (isOpen_Ioo.mem_nhds ht₀_mem)
      (F := fun s y ↦ f y • exitI d D TauCeti.heatKernel s x₀ y)
      (F' := fun s y ↦ f y • exitIT d D s x₀ y) (bound := fun y ↦ Kt * ‖f y‖)
      (by filter_upwards [isOpen_Ioo.mem_nhds ht₀_mem] with s hs
          exact aestronglyMeasurable_smul_exitI hf_meas (hsp0 s hs x₀ hx₀_mem).2.1)
      (hint_ep t₀ ht₀_mem x₀ hx₀_mem)
      (aestronglyMeasurable_smul_exitI hf_meas (hIT_p t₀ ht₀_mem x₀ hx₀_mem).1)
      (by filter_upwards with y s hs; rw [norm_smul, mul_comm Kt]
          exact mul_le_mul_of_nonneg_left ((hIT_p s hs x₀ hx₀_mem).2 y) (norm_nonneg _))
      (hf_int.norm.const_mul Kt)
      (Filter.Eventually.of_forall fun y s hs ↦ (hI0_td s hs y).const_smul (f y))).2
  have hlap_eq : (1 / 2 : ℝ) * Laplacian.laplacian (exitPotential d D f t₀) x₀ =
      ∫ y in D, f y • exitIT d D t₀ x₀ y := by
    rw [TauCeti.laplacian_eq_traceL, ((hJ1_fd x₀ hx₀_mem).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hx₀_mem)
        fun x hx ↦ (hJ0_fd x hx).fderiv)).fderiv]; dsimp only [J2]
    rw [← tr.integral_comp_comm (integrableOn_smul_exitI hf_meas hf_int
      (hsp2 t₀ ht₀_mem x₀ hx₀_mem).2.1 (hsp2 t₀ ht₀_mem x₀ hx₀_mem).2.2), ← integral_const_mul]
    refine setIntegral_congr_fun hD.measurableSet fun y _ ↦ ?_
    rw [map_smul, show exitIT d D t₀ x₀ y = (1 / 2 : ℝ) * tr (exitI d D K2 t₀ x₀ y) from by
      dsimp only [exitIT, exitHeatT, exitI]
      rw [integral_const_mul, tr.integral_comp_comm ((integrable_const (B₂ * t₀ ^ 2)).mono'
        (hsm2 t₀ x₀).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ (hsp2 t₀ ht₀_mem x₀ hx₀_mem).1 ω))],
      smul_eq_mul, smul_eq_mul]; ring
  rw [← hlap_eq] at hJ_td; exact ⟨hint_ep, contDiffOn_two_ball hJ0_fd hJ1_fd hJ2_cont, hJ_td⟩

private lemma convHeat_caloric {d : ℕ} {D : Set (Euc d)} {f : Euc d → ℝ}
    {M : ℝ} (hf_bdd : ∀ y ∈ D, |f y| ≤ M)
    {t : ℝ} (ht : 0 < t) (x : Euc d) :
    ContDiff ℝ 2 (convHeat d D f t) ∧ HasDerivAt (fun s ↦ convHeat d D f s x)
      ((1 / 2 : ℝ) * Laplacian.laplacian (convHeat d D f t) x) t := by
  have hg_bdd : ∀ᵐ y, ‖D.indicator f y‖ ≤ max M 0 := Filter.Eventually.of_forall fun y ↦ by
    by_cases hy : y ∈ D
    · simpa [hy, Real.norm_eq_abs] using (hf_bdd y hy).trans (le_max_left M 0)
    · simp [hy]
  have h1 := (TauCeti.hasDerivAt_heatKernel_convolution (half_pos ht) hg_bdd x).comp t
    ((hasDerivAt_id t).div_const 2)
  change HasDerivAt (fun s ↦ convHeat d D f s x)
    (Laplacian.laplacian (convHeat d D f t) x * (1 / 2)) t at h1
  exact ⟨(TauCeti.contDiff_heatKernel_convolution (half_pos ht) hg_bdd).of_le (by simp),
    by rwa [mul_comm] at h1⟩

private lemma killedBrownianSemigroupFn_local_caloric {d : ℕ} {D : Set (Euc d)} (hD : IsOpen D)
    {f : Euc d → ℝ} {M : ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ y ∈ D, |f y| ≤ M) (hf_int : IntegrableOn f D volume)
    {t : ℝ} (ht : 0 < t) {x : Euc d} (hx : x ∈ D) :
    ContDiffAt ℝ 2 (killedBrownianSemigroupFn d D f t) x ∧
    HasDerivAt (fun s ↦ killedBrownianSemigroupFn d D f s x)
      ((1 / 2 : ℝ) * Laplacian.laplacian (killedBrownianSemigroupFn d D f t) x) t := by
  obtain ⟨R, hR, hball_R⟩ := Metric.isOpen_iff.mp hD x hx
  let r : ℝ := R / 2; have hr : 0 < r := half_pos hR
  have hball : Metric.ball x (2 * r) ⊆ D := by dsimp [r]; rwa [mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨hint_ep, hJ_cd, hJ_td⟩ := local_caloric_exitPotential hD hf_meas hf_int ht hr hball
  obtain ⟨hconv_cd, hconv_td⟩ := convHeat_caloric hf_bdd ht x
  have ht_mem : t ∈ Ioo (t / 2) (2 * t) := ⟨half_lt_self ht, lt_two_mul_self ht⟩
  have hbx : Metric.ball x r ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)
  have heq_x : killedBrownianSemigroupFn d D f t =ᶠ[𝓝 x]
      fun z ↦ convHeat d D f t z - exitPotential d D f t z :=
    Filter.eventuallyEq_of_mem hbx fun z hz ↦ killedBrownianSemigroupFn_eq_conv_sub_exitPotential
      hD hf_int ht (hball (Metric.ball_subset_ball (by linarith) hz)) (hint_ep t ht_mem z hz)
  have heq_t : (fun s ↦ killedBrownianSemigroupFn d D f s x) =ᶠ[𝓝 t]
      fun s ↦ convHeat d D f s x - exitPotential d D f s x :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht_mem) fun s hs ↦
      killedBrownianSemigroupFn_eq_conv_sub_exitPotential hD hf_int
        (lt_trans (half_pos ht) hs.1) hx (hint_ep s hs x (Metric.mem_ball_self hr))
  refine ⟨((hconv_cd.contDiffOn.sub hJ_cd).contDiffAt hbx).congr_of_eventuallyEq heq_x, ?_⟩
  have hlap := ((InnerProductSpace.laplacian_congr_nhds heq_x).eq_of_nhds).trans
    (hconv_cd.contDiffAt.laplacian_sub (hJ_cd.contDiffAt hbx))
  rw [hlap, mul_sub]; exact (hconv_td.sub hJ_td).congr_of_eventuallyEq heq_t

/-- For bounded integrable `f` on an open set `D`, `x ↦ killedBrownianSemigroupFn d D f t x`
is `C²` on `D` for every `t > 0`. -/
theorem contDiffOn_killedBrownianSemigroupFn (d : ℕ) (_hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y ∈ D, |f y| ≤ M)
    (hf_int : IntegrableOn f D volume) {t : ℝ} (ht : 0 < t) :
    ContDiffOn ℝ 2 (killedBrownianSemigroupFn d D f t) D :=
  (IsOpen.contDiffOn_iff hD).mpr fun _ hx ↦
    (killedBrownianSemigroupFn_local_caloric hD hf_meas hf_bdd hf_int ht hx).1

/-- For bounded integrable `f` on an open set `D`, `s ↦ killedBrownianSemigroupFn d D f s x` is
differentiable at every `t > 0` and `x ∈ D`. -/
theorem hasDerivAt_killedBrownianSemigroupFn (d : ℕ) (_hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y ∈ D, |f y| ≤ M)
    (hf_int : IntegrableOn f D volume) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    HasDerivAt (fun s ↦ killedBrownianSemigroupFn d D f s x)
      (deriv (fun s ↦ killedBrownianSemigroupFn d D f s x) t) t :=
  (killedBrownianSemigroupFn_local_caloric
    hD hf_meas hf_bdd hf_int ht hx).2.differentiableAt.hasDerivAt

/-- Caloric heat equation `(1 / 2) * Δ (killedBrownianSemigroupFn d D f t) x = ∂_t u(t, x)`
for `t > 0` and `x ∈ D` when `f` is bounded and integrable on `D`. -/
theorem laplacian_killedBrownianSemigroupFn_eq (d : ℕ) (_hd : 1 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M : ℝ} (hf_meas : AEStronglyMeasurable f volume) (hf_bdd : ∀ y ∈ D, |f y| ≤ M)
    (hf_int : IntegrableOn f D volume) {t : ℝ} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    (1 / 2 : ℝ) * Laplacian.laplacian (killedBrownianSemigroupFn d D f t) x =
      deriv (fun s ↦ killedBrownianSemigroupFn d D f s x) t :=
  (killedBrownianSemigroupFn_local_caloric hD hf_meas hf_bdd hf_int ht hx).2.deriv.symm

end CaloricRegularity

/-! ### Section 4: Parabolic Uniqueness on Smooth Open Cones -/

section CaloricUniqueness

open TauCeti.Manifold in
private lemma le_of_caloric_openConeOfSphere {d n : ℕ} [Fact (Module.finrank ℝ (Euc d) = n + 1)]
    {Ω : Set (Metric.sphere (0 : Euc d) 1)} (hΩ : IsSmoothSphereDomain n Ω) {T : ℝ} (_hT : 0 < T)
    {u v : ℝ → Euc d → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ closure (openConeOfSphere Ω)))
    (hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ closure (openConeOfSphere Ω)))
    (hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ openConeOfSphere Ω → ContDiffAt ℝ 2 (u t) x)
    (hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ openConeOfSphere Ω → ContDiffAt ℝ 2 (v t) x)
    (hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ openConeOfSphere Ω →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ openConeOfSphere Ω →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hu_pde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ openConeOfSphere Ω →
      (1 / 2 : ℝ) * Laplacian.laplacian (u t) x = deriv (fun s ↦ u s x) t)
    (hv_pde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ openConeOfSphere Ω →
      (1 / 2 : ℝ) * Laplacian.laplacian (v t) x = deriv (fun s ↦ v s x) t)
    (hinit : ∀ ⦃x⦄, x ∈ closure (openConeOfSphere Ω) → u 0 x ≤ v 0 x)
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier (openConeOfSphere Ω) → u t x ≤ v t x)
    (hu_inf : ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 T, ∀ x : Euc d, R ≤ ‖x‖ → |u t x| ≤ ε)
    (hv_inf : ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 T, ∀ x : Euc d, R ≤ ‖x‖ → |v t x| ≤ ε) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ closure (openConeOfSphere Ω) → u t x ≤ v t x := by
  let K := openConeOfSphere Ω; have hK_open := isOpen_openConeOfSphere hΩ.isOpen
  intro t₀ ht₀ x₀ hx₀; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨R₁, _, hu_R⟩ := hu_inf (ε / 2) (half_pos hε)
  obtain ⟨R₂, _, hv_R⟩ := hv_inf (ε / 2) (half_pos hε)
  let R := max (max R₁ R₂) (‖x₀‖ + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let B := closure K ∩ Metric.closedBall (0 : Euc d) R
  have hB_int : interior B = K ∩ Metric.ball 0 R := by
    rw [interior_inter, interior_closure_openConeOfSphere hΩ, interior_closedBall 0 hR_pos.ne']
  have hτ_oo : ∀ ⦃τ⦄, τ ∈ Ioo 0 (T / 2) → 2 * τ ∈ Ioo 0 T :=
    fun _ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hB_mem : ∀ ⦃x⦄, x ∈ interior B → x ∈ K := fun _ hx ↦ by rw [hB_int] at hx; exact hx.1
  let u₁ := fun τ x ↦ u (2 * τ) x; let v₁ := fun τ x ↦ v (2 * τ) x + ε
  have hfc : ContinuousOn (fun q : ℝ × Euc d ↦ (2 * q.1, q.2)) (Icc 0 (T / 2) ×ˢ B) :=
    ((continuous_const.mul continuous_fst).prodMk continuous_snd).continuousOn
  have hscale : MapsTo (fun q : ℝ × Euc d ↦ (2 * q.1, q.2)) (Icc 0 (T / 2) ×ˢ B)
      (Icc 0 T ×ˢ closure K) := fun _ ⟨hτ, hx⟩ ↦ ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hx.1⟩
  simpa [u₁, v₁, mul_div_cancel₀ t₀ two_ne_zero] using
    TauCeti.le_of_deriv_sub_laplacian_le_of_le_parabolicBoundary
      ((isCompact_closedBall 0 R).inter_left isClosed_closure) (T := T / 2) (u := u₁) (v := v₁)
      (hu_cont.comp hfc hscale) ((hv_cont.comp hfc hscale).add continuousOn_const)
      (fun _ hτ _ hx ↦ hu_cd (hτ_oo hτ) (hB_mem hx))
      (fun _ hτ _ hx ↦ (hv_cd (hτ_oo hτ) (hB_mem hx)).add contDiffAt_const)
      (fun τ hτ _ hx ↦ (hu_diff (hτ_oo hτ) (hB_mem hx)).comp τ (differentiableAt_id.const_mul 2))
      (fun τ hτ _ hx ↦ ((hv_diff (hτ_oo hτ) (hB_mem hx)).comp τ
        (differentiableAt_id.const_mul 2)).add (differentiableAt_const ε))
      (fun τ hτ x hx ↦ by
        have hτ2 := hτ_oo hτ; have hxK := hB_mem hx
        have hdu := ((hu_diff hτ2 hxK).hasDerivAt.comp τ ((hasDerivAt_id τ).const_mul 2)).deriv
        have hdv := (((hv_diff hτ2 hxK).hasDerivAt.comp τ
          ((hasDerivAt_id τ).const_mul 2)).add_const ε).deriv
        have hlap : laplacian (fun z ↦ v (2 * τ) z + ε) x = laplacian (v (2 * τ)) x := by
          rw [show (fun z ↦ v (2 * τ) z + ε) = v (2 * τ) + fun _ ↦ ε from rfl,
            (hv_cd hτ2 hxK).laplacian_add contDiffAt_const]
          simp only [laplacian_const, Pi.zero_apply, add_zero]
        simp only [Function.comp_def, mul_one] at hdu hdv
        dsimp only [u₁, v₁]; linarith [hu_pde hτ2 hxK, hv_pde hτ2 hxK])
      (fun x hx ↦ by simp only [u₁, v₁, mul_zero]; linarith [hinit hx.1])
      (fun τ hτ x hx ↦ by
        have hx_mem : x ∈ B := (isClosed_closure.inter isClosed_closedBall).closure_subset hx.1
        have hτ2 : 2 * τ ∈ Icc 0 T := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
        by_cases hxK : x ∈ K
        · have hx_ge : R ≤ ‖x‖ :=
            not_lt.mp fun hlt ↦ hx.2 (hB_int ▸ ⟨hxK, mem_ball_zero_iff.mpr hlt⟩)
          dsimp only [u₁, v₁]
          linarith [(abs_le.mp (hu_R _ hτ2 x ((le_max_left _ _).trans
            ((le_max_left _ _).trans hx_ge)))).2, (abs_le.mp (hv_R _ hτ2 x ((le_max_right _ _
            ).trans ((le_max_left _ _).trans hx_ge)))).1]
        · dsimp only [u₁, v₁]; linarith [hlat hτ2 ⟨hx_mem.1, by rwa [hK_open.interior_eq]⟩])
      (t := t₀ / 2) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
      ⟨hx₀, mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_right zero_le_one).trans
        (le_max_right _ _))⟩

/-- Parabolic uniqueness on `[0, T] × closure (openConeOfSphere Ω)`: any two functions satisfying
`(1 / 2) * Δ u = ∂_t u` on `(0, T) × openConeOfSphere Ω`, equal on the parabolic boundary, and
vanishing uniformly at infinity coincide on `[0, T] × closure (openConeOfSphere Ω)`. -/
theorem eqOn_of_caloric_openConeOfSphere {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) {T : ℝ} (hT : 0 < T)
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Icc 0 T ×ˢ closure (TauCeti.Manifold.openConeOfSphere Ω)))
    (hv_cont : ContinuousOn (Function.uncurry v)
      (Icc 0 T ×ˢ closure (TauCeti.Manifold.openConeOfSphere Ω)))
    (hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      ContDiffAt ℝ 2 (u t) x)
    (hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      ContDiffAt ℝ 2 (v t) x)
    (hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hv_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hu_pde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      (1 / 2 : ℝ) * Laplacian.laplacian (u t) x = deriv (fun s ↦ u s x) t)
    (hv_pde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      (1 / 2 : ℝ) * Laplacian.laplacian (v t) x = deriv (fun s ↦ v s x) t)
    (hinit : Set.EqOn (u 0) (v 0) (closure (TauCeti.Manifold.openConeOfSphere Ω)))
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier (TauCeti.Manifold.openConeOfSphere Ω) →
      u t x = v t x)
    (hu_inf : ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      R ≤ ‖x‖ → |u t x| ≤ ε)
    (hv_inf : ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      R ≤ ‖x‖ → |v t x| ≤ ε) :
    Set.EqOn (Function.uncurry u) (Function.uncurry v)
      (Icc 0 T ×ˢ closure (TauCeti.Manifold.openConeOfSphere Ω)) :=
  fun ⟨_, _⟩ ⟨ht, hx⟩ ↦ le_antisymm
    (le_of_caloric_openConeOfSphere hΩ hT hu_cont hv_cont hu_cd hv_cd hu_diff hv_diff hu_pde
      hv_pde (fun _ hy ↦ (hinit hy).le) (fun _ hs _ hy ↦ (hlat hs hy).le) hu_inf hv_inf ht hx)
    (le_of_caloric_openConeOfSphere hΩ hT hv_cont hu_cont hv_cd hu_cd hv_diff hu_diff hv_pde
      hu_pde (fun _ hy ↦ (hinit hy).ge) (fun _ hs _ hy ↦ (hlat hs hy).ge) hv_inf hu_inf ht hx)

private lemma abs_killedSemigroup_le_mul_survivalProb {d : ℕ} (hd : 1 ≤ d) {K : Set (Euc d)}
    (hK : IsOpen K) {f : Euc d → ℝ} {M₀ : ℝ} (hf_bd : ∀ y, |f y| ≤ M₀) {t : ℝ} (ht : 0 < t)
    (x : Euc d) :
    |killedBrownianSemigroupFn d K f t x| ≤
      M₀ * survivalProb (stableKilledKernel d 2 K) K t x volume := by
  have hpK := (isConservativeKilledHeatKernelFamily_canonical hd zero_lt_two le_rfl
    ).isSymmetricSubMarkovDensity hK
  rw [killedBrownianSemigroupFn_of_pos ht, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hpK.integrableOn_set ht x K).const_mul M₀)
    (Filter.Eventually.of_forall fun y ↦ ?_)).trans_eq
    (by rw [integral_const_mul, ← survivalProb_apply])
  have hn := stableKilledKernel_nonneg zero_lt_two le_rfl K t x y
  rw [norm_mul, Real.norm_of_nonneg hn, Real.norm_eq_abs, mul_comm M₀]
  exact mul_le_mul_of_nonneg_left (hf_bd y) hn

private lemma continuousWithinAt_killedBrownianSemigroup_zero {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Euc d)} (hK_open : IsOpen K) {T : ℝ} {f : Euc d → ℝ} (hf_cont : Continuous f)
    (hf_supp : HasCompactSupport f) (hf_zero : ∀ x ∉ K, f x = 0) {x₀ : Euc d} :
    ContinuousWithinAt (fun q : ℝ × Euc d ↦
      if 0 < q.1 then killedBrownianSemigroupFn d K f q.1 q.2 else f q.2)
      (Icc 0 T ×ˢ closure K) (0, x₀) := by
  obtain ⟨M, hM_bd⟩ := hf_supp.exists_bound_of_continuous hf_cont
  let M₀ := max M 0; have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hf_bd : ∀ y, |f y| ≤ M₀ := fun y ↦ (hM_bd y).trans (le_max_left M 0)
  have hpK := (isConservativeKilledHeatKernelFamily_canonical hd zero_lt_two le_rfl
    ).isSymmetricSubMarkovDensity hK_open
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x₀)) (ε / 4) (by linarith)
  obtain ⟨δ, hδ_pos, hδ_le, hδ_sub⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ (x₀ ∈ K → Metric.ball x₀ δ ⊆ K) := by
    by_cases hx₀K : x₀ ∈ K
    · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.mp hK_open x₀ hx₀K
      exact ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁, min_le_left _ _,
        fun _ ↦ (Metric.ball_subset_ball (min_le_right _ _)).trans hb₁⟩
    · exact ⟨δ₀, hδ₀_pos, le_rfl, fun h ↦ absurd h hx₀K⟩
  let r := δ / 2; let C_d := (2 : ℝ) ^ ((d : ℝ) / 2); let A := 8 * (M₀ + 1) * C_d / ε
  let t_tail := r ^ 2 / (4 * A)
  have hr : 0 < r := half_pos hδ_pos; have hA_pos : 0 < A := by positivity
  obtain ⟨t_exit, ht_exit_pos, ht_exit⟩ := exists_small_ball_exitTime_le (d := d) zero_lt_two
    le_rfl hr (by positivity : 0 < ε / (4 * (M₀ + 1)))
  refine ⟨min r (min t_tail t_exit), lt_min hr (lt_min (by positivity) ht_exit_pos), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  have hdist_t : dist t 0 < min t_tail t_exit :=
    (le_max_left _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hdist_x : dist x x₀ < r := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hdist_xδ : dist x x₀ < δ := lt_of_lt_of_le hdist_x (by dsimp [r]; linarith)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa [Real.dist_eq] using (hδ₀ (lt_of_lt_of_le hdist_xδ hδ_le)).trans (by linarith)
  · change 0 < t at ht_pos; rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist_t
    simp only [Real.dist_eq, ht_pos, ite_true, lt_irrefl, ite_false]
    by_cases hxK : x ∈ K
    · let p := stableKilledKernel d 2 K t x; let g := gaussianWholeSpaceKernel t x
      rw [killedBrownianSemigroupFn_of_pos ht_pos]
      have hint_ker := hpK.integrableOn_set ht_pos x K
      have hpn := stableKilledKernel_nonneg zero_lt_two le_rfl K t x
      have hint_prod : IntegrableOn (fun y ↦ p y * f y) K volume := (hint_ker.const_mul M₀).mono'
        (((measurable_stableKilledKernel_right zero_lt_two le_rfl hK_open ht_pos x
          ).aestronglyMeasurable.restrict).mul hf_cont.aestronglyMeasurable.restrict)
        (Filter.Eventually.of_forall fun y ↦ by
          rw [norm_mul, Real.norm_of_nonneg (hpn y), Real.norm_eq_abs, mul_comm M₀]
          exact mul_le_mul_of_nonneg_left (hf_bd y) (hpn y))
      have hsub := integral_sub hint_prod (hint_ker.mul_const (f x₀))
      rw [show (fun y ↦ p y * f y - p y * f x₀) = fun y ↦ p y * (f y - f x₀) from
        funext fun _ ↦ by ring, integral_mul_const, ← survivalProb_apply] at hsub
      let S : Set (Euc d) := {y | r ≤ ‖y - x‖}
      have hS : MeasurableSet S :=
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
      have hint_g := integrable_gaussianWholeSpaceKernel ht_pos x
      have hg_nn : ∀ y, 0 ≤ S.indicator g y :=
        Set.indicator_nonneg fun _ _ ↦ gaussianWholeSpaceKernel_nonneg t x _
      let bound : Euc d → ℝ := fun y ↦ (ε / 4) * p y + (2 * M₀) * S.indicator g y
      have hnorm_le : ‖∫ y in K, p y * (f y - f x₀)‖ ≤ ∫ y in K, bound y := by
        refine norm_integral_le_of_norm_le ((hint_ker.const_mul _).add
          ((hint_g.indicator hS).const_mul _).integrableOn)
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (hpn y), Real.norm_eq_abs]
        by_cases hyr : ‖y - x‖ < r
        · have hyx₀ : dist y x₀ < δ₀ := (dist_triangle y x x₀).trans_lt
            (by rw [← dist_eq_norm] at hyr; dsimp [r] at hyr hdist_x; linarith)
          have h1 :=
            mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (hδ₀ hyx₀).le) (hpn y)
          dsimp only [bound]; linarith [mul_nonneg (by positivity : 0 ≤ 2 * M₀) (hg_nn y)]
        · push Not at hyr
          have h2 := (mul_le_mul (by simpa [isotropicStableKernel_two] using
            stableKilledKernel_le_ambient (α := 2) K t x y)
            (show |f y - f x₀| ≤ 2 * M₀ from
              (abs_sub (f y) (f x₀)).trans (by linarith [hf_bd y, hf_bd x₀]))
            (abs_nonneg _) (gaussianWholeSpaceKernel_nonneg t x y)).trans_eq (mul_comm _ _)
          simp only [bound, Set.indicator_of_mem (show y ∈ S from hyr)]
          linarith [mul_nonneg (by linarith : 0 ≤ ε / 4) (hpn y)]
      have hfin2 : (2 * M₀) * ∫ y in S, g y ≤ ε / 4 := by
        have harg : A * (4 * t) ≤ r ^ 2 := by
          nlinarith [hdist_t.trans_le (min_le_left _ _),
            (show A * (4 * t_tail) = r ^ 2 by dsimp [t_tail]; field_simp)]
        have h1 := (gaussianWholeSpaceKernel_tail_le ht_pos hr.le x).trans
          (mul_le_mul_of_nonneg_left (exp_neg_sq_div_le_inv ht_pos hA_pos harg) (by positivity))
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
          ((mul_le_mul_of_nonneg_right (show 2 * M₀ ≤ 2 * (M₀ + 1) by linarith)
            (by positivity)).trans_eq (by dsimp [A, C_d]; field_simp; ring))
      have hterm1 : |∫ y in K, p y * (f y - f x₀)| ≤ ε / 2 := by
        have h1 := (Real.norm_eq_abs _).symm.trans_le hnorm_le
        rw [integral_add (hint_ker.const_mul _) ((hint_g.indicator hS).const_mul _).integrableOn,
          integral_const_mul, ← survivalProb_apply, integral_const_mul] at h1
        have h2 := add_le_add (mul_le_mul_of_nonneg_left (hpK.survivalProb_le_one ht_pos x)
          (by positivity : 0 ≤ ε / 4)) (mul_le_mul_of_nonneg_left ((setIntegral_le_integral
          (s := K) (hint_g.indicator hS) (Filter.Eventually.of_forall hg_nn)).trans_eq
          (integral_indicator hS)) (by positivity : 0 ≤ 2 * M₀))
        linarith [h1, h2, hfin2]
      have hterm2 :
          |f x₀ * (survivalProb (stableKilledKernel d 2 K) K t x volume - 1)| ≤ ε / 4 := by
        by_cases hx₀K : x₀ ∈ K
        · have hball_xr : Metric.ball x r ⊆ K := fun z hz ↦ hδ_sub hx₀K <| (dist_triangle z x x₀
            ).trans_lt (by rw [Metric.mem_ball] at hz; dsimp [r] at *; linarith)
          have hprob_lt : 1 - survivalProb (stableKilledKernel d 2 K) K t x volume <
              ε / (4 * (M₀ + 1)) := by
            have hm : MeasurableSet {ω | stableExitTime d 2 K ω ≤ ENNReal.ofReal t} :=
              (measurable_stableExitTime d 2 K) measurableSet_Iic
            rw [← (isIsotropicStableExitProcess_canonical hd zero_lt_two
                le_rfl).prob_exitTime_gt_eq_survivalProb hK_open ht_pos x,
              show ({ω | ENNReal.ofReal t < stableExitTime d 2 K ω} : Set (StablePathSpace d)) =
                {ω | stableExitTime d 2 K ω ≤ ENNReal.ofReal t}ᶜ from by ext ω; simp,
              MeasureTheory.measureReal_compl hm, MeasureTheory.probReal_univ, sub_sub_cancel]
            exact ((measureReal_mono fun ω hω ↦ le_trans hω
              (ENNReal.ofReal_le_ofReal (hdist_t.trans_le (min_le_right _ _)).le)).trans
              (stablePathMeasure_exitTime_le_of_ball_subset zero_lt_two le_rfl hK_open
                hball_xr)).trans_lt ht_exit
          have h0_le := sub_nonneg.mpr (hpK.survivalProb_le_one ht_pos x)
          rw [abs_mul, ← abs_neg (_ - 1), neg_sub, abs_of_nonneg h0_le]
          exact (mul_le_mul (show |f x₀| ≤ M₀ + 1 by linarith [hf_bd x₀]) hprob_lt.le h0_le
            (by positivity)).trans_eq (by field_simp [show M₀ + 1 ≠ 0 by positivity])
        · rw [hf_zero x₀ hx₀K, zero_mul, abs_zero]; exact div_nonneg hε.le zero_le_four
      rw [show (∫ y in K, p y * f y) - f x₀ = (∫ y in K, p y * (f y - f x₀)) +
        f x₀ * (survivalProb (stableKilledKernel d 2 K) K t x volume - 1) by linarith]
      exact (abs_add_le _ _).trans_lt (by linarith)
    · have hx₀_not : x₀ ∉ K := fun hx₀K ↦ hxK (hδ_sub hx₀K (mem_ball.mpr hdist_xδ))
      simpa [killedBrownianSemigroupFn_of_notMem _ _ _ hxK, hf_zero x₀ hx₀_not] using hε

open TauCeti.Manifold in
private lemma continuousOn_killedBrownianSemigroup_closure {d n : ℕ}
    [Fact (Module.finrank ℝ (Euc d) = n + 1)] {Ω : Set (Metric.sphere (0 : Euc d) 1)}
    (hΩ : IsSmoothSphereDomain n Ω) {T : ℝ} (_hT : 0 < T) {f : Euc d → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_zero : ∀ x ∉ openConeOfSphere Ω, f x = 0) :
    ContinuousOn (fun q : ℝ × Euc d ↦
      if 0 < q.1 then killedBrownianSemigroupFn d (openConeOfSphere Ω) f q.1 q.2 else f q.2)
      (Icc 0 T ×ˢ closure (openConeOfSphere Ω)) := by
  let K := openConeOfSphere Ω; have hK_open : IsOpen K := isOpen_openConeOfSphere hΩ.isOpen
  have hd : 1 ≤ d := by
    linarith [show d = n + 1 by simpa using Fact.out (p := Module.finrank ℝ (Euc d) = n + 1)]
  obtain ⟨M, hM_bd⟩ := hf_supp.exists_bound_of_continuous hf_cont
  let M₀ := max M 0; have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hf_bd : ∀ y, |f y| ≤ M₀ := fun y ↦ (hM_bd y).trans (le_max_left M 0)
  have hf_int : IntegrableOn f K volume :=
    (hf_cont.integrable_of_hasCompactSupport hf_supp).integrableOn
  have hpK := (isConservativeKilledHeatKernelFamily_canonical hd zero_lt_two le_rfl
    ).isSymmetricSubMarkovDensity hK_open
  let v : ℝ → Euc d → ℝ := fun t x ↦ if 0 < t then killedBrownianSemigroupFn d K f t x else f x
  intro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩
  rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
  · exact continuousWithinAt_killedBrownianSemigroup_zero hd hK_open hf_cont hf_supp hf_zero
  · by_cases hx₀K : x₀ ∈ K
    · have hnb : Ioi (0 : ℝ) ×ˢ K ∈ 𝓝 (t₀, x₀) :=
        (isOpen_Ioi.prod hK_open).mem_nhds ⟨ht₀_pos, hx₀K⟩
      exact ((continuousOn_killedBrownianSemigroupFn d hd hK_open hf_cont.aestronglyMeasurable
        hf_int).continuousAt hnb |>.congr (Filter.eventuallyEq_of_mem hnb
        fun q (hq : q ∈ Ioi (0 : ℝ) ×ˢ K) ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd hq.1 h).symm)).continuousWithinAt
    · have hx₀_fr : x₀ ∈ frontier K := ⟨hx₀, by rwa [hK_open.interior_eq]⟩
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      let η := ε / (M₀ + 1); have hη : 0 < η := by positivity
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp
        ((tendsto_survivalProb_openConeOfSphere_frontier hΩ hx₀_fr
          (half_pos ht₀_pos)).eventually (gt_mem_nhds hη))
      refine ⟨min (t₀ / 2) δ, lt_min (half_pos ht₀_pos) hδ_pos, fun ⟨t, x⟩ _ hdist ↦ ?_⟩
      have ht_half : t₀ / 2 < t := by
        have h1 := (le_max_left (dist t t₀) (dist x x₀)).trans_lt
          (hdist.trans_le (min_le_left _ _))
        rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
      have hdist_x : dist x x₀ < δ :=
        (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
      have ht_pos : 0 < t := lt_trans (half_pos ht₀_pos) ht_half
      change |v t x - v t₀ x₀| < ε
      simp only [v, ht₀_pos, ht_pos, ite_true,
        killedBrownianSemigroupFn_of_notMem _ _ _ hx₀K, sub_zero]
      by_cases hxK : x ∈ K
      · have h1 := (abs_killedSemigroup_le_mul_survivalProb hd hK_open hf_bd ht_pos x).trans
          (mul_le_mul_of_nonneg_left (hpK.survivalProb_antitone_time (half_pos ht₀_pos)
            ht_half.le x) hM₀_nn)
        exact ((h1.trans (mul_le_mul_of_nonneg_left (hδ ⟨hdist_x, hxK⟩).le hM₀_nn)).trans_lt
          (mul_lt_mul_of_pos_right (lt_add_one M₀) hη)).trans_eq (by dsimp [η]; field_simp)
      · simpa [killedBrownianSemigroupFn_of_notMem _ _ _ hxK] using hε

/-- On a smooth open cone `K = openConeOfSphere Ω`, any bounded-at-infinity caloric function on
`[0, T] × closure K` with compactly supported continuous initial datum `f` (vanishing outside `K`)
and zero lateral boundary data coincides with `killedBrownianSemigroupFn d K f` on
`(0, T] × K`. -/
theorem eqOn_killedBrownianSemigroupFn_of_caloric {d n : ℕ}
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = n + 1)]
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hΩ : TauCeti.Manifold.IsSmoothSphereDomain n Ω) {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hf_zero : ∀ x ∉ TauCeti.Manifold.openConeOfSphere Ω, f x = 0)
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Icc 0 T ×ˢ closure (TauCeti.Manifold.openConeOfSphere Ω)))
    (hu_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      ContDiffAt ℝ 2 (u t) x)
    (hu_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_pde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ TauCeti.Manifold.openConeOfSphere Ω →
      (1 / 2 : ℝ) * Laplacian.laplacian (u t) x = deriv (fun s ↦ u s x) t)
    (hinit : Set.EqOn (u 0) f (closure (TauCeti.Manifold.openConeOfSphere Ω)))
    (hlat : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier (TauCeti.Manifold.openConeOfSphere Ω) →
      u t x = 0)
    (hu_inf : ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
      R ≤ ‖x‖ → |u t x| ≤ ε) :
    ∀ t ∈ Ioc 0 T, ∀ x ∈ TauCeti.Manifold.openConeOfSphere Ω,
      u t x = killedBrownianSemigroupFn d (TauCeti.Manifold.openConeOfSphere Ω) f t x := by
  let K := TauCeti.Manifold.openConeOfSphere Ω
  have hK_open : IsOpen K := TauCeti.Manifold.isOpen_openConeOfSphere hΩ.isOpen
  have hd : 1 ≤ d := by
    linarith [show d = n + 1 by simpa using Fact.out (p := Module.finrank ℝ (Euc d) = n + 1)]
  obtain ⟨M, hM_bd⟩ := hf_supp.exists_bound_of_continuous hf_cont
  have hf_meas : AEStronglyMeasurable f volume := hf_cont.aestronglyMeasurable
  have hf_int : IntegrableOn f K volume :=
    (hf_cont.integrable_of_hasCompactSupport hf_supp).integrableOn
  obtain ⟨r₀, hr₀⟩ := hf_supp.isCompact.isBounded.subset_ball 0; let b := max r₀ 0
  have hf_out : ∀ y, b < ‖y‖ → f y = 0 := fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h ↦ by
    have hm := hr₀ h; rw [mem_ball_zero_iff] at hm; linarith [le_max_left r₀ 0]
  let v : ℝ → Euc d → ℝ := fun t x ↦ if 0 < t then killedBrownianSemigroupFn d K f t x else f x
  have hv_pos : ∀ {s : ℝ}, 0 < s → ∀ z, v s z = killedBrownianSemigroupFn d K f s z :=
    fun hs z ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ K → ContDiffAt ℝ 2 (v t) x := fun t ht x hx ↦
    ((contDiffOn_killedBrownianSemigroupFn d hd hK_open hf_meas (fun y _ ↦ hM_bd y) hf_int
      ht.1).contDiffAt (hK_open.mem_nhds hx)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (hv_pos ht.1))
  have hv_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ K →
      DifferentiableAt ℝ (fun s ↦ v s x) t := fun t ht x hx ↦
    (hasDerivAt_killedBrownianSemigroupFn d hd hK_open hf_meas (fun y _ ↦ hM_bd y) hf_int
      ht.1 hx).differentiableAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht.1) fun s hs ↦ hv_pos hs x)
  have hv_pde : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ ⦃x⦄, x ∈ K →
      (1 / 2 : ℝ) * Laplacian.laplacian (v t) x = deriv (fun s ↦ v s x) t := fun t ht x hx ↦ by
    rw [(InnerProductSpace.laplacian_congr_nhds
      (Filter.Eventually.of_forall (hv_pos ht.1))).eq_of_nhds,
      (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht.1) fun s hs ↦ hv_pos hs x).deriv_eq]
    exact laplacian_killedBrownianSemigroupFn_eq d hd hK_open hf_meas (fun y _ ↦ hM_bd y)
      hf_int ht.1 hx
  have hlat_uv : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ ⦃x⦄, x ∈ frontier K → u t x = v t x := fun t ht x hx ↦ by
    have hx_not : x ∉ K := hK_open.interior_eq ▸ hx.2
    rw [hlat ht hx]; by_cases ht_pos : 0 < t <;> simp only [v, ht_pos, ite_true, ite_false,
      killedBrownianSemigroupFn_of_notMem _ _ _ hx_not, hf_zero x hx_not]
  have hv_inf : ∀ ε > 0, ∃ R > 0, ∀ t ∈ Icc 0 T, ∀ x : Euc d, R ≤ ‖x‖ → |v t x| ≤ ε :=
    fun ε hε ↦ by
      obtain ⟨R₁, hR₁, hbd⟩ := exists_abs_killedBrownianSemigroupFn_le (d := d) (D := K)
        (le_max_right r₀ 0) (fun y _ ↦ hM_bd y) (fun y _ ↦ hf_out y) hT.le ε hε
      refine ⟨max R₁ (b + 1), lt_of_lt_of_le hR₁ (le_max_left _ _), fun t ht x hxR ↦ ?_⟩
      by_cases ht_pos : 0 < t
      · rw [hv_pos ht_pos]; exact hbd t ht x (le_trans (le_max_left _ _) hxR)
      · simpa [v, ht_pos, hf_out x (lt_of_lt_of_le (lt_add_one b)
          (le_trans (le_max_right _ _) hxR))] using hε.le
  intro t ht x hx
  exact (eqOn_of_caloric_openConeOfSphere hΩ hT (v := v) hu_cont
    (continuousOn_killedBrownianSemigroup_closure hΩ hT hf_cont hf_supp hf_zero) hu_cd hv_cd
    hu_diff hv_diff hu_pde hv_pde (fun x hx ↦ by simpa [v] using hinit hx)
    hlat_uv hu_inf hv_inf (x := (t, x)) ⟨⟨ht.1.le, ht.2⟩, subset_closure hx⟩).trans
    (hv_pos ht.1 x)

end CaloricUniqueness

end ProbabilityTheory

end
