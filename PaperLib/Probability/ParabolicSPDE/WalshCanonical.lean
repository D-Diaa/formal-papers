/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.ParabolicSPDE.WalshCalculus
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.Defs
public import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshIntegral

import PaperLib.Probability.ParabolicSPDE.MartingaleBDG
import PaperLib.Probability.SingularSPDE.WholeLineSHE.NoiseContinuity
import PaperLib.Probability.SingularSPDE.WholeLineSHE.PosMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshCalculus
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshMartingale
import PaperLib.Probability.SingularSPDE.WholeLineSHE.WalshShift
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Causal Space-Time White Noise and Canonical Whole-Line Walsh BDG

Defines the causal whole-line space-time white noise predicate `IsCausalLineWhiteNoise`,
constructs the canonical adapted whole-line Walsh stochastic integral `lineWalshIntegral` directly
from any causal space-time white noise, and proves sub-horizon adaptedness (`adapted_of_support`),
$L^2$-adapted-factor pull-out (`pull_out_factor`), and the full real-$p$ ($p \ge 2$)
Burkholder--Davis--Gundy--Minkowski inequality (`bdg_lp`) under standard Lean axioms, upgrading
every
`IsLineWalshIntegralFor` and `lineWalshIntegral` to `IsWalshIntegralBDG`.

## Main declarations

* `IsCausalLineWhiteNoise`, `isCausalLineWhiteNoise_iff`, `IsLineWalshIntegralFor.causalWhiteNoise`,
  `IsCausalLineWhiteNoise.congr`, `not_isCausalLineWhiteNoise_const_one`,
  `exists_isCausalLineWhiteNoise_nontrivial`: causal space-time white noise predicate and witnesses.
* `lineWalshIntegral`, `isLineWalshIntegralFor_lineWalshIntegral`,
  `lineWalshIntegral_ae_eq_of_isLineWalshIntegralFor`, `lineWalshIntegral_mono_horizon`,
  `IsLinePredictableWalshIntegrand.of_support_le`:
  canonical adapted Walsh integral operator, uniqueness, and horizon consistency.
* `IsLineWalshIntegralFor.adapted_of_support`, `IsLineWalshIntegralFor.pull_out_factor`,
  `IsLineWalshIntegralFor.bdg_lp`, `isWalshIntegralBDG_of_isLineWalshIntegralFor`,
  `isWalshIntegralBDG_lineWalshIntegral`, `exists_isWalshIntegralBDG_pos_horizon`: standard Lean
  axioms
  real-$p$ ($p \ge 2$) Walsh BDG--Minkowski theorem and positive-horizon witnesses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

/-! ### Causal Space-Time White Noise and Canonical Walsh Integral -/

section CausalWhiteNoise

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A centered whole-line space-time white noise $W$ adapted causally to a real-indexed
filtration $\mathcal{F}$: past test-function evaluations are a.e. $\mathcal{F}_t$-measurable,
and future evaluations on $\{s > t\}$ are independent of $\mathcal{F}_t$. -/
structure IsCausalLineWhiteNoise (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : Prop where
  /-- Driving noise `W` is a centered space-time Gaussian white noise. -/
  whiteNoise : IsLineSpaceTimeWhiteNoise P W
  /-- Past kernels supported in $\{s \le t\}$ are almost surely $\mathcal{F}_t$-measurable. -/
  causal_past : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
    (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[P] Y
  /-- Future kernels supported in $\{s > t\}$ are independent of $\mathcal{F}_t$. -/
  indep_future : ∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
    (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
      IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) P

/-- Unpacking characterization of `IsCausalLineWhiteNoise`. -/
@[simp, grind =]
lemma isCausalLineWhiteNoise_iff (P : Measure Ω) (ℱ : Filtration ℝ mΩ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) :
    IsCausalLineWhiteNoise P ℱ W ↔
      IsLineSpaceTimeWhiteNoise P W ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, t < z.1 → ψ z = 0) → ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ W ψ =ᵐ[P] Y) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ ψ : ℝ × ℝ → ℝ, MemLp ψ 2 posHalfLineSpaceTimeMeasure →
        (∀ z : ℝ × ℝ, z.1 ≤ t → ψ z = 0) → ∀ A : Set Ω, MeasurableSet[ℱ t] A →
          IndepFun (W ψ) (A.indicator fun _ ↦ (1 : ℝ)) P) :=
  ⟨fun h ↦ ⟨h.whiteNoise, h.causal_past, h.indep_future⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every adapted Walsh integral operator is driven by a causal space-time white noise. -/
lemma IsLineWalshIntegralFor.causalWhiteNoise {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) :
    IsCausalLineWhiteNoise P ℱ W :=
  ⟨hJ.whiteNoise, hJ.causal_past, hJ.indep_future⟩

/-- Transfer `IsCausalLineWhiteNoise` across pointwise almost-everywhere equality of white-noise
evaluations. -/
lemma IsCausalLineWhiteNoise.congr {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {W₁ W₂ : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W₁)
    (h : ∀ ψ : ℝ × ℝ → ℝ, W₁ ψ =ᵐ[P] W₂ ψ) :
    IsCausalLineWhiteNoise P ℱ W₂ where
  whiteNoise := hW.whiteNoise.congr h
  causal_past t ht ψ hψ hsupp := by
    obtain ⟨Y, hYm, hYeq⟩ := hW.causal_past t ht ψ hψ hsupp
    exact ⟨Y, hYm, (h ψ).symm.trans hYeq⟩
  indep_future t ht ψ hψ hsupp A hA :=
    (hW.indep_future t ht ψ hψ hsupp A hA).congr (h ψ) EventuallyEq.rfl

/-- Non-tautology witness: the constant-$1$ functional is not a causal space-time white noise. -/
theorem not_isCausalLineWhiteNoise_const_one (P : Measure Ω) (ℱ : Filtration ℝ mΩ) :
    ¬ IsCausalLineWhiteNoise P ℱ (fun _ _ ↦ (1 : ℝ)) :=
  fun hW ↦ not_isLineSpaceTimeWhiteNoise_const_one P hW.whiteNoise

/-- Positive `[Nontrivial]` witness: canonical Hilbert-space realization of a causal space-time
white noise on a nontrivial probability space. -/
theorem exists_isCausalLineWhiteNoise_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ),
      IsCausalLineWhiteNoise P ℱ W := by
  obtain ⟨Ω, mΩ, P, _, ℱ, W, J, hJ⟩ := exists_isLineWalshIntegralFor (T := (1 : ℝ))
  have hN : Nontrivial Ω := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    let ψ : ℝ × ℝ → ℝ := (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    have hs_meas : MeasurableSet (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      measurableSet_Ioc.prod measurableSet_Icc
    have hs_vol : posHalfLineSpaceTimeMeasure (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
      rw [posHalfLineSpaceTimeMeasure_def, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
        Real.volume_Ioc, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, one_mul]
    have hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure :=
      memLp_indicator_const 2 hs_meas.nullMeasurableSet 1 (Or.inr (by simp [hs_vol]))
    have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
    obtain ⟨ω₀⟩ : Nonempty Ω := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      have h0 : P univ = 0 := by simp [Set.eq_empty_of_isEmpty (univ : Set Ω)]
      exact zero_ne_one (h0.symm.trans measure_univ)
    have hconst : W ψ = fun _ ↦ W ψ ω₀ := funext fun ω ↦ congrArg (W ψ) (Subsingleton.elim ω ω₀)
    have hmean := hJ.whiteNoise.integral_eq_zero ψ hψ
    rw [hconst, integral_const, probReal_univ, one_smul] at hmean
    have hvar := hJ.whiteNoise.integral_mul_eq ψ ψ hψ hψ
    rw [hconst, hmean] at hvar
    have hlhs : ∫ _ : Ω, (0 : ℝ) * 0 ∂P = 0 := by simp
    have hrhs : ∫ z, ψ z * ψ z ∂posHalfLineSpaceTimeMeasure = 1 := by
      have hsq : (fun z ↦ ψ z * ψ z) =
          (Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
        ext z; by_cases hz : z ∈ Ioc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 <;> simp [ψ, hz]
      rw [hsq, integral_indicator hs_meas, setIntegral_const, Measure.real_def, hs_vol,
        ENNReal.toReal_one, smul_eq_mul, mul_one]
    linarith
  exact ⟨Ω, hN, mΩ, P, ℱ, W, hJ.causalWhiteNoise⟩

/-- Canonical adapted whole-line Walsh stochastic integral operator on $(0, T] \times \mathbb{R}$
constructed directly from a causal space-time white noise via $L^2$-isometric extension (returning
$0$ when the noise is not causal). -/
noncomputable def lineWalshIntegral (P : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ)
    (W : (ℝ × ℝ → ℝ) → Ω → ℝ) : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ := by
  classical
  exact if h : IsCausalLineWhiteNoise P ℱ W then
    Classical.choose (exists_isLineWalshIntegralFor_of_causal (T := T)
      h.whiteNoise h.causal_past h.indep_future)
  else fun _ _ ↦ 0

/-- For every causal space-time white noise $W$ and horizon $T \in \mathbb{R}$, the canonical
operator `lineWalshIntegral P ℱ T W` satisfies `IsLineWalshIntegralFor P ℱ T W`. -/
theorem isLineWalshIntegralFor_lineWalshIntegral {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W) :
    IsLineWalshIntegralFor P ℱ T W (lineWalshIntegral P ℱ T W) := by
  classical
  simpa only [lineWalshIntegral, dite_eq_left hW] using
    Classical.choose_spec (exists_isLineWalshIntegralFor_of_causal (T := T)
      hW.whiteNoise hW.causal_past hW.indep_future)

/-- Any adapted Walsh integral operator `J` driven by `W` agrees almost surely with the canonical
operator `lineWalshIntegral P ℱ T W` on every predictable integrand. -/
theorem lineWalshIntegral_ae_eq_of_isLineWalshIntegralFor {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    lineWalshIntegral P ℱ T W H =ᵐ[P] J H :=
  (isLineWalshIntegralFor_lineWalshIntegral hJ.causalWhiteNoise).ae_eq_of_same_whiteNoise hJ hH

/-- Downward horizon restriction: if $H$ is predictable on $(0, T_2]$ and vanishes for $s > T_1$,
then $H$ is predictable on $(0, T_1]$. -/
theorem IsLinePredictableWalshIntegrand.of_support_le {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} {T₁ T₂ : ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T₂ H)
    (hsupp : ∀ z : ℝ × ℝ, T₁ < z.1 → ∀ ω, H z ω = 0) :
    IsLinePredictableWalshIntegrand P ℱ T₁ H := by
  let ν := posHalfLineSpaceTimeMeasure
  let f : (ℝ × ℝ) × Ω → ℝ := fun p ↦ if p.1.1 ≤ T₁ then 1 else 0
  have hf_m : Measurable f :=
    Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
      measurable_const measurable_const
  have hf_top : MemLp f ⊤ (ν.prod P) :=
    memLp_top_of_bound hf_m.aestronglyMeasurable 1
      (.of_forall fun p ↦ by dsimp only [f]; split_ifs <;> norm_num)
  let M : Lp ℝ 2 (ν.prod P) →L[ℝ] Lp ℝ 2 (ν.prod P) := walshMulBddL2 hf_top
  let sub : Submodule ℝ (Lp ℝ 2 (ν.prod P)) :=
    (lineWalshPredictableSubspace P ℱ T₁).comap M.toLinearMap
  have hsub_closed : IsClosed (sub : Set (Lp ℝ 2 (ν.prod P))) :=
    (isClosed_lineWalshPredictableSubspace P ℱ T₁).preimage M.continuous
  have hgen :
      {u : Lp ℝ 2 (ν.prod P) |
        (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 ν)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod P)),
          (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T₂ → ψ z = 0) ∧ u = h_lp.toLp _) ∨
        ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
          (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0) 2 (ν.prod P)),
          0 ≤ a ∧ a ≤ b ∧ b ≤ T₂ ∧ MemLp φ 2 (volume : Measure ℝ) ∧
            Measurable[ℱ a] Y ∧ MemLp Y ⊤ P ∧ u = h_lp.toLp _} ⊆
      (sub : Set (Lp ℝ 2 (ν.prod P))) := by
    rintro u (⟨ψ, hψ, h_lp, hsupp_ψ, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, _, hφ, hYm, hYinf, rfl⟩)
    · let ψ' : ℝ × ℝ → ℝ := fun z ↦ if z.1 ≤ T₁ then ψ z else 0
      have hS_meas : MeasurableSet ({w : ℝ × ℝ | w.1 ≤ T₁}) :=
        measurableSet_le measurable_fst measurable_const
      have hψ'_lp : MemLp ψ' 2 ν :=
        (hψ.indicator hS_meas.nullMeasurableSet).ae_eq (.of_forall fun z ↦ by
          dsimp only [ψ']; by_cases hz : z.1 ≤ T₁
          · rw [indicator_of_mem (show z ∈ {w : ℝ × ℝ | w.1 ≤ T₁} from hz), ite_eq_left hz]
          · rw [indicator_of_notMem (show z ∉ {w : ℝ × ℝ | w.1 ≤ T₁} from hz), ite_eq_right hz])
      have hψ'_supp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T₁ → ψ' z = 0 := fun z hz ↦ by
        dsimp only [ψ']
        by_cases hle : z.1 ≤ T₁
        · rw [ite_eq_left hle]
          exact hsupp_ψ z fun h ↦ hz ⟨h.1, hle⟩
        · exact ite_eq_right hle
      have h_lp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ' p.1) 2 (ν.prod P) := hψ'_lp.comp_fst P
      have hMeq : M (h_lp.toLp _) = h_lp'.toLp _ := by
        refine Lp.ext ?_
        filter_upwards [walshMulBddL2_coeFn_ae hf_top (h_lp.toLp _), h_lp.coeFn_toLp,
          h_lp'.coeFn_toLp] with p h1 h2 h3
        rw [h1, h2, h3]; dsimp only [f, ψ']; split_ifs <;> ring
      change M (h_lp.toLp _) ∈ lineWalshPredictableSubspace P ℱ T₁
      rw [hMeq]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span (Or.inl ⟨ψ', hψ'_lp, h_lp', hψ'_supp, rfl⟩))
    · by_cases haT₁ : a ≤ T₁
      · let b' := min b T₁
        have h_lp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦
            if a < p.1.1 ∧ p.1.1 ≤ b' then φ p.1.2 * Y p.2 else 0) 2 (ν.prod P) :=
          memLp_two_rect_prod hφ hYinf
        have hMeq : M (h_lp.toLp _) = h_lp'.toLp _ := by
          refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae hf_top (h_lp.toLp _), h_lp.coeFn_toLp,
            h_lp'.coeFn_toLp] with p h1 h2 h3
          rw [h1, h2, h3]; dsimp only [f, b']
          by_cases hp1 : p.1.1 ≤ T₁
          · by_cases h2' : a < p.1.1 ∧ p.1.1 ≤ b
            · have h3' : a < p.1.1 ∧ p.1.1 ≤ min b T₁ := ⟨h2'.1, le_min h2'.2 hp1⟩
              rw [ite_eq_left hp1, ite_eq_left h2', ite_eq_left h3', one_mul]
            · have h3' : ¬ (a < p.1.1 ∧ p.1.1 ≤ min b T₁) := fun h ↦
                h2' ⟨h.1, h.2.trans (min_le_left _ _)⟩
              rw [ite_eq_left hp1, ite_eq_right h2', ite_eq_right h3', mul_zero]
          · have h3' : ¬ (a < p.1.1 ∧ p.1.1 ≤ min b T₁) := fun h ↦
              hp1 (h.2.trans (min_le_right _ _))
            rw [ite_eq_right hp1, ite_eq_right h3', zero_mul]
        change M (h_lp.toLp _) ∈ lineWalshPredictableSubspace P ℱ T₁
        rw [hMeq]
        exact Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inr ⟨a, b', φ, Y, h_lp', ha, le_min hab haT₁,
            min_le_right _ _, hφ, hYm, hYinf, rfl⟩))
      · have hMeq : M (h_lp.toLp _) = 0 := by
          refine Lp.ext ?_
          filter_upwards [walshMulBddL2_coeFn_ae hf_top (h_lp.toLp _), h_lp.coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (ν.prod P)] with p h1 h2 h3
          rw [h1, h2, h3, Pi.zero_apply]; dsimp only [f]
          by_cases hp1 : p.1.1 ≤ T₁
          · have hnot : ¬ (a < p.1.1 ∧ p.1.1 ≤ b) := fun h ↦ haT₁ (h.1.le.trans hp1)
            simp [hp1, hnot]
          · simp [hp1]
        change M (h_lp.toLp _) ∈ lineWalshPredictableSubspace P ℱ T₁
        rw [hMeq]
        exact (lineWalshPredictableSubspace P ℱ T₁).zero_mem
  have hsub_le : lineWalshPredictableSubspace P ℱ T₂ ≤ sub := by
    rw [lineWalshPredictableSubspace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen) hsub_closed
  rcases hH with ⟨hH_lp, hH_mem⟩
  refine ⟨hH_lp, ?_⟩
  have hMeq : M (hH_lp.toLp (Function.uncurry H)) = hH_lp.toLp (Function.uncurry H) := by
    refine Lp.ext ?_
    filter_upwards [walshMulBddL2_coeFn_ae hf_top (hH_lp.toLp _), hH_lp.coeFn_toLp] with p h1 h2
    rw [h1, h2]; dsimp only [f, Function.uncurry]
    by_cases hp : p.1.1 ≤ T₁
    · simp [hp]
    · simp [hp, hsupp p.1 (lt_of_not_ge hp) p.2]
  rw [← hMeq]
  exact hsub_le hH_mem

/-- Horizon consistency: for $T_1 \le T_2$, the canonical Walsh integrals on $(0, T_1]$ and
$(0, T_2]$ agree almost surely on every integrand predictable on $(0, T_1]$. -/
theorem lineWalshIntegral_mono_horizon {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) {W : (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsCausalLineWhiteNoise P ℱ W) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T₁ H) :
    lineWalshIntegral P ℱ T₂ W H =ᵐ[P] lineWalshIntegral P ℱ T₁ W H := by
  have hJ₁ := isLineWalshIntegralFor_lineWalshIntegral (T := T₁) hW
  have hJ₂ := isLineWalshIntegralFor_lineWalshIntegral (T := T₂) hW
  have hJ₂_on_T₁ : IsLineWalshIntegralFor P ℱ T₁ W (lineWalshIntegral P ℱ T₂ W) :=
    { whiteNoise := hJ₂.whiteNoise
      causal_past := hJ₂.causal_past
      indep_future := hJ₂.indep_future
      det_eq := fun ψ hψ hsupp ↦
        hJ₂.det_eq ψ hψ fun z hz ↦ hsupp z fun h ↦ hz ⟨h.1, h.2.trans hT⟩
      rect_eq := fun a b ha hab hbT φ hφ Y hYm hYinf ↦
        hJ₂.rect_eq a b ha hab (hbT.trans hT) φ hφ Y hYm hYinf
      map_add := fun H₁ H₂ h₁ h₂ ↦ hJ₂.map_add H₁ H₂ (h₁.mono hT) (h₂.mono hT)
      map_smul := fun c H' hH' ↦ hJ₂.map_smul c H' (hH'.mono hT)
      isometry := fun H' hH' ↦ hJ₂.isometry H' (hH'.mono hT) }
  exact hJ₂_on_T₁.ae_eq_of_same_whiteNoise hJ₁ hH

end CausalWhiteNoise

/-! ### Adaptedness on Sub-Horizons and $L^2$ Adapted-Factor Pull-Out -/

section AdaptednessAndPullOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Sub-horizon adaptedness: if a predictable Walsh integrand $H$ vanishes for $s > t$ ($t \ge 0$),
then $J(H)$ agrees almost surely with an $\mathcal{F}_t$-measurable random variable. -/
theorem IsLineWalshIntegralFor.adapted_of_support {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J)
    {t : ℝ} (ht : 0 ≤ t) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T H)
    (hsupp : ∀ z : ℝ × ℝ, t < z.1 → ∀ ω, H z ω = 0) :
    ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ J H =ᵐ[P] Y := by
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨Y, hYm, hYeq⟩ := hJ.adapted_restrict ht hH
  have hH_eq : (fun z ω ↦ if z.1 ≤ t then H z ω else 0) = H := by
    ext z ω
    by_cases hz : z.1 ≤ t
    · simp [hz]
    · simp [hz, hsupp z (lt_of_not_ge hz) ω]
  rw [hH_eq] at hYeq
  exact ⟨Y, hYm, hYeq⟩

private noncomputable def walshClamp (n : ℕ) (x : ℝ) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) x)

private lemma abs_walshClamp_le (n : ℕ) (x : ℝ) : |walshClamp n x| ≤ |x| := by
  dsimp only [walshClamp]
  rcases le_total x (n : ℝ) with h1 | h1
  · rw [min_eq_right h1]
    rcases le_total (-(n : ℝ)) x with h2 | h2
    · rw [max_eq_right h2]
    · rw [max_eq_left h2, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
        abs_of_nonpos (h2.trans (by linarith))]
      linarith
  · rw [min_eq_left h1, max_eq_right (by linarith : -(n : ℝ) ≤ (n : ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (by linarith)]
    exact h1

private lemma abs_walshClamp_le_nat (n : ℕ) (x : ℝ) : |walshClamp n x| ≤ (n : ℝ) :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma tendsto_walshClamp (x : ℝ) : Tendsto (fun n : ℕ ↦ walshClamp n x) atTop (𝓝 x) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun n hn ↦ ?_
  have hle : |x| ≤ (n : ℝ) := (Nat.le_ceil |x|).trans (by exact_mod_cast hn)
  rw [abs_le] at hle
  simp [walshClamp, min_eq_right hle.2, max_eq_right hle.1]

/-- Adapted-factor pull-out for square-integrable multipliers: for $0 \le a \le T$,
$\psi \in L^2((0, \infty) \times \mathbb{R})$ supported in $(a, T] \times \mathbb{R}$, and
$\mathcal{F}_a$-measurable $Y \in L^2(P)$, the product $\psi(z) Y(\omega)$ is a predictable Walsh
integrand and $J(\psi \cdot Y) = Y \cdot W(\psi)$ almost surely. -/
theorem IsLineWalshIntegralFor.pull_out_factor {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J)
    {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) {ψ : ℝ × ℝ → ℝ}
    (hψ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
    (hsupp : ∀ z : ℝ × ℝ, z.1 ∉ Ioc a T → ψ z = 0)
    {Y : Ω → ℝ} (hYm : Measurable[ℱ a] Y) (hY2 : MemLp Y 2 P) :
    IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ ψ z * Y ω) ∧
      J (fun z ω ↦ ψ z * Y ω) =ᵐ[P] fun ω ↦ Y ω * W ψ ω := by
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let Yn : ℕ → Ω → ℝ := fun n ω ↦ walshClamp n (Y ω)
  have hYn_m : ∀ n, Measurable[ℱ a] (Yn n) := fun n ↦
    measurable_const.max (measurable_const.min hYm)
  have hYn_top : ∀ n, MemLp (Yn n) ⊤ P := fun n ↦
    memLp_top_of_bound ((hYn_m n).mono (ℱ.le a) le_rfl).aestronglyMeasurable (n : ℝ)
      (.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_walshClamp_le_nat n (Y ω))
  have hHn_pred : ∀ n, IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ ψ z * Yn n ω) := fun n ↦
    isLinePredictableWalshIntegrand_of_L2_mul_bounded ha haT le_rfl hψ hsupp (hYn_m n) (hYn_top n)
  have hHY_lp : MemLp (Function.uncurry fun z ω ↦ ψ z * Y ω) 2 (ν.prod P) :=
    memLp_two_prod_mul hψ hY2
  have hYdiff_tend : Tendsto (fun n ↦ ∫ ω, (Yn n ω - Y ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂P := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 4 * Y ω ^ 2)
      (fun n ↦ (((hYn_m n).mono (ℱ.le a) le_rfl).sub
        (hYm.mono (ℱ.le a) le_rfl)).pow_const 2 |>.aestronglyMeasurable)
      (hY2.integrable_sq.const_mul 4) (fun n ↦ .of_forall fun ω ↦ ?_)
      (.of_forall fun ω ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |Yn n ω - Y ω| ≤ 2 * |Y ω| := by
        calc |Yn n ω - Y ω| ≤ |Yn n ω| + |Y ω| := abs_sub _ _
          _ ≤ |Y ω| + |Y ω| := add_le_add (abs_walshClamp_le n (Y ω)) le_rfl
          _ = 2 * |Y ω| := by ring
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow, sq_abs] at h2; linarith
    · simpa using ((tendsto_walshClamp (Y ω)).sub_const (Y ω)).pow 2
  have hH_L2_tend : Tendsto (fun n ↦
      ∫ p, (ψ p.1 * Yn n p.2 - ψ p.1 * Y p.2) ^ 2 ∂(ν.prod P)) atTop (𝓝 0) := by
    have hfac : ∀ n, ∫ p, (ψ p.1 * Yn n p.2 - ψ p.1 * Y p.2) ^ 2 ∂(ν.prod P) =
        (∫ z, ψ z ^ 2 ∂ν) * ∫ ω, (Yn n ω - Y ω) ^ 2 ∂P := fun n ↦ by
      have heq : (fun p : (ℝ × ℝ) × Ω ↦ (ψ p.1 * Yn n p.2 - ψ p.1 * Y p.2) ^ 2) =
          fun p ↦ ψ p.1 ^ 2 * (Yn n p.2 - Y p.2) ^ 2 := by ext p; ring
      rw [heq, integral_prod_mul (f := fun z ↦ ψ z ^ 2) (g := fun ω ↦ (Yn n ω - Y ω) ^ 2)]
    simp_rw [hfac]
    simpa using hYdiff_tend.const_mul (∫ z, ψ z ^ 2 ∂ν)
  have hHY_pred : IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ ψ z * Y ω) :=
    isLinePredictableWalshIntegrand_of_tendsto_L2 hHn_pred hHY_lp hH_L2_tend
  refine ⟨hHY_pred, ?_⟩
  have hJn_eq : ∀ n, J (fun z ω ↦ ψ z * Yn n ω) =ᵐ[P] fun ω ↦ Yn n ω * W ψ ω := fun n ↦
    hJ.mul_bounded_ae_eq ha haT le_rfl hψ hsupp (hYn_m n) (hYn_top n)
  have hJL2 := hJ.tendsto_L2 hHn_pred hHY_pred hH_L2_tend
  have hW_indep : IndepFun (W ψ) Y P :=
    indepFun_of_indepFun_indicator hYm (hJ.indep_future a ha ψ hψ fun z hz ↦
      hsupp z fun h ↦ not_lt.mpr hz h.1)
  have hW2 : MemLp (W ψ) 2 P := hJ.whiteNoise.memLp_two ψ
  have hYW_int : Tendsto (fun n ↦ ∫ ω, (Yn n ω * W ψ ω - Y ω * W ψ ω) ^ 2 ∂P) atTop (𝓝 0) := by
    have hfac : ∀ n, ∫ ω, (Yn n ω * W ψ ω - Y ω * W ψ ω) ^ 2 ∂P =
        (∫ ω, (Yn n ω - Y ω) ^ 2 ∂P) * ∫ ω, W ψ ω ^ 2 ∂P := fun n ↦ by
      have heq : (fun ω ↦ (Yn n ω * W ψ ω - Y ω * W ψ ω) ^ 2) =
          fun ω ↦ (Yn n ω - Y ω) ^ 2 * W ψ ω ^ 2 := by ext ω; ring
      rw [heq]
      have hind_sq : IndepFun (fun ω ↦ (Yn n ω - Y ω) ^ 2) (fun ω ↦ W ψ ω ^ 2) P :=
        hW_indep.symm.comp (measurable_const.max (measurable_const.min measurable_id)
          |>.sub measurable_id |>.pow_const 2) (measurable_id.pow_const 2)
      exact IndepFun.integral_fun_mul_eq_mul_integral hind_sq
        ((((hYn_m n).mono (ℱ.le a) le_rfl).sub (hYm.mono (ℱ.le a) le_rfl)).pow_const 2
          |>.aestronglyMeasurable)
        (hW2.aestronglyMeasurable.pow 2)
    simp_rw [hfac]
    simpa using hYdiff_tend.mul_const (∫ ω, W ψ ω ^ 2 ∂P)
  have hYW_lp : MemLp (fun ω ↦ Y ω * W ψ ω) 2 P := by
    refine (memLp_two_iff_integrable_sq
      ((hYm.mono (ℱ.le a) le_rfl).aestronglyMeasurable.mul hW2.aestronglyMeasurable)).mpr ?_
    have hind_sq2 : IndepFun (fun ω ↦ Y ω ^ 2) (fun ω ↦ W ψ ω ^ 2) P :=
      hW_indep.symm.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    refine (IndepFun.integrable_mul hind_sq2 hY2.integrable_sq hW2.integrable_sq).congr
      (.of_forall fun ω ↦ by simp only [Pi.mul_apply]; ring)
  have hdiff_lp : MemLp (fun ω ↦ J (fun z ω' ↦ ψ z * Y ω') ω - Y ω * W ψ ω) 2 P :=
    (hJ.isometry _ hHY_pred).1.sub hYW_lp
  have hsq0 : ∫ ω, (J (fun z ω' ↦ ψ z * Y ω') ω - Y ω * W ψ ω) ^ 2 ∂P = 0 := by
    refine le_antisymm (ge_of_tendsto (by simpa using (hJL2.const_mul 2).add (hYW_int.const_mul 2))
      (.of_forall fun n ↦ ?_)) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h1 : Integrable (fun ω ↦ 2 * (J (fun z ω' ↦ ψ z * Yn n ω') ω -
        J (fun z ω' ↦ ψ z * Y ω') ω) ^ 2) P :=
      (((hJ.isometry _ (hHn_pred n)).1.sub (hJ.isometry _ hHY_pred).1).integrable_sq).const_mul 2
    have h2 : Integrable (fun ω ↦ 2 * (Yn n ω * W ψ ω - Y ω * W ψ ω) ^ 2) P :=
      ((((hJ.isometry _ (hHn_pred n)).1.ae_eq (hJn_eq n)).sub hYW_lp).integrable_sq).const_mul 2
    calc ∫ ω, (J (fun z ω' ↦ ψ z * Y ω') ω - Y ω * W ψ ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (J (fun z ω' ↦ ψ z * Yn n ω') ω - J (fun z ω' ↦ ψ z * Y ω') ω) ^ 2 +
            2 * (Yn n ω * W ψ ω - Y ω * W ψ ω) ^ 2) ∂P := by
          refine integral_mono_ae hdiff_lp.integrable_sq (h1.add h2) ?_
          filter_upwards [hJn_eq n] with ω hω
          rw [hω]
          nlinarith [sq_nonneg ((Yn n ω * W ψ ω - J (fun z ω' ↦ ψ z * Y ω') ω) +
            (Yn n ω * W ψ ω - Y ω * W ψ ω))]
      _ = 2 * ∫ ω, (J (fun z ω' ↦ ψ z * Yn n ω') ω - J (fun z ω' ↦ ψ z * Y ω') ω) ^ 2 ∂P +
          2 * ∫ ω, (Yn n ω * W ψ ω - Y ω * W ψ ω) ^ 2 ∂P := by
          rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hdiff_lp.integrable_sq).mp hsq0
  exact hae0.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

end AdaptednessAndPullOut

/-! ### Real-$p$ Walsh BDG--Minkowski Inequality (under standard Lean axioms)-/

section RealWalshBDG

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Minkowski's integral inequality in `ℝ≥0∞` for exponent $q \ge 1$ on a product of an $s$-finite
measure and a probability measure:
$$\Bigl(\int \Bigl(\int f(x, y)\,d\nu(x)\Bigr)^q\,dP(y)\Bigr)^{1/q}
  \le \int \Bigl(\int f(x, y)^q\,dP(y)\Bigr)^{1/q}\,d\nu(x).$$ -/
private lemma lintegral_rpow_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {P : Measure β} [SFinite ν] [IsProbabilityMeasure P]
    {q : ℝ} (hq : 1 ≤ q) {f : α × β → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, (∫⁻ x, f (x, y) ∂ν) ^ q ∂P) ^ (1 / q) ≤
      ∫⁻ x, (∫⁻ y, f (x, y) ^ q ∂P) ^ (1 / q) ∂ν := by
  rcases hq.eq_or_lt with rfl | hq1
  · simp only [ENNReal.rpow_one, div_one]
    exact le_of_eq (lintegral_lintegral_swap (hf.comp measurable_swap).aemeasurable)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  let q' : ℝ := q / (q - 1)
  have hqq' : q.HolderConjugate q' := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq1, ?_⟩
    dsimp only [q']
    have h1 : q - 1 ≠ 0 := by linarith
    field_simp [hq0.ne', h1]
    ring
  let F : β → ℝ≥0∞ := fun y ↦ ∫⁻ x, f (x, y) ∂ν
  have hF_m : Measurable F := hf.lintegral_prod_left'
  let G : ℕ → β → ℝ≥0∞ := fun n y ↦ min (n : ℝ≥0∞) (F y)
  have hG_m : ∀ n, Measurable (G n) := fun n ↦ measurable_const.min hF_m
  have hstep : ∀ n : ℕ, (∫⁻ y, G n y ^ q ∂P) ^ (1 / q) ≤
      ∫⁻ x, (∫⁻ y, f (x, y) ^ q ∂P) ^ (1 / q) ∂ν := fun n ↦ by
    set In : ℝ≥0∞ := ∫⁻ y, G n y ^ q ∂P
    have hIn_lt : In < ⊤ := by
      calc In ≤ ∫⁻ _ : β, (n : ℝ≥0∞) ^ q ∂P :=
            lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (min_le_left _ _) hq0.le
        _ = (n : ℝ≥0∞) ^ q := by simp
        _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg hq0.le (ENNReal.natCast_ne_top n)
    by_cases hIn0 : In = 0
    · rw [hIn0, ENNReal.zero_rpow_of_pos (by positivity)]; exact zero_le
    have hIn_le : In ≤ In ^ (1 / q') * ∫⁻ x, (∫⁻ y, f (x, y) ^ q ∂P) ^ (1 / q) ∂ν := by
      have hG_le : ∀ y, G n y ^ q ≤ ∫⁻ x, G n y ^ (q - 1) * f (x, y) ∂ν := fun y ↦ by
        have hfy : Measurable (fun x ↦ f (x, y)) := hf.comp measurable_prodMk_right
        rw [lintegral_const_mul _ hfy]
        calc G n y ^ q = G n y ^ (q - 1 + 1) := by ring_nf
          _ = G n y ^ (q - 1) * G n y ^ (1 : ℝ) :=
              ENNReal.rpow_add_of_nonneg _ _ (by linarith) zero_le_one
          _ = G n y ^ (q - 1) * G n y := by rw [ENNReal.rpow_one]
          _ ≤ G n y ^ (q - 1) * F y := by gcongr; exact min_le_right _ _
      have hprod_m : Measurable (fun p : β × α ↦ G n p.1 ^ (q - 1) * f (p.2, p.1)) :=
        (((hG_m n).comp measurable_fst).pow_const (q - 1)).mul (hf.comp measurable_swap)
      calc In ≤ ∫⁻ y, ∫⁻ x, G n y ^ (q - 1) * f (x, y) ∂ν ∂P := lintegral_mono hG_le
        _ = ∫⁻ x, ∫⁻ y, G n y ^ (q - 1) * f (x, y) ∂P ∂ν :=
            lintegral_lintegral_swap hprod_m.aemeasurable
        _ ≤ ∫⁻ x, (∫⁻ y, (G n y ^ (q - 1)) ^ q' ∂P) ^ (1 / q') *
              (∫⁻ y, f (x, y) ^ q ∂P) ^ (1 / q) ∂ν := by
            refine lintegral_mono fun x ↦ ?_
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq P hqq'.symm
              (((hG_m n).pow_const (q - 1)).aemeasurable)
              (hf.comp measurable_prodMk_left).aemeasurable
        _ = ∫⁻ x, In ^ (1 / q') * (∫⁻ y, f (x, y) ^ q ∂P) ^ (1 / q) ∂ν := by
            refine lintegral_congr fun x ↦ ?_
            congr 2
            refine lintegral_congr fun y ↦ ?_
            rw [← ENNReal.rpow_mul, show (q - 1) * q' = q by
              dsimp only [q']; field_simp [show q - 1 ≠ 0 by linarith]]
        _ = In ^ (1 / q') * ∫⁻ x, (∫⁻ y, f (x, y) ^ q ∂P) ^ (1 / q) ∂ν := by
            refine lintegral_const_mul _ ?_
            exact ((hf.pow_const q).lintegral_prod_right').pow_const (1 / q)
    have hsplit : In = In ^ (1 / q') * In ^ (1 / q) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
        show 1 / q' + 1 / q = 1 by simpa [one_div, add_comm] using hqq'.inv_add_inv_eq_one,
        ENNReal.rpow_one]
    have hfac_ne0 : In ^ (1 / q') ≠ 0 :=
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hIn0) hIn_lt.ne).ne'
    have hfac_top : In ^ (1 / q') ≠ ⊤ :=
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hIn_lt.ne).ne
    have hmul : (In ^ (1 / q'))⁻¹ * (In ^ (1 / q') * In ^ (1 / q)) ≤
        (In ^ (1 / q'))⁻¹ * (In ^ (1 / q') * ∫⁻ x, (∫⁻ y, f (x, y) ^ q ∂P) ^ (1 / q) ∂ν) := by
      rw [← hsplit]; gcongr
    rw [← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_top, one_mul,
      ← mul_assoc, ENNReal.inv_mul_cancel hfac_ne0 hfac_top, one_mul] at hmul
    exact hmul
  have hsup_F : ∀ y, (⨆ n : ℕ, G n y ^ q) = F y ^ q := fun y ↦ by
    have hmono : Monotone (fun n : ℕ ↦ G n y) := fun i j hij ↦
      min_le_min_right (F y) (Nat.cast_le.mpr hij)
    have hsupG : (⨆ n : ℕ, G n y) = F y := by
      refine le_antisymm (iSup_le fun n ↦ min_le_right _ _) ?_
      rcases eq_or_ne (F y) ⊤ with htop | hfin
      · rw [htop]
        by_contra hlt
        have hne : (⨆ n : ℕ, G n y) ≠ ⊤ := ne_of_lt (not_le.mp hlt)
        obtain ⟨N, hN⟩ := exists_nat_gt (⨆ n : ℕ, G n y).toReal
        have h1 : (N : ℝ≥0∞) ≤ ⨆ n : ℕ, G n y :=
          le_iSup_of_le N (by simp [G, htop])
        have h2 : (N : ℝ) ≤ (⨆ n : ℕ, G n y).toReal := by
          simpa using ENNReal.toReal_mono hne h1
        linarith
      · obtain ⟨N, hN⟩ := exists_nat_gt (F y).toReal
        refine le_iSup_of_le N ?_
        have hle : F y ≤ (N : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hN.le
        simp [G, min_eq_right hle]
    rw [← hsupG]
    refine le_antisymm
      (iSup_le fun n ↦ ENNReal.rpow_le_rpow (le_iSup (fun k ↦ G k y) n) hq0.le) ?_
    have hcont : Continuous (fun u : ℝ≥0∞ ↦ u ^ q) := ENNReal.continuous_rpow_const
    have htend : Tendsto (fun n : ℕ ↦ G n y) atTop (𝓝 (⨆ n : ℕ, G n y)) :=
      tendsto_atTop_iSup hmono
    have htend_q : Tendsto (fun n : ℕ ↦ G n y ^ q) atTop (𝓝 ((⨆ n : ℕ, G n y) ^ q)) :=
      (hcont.tendsto _).comp htend
    exact le_of_tendsto htend_q (.of_forall fun n ↦ le_iSup (fun k ↦ G k y ^ q) n)
  have hlint_sup : (∫⁻ y, F y ^ q ∂P) = ⨆ n : ℕ, ∫⁻ y, G n y ^ q ∂P := by
    rw [← lintegral_iSup (fun n ↦ (hG_m n).pow_const q)
      (fun i j hij y ↦ ENNReal.rpow_le_rpow (min_le_min_right (F y) (Nat.cast_le.mpr hij)) hq0.le)]
    exact lintegral_congr fun y ↦ (hsup_F y).symm
  rw [show (∫⁻ y, (∫⁻ x, f (x, y) ∂ν) ^ q ∂P) = ⨆ n : ℕ, ∫⁻ y, G n y ^ q ∂P from hlint_sup]
  have hmono_int : Monotone (fun n : ℕ ↦ ∫⁻ y, G n y ^ q ∂P) := fun i j hij ↦
    lintegral_mono fun y ↦ ENNReal.rpow_le_rpow
      (min_le_min_right (F y) (Nat.cast_le.mpr hij)) hq0.le
  have htend : Tendsto (fun n : ℕ ↦ (∫⁻ y, G n y ^ q ∂P) ^ (1 / q)) atTop
      (𝓝 ((⨆ n : ℕ, ∫⁻ y, G n y ^ q ∂P) ^ (1 / q))) :=
    (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_atTop_iSup hmono_int)
  exact le_of_tendsto htend (.of_forall hstep)

private noncomputable def lineWalshPredictableGenSet
    (P : Measure Ω) (ℱ : Filtration ℝ mΩ) (T : ℝ) :
    Set (Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod P)) :=
  {u : Lp ℝ 2 (posHalfLineSpaceTimeMeasure.prod P) |
    (∃ (ψ : ℝ × ℝ → ℝ) (_ : MemLp ψ 2 posHalfLineSpaceTimeMeasure)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (posHalfLineSpaceTimeMeasure.prod P)),
      (∀ z : ℝ × ℝ, z.1 ∉ Ioc 0 T → ψ z = 0) ∧ u = h_lp.toLp _) ∨
    ∃ (a b : ℝ) (φ : ℝ → ℝ) (Y : Ω → ℝ)
      (h_lp : MemLp (fun p : (ℝ × ℝ) × Ω ↦
        if a < p.1.1 ∧ p.1.1 ≤ b then φ p.1.2 * Y p.2 else 0)
        2 (posHalfLineSpaceTimeMeasure.prod P)),
      0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ MemLp φ 2 (volume : Measure ℝ) ∧
        Measurable[ℱ a] Y ∧ MemLp Y ⊤ P ∧ u = h_lp.toLp _}

private lemma isLinePredictableWalshIntegrand_unit_pull {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} :
    let μ₀ : Measure Unit := Measure.dirac ()
    let ℱ₀ : Filtration ℝ (inferInstance : MeasurableSpace Unit) :=
      { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
    let P' : Measure (Unit × Ω) := μ₀.prod P
    let ℱ' : Filtration ℝ (inferInstance : MeasurableSpace (Unit × Ω)) := prodFiltration ℱ₀ ℱ
    (∀ t : ℝ, ℱ' t = MeasurableSpace.comap (Prod.snd : Unit × Ω → Ω) (ℱ t)) ∧
    (∀ G : ℝ × ℝ → Unit × Ω → ℝ, IsLinePredictableWalshIntegrand P' ℱ' T G →
      IsLinePredictableWalshIntegrand P ℱ T (fun z ω ↦ G z ((), ω))) ∧
    (∀ H : ℝ × ℝ → Ω → ℝ, IsLinePredictableWalshIntegrand P ℱ T H →
      IsLinePredictableWalshIntegrand P' ℱ' T (fun z p ↦ H z p.2)) := by
  intro μ₀ ℱ₀ P' ℱ'
  let ν := posHalfLineSpaceTimeMeasure
  have : IsProbabilityMeasure P' := by dsimp only [P']; infer_instance
  have hmp_snd : MeasurePreserving (Prod.snd : Unit × Ω → Ω) P' P := measurePreserving_snd
  have hmk_meas : Measurable (fun ω : Ω ↦ ((), ω)) := measurable_const.prodMk measurable_id
  have hmp_mk : MeasurePreserving (fun ω : Ω ↦ ((), ω)) P P' :=
    { measurable := hmk_meas
      map_eq := by
        ext s hs; rw [Measure.map_apply hmk_meas hs, Measure.prod_apply hs, lintegral_dirac] }
  have hprod_eq : ∀ t : ℝ, ℱ' t = MeasurableSpace.comap (Prod.snd : Unit × Ω → Ω) (ℱ t) :=
    fun t ↦ by
      change (MeasurableSpace.comap (Prod.fst : Unit × Ω → Unit) ⊤) ⊔
        (MeasurableSpace.comap (Prod.snd : Unit × Ω → Ω) (ℱ t)) = _
      have hbot : MeasurableSpace.comap (Prod.fst : Unit × Ω → Unit) ⊤ = ⊥ := by
        refine le_antisymm ?_ bot_le
        rintro _ ⟨s, -, rfl⟩
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨⟨⟩, hmem⟩
        · exact @MeasurableSet.empty _ ⊥
        · have hs : s = Set.univ := Set.eq_univ_iff_forall.mpr fun ⟨⟩ ↦ hmem
          rw [hs, Set.preimage_univ]
          exact @MeasurableSet.univ _ ⊥
      rw [hbot, bot_sup_eq]
  have hmeas_iff : ∀ (t : ℝ) (Y : Unit × Ω → ℝ),
      Measurable[ℱ' t] Y → Measurable[ℱ t] (fun ω ↦ Y ((), ω)) := fun t Y hY ↦ by
    rw [hprod_eq] at hY
    intro s hs
    obtain ⟨A, hA, hpre⟩ := hY hs
    have hset : (fun ω ↦ Y ((), ω)) ⁻¹' s = A := by
      ext ω; simpa using (Set.ext_iff.mp hpre ((), ω)).symm
    rwa [hset]
  refine ⟨hprod_eq, ?_, ?_⟩
  · let e : (ℝ × ℝ) × Ω → (ℝ × ℝ) × (Unit × Ω) := fun q ↦ (q.1, ((), q.2))
    have hmp_e : MeasurePreserving e (ν.prod P) (ν.prod P') :=
      (MeasurePreserving.id ν).prod hmp_mk
    let Tmap : Lp ℝ 2 (ν.prod P') →L[ℝ] Lp ℝ 2 (ν.prod P) :=
      LinearIsometry.toContinuousLinearMap (Lp.compMeasurePreservingₗᵢ ℝ e hmp_e)
    have hT_coe : ∀ u, (Tmap u : (ℝ × ℝ) × Ω → ℝ) =ᵐ[ν.prod P] fun q ↦
        (u : (ℝ × ℝ) × (Unit × Ω) → ℝ) (e q) := fun u ↦ Lp.coeFn_compMeasurePreserving u hmp_e
    have hT_mem : ∀ u ∈ lineWalshPredictableSubspace P' ℱ' T,
        Tmap u ∈ lineWalshPredictableSubspace P ℱ T := by
      let sub : Submodule ℝ (Lp ℝ 2 (ν.prod P')) :=
        (lineWalshPredictableSubspace P ℱ T).comap Tmap.toLinearMap
      have hgen : lineWalshPredictableGenSet P' ℱ' T ⊆ (sub : Set (Lp ℝ 2 (ν.prod P'))) := by
        rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩)
        · have h_lp' : MemLp (fun p : (ℝ × ℝ) × Ω ↦ ψ p.1) 2 (ν.prod P) := hψ.comp_fst P
          have heq : Tmap (h_lp.toLp _) = h_lp'.toLp _ := Lp.ext <| by
            filter_upwards [hT_coe (h_lp.toLp _), hmp_e.quasiMeasurePreserving.ae h_lp.coeFn_toLp,
              h_lp'.coeFn_toLp] with q h1 h2 h3; rw [h1, h2, h3]
          change Tmap (h_lp.toLp _) ∈ lineWalshPredictableSubspace P ℱ T
          rw [heq]; exact Submodule.le_topologicalClosure _
            (Submodule.subset_span (Or.inl ⟨ψ, hψ, h_lp', hsupp, rfl⟩))
        · have hY0m : Measurable[ℱ a] (fun ω ↦ Y ((), ω)) := hmeas_iff a Y hYm
          have hY0inf : MemLp (fun ω ↦ Y ((), ω)) ⊤ P := hYinf.comp_measurePreserving hmp_mk
          have h_lp' := memLp_two_rect_prod (a := a) (b := b) hφ hY0inf
          have heq : Tmap (h_lp.toLp _) = h_lp'.toLp _ := Lp.ext <| by
            filter_upwards [hT_coe (h_lp.toLp _), hmp_e.quasiMeasurePreserving.ae h_lp.coeFn_toLp,
              h_lp'.coeFn_toLp] with q h1 h2 h3; rw [h1, h2, h3]
          change Tmap (h_lp.toLp _) ∈ lineWalshPredictableSubspace P ℱ T
          rw [heq]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span
            (Or.inr ⟨a, b, φ, fun ω ↦ Y ((), ω), h_lp', ha, hab, hbT, hφ, hY0m, hY0inf, rfl⟩))
      intro u hu; rw [lineWalshPredictableSubspace_def] at hu
      exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen)
        ((isClosed_lineWalshPredictableSubspace P ℱ T).preimage Tmap.continuous)) hu
    intro G ⟨hG_lp, hG_mem⟩
    have hG0_lp : MemLp (Function.uncurry fun z ω ↦ G z ((), ω)) 2 (ν.prod P) :=
      hG_lp.comp_measurePreserving hmp_e
    refine ⟨hG0_lp, ?_⟩
    have heq : hG0_lp.toLp (Function.uncurry fun z ω ↦ G z ((), ω)) =
        Tmap (hG_lp.toLp (Function.uncurry G)) := Lp.ext <| by
      filter_upwards [hG0_lp.coeFn_toLp, hT_coe (hG_lp.toLp _),
        hmp_e.quasiMeasurePreserving.ae hG_lp.coeFn_toLp] with q h1 h2 h3; rw [h1, h2, h3]; rfl
    rw [heq]; exact hT_mem _ hG_mem
  · let e' : (ℝ × ℝ) × (Unit × Ω) → (ℝ × ℝ) × Ω := fun q ↦ (q.1, q.2.2)
    have hmp_e' : MeasurePreserving e' (ν.prod P') (ν.prod P) :=
      (MeasurePreserving.id ν).prod hmp_snd
    let Lmap : Lp ℝ 2 (ν.prod P) →L[ℝ] Lp ℝ 2 (ν.prod P') :=
      LinearIsometry.toContinuousLinearMap (Lp.compMeasurePreservingₗᵢ ℝ e' hmp_e')
    have hL_coe : ∀ u, (Lmap u : (ℝ × ℝ) × (Unit × Ω) → ℝ) =ᵐ[ν.prod P'] fun q ↦
        (u : (ℝ × ℝ) × Ω → ℝ) (e' q) := fun u ↦ Lp.coeFn_compMeasurePreserving u hmp_e'
    have hL_mem : ∀ u ∈ lineWalshPredictableSubspace P ℱ T,
        Lmap u ∈ lineWalshPredictableSubspace P' ℱ' T := by
      let sub : Submodule ℝ (Lp ℝ 2 (ν.prod P)) :=
        (lineWalshPredictableSubspace P' ℱ' T).comap Lmap.toLinearMap
      have hgen : lineWalshPredictableGenSet P ℱ T ⊆ (sub : Set (Lp ℝ 2 (ν.prod P))) := by
        rintro u (⟨ψ, hψ, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, hφ, hYm, hYinf, rfl⟩)
        · have h_lp' : MemLp (fun p : (ℝ × ℝ) × (Unit × Ω) ↦ ψ p.1) 2 (ν.prod P') := hψ.comp_fst P'
          have heq : Lmap (h_lp.toLp _) = h_lp'.toLp _ := Lp.ext <| by
            filter_upwards [hL_coe (h_lp.toLp _), hmp_e'.quasiMeasurePreserving.ae h_lp.coeFn_toLp,
              h_lp'.coeFn_toLp] with q h1 h2 h3; rw [h1, h2, h3]
          change Lmap (h_lp.toLp _) ∈ lineWalshPredictableSubspace P' ℱ' T
          rw [heq]; exact Submodule.le_topologicalClosure _
            (Submodule.subset_span (Or.inl ⟨ψ, hψ, h_lp', hsupp, rfl⟩))
        · have hY'm : Measurable[ℱ' a] (fun p : Unit × Ω ↦ Y p.2) := by
            rw [hprod_eq]; exact hYm.comp (Measurable.of_comap_le le_rfl)
          have hY'inf : MemLp (fun p : Unit × Ω ↦ Y p.2) ⊤ P' :=
            hYinf.comp_measurePreserving hmp_snd
          have h_lp' := memLp_two_rect_prod (a := a) (b := b) hφ hY'inf
          have heq : Lmap (h_lp.toLp _) = h_lp'.toLp _ := Lp.ext <| by
            filter_upwards [hL_coe (h_lp.toLp _), hmp_e'.quasiMeasurePreserving.ae h_lp.coeFn_toLp,
              h_lp'.coeFn_toLp] with q h1 h2 h3; rw [h1, h2, h3]
          change Lmap (h_lp.toLp _) ∈ lineWalshPredictableSubspace P' ℱ' T
          rw [heq]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span
            (Or.inr ⟨a, b, φ, fun p ↦ Y p.2, h_lp', ha, hab, hbT, hφ, hY'm, hY'inf, rfl⟩))
      intro u hu; rw [lineWalshPredictableSubspace_def] at hu
      exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen)
        ((isClosed_lineWalshPredictableSubspace P' ℱ' T).preimage Lmap.continuous)) hu
    intro H ⟨hH_lp, hH_mem⟩
    have hH'_lp : MemLp (Function.uncurry fun z (p : Unit × Ω) ↦ H z p.2) 2 (ν.prod P') :=
      hH_lp.comp_measurePreserving hmp_e'
    refine ⟨hH'_lp, ?_⟩
    have heq : hH'_lp.toLp (Function.uncurry fun z (p : Unit × Ω) ↦ H z p.2) =
        Lmap (hH_lp.toLp (Function.uncurry H)) := Lp.ext <| by
      filter_upwards [hH'_lp.coeFn_toLp, hL_coe (hH_lp.toLp _),
        hmp_e'.quasiMeasurePreserving.ae hH_lp.coeFn_toLp] with q h1 h2 h3; rw [h1, h2, h3]; rfl
    rw [heq]; exact hL_mem _ hH_mem

private theorem exists_continuous_mod_walsh_time_self {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J)
    {H : ℝ × ℝ → Ω → ℝ} (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    ∃ B : ℝ≥0 → Ω → ℝ,
      (∀ ω, Continuous (fun t : ℝ≥0 ↦ B t ω)) ∧
      (∀ t : ℝ≥0, Measurable (B t)) ∧
      (∀ t : ℝ≥0, B t =ᵐ[P] J (fun z ω ↦ if z.1 ≤ (t : ℝ) then H z ω else 0)) := by
  classical
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  let μ₀ : Measure Unit := Measure.dirac ()
  let ℱ₀ : Filtration ℝ (inferInstance : MeasurableSpace Unit) :=
    { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_rfl }
  let P' : Measure (Unit × Ω) := μ₀.prod P
  have : IsProbabilityMeasure P' := by dsimp only [P']; infer_instance
  let ℱ' : Filtration ℝ (inferInstance : MeasurableSpace (Unit × Ω)) := prodFiltration ℱ₀ ℱ
  obtain ⟨hprod_eq, hpred_pull, hpred_push⟩ :=
    isLinePredictableWalshIntegrand_unit_pull (P := P) (ℱ := ℱ) (T := T)
  let W' : (ℝ × ℝ → ℝ) → Ω → ℝ := fun φ ↦ (hJ.whiteNoise.memLp_two φ).aestronglyMeasurable.mk (W φ)
  have hW'_m : ∀ φ, Measurable (W' φ) := fun φ ↦
    (hJ.whiteNoise.memLp_two φ).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hW'_ae : ∀ φ, W φ =ᵐ[P] W' φ := fun φ ↦
    (hJ.whiteNoise.memLp_two φ).aestronglyMeasurable.ae_eq_mk
  have hW' : IsLineSpaceTimeWhiteNoise P W' := hJ.whiteNoise.congr hW'_ae
  let J' : (ℝ × ℝ → Unit × Ω → ℝ) → Unit × Ω → ℝ := fun G p ↦ J (fun z ω ↦ G z ((), ω)) p.2
  have hmp_snd : MeasurePreserving (Prod.snd : Unit × Ω → Ω) P' P := measurePreserving_snd
  have hmk_meas : Measurable (fun ω : Ω ↦ ((), ω)) := measurable_const.prodMk measurable_id
  have hmp_mk : MeasurePreserving (fun ω : Ω ↦ ((), ω)) P P' :=
    { measurable := hmk_meas
      map_eq := by
        ext s hs; rw [Measure.map_apply hmk_meas hs, Measure.prod_apply hs, lintegral_dirac] }
  have hmeas_iff : ∀ (t : ℝ) (Y : Unit × Ω → ℝ),
      Measurable[ℱ' t] Y → Measurable[ℱ t] (fun ω ↦ Y ((), ω)) := fun t Y hY ↦ by
    rw [hprod_eq] at hY; intro s hs; obtain ⟨A, hA, hpre⟩ := hY hs
    have hset : (fun ω ↦ Y ((), ω)) ⁻¹' s = A := by
      ext ω; simpa using (Set.ext_iff.mp hpre ((), ω)).symm
    rwa [hset]
  have hW'_lift : IsLineSpaceTimeWhiteNoise P' (fun ψ p ↦ W' ψ p.2) :=
    { isGaussianProcess := ⟨fun I ↦
        { aemeasurable :=
            (Measurable.of_eval fun i : I ↦ (hW'_m i.1).comp measurable_snd).aemeasurable
          isGaussian_map := by
            have hmeas : Measurable (fun ω : Ω ↦ I.restrict (fun x ↦ W' x ω)) :=
              Measurable.of_eval fun i : I ↦ hW'_m i.1
            have hmap : P'.map (fun p : Unit × Ω ↦ I.restrict (fun x ↦ W' x p.2)) =
                P.map (fun ω ↦ I.restrict (fun x ↦ W' x ω)) := by
              rw [show (fun p : Unit × Ω ↦ I.restrict (fun x ↦ W' x p.2)) =
                  (fun ω : Ω ↦ I.restrict (fun x ↦ W' x ω)) ∘ Prod.snd from rfl,
                ← Measure.map_map hmeas measurable_snd, hmp_snd.map_eq]
            rw [hmap]; exact (hW'.isGaussianProcess.hasGaussianLaw I).isGaussian_map }⟩
      map_zero := hmp_snd.quasiMeasurePreserving.ae_eq_comp hW'.map_zero
      map_add := fun φ₁ φ₂ h₁ h₂ ↦
        hmp_snd.quasiMeasurePreserving.ae_eq_comp (hW'.map_add φ₁ φ₂ h₁ h₂)
      map_smul := fun c φ hφ ↦
        hmp_snd.quasiMeasurePreserving.ae_eq_comp (hW'.map_smul c φ hφ)
      integral_eq_zero := fun φ hφ ↦ by
        have h1 : ∫ p : Unit × Ω, W' φ p.2 ∂P' = ∫ ω, W' φ ω ∂P := by
          simpa [P', μ₀] using integral_prod_mul (μ := μ₀) (ν := P) (fun _ : Unit ↦ (1 : ℝ)) (W' φ)
        exact h1.trans (hW'.integral_eq_zero φ hφ)
      integral_mul_eq := fun φ₁ φ₂ h₁ h₂ ↦ by
        have h1 : ∫ p : Unit × Ω, W' φ₁ p.2 * W' φ₂ p.2 ∂P' = ∫ ω, W' φ₁ ω * W' φ₂ ω ∂P := by
          simpa [P', μ₀] using integral_prod_mul (μ := μ₀) (ν := P) (fun _ : Unit ↦ (1 : ℝ))
            (fun ω ↦ W' φ₁ ω * W' φ₂ ω)
        exact h1.trans (hW'.integral_mul_eq φ₁ φ₂ h₁ h₂) }
  have hJ' : IsLineWalshIntegralFor P' ℱ' T (fun ψ p ↦ W' ψ p.2) J' :=
    { whiteNoise := hW'_lift
      causal_past := fun t ht ψ hψ hsupp ↦ by
        obtain ⟨Y, hYm, hYae⟩ := hJ.causal_past t ht ψ hψ hsupp
        refine ⟨fun p ↦ Y p.2, ?_,
          hmp_snd.quasiMeasurePreserving.ae_eq_comp ((hW'_ae ψ).symm.trans hYae)⟩
        rw [hprod_eq]; exact hYm.comp (Measurable.of_comap_le le_rfl)
      indep_future := fun t ht ψ hψ hsupp A hA ↦ by
        rw [hprod_eq] at hA; obtain ⟨B, hB, rfl⟩ := hA
        have hind0 := (hJ.indep_future t ht ψ hψ hsupp B hB).congr (hW'_ae ψ) EventuallyEq.rfl
        rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind0 ⊢
        intro S₁ S₂ hS₁ hS₂
        have h2 : (Prod.snd ⁻¹' B).indicator (fun _ : Unit × Ω ↦ (1 : ℝ)) ⁻¹' S₂ =
            Prod.snd ⁻¹' (B.indicator (fun _ : Ω ↦ (1 : ℝ)) ⁻¹' S₂) := by
          ext ⟨_, ω⟩; by_cases hω : ω ∈ B <;> simp [hω]
        change P' (Prod.snd ⁻¹' (W' ψ ⁻¹' S₁) ∩ _) = P' (Prod.snd ⁻¹' (W' ψ ⁻¹' S₁)) * _
        rw [h2, ← Set.preimage_inter,
          ← Measure.map_apply measurable_snd ((hW'_m ψ hS₁).inter
            ((measurable_const.indicator (ℱ.le t B hB)) hS₂)),
          ← Measure.map_apply measurable_snd (hW'_m ψ hS₁),
          ← Measure.map_apply measurable_snd ((measurable_const.indicator (ℱ.le t B hB)) hS₂),
          hmp_snd.map_eq]
        exact hind0 S₁ S₂ hS₁ hS₂
      det_eq := fun ψ hψ hsupp ↦
        hmp_snd.quasiMeasurePreserving.ae_eq_comp ((hJ.det_eq ψ hψ hsupp).trans (hW'_ae ψ))
      rect_eq := fun a b ha hab hbT φ hφ Y hYm hYinf ↦ by
        have hcomb : J (fun z ω ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 * Y ((), ω) else 0) =ᵐ[P]
            fun ω ↦ Y ((), ω) * W' (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0) ω := by
          filter_upwards [hJ.rect_eq a b ha hab hbT φ hφ (fun ω ↦ Y ((), ω)) (hmeas_iff a Y hYm)
            (hYinf.comp_measurePreserving hmp_mk),
            hW'_ae (fun z ↦ if a < z.1 ∧ z.1 ≤ b then φ z.2 else 0)] with ω h1 h2; rw [h1, h2]
        exact (hmp_snd.quasiMeasurePreserving.ae_eq_comp hcomb).mono fun ⟨⟨⟩, ω⟩ hω ↦ hω
      map_add := fun G₁ G₂ h₁ h₂ ↦
        hmp_snd.quasiMeasurePreserving.ae_eq_comp
          (hJ.map_add _ _ (hpred_pull G₁ h₁) (hpred_pull G₂ h₂))
      map_smul := fun c G hG ↦
        hmp_snd.quasiMeasurePreserving.ae_eq_comp (hJ.map_smul c _ (hpred_pull G hG))
      isometry := fun G hG ↦ by
        obtain ⟨h1, h2, h3⟩ := hJ.isometry _ (hpred_pull G hG)
        have hmean : ∫ p : Unit × Ω, J' G p ∂P' = ∫ ω, J (fun z ω ↦ G z ((), ω)) ω ∂P := by
          simpa [P', μ₀, J'] using integral_prod_mul (μ := μ₀) (ν := P) (fun _ : Unit ↦ (1 : ℝ))
            (J (fun z ω ↦ G z ((), ω)))
        refine ⟨h1.comp_measurePreserving hmp_snd, hmean.trans h2, ?_⟩
        have hL : ∫ p : Unit × Ω, (J' G p) ^ 2 ∂P' =
            ∫ ω, (J (fun z ω ↦ G z ((), ω)) ω) ^ 2 ∂P := by
          simpa [P', J'] using integral_prod_mul (μ := μ₀) (ν := P) (fun _ : Unit ↦ (1 : ℝ))
            (fun ω ↦ (J (fun z ω ↦ G z ((), ω)) ω) ^ 2)
        let e_eq : (ℝ × ℝ) × Ω ≃ᵐ (ℝ × ℝ) × (Unit × Ω) :=
          { toFun := fun q ↦ (q.1, ((), q.2)), invFun := fun q ↦ (q.1, q.2.2)
            left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ ↦ rfl
            measurable_toFun := measurable_fst.prodMk (hmk_meas.comp measurable_snd)
            measurable_invFun := measurable_fst.prodMk (measurable_snd.comp measurable_snd) }
        have hmp_e_eq : MeasurePreserving e_eq (ν.prod P) (ν.prod P') :=
          (MeasurePreserving.id ν).prod hmp_mk
        have hR : ∫ q : (ℝ × ℝ) × (Unit × Ω), (G q.1 q.2) ^ 2 ∂(ν.prod P') =
            ∫ q : (ℝ × ℝ) × Ω, (G q.1 ((), q.2)) ^ 2 ∂(ν.prod P) :=
          (hmp_e_eq.integral_comp' (g := fun q : (ℝ × ℝ) × (Unit × Ω) ↦ (G q.1 q.2) ^ 2)).symm
        rw [hL, hR]; exact h3 }
  let H' : ℝ × ℝ → Unit × Ω → ℝ := fun z p ↦ H z p.2
  have hH'_pred : IsLinePredictableWalshIntegrand P' ℱ' T H' := hpred_push H hH
  let u' : lineWalshPredictableSubspace P' ℱ' T :=
    ⟨hH'_pred.memLp.toLp (Function.uncurry H'), hH'_pred.choose_spec⟩
  obtain ⟨B_prod, hBc, hBm, hBae⟩ := exists_continuous_mod_walsh_time hW' hW'_m hJ' u'
  refine ⟨fun t ω ↦ B_prod t ((), ω), fun ω ↦ hBc ((), ω),
    fun t ↦ (hBm t).comp hmk_meas, fun t ↦ ?_⟩
  have hpred_t := isLinePredictableWalshIntegrand_restrict_Iic (t : ℝ) hH'_pred
  have htr_eq :
      (⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := P') (t : ℝ)) u'.1,
        walshMulBddL2_Iic_mem_predictable (t : ℝ) u'⟩ :
        lineWalshPredictableSubspace P' ℱ' T) =
      ⟨hpred_t.memLp.toLp _, hpred_t.choose_spec⟩ := Subtype.ext (Lp.ext <| by
    filter_upwards [walshMulBddL2_coeFn_ae (memLp_top_Iic_spaceTime (μ := P') (t : ℝ)) u'.1,
      hH'_pred.memLp.coeFn_toLp, hpred_t.memLp.coeFn_toLp] with q h1 h2 h3
    rw [h1, h3]
    change (if q.1.1 ≤ (t : ℝ) then (1 : ℝ) else 0) * (u'.1 : (ℝ × ℝ) × (Unit × Ω) → ℝ) q =
      if q.1.1 ≤ (t : ℝ) then H' q.1 q.2 else 0
    rw [show (u'.1 : (ℝ × ℝ) × (Unit × Ω) → ℝ) q = H' q.1 q.2 from h2]
    by_cases hq : q.1.1 ≤ (t : ℝ) <;> simp [hq])
  have hJ'_eq : (hJ'.toLpIsometry ⟨walshMulBddL2 (memLp_top_Iic_spaceTime (μ := P') (t : ℝ)) u'.1,
      walshMulBddL2_Iic_mem_predictable (t : ℝ) u'⟩ : Unit × Ω → ℝ) =ᵐ[P']
      J' (fun z p ↦ if z.1 ≤ (t : ℝ) then H' z p else 0) := by
    rw [htr_eq]
    exact hJ'.toLpIsometry_coeFn_ae hpred_t.memLp hpred_t.choose_spec
  exact hmp_mk.quasiMeasurePreserving.ae_eq_comp ((hBae t).trans hJ'_eq)

private lemma isLinePredictableWalshIntegrand_ae_restrict_T {P : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    Function.uncurry (fun z ω ↦ if z.1 ≤ T then H z ω else 0) =ᵐ[
      posHalfLineSpaceTimeMeasure.prod P] Function.uncurry H := by
  let ν := posHalfLineSpaceTimeMeasure
  let f : (ℝ × ℝ) × Ω → ℝ := fun q ↦ if q.1.1 ≤ T then 1 else 0
  have hf_top : MemLp f ⊤ (ν.prod P) :=
    memLp_top_of_bound (Measurable.ite
      (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable 1
      (.of_forall fun q ↦ by dsimp only [f]; split_ifs <;> norm_num)
  let K : Submodule ℝ (Lp ℝ 2 (ν.prod P)) :=
    LinearMap.eqLocus (walshMulBddL2 hf_top).toLinearMap LinearMap.id
  have hgen : lineWalshPredictableGenSet P ℱ T ⊆ (K : Set (Lp ℝ 2 (ν.prod P))) := by
    rintro u (⟨ψ, _, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, _, _, hbT, _, _, _, rfl⟩)
    · change walshMulBddL2 hf_top (h_lp.toLp _) = h_lp.toLp _
      refine Lp.ext ?_
      filter_upwards [walshMulBddL2_coeFn_ae hf_top (h_lp.toLp _), h_lp.coeFn_toLp] with q h1 h2
      rw [h1, h2]; dsimp only [f]
      by_cases hq : q.1.1 ≤ T
      · simp [hq]
      · simp [hq, hsupp q.1 fun h ↦ hq h.2]
    · change walshMulBddL2 hf_top (h_lp.toLp _) = h_lp.toLp _
      refine Lp.ext ?_
      filter_upwards [walshMulBddL2_coeFn_ae hf_top (h_lp.toLp _), h_lp.coeFn_toLp] with q h1 h2
      rw [h1, h2]; dsimp only [f]
      by_cases hq : q.1.1 ≤ T
      · simp [hq]
      · simp [hq, show ¬ (a < q.1.1 ∧ q.1.1 ≤ b) from fun h ↦ hq (h.2.trans hbT)]
  have heq : walshMulBddL2 hf_top (hH.memLp.toLp (Function.uncurry H)) =
      hH.memLp.toLp (Function.uncurry H) := by
    have hmem : ∀ u ∈ lineWalshPredictableSubspace P ℱ T, walshMulBddL2 hf_top u = u := by
      intro u hu; rw [lineWalshPredictableSubspace_def] at hu
      exact (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen)
        (isClosed_eq (walshMulBddL2 hf_top).continuous continuous_id)) hu
    exact hmem _ hH.choose_spec
  filter_upwards [hH.memLp.coeFn_toLp, walshMulBddL2_coeFn_ae hf_top _, Lp.ext_iff.mp heq]
    with q h1 h2 h3
  have h23 : f q * (hH.memLp.toLp (Function.uncurry H) : (ℝ × ℝ) × Ω → ℝ) q =
      (hH.memLp.toLp (Function.uncurry H) : (ℝ × ℝ) × Ω → ℝ) q := h2.symm.trans h3
  rw [h1] at h23; dsimp only [f, Function.uncurry] at h23 ⊢
  by_cases hq : q.1.1 ≤ T
  · simp [hq]
  · simp only [hq, ↓reduceIte, zero_mul] at h23 ⊢; exact h23

private lemma isLinePredictableWalshIntegrand_ae_zero_of_nonpos {P : Measure Ω}
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : T ≤ 0) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    Function.uncurry H =ᵐ[posHalfLineSpaceTimeMeasure.prod P]
      Function.uncurry (0 : ℝ × ℝ → Ω → ℝ) := by
  let ν := posHalfLineSpaceTimeMeasure
  have hgen_bot : lineWalshPredictableGenSet P ℱ T ⊆
      ((⊥ : Submodule ℝ (Lp ℝ 2 (ν.prod P))) : Set (Lp ℝ 2 (ν.prod P))) := by
    rintro u (⟨ψ, _, h_lp, hsupp, rfl⟩ | ⟨a, b, φ, Y, h_lp, ha, hab, hbT, _, _, _, rfl⟩)
    · rw [SetLike.mem_coe, Submodule.mem_bot]; refine Lp.ext ?_
      filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (ν.prod P)] with q h1 h2
      rw [h1, h2, Pi.zero_apply]; exact hsupp q.1 fun h ↦ by linarith [h.1, h.2]
    · rw [SetLike.mem_coe, Submodule.mem_bot]; refine Lp.ext ?_
      filter_upwards [h_lp.coeFn_toLp, Lp.coeFn_zero ℝ 2 (ν.prod P)] with q h1 h2
      rw [h1, h2, Pi.zero_apply]; exact ite_eq_right fun h ↦ by linarith [h.1, h.2]
  have hsub_bot : lineWalshPredictableSubspace P ℱ T ≤ ⊥ := by
    rw [lineWalshPredictableSubspace_def]
    exact Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hgen_bot) isClosed_singleton
  have hu0 : hH.memLp.toLp (Function.uncurry H) = 0 := (Submodule.mem_bot ℝ).mp (hsub_bot hH.2)
  filter_upwards [hH.memLp.coeFn_toLp, hu0 ▸ Lp.coeFn_zero ℝ 2 (ν.prod P)] with q h1 h2
  rw [← h1, h2]; rfl

private lemma martingale_stopped_of_isAeMartingaleOn {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) {X : ℝ≥0 → Ω → ℝ} {X_raw : ℝ → Ω → ℝ}
    (hX_m : ∀ t : ℝ≥0, Measurable (X t))
    (hae : (∀ t ∈ Icc (0 : ℝ) T, Integrable (X_raw t) P) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∃ Y : Ω → ℝ, Measurable[ℱ t] Y ∧ X_raw t =ᵐ[P] Y) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, s ≤ t → P[X_raw t | ℱ s] =ᵐ[P] X_raw s))
    (hX_ae : ∀ t : ℝ≥0, X t =ᵐ[P] X_raw ((min t ⟨T, hT.le⟩ : ℝ≥0) : ℝ)) :
    Martingale X (nnrealAugFiltration ℱ P) P := by
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  refine martingale_nnrealAugFiltration_of_isAeMartingale hX_m
    (fun t ↦ (hae.1 ((min t T_nn : ℝ≥0) : ℝ) ⟨(min t T_nn).coe_nonneg,
      NNReal.coe_le_coe.mpr (min_le_right _ _)⟩).congr (hX_ae t).symm)
    (fun t ↦ by
      obtain ⟨Y, hYm, hYae⟩ := hae.2.1 ((min t T_nn : ℝ≥0) : ℝ)
        ⟨(min t T_nn).coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right _ _)⟩
      exact ⟨Y, hYm.mono (ℱ.mono (NNReal.coe_le_coe.mpr (min_le_left t T_nn))) le_rfl,
        (hX_ae t).trans hYae⟩)
    (fun s t hst ↦ by
      by_cases hs : s ≤ T_nn
      · have hms : ((min s T_nn : ℝ≥0) : ℝ) = (s : ℝ) := by rw [min_eq_left hs]
        have hle : ((min s T_nn : ℝ≥0) : ℝ) ≤ ((min t T_nn : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr (min_le_min_right T_nn hst)
        refine (condExp_congr_ae (hX_ae t)).trans ?_
        rw [← hms]
        exact (hae.2.2 ((min s T_nn : ℝ≥0) : ℝ) ⟨(min s T_nn).coe_nonneg,
          NNReal.coe_le_coe.mpr (min_le_right _ _)⟩ ((min t T_nn : ℝ≥0) : ℝ)
          ⟨(min t T_nn).coe_nonneg, NNReal.coe_le_coe.mpr (min_le_right _ _)⟩ hle).trans
          (hX_ae s).symm
      · have hT_le_s : T_nn ≤ s := le_of_not_ge hs
        have hms : ((min s T_nn : ℝ≥0) : ℝ) = T := by rw [min_eq_right hT_le_s]; rfl
        have hmt : ((min t T_nn : ℝ≥0) : ℝ) = T := by rw [min_eq_right (hT_le_s.trans hst)]; rfl
        obtain ⟨YT, hYTm, hYTae⟩ := hae.2.1 T ⟨hT.le, le_rfl⟩
        have hYT_s : StronglyMeasurable[ℱ (s : ℝ)] YT :=
          (hYTm.mono (ℱ.mono (NNReal.coe_le_coe.mpr hT_le_s)) le_rfl).stronglyMeasurable
        have hMT_eq : X t =ᵐ[P] YT := by
          have h1 := hX_ae t; rw [hmt] at h1; exact h1.trans hYTae
        have hMS_eq : X s =ᵐ[P] YT := by
          have h1 := hX_ae s; rw [hms] at h1; exact h1.trans hYTae
        exact (condExp_congr_ae hMT_eq).trans ((condExp_of_stronglyMeasurable (ℱ.le (s : ℝ)) hYT_s
          ((hae.1 T ⟨hT.le, le_rfl⟩).congr hYTae)).eventuallyEq.trans hMS_eq.symm))

private lemma exists_walsh_quadVar_process {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ mΩ} {T : ℝ} (hT : 0 < T) {H : ℝ × ℝ → Ω → ℝ}
    (hH : IsLinePredictableWalshIntegrand P ℱ T H) :
    let ν := posHalfLineSpaceTimeMeasure
    let T_nn : ℝ≥0 := ⟨T, hT.le⟩
    let H_m : (ℝ × ℝ) × Ω → ℝ := hH.memLp.aestronglyMeasurable.mk (Function.uncurry H)
    ∃ A : ℝ≥0 → Ω → ℝ,
      (∀ t : ℝ≥0, Measurable (A t)) ∧ (∀ ω, A 0 ω = 0) ∧
      (∀ ω, Monotone (fun t : ℝ≥0 ↦ A t ω)) ∧ (∀ ω, Continuous (fun t : ℝ≥0 ↦ A t ω)) ∧
      StronglyAdapted (nnrealAugFiltration ℱ P) A ∧
      (∀ t : ℝ≥0, A t =ᵐ[P]
        fun ω ↦ ∫ z, (if z.1 ≤ ((min t T_nn : ℝ≥0) : ℝ) then H z ω else 0) ^ 2 ∂ν) ∧
      (∫⁻ ω, ENNReal.ofReal (A T_nn ω) ^ ((1 : ℝ)) ∂P = ∫⁻ ω, ENNReal.ofReal (A T_nn ω) ∂P) ∧
      (∀ p : ℝ, 0 < p → ∫⁻ ω, ENNReal.ofReal (A T_nn ω) ^ (p / 2) ∂P =
        ∫⁻ ω, (∫⁻ z, ‖H_m (z, ω)‖ₑ ^ (2 : ℝ) ∂ν) ^ (p / 2) ∂P) := by
  intro ν T_nn H_m
  have hHm_meas : Measurable H_m := hH.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hHm_ae : Function.uncurry H =ᵐ[ν.prod P] H_m := hH.memLp.aestronglyMeasurable.ae_eq_mk
  have hHm_sq_int : Integrable (fun q : (ℝ × ℝ) × Ω ↦ H_m q ^ 2) (ν.prod P) :=
    hH.memLp.integrable_sq.congr (hHm_ae.mono fun q hq ↦ by dsimp only; rw [hq])
  let Gset : Set Ω := {ω | ∫⁻ z, ENNReal.ofReal (H_m (z, ω) ^ 2) ∂ν < ⊤}
  have hGset_m : MeasurableSet Gset :=
    measurableSet_lt (((hHm_meas.pow_const 2).ennreal_ofReal).lintegral_prod_left') measurable_const
  have hGset_ae : ∀ᵐ ω ∂P, ω ∈ Gset := by
    filter_upwards [hHm_sq_int.prod_left_ae] with ω hω
    change ∫⁻ z, ENNReal.ofReal (H_m (z, ω) ^ 2) ∂ν < ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hω (.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hGset_int : ∀ ω ∈ Gset, Integrable (fun z ↦ H_m (z, ω) ^ 2) ν := fun ω hω ↦
    ⟨(hHm_meas.comp measurable_prodMk_right).pow_const 2 |>.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)]; exact hω⟩
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if ω ∈ Gset then ∫ z, (if z.1 ≤ ((min t T_nn : ℝ≥0) : ℝ) then H_m (z, ω) ^ 2 else 0) ∂ν else 0
  have hA_meas : ∀ t : ℝ≥0, Measurable (A t) := fun t ↦
    ((Measurable.ite (measurableSet_le (measurable_fst.comp measurable_fst) measurable_const)
      (hHm_meas.pow_const 2) measurable_const).stronglyMeasurable.integral_prod_left'.measurable
      ).ite hGset_m measurable_const
  have hHm_slice_ae : ∀ᵐ ω ∂P, (fun z ↦ H z ω) =ᵐ[ν] fun z ↦ H_m (z, ω) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := P) (ν := ν)).quasiMeasurePreserving.ae hHm_ae)
  have hA_ae : ∀ t : ℝ≥0, A t =ᵐ[P]
      fun ω ↦ ∫ z, (if z.1 ≤ ((min t T_nn : ℝ≥0) : ℝ) then H z ω else 0) ^ 2 ∂ν := fun t ↦ by
    filter_upwards [hGset_ae, hHm_slice_ae] with ω hω hslice
    dsimp only [A]; rw [ite_eq_left hω]
    refine integral_congr_ae (hslice.symm.mono fun z hz ↦ ?_)
    dsimp only at hz ⊢
    by_cases h1 : z.1 ≤ ((min t T_nn : ℝ≥0) : ℝ)
    · rw [ite_eq_left h1, ite_eq_left h1, hz]
    · rw [ite_eq_right h1, ite_eq_right h1, zero_pow two_ne_zero]
  refine ⟨A, hA_meas, fun ω ↦ ?_, fun ω s t hst ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_, hA_ae,
    by simp, fun p _ ↦ ?_⟩
  · dsimp only [A]; split_ifs with hω
    · refine integral_eq_zero_of_ae ?_
      have hpos : ∀ᵐ z ∂ν, 0 < z.1 := by
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
        exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [hpos] with z hz; simp [not_le.mpr hz]
    · rfl
  · dsimp only [A]; split_ifs with hω
    · have hint_r : ∀ r : ℝ, Integrable (fun z ↦ if z.1 ≤ r then H_m (z, ω) ^ 2 else 0) ν :=
        fun r ↦ (hGset_int ω hω).mono' (Measurable.ite (measurableSet_le measurable_fst
          measurable_const) ((hHm_meas.comp measurable_prodMk_right).pow_const 2)
          measurable_const).aestronglyMeasurable (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp [sq_nonneg])
      refine integral_mono (hint_r _) (hint_r _) fun z ↦ ?_
      have hle : ((min s T_nn : ℝ≥0) : ℝ) ≤ ((min t T_nn : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr (min_le_min_right T_nn hst)
      by_cases h1 : z.1 ≤ ((min s T_nn : ℝ≥0) : ℝ)
      · rw [ite_eq_left h1, ite_eq_left (h1.trans hle)]
      · rw [ite_eq_right h1]; split_ifs <;> simp [sq_nonneg]
    · exact le_rfl
  · dsimp only [A]; by_cases hω : ω ∈ Gset
    · simp_rw [ite_eq_left hω]; rw [continuous_iff_seqContinuous]; intro u t hut
      refine tendsto_integral_of_dominated_convergence (fun z ↦ H_m (z, ω) ^ 2)
        (fun _ ↦ (Measurable.ite (measurableSet_le measurable_fst measurable_const)
          ((hHm_meas.comp measurable_prodMk_right).pow_const 2) measurable_const
          ).aestronglyMeasurable) (hGset_int ω hω)
        (fun _ ↦ .of_forall fun z ↦ by
          rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]; split_ifs <;> simp [sq_nonneg]) ?_
      have hne_ae : ∀ᵐ z ∂ν, z.1 ≠ ((min t T_nn : ℝ≥0) : ℝ) := by
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
        exact Measure.quasiMeasurePreserving_fst.ae
          (ae_restrict_of_ae (ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ _} = 0)))
      have hut_min : Tendsto (fun n ↦ ((min (u n) T_nn : ℝ≥0) : ℝ)) atTop
          (𝓝 ((min t T_nn : ℝ≥0) : ℝ)) :=
        ((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).continuousAt).tendsto
          |>.comp hut
      filter_upwards [hne_ae] with z hz
      rcases lt_or_gt_of_ne hz with hlt | hgt
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hut_min.eventually (Ioi_mem_nhds hlt)] with n hn
        rw [ite_eq_left hlt.le, ite_eq_left hn.le]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hut_min.eventually (Iio_mem_nhds hgt)] with n hn
        rw [ite_eq_right (not_le.mpr hgt), ite_eq_right (not_le.mpr hn)]
    · simp_rw [ite_eq_right hω]; exact continuous_const
  · obtain ⟨Y, hYm, hYae⟩ := hH.adapted_integral_sq_restrict (t := ((min t T_nn : ℝ≥0) : ℝ))
    have hYm' : Measurable[ℱ (t : ℝ)] Y :=
      hYm.mono (ℱ.mono (NNReal.coe_le_coe.mpr (min_le_left t T_nn))) le_rfl
    exact (show Measurable[nnrealAugFiltration ℱ P t] (A t) from fun s hs ↦
      (ℱ.measurableSet_ambientNullAugmentation_iff P (t : ℝ) _).mpr
        ⟨hA_meas t hs, Y ⁻¹' s, hYm' hs, ((hA_ae t).trans hYae).preimage s⟩).stronglyMeasurable
  · have hsub_slice : ∀ᵐ ω ∂P, (fun z ↦ if z.1 ≤ T then H z ω else 0) =ᵐ[ν] fun z ↦ H z ω :=
      Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := P) (ν := ν)
        ).quasiMeasurePreserving.ae (isLinePredictableWalshIntegrand_ae_restrict_T hH))
    refine lintegral_congr_ae ?_
    filter_upwards [hA_ae T_nn, hsub_slice, hGset_ae, hHm_slice_ae] with ω h1 h2 hω hslice
    have hAT : A T_nn ω = ∫ z, (H_m (z, ω)) ^ 2 ∂ν := by
      rw [h1, min_self]
      refine integral_congr_ae ((h2.and hslice).mono fun z ⟨hz1, hz2⟩ ↦ ?_)
      change (if z.1 ≤ T then H z ω else 0) ^ 2 = H_m (z, ω) ^ 2
      dsimp only at hz1 hz2; rw [hz1, hz2]
    rw [hAT, ofReal_integral_eq_lintegral_ofReal (hGset_int ω hω) (.of_forall fun _ ↦ sq_nonneg _)]
    congr 1; refine lintegral_congr fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
      Real.rpow_two, sq_abs]

/-- **Real-$p$ Walsh Burkholder--Davis--Gundy--Minkowski inequality (under standard Lean axioms)**:
  for every adapted
whole-line Walsh stochastic integral `IsLineWalshIntegralFor P ℱ T W J` and every real $p \ge 2$,
with explicit constant `bdgConst p ^ (2 / p) > 0`, every predictable integrand $H \in \mathcal{P}_T$
with $\int (\mathbb{E}|H(z)|^p)^{2/p}\,d\nu(z) < \infty$ satisfies $J(H) \in L^p(P)$ and
$$\bigl(\mathbb{E}|J(H)|^p\bigr)^{2/p} \le
  \mathrm{bdgConst}(p)^{2/p} \int_{(0, \infty) \times \mathbb{R}}
    \bigl(\mathbb{E}|H(z)|^p\bigr)^{2/p}\,d\nu(z).$$ -/
theorem IsLineWalshIntegralFor.bdg_lp {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C > (0 : ℝ), ∀ H : ℝ × ℝ → Ω → ℝ,
      IsLinePredictableWalshIntegrand P ℱ T H →
      (∀ z : ℝ × ℝ, MemLp (H z) (ENNReal.ofReal p) P) →
      Integrable (fun z : ℝ × ℝ ↦ (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p))
        posHalfLineSpaceTimeMeasure →
      MemLp (J H) (ENNReal.ofReal p) P ∧
        (∫ ω, |J H ω| ^ p ∂P) ^ (2 / p) ≤
          C * ∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂posHalfLineSpaceTimeMeasure := by
  classical
  have : IsProbabilityMeasure P := hJ.whiteNoise.isProbabilityMeasure
  let ν := posHalfLineSpaceTimeMeasure
  have hp0 : 0 < p := by linarith
  have h2p : 0 < 2 / p := by positivity
  let C : ℝ := (bdgConst p) ^ (2 / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (bdgConst_pos p) _
  refine ⟨C, hC_pos, fun H hH hHp hint ↦ ?_⟩
  by_cases hT : 0 < T
  · let T_nn : ℝ≥0 := ⟨T, hT.le⟩
    obtain ⟨B, hBc, hBm, hBae⟩ := exists_continuous_mod_walsh_time_self hJ hH
    have hB0_ae : B 0 =ᵐ[P] 0 := by
      refine (hBae 0).trans ((hJ.congr_ae (isLinePredictableWalshIntegrand_restrict_Iic 0 hH) ?_
        ).trans hJ.map_zero_ae_eq)
      have hpos : ∀ᵐ z ∂ν, 0 < z.1 := by
        dsimp only [ν]; rw [posHalfLineSpaceTimeMeasure_def]
        exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpos] with q hq
      simp [Function.uncurry, not_le.mpr hq]
    let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ B (min t T_nn) ω - B 0 ω
    have hM_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ M t ω) := fun ω ↦
      ((hBc ω).comp (continuous_id.min continuous_const)).sub continuous_const
    have hM_meas : ∀ t : ℝ≥0, Measurable (M t) := fun t ↦ (hBm (min t T_nn)).sub (hBm 0)
    have hM0 : ∀ ω, M 0 ω = 0 := fun ω ↦ by simp [M]
    have hM_ae : ∀ t : ℝ≥0, M t =ᵐ[P]
        J (fun z ω ↦ if z.1 ≤ ((min t T_nn : ℝ≥0) : ℝ) then H z ω else 0) := fun t ↦ by
      filter_upwards [hBae (min t T_nn), hB0_ae] with ω h1 h2
      dsimp only [M]; rw [h1, show B 0 ω = 0 from h2, sub_zero]
    have hMT_ae : M T_nn =ᵐ[P] J H := (hM_ae T_nn).trans (by
      rw [min_self]; exact hJ.congr_ae (isLinePredictableWalshIntegrand_restrict_Iic T hH)
        (isLinePredictableWalshIntegrand_ae_restrict_T hH))
    let H_m : (ℝ × ℝ) × Ω → ℝ := hH.memLp.aestronglyMeasurable.mk (Function.uncurry H)
    have hHm_meas : Measurable H_m := hH.memLp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hHm_ae : Function.uncurry H =ᵐ[ν.prod P] H_m := hH.memLp.aestronglyMeasurable.ae_eq_mk
    obtain ⟨A, hA_meas, hA0, hA_mono, hA_cont, hA_sa, hA_ae, _, hA_rpow⟩ :=
      exists_walsh_quadVar_process hT hH
    have hM_mart := martingale_stopped_of_isAeMartingaleOn hT hM_meas (hJ.isAeMartingaleOn hH) hM_ae
    have hQV_mart : Martingale (fun t ω ↦ M t ω ^ 2 - A t ω) (nnrealAugFiltration ℱ P) P :=
      martingale_stopped_of_isAeMartingaleOn hT (fun t ↦ ((hM_meas t).pow_const 2).sub (hA_meas t))
        (hJ.quad_isAeMartingaleOn hH) (fun t ↦ by
          filter_upwards [hM_ae t, hA_ae t] with ω h1 h2; rw [h1, h2])
    have hbdg_enn : ∫⁻ ω, ‖J H ω‖ₑ ^ p ∂P ≤
        ENNReal.ofReal (bdgConst p) *
          ∫⁻ ω, (∫⁻ z, ‖H_m (z, ω)‖ₑ ^ (2 : ℝ) ∂ν) ^ (p / 2) ∂P := by
      have h0 := lintegral_enorm_rpow_le_of_martingale_quadVar
        hM_mart hM_cont hM0 hA_sa hA_cont hA_mono hA0 hQV_mart T_nn hp0
      have hEq : ∫⁻ ω, ‖M T_nn ω‖ₑ ^ p ∂P = ∫⁻ ω, ‖J H ω‖ₑ ^ p ∂P :=
        lintegral_congr_ae (hMT_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
      rw [hEq, hA_rpow p hp0] at h0
      exact h0
    have hmink := lintegral_rpow_lintegral_le (ν := ν) (P := P) (by linarith : 1 ≤ p / 2)
      (f := fun q : (ℝ × ℝ) × Ω ↦ ‖H_m q‖ₑ ^ (2 : ℝ)) (hHm_meas.eNorm.pow_const (2 : ℝ))
    have hmink_rhs : ∫⁻ z, (∫⁻ ω, (‖H_m (z, ω)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂P) ^ (1 / (p / 2)) ∂ν =
        ENNReal.ofReal (∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦
        Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
      refine lintegral_congr_ae ((Measure.ae_ae_of_ae_prod hHm_ae).mono fun z hz ↦ ?_)
      have hint_p : Integrable (fun ω ↦ |H z ω| ^ p) P := by
        simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
          (hHp z).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      have hinner : ∫⁻ ω, (‖H_m (z, ω)‖ₑ ^ (2 : ℝ)) ^ (p / 2) ∂P =
          ENNReal.ofReal (∫ ω, |H z ω| ^ p ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_p
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        refine lintegral_congr_ae (hz.mono fun ω hω ↦ ?_)
        dsimp only [Function.uncurry] at hω ⊢
        rw [← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero, ← hω, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
      dsimp only
      rw [hinner, show 1 / (p / 2) = 2 / p by field_simp,
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) h2p.le]
    have hpow2p : (∫⁻ ω, ‖J H ω‖ₑ ^ p ∂P) ^ (2 / p) ≤
        ENNReal.ofReal (C * ∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂ν) :=
      calc (∫⁻ ω, ‖J H ω‖ₑ ^ p ∂P) ^ (2 / p)
          ≤ (ENNReal.ofReal (bdgConst p) *
              ∫⁻ ω, (∫⁻ z, ‖H_m (z, ω)‖ₑ ^ (2 : ℝ) ∂ν) ^ (p / 2) ∂P) ^ (2 / p) :=
            ENNReal.rpow_le_rpow hbdg_enn h2p.le
        _ = ENNReal.ofReal C *
              (∫⁻ ω, (∫⁻ z, ‖H_m (z, ω)‖ₑ ^ (2 : ℝ) ∂ν) ^ (p / 2) ∂P) ^ (1 / (p / 2)) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ h2p.le,
              ENNReal.ofReal_rpow_of_nonneg (bdgConst_nonneg p) h2p.le,
              show 1 / (p / 2) = 2 / p by field_simp]
        _ ≤ ENNReal.ofReal C * ENNReal.ofReal (∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂ν) := by
            rw [← hmink_rhs]; gcongr
        _ = ENNReal.ofReal (C * ∫ z, (∫ ω, |H z ω| ^ p ∂P) ^ (2 / p) ∂ν) :=
            (ENNReal.ofReal_mul hC_pos.le).symm
    have hfin_p : ∫⁻ ω, ‖J H ω‖ₑ ^ p ∂P < ⊤ := by
      have h1 := ENNReal.rpow_lt_top_of_nonneg (by positivity : (0 : ℝ) ≤ p / 2)
        (hpow2p.trans_lt ENNReal.ofReal_lt_top).ne
      rwa [← ENNReal.rpow_mul, show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'],
        ENNReal.rpow_one] at h1
    have hJH_mem : MemLp (J H) (ENNReal.ofReal p) P := by
      change eLpNorm (J H) (ENNReal.ofReal p) P < ⊤
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top (hJ.isometry H hH).1.aestronglyMeasurable,
        ENNReal.toReal_ofReal hp0.le]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hfin_p.ne
    refine ⟨hJH_mem, ?_⟩
    have hint_JH : Integrable (fun ω ↦ |J H ω| ^ p) P := by
      simpa [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs] using
        hJH_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    have hL_ofReal : (∫⁻ ω, ‖J H ω‖ₑ ^ p ∂P) ^ (2 / p) =
        ENNReal.ofReal ((∫ ω, |J H ω| ^ p ∂P) ^ (2 / p)) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) h2p.le,
        ofReal_integral_eq_lintegral_ofReal hint_JH
          (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; exact lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    rw [hL_ofReal] at hpow2p
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_pos.le
      (integral_nonneg fun _ ↦ Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))).mp hpow2p
  · have hJH_zero : J H =ᵐ[P] 0 := (hJ.congr_ae hH
      (isLinePredictableWalshIntegrand_ae_zero_of_nonpos (le_of_not_gt hT) hH)).trans
        hJ.map_zero_ae_eq
    refine ⟨(MemLp.zero : MemLp (0 : Ω → ℝ) _ P).ae_eq hJH_zero.symm, ?_⟩
    have h0 : (∫ ω, |J H ω| ^ p ∂P) ^ (2 / p) = 0 := by
      have hInt : ∫ ω, |J H ω| ^ p ∂P = ∫ _ : Ω, (0 : ℝ) ∂P :=
        integral_congr_ae (hJH_zero.mono fun ω hω ↦ by
          dsimp only [Pi.zero_apply] at hω ⊢; rw [hω, abs_zero, Real.zero_rpow hp0.ne'])
      rw [hInt, integral_zero, Real.zero_rpow h2p.ne']
    rw [h0]; exact mul_nonneg hC_pos.le (integral_nonneg fun _ ↦
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)

/-- Every adapted whole-line Walsh stochastic integral `IsLineWalshIntegralFor P ℱ T W J`
unconditionally satisfies `IsWalshIntegralBDG P ℱ T W J` under standard Lean axioms. -/
theorem isWalshIntegralBDG_of_isLineWalshIntegralFor {P : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor P ℱ T W J) :
    IsWalshIntegralBDG P ℱ T W J where
  toIsLineWalshIntegralFor := hJ
  adapted_of_support _ ht _ hH hsupp := hJ.adapted_of_support ht hH hsupp
  bdg_lp p hp := hJ.bdg_lp p hp
  pull_out_factor _ ha haT _ hψ hsupp _ hYm hY2 :=
    hJ.pull_out_factor ha haT hψ hsupp hYm hY2

/-- For every causal space-time white noise $W$ and every horizon $T \in \mathbb{R}$, the canonical
adapted Walsh integral `lineWalshIntegral P ℱ T W` satisfies `IsWalshIntegralBDG P ℱ T W` under
standard Lean axioms. -/
theorem isWalshIntegralBDG_lineWalshIntegral {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {T : ℝ}
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsCausalLineWhiteNoise P ℱ W) :
    IsWalshIntegralBDG P ℱ T W (lineWalshIntegral P ℱ T W) :=
  isWalshIntegralBDG_of_isLineWalshIntegralFor (isLineWalshIntegralFor_lineWalshIntegral hW)

/-- Positive `[Nontrivial]` witness at **arbitrary** horizon $T \in \mathbb{R}$ (in particular
$T > 0$): canonical causal whole-line space-time white noise with its canonical BDG Walsh
stochastic integral. -/
theorem exists_isWalshIntegralBDG_pos_horizon (T : ℝ) :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ),
      IsWalshIntegralBDG P ℱ T W J :=
  let ⟨Ω, hN, mΩ, P, ℱ, W, hW⟩ := exists_isCausalLineWhiteNoise_nontrivial
  ⟨Ω, hN, mΩ, P, ℱ, W, lineWalshIntegral P ℱ T W, isWalshIntegralBDG_lineWalshIntegral hW⟩

end RealWalshBDG

end ProbabilityTheory
