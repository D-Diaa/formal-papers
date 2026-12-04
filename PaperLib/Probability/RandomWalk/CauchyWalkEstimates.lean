module

public import PaperLib.Analysis.Convolution.RadialMonotoneConvolution
public import PaperLib.Probability.RandomWalk.IntermittentSearch
public import PaperLib.Probability.RandomWalk.LevyCoordProjection
public import PaperLib.Probability.RandomWalk.LevyWalk
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.RandomWalk.LevyWalkAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Quantitative Path and Density Estimates for Truncated 3D Cauchy Walks

Quantitative spatial estimates for 3D continuous truncated Cauchy walks
`Z m ω = additivePath 0 (fun s ↦ V s ω) m` with i.i.d. increments of law
`levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)` (`1 < L`), under
standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal NNReal Topology RealInnerProductSpace

namespace ProbabilityTheory

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### Internal Helpers -/

section Helpers

private lemma normConst_two_half_le (L : ℝ) : (1 / 2 : ℝ) ≤ levyNormConst 2 (ENNReal.ofReal L) := by
  have h := (levyNormConst_bounds (by norm_num : (1 : ℝ) < 2) (ENNReal.ofReal L)).1
  norm_num at h; exact h

private lemma isProbabilityMeasure_cauchyVec (L : ℝ) :
    IsProbabilityMeasure (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) :=
  isProbabilityMeasure_levyStepVectorMeasure (by norm_num : (1 : ℝ) < 2) (ENNReal.ofReal L)

private lemma hasLaw_measure_preimage {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {X : Ω → α} {μ : Measure α} (hX : HasLaw X μ P) {S : Set α}
    (hS : MeasurableSet S) : P (X ⁻¹' S) = μ S := by
  rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hS, hX.map_eq]

private lemma hasLaw_prefix_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → E3} {ν : Measure E3} (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) ν P) (m : ℕ) :
    HasLaw (fun ω (j : Fin m) ↦ V j ω) (Measure.pi (fun _ : Fin m ↦ ν)) P where
  aemeasurable := AEMeasurable.of_eval fun j ↦ (hV_law j).aemeasurable
  map_eq := by
    rw [iIndepFun.map_fun_eq_pi_map (ι := Fin m) (f := fun j ω ↦ V (j : ℕ) ω)
      (fun j ↦ (hV_law j).aemeasurable) (hV_indep.precomp Fin.val_injective)]
    congr 1; funext j; exact (hV_law j).map_eq

private lemma hasLaw_additivePath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → E3} {L : ℝ} (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) P) {m : ℕ}
    (hm : 1 ≤ m) :
    HasLaw (fun ω ↦ additivePath 0 (fun j ↦ V j ω) m)
      (volume.withDensity (iterLConvolution volume
        (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) (m - 1))) P := by
  have _ := isProbabilityMeasure_cauchyVec L
  have hdens := levyStepVectorMeasure_eq_withDensity_3D 2 (ENNReal.ofReal L)
  have _ : IsProbabilityMeasure (volume.withDensity (levyStepVectorDensity3D 2 (ENNReal.ofReal L)))
    := by
    rwa [← hdens]
  simpa only [additivePath_def, zero_add] using hasLaw_sum_withDensity_iterLConvolution
    (measurable_levyStepVectorDensity3D 2 (ENNReal.ofReal L)) hV_indep
    (fun k ↦ by rw [← hdens]; exact hV_law k) hm

private lemma isRadiallyDecreasing_cauchyIter (L : ℝ) (n : ℕ) :
    IsRadiallyDecreasingENNReal
      (iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) n) :=
  isRadiallyDecreasingENNReal_iterLConvolution volume (isRadiallyDecreasingENNReal_iff.mpr
    (levyStepVectorDensity3D_antitone (by norm_num : (0 : ℝ) ≤ 2) (ENNReal.ofReal L))) n

private lemma lintegral_cauchyIter_eq_one (L : ℝ) (n : ℕ) :
    ∫⁻ x : E3, iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) n x = 1 := by
  have _ := isProbabilityMeasure_cauchyVec L
  have h1 : ∫⁻ x : E3, levyStepVectorDensity3D 2 (ENNReal.ofReal L) x = 1 := by
    have hu := measure_univ (μ := levyStepVectorMeasure E3 2 (ENNReal.ofReal L))
    rwa [levyStepVectorMeasure_eq_withDensity_3D, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ] at hu
  rw [lintegral_iterLConvolution (measurable_levyStepVectorDensity3D 2 (ENNReal.ofReal L)) n, h1,
    one_pow]

private lemma iterLConvolution_add_add_one {G : Type*} [MeasurableSpace G] [AddCommGroup G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant]
    {f : G → ℝ≥0∞} (hf : Measurable f) (a b : ℕ) :
    iterLConvolution μ f (a + b + 1) = iterLConvolution μ f a ⋆ₗ[μ] iterLConvolution μ f b := by
  induction b with
  | zero => rw [Nat.add_zero, iterLConvolution_succ, iterLConvolution_zero]
  | succ b ih =>
    rw [show a + (b + 1) + 1 = a + b + 1 + 1 by omega, iterLConvolution_succ, ih,
      ← lconvolution_assoc (measurable_iterLConvolution hf a) (measurable_iterLConvolution hf b) hf,
      ← iterLConvolution_succ]

private lemma cauchyStepVec_closedBall_eq {L r : ℝ} :
    levyStepVectorMeasure E3 2 (ENNReal.ofReal L) (Metric.closedBall (0 : E3) r) =
      levyStepLenMeasure 2 (ENNReal.ofReal L) (Set.Iic r) := by
  rw [← map_norm_levyStepVectorMeasure (E := E3) 2 (ENNReal.ofReal L),
    Measure.map_apply continuous_norm.measurable measurableSet_Iic]
  congr 1; ext x; simp [Metric.mem_closedBall, dist_zero_right]

private lemma cauchyStepVec_Ici_norm_eq {L r : ℝ} :
    levyStepVectorMeasure E3 2 (ENNReal.ofReal L) {x : E3 | r ≤ ‖x‖} =
      levyStepLenMeasure 2 (ENNReal.ofReal L) (Set.Ici r) := by
  rw [← map_norm_levyStepVectorMeasure (E := E3) 2 (ENNReal.ofReal L),
    Measure.map_apply continuous_norm.measurable measurableSet_Ici]; rfl

private def finPartialSum {m : ℕ} (v : Fin m → E3) (s : ℕ) : E3 :=
  ∑ j ∈ Finset.range s, if h : j < m then v ⟨j, h⟩ else 0

private lemma measurable_finPartialSum (m s : ℕ) :
    Measurable (fun v : Fin m → E3 ↦ finPartialSum v s) :=
  Finset.measurable_sum _ fun j _ ↦ by
    by_cases h : j < m
    · rw [show (fun v : Fin m → E3 ↦ if h' : j < m then v ⟨j, h'⟩ else 0) =
          fun v ↦ v ⟨j, h⟩ by ext v; simp only [h, dite_true]]
      exact measurable_pi_apply (⟨j, h⟩ : Fin m)
    · simp only [h, dite_false, measurable_const]

private lemma finPartialSum_additivePath {Ω : Type*} (V : ℕ → Ω → E3) (m : ℕ) {s : ℕ}
    (hs : s ≤ m) (ω : Ω) :
    finPartialSum (fun j : Fin m ↦ V j ω) s = additivePath 0 (fun j ↦ V j ω) s := by
  rw [additivePath_def, zero_add, finPartialSum]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [lt_of_lt_of_le (Finset.mem_range.mp hj) hs]

private lemma finPartialSum_succ {m : ℕ} (v : Fin m → E3) (j : Fin m) :
    finPartialSum v (j + 1) - finPartialSum v j = v j := by
  simp [finPartialSum, Finset.sum_range_succ, j.isLt]

private lemma measurableSet_exists_finPartialSum_ge (m : ℕ) (d : ℝ) :
    MeasurableSet {v : Fin m → E3 | ∃ s ≤ m, d ≤ ‖finPartialSum v s‖} := by
  rw [show {v : Fin m → E3 | ∃ s ≤ m, d ≤ ‖finPartialSum v s‖} =
    ⋃ s ∈ Finset.range (m + 1), {v : Fin m → E3 | d ≤ ‖finPartialSum v s‖} by ext v; simp]
  exact Finset.measurableSet_biUnion _ fun s _ ↦ measurableSet_le measurable_const
    (continuous_norm.measurable.comp (measurable_finPartialSum m s))

private lemma preimage_exists_norm_ge {Ω : Type*} (V : ℕ → Ω → E3) (m : ℕ) (d : ℝ) :
    {ω | ∃ s ≤ m, d ≤ ‖additivePath 0 (fun j ↦ V j ω) s‖} =
      (fun ω (j : Fin m) ↦ V j ω) ⁻¹' {v : Fin m → E3 | ∃ s ≤ m, d ≤ ‖finPartialSum v s‖} := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  exact exists_congr fun s ↦ and_congr_right fun hs ↦ by rw [finPartialSum_additivePath V m hs ω]

private def firstExitFinSet (m : ℕ) (d : ℝ) (s : ℕ) : Set (Fin m → E3) :=
  {v | (∀ j < s, ‖finPartialSum v j‖ < d) ∧ d ≤ ‖finPartialSum v s‖}

private lemma measurableSet_firstExitFinSet (m : ℕ) (d : ℝ) (s : ℕ) :
    MeasurableSet (firstExitFinSet m d s) := by
  rw [firstExitFinSet, show {v : Fin m → E3 | (∀ j < s, ‖finPartialSum v j‖ < d) ∧
      d ≤ ‖finPartialSum v s‖} = (⋂ j ∈ Finset.range s, {v | ‖finPartialSum v j‖ < d}) ∩
      {v | d ≤ ‖finPartialSum v s‖} by ext v; simp]
  exact (Finset.measurableSet_biInter _ fun j _ ↦ measurableSet_lt (continuous_norm.measurable.comp
    (measurable_finPartialSum m j)) measurable_const).inter (measurableSet_le measurable_const
    (continuous_norm.measurable.comp (measurable_finPartialSum m s)))

private lemma pairwiseDisjoint_firstExitFinSet (m : ℕ) (d : ℝ) :
    Pairwise fun s₁ s₂ ↦ Disjoint (firstExitFinSet m d s₁) (firstExitFinSet m d s₂) := by
  intro s₁ s₂ hne; rw [Set.disjoint_left]; intro v h₁ h₂
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact not_le.mpr (h₂.1 s₁ hlt) h₁.2
  · exact not_le.mpr (h₁.1 s₂ hlt) h₂.2

private lemma exists_norm_ge_subset_biUnion_firstExit {m : ℕ} {d : ℝ} (hd : 0 < d) :
    {v : Fin m → E3 | ∃ s ≤ m, d ≤ ‖finPartialSum v s‖} ⊆
      ⋃ s ∈ Finset.Icc 1 m, firstExitFinSet m d s := by
  intro v ⟨s₀, hs₀m, hs₀d⟩
  let S := (Finset.range (m + 1)).filter fun s ↦ d ≤ ‖finPartialSum v s‖
  have hs₀S : s₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hs₀d⟩
  let s := S.min' ⟨s₀, hs₀S⟩; have hsS := Finset.min'_mem S ⟨s₀, hs₀S⟩
  have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hsS).1)
  have hsd : d ≤ ‖finPartialSum v s‖ := (Finset.mem_filter.mp hsS).2
  have hs_ne0 : s ≠ 0 := fun hs0 ↦ by simp [hs0, finPartialSum] at hsd; linarith
  refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hs_ne0, hsm⟩) ⟨fun j hj ↦ ?_, hsd⟩
  by_contra hge; push Not at hge
  exact (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    hge⟩)).not_gt hj

private lemma preimage_firstExitFinSet_eq {Ω : Type*} (V : ℕ → Ω → E3) {m s : ℕ}
    (hsm : s ≤ m) (d : ℝ) :
    (fun ω (j : Fin m) ↦ V j ω) ⁻¹' firstExitFinSet m d s =
      (fun ω (i : Fin s) ↦ V i ω) ⁻¹' firstExitFinSet s d s := by
  ext ω; simp only [Set.mem_preimage, firstExitFinSet, Set.mem_ofPred_eq]
  rw [finPartialSum_additivePath V m hsm ω, finPartialSum_additivePath V s le_rfl ω]
  exact and_congr_left fun _ ↦ forall₂_congr fun j hj ↦ by
    rw [finPartialSum_additivePath V m (hj.le.trans hsm) ω, finPartialSum_additivePath V s hj.le ω]

private lemma indep_prefix_suffix_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → E3} {L : ℝ} (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) P) {m s : ℕ} :
    (fun ω (i : Fin s) ↦ V i ω) ⟂ᵢ[P] (fun ω ↦ ∑ k ∈ Finset.Ico s m, V k ω) := by
  have hind := (hV_indep.indepFun_finset₀ (Finset.range s) (Finset.Ico s m)
    (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega)
    fun k ↦ (hV_law k).aemeasurable).comp (measurable_pi_iff.mpr fun (j : Fin s) ↦
      measurable_pi_apply (⟨(j : ℕ), Finset.mem_range.mpr j.isLt⟩ : Finset.range s))
    (Finset.measurable_sum (Finset.univ : Finset (Finset.Ico s m)) fun k _ ↦ measurable_pi_apply k)
  rwa [show ((fun a : (Finset.Ico s m → E3) ↦ ∑ k : Finset.Ico s m, a k) ∘
      fun ω (k : Finset.Ico s m) ↦ V k ω) = fun ω ↦ ∑ k ∈ Finset.Ico s m, V k ω by
    funext ω; dsimp only [Function.comp_def]
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Ico s m) fun k ↦ V k ω]] at hind

end Helpers

/-! ### 1. Far-Excursion Tail Bound -/

section FarExcursion

/-- **Far-excursion lower bound:** for `1 < L`, `1 ≤ m`, and `1 ≤ d` with `3 * d ≤ L`,
the probability that a 3D truncated Cauchy walk exits the open ball of radius `d` within
`m` steps is at least `1 - exp (-m / (12 * d))`. -/
theorem prob_cauchy_exists_norm_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {L : ℝ} (hL : 1 < L)
    (hV_indep : iIndepFun V P)
    (hV_law : ∀ s, HasLaw (V s)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)) P)
    {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd1 : 1 ≤ d) (hdL : 3 * d ≤ L) :
    ENNReal.ofReal (1 - Real.exp (-(m : ℝ) / (12 * d))) ≤
      P {ω | ∃ s ≤ m, d ≤ ‖additivePath 0 (fun j ↦ V j ω) s‖} := by
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L); have _ := isProbabilityMeasure_cauchyVec L
  let S_E : Set (Fin m → E3) := {v | ∃ s ≤ m, d ≤ ‖finPartialSum v s‖}
  have hS_E_meas : MeasurableSet S_E := measurableSet_exists_finPartialSum_ge m d
  rw [preimage_exists_norm_ge V m d,
    hasLaw_measure_preimage (hasLaw_prefix_pi hV_indep hV_law m) hS_E_meas]
  have hsub : S_Eᶜ ⊆ Set.univ.pi (fun _ : Fin m ↦ Metric.ball (0 : E3) (2 * d)) := fun v hv j _ ↦ by
    simp only [Set.mem_compl_iff, S_E, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hv
    rw [Metric.mem_ball, dist_zero_right, ← finPartialSum_succ v j]
    exact (norm_sub_le _ _).trans_lt
      (by linarith [hv (j + 1) (Nat.succ_le_of_lt j.isLt), hv j j.isLt.le])
  have htail_real : 1 / (12 * d) ≤ ν.real {x : E3 | 2 * d ≤ ‖x‖} := by
    dsimp only [ν]; rw [Measure.real, cauchyStepVec_Ici_norm_eq, ← Measure.real,
      cauchyStepLenMeasure_Ici (by linarith) (by linarith)]
    have hL_pos : 0 < L := zero_lt_one.trans hL
    have hdiff : 1 / (6 * d) ≤ 1 / (2 * d) - 1 / L := by
      rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) hL_pos.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc 1 / (12 * d) = (1 / 2) * (1 / (6 * d)) := by ring
      _ ≤ levyNormConst 2 (ENNReal.ofReal L) * (1 / (2 * d) - 1 / L) :=
          mul_le_mul (normConst_two_half_le L) hdiff (by positivity) (levyNormConst_nonneg 2 _)
  have h12d_le : 1 / (12 * d) ≤ 1 :=
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) (by linarith)).trans (by norm_num)
  have hball_le : ν (Metric.ball (0 : E3) (2 * d)) ≤ ENNReal.ofReal (1 - 1 / (12 * d)) := by
    rw [← compl_compl (Metric.ball (0 : E3) (2 * d)), measure_compl measurableSet_ball.compl
        (measure_ne_top _ _), measure_univ, show (Metric.ball (0 : E3) (2 * d))ᶜ =
        {x : E3 | 2 * d ≤ ‖x‖} by ext x; simp [Metric.mem_ball, dist_zero_right],
      ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    refine tsub_le_tsub_left ?_ 1
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]; exact ENNReal.ofReal_le_ofReal htail_real
  have hexp_step : (1 - 1 / (12 * d)) ^ m ≤ Real.exp (-(m : ℝ) / (12 * d)) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    have h1 := Real.add_one_le_exp (-(1 / (12 * d))); rw [add_comm, ← sub_eq_add_neg] at h1
    refine (pow_le_pow_left₀ (by linarith) h1 (m' + 1)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow_le : Measure.pi (fun _ : Fin m ↦ ν) S_Eᶜ ≤
      ENNReal.ofReal (Real.exp (-(m : ℝ) / (12 * d))) :=
    ((measure_mono hsub).trans (by simp [Measure.pi_pi])).trans (pow_le_pow_left' hball_le m)
      |>.trans_eq (ENNReal.ofReal_pow (by linarith) m).symm
      |>.trans (ENNReal.ofReal_le_ofReal hexp_step)
  rw [← compl_compl S_E, measure_compl hS_E_meas.compl (measure_ne_top _ _), measure_univ,
    ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hpow_le 1

/-- **Logarithmic far-excursion corollary.** -/
theorem prob_cauchy_exists_norm_ge_log_cor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {L : ℝ} (hL : 1 < L)
    (hV_indep : iIndepFun V P)
    (hV_law : ∀ s, HasLaw (V s)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)) P)
    {m : ℕ} {c' : ℝ} (hc'0 : 0 < c') (hc' : c' ≤ 1 / 36)
    (hd1 : 1 ≤ c' * (m : ℝ) / Real.log (m : ℝ))
    (hdL : c' * (m : ℝ) / Real.log (m : ℝ) ≤ L / 3) :
    ENNReal.ofReal (1 - (m : ℝ) ^ (-3 : ℝ)) ≤
      P {ω | ∃ s ≤ m, c' * (m : ℝ) / Real.log (m : ℝ) ≤ ‖additivePath 0 (fun j ↦ V j ω) s‖} := by
  have hlog_pos : 0 < Real.log (m : ℝ) := by
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ c' * (m : ℝ)) hle]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlog_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (prob_cauchy_exists_norm_ge hL hV_indep hV_law hm1 hd1 (by linarith))
  rw [Real.rpow_def_of_pos hm_pos, mul_comm (Real.log m) (-3 : ℝ),
    show (-3 : ℝ) * Real.log m = -(3 * Real.log m) by ring]
  refine sub_le_sub_left (Real.exp_le_exp.mpr ?_) 1
  rw [show -(m : ℝ) / (12 * (c' * m / Real.log m)) = -(Real.log m / (12 * c')) by
    field_simp [hm_pos.ne', hc'0.ne', hlog_pos.ne']]
  exact neg_le_neg ((le_div_iff₀ (by positivity)).mpr (by nlinarith))

/-- **Linear far-excursion corollary.** -/
theorem prob_cauchy_exists_norm_ge_linear_cor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {L : ℝ} (hL : 1 < L)
    (hV_indep : iIndepFun V P)
    (hV_law : ∀ s, HasLaw (V s)
      (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)) P)
    {m : ℕ} {c' : ℝ} (hc'0 : 0 < c') (hd1 : 1 ≤ c' * (m : ℝ)) (hdL : c' * (m : ℝ) ≤ L / 3) :
    ENNReal.ofReal (1 - Real.exp (-1 / (12 * c'))) ≤
      P {ω | ∃ s ≤ m, c' * (m : ℝ) ≤ ‖additivePath 0 (fun j ↦ V j ω) s‖} := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hd1; linarith
  have hbase := prob_cauchy_exists_norm_ge hL hV_indep hV_law hm1 hd1 (by linarith)
  rwa [show -(m : ℝ) / (12 * (c' * m)) = -1 / (12 * c') by
    field_simp [(Nat.cast_pos.mpr hm1).ne', hc'0.ne']] at hbase

end FarExcursion

/-! ### 2. Upper Norm Confinement -/

section NormConfinement

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1u_pos : 0 < 1 - u := (by linarith)
  have hinv : (1 - u)⁻¹ ≤ Real.exp (2 * u) :=
    (show (1 - u)⁻¹ = u / (1 - u) + 1 by field_simp [h1u_pos.ne']; ring).symm ▸
      (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ((div_le_iff₀ h1u_pos).mpr (by nlinarith)))
  have hle := inv_anti₀ (inv_pos.mpr h1u_pos) hinv
  rwa [inv_inv, ← Real.exp_neg, show -(2 * u) = -2 * u by ring] at hle

private lemma cauchyVec_closedBall_real_pos {L ℓ : ℝ} (hL : 1 < L) (hℓ : 0 < ℓ) :
    0 < (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)).real (Metric.closedBall (0 : E3) ℓ) := by
  rw [Measure.real, cauchyStepVec_closedBall_eq, ← Measure.real]
  have ha := normConst_two_half_le L
  by_cases h1 : ℓ ≤ 1
  · rw [cauchyStepLenMeasure_Iic_of_le_one hℓ.le h1]; positivity
  · push Not at h1; by_cases h2 : ℓ ≤ L
    · rw [cauchyStepLenMeasure_Iic_of_ge_one h1.le h2]; nlinarith [(div_lt_one hℓ).mpr h1]
    · push Not at h2; rw [cauchyStepLenMeasure_Iic_of_ge_lmax hL h2.le]; norm_num

private lemma pow_cauchyVec_closedBall_of_le_one {L c'' : ℝ} (hc'' : 0 < c'')
    {m : ℕ} (hm1 : 1 ≤ m) (hcm : c'' * (m : ℝ) ≤ 1) :
    ENNReal.ofReal ((c'' / 2) ^ (1 / c'')) ≤
      (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
        (Metric.closedBall (0 : E3) (c'' * (m : ℝ)))) ^ m := by
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L); have _ := isProbabilityMeasure_cauchyVec L
  have hreal : c'' / 2 ≤ ν.real (Metric.closedBall (0 : E3) (c'' * (m : ℝ))) := by
    dsimp only [ν]; rw [Measure.real, cauchyStepVec_closedBall_eq, ← Measure.real,
      cauchyStepLenMeasure_Iic_of_le_one (by positivity) hcm, show c'' / 2 = (1 / 2) * c'' by ring]
    exact mul_le_mul (normConst_two_half_le L) (le_mul_of_one_le_right hc''.le
      (by exact_mod_cast hm1)) hc''.le (levyNormConst_nonneg 2 _)
  have hrpow : (c'' / 2) ^ (1 / c'') ≤ (c'' / 2) ^ m := by
    rw [← Real.rpow_natCast (c'' / 2) m]; exact Real.rpow_le_rpow_of_exponent_ge (by positivity)
      (by nlinarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm1])
        ((le_div_iff₀ hc'').mpr (by linarith))
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg m]
  exact ENNReal.ofReal_le_ofReal (hrpow.trans (pow_le_pow_left₀ (by positivity) hreal m))

private lemma pow_cauchyVec_closedBall_of_ge_one {L c'' : ℝ} (hL : 1 < L) (hc'' : 0 < c'')
    {m : ℕ} (hm1 : 1 ≤ m) (hcm : 1 ≤ c'' * (m : ℝ)) :
    ENNReal.ofReal (Real.exp (-1 / c'')) ≤
      (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
        (Metric.closedBall (0 : E3) (c'' * (m : ℝ)))) ^ m := by
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
  have _ := isProbabilityMeasure_cauchyVec L; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg m]
  refine ENNReal.ofReal_le_ofReal ?_; dsimp only [ν]
  by_cases hL_le : c'' * (m : ℝ) ≤ L
  · have hreal : Real.exp (-1 / (c'' * (m : ℝ))) ≤ (levyStepVectorMeasure E3 2
        (ENNReal.ofReal L)).real (Metric.closedBall (0 : E3) (c'' * (m : ℝ))) := by
      rw [Measure.real, cauchyStepVec_closedBall_eq, ← Measure.real,
        cauchyStepLenMeasure_Iic_of_ge_one hcm hL_le]
      have h1 : 1 - 1 / (2 * (c'' * (m : ℝ))) ≤
          levyNormConst 2 (ENNReal.ofReal L) * (2 - 1 / (c'' * (m : ℝ))) := by
        rw [show 1 - 1 / (2 * (c'' * (m : ℝ))) = (1 / 2) * (2 - 1 / (c'' * (m : ℝ))) by
          field_simp [hc''.ne', hm_pos.ne']]
        exact mul_le_mul_of_nonneg_right (normConst_two_half_le L)
          (by linarith [(div_le_one (by positivity : 0 < c'' * (m : ℝ))).mpr hcm])
      have h2 := exp_neg_two_mul_le_one_sub (u := 1 / (2 * (c'' * (m : ℝ)))) (by positivity)
        ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
      rw [show -2 * (1 / (2 * (c'' * (m : ℝ)))) = -1 / (c'' * (m : ℝ)) by
        field_simp [hc''.ne', hm_pos.ne']] at h2
      exact h2.trans h1
    rw [show Real.exp (-1 / c'') = (Real.exp (-1 / (c'' * (m : ℝ)))) ^ m by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hc''.ne', hm_pos.ne']]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hreal m
  · push Not at hL_le; rw [cauchyStepVec_closedBall_eq, ← Measure.real,
      cauchyStepLenMeasure_Iic_of_ge_lmax hL hL_le.le, one_pow]
    exact Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))

private lemma cauchyTruncMeasure_secondMoment_le {L ℓ : ℝ} (hL : 1 < L) (hℓ : 0 < ℓ) :
    let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
    let B := Metric.closedBall (0 : E3) ℓ
    ∫ v : E3, ‖v‖ ^ 2 ∂((ν B)⁻¹ • ν.restrict B) ≤ if ℓ ≤ 1 then ℓ ^ 2 / 3 else ℓ := by
  intro ν B; have _ := isProbabilityMeasure_cauchyVec L
  have hbound : IntegrableOn (fun v : E3 ↦ ‖v‖ ^ 2) B ν := IntegrableOn.of_bound
    (measure_lt_top ν B) (continuous_norm.pow 2).aestronglyMeasurable (ℓ ^ 2) <| by
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with v hv
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hv) 2
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← Measure.real]
  have hlint_eq : ENNReal.ofReal (∫ v in B, ‖v‖ ^ 2 ∂ν) =
      ENNReal.ofReal (levyNormConst 2 (ENNReal.ofReal L)) *
        ∫⁻ r in Set.Ioc 0 ℓ,
          levyStepRawDensity 2 (ENNReal.ofReal L) r * ENNReal.ofReal (r ^ 2) := by
    have hg_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
      ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable
    have hmap : ∫⁻ v : E3, B.indicator (fun v ↦ ENNReal.ofReal (‖v‖ ^ 2)) v ∂ν =
        ∫⁻ r : ℝ, (Set.Iic ℓ).indicator (fun r ↦ ENNReal.ofReal (r ^ 2)) r
          ∂(levyStepLenMeasure 2 (ENNReal.ofReal L)) := by
      rw [← map_norm_levyStepVectorMeasure (E := E3) 2 (ENNReal.ofReal L),
        lintegral_map (hg_meas.indicator measurableSet_Iic) continuous_norm.measurable]
      exact lintegral_congr fun v ↦ by
        have hm : ‖v‖ ∈ Set.Iic ℓ ↔ v ∈ B := by simp [B]
        by_cases hv : v ∈ B <;> simp [hv, hm]
    rw [ofReal_integral_eq_lintegral_ofReal hbound (.of_forall fun _ ↦ sq_nonneg _),
      ← lintegral_indicator measurableSet_closedBall, hmap, lintegral_indicator measurableSet_Iic,
      levyStepLenMeasure_def, setLIntegral_withDensity_eq_setLIntegral_mul _
        ((measurable_levyStepRawDensity 2 (ENNReal.ofReal L)).const_mul _) hg_meas
        measurableSet_Iic,
      show Set.Iic ℓ = Set.Iic 0 ∪ Set.Ioc 0 ℓ by
        ext r; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun h ↦ (le_or_gt r 0).imp id (⟨·, h⟩), fun h ↦ h.elim (·.trans hℓ.le) And.right⟩,
      lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl),
      (setLIntegral_congr_fun measurableSet_Iic fun r hr ↦ by
        dsimp only [Pi.mul_apply]; rw [levyStepRawDensity_apply,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (Set.mem_Iic.mp hr)), mul_zero, zero_mul]).trans
        lintegral_zero, zero_add,
      setLIntegral_congr_fun measurableSet_Ioc
        (f := (fun x ↦ ENNReal.ofReal (levyNormConst 2 (ENNReal.ofReal L)) *
          levyStepRawDensity 2 (ENNReal.ofReal L) x) * fun r ↦ ENNReal.ofReal (r ^ 2))
        (g := fun r ↦ ENNReal.ofReal (levyNormConst 2 (ENNReal.ofReal L)) *
          ((levyStepRawDensity 2 (ENNReal.ofReal L) * fun r ↦ ENNReal.ofReal (r ^ 2)) r))
        (fun r _ ↦ mul_assoc _ _ _),
      lintegral_const_mul _ ((measurable_levyStepRawDensity 2 (ENNReal.ofReal L)).mul hg_meas)]; rfl
  have ha_pos := levyNormConst_pos (by norm_num : (1 : ℝ) < 2) (ENNReal.ofReal L)
  by_cases h1 : ℓ ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h1)]
    have hIoc_val : ∫⁻ r in Set.Ioc 0 ℓ, levyStepRawDensity 2 (ENNReal.ofReal L) r *
        ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (ℓ ^ 3 / 3) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [levyStepRawDensity_apply,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr.1),
          ite_eq_left_iff.mpr fun h ↦ absurd (hr.2.trans h1) h, one_mul],
        ← ofReal_integral_eq_lintegral_ofReal
          ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (.of_forall fun _ ↦ sq_nonneg _),
        ← intervalIntegral.integral_of_le hℓ.le, integral_pow]; congr 1; norm_num
    rw [hIoc_val, ← ENNReal.ofReal_mul (levyNormConst_nonneg _ _)] at hlint_eq
    have hint_val := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (levyNormConst_nonneg _ _) (by positivity))).mp hlint_eq
    have hB_val : ν.real B = levyNormConst 2 (ENNReal.ofReal L) * ℓ := by
      dsimp only [ν, B]; rw [Measure.real, cauchyStepVec_closedBall_eq, ← Measure.real,
        cauchyStepLenMeasure_Iic_of_le_one hℓ.le h1]
    rw [hint_val, hB_val]; exact (show (levyNormConst 2 (ENNReal.ofReal L) * ℓ)⁻¹ *
      (levyNormConst 2 (ENNReal.ofReal L) * (ℓ ^ 3 / 3)) = ℓ ^ 2 / 3 by
        field_simp [ha_pos.ne', hℓ.ne']).le
  · push Not at h1; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1.not_ge h)]
    have hIoc_le : ∫⁻ r in Set.Ioc 0 ℓ, levyStepRawDensity 2 (ENNReal.ofReal L) r *
        ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal ℓ := by
      refine (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_).trans_eq
        (by rw [setLIntegral_one, Real.volume_Ioc, sub_zero])
      rw [levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hr.1)]
      split_ifs
      · rw [one_mul, ENNReal.ofReal_le_one]; nlinarith [hr.1]
      · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.1.le _), ENNReal.ofReal_le_one]
        exact (show r ^ (-2 : ℝ) * r ^ 2 = 1 by rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg hr.1.le, Real.rpow_natCast]; field_simp [hr.1.ne']).le
      · simp
    have hint_le : ∫ v in B, ‖v‖ ^ 2 ∂ν ≤ levyNormConst 2 (ENNReal.ofReal L) * ℓ :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (levyNormConst_nonneg _ _) hℓ.le)).mp
        (by rw [hlint_eq, ENNReal.ofReal_mul (levyNormConst_nonneg _ _)]; gcongr)
    have ha_le_B : levyNormConst 2 (ENNReal.ofReal L) ≤ ν.real B := by
      dsimp only [ν, B]; rw [Measure.real, cauchyStepVec_closedBall_eq, ← Measure.real]
      by_cases h2 : ℓ ≤ L
      · rw [cauchyStepLenMeasure_Iic_of_ge_one h1.le h2]
        exact le_mul_of_one_le_right (levyNormConst_nonneg _ _)
          (by linarith [(div_le_one hℓ).mpr h1.le])
      · push Not at h2; rw [cauchyStepLenMeasure_Iic_of_ge_lmax hL h2.le]
        exact (levyNormConst_bounds (by norm_num : (1 : ℝ) < 2) (ENNReal.ofReal L)).2
    exact le_of_le_of_eq (mul_le_mul (inv_anti₀ ha_pos ha_le_B) hint_le
      (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)) (by field_simp [ha_pos.ne'])

private lemma integral_coord_mul_pi_eq_zero {ν_ℓ : Measure E3} [IsProbabilityMeasure ν_ℓ]
    (hmean_zero : ∀ i : Fin 3, ∫ v : E3, v i ∂ν_ℓ = 0) {s : ℕ} {j k : Fin s}
    (hkj : k ≠ j) (i : Fin 3) :
    ∫ v : Fin s → E3, (v k i) * (v j i) ∂(Measure.pi fun _ : Fin s ↦ ν_ℓ) = 0 := by
  have hint : ∀ r : Fin s, AEStronglyMeasurable (fun v : Fin s → E3 ↦ v r i)
      (Measure.pi fun _ : Fin s ↦ ν_ℓ) := fun r ↦
    ((EuclideanSpace.proj i).continuous.comp (continuous_apply r)).aestronglyMeasurable
  have hind : (fun v : Fin s → E3 ↦ v k i) ⟂ᵢ[Measure.pi fun _ : Fin s ↦ ν_ℓ]
      (fun v : Fin s → E3 ↦ v j i) := ((iIndepFun_pi (μ := fun _ : Fin s ↦ ν_ℓ)
    (fun _ ↦ measurable_id.aemeasurable)).indepFun hkj).comp
      (EuclideanSpace.proj i).continuous.measurable (EuclideanSpace.proj i).continuous.measurable
  have h1 := integral_map (μ := Measure.pi fun _ : Fin s ↦ ν_ℓ)
    (φ := fun x : Fin s → E3 ↦ x k) (measurable_pi_apply k).aemeasurable
    (EuclideanSpace.proj i).continuous.aestronglyMeasurable (f := fun y : E3 ↦ y i)
  rw [(measurePreserving_eval (fun _ : Fin s ↦ ν_ℓ) k).map_eq, hmean_zero i] at h1
  rw [hind.integral_fun_mul_eq_mul_integral (hint k) (hint j), h1.symm, zero_mul]

private lemma integral_norm_sum_sq_pi {ν_ℓ : Measure E3} [IsProbabilityMeasure ν_ℓ]
    (hmean_zero : ∀ i : Fin 3, ∫ v : E3, v i ∂ν_ℓ = 0) {s : ℕ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hae : ∀ᵐ v ∂ν_ℓ, ‖v‖ ≤ ℓ) :
    ∫ v : Fin s → E3, ‖∑ j : Fin s, v j‖ ^ 2 ∂(Measure.pi fun _ : Fin s ↦ ν_ℓ) =
      (s : ℝ) * ∫ x : E3, ‖x‖ ^ 2 ∂ν_ℓ := by
  let π_s := Measure.pi (fun _ : Fin s ↦ ν_ℓ)
  have hae_all : ∀ᵐ v ∂π_s, ∀ j : Fin s, ‖v j‖ ≤ ℓ := ae_all_iff.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin s ↦ ν_ℓ) (i := j)).eventually hae
  have hint_term : ∀ j k : Fin s, ∀ i : Fin 3,
      Integrable (fun v : Fin s → E3 ↦ (v k i) * (v j i)) π_s := fun j k i ↦
    Integrable.of_bound (((EuclideanSpace.proj i).continuous.comp (continuous_apply k)).mul
      ((EuclideanSpace.proj i).continuous.comp (continuous_apply j))).aestronglyMeasurable
      (ℓ ^ 2) <| by
      filter_upwards [hae_all] with v hv; rw [Real.norm_eq_abs, abs_mul, sq]
      exact mul_le_mul ((PiLp.norm_apply_le (v k) i).trans (hv k))
        ((PiLp.norm_apply_le (v j) i).trans (hv j)) (abs_nonneg _) hℓ
  simp_rw [show ∀ v : Fin s → E3, ‖∑ j : Fin s, v j‖ ^ 2 =
      ∑ j : Fin s, ∑ k : Fin s, ∑ i : Fin 3, (v k i) * (v j i) from fun v ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.inner_apply]; rfl]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun i _ ↦ hint_term j k i]
  have hdiag : ∀ j : Fin s, ∑ k : Fin s, ∫ v : Fin s → E3, ∑ i : Fin 3, (v k i) * (v j i) ∂π_s =
      ∫ x : E3, ‖x‖ ^ 2 ∂ν_ℓ := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp_rw [show ∀ v : Fin s → E3, (∑ i : Fin 3, (v j i) * (v j i)) = ‖v j‖ ^ 2 by
        intro v; rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; rfl]
      exact (integral_map (f := fun x : E3 ↦ ‖x‖ ^ 2) (measurable_pi_apply j).aemeasurable
        (continuous_norm.pow 2).aestronglyMeasurable).symm.trans (by
          rw [(measurePreserving_eval (fun _ : Fin s ↦ ν_ℓ) j).map_eq])
    · intro k _ hkj; rw [integral_finsetSum _ fun i _ ↦ hint_term j k i]
      exact Finset.sum_eq_zero fun i _ ↦ integral_coord_mul_pi_eq_zero hmean_zero hkj i
    · simp
  simp_rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hint_term _ k i,
    hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma prob_cauchy_norm_le_ge_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → E3} {L : ℝ} (hL : 1 < L) (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) P)
    {c c'' : ℝ} (hc : 0 < c) (hc'' : 0 < c'') {m s : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
        (Metric.closedBall (0 : E3) (c'' * (m : ℝ)))) ^ m * ENNReal.ofReal (1 - c'' / c ^ 2) ≤
      P {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ c * (m : ℝ)} := by
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L); have _ := isProbabilityMeasure_cauchyVec L
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hs1.trans hsm)
  let ℓ : ℝ := c'' * m; have hℓ_pos : 0 < ℓ := mul_pos hc'' hm_pos
  let B : Set E3 := Metric.closedBall (0 : E3) ℓ
  have hB_pos := cauchyVec_closedBall_real_pos hL hℓ_pos
  have hB_ne_top : ν B ≠ ⊤ := measure_ne_top ν B
  have hB_ne0 : ν B ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hB_pos; exact lt_irrefl _ hB_pos
  let ν_ℓ : Measure E3 := (ν B)⁻¹ • ν.restrict B
  have _ : IsProbabilityMeasure ν_ℓ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ENNReal.inv_mul_cancel hB_ne0 hB_ne_top]⟩
  have hmap_neg : ν_ℓ.map Neg.neg = ν_ℓ := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_neg hS, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply (measurable_neg hS), Measure.restrict_apply hS,
        show (Neg.neg ⁻¹' S) ∩ B =
        Neg.neg ⁻¹' (S ∩ B) by rw [Set.preimage_inter]; congr 1; ext x; simp [B],
      ← Measure.map_apply measurable_neg (hS.inter measurableSet_closedBall),
      map_neg_levyStepVectorMeasure]
  have hmean_zero : ∀ i : Fin 3, ∫ v : E3, v i ∂ν_ℓ = 0 := fun i ↦ by
    have hsym : (∫ v : E3, v i ∂ν_ℓ) = -(∫ v : E3, v i ∂ν_ℓ) := by
      conv_lhs => rw [← (⟨(MeasurableEquiv.neg E3).measurable, hmap_neg⟩ :
        MeasurePreserving (MeasurableEquiv.neg E3) ν_ℓ ν_ℓ).integral_comp' (g := fun v : E3 ↦ v i)]
      rw [← integral_neg]; simp [MeasurableEquiv.neg_apply, PiLp.neg_apply]
    linarith
  have hae_bound : ∀ᵐ v ∂ν_ℓ, ‖v‖ ≤ ℓ := by
    rw [ae_iff, show {v : E3 | ¬‖v‖ ≤ ℓ} = Bᶜ by ext v; simp [B]]
    dsimp only [ν_ℓ]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply
      measurableSet_closedBall.compl, Set.compl_inter_self, measure_empty, mul_zero]
  let π_s : Measure (Fin s → E3) := Measure.pi (fun _ : Fin s ↦ ν_ℓ)
  have hpi_s_eq : π_s = ((ν B)⁻¹ ^ s) • (Measure.pi (fun _ : Fin s ↦ ν)).restrict
      (Set.univ.pi fun _ : Fin s ↦ B) := by
    rw [Measure.restrict_pi_pi]; refine Measure.pi_eq fun S _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.pi_pi]; dsimp only [ν_ℓ]
    simp_rw [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  let T_s : Set (Fin s → E3) := {v | ‖∑ j : Fin s, v j‖ ≤ c * m}
  have hT_s_meas : MeasurableSet T_s := measurableSet_le (continuous_norm.measurable.comp
    (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j).measurable) measurable_const
  have hP_ge : (ν B) ^ m * π_s T_s ≤ P {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ c * (m : ℝ)} := by
    rw [show {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ c * (m : ℝ)} =
      (fun ω (j : Fin s) ↦ V j ω) ⁻¹' T_s
        by ext ω; simp only [T_s, Set.mem_preimage, Set.mem_ofPred_eq, additivePath_def, zero_add]
           rw [Fin.sum_univ_eq_sum_range (fun j ↦ V j ω) s],
      hasLaw_measure_preimage (hasLaw_prefix_pi hV_indep hV_law s) hT_s_meas]
    calc (ν B) ^ m * π_s T_s ≤ (ν B) ^ s * π_s T_s := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one zero_le ((measure_mono (Set.subset_univ B)).trans_eq measure_univ)
            hsm) zero_le
      _ = (Measure.pi fun _ : Fin s ↦ ν) (T_s ∩ Set.univ.pi fun _ : Fin s ↦ B) := by
          rw [hpi_s_eq, smul_apply, smul_eq_mul, Measure.restrict_apply hT_s_meas, ← mul_assoc,
            ← mul_pow, ENNReal.mul_inv_cancel hB_ne0 hB_ne_top, one_pow, one_mul]
      _ ≤ (Measure.pi fun _ : Fin s ↦ ν) T_s := measure_mono Set.inter_subset_left
  have hae_all : ∀ᵐ v ∂π_s, ∀ j : Fin s, ‖v j‖ ≤ ℓ := ae_all_iff.mpr fun j ↦
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin s ↦ ν_ℓ) (i := j)).eventually hae_bound
  have hint_sq_pi : Integrable (fun v : Fin s → E3 ↦ ‖∑ j : Fin s, v j‖ ^ 2) π_s :=
    Integrable.of_bound ((continuous_finsetSum Finset.univ fun j _ ↦
        continuous_apply j).norm.pow 2).aestronglyMeasurable (((s : ℝ) * ℓ) ^ 2) <| by
      filter_upwards [hae_all] with v hv; rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
        ((Finset.sum_le_sum fun j _ ↦ hv j).trans (by simp))) 2
  have hmarkov : π_s.real T_sᶜ ≤ c'' / c ^ 2 := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := π_s)
      (.of_forall fun _ ↦ sq_nonneg _) hint_sq_pi ((c * m) ^ 2)
    rw [integral_norm_sum_sq_pi hmean_zero hℓ_pos.le hae_bound] at hmk
    have hnum_le : (s : ℝ) * ∫ x : E3, ‖x‖ ^ 2 ∂ν_ℓ ≤ c'' * (m : ℝ) ^ 2 := by
      have h3 := mul_le_mul (by exact_mod_cast hsm : (s : ℝ) ≤ m)
        (cauchyTruncMeasure_secondMoment_le hL hℓ_pos)
        (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity : 0 ≤ (m : ℝ))
      split_ifs at h3
      · nlinarith [mul_nonneg hc''.le (sq_nonneg (m : ℝ))]
      · linarith [show (m : ℝ) * ℓ = c'' * (m : ℝ) ^ 2 by dsimp only [ℓ]; ring]
    calc π_s.real T_sᶜ ≤ π_s.real {v : Fin s → E3 | (c * m) ^ 2 ≤ ‖∑ j : Fin s, v j‖ ^ 2} :=
          measureReal_mono fun v hv ↦ by
            simp only [Set.mem_compl_iff, T_s, Set.mem_ofPred_eq, not_le] at hv ⊢
            exact pow_le_pow_left₀ (by positivity) hv.le 2
      _ ≤ (c'' * (m : ℝ) ^ 2) / (c * m) ^ 2 := by
          rw [le_div_iff₀ (by positivity), mul_comm]; exact hmk.trans hnum_le
      _ = c'' / c ^ 2 := by field_simp [hm_pos.ne', hc.ne']
  have hpi_T_ge : ENNReal.ofReal (1 - c'' / c ^ 2) ≤ π_s T_s := by
    rw [← compl_compl T_s, measure_compl hT_s_meas.compl (measure_ne_top π_s _), measure_univ,
      ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    exact tsub_le_tsub_left (by
      rw [← ENNReal.ofReal_toReal (measure_ne_top π_s _)]; exact ENNReal.ofReal_le_ofReal hmarkov) 1
  refine le_trans ?_ hP_ge; gcongr

/-- **Upper norm confinement (prescribed spatial scale `c > 0`).** -/
theorem cauchy_prob_norm_le_const_mul {c : ℝ} (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {L : ℝ}, 1 < L → iIndepFun V P →
        (∀ k, HasLaw (V k)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)) P) →
        ∀ {m s : ℕ}, 1 ≤ s → s ≤ m →
        ENNReal.ofReal δ ≤ P {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ c * (m : ℝ)} := by
  let c'' : ℝ := min 1 (c ^ 2 / 2); have hc''_pos : 0 < c'' := lt_min zero_lt_one (by positivity)
  let δ : ℝ := (1 / 2 : ℝ) * min ((c'' / 2) ^ (1 / c'')) (Real.exp (-1 / c''))
  refine ⟨δ, mul_pos (by norm_num) (lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.exp_pos _)), fun {Ω} _ {P} {V} {L} hL hV_indep hV_law {m s} hs1 hsm ↦ ?_⟩
  have hm1 : 1 ≤ m := hs1.trans hsm
  have hc''_div : (1 / 2 : ℝ) ≤ 1 - c'' / c ^ 2 := by
    linarith [show c'' / c ^ 2 ≤ 1 / 2 from
      (div_le_iff₀ (sq_pos_of_pos hc)).mpr (by linarith [min_le_right 1 (c ^ 2 / 2)])]
  have hpow : ENNReal.ofReal (min ((c'' / 2) ^ (1 / c'')) (Real.exp (-1 / c''))) ≤
      (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
        (Metric.closedBall (0 : E3) (c'' * (m : ℝ)))) ^ m := by
    by_cases hcm : c'' * (m : ℝ) ≤ 1
    · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
        (pow_cauchyVec_closedBall_of_le_one hc''_pos hm1 hcm)
    · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans
        (pow_cauchyVec_closedBall_of_ge_one hL hc''_pos hm1 (not_le.mp hcm).le)
  calc ENNReal.ofReal δ = ENNReal.ofReal (min ((c'' / 2) ^ (1 / c'')) (Real.exp (-1 / c''))) *
          ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (le_min (Real.rpow_nonneg (by positivity) _)
          (Real.exp_pos _).le), mul_comm]
    _ ≤ _ := by gcongr
    _ ≤ P {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ c * (m : ℝ)} :=
        prob_cauchy_norm_le_ge_mul hL hV_indep hV_law hc hc''_pos hs1 hsm

/-- **Upper norm confinement (prescribed probability `δ ∈ (0, 1)`).** -/
theorem cauchy_prob_norm_le_ge_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {L : ℝ}, 1 < L → iIndepFun V P →
        (∀ k, HasLaw (V k)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)) P) →
        ∀ {m s : ℕ}, 1 ≤ s → s ≤ m →
        ENNReal.ofReal δ ≤ P {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ c * (m : ℝ)} := by
  have hsqrt_pos : 0 < √δ := Real.sqrt_pos.mpr hδ0
  have hsqrt_lt1 : √δ < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hδ1)
  have hneg_log_pos : 0 < -Real.log (√δ) := neg_pos.mpr (Real.log_neg hsqrt_pos hsqrt_lt1)
  let c'' : ℝ := max 1 (1 / (-Real.log (√δ))); have hc''_ge1 : 1 ≤ c'' := le_max_left _ _
  have hc''_pos : 0 < c'' := lt_of_lt_of_le zero_lt_one hc''_ge1; let c : ℝ := √(c'' / (1 - √δ))
  refine ⟨c, Real.sqrt_pos.mpr (div_pos hc''_pos (sub_pos.mpr hsqrt_lt1)),
    fun {Ω} _ {P} {V} {L} hL hV_indep hV_law {m s} hs1 hsm ↦ ?_⟩
  have hm1 : 1 ≤ m := hs1.trans hsm
  have hexp_ge : √δ ≤ Real.exp (-1 / c'') := by
    have hinv_le : 1 / c'' ≤ -Real.log (√δ) := by
      rw [div_le_iff₀ hc''_pos, mul_comm, ← div_le_iff₀ hneg_log_pos]; exact le_max_right _ _
    calc √δ = Real.exp (Real.log (√δ)) := (Real.exp_log hsqrt_pos).symm
      _ ≤ Real.exp (-1 / c'') := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
  have hsub_eq : 1 - c'' / c ^ 2 = √δ := by
    rw [Real.sq_sqrt (div_nonneg hc''_pos.le (sub_pos.mpr hsqrt_lt1).le)]
    field_simp [hc''_pos.ne', (sub_pos.mpr hsqrt_lt1).ne']; ring
  have hpow := (ENNReal.ofReal_le_ofReal hexp_ge).trans (pow_cauchyVec_closedBall_of_ge_one hL
    hc''_pos hm1 (one_le_mul_of_one_le_of_one_le hc''_ge1 (by exact_mod_cast hm1)))
  have hmain := prob_cauchy_norm_le_ge_mul hL hV_indep hV_law
    (Real.sqrt_pos.mpr (div_pos hc''_pos (sub_pos.mpr hsqrt_lt1))) hc''_pos hs1 hsm
  rw [hsub_eq] at hmain
  calc ENNReal.ofReal δ = ENNReal.ofReal (√δ) * ENNReal.ofReal (√δ) := by
        rw [← ENNReal.ofReal_mul hsqrt_pos.le, Real.mul_self_sqrt hδ0.le]
    _ ≤ (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
          (Metric.closedBall (0 : E3) (c'' * (m : ℝ)))) ^ m * ENNReal.ofReal (√δ) := by gcongr
    _ ≤ P {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ c * (m : ℝ)} := hmain

end NormConfinement

/-! ### 3. Ball Return Probability Upper Bound -/

section BallUpperBound

private lemma ballUpper_exit_term_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℕ → Ω → E3} {L : ℝ} (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) P)
    {m s : ℕ} (hsm : s < m) {d : ℝ} (hd : 1 < d) :
    let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
    let π := Measure.pi (fun _ : Fin m ↦ ν)
    let B_set : Set (Fin m → E3) := {v | finPartialSum v m ∈ Metric.closedBall (0 : E3) 1}
    π (firstExitFinSet m d s ∩ B_set) ≤
      π (firstExitFinSet m d s) * ENNReal.ofReal (1 / (d - 1) ^ 3) := by
  intro ν π B_set; have _ := isProbabilityMeasure_cauchyVec L
  have _ : IsProbabilityMeasure P := (hV_law 0).isProbabilityMeasure
  have hlaw_pi := hasLaw_prefix_pi hV_indep hV_law m
  have hB_meas : MeasurableSet B_set :=
    measurableSet_closedBall.preimage (measurable_finPartialSum m m)
  let U₁ : Ω → (Fin s → E3) := fun ω i ↦ V i ω
  let U₂ : Ω → E3 := fun ω ↦ ∑ k ∈ Finset.Ico s m, V k ω
  have hU₁_ae : AEMeasurable U₁ P := AEMeasurable.of_eval fun i ↦ (hV_law i).aemeasurable
  have hU₂_ae : AEMeasurable U₂ P := Finset.aemeasurable_fun_sum _ fun k _ ↦ (hV_law k).aemeasurable
  have hU₂_law : HasLaw U₂ (volume.withDensity (iterLConvolution volume
      (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) (m - s - 1))) P := by
    rw [show U₂ = fun ω ↦ additivePath 0 (fun i ↦ V (s + i) ω) (m - s) by
      ext ω; simp [U₂, additivePath_def, Finset.sum_Ico_eq_sum_range]]
    exact hasLaw_additivePath (hV_indep.precomp (g := fun i : ℕ ↦ s + i)
      fun _ _ h ↦ Nat.add_left_cancel h) (fun i ↦ hV_law (s + i)) (by omega)
  let T_s : Set ((Fin s → E3) × E3) :=
    {p | p.1 ∈ firstExitFinSet s d s ∧ finPartialSum p.1 s + p.2 ∈ Metric.closedBall (0 : E3) 1}
  have hT_s_meas : MeasurableSet T_s := ((measurableSet_firstExitFinSet s d s).preimage
    measurable_fst).inter (measurableSet_closedBall.preimage
      (((measurable_finPartialSum s s).comp measurable_fst).add measurable_snd))
  have hpre_FB : (fun ω (j : Fin m) ↦ V j ω) ⁻¹' (firstExitFinSet m d s ∩ B_set) =
      (fun ω ↦ (U₁ ω, U₂ ω)) ⁻¹' T_s := by
    ext ω
    have hsum_m : finPartialSum (fun j : Fin m ↦ V j ω) m = finPartialSum (U₁ ω) s + U₂ ω := by
      rw [finPartialSum_additivePath V m le_rfl ω, finPartialSum_additivePath V s le_rfl ω]
      simp_rw [additivePath_def, zero_add]; exact (Finset.sum_range_add_sum_Ico _ hsm.le).symm
    have hpre_exit := Set.ext_iff.mp (preimage_firstExitFinSet_eq V hsm.le d) ω
    simp only [Set.mem_preimage, Set.mem_inter_iff, T_s, B_set, Set.mem_ofPred_eq] at hpre_exit ⊢
    rw [hpre_exit, hsum_m]
  have hLHS : π (firstExitFinSet m d s ∩ B_set) = ((P.map U₁).prod (P.map U₂)) T_s := by
    rw [← hasLaw_measure_preimage hlaw_pi ((measurableSet_firstExitFinSet m d s).inter hB_meas),
      hpre_FB, ← Measure.map_apply_of_aemeasurable (hU₁_ae.prodMk hU₂_ae) hT_s_meas,
      (indep_prefix_suffix_sum hV_indep hV_law).map_prod_eq_prod_map_map hU₁_ae hU₂_ae]
  have hF_eq : π (firstExitFinSet m d s) = (P.map U₁) (firstExitFinSet s d s) := by
    rw [← hasLaw_measure_preimage hlaw_pi (measurableSet_firstExitFinSet m d s),
      preimage_firstExitFinSet_eq V hsm.le d,
      ← Measure.map_apply_of_aemeasurable hU₁_ae (measurableSet_firstExitFinSet s d s)]
  rw [hLHS, hF_eq, Measure.prod_apply hT_s_meas, mul_comm ((P.map U₁) (firstExitFinSet s d s)),
    ← lintegral_indicator_const (measurableSet_firstExitFinSet s d s)]
  refine lintegral_mono fun u ↦ ?_
  by_cases hu : u ∈ firstExitFinSet s d s
  · rw [Set.indicator_of_mem hu, show Prod.mk u ⁻¹' T_s = Metric.closedBall (-finPartialSum u s) 1
        by ext y; simp [T_s, hu, Metric.mem_closedBall, dist_eq_norm, add_comm],
      hU₂_law.map_eq, withDensity_apply _ measurableSet_closedBall]
    exact ((isRadiallyDecreasing_cauchyIter L (m - s - 1)).lintegral_closedBall_one_le_inv_cube
      (lintegral_cauchyIter_eq_one L (m - s -
        1)).le (by rw [norm_neg]; exact hd.trans_le hu.2)).trans
      (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (pow_pos (by linarith) 3)
        (pow_le_pow_left₀ (by linarith) (by rw [norm_neg]; linarith [hu.2]) 3)))
  · rw [Set.indicator_of_notMem hu, show Prod.mk u ⁻¹' T_s = ∅ by ext y; simp [T_s, hu]]; simp

/-- **Ball return probability upper bound:** for any `α > 0`, there is `c' > 0` such that
for all `1 < L`, `2 ≤ m ≤ α * L`, and `x ∈ ℝ³`, the probability of landing in `closedBall x 1`
at step `m` is at most `c' * (log m) ^ 3 / m ^ 3`. -/
theorem cauchy_prob_closedBall_le_log_cube {α : ℝ} (hα : 0 < α) :
    ∃ c' : ℝ, 0 < c' ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {L : ℝ}, 1 < L → iIndepFun V P →
        (∀ k, HasLaw (V k)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)) P) →
        ∀ {m : ℕ}, 2 ≤ m → (m : ℝ) ≤ α * L → ∀ x : EuclideanSpace ℝ (Fin 3),
        P {ω | additivePath 0 (fun j ↦ V j ω) m ∈ Metric.closedBall x 1} ≤
          ENNReal.ofReal (c' * (Real.log (m : ℝ)) ^ 3 / (m : ℝ) ^ 3) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c₀ : ℝ := min (1 / 36) (Real.log 2 / (3 * α))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  let M₀ : ℝ := (4 / c₀) ^ 2; have hM₀_pos : 0 < M₀ := (by positivity)
  let c' : ℝ := max (M₀ ^ 3 / (Real.log 2) ^ 3) (8 / c₀ ^ 3 + (Real.log 2)⁻¹ ^ 3)
  refine ⟨c', lt_of_lt_of_le (by positivity) (le_max_right _ _),
    fun {Ω} _ {P} {V} {L} hL hV_indep hV_law {m} hm2 hmL x ↦ ?_⟩
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L); have _ := isProbabilityMeasure_cauchyVec L
  have hm1 : 1 ≤ m := (by omega); have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hlog_ge : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
  have hlog_pos : 0 < Real.log m := hlog2_pos.trans_le hlog_ge
  have hcenter : P {ω | additivePath 0 (fun j ↦ V j ω) m ∈ Metric.closedBall x 1} ≤
      P {ω | additivePath 0 (fun j ↦ V j ω) m ∈ Metric.closedBall (0 : E3) 1} := by
    have hlaw := hasLaw_additivePath hV_indep hV_law hm1
    rw [show {ω | additivePath 0 (fun j ↦ V j ω) m ∈ Metric.closedBall x 1} =
        (fun ω ↦ additivePath 0 (fun j ↦ V j ω) m) ⁻¹' Metric.closedBall x 1 from rfl,
      show {ω | additivePath 0 (fun j ↦ V j ω) m ∈ Metric.closedBall (0 : E3) 1} =
        (fun ω ↦ additivePath 0 (fun j ↦ V j ω) m) ⁻¹' Metric.closedBall (0 : E3) 1 from rfl,
      hasLaw_measure_preimage hlaw measurableSet_closedBall, hasLaw_measure_preimage hlaw
        measurableSet_closedBall, withDensity_apply _ measurableSet_closedBall,
      withDensity_apply _ measurableSet_closedBall]
    exact (isRadiallyDecreasing_cauchyIter L (m - 1)).lintegral_closedBall_le_origin volume x 1
  refine hcenter.trans ?_; let d : ℝ := c₀ * m / Real.log m
  by_cases hd2 : d < 2
  · have hsqrt_pos : 0 < √(m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_lt_sqrt : Real.log m < 2 * √(m : ℝ) := by
      have := Real.log_le_sub_one_of_pos hsqrt_pos
      rw [← Real.sq_sqrt hm_pos.le, Real.log_pow]; norm_num; linarith
    have hsqrt_lt : √(m : ℝ) < 4 / c₀ := by
      have hsq : (c₀ * √(m : ℝ)) * √(m : ℝ) < 4 * √(m : ℝ) := by
        rw [mul_assoc, Real.mul_self_sqrt hm_pos.le]; linarith [(div_lt_iff₀ hlog_pos).mp hd2]
      exact (lt_div_iff₀ hc₀_pos).mpr (by linarith [lt_of_mul_lt_mul_right hsq hsqrt_pos.le])
    have hm_le_M₀ : (m : ℝ) ≤ M₀ := by
      have h := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) (n := 2) (by norm_num)
      rw [Real.sq_sqrt hm_pos.le] at h; exact h.le
    have hone_le : 1 ≤ c' * (Real.log m) ^ 3 / (m : ℝ) ^ 3 :=
      (show (1 : ℝ) = (M₀ ^ 3 / (Real.log 2) ^ 3) * (Real.log 2) ^ 3 / M₀ ^ 3 by
        field_simp [hlog2_pos.ne', hM₀_pos.ne']).le.trans (by gcongr; exact le_max_left _ _)
    have _ := (hV_law 0).isProbabilityMeasure
    exact (measure_mono (Set.subset_univ _)).trans <| by
      rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hone_le
  · push Not at hd2; have hd1 : 1 ≤ d := (by linarith)
    have hdL : d ≤ L / 3 := (div_le_div₀ (by positivity) (mul_le_mul (min_le_right _ _) hmL
      hm_pos.le (by positivity)) hlog2_pos hlog_ge).trans_eq (by field_simp [hα.ne', hlog2_pos.ne'])
    let π := Measure.pi (fun _ : Fin m ↦ ν); have hlaw_pi := hasLaw_prefix_pi hV_indep hV_law m
    let B_set : Set (Fin m → E3) := {v | finPartialSum v m ∈ Metric.closedBall (0 : E3) 1}
    let A_set : Set (Fin m → E3) := {v | ∃ s ≤ m, d ≤ ‖finPartialSum v s‖}
    have hB_meas : MeasurableSet B_set :=
      measurableSet_closedBall.preimage (measurable_finPartialSum m m)
    have hA_meas : MeasurableSet A_set := measurableSet_exists_finPartialSum_ge m d
    rw [show {ω | additivePath 0 (fun j ↦ V j ω) m ∈ Metric.closedBall (0 : E3) 1} =
        (fun ω (j : Fin m) ↦ V j ω) ⁻¹' B_set by
        ext ω; simp [B_set, finPartialSum_additivePath V m le_rfl ω],
      hasLaw_measure_preimage hlaw_pi hB_meas]
    have hnotA_le : π (B_set ∩ A_setᶜ) ≤ ENNReal.ofReal ((m : ℝ) ^ (-3 : ℝ)) := by
      have hfar := prob_cauchy_exists_norm_ge_log_cor hL hV_indep hV_law hc₀_pos
        (min_le_left _ _) hd1 hdL
      rw [preimage_exists_norm_ge V m d, hasLaw_measure_preimage hlaw_pi hA_meas,
        ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one] at hfar
      refine (measure_mono Set.inter_subset_right).trans ?_
      rw [measure_compl hA_meas (measure_ne_top π _), measure_univ]
      have htsub := tsub_le_tsub_left hfar 1
      rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top (ENNReal.ofReal_le_one.mpr
        (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) (by norm_num)))] at htsub
    have hBA_sub : B_set ∩ A_set ⊆ ⋃ s ∈ Finset.Ico 1 m, (firstExitFinSet m d s ∩ B_set) := by
      intro v ⟨hvB, hvA⟩; obtain ⟨s, hsIcc, hsF⟩ :=
        Set.mem_iUnion₂.mp (exists_norm_ge_subset_biUnion_firstExit (by linarith) hvA)
      obtain ⟨hs1, hsm⟩ := Finset.mem_Icc.mp hsIcc
      exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨hs1, lt_of_le_of_ne hsm fun h ↦ by
        subst h; linarith [hsF.2, mem_closedBall_zero_iff.mp hvB]⟩) ⟨hsF, hvB⟩
    have hBA_le : π (B_set ∩ A_set) ≤ ENNReal.ofReal (1 / (d - 1) ^ 3) := calc
      π (B_set ∩ A_set) ≤ π (⋃ s ∈ Finset.Ico 1 m, (firstExitFinSet m d s ∩ B_set)) :=
        measure_mono hBA_sub
      _ ≤ ∑ s ∈ Finset.Ico 1 m, π (firstExitFinSet m d s ∩ B_set) := measure_biUnion_finset_le _ _
      _ ≤ ∑ s ∈ Finset.Ico 1 m, π (firstExitFinSet m d s) * ENNReal.ofReal (1 / (d - 1) ^ 3) :=
          Finset.sum_le_sum fun s hs ↦
            ballUpper_exit_term_le hV_indep hV_law (Finset.mem_Ico.mp hs).2 (by linarith)
      _ ≤ 1 * ENNReal.ofReal (1 / (d - 1) ^ 3) := by
          rw [← Finset.sum_mul]; gcongr; rw [← measure_biUnion_finset (fun s₁ _ s₂ _ h ↦
            pairwiseDisjoint_firstExitFinSet m d h) (fun s _ ↦ measurableSet_firstExitFinSet m d s)]
          exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      _ = ENNReal.ofReal (1 / (d - 1) ^ 3) := one_mul _
    have htotal_real : (m : ℝ) ^ (-3 : ℝ) + 1 / (d - 1) ^ 3 ≤
        c' * (Real.log m) ^ 3 / (m : ℝ) ^ 3 := by
      have hm_pow : (m : ℝ) ^ (-3 : ℝ) = 1 / (m : ℝ) ^ 3 := by
        rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
          Real.rpow_natCast, one_div]
      have hd_inv : 1 / (d - 1) ^ 3 ≤ 8 / d ^ 3 := (one_div_le_one_div_of_le
        (by positivity : 0 < (d / 2) ^ 3) (pow_le_pow_left₀ (by positivity)
          (by linarith : d / 2 ≤ d - 1) 3)).trans_eq (by field_simp; ring)
      have hd_eq : 8 / d ^ 3 = (8 / c₀ ^ 3) * (Real.log m) ^ 3 / (m : ℝ) ^ 3 := by
        dsimp only [d]; field_simp [hc₀_pos.ne', hm_pos.ne', hlog_pos.ne']
      have h1_le_log : 1 ≤ (Real.log 2)⁻¹ ^ 3 * (Real.log m) ^ 3 := by
        simpa [mul_pow] using pow_le_pow_left₀ zero_le_one (show (1 : ℝ) ≤ (Real.log 2)⁻¹ *
          Real.log m by rw [inv_mul_eq_div, one_le_div hlog2_pos]; exact hlog_ge) 3
      calc (m : ℝ) ^ (-3 : ℝ) + 1 / (d - 1) ^ 3
          ≤ (1 / (m : ℝ) ^ 3) * ((Real.log 2)⁻¹ ^ 3 * (Real.log m) ^ 3) + 8 / d ^ 3 := by
            rw [hm_pow]; exact add_le_add (le_mul_of_one_le_right (by positivity) h1_le_log) hd_inv
        _ = (8 / c₀ ^ 3 + (Real.log 2)⁻¹ ^ 3) * (Real.log m) ^ 3 / (m : ℝ) ^ 3 := by
            rw [hd_eq]; ring
        _ ≤ c' * (Real.log m) ^ 3 / (m : ℝ) ^ 3 := by gcongr; exact le_max_right _ _
    calc π B_set ≤ π (B_set ∩ A_setᶜ) + π (B_set ∩ A_set) :=
          (measure_mono fun v hv ↦ by by_cases ha : v ∈ A_set <;> simp [hv, ha]).trans
            (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((m : ℝ) ^ (-3 : ℝ) + 1 / (d - 1) ^ 3) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]; exact add_le_add hnotA_le hBA_le
      _ ≤ ENNReal.ofReal (c' * (Real.log m) ^ 3 / (m : ℝ) ^ 3) :=
          ENNReal.ofReal_le_ofReal htotal_real

end BallUpperBound

/-! ### 4. Pointwise Density Lower Bound -/

section PointwiseLowerBound

private lemma lconvolution_closedBall_ge {f g : E3 → ℝ≥0∞} {u u₀ : E3} {r c₁ c₂ : ℝ}
    (hr : 0 ≤ r) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf : ∀ y ∈ Metric.closedBall u₀ r, ENNReal.ofReal c₁ ≤ f y)
    (hg : ∀ y ∈ Metric.closedBall u₀ r, ENNReal.ofReal c₂ ≤ g (u - y)) :
    ENNReal.ofReal (c₁ * c₂ * (r ^ 3 * (Real.pi * 4 / 3))) ≤ (f ⋆ₗ[volume] g) u := by
  rw [lconvolution_eq_lintegral_sub]
  have hvol : volume (Metric.closedBall u₀ r) = ENNReal.ofReal (r ^ 3 * (Real.pi * 4 / 3)) := by
    rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hr 3,
      ← ENNReal.ofReal_mul (by positivity)]
  refine (le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_closedBall fun y hy ↦
    mul_le_mul' (hf y hy) (hg y hy))).trans (setLIntegral_le_lintegral _ _)
  rw [setLIntegral_const, hvol, ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul (by positivity)]

private lemma levyStepVectorDensity3D_ge_base {ℓ₀ L : ℝ} (hℓ₀ : 1 < ℓ₀) (hL : ℓ₀ ≤ L) :
    let r₀ : ℝ := min 2 ((1 + ℓ₀) / 2)
    ∀ u : E3, ‖u‖ ≤ r₀ →
      ENNReal.ofReal (1 / (8 * Real.pi * r₀ ^ 4)) ≤
        levyStepVectorDensity3D 2 (ENNReal.ofReal L) u := by
  intro r₀ u hu; have hr₀_gt1 : 1 < r₀ := lt_min (by norm_num) (by linarith)
  have hr₀_lt : r₀ < ℓ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  by_cases hu0 : u = 0
  · subst hu0; rw [levyStepVectorDensity3D_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
    exact le_top
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have huL : ENNReal.ofReal ‖u‖ < ENNReal.ofReal L :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (lt_of_le_of_lt hu (hr₀_lt.trans_le hL))
    rw [levyStepVectorDensity3D_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hu0 h),
      levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hu_pos h)]
    have ha := normConst_two_half_le L
    have h8 : 1 / (8 * Real.pi * r₀ ^ 4) = (1 / 2) / (4 * Real.pi * r₀ ^ 4) := by ring
    by_cases hu1 : ‖u‖ ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hu1), mul_one, h8]
      have hpow : ‖u‖ ^ 2 ≤ r₀ ^ 4 :=
        (pow_le_pow_left₀ hu_pos.le hu1 2).trans (by norm_num; exact one_le_pow₀ hr₀_gt1.le)
      exact ENNReal.ofReal_le_ofReal (div_le_div₀ (by positivity) ha (by positivity) (by gcongr))
    · push Not at hu1; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hu1.not_ge h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h huL), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 1 / (8 * Real.pi * r₀ ^ 4) = (1 / 2) / (4 * Real.pi * r₀ ^ 4) := h8
        _ ≤ levyNormConst 2 (ENNReal.ofReal L) / (4 * Real.pi * ‖u‖ ^ 4) := div_le_div₀
            (by positivity) ha (by positivity) (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hu_pos.le hu 4) (by positivity))
        _ = levyNormConst 2 (ENNReal.ofReal L) / (4 * Real.pi * ‖u‖ ^ 2) * ‖u‖ ^ (-2 : ℝ) := by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le,
              Real.rpow_natCast]; ring

private lemma iterLConvolution_ge_small_m {ℓ₀ : ℝ} (hℓ₀ : 1 < ℓ₀) (M : ℕ) :
    ∃ c_small : ℝ, 0 < c_small ∧
      ∀ {L : ℝ}, ℓ₀ ≤ L → ∀ {m : ℕ}, 1 ≤ m → m ≤ M → ∀ x : E3, ‖x‖ ≤ (m : ℝ) →
        ENNReal.ofReal c_small ≤
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) (m - 1) x := by
  let r₀ : ℝ := min 2 ((1 + ℓ₀) / 2); have hr₀_gt1 : 1 < r₀ := lt_min (by norm_num) (by linarith)
  let ε : ℝ := (r₀ - 1) / 2; let ρ : ℝ := ε / 2; let c_base : ℝ := 1 / (8 * Real.pi * r₀ ^ 4)
  let step : ℝ := c_base * (ρ ^ 3 * (Real.pi * 4 / 3)); let q : ℝ := min 1 step
  have hε_pos : 0 < ε := (by positivity); have hρ_pos : 0 < ρ := (by positivity)
  have hc_base_pos : 0 < c_base := (by positivity); have hstep_pos : 0 < step := (by positivity)
  have hq_pos : 0 < q := lt_min zero_lt_one hstep_pos
  refine ⟨c_base * q ^ M, mul_pos hc_base_pos (pow_pos hq_pos M), fun {L} hL {m} hm1 hmM x hx ↦ ?_⟩
  have hind : ∀ k : ℕ, 1 ≤ k → ∀ y : E3, ‖y‖ ≤ (k : ℝ) + ε →
      ENNReal.ofReal (c_base * step ^ (k - 1)) ≤
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) (k - 1) y := by
    intro k hk1; induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · intro y hy; simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one, iterLConvolution_zero]
        dsimp only [ε] at hy; push_cast at hy
        exact levyStepVectorDensity3D_ge_base hℓ₀ hL y (by linarith)
      · have hk1' : 1 ≤ k := Nat.pos_of_ne_zero hk0; intro y hy; push_cast at hy
        rw [show k + 1 - 1 = (k - 1) + 1 by omega, iterLConvolution_succ]
        let s : ℝ := max 0 (‖y‖ - 1 - ε / 2); let y₀ : E3 := (s / ‖y‖) • y
        have hy₀_norm : ‖y₀‖ = s := by
          by_cases hy0 : y = 0
          · subst hy0; simp [y₀, s, le_of_lt (by linarith : -1 - ε / 2 < 0)]
          · rw [norm_smul, Real.norm_of_nonneg (by positivity),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy0)]
        have hs_le : s ≤ (k : ℝ) + ε / 2 := max_le (by positivity) (by linarith)
        have hsub_le : ‖y - y₀‖ ≤ 1 + ε / 2 := by
          by_cases hy0 : y = 0
          · subst hy0; simp [y₀]; linarith
          · have hyn := norm_ne_zero_iff.mpr hy0
            rw [show y - y₀ = ((‖y‖ - s) / ‖y‖) • y by
                dsimp only [y₀]; rw [sub_div, div_self hyn, sub_smul, one_smul],
              norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr
                (max_le (norm_nonneg _) (by linarith))) (norm_nonneg _)), div_mul_cancel₀ _ hyn]
            linarith [le_max_right (0 : ℝ) (‖y‖ - 1 - ε / 2)]
        have hconv := lconvolution_closedBall_ge (u := y) (u₀ := y₀) hρ_pos.le
          (mul_nonneg hc_base_pos.le (pow_nonneg hstep_pos.le _)) hc_base_pos.le
          (fun z hz ↦ ih hk1' z (by
            rw [Metric.mem_closedBall, dist_eq_norm] at hz
            have hz_le := norm_add_le (z - y₀) y₀; rw [sub_add_cancel] at hz_le
            linarith [hz_le, hy₀_norm, hs_le, show ρ = ε / 2 from rfl]))
          (fun z hz ↦ levyStepVectorDensity3D_ge_base hℓ₀ hL (y - z) (by
            rw [Metric.mem_closedBall, dist_eq_norm] at hz
            have h1 : ‖y - z‖ ≤ ‖y - y₀‖ + ‖z - y₀‖ := by
              rw [← sub_sub_sub_cancel_right y z y₀]; exact norm_sub_le _ _
            dsimp only [ρ, ε] at *; linarith))
        refine (ENNReal.ofReal_le_ofReal ?_).trans hconv
        rw [show k - 1 + 1 = (k - 1) + 1 by omega, pow_succ]; dsimp only [step]; ring_nf; rfl
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((pow_le_pow_of_le_one hq_pos.le (min_le_left _ _) (by omega)).trans
      (pow_le_pow_left₀ hq_pos.le (min_le_right _ _) _)) hc_base_pos.le)).trans
    (hind m hm1 x (by linarith))

private lemma cauchy_prob_norm_ge_two_mul_term {δ₃ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : ℕ → Ω → E3} {L : ℝ}
    (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) P)
    {m s : ℕ} (hs_lt : s < m)
    (hU₂_ge : ENNReal.ofReal δ₃ ≤
      P {ω | ‖additivePath 0 (fun i ↦ V (s + i) ω) (m - s)‖ ≤ 2 * (m : ℝ)}) :
    let π := Measure.pi (fun _ : Fin m ↦ levyStepVectorMeasure E3 2 (ENNReal.ofReal L))
    π (firstExitFinSet m (4 * (m : ℝ)) s) * ENNReal.ofReal δ₃ ≤
      π (firstExitFinSet m (4 * (m : ℝ)) s ∩ {v | 2 * (m : ℝ) ≤ ‖finPartialSum v m‖}) := by
  intro π; have _ := isProbabilityMeasure_cauchyVec L
  have hlaw_pi := hasLaw_prefix_pi hV_indep hV_law m
  let G_fin : Set (Fin m → E3) := {v | 2 * (m : ℝ) ≤ ‖finPartialSum v m‖}
  have hG_meas : MeasurableSet G_fin := measurableSet_le measurable_const
    (continuous_norm.measurable.comp (measurable_finPartialSum m m))
  let U₁ : Ω → (Fin s → E3) := fun ω i ↦ V i ω
  let U₂ : Ω → E3 := fun ω ↦ ∑ k ∈ Finset.Ico s m, V k ω
  let S₂ : Set E3 := Metric.closedBall (0 : E3) (2 * (m : ℝ))
  have hsub_pre : U₁ ⁻¹' firstExitFinSet s (4 * (m : ℝ)) s ∩ U₂ ⁻¹' S₂ ⊆
      (fun ω (j : Fin m) ↦ V j ω) ⁻¹' (firstExitFinSet m (4 * (m : ℝ)) s ∩ G_fin) := by
    intro ω ⟨hω1, hω2⟩
    rw [← preimage_firstExitFinSet_eq V hs_lt.le (4 * (m : ℝ))] at hω1; refine ⟨hω1, ?_⟩
    have hsum_m : finPartialSum (fun j : Fin m ↦ V j ω) m =
        finPartialSum (fun j : Fin m ↦ V j ω) s + U₂ ω := by
      rw [finPartialSum_additivePath V m le_rfl ω, finPartialSum_additivePath V m hs_lt.le ω,
        additivePath_def, zero_add, additivePath_def, zero_add]
      exact (Finset.sum_range_add_sum_Ico _ hs_lt.le).symm
    have htri := norm_sub_le (finPartialSum (fun j : Fin m ↦ V j ω) s + U₂ ω) (U₂ ω)
    rw [add_sub_cancel_right] at htri
    dsimp only [G_fin, Set.mem_preimage, Set.mem_ofPred_eq]; rw [hsum_m]
    linarith only [htri, hω1.2, mem_closedBall_zero_iff.mp hω2]
  have hU₂_pre : ENNReal.ofReal δ₃ ≤ P (U₂ ⁻¹' S₂) := by
    rwa [show U₂ ⁻¹' S₂ = {ω | ‖additivePath 0 (fun i ↦ V (s + i) ω) (m - s)‖ ≤ 2 * (m : ℝ)} by
      ext ω; simp only [Set.mem_preimage, U₂, S₂, mem_closedBall_zero_iff, additivePath_def,
        zero_add, Finset.sum_Ico_eq_sum_range, Set.mem_ofPred_eq]]
  have hind_meas := (indep_prefix_suffix_sum hV_indep hV_law (m := m)).measure_inter_preimage_eq_mul
    (firstExitFinSet s (4 * (m : ℝ)) s) S₂ (measurableSet_firstExitFinSet s (4 * (m : ℝ)) s)
    measurableSet_closedBall
  rw [← hasLaw_measure_preimage hlaw_pi (measurableSet_firstExitFinSet m (4 * (m : ℝ)) s),
    preimage_firstExitFinSet_eq V hs_lt.le (4 * (m : ℝ)), ← hasLaw_measure_preimage hlaw_pi
      ((measurableSet_firstExitFinSet m (4 * (m : ℝ)) s).inter hG_meas)]
  exact (mul_le_mul_of_nonneg_left hU₂_pre zero_le).trans
    (hind_meas.symm.le.trans (measure_mono hsub_pre))

private lemma cauchy_prob_norm_ge_two_mul {δ₃ : ℝ} (hδ₃_le1 : δ₃ ≤ 1)
    (hnorm_le : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : ℕ → Ω → E3} {L : ℝ},
      1 < L → iIndepFun V P →
      (∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) P) →
      ∀ {m s : ℕ}, 1 ≤ s → s ≤ m →
      ENNReal.ofReal δ₃ ≤ P {ω | ‖additivePath 0 (fun j ↦ V j ω) s‖ ≤ 2 * (m : ℝ)})
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {V : ℕ → Ω → E3} {L : ℝ}
    (hL : 1 < L) (hV_indep : iIndepFun V P)
    (hV_law : ∀ k, HasLaw (V k) (levyStepVectorMeasure E3 2 (ENNReal.ofReal L)) P)
    {m : ℕ} (hm1 : 1 ≤ m) (hmL : 12 * (m : ℝ) ≤ L) :
    ENNReal.ofReal ((1 - Real.exp (-1 / 48)) * δ₃) ≤
      P {ω | 2 * (m : ℝ) ≤ ‖additivePath 0 (fun j ↦ V j ω) m‖} := by
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
  have _ := isProbabilityMeasure_cauchyVec L; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hfar := prob_cauchy_exists_norm_ge hL hV_indep hV_law hm1
    (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm1] : 1 ≤ 4 * (m : ℝ)) (by linarith)
  rw [show -(m : ℝ) / (12 * (4 * (m : ℝ))) = -1 / 48 by field_simp [hm_pos.ne']; ring] at hfar
  let π := Measure.pi (fun _ : Fin m ↦ ν); have hlaw_pi := hasLaw_prefix_pi hV_indep hV_law m
  let G_fin : Set (Fin m → E3) := {v | 2 * (m : ℝ) ≤ ‖finPartialSum v m‖}
  have hG_meas : MeasurableSet G_fin := measurableSet_le measurable_const
    (continuous_norm.measurable.comp (measurable_finPartialSum m m))
  have hterm : ∀ s ∈ Finset.Icc 1 m, π (firstExitFinSet m (4 * (m : ℝ)) s) * ENNReal.ofReal δ₃ ≤
      π (firstExitFinSet m (4 * (m : ℝ)) s ∩ G_fin) := fun s hs_Icc ↦ by
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hs_Icc).2 with rfl | hs_lt
    · rw [Set.inter_eq_left.mpr fun v hv ↦ by
        dsimp only [G_fin, Set.mem_ofPred_eq]; linarith [hv.2]]
      exact le_trans (by gcongr; exact ENNReal.ofReal_le_one.mpr hδ₃_le1) (mul_one _).le
    · exact cauchy_prob_norm_ge_two_mul_term hV_indep hV_law hs_lt
        (hnorm_le hL (hV_indep.precomp (g := fun i : ℕ ↦ s + i)
          fun _ _ h ↦ Nat.add_left_cancel h) (fun i ↦ hV_law (s + i)) (by omega) (by omega))
  rw [preimage_exists_norm_ge V m (4 * (m : ℝ)), hasLaw_measure_preimage hlaw_pi
    (measurableSet_exists_finPartialSum_ge m (4 * (m : ℝ)))] at hfar
  rw [show {ω | 2 * (m : ℝ) ≤ ‖additivePath 0 (fun j ↦ V j ω) m‖} =
      (fun ω (j : Fin m) ↦ V j ω) ⁻¹' G_fin by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, G_fin,
        finPartialSum_additivePath V m le_rfl ω], hasLaw_measure_preimage hlaw_pi hG_meas]
  calc ENNReal.ofReal ((1 - Real.exp (-1 / 48)) * δ₃)
      = ENNReal.ofReal (1 - Real.exp (-1 / 48)) * ENNReal.ofReal δ₃ :=
        ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))
    _ ≤ (∑ s ∈ Finset.Icc 1 m, π (firstExitFinSet m (4 * (m : ℝ)) s)) * ENNReal.ofReal δ₃ := by
        gcongr; exact hfar.trans ((measure_mono (exists_norm_ge_subset_biUnion_firstExit
          (by positivity))).trans (measure_biUnion_finset_le _ _))
    _ ≤ ∑ s ∈ Finset.Icc 1 m, π (firstExitFinSet m (4 * (m : ℝ)) s ∩ G_fin) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
    _ ≤ π G_fin := by
        rw [← measure_biUnion_finset (fun s₁ _ s₂ _ h ↦ (pairwiseDisjoint_firstExitFinSet m
          (4 * (m : ℝ)) h).mono Set.inter_subset_left Set.inter_subset_left) fun s _ ↦
          (measurableSet_firstExitFinSet m (4 * (m : ℝ)) s).inter hG_meas]
        exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_right)

private lemma iterLConvolution_ge_single_block :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {L : ℝ}, 1 < L → ∀ {m : ℕ}, 1 ≤ m → 12 * (m : ℝ) ≤ L → ∀ u : E3, ‖u‖ ≤ 2 * (m : ℝ) →
        ENNReal.ofReal (c₀ / (m : ℝ) ^ 3) ≤
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) (m - 1) u := by
  obtain ⟨δ₃, hδ₃_pos, hnorm_le⟩ := cauchy_prob_norm_le_const_mul (c := 2) (by norm_num)
  let δ₂ : ℝ := 1 - Real.exp (-1 / 48)
  have hδ₂_pos : 0 < δ₂ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hδ₃_le1 : δ₃ ≤ 1 := by
    have _ := isProbabilityMeasure_cauchyVec 2
    have hb := hnorm_le (by norm_num : (1 : ℝ) < 2)
      (iIndepFun_infinitePi (X := fun _ (x : E3) ↦ x) fun _ ↦ measurable_id)
      (fun k ↦ ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩)
      (m := 1) (s := 1) le_rfl le_rfl
    exact ENNReal.ofReal_le_one.mp
      (hb.trans ((measure_mono (Set.subset_univ _)).trans_eq measure_univ))
  let δ_shell : ℝ := δ₂ * δ₃; have hδ_shell_pos : 0 < δ_shell := mul_pos hδ₂_pos hδ₃_pos
  have hδ_shell_lt1 : δ_shell < 1 := by
    have : δ₂ < 1 := sub_lt_self 1 (Real.exp_pos (-1 / 48)); nlinarith
  obtain ⟨C₀_raw, _, hnorm_C₀⟩ :=
    cauchy_prob_norm_le_ge_delta (by linarith : 0 < 1 - δ_shell / 2) (by linarith)
  let C₀ : ℝ := max 2 C₀_raw; have hC₀_pos : 0 < C₀ := (by linarith [le_max_left 2 C₀_raw])
  let c₀ : ℝ := (δ_shell / 2) / (C₀ ^ 3 * (Real.pi * 4 / 3))
  refine ⟨c₀, by positivity, fun {L} hL {m} hm1 hmL u hu ↦ ?_⟩
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal L)
  have _ := isProbabilityMeasure_cauchyVec L; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let P : Measure (ℕ → E3) := Measure.infinitePi fun _ : ℕ ↦ ν
  let V : ℕ → (ℕ → E3) → E3 := fun i ω ↦ ω i
  have hV_indep : iIndepFun V P :=
    iIndepFun_infinitePi (X := fun _ (x : E3) ↦ x) fun _ ↦ measurable_id
  have hV_law : ∀ k, HasLaw (V k) ν P := fun k ↦
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  have hlaw_Zm := hasLaw_additivePath hV_indep hV_law hm1
  let Z_m : (ℕ → E3) → E3 := fun ω ↦ additivePath 0 (fun j ↦ V j ω) m
  let φ := iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) (m - 1)
  let μ := volume.withDensity φ
  have _ : IsProbabilityMeasure μ :=
    hlaw_Zm.isProbabilityMeasure_iff.mp hV_indep.isProbabilityMeasure
  have hP_ge2m : ENNReal.ofReal (δ₂ * δ₃) ≤ μ {y : E3 | 2 * (m : ℝ) ≤ ‖y‖} := by
    have h := cauchy_prob_norm_ge_two_mul hδ₃_le1 hnorm_le hL hV_indep hV_law hm1 hmL
    rwa [show {ω | 2 * (m : ℝ) ≤ ‖additivePath 0 (fun j ↦ V j ω) m‖} =
        Z_m ⁻¹' {y : E3 | 2 * (m : ℝ) ≤ ‖y‖} from rfl, hasLaw_measure_preimage hlaw_Zm
          (measurableSet_le measurable_const continuous_norm.measurable)] at h
  have hP_leCm : ENNReal.ofReal (1 - δ_shell / 2) ≤ μ {y : E3 | ‖y‖ ≤ C₀ * (m : ℝ)} := by
    have h := (hnorm_C₀ hL hV_indep hV_law (m := m) (s := m) hm1 le_rfl).trans
      (measure_mono (t := {ω | ‖additivePath 0 (fun j ↦ V j ω) m‖ ≤ C₀ * (m : ℝ)}) fun ω hω ↦
        le_trans hω (mul_le_mul_of_nonneg_right (le_max_right 2 C₀_raw) (Nat.cast_nonneg m)))
    rwa [show {ω | ‖additivePath 0 (fun j ↦ V j ω) m‖ ≤ C₀ * (m : ℝ)} =
        Z_m ⁻¹' {y : E3 | ‖y‖ ≤ C₀ * (m : ℝ)} from rfl, hasLaw_measure_preimage hlaw_Zm
          (measurableSet_le continuous_norm.measurable measurable_const)] at h
  let A_shell : Set E3 := {y | 2 * (m : ℝ) ≤ ‖y‖ ∧ ‖y‖ ≤ C₀ * (m : ℝ)}
  have hA_meas : MeasurableSet A_shell := (measurableSet_le measurable_const
    continuous_norm.measurable).inter (measurableSet_le continuous_norm.measurable measurable_const)
  have hμ_shell : ENNReal.ofReal (δ_shell / 2) ≤ μ A_shell := by
    refine (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (le_trans ?_ (calc
      μ {y : E3 | 2 * (m : ℝ) ≤ ‖y‖} + μ {y : E3 | ‖y‖ ≤ C₀ * (m : ℝ)} =
          μ ({y : E3 | 2 * (m : ℝ) ≤ ‖y‖} ∪ {y : E3 | ‖y‖ ≤ C₀ * (m : ℝ)}) + μ A_shell :=
        (measure_union_add_inter _
          (measurableSet_le continuous_norm.measurable measurable_const)).symm
      _ ≤ 1 + μ A_shell := add_le_add ((measure_mono (μ := μ)
          (Set.subset_univ _)).trans_eq measure_univ) le_rfl))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
      show 1 + δ_shell / 2 = δ_shell + (1 - δ_shell / 2) by ring,
      ENNReal.ofReal_add hδ_shell_pos.le (by linarith)]
    exact add_le_add hP_ge2m hP_leCm
  have hvol_le : volume A_shell ≤ ENNReal.ofReal ((C₀ * (m : ℝ)) ^ 3 * (Real.pi * 4 / 3)) :=
    (measure_mono (t := Metric.closedBall (0 : E3) (C₀ * (m : ℝ))) fun y hy ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy.2).trans_eq
      (by rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (by positivity) 3,
        ← ENNReal.ofReal_mul (by positivity)])
  have hlint_le : μ A_shell ≤ φ u * ENNReal.ofReal ((C₀ * (m : ℝ)) ^ 3 * (Real.pi * 4 / 3)) := by
    rw [withDensity_apply _ hA_meas]
    exact ((setLIntegral_mono' hA_meas fun y hy ↦ (isRadiallyDecreasingENNReal_iff.mp
      (isRadiallyDecreasing_cauchyIter L (m - 1))) (hu.trans hy.1)).trans
      (by rw [setLIntegral_const]; gcongr))
  have hV_pos : 0 < (C₀ * (m : ℝ)) ^ 3 * (Real.pi * 4 / 3) := (by positivity)
  have hmul_le := hμ_shell.trans hlint_le
  rw [← ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hV_pos).ne' ENNReal.ofReal_ne_top,
    ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hV_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_pos.le)] at hmul_le
  exact (ENNReal.ofReal_le_ofReal (show c₀ / (m : ℝ) ^ 3 = ((C₀ * (m : ℝ)) ^ 3 *
    (Real.pi * 4 / 3))⁻¹ * (δ_shell / 2) by
      dsimp only [c₀]; field_simp [hm_pos.ne', hC₀_pos.ne', Real.pi_ne_zero]).le).trans hmul_le

private lemma cauchy_conv_block_step {f g : E3 → ℝ≥0∞} {j K : ℕ} {A B c_j c₀ stepFactor : ℝ}
    (hj1 : 1 ≤ j) (hjK : j ≤ K) (hA_pos : 0 < A) (hB_pos : 0 < B) (hc_j : 0 ≤ c_j)
    (hc₀ : 0 ≤ c₀)
    (hstep_def : stepFactor = (Real.pi * 4 / 3) / (((K : ℝ) * ((K : ℝ) + 1)) ^ 3) * c₀)
    (hf : ∀ y : E3, ‖y‖ ≤ (1 + 1 / (j : ℝ)) * A → ENNReal.ofReal (c_j / A ^ 3) ≤ f y)
    (hg : ∀ y : E3, ‖y‖ ≤ 2 * B → ENNReal.ofReal (c₀ / B ^ 3) ≤ g y)
    {u : E3} (hu : ‖u‖ ≤ (1 + 1 / ((j : ℝ) + 1)) * (A + B)) :
    ENNReal.ofReal (c_j * stepFactor / (A + B) ^ 3) ≤ (f ⋆ₗ[volume] g) u := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj1
  have hK1 : 1 ≤ K := hj1.trans hjK; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  have hAB_pos : 0 < A + B := add_pos hA_pos hB_pos; let u₀ : E3 := (A / (A + B)) • u
  let r_ball : ℝ := min (A / ((j : ℝ) * ((j : ℝ) + 1))) (((j : ℝ) / ((j : ℝ) + 1)) * B)
  have hu₀_norm : ‖u₀‖ ≤ (1 + 1 / ((j : ℝ) + 1)) * A := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by field_simp [hAB_pos.ne'])
  have hnorm_sub : ‖u - u₀‖ ≤ (1 + 1 / ((j : ℝ) + 1)) * B := by
    rw [show u - u₀ = (B / (A + B)) • u by
        dsimp only [u₀]; conv_lhs => arg 1; rw [← one_smul ℝ u]
        rw [← sub_smul]; congr 1; field_simp [hAB_pos.ne']; ring,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by field_simp [hAB_pos.ne'])
  have hconv := lconvolution_closedBall_ge (u := u) (u₀ := u₀) (by positivity : 0 ≤ r_ball)
    (by positivity : 0 ≤ c_j / A ^ 3) (by positivity : 0 ≤ c₀ / B ^ 3)
    (fun y hy ↦ hf y (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hy_le := norm_add_le (y - u₀) u₀; rw [sub_add_cancel] at hy_le
      have hsum : (1 + 1 / ((j : ℝ) + 1)) * A + A / ((j : ℝ) * ((j : ℝ) + 1)) =
          (1 + 1 / (j : ℝ)) * A := by
        field_simp [hj_pos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)]; ring
      linarith [hy_le, hy.trans (min_le_left _ _), hu₀_norm, hsum]))
    (fun y hy ↦ hg (u - y) (by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      have hsum : (1 + 1 / ((j : ℝ) + 1)) * B + ((j : ℝ) / ((j : ℝ) + 1)) * B = 2 * B := by
        field_simp [(by linarith : (j : ℝ) + 1 ≠ 0)]; ring
      have h1 : ‖u - y‖ ≤ ‖u - u₀‖ + ‖y - u₀‖ := by
        rw [← sub_sub_sub_cancel_right u y u₀]; exact norm_sub_le _ _
      linarith [hy.trans (min_le_right _ _), hnorm_sub, hsum]))
  refine (ENNReal.ofReal_le_ofReal ?_).trans hconv; dsimp only [r_ball]
  by_cases hcase : A / ((j : ℝ) * ((j : ℝ) + 1)) ≤ ((j : ℝ) / ((j : ℝ) + 1)) * B
  · rw [min_eq_left hcase]
    have hj_le_K : ((j : ℝ) * ((j : ℝ) + 1)) ^ 3 ≤ ((K : ℝ) * ((K : ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul (by exact_mod_cast hjK)
        (by linarith [show (j : ℝ) ≤ K by exact_mod_cast hjK]) (by positivity) hK_pos.le) 3
    have hB_le : B ^ 3 ≤ (A + B) ^ 3 := pow_le_pow_left₀ hB_pos.le (by linarith) 3
    rw [show (c_j / A ^ 3) * (c₀ / B ^ 3) *
        ((A / ((j : ℝ) * ((j : ℝ) + 1))) ^ 3 * (Real.pi * 4 / 3)) =
        c_j * ((Real.pi * 4 / 3) / (((j : ℝ) * ((j : ℝ) + 1)) ^ 3) * c₀) / B ^ 3 by
      field_simp [hA_pos.ne', hB_pos.ne', hj_pos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)], hstep_def]
    gcongr
  · push Not at hcase; rw [min_eq_right hcase.le]
    have hA_le : A ^ 3 ≤ (A + B) ^ 3 := pow_le_pow_left₀ hA_pos.le (by linarith) 3
    have hpow_le : (((K : ℝ) * ((K : ℝ) + 1)) ^ 3)⁻¹ ≤ ((j : ℝ) * ((j : ℝ) + 1)⁻¹) ^ 3 := by
      have hj_half : (1 / 2 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := (div_le_div_iff₀ (by norm_num)
        (by linarith)).mpr (by linarith [show (1 : ℝ) ≤ j by exact_mod_cast hj1])
      have hK_half : 1 / ((K : ℝ) * ((K : ℝ) + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le
        (by norm_num) (by nlinarith [show (1 : ℝ) ≤ K by exact_mod_cast hK1])
      rw [← inv_pow]; simpa only [div_eq_mul_inv, one_mul] using
        pow_le_pow_left₀ (by positivity) (hK_half.trans hj_half) 3
    rw [show (c_j / A ^ 3) * (c₀ / B ^ 3) *
        ((((j : ℝ) / ((j : ℝ) + 1)) * B) ^ 3 * (Real.pi * 4 / 3)) =
        c_j * ((Real.pi * 4 / 3) * ((j : ℝ) / ((j : ℝ) + 1)) ^ 3 * c₀) / A ^ 3 by
      field_simp [hA_pos.ne', hB_pos.ne', (by linarith : (j : ℝ) + 1 ≠ 0)], hstep_def]
    simp_rw [div_eq_mul_inv]; gcongr

/-- **Pointwise density lower bound:** for any `α > 0` and `1 < ℓ₀`, there is `c > 0` such that
for all `L ≥ ℓ₀`, `1 ≤ m ≤ α * L`, and `‖x‖ ≤ m`, the `m`-step iterated convolution density at
`x` is at least `c / m ^ 3`. -/
theorem cauchy_iterLConvolution_ge_inv_cube {α ℓ₀ : ℝ} (hα : 0 < α) (hℓ₀ : 1 < ℓ₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {L : ℝ}, ℓ₀ ≤ L → ∀ {m : ℕ}, 1 ≤ m → (m : ℝ) ≤ α * L →
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ (m : ℝ) →
        ENNReal.ofReal (c / (m : ℝ) ^ 3) ≤
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L)) (m - 1) x := by
  let K : ℕ := max 1 (Nat.ceil (24 * α)); have hK1 : 1 ≤ K := le_max_left _ _
  have hK_real : 24 * α ≤ K := (Nat.le_ceil (24 * α)).trans (by exact_mod_cast le_max_right 1 _)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK1
  obtain ⟨c_small, hc_small_pos, hsmall⟩ := iterLConvolution_ge_small_m hℓ₀ (2 * K)
  obtain ⟨c₀, hc₀_pos, hblock⟩ := iterLConvolution_ge_single_block
  let stepFactor : ℝ := (Real.pi * 4 / 3) / (((K : ℝ) * ((K : ℝ) + 1)) ^ 3) * c₀
  let c : ℝ := min c_small (c₀ * stepFactor ^ (K - 1))
  have hc_pos : 0 < c := lt_min hc_small_pos (mul_pos hc₀_pos (pow_pos (by positivity) _))
  refine ⟨c, hc_pos, fun {L} hL {m} hm1 hmL x hx ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  by_cases hm_lt : m ≤ 2 * K
  · exact (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_left hc_pos.le zero_lt_one
      (one_le_pow₀ (by exact_mod_cast hm1))).trans
      (by rw [div_one]; exact min_le_left _ _))).trans (hsmall hL hm1 hm_lt x hx)
  · push Not at hm_lt; let q : ℕ := m / K; let r : ℕ := m % K
    let blockLen : ℕ → ℕ := fun i ↦ if i < r then q + 1 else q
    have hq_ge2 : 2 ≤ q := (Nat.le_div_iff_mul_le hK1).mpr (by linarith [hm_lt])
    have hblock_ge1 : ∀ i, 1 ≤ blockLen i := fun i ↦ by dsimp only [blockLen]; split_ifs <;> omega
    have hblock_le_L : ∀ i, 12 * (blockLen i : ℝ) ≤ L := fun i ↦ by
      have hbi : (blockLen i : ℝ) ≤ q + 1 := by
        dsimp only [blockLen]; split_ifs <;> push_cast <;> linarith
      have hq_le : (q : ℝ) ≤ m / K :=
        (le_div_iff₀ hK_pos).mpr (by exact_mod_cast Nat.div_mul_le_self m K)
      have hm_div : (m : ℝ) / K ≤ L / 24 :=
        (div_le_div_iff₀ hK_pos (by norm_num)).mpr (by nlinarith)
      have : (2 * K : ℝ) ≤ m := (by exact_mod_cast hm_lt.le); linarith [show 24 ≤ L by nlinarith]
    have hsum_K : ∑ i ∈ Finset.range K, blockLen i = m := by
      have hr : r < K := Nat.mod_lt m hK1; rw [← Finset.sum_range_add_sum_Ico _ hr.le]
      rw [Finset.sum_congr rfl fun i hi ↦ show blockLen i = q + 1 by
          simp [blockLen, Finset.mem_range.mp hi], Finset.sum_congr rfl fun i hi ↦
          show blockLen i = q by simp [blockLen, not_lt.mpr (Finset.mem_Ico.mp hi).1],
        Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico, smul_eq_mul,
          smul_eq_mul]
      calc r * (q + 1) + (K - r) * q = (r + (K - r)) * q + r := by ring
        _ = m := by rw [Nat.add_sub_cancel' hr.le]; exact Nat.div_add_mod m K
    let A : ℕ → ℕ := fun j ↦ ∑ i ∈ Finset.range j, blockLen i
    have hA_succ : ∀ j, A (j + 1) = A j + blockLen j := fun j ↦ Finset.sum_range_succ _ j
    have hA_ge1 : ∀ j, 1 ≤ j → 1 ≤ A j := fun j hj ↦ by
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj; rw [hA_succ]
      exact le_add_of_le_right (hblock_ge1 j')
    have hL1 : 1 < L := hℓ₀.trans_le hL
    have hind : ∀ t : ℕ, t + 1 ≤ K →
        ∀ u : E3, ‖u‖ ≤ (1 + 1 / ((t + 1 : ℕ) : ℝ)) * (A (t + 1) : ℝ) →
        ENNReal.ofReal (c₀ * stepFactor ^ t / (A (t + 1) : ℝ) ^ 3) ≤
          iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal L))
            (A (t + 1) - 1) u := by
      intro t; induction t with
      | zero =>
        intro _ u hu; rw [show A 1 = blockLen 0 by simp [A]] at hu ⊢
        simp only [pow_zero, mul_one, Nat.zero_add, Nat.cast_one, div_one] at hu ⊢
        norm_num at hu; exact hblock hL1 (hblock_ge1 0) (hblock_le_L 0) u hu
      | succ t ih =>
        intro htK u hu; have hjt : t + 1 ≤ K := (by omega); have hj1 : 1 ≤ t + 1 := (by omega)
        have hA_sub : A (t + 1 + 1) - 1 = (A (t + 1) - 1) + (blockLen (t + 1) - 1) + 1 := by
          rw [hA_succ]; have := hA_ge1 (t + 1) hj1; have := hblock_ge1 (t + 1); omega
        rw [hA_sub, iterLConvolution_add_add_one
          (measurable_levyStepVectorDensity3D 2 (ENNReal.ofReal L))
          (A (t + 1) - 1) (blockLen (t + 1) - 1)]
        have hstep := cauchy_conv_block_step hj1 hjt (Nat.cast_pos.mpr (hA_ge1 (t + 1) hj1))
          (Nat.cast_pos.mpr (hblock_ge1 (t + 1)))
          (mul_nonneg hc₀_pos.le (pow_nonneg (by positivity) _)) hc₀_pos.le rfl (ih hjt)
          (fun y hy ↦ hblock hL1 (hblock_ge1 (t + 1)) (hblock_le_L (t + 1)) y hy)
          (by simpa [hA_succ, Nat.cast_add] using hu)
        rwa [← show (A (t + 1 + 1) : ℝ) = (A (t + 1) : ℝ) + (blockLen (t + 1) : ℝ) by
            rw [hA_succ]; push_cast; rfl, mul_assoc, ← pow_succ stepFactor t] at hstep
    have hK_step := hind (K - 1) (by omega) x <| by
      rw [show K - 1 + 1 = K by omega]; dsimp only [A]; rw [hsum_K]
      exact hx.trans (le_mul_of_one_le_left hm_pos.le (le_add_of_nonneg_right (by positivity)))
    rw [show K - 1 + 1 = K by omega] at hK_step; dsimp only [A] at hK_step; rw [hsum_K] at hK_step
    exact (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (min_le_right _ _)
      (pow_nonneg hm_pos.le 3))).trans hK_step

/-- **Measurable-subset probability lower bound.** -/
theorem cauchy_prob_subset_ge_of_norm_le {α ℓ₀ : ℝ} (hα : 0 < α) (hℓ₀ : 1 < ℓ₀) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
        {V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)} {L : ℝ}, ℓ₀ ≤ L → iIndepFun V P →
        (∀ k, HasLaw (V k)
          (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal L)) P) →
        ∀ {m : ℕ}, 1 ≤ m → (m : ℝ) ≤ α * L →
        ∀ {S : Set (EuclideanSpace ℝ (Fin 3))}, MeasurableSet S →
        S ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (m : ℝ) →
        ENNReal.ofReal (c / (m : ℝ) ^ 3) * volume S ≤
          P {ω | additivePath 0 (fun j ↦ V j ω) m ∈ S} := by
  obtain ⟨c, hc_pos, hpt⟩ := cauchy_iterLConvolution_ge_inv_cube hα hℓ₀
  refine ⟨c, hc_pos, fun {Ω} _ {P} {V} {L} hL hV_indep hV_law {m} hm1 hmL {S} hS_meas hS_sub ↦ ?_⟩
  rw [show {ω | additivePath 0 (fun j ↦ V j ω) m ∈ S} =
      (fun ω ↦ additivePath 0 (fun j ↦ V j ω) m) ⁻¹' S from rfl,
    hasLaw_measure_preimage (hasLaw_additivePath hV_indep hV_law hm1) hS_meas,
    withDensity_apply _ hS_meas, ← setLIntegral_const S (ENNReal.ofReal (c / (m : ℝ) ^ 3))]
  exact setLIntegral_mono' hS_meas fun x hx ↦
    hpt hL hm1 hmL x (mem_closedBall_zero_iff.mp (hS_sub hx))

end PointwiseLowerBound

/-! ### 5. Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for `CauchyWalkEstimates`: constructs an explicit i.i.d. 3D Cauchy walk
with `L = 4` verifying the far-excursion bound, exact unit-ball confinement probability `4 / 7`,
and exact 1-step density `1 / (7 * π)` on the unit sphere. -/
theorem exists_cauchyWalkEstimates_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (V : ℕ → Ω → EuclideanSpace ℝ (Fin 3)),
      IsProbabilityMeasure P ∧
      iIndepFun V P ∧
      (∀ s, HasLaw (V s)
        (levyStepVectorMeasure (EuclideanSpace ℝ (Fin 3)) 2 (ENNReal.ofReal 4)) P) ∧
      ENNReal.ofReal (1 - Real.exp (-(1 : ℝ) / 12)) ≤
        P {ω | ∃ s ≤ 1, (1 : ℝ) ≤ ‖additivePath 0 (fun j ↦ V j ω) s‖} ∧
      P {ω | ‖additivePath 0 (fun j ↦ V j ω) 1‖ ≤ 1} = ENNReal.ofReal (4 / 7) ∧
      ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 →
        iterLConvolution volume (levyStepVectorDensity3D 2 (ENNReal.ofReal 4)) 0 x =
          ENNReal.ofReal (1 / (7 * Real.pi)) := by
  let ν := levyStepVectorMeasure E3 2 (ENNReal.ofReal 4)
  have _ := isProbabilityMeasure_cauchyVec 4
  have _ := isProbabilityMeasure_levyStepLenMeasure (by norm_num : (1 : ℝ) < 2) (ENNReal.ofReal 4)
  let P : Measure (ℕ → E3) := Measure.infinitePi fun _ : ℕ ↦ ν
  let V : ℕ → (ℕ → E3) → E3 := fun s ω ↦ ω s; have hP : IsProbabilityMeasure P := inferInstance
  have hind : iIndepFun V P :=
    iIndepFun_infinitePi (X := fun _ (x : E3) ↦ x) fun _ ↦ measurable_id
  have hlaw : ∀ s, HasLaw (V s) ν P :=
    fun s ↦ ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
  refine ⟨ℕ → E3, inferInstance, P, V, hP, hind, hlaw, ?_, ?_, fun x hx ↦ ?_⟩
  · simpa using prob_cauchy_exists_norm_ge (by norm_num : (1 : ℝ) < 4) hind hlaw
      (m := 1) le_rfl (d := 1) le_rfl (by norm_num)
  · rw [show {ω : ℕ → E3 | ‖additivePath 0 (fun j ↦ V j ω) 1‖ ≤ 1} =
        V 0 ⁻¹' Metric.closedBall (0 : E3) 1 by
        ext ω; simp [additivePath_def, Metric.mem_closedBall, dist_zero_right],
      hasLaw_measure_preimage (hlaw 0) measurableSet_closedBall]
    dsimp only [ν]; rw [cauchyStepVec_closedBall_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← Measure.real, cauchyStepLenMeasure_Iic_of_le_one zero_le_one le_rfl,
      levyNormConst_two_ofReal_four, mul_one]
  · have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; norm_num at hx
    rw [iterLConvolution_zero, levyStepVectorDensity3D_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx0, hx,
      levyStepRawDensity_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬(1 : ℝ) ≤ 0),
      ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, mul_one, levyNormConst_two_ofReal_four]
    congr 1; ring

end Witnesses

end ProbabilityTheory

end
