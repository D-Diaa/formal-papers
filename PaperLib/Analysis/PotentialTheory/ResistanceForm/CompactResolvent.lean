module

public import PaperLib.Analysis.PotentialTheory.ResistanceForm.CompactForm
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.OpenPos

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Generation
import TauCeti.Analysis.Semigroups.Generation.HilleYosida.Limit
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Compact Kigami Resistance Resolvents and Feller Semigroups

Given a compact Kigami resistance metric space `(K, d)` with a finite full-support Borel measure
`μ`, this module establishes completeness of the finite-energy Hilbert space, constructs the
Riesz resolvent family on `C(K, ℝ)` via the `α`-energy inner product, verifies the resolvent
identity, positivity, conservativity, and dense range, and invokes the Hille–Yosida theorem to
construct a conservative positive `TauCeti.Semigroups.ContractionSemigroup C(K, ℝ)` whose Laplace
resolvent solves the resistance-form weak Euler–Lagrange equation and quadratic variational
minimization inequality, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open ProbabilityTheory PaperLib.ProbabilityTheory MeasureTheory Filter

namespace PaperLib.Analysis

open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### Completeness of the Finite-Energy Hilbert Space -/

private structure KigamiData (K : Type*) [MetricSpace K] [CompactSpace K] [Nonempty K]
    [MeasurableSpace K] [BorelSpace K] where
  w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0
  hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA)
  hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0
  hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
    0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b
  μ : Measure K
  hfin : IsFiniteMeasure μ
  hopen : μ.IsOpenPosMeasure

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_of_continuous {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    {f : K → ℝ} (hf : Continuous f) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable ‖(⟨f, hf⟩ : C(K, ℝ))‖
    (Filter.Eventually.of_forall fun x ↦ ContinuousMap.norm_coe_le_norm ⟨f, hf⟩ x)

private lemma measure_real_univ_pos {K : Type*} [TopologicalSpace K] [Nonempty K]
    [MeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    0 < μ.real Set.univ :=
  ENNReal.toReal_pos (isOpen_univ.measure_pos μ Set.univ_nonempty).ne' (measure_ne_top μ Set.univ)

private lemma eq_zero_of_integral_sq_eq_zero {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {μ : Measure K} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : C(K, ℝ)) (h : ∫ x, (f x) ^ 2 ∂μ = 0) : f = 0 := by
  ext x; by_contra hfx
  have hpos := (integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg (f y))
    (integrable_of_continuous (μ := μ) (f.continuous.pow 2))).mpr
    ((isOpen_ne_fun (f.continuous.pow 2) continuous_const).measure_pos μ ⟨x, pow_ne_zero 2 hfx⟩)
  linarith

section EnergyHilbert

variable {K : Type*} [MetricSpace K] [CompactSpace K] [Nonempty K]
  [MeasurableSpace K] [BorelSpace K]

private lemma sq_le_const_mul_energy_add_integral (D : KigamiData K) {α : ℝ} (hα : 0 < α)
    {u : C(K, ℝ)} (hu : traceSupEnergy D.w u < ⊤) (x : K) :
    (u x) ^ 2 ≤ max (2 / (D.μ.real Set.univ * α)) (2 * Metric.diam (Set.univ : Set K)) *
      ((traceSupEnergy D.w u).toReal + α * ∫ y, (u y) ^ 2 ∂D.μ) := by
  have := D.hfin; have := D.hopen
  set m := D.μ.real Set.univ; have hm : 0 < m := measure_real_univ_pos
  set diamK := Metric.diam (Set.univ : Set K)
  set E := (traceSupEnergy D.w u).toReal; have hE_nn : 0 ≤ E := ENNReal.toReal_nonneg
  have hI_nn : 0 ≤ ∫ y, (u y) ^ 2 ∂D.μ := integral_nonneg fun y ↦ sq_nonneg (u y)
  have hint_le := integral_mono
    (show Integrable (fun _ : K ↦ (u x) ^ 2) D.μ from integrable_of_continuous continuous_const)
    (show Integrable (fun y : K ↦ 2 * (u y) ^ 2 + 2 * diamK * E) D.μ from
      integrable_of_continuous ((continuous_const.mul (u.continuous.pow 2)).add continuous_const))
    fun y ↦ by
      have hdist : dist x y ≤ diamK :=
        Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
      have hhol := sq_sub_le_dist_mul_traceSupEnergy D.hw_eff hu x y
      nlinarith [sq_nonneg (u x - 2 * u y), mul_le_mul_of_nonneg_right hdist hE_nn]
  have hadd : ∫ y, (2 * (u y) ^ 2 + 2 * diamK * E) ∂D.μ =
      (∫ y, 2 * (u y) ^ 2 ∂D.μ) + ∫ _ : K, 2 * diamK * E ∂D.μ :=
    integral_add (integrable_of_continuous (continuous_const.mul (u.continuous.pow 2)))
      (integrable_of_continuous continuous_const)
  rw [hadd, integral_const_mul, integral_const, integral_const, smul_eq_mul, smul_eq_mul] at hint_le
  have hdiv : (u x) ^ 2 ≤ (2 / m) * (∫ y, (u y) ^ 2 ∂D.μ) + 2 * diamK * E := by
    have := (le_div_iff₀ hm).mpr (by linarith : (u x) ^ 2 * m ≤
      2 * (∫ y, (u y) ^ 2 ∂D.μ) + m * (2 * diamK * E))
    have heq : (2 * (∫ y, (u y) ^ 2 ∂D.μ) + m * (2 * diamK * E)) / m =
        (2 / m) * (∫ y, (u y) ^ 2 ∂D.μ) + 2 * diamK * E := by field_simp [ne_of_gt hm]
    linarith
  have h2m : 2 / m = (2 / (m * α)) * α := by field_simp [ne_of_gt hm, ne_of_gt hα]
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (2 / (m * α)) (2 * diamK))
      (mul_nonneg hα.le hI_nn),
    mul_le_mul_of_nonneg_right (le_max_right (2 / (m * α)) (2 * diamK)) hE_nn]

private structure EnergySpace (D : KigamiData K) (α : ℝ) (hα : 0 < α) where
  val : C(K, ℝ)
  energy_lt_top : traceSupEnergy D.w val < ⊤

private lemma EnergySpace.val_injective {D : KigamiData K} {α : ℝ} {hα : 0 < α} :
    Function.Injective (EnergySpace.val (D := D) (α := α) (hα := hα)) := by
  rintro ⟨u, _⟩ ⟨v, _⟩ h; cases h; rfl

private local instance instEnergySpaceAddCommGroup (D : KigamiData K) (α : ℝ) (hα : 0 < α) :
    AddCommGroup (EnergySpace D α hα) :=
  let _ : Zero (EnergySpace D α hα) := ⟨⟨0, by
    change traceSupEnergy D.w (fun _ ↦ 0) < ⊤
    rw [traceSupEnergy_const]; exact ENNReal.zero_lt_top⟩⟩
  let _ : Add (EnergySpace D α hα) := ⟨fun u v ↦ ⟨u.val + v.val,
    traceSupEnergy_add_lt_top D.hw_net D.hw_diag D.hw_eff u.energy_lt_top v.energy_lt_top⟩⟩
  let _ : Neg (EnergySpace D α hα) := ⟨fun u ↦ ⟨-u.val, by
    rw [show (⇑(-u.val) : K → ℝ) = (-1 : ℝ) • (⇑u.val : K → ℝ) from funext fun _ ↦ by simp]
    exact traceSupEnergy_smul_lt_top (-1) u.energy_lt_top⟩⟩
  let _ : Sub (EnergySpace D α hα) := ⟨fun u v ↦ ⟨u.val - v.val,
    traceSupEnergy_sub_lt_top D.hw_net D.hw_diag D.hw_eff u.energy_lt_top v.energy_lt_top⟩⟩
  let _ : SMul ℕ (EnergySpace D α hα) := ⟨fun n u ↦ ⟨n • u.val, by
    rw [show (⇑(n • u.val) : K → ℝ) = (n : ℝ) • (⇑u.val : K → ℝ) from funext fun _ ↦ by simp]
    exact traceSupEnergy_smul_lt_top n u.energy_lt_top⟩⟩
  let _ : SMul ℤ (EnergySpace D α hα) := ⟨fun n u ↦ ⟨n • u.val, by
    rw [show (⇑(n • u.val) : K → ℝ) = (n : ℝ) • (⇑u.val : K → ℝ) from funext fun _ ↦ by simp]
    exact traceSupEnergy_smul_lt_top n u.energy_lt_top⟩⟩
  EnergySpace.val_injective.addCommGroup EnergySpace.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private local instance instEnergySpaceModule (D : KigamiData K) (α : ℝ) (hα : 0 < α) :
    Module ℝ (EnergySpace D α hα) :=
  let _ : SMul ℝ (EnergySpace D α hα) := ⟨fun r u ↦ ⟨r • u.val,
    traceSupEnergy_smul_lt_top r u.energy_lt_top⟩⟩
  EnergySpace.val_injective.module ℝ
    { toFun := EnergySpace.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

private lemma EnergySpace.val_add {D : KigamiData K} {α : ℝ} {hα : 0 < α}
    (u v : EnergySpace D α hα) : (u + v).val = u.val + v.val := rfl

private lemma EnergySpace.val_sub {D : KigamiData K} {α : ℝ} {hα : 0 < α}
    (u v : EnergySpace D α hα) : (u - v).val = u.val - v.val := rfl

private lemma EnergySpace.val_smul {D : KigamiData K} {α : ℝ} {hα : 0 < α}
    (r : ℝ) (u : EnergySpace D α hα) : (r • u).val = r • u.val := rfl

@[instance_reducible]
private noncomputable def energyCore (D : KigamiData K) (α : ℝ) (hα : 0 < α) :
    InnerProductSpace.Core ℝ (EnergySpace D α hα) where
  inner u v := tracePolarizedEnergy D.w u.val v.val + α * ∫ x, u.val x * v.val x ∂D.μ
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]; rw [tracePolarizedEnergy_symm]
    congr 2; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  re_inner_nonneg u := by
    have := D.hfin; simp only [RCLike.re_to_real, tracePolarizedEnergy_self]
    exact add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hα.le (integral_nonneg fun _ ↦ mul_self_nonneg _))
  add_left u v w := by
    have := D.hfin
    change tracePolarizedEnergy D.w (⇑u.val + ⇑v.val) w.val +
        α * ∫ x, (u.val x + v.val x) * w.val x ∂D.μ = _
    have hint : ∫ x, (u.val x + v.val x) * w.val x ∂D.μ =
        (∫ x, u.val x * w.val x ∂D.μ) + ∫ x, v.val x * w.val x ∂D.μ := by
      rw [show (fun x ↦ (u.val x + v.val x) * w.val x) =
          fun x ↦ u.val x * w.val x + v.val x * w.val x from funext fun _ ↦ add_mul _ _ _]
      exact integral_add (integrable_of_continuous (u.val.continuous.mul w.val.continuous))
        (integrable_of_continuous (v.val.continuous.mul w.val.continuous))
    rw [tracePolarizedEnergy_add_left D.hw_net D.hw_diag D.hw_eff
      u.energy_lt_top v.energy_lt_top w.energy_lt_top, hint]; ring
  smul_left u v r := by
    have := D.hfin; simp only [RCLike.conj_to_real]
    change tracePolarizedEnergy D.w (r • (⇑u.val : K → ℝ)) v.val +
        α * ∫ x, (r * u.val x) * v.val x ∂D.μ = _
    rw [tracePolarizedEnergy_smul_left D.hw_net D.hw_diag D.hw_eff r
      u.energy_lt_top v.energy_lt_top,
      show (fun x ↦ (r * u.val x) * v.val x) = fun x ↦ r * (u.val x * v.val x)
        from funext fun _ ↦ mul_assoc _ _ _, integral_const_mul]; ring
  definite u hu := by
    have := D.hfin; have := D.hopen
    apply EnergySpace.val_injective; ext x
    have hsq := sq_le_const_mul_energy_add_integral D hα u.energy_lt_top x
    have hself : tracePolarizedEnergy D.w u.val u.val + α * ∫ y, u.val y * u.val y ∂D.μ = 0 := hu
    rw [tracePolarizedEnergy_self,
      show (fun y ↦ u.val y * u.val y) = fun y ↦ (u.val y) ^ 2
        from funext fun _ ↦ (sq _).symm] at hself
    rw [hself, mul_zero] at hsq
    have h0 : u.val x = 0 := by simpa using le_antisymm hsq (sq_nonneg (u.val x))
    exact h0

private noncomputable local instance instEnergySpaceNormedAddCommGroup
    (D : KigamiData K) (α : ℝ) (hα : 0 < α) : NormedAddCommGroup (EnergySpace D α hα) :=
  (energyCore D α hα).toNormedAddCommGroup

private noncomputable local instance instEnergySpaceInnerProductSpace
    (D : KigamiData K) (α : ℝ) (hα : 0 < α) : InnerProductSpace ℝ (EnergySpace D α hα) :=
  InnerProductSpace.ofCore (energyCore D α hα).toCore

private lemma energySpace_norm_sq (D : KigamiData K) {α : ℝ} (hα : 0 < α)
    (u : EnergySpace D α hα) :
    ‖u‖ ^ 2 = (traceSupEnergy D.w u.val).toReal + α * ∫ x, (u.val x) ^ 2 ∂D.μ := by
  rw [← real_inner_self_eq_norm_sq]
  change tracePolarizedEnergy D.w u.val u.val + α * ∫ x, u.val x * u.val x ∂D.μ = _
  rw [tracePolarizedEnergy_self]
  congr 2; exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sq _).symm)

private lemma norm_val_le_energyNorm (D : KigamiData K) {α : ℝ} (hα : 0 < α)
    (u : EnergySpace D α hα) :
    ‖u.val‖ ≤ Real.sqrt (max (2 / (D.μ.real Set.univ * α))
      (2 * Metric.diam (Set.univ : Set K))) * ‖u‖ := by
  set C := max (2 / (D.μ.real Set.univ * α)) (2 * Metric.diam (Set.univ : Set K))
  have hC : 0 ≤ C := le_trans (mul_nonneg (by norm_num) Metric.diam_nonneg) (le_max_right _ _)
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u))]; intro x
  have hsq := sq_le_const_mul_energy_add_integral D hα u.energy_lt_top x
  rw [← energySpace_norm_sq D hα u] at hsq
  have hmul : (Real.sqrt C * ‖u‖) ^ 2 = C * ‖u‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (u.val x), abs_nonneg (u.val x),
    mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg u)]

private local instance instEnergySpaceCompleteSpace (D : KigamiData K) (α : ℝ) (hα : 0 < α) :
    CompleteSpace (EnergySpace D α hα) := by
  have := D.hfin; have := D.hopen
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  set C := Real.sqrt (max (2 / (D.μ.real Set.univ * α)) (2 * Metric.diam (Set.univ : Set K)))
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hcauchy_C : CauchySeq (fun n ↦ (u n).val) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / (C + 1)) (div_pos hε (by linarith))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist := hN m hm n hn; rw [dist_eq_norm] at hdist ⊢
    exact (norm_val_le_energyNorm D hα (u m - u n)).trans_lt
      ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hdist (by linarith)).trans_eq (mul_div_cancel₀ _ (by linarith))))
  obtain ⟨f, hf_lim⟩ := cauchySeq_tendsto_of_complete hcauchy_C
  have hpt : ∀ x : K, Tendsto (fun n ↦ (u n).val x) atTop (𝓝 (f x)) := fun x ↦
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto f).comp hf_lim
  have htail : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      traceSupEnergy D.w (⇑(u n).val - ⇑f) ≤ ENNReal.ofReal ε := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun n hn ↦ by
      rw [traceSupEnergy_def]; refine iSup₂_le fun A hA ↦ ENNReal.ofReal_le_ofReal ?_
      have hcont : Tendsto (fun m ↦ networkEnergy (D.w A hA)
          (fun a : A ↦ (u n).val a.1 - (u m).val a.1)) atTop
          (𝓝 (networkEnergy (D.w A hA) (fun a : A ↦ (u n).val a.1 - f a.1))) := by
        simp_rw [networkEnergy_eq_half_sum_sq]
        exact Tendsto.const_mul _ (tendsto_sum_finset _ fun x _ ↦ tendsto_sum_finset _ fun y _ ↦
          Tendsto.const_mul _ (((tendsto_const_nhds.sub (hpt x.1)).sub
            (tendsto_const_nhds.sub (hpt y.1))).pow 2))
      refine le_of_tendsto hcont (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have hnorm_sq : ‖u n - u m‖ ^ 2 ≤ ε := by
        have hdist : ‖u n - u m‖ < Real.sqrt ε := by simpa [dist_eq_norm] using hN n hn m hm
        simpa [Real.sq_sqrt hε.le] using
          sq_le_sq' (by linarith [norm_nonneg (u n - u m), Real.sqrt_nonneg ε]) hdist.le
      have hsup : ENNReal.ofReal (networkEnergy (D.w A hA)
            (fun a : A ↦ (u n).val a.1 - (u m).val a.1)) ≤ traceSupEnergy D.w (u n - u m).val := by
        rw [traceSupEnergy_def]; exact le_iSup₂_of_le A hA le_rfl
      have hE_le : networkEnergy (D.w A hA) (fun a : A ↦ (u n).val a.1 - (u m).val a.1) ≤
          (traceSupEnergy D.w (u n - u m).val).toReal := by
        simpa [ENNReal.toReal_ofReal (networkEnergy_nonneg _ _)] using
          ENNReal.toReal_mono (u n - u m).energy_lt_top.ne hsup
      have hI_nn : 0 ≤ α * ∫ x, ((u n - u m).val x) ^ 2 ∂D.μ :=
        mul_nonneg hα.le (integral_nonneg fun _ ↦ sq_nonneg _)
      linarith [energySpace_norm_sq D hα (u n - u m)]⟩
  obtain ⟨N₀, hN₀⟩ := htail 1 zero_lt_one
  let ulim : EnergySpace D α hα := ⟨f, by
    rw [show (⇑f : K → ℝ) = ⇑(u N₀).val - (⇑(u N₀).val - ⇑f) from funext fun _ ↦ by simp]
    exact traceSupEnergy_sub_lt_top D.hw_net D.hw_diag D.hw_eff (u N₀).energy_lt_top
      (lt_of_le_of_lt (hN₀ N₀ le_rfl) ENNReal.ofReal_lt_top)⟩
  refine ⟨ulim, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := htail (ε ^ 2 / 2) (by positivity)
  set m := D.μ.real Set.univ; have hm : 0 < m := measure_real_univ_pos
  have hrad_pos : 0 < Real.sqrt (ε ^ 2 / (2 * α * m)) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hf_lim (Real.sqrt (ε ^ 2 / (2 * α * m))) hrad_pos
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
  have h1 : (traceSupEnergy D.w (u n - ulim).val).toReal ≤ ε ^ 2 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN₁ n (le_of_max_le_left hn))
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have h2_sq : ‖(u n).val - f‖ ^ 2 < ε ^ 2 / (2 * α * m) := by
    have h2_norm : ‖(u n).val - f‖ < Real.sqrt (ε ^ 2 / (2 * α * m)) := by
      simpa [dist_eq_norm] using hN₂ n (le_of_max_le_right hn)
    simpa [Real.sq_sqrt (by positivity : 0 ≤ ε ^ 2 / (2 * α * m))] using
      sq_lt_sq' (by linarith [norm_nonneg ((u n).val - f), hrad_pos]) h2_norm
  have hint_le : ∫ x, ((u n - ulim).val x) ^ 2 ∂D.μ ≤ m * ‖(u n).val - f‖ ^ 2 := by
    simpa [integral_const, smul_eq_mul, m] using integral_mono
      (show Integrable (fun x : K ↦ ((u n - ulim).val x) ^ 2) D.μ from
        integrable_of_continuous ((u n - ulim).val.continuous.pow 2))
      (show Integrable (fun _ : K ↦ ‖(u n).val - f‖ ^ 2) D.μ from
        integrable_of_continuous continuous_const) fun x ↦ by
          have hle := ContinuousMap.norm_coe_le_norm ((u n).val - f) x; rw [Real.norm_eq_abs] at hle
          change (((u n).val - f) x) ^ 2 ≤ ‖(u n).val - f‖ ^ 2
          nlinarith [sq_abs (((u n).val - f) x), abs_nonneg (((u n).val - f) x)]
  have h2 : α * ∫ x, ((u n - ulim).val x) ^ 2 ∂D.μ < ε ^ 2 / 2 := by
    have hmul := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2_sq hm) hα
    have heq : α * (m * (ε ^ 2 / (2 * α * m))) = ε ^ 2 / 2 := by
      field_simp [ne_of_gt hα, ne_of_gt hm]
    nlinarith [mul_le_mul_of_nonneg_left hint_le hα.le]
  have hnorm_sq : ‖u n - ulim‖ ^ 2 < ε ^ 2 := by
    rw [energySpace_norm_sq D hα (u n - ulim)]; linarith
  nlinarith [norm_nonneg (u n - ulim)]

/-! ### Riesz Resolvent, Hille–Yosida Generator, and Conservative Positive Semigroup -/

private noncomputable def rieszElement (D : KigamiData K) {α : ℝ} (hα : 0 < α) (g : C(K, ℝ)) :
    EnergySpace D α hα :=
  have := D.hfin; have := D.hopen
  let C := Real.sqrt (max (2 / (D.μ.real Set.univ * α)) (2 * Metric.diam (Set.univ : Set K)))
  (InnerProductSpace.toDual ℝ (EnergySpace D α hα)).symm (LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x, g x * v.val x ∂D.μ
      map_add' := fun u v ↦ by
        have hu : Integrable (fun x ↦ g x * u.val x) D.μ :=
          integrable_of_continuous (g.continuous.mul u.val.continuous)
        have hv : Integrable (fun x ↦ g x * v.val x) D.μ :=
          integrable_of_continuous (g.continuous.mul v.val.continuous)
        simpa [mul_add, EnergySpace.val_add] using integral_add hu hv
      map_smul' := fun r u ↦ by
        rw [show (fun x ↦ g x * (r • u).val x) = fun x ↦ r * (g x * u.val x)
            from funext fun x ↦ by simp [EnergySpace.val_smul]; ring]
        exact integral_const_mul r (fun x ↦ g x * u.val x) }
    (D.μ.real Set.univ * ‖g‖ * C) fun v ↦ by
      have h1 : ‖∫ x, g x * v.val x ∂D.μ‖ ≤ (‖g‖ * ‖v.val‖) * D.μ.real Set.univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul (ContinuousMap.norm_coe_le_norm g x)
            (ContinuousMap.norm_coe_le_norm v.val x) (norm_nonneg _) (norm_nonneg _))
      have hv : ‖v.val‖ ≤ C * ‖v‖ := norm_val_le_energyNorm D hα v
      have h1' : ‖∫ x, g x * v.val x ∂D.μ‖ ≤ D.μ.real Set.univ * (‖g‖ * ‖v.val‖) :=
        h1.trans_eq (mul_comm _ _)
      exact h1'.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (norm_nonneg g))
        measureReal_nonneg).trans_eq (by ring)))

private lemma rieszElement_pairing (D : KigamiData K) {α : ℝ} (hα : 0 < α) (g : C(K, ℝ))
    (v : EnergySpace D α hα) :
    tracePolarizedEnergy D.w (rieszElement D hα g).val v.val +
      α * ∫ x, (rieszElement D hα g).val x * v.val x ∂D.μ = ∫ x, g x * v.val x ∂D.μ := by
  change ⟪rieszElement D hα g, v⟫_ℝ = _; rw [rieszElement, InnerProductSpace.toDual_symm_apply]; rfl

private lemma rieszElement_unique (D : KigamiData K) {α : ℝ} (hα : 0 < α) {g : C(K, ℝ)}
    {u : EnergySpace D α hα}
    (hu : ∀ v : EnergySpace D α hα,
      tracePolarizedEnergy D.w u.val v.val + α * ∫ x, u.val x * v.val x ∂D.μ =
        ∫ x, g x * v.val x ∂D.μ) : u = rieszElement D hα g :=
  sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℝ)).mp (by
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((hu _).trans (rieszElement_pairing D hα g _).symm)))

private lemma rieszElement_variational (D : KigamiData K) {α : ℝ} (hα : 0 < α) (g : C(K, ℝ))
    (v : EnergySpace D α hα) :
    (traceSupEnergy D.w (rieszElement D hα g).val).toReal +
        α * ∫ x, ((rieszElement D hα g).val x) ^ 2 ∂D.μ -
        2 * ∫ x, g x * (rieszElement D hα g).val x ∂D.μ +
        α * ∫ x, (v.val x - (rieszElement D hα g).val x) ^ 2 ∂D.μ ≤
      (traceSupEnergy D.w v.val).toReal +
        α * ∫ x, (v.val x) ^ 2 ∂D.μ - 2 * ∫ x, g x * v.val x ∂D.μ := by
  have := D.hfin; set u := rieszElement D hα g; set d := v - u
  have hnorm : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, d⟫_ℝ + ‖d‖ ^ 2 := by
    rw [show v = u + d by simp [d], norm_add_sq_real]
  rw [energySpace_norm_sq D hα v, energySpace_norm_sq D hα u, energySpace_norm_sq D hα d] at hnorm
  have hpair : ⟪u, d⟫_ℝ = ∫ x, g x * d.val x ∂D.μ := rieszElement_pairing D hα g d
  have hg_sub : ∫ x, g x * d.val x ∂D.μ =
      (∫ x, g x * v.val x ∂D.μ) - ∫ x, g x * u.val x ∂D.μ := by
    simpa [mul_sub, d, EnergySpace.val_sub] using integral_sub
      (integrable_of_continuous (g.continuous.mul v.val.continuous))
      (integrable_of_continuous (g.continuous.mul u.val.continuous))
  have hd_sq : ∫ x, (d.val x) ^ 2 ∂D.μ = ∫ x, (v.val x - u.val x) ^ 2 ∂D.μ := rfl
  rw [hd_sq] at hnorm; linarith [ENNReal.toReal_nonneg (a := traceSupEnergy D.w d.val)]

private lemma rieszElement_nonneg (D : KigamiData K) {α : ℝ} (hα : 0 < α) {g : C(K, ℝ)}
    (hg : ∀ x, 0 ≤ g x) (x : K) : 0 ≤ (rieszElement D hα g).val x := by
  have := D.hfin; have := D.hopen; set u := rieszElement D hα g
  let v : EnergySpace D α hα :=
    ⟨⟨fun y ↦ max 0 (u.val y), continuous_const.max u.val.continuous⟩,
     lt_of_le_of_lt (traceSupEnergy_max_zero_le D.w u.val) u.energy_lt_top⟩
  have hvar := rieszElement_variational D hα g v
  have hE_le : (traceSupEnergy D.w v.val).toReal ≤ (traceSupEnergy D.w u.val).toReal :=
    ENNReal.toReal_mono u.energy_lt_top.ne (traceSupEnergy_max_zero_le D.w u.val)
  have hsq_le : ∫ y, (v.val y) ^ 2 ∂D.μ ≤ ∫ y, (u.val y) ^ 2 ∂D.μ :=
    integral_mono (integrable_of_continuous (v.val.continuous.pow 2))
      (integrable_of_continuous (u.val.continuous.pow 2)) fun y ↦ by
        change (max 0 (u.val y)) ^ 2 ≤ (u.val y) ^ 2
        by_cases hy : 0 ≤ u.val y
        · rw [max_eq_right hy]
        · rw [max_eq_left (le_of_not_ge hy), zero_pow (by norm_num)]; exact sq_nonneg _
  have hg_le : ∫ y, g y * u.val y ∂D.μ ≤ ∫ y, g y * v.val y ∂D.μ :=
    integral_mono (integrable_of_continuous (g.continuous.mul u.val.continuous))
      (integrable_of_continuous (g.continuous.mul v.val.continuous)) fun y ↦
        mul_le_mul_of_nonneg_left (le_max_right 0 (u.val y)) (hg y)
  have hdiff0 : ∫ y, ((v.val - u.val) y) ^ 2 ∂D.μ = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right (by
      change α * ∫ y, (v.val y - u.val y) ^ 2 ∂D.μ ≤ 0
      linarith [mul_le_mul_of_nonneg_left hsq_le hα.le]) hα)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hvu : v.val = u.val := sub_eq_zero.mp (eq_zero_of_integral_sq_eq_zero (v.val - u.val) hdiff0)
  exact (congrFun (congrArg DFunLike.coe hvu) x : max 0 (u.val x) = u.val x) ▸ le_max_left 0 _

private lemma rieszElement_one (D : KigamiData K) {α : ℝ} (hα : 0 < α) :
    (rieszElement D hα 1).val = α⁻¹ • (1 : C(K, ℝ)) := by
  have := D.hfin
  have hfn1 : (⇑(α⁻¹ • (1 : C(K, ℝ))) : K → ℝ) = fun _ ↦ α⁻¹ := funext fun _ ↦ by simp
  let u₀ : EnergySpace D α hα := ⟨α⁻¹ • (1 : C(K, ℝ)), by
    rw [hfn1, traceSupEnergy_const]; exact ENNReal.zero_lt_top⟩
  exact congrArg EnergySpace.val (rieszElement_unique D hα (u := u₀) fun v ↦ by
    rw [show tracePolarizedEnergy D.w u₀.val v.val = 0 by
        rw [show (⇑u₀.val : K → ℝ) = fun _ ↦ α⁻¹ from hfn1]
        exact tracePolarizedEnergy_const_left _ _ _,
      zero_add, show (fun x ↦ u₀.val x * v.val x) = fun x ↦ α⁻¹ * v.val x
        from funext fun _ ↦ by simp [u₀], integral_const_mul, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hα), one_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)).symm

private lemma rieszElement_add (D : KigamiData K) {α : ℝ} (hα : 0 < α) (g₁ g₂ : C(K, ℝ)) :
    rieszElement D hα (g₁ + g₂) = rieszElement D hα g₁ + rieszElement D hα g₂ := by
  have := D.hfin
  exact (rieszElement_unique D hα fun v ↦ by
    change ⟪rieszElement D hα g₁ + rieszElement D hα g₂, v⟫_ℝ = _; rw [inner_add_left]
    have hsum : ∫ x, (g₁ + g₂) x * v.val x ∂D.μ =
        (∫ x, g₁ x * v.val x ∂D.μ) + ∫ x, g₂ x * v.val x ∂D.μ := by
      simpa [add_mul] using integral_add
        (integrable_of_continuous (g₁.continuous.mul v.val.continuous))
        (integrable_of_continuous (g₂.continuous.mul v.val.continuous))
    exact (congrArg₂ (· + ·) (rieszElement_pairing D hα g₁ v)
      (rieszElement_pairing D hα g₂ v)).trans hsum.symm).symm

private lemma rieszElement_smul (D : KigamiData K) {α : ℝ} (hα : 0 < α) (r : ℝ) (g : C(K, ℝ)) :
    rieszElement D hα (r • g) = r • rieszElement D hα g := by
  have := D.hfin
  exact (rieszElement_unique D hα fun v ↦ by
    change ⟪r • rieszElement D hα g, v⟫_ℝ = _
    rw [real_inner_smul_left, show ⟪rieszElement D hα g, v⟫_ℝ = ∫ x, g x * v.val x ∂D.μ from
      rieszElement_pairing D hα g v, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_assoc])).symm

private noncomputable def rieszResolvent (D : KigamiData K) {α : ℝ} (hα : 0 < α) :
    C(K, ℝ) →L[ℝ] C(K, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (rieszElement D hα g).val
      map_add' := fun g₁ g₂ ↦ congrArg EnergySpace.val (rieszElement_add D hα g₁ g₂)
      map_smul' := fun r g ↦ congrArg EnergySpace.val (rieszElement_smul D hα r g) }
    α⁻¹ fun g ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (inv_nonneg.mpr hα.le) (norm_nonneg g))]; intro x
      have hhi := rieszElement_nonneg D hα (g := ‖g‖ • (1 : C(K, ℝ)) - g) (fun y ↦ by
        have := ContinuousMap.norm_coe_le_norm g y; rw [Real.norm_eq_abs] at this
        simpa [sub_nonneg] using (le_abs_self (g y)).trans this) x
      have hlo := rieszElement_nonneg D hα (g := ‖g‖ • (1 : C(K, ℝ)) + g) (fun y ↦ by
        have := ContinuousMap.norm_coe_le_norm g y; rw [Real.norm_eq_abs] at this
        change 0 ≤ ‖g‖ * 1 + g y; linarith [neg_abs_le (g y)]) x
      have hsub : (rieszElement D hα (‖g‖ • 1 - g)).val =
          (‖g‖ * α⁻¹) • (1 : C(K, ℝ)) - (rieszElement D hα g).val := by
        rw [sub_eq_add_neg, rieszElement_add, rieszElement_smul, show -g = (-1 : ℝ) • g by simp,
          rieszElement_smul, EnergySpace.val_add, EnergySpace.val_smul, EnergySpace.val_smul,
          rieszElement_one, smul_smul]; ext y; simp; ring
      have hadd : (rieszElement D hα (‖g‖ • 1 + g)).val =
          (‖g‖ * α⁻¹) • (1 : C(K, ℝ)) + (rieszElement D hα g).val := by
        rw [rieszElement_add, rieszElement_smul, EnergySpace.val_add, EnergySpace.val_smul,
          rieszElement_one, smul_smul]
      rw [hsub] at hhi; rw [hadd] at hlo
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_add, ContinuousMap.coe_smul,
        ContinuousMap.coe_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one] at hhi hlo
      change |(rieszElement D hα g).val x| ≤ α⁻¹ * ‖g‖; rw [abs_le]; constructor <;> linarith

private lemma rieszResolvent_norm_le (D : KigamiData K) {α : ℝ} (hα : 0 < α) :
    ‖rieszResolvent D hα‖ ≤ α⁻¹ := LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hα.le) _

private lemma rieszResolvent_identity (D : KigamiData K) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (g : C(K, ℝ)) :
    rieszResolvent D hα g - rieszResolvent D hβ g =
      (β - α) • rieszResolvent D hα (rieszResolvent D hβ g) := by
  let uβ : EnergySpace D α hα := ⟨(rieszElement D hβ g).val, (rieszElement D hβ g).energy_lt_top⟩
  have heq : uβ + (β - α) • rieszElement D hα (rieszResolvent D hβ g) = rieszElement D hα g :=
    rieszElement_unique D hα fun v ↦ by
      change ⟪uβ + (β - α) • rieszElement D hα (rieszResolvent D hβ g), v⟫_ℝ = _
      rw [inner_add_left, real_inner_smul_left,
        show ⟪rieszElement D hα (rieszResolvent D hβ g), v⟫_ℝ =
          ∫ x, (rieszElement D hβ g).val x * v.val x ∂D.μ from
          rieszElement_pairing D hα (rieszResolvent D hβ g) v]
      have h1 := rieszElement_pairing D hβ g ⟨v.val, v.energy_lt_top⟩
      change (tracePolarizedEnergy D.w (rieszElement D hβ g).val v.val +
        α * ∫ x, (rieszElement D hβ g).val x * v.val x ∂D.μ) +
        (β - α) * ∫ x, (rieszElement D hβ g).val x * v.val x ∂D.μ = ∫ x, g x * v.val x ∂D.μ
      linarith
  have hval := congrArg EnergySpace.val heq; rw [EnergySpace.val_add, EnergySpace.val_smul] at hval
  change rieszResolvent D hβ g + (β - α) • rieszResolvent D hα (rieszResolvent D hβ g) =
      rieszResolvent D hα g at hval
  rw [← hval, add_sub_cancel_left]

private lemma rieszResolvent_injective (D : KigamiData K) {α : ℝ} (hα : 0 < α) :
    Function.Injective (rieszResolvent D hα) := by
  have := D.hfin; have := D.hopen; rw [injective_iff_map_eq_zero]; intro g hg
  have hzero_fe : ∀ v : C(K, ℝ), traceSupEnergy D.w v < ⊤ → ∫ x, g x * v x ∂D.μ = 0 := fun v hv ↦ by
    have hp := rieszElement_pairing D hα g ⟨v, hv⟩
    rw [show (rieszElement D hα g).val = 0 from hg,
      show (⇑(0 : C(K, ℝ)) : K → ℝ) = fun _ ↦ 0 from rfl, tracePolarizedEnergy_const_left] at hp
    simpa using hp.symm
  refine eq_zero_of_integral_sq_eq_zero (μ := D.μ) g (eq_of_abs_sub_le_all fun ε hε ↦ ?_)
  have hm : 0 < D.μ.real Set.univ := measure_real_univ_pos
  set δ := ε / (D.μ.real Set.univ * (‖g‖ + 1))
  obtain ⟨v, hv_ball, hv_fe⟩ := (mem_closure_iff_nhds.mp
    (dense_finiteEnergy_continuousMap D.hw_net D.hw_diag D.hw_eff g))
    (Metric.ball g δ) (Metric.ball_mem_nhds g (by positivity))
  have hdist : ‖v - g‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hv_ball
  have hdiff : ∫ x, (g x) ^ 2 ∂D.μ = ∫ x, g x * (g x - v x) ∂D.μ := by
    have h1 : Integrable (fun x ↦ (g x) ^ 2) D.μ :=
      integrable_of_continuous (g.continuous.pow 2)
    have h2 : Integrable (fun x ↦ g x * v x) D.μ :=
      integrable_of_continuous (g.continuous.mul v.continuous)
    have hsub := integral_sub h1 h2
    rw [show (fun x ↦ g x * (g x - v x)) = fun x ↦ (g x) ^ 2 - g x * v x
        from funext fun _ ↦ by ring, hsub, hzero_fe v hv_fe, sub_zero]
  rw [sub_zero, hdiff, ← Real.norm_eq_abs]
  have hle : ‖∫ x, g x * (g x - v x) ∂D.μ‖ ≤ (‖g‖ * ‖v - g‖) * D.μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul, show g x - v x = -(v - g) x by simp, norm_neg]
      exact mul_le_mul (ContinuousMap.norm_coe_le_norm g x)
        (ContinuousMap.norm_coe_le_norm (v - g) x) (norm_nonneg _) (norm_nonneg _))
  have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdist (by positivity : 0 < ‖g‖ + 1)) hm
  have h2 : (‖g‖ + 1) * δ * D.μ.real Set.univ = ε := by
    dsimp only [δ]; field_simp [ne_of_gt hm, show ‖g‖ + 1 ≠ 0 by positivity]
  exact hle.trans (by nlinarith [mul_nonneg (norm_nonneg (v - g)) hm.le])

private lemma dense_range_rieszResolvent_one (D : KigamiData K) :
    Dense (LinearMap.range (rieszResolvent D zero_lt_one).toLinearMap : Set C(K, ℝ)) := by
  have := D.hfin; have := D.hopen
  let R1 : C(K, ℝ) →ₗ[ℝ] EnergySpace D 1 zero_lt_one :=
    { toFun := rieszElement D zero_lt_one, map_add' := rieszElement_add D zero_lt_one
      map_smul' := fun r g ↦ by simpa using rieszElement_smul D zero_lt_one r g }
  let Ksub : Submodule ℝ (EnergySpace D 1 zero_lt_one) := LinearMap.range R1
  have htop : Ksub.topologicalClosure = ⊤ :=
    (Submodule.orthogonal_eq_bot_iff (K := Ksub.topologicalClosure)).mp
      ((Submodule.eq_bot_iff _).mpr fun v hv ↦
        EnergySpace.val_injective (eq_zero_of_integral_sq_eq_zero v.val (by
        have h0 : ⟪R1 v.val, v⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal _ _).mp hv (R1 v.val) (Ksub.le_topologicalClosure ⟨v.val, rfl⟩)
        have hp := rieszElement_pairing D zero_lt_one v.val v
        change tracePolarizedEnergy D.w (rieszElement D zero_lt_one v.val).val v.val +
          1 * ∫ x, (rieszElement D zero_lt_one v.val).val x * v.val x ∂D.μ = 0 at h0
        rw [hp] at h0; simpa [sq] using h0)))
  intro f; rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨u0, hu0_fe, hu0_dist⟩ := Metric.mem_closure_iff.mp
    (dense_finiteEnergy_continuousMap D.hw_net D.hw_diag D.hw_eff f) (ε / 2) (half_pos hε)
  set C := Real.sqrt (max (2 / (D.μ.real Set.univ * 1)) (2 * Metric.diam (Set.univ : Set K)))
  let u0E : EnergySpace D 1 zero_lt_one := ⟨u0, hu0_fe⟩
  obtain ⟨_, ⟨g, rfl⟩, hw0_dist⟩ := Metric.mem_closure_iff.mp
    (show u0E ∈ Ksub.topologicalClosure by rw [htop]; trivial)
    ((ε / 2) / (C + 1)) (div_pos (half_pos hε) (by positivity))
  refine ⟨rieszResolvent D zero_lt_one g, ⟨g, rfl⟩,
    (dist_triangle f u0 (rieszResolvent D zero_lt_one g)).trans_lt (by
      have h1 : dist u0 (rieszResolvent D zero_lt_one g) < ε / 2 := by
        rw [dist_eq_norm] at hw0_dist ⊢
        have hnorm_le : ‖u0 - (R1 g).val‖ ≤ C * ‖u0E - R1 g‖ := by
          rw [show u0 - (R1 g).val = (u0E - R1 g).val from (EnergySpace.val_sub u0E (R1 g)).symm]
          exact norm_val_le_energyNorm D zero_lt_one (u0E - R1 g)
        exact hnorm_le.trans_lt ((mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt
          ((mul_lt_mul_of_pos_left hw0_dist (by positivity)).trans_eq
            (mul_div_cancel₀ _ (by positivity))))
      linarith)⟩

/-- Existence of a conservative positive Feller contraction semigroup on `C(K, ℝ)` for every
compact Kigami resistance metric space `(K, d)` with a finite full-support Borel measure `μ`,
whose Laplace resolvent solves the resistance-form weak Euler–Lagrange equation and quadratic
variational minimization inequality. -/
theorem exists_conservative_semigroup_of_kigamiTrace
    (w : ∀ A : Finset K, A.Nonempty → A → A → ℝ≥0)
    (hw_net : ∀ (A : Finset K) (hA : A.Nonempty), IsConductanceNetwork (w A hA))
    (hw_diag : ∀ (A : Finset K) (hA : A.Nonempty) (a : A), w A hA a a = 0)
    (hw_eff : ∀ (A : Finset K) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧ dist a.1 b.1 = effectiveResistance (w A hA) a b)
    (μ : Measure K) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ),
      (∀ (t : ℝ≥0) (g : C(K, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x) ∧
      (∀ t : ℝ≥0, S t 1 = 1) ∧
      ∀ (α : ℝ) (hα : 0 < α) (g : C(K, ℝ)),
        traceSupEnergy w (S.resolvent α hα g) < ⊤ ∧
        ∀ v : C(K, ℝ), traceSupEnergy w v < ⊤ →
          tracePolarizedEnergy w (S.resolvent α hα g) v +
              α * ∫ x, S.resolvent α hα g x * v x ∂μ = ∫ x, g x * v x ∂μ ∧
            (traceSupEnergy w (S.resolvent α hα g)).toReal +
                α * ∫ x, (S.resolvent α hα g x) ^ 2 ∂μ -
                2 * ∫ x, g x * S.resolvent α hα g x ∂μ +
                α * ∫ x, (v x - S.resolvent α hα g x) ^ 2 ∂μ ≤
              (traceSupEnergy w v).toReal +
                α * ∫ x, (v x) ^ 2 ∂μ - 2 * ∫ x, g x * v x ∂μ := by
  let D : KigamiData K := ⟨w, hw_net, hw_diag, hw_eff, μ, inferInstance, inferInstance⟩
  let G1 := rieszResolvent D zero_lt_one
  let e1 : C(K, ℝ) ≃ₗ[ℝ] LinearMap.range G1.toLinearMap :=
    LinearEquiv.ofInjective G1.toLinearMap (rieszResolvent_injective D zero_lt_one)
  let A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ) :=
    { domain := LinearMap.range G1.toLinearMap
      toFun := (LinearMap.range G1.toLinearMap).subtype - e1.symm.toLinearMap }
  have hA_graph : ∀ u v : C(K, ℝ), (u, v) ∈ A.graph ↔ G1 (u - v) = u := fun u v ↦ by
    rw [LinearPMap.mem_graph_iff]; constructor
    · rintro ⟨⟨x, g, rfl⟩, hx, hv⟩
      have hx' : G1 g = u := hx
      have he1 : e1.symm ⟨G1 g, g, rfl⟩ = g :=
        e1.injective (by rw [e1.apply_symm_apply]; rfl)
      have hv' : G1 g - g = v := by simpa [A, he1] using hv
      rw [← hx', ← hv', sub_sub_cancel]
    · intro hG; refine ⟨⟨u, u - v, hG⟩, rfl, ?_⟩
      have he1 : e1.symm ⟨u, u - v, hG⟩ = u - v :=
        e1.injective (by rw [e1.apply_symm_apply]; exact Subtype.ext hG.symm)
      change u - e1.symm ⟨u, u - v, hG⟩ = v; rw [he1, sub_sub_cancel]
  have hIsRes : ∀ (lam : ℝ) (hlam : 0 < lam),
      LinearPMap.IsResolventAt A lam (rieszResolvent D hlam) := fun lam hlam ↦ by
    rw [LinearPMap.isResolventAt_iff_forall_mem_graph]; refine ⟨fun y ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hA_graph, show rieszResolvent D hlam y - (lam • rieszResolvent D hlam y - y) =
          y + (1 - lam) • rieszResolvent D hlam y by ext x; simp; ring, map_add, map_smul]
      ext x
      have hx := congrFun (congrArg DFunLike.coe (rieszResolvent_identity D zero_lt_one hlam y)) x
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hx
      change (G1 y) x + (1 - lam) * (G1 (rieszResolvent D hlam y)) x = (rieszResolvent D hlam y) x
      linarith
    · rw [hA_graph] at hp; set g := p.1 - p.2; have hp1 : G1 g = p.1 := hp
      rw [show lam • p.1 - p.2 = g + (lam - 1) • G1 g by rw [hp1]; ext x; simp [g]; ring,
        map_add, map_smul, ← hp1]
      ext x
      have hx := congrFun (congrArg DFunLike.coe (rieszResolvent_identity D hlam zero_lt_one g)) x
      simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at hx
      change (rieszResolvent D hlam g) x + (lam - 1) * (rieszResolvent D hlam (G1 g)) x = (G1 g) x
      linarith
  have hres : ∀ lam : ℝ, 0 < lam → lam ∈ LinearPMap.resolventSet A :=
    fun lam hlam ↦ (hIsRes lam hlam).mem_resolventSet
  have hres_eq : ∀ (lam : ℝ) (hlam : 0 < lam), LinearPMap.resolvent A lam = rieszResolvent D hlam :=
    fun lam hlam ↦ LinearPMap.resolvent_eq_of_isResolventAt (hIsRes lam hlam)
  have hpow : ∀ n : ℕ, 1 ≤ n → ∀ lam : ℝ, 0 < lam →
      ‖LinearPMap.resolvent A lam ^ n‖ ≤ 1 / lam ^ n := fun n hn lam hlam ↦ by
    rw [hres_eq lam hlam]
    calc ‖rieszResolvent D hlam ^ n‖ ≤ ‖rieszResolvent D hlam‖ ^ n := norm_pow_le' _ (by omega)
      _ ≤ (lam⁻¹) ^ n := by gcongr; exact rieszResolvent_norm_le D hlam
      _ = 1 / lam ^ n := by rw [inv_pow, one_div]
  have hdense : Dense (A.domain : Set C(K, ℝ)) := dense_range_rieszResolvent_one D
  let S₀ := TauCeti.Semigroups.hilleYosidaLimitSemigroup (le_rfl : (1 : ℝ) ≤ 1) hres hpow hdense
  let S : TauCeti.Semigroups.ContractionSemigroup C(K, ℝ) :=
    { S₀ with
      contracting := fun t ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ by
        change ‖S₀ t g‖ ≤ 1 * ‖g‖; rw [TauCeti.Semigroups.hilleYosidaLimitSemigroup_apply]
        exact TauCeti.Semigroups.norm_yosidaLimit_le_of_norm_resolvent_pow_le
          (le_rfl : (1 : ℝ) ≤ 1) hres hpow hdense t.2 g }
  have hS_res : ∀ (α : ℝ) (hα : 0 < α), S.resolvent α hα = rieszResolvent D hα := fun α hα ↦ by
    rw [← S.generator_resolvent_eq hα,
      TauCeti.Semigroups.hilleYosidaLimitSemigroup_generator
        (le_rfl : (1 : ℝ) ≤ 1) hres hpow hdense, hres_eq α hα]
  have hpow_nonneg : ∀ (lam : ℝ) (hlam : 0 < lam) (n : ℕ) (g : C(K, ℝ)),
      (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ (rieszResolvent D hlam ^ n) g x := fun lam hlam n ↦ by
    induction n with
    | zero => intro g hg x; simpa using hg x
    | succ n ih =>
      intro g hg x; rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      exact rieszElement_nonneg D hlam (ih g hg) x
  have hpow_one : ∀ (lam : ℝ) (hlam : 0 < lam) (n : ℕ),
      (rieszResolvent D hlam ^ n) 1 = (lam⁻¹ ^ n) • (1 : C(K, ℝ)) := fun lam hlam n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, map_smul,
        show rieszResolvent D hlam 1 = lam⁻¹ • (1 : C(K, ℝ)) from rieszElement_one D hlam,
        smul_smul, pow_succ]
  have hexp_eval : ∀ (t : ℝ≥0) (lam : ℝ) (hlam : 0 < lam) (g : C(K, ℝ)) (x : K),
      HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * ((t : ℝ) * lam ^ 2) ^ n) *
          (rieszResolvent D hlam ^ n) g x)
        ((NormedSpace.exp (((t : ℝ) * lam ^ 2) • LinearPMap.resolvent A lam)) g x) :=
    fun t lam hlam g x ↦ by
      rw [hres_eq lam hlam]
      let Φ : (C(K, ℝ) →L[ℝ] C(K, ℝ)) →L[ℝ] ℝ :=
        (ContinuousMap.evalCLM ℝ x).comp (ContinuousLinearMap.apply ℝ C(K, ℝ) g)
      refine ((NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ)
        ((((t : ℝ) * lam ^ 2) • rieszResolvent D hlam) : C(K, ℝ) →L[ℝ] C(K, ℝ))).map Φ
        Φ.continuous).congr_fun fun n ↦ ?_
      change _ = Φ (NormedSpace.expSeries ℝ (C(K, ℝ) →L[ℝ] C(K, ℝ)) n
        (fun _ ↦ ((t : ℝ) * lam ^ 2) • rieszResolvent D hlam))
      rw [NormedSpace.expSeries_apply_eq]
      simp only [Φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousMap.evalCLM_apply, smul_pow, FunLike.coe_smul, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul]; ring
  have hexp_one_smul : ∀ (c : ℝ) (g : C(K, ℝ)),
      NormedSpace.exp (c • (1 : C(K, ℝ) →L[ℝ] C(K, ℝ))) g = Real.exp c • g := fun c g ↦ by
    have hhs1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹ * c ^ n) • g)
        (NormedSpace.exp (c • (1 : C(K, ℝ) →L[ℝ] C(K, ℝ))) g) :=
      ((NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (c • (1 : C(K, ℝ) →L[ℝ] C(K, ℝ)))).map
        (ContinuousLinearMap.apply ℝ C(K, ℝ) g)
        (ContinuousLinearMap.apply ℝ C(K, ℝ) g).continuous).congr_fun fun n ↦ by
        change _ = (NormedSpace.expSeries ℝ (C(K, ℝ) →L[ℝ] C(K, ℝ)) n
          (fun _ ↦ c • (1 : C(K, ℝ) →L[ℝ] C(K, ℝ)))) g
        rw [NormedSpace.expSeries_apply_eq, smul_pow, one_pow, smul_smul]; rfl
    exact hhs1.unique (((Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp c).smul_const
      g).congr_fun fun n ↦ by rw [div_eq_inv_mul])
  refine ⟨S, ?_, ?_, fun α hα g ↦ ?_⟩
  · intro t g hg x
    refine ge_of_tendsto (((ContinuousMap.evalCLM ℝ x).continuous.tendsto (S t g)).comp
      (TauCeti.Semigroups.tendsto_hilleYosidaLimitSemigroup
        (le_rfl : (1 : ℝ) ≤ 1) hres hpow hdense t g)) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    simp only [Function.comp_apply, ContinuousMap.evalCLM_apply]
    rw [TauCeti.Semigroups.exp_yosidaApproximation, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, hexp_one_smul]
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_nonneg _) ((hexp_eval t lam hlam g x).nonneg fun n ↦
      mul_nonneg (by positivity) (hpow_nonneg lam hlam n g hg x))
  · intro t
    have hev : ∀ᶠ lam : ℝ in atTop,
        NormedSpace.exp ((t : ℝ) • LinearPMap.yosidaApproximation A lam) (1 : C(K, ℝ)) = 1 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [TauCeti.Semigroups.exp_yosidaApproximation, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, hexp_one_smul]; ext x
      have hterm : ∀ n : ℕ, ((n.factorial : ℝ)⁻¹ * ((t : ℝ) * lam ^ 2) ^ n) *
          (rieszResolvent D hlam ^ n) 1 x = ((t : ℝ) * lam) ^ n / (n.factorial : ℝ) := fun n ↦ by
        rw [hpow_one lam hlam n]
        simp only [ContinuousMap.coe_smul, ContinuousMap.coe_one, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one, mul_pow, inv_pow, div_eq_inv_mul]; field_simp [ne_of_gt hlam]; ring
      have heval : (NormedSpace.exp (((t : ℝ) * lam ^ 2) • LinearPMap.resolvent A lam)) 1 x =
          Real.exp ((t : ℝ) * lam) := ((hexp_eval t lam hlam 1 x).congr_fun fun n ↦
        (hterm n).symm).unique (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp _)
      simp only [ContinuousMap.coe_smul, ContinuousMap.coe_one, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, heval, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    exact tendsto_nhds_unique (TauCeti.Semigroups.tendsto_hilleYosidaLimitSemigroup
      (le_rfl : (1 : ℝ) ≤ 1) hres hpow hdense t (1 : C(K, ℝ)))
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  · rw [hS_res α hα]
    exact ⟨(rieszElement D hα g).energy_lt_top, fun v hv ↦
      ⟨rieszElement_pairing D hα g ⟨v, hv⟩, rieszElement_variational D hα g ⟨v, hv⟩⟩⟩

end EnergyHilbert

/-! ### Non-Degenerate Two-Point Witness -/

/-- Two-point witness for `exists_conservative_semigroup_of_kigamiTrace` on `Fin 2`. -/
private theorem finTwo_kigamiTrace_semigroup_witness :
    let w : ∀ A : Finset (Fin 2), A.Nonempty → A → A → ℝ≥0 :=
      fun _ _ a b ↦ if a = b then 0 else 1
    ∃ S : TauCeti.Semigroups.ContractionSemigroup C(Fin 2, ℝ),
      (∀ (t : ℝ≥0) (g : C(Fin 2, ℝ)), (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ S t g x) ∧
      (∀ t : ℝ≥0, S t 1 = 1) ∧
      ∀ (α : ℝ) (hα : 0 < α) (g : C(Fin 2, ℝ)),
        traceSupEnergy w (S.resolvent α hα g) < ⊤ ∧
        ∀ v : C(Fin 2, ℝ), traceSupEnergy w v < ⊤ →
          tracePolarizedEnergy w (S.resolvent α hα g) v +
              α * ∫ x, S.resolvent α hα g x * v x ∂Measure.count =
            ∫ x, g x * v x ∂Measure.count := by
  intro w
  let _ : MetricSpace (Fin 2) :=
    MetricSpace.ofDistTopology (fun x y : Fin 2 ↦ if x = y then 0 else 1)
    (fun _ ↦ by simp) (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm])
    (fun x y z ↦ by
      by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      by_cases h : x = y; · exact h ▸ hx
      · simp [h] at hy⟩, fun _ ↦ isOpen_discrete s⟩)
    (fun {x y} h ↦ by by_contra hne; simp [hne] at h)
  have hw_net : ∀ (A : Finset (Fin 2)) (hA : A.Nonempty), IsConductanceNetwork (w A hA) :=
    fun _ _ ↦ isConductanceNetwork_iff.mpr fun a b ↦ by by_cases h : a = b <;> simp [w, h, eq_comm]
  have hw_diag : ∀ (A : Finset (Fin 2)) (hA : A.Nonempty) (a : A), w A hA a a = 0 :=
    fun _ _ _ ↦ by simp [w]
  have hw_eff : ∀ (A : Finset (Fin 2)) (hA : A.Nonempty) (a b : A), a ≠ b →
      0 < effectiveConductance (w A hA) {a} {b} ∧
        dist a.1 b.1 = effectiveResistance (w A hA) a b := fun A hA a b hab ↦ by
    have hEC1 : effectiveConductance (w A hA) {a} {b} = 1 := by
      have hu : ∀ f : A → ℝ, f ∈ voltageSet {a} {b} → networkEnergy (w A hA) f = 1 := fun f hf ↦ by
        rw [mem_voltageSet_iff] at hf
        have hpair : (Finset.univ : Finset A) = {a, b} := by
          ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          have hab' : a.1.val ≠ b.1.val := fun h ↦ hab (Subtype.ext (Fin.ext h))
          exact (by omega : z.1.val = a.1.val ∨ z.1.val = b.1.val).imp
            (fun h ↦ Subtype.ext (Fin.ext h)) (fun h ↦ Subtype.ext (Fin.ext h))
        rw [networkEnergy_eq_half_sum_sq, hpair, Finset.sum_pair hab]
        simp_rw [Finset.sum_pair hab]; simp [w, hab, hab.symm, hf.1 a rfl, hf.2 b rfl]; norm_num
      rw [effectiveConductance_def, show networkEnergy (w A hA) '' voltageSet {a} {b} = {1} from by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨f, hf, hfr⟩ ↦ hfr ▸ hu f hf, fun hr ↦ hr ▸ by
          obtain ⟨f, hf⟩ := voltageSet_nonempty (Set.disjoint_singleton.mpr hab)
          exact ⟨f, hf, hu f hf⟩⟩, csInf_singleton]
    refine ⟨by rw [hEC1]; norm_num, ?_⟩
    rw [effectiveResistance_def, hEC1, inv_one]
    change (if a.1 = b.1 then (0 : ℝ) else 1) = 1
    simp [show a.1 ≠ b.1 from fun h ↦ hab (Subtype.ext h)]
  have : BorelSpace (Fin 2) := ⟨le_antisymm
    (fun s _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (MeasurableSpace.generateFrom_le fun _ _ ↦ trivial)⟩
  have : (Measure.count : Measure (Fin 2)).IsOpenPosMeasure :=
    ⟨fun _ _ ⟨_, hx⟩ ↦ ne_of_gt (lt_of_lt_of_le (by simp)
      (measure_mono (Set.singleton_subset_iff.mpr hx)))⟩
  obtain ⟨S, hpos, hcons, hres⟩ :=
    exists_conservative_semigroup_of_kigamiTrace w hw_net hw_diag hw_eff Measure.count
  exact ⟨S, hpos, hcons, fun α hα g ↦ ⟨(hres α hα g).1, fun v hv ↦ ((hres α hα g).2 v hv).1⟩⟩

end PaperLib.Analysis

end
