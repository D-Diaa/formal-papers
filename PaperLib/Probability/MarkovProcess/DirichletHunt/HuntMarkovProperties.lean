/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagFiltration
public import PaperLib.Probability.MarkovProcess.DirichletHunt.CadlagRegularization
public import PaperLib.Probability.MarkovProcess.DirichletHunt.RationalTransition
public import PaperLib.Probability.MarkovProcess.FukushimaDirichlet
public import Mathlib.Probability.Kernel.Composition.Comp

import PaperLib.Probability.MarkovProcess.DirichletHunt.OnePointTopology
import PaperLib.Probability.MarkovProcess.DirichletHunt.RegularCoreNest
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Continuous-Time Transition Kernels and Markov Properties for Dirichlet Hunt Processes

Constructs the continuous-time Markov transition kernels `huntTransition` associated with a
rational transition semigroup `rts : RationalTransitionSemigroup ℰ` of a symmetric Dirichlet form
`ℰ`, identifies their Laplace transforms with `ℰ.resolvent`, and proves the strong Markov
property, simple Markov property, Chapman–Kolmogorov semigroup identity, and `m`-symmetry of
`huntTransition` under standard Lean axioms.
-/

public section
universe u
open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Topology CompactlySupported
open ProbabilityTheory ProbabilityTheory.SymmetricDirichletForm

namespace PaperLib.ProbabilityTheory.SymmetricDirichletForm

private lemma option_elim_infty {E : Type u} {α : Type*} (b : α) (f : E → α) :
    Option.elim (OnePoint.infty : OnePoint E) b f = b := rfl
private lemma option_elim_some {E : Type u} {α : Type*} (a : E) (b : α) (f : E → α) :
    Option.elim (OnePoint.some a) b f = f a := rfl
private lemma onePoint_some_inj {E : Type u} {a b : E}
    (h : OnePoint.some a = OnePoint.some b) : a = b := Option.some_injective E h
private def extZero {E : Type u} (f : E → ℝ≥0∞) (y : OnePoint E) : ℝ≥0∞ := Option.elim y 0 f
private lemma extZero_infty {E : Type u} (f : E → ℝ≥0∞) : extZero f OnePoint.infty = 0 := rfl
private lemma extZero_some {E : Type u} (f : E → ℝ≥0∞) (a : E) :
    extZero f (OnePoint.some a) = f a := rfl
private noncomputable abbrev dyadicW (α : ℝ) (N j : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ N * Real.exp (-(α * ((j : ℝ) / (2 : ℝ) ^ N)))
private abbrev qDyadic (N j : ℕ) (hj : 0 < j) : {q : ℚ // 0 < q} :=
  ⟨(j : ℚ) / 2 ^ N, div_pos (Nat.cast_pos.mpr hj) (by positivity)⟩
private noncomputable abbrev Lcc (α : ℝ) (ψ : ℝ≥0 → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) * ψ t.toNNReal
private noncomputable abbrev dyadicIoc (N j : ℕ) : Set ℝ :=
  Set.Ioc (((j - 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ((j : ℝ) / (2 : ℝ) ^ N)
private abbrev dyadicFin (N : ℕ) : Finset ℕ := Finset.Icc 1 (N * 2 ^ N)
private lemma pos_of_mem_dyadicFin {N j : ℕ} (hj : j ∈ dyadicFin N) : 0 < j :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hj).1
private lemma abs_integral_le_of_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (hμ : μ Set.univ ≤ 1) {f : α → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const M)
    (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hM x)).trans
    ((by rw [integral_const, smul_eq_mul, mul_comm]; rfl :
        ∫ _, M ∂μ = M * (μ Set.univ).toReal).trans_le
      ((mul_le_mul_of_nonneg_left (ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top hμ)
        hM0).trans_eq (mul_one M))))
private lemma abs_integral_prob_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M := by
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const M)
    (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs]; exact hM x)).trans_eq
    (by rw [integral_const, probReal_univ, one_smul]))
private lemma norm_laplace_le {α M : ℝ} (hα : 0 < α) {ψ : ℝ≥0 → ℝ} (hψ : ∀ t, |ψ t| ≤ M) :
    ‖Lcc α ψ‖ ≤ M * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) :=
  (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
    (Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hψ _) (Real.exp_pos _).le)).trans_eq
    (by rw [integral_mul_const, mul_comm]))
private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, his⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]; exact ⟨hfa.add hfs, by rw [integral_add hfa hfs, his]⟩
private lemma dyadicIoc_disjoint {N j₁ j₂ : ℕ} {t : ℝ}
    (h1 : t ∈ dyadicIoc N j₁) (h2 : t ∈ dyadicIoc N j₂) : j₁ = j₂ := by
  by_contra hne; have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [div_le_div_of_nonneg_right (show (j₁ : ℝ) ≤ ((j₂ - 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.le_sub_one_of_lt hlt) h2pos.le, h1.2, h2.1]
  · linarith [div_le_div_of_nonneg_right (show (j₂ : ℝ) ≤ ((j₁ - 1 : ℕ) : ℝ) by
      exact_mod_cast Nat.le_sub_one_of_lt hgt) h2pos.le, h2.2, h1.1]
private lemma dyadicIoc_sum_single {N j : ℕ} {t : ℝ} (c : ℕ → ℝ) (hj : j ∈ dyadicFin N)
    (htj : t ∈ dyadicIoc N j) :
    ∑ j' ∈ dyadicFin N, (dyadicIoc N j').indicator (fun _ ↦ c j') t = c j := by
  rw [Finset.sum_eq_single j (fun j' _ hne ↦ Set.indicator_of_notMem
      (fun htj' ↦ hne (dyadicIoc_disjoint htj' htj)) _) (fun hn ↦ absurd hj hn),
    Set.indicator_of_mem htj]
private lemma dyadicStep_integral_eq (N : ℕ) (c : ℕ → ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), (∑ j ∈ dyadicFin N, (dyadicIoc N j).indicator (fun _ ↦ c j) t) =
      ∑ j ∈ dyadicFin N, (2 : ℝ)⁻¹ ^ N * c j := by
  have hsub : ∀ j ∈ dyadicFin N, dyadicIoc N j ⊆ Set.Ioi (0 : ℝ) :=
    fun _ _ _ ht ↦ lt_of_le_of_lt (by positivity) ht.1
  rw [integral_finset_sum']
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (hsub j hj), setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Nat.sub_le j 1)) (by positivity))),
      Nat.cast_sub (Finset.mem_Icc.mp hj).1, Nat.cast_one, ← sub_div, sub_sub_cancel, one_div,
      inv_pow]
  · intro j hj; refine (integrable_indicator_iff measurableSet_Ioc).mpr ?_
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (hsub j hj)]
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
private lemma dyadicRiemannSum_exp_le {α : ℝ} (hα : 0 < α) (N : ℕ) :
    ∑ j ∈ dyadicFin N, dyadicW α N j ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) := by
  rw [← dyadicStep_integral_eq N (fun j ↦ Real.exp (-(α * ((j : ℝ) / (2 : ℝ) ^ N))))]
  refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
  dsimp only; by_cases hex : ∃ j ∈ dyadicFin N, t ∈ dyadicIoc N j
  · obtain ⟨j, hj, htj⟩ := hex
    rw [dyadicIoc_sum_single _ hj htj, neg_mul]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left htj.2 hα.le))
  · push Not at hex; rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _]
    exact (Real.exp_pos _).le
private lemma tendsto_dyadicRiemannSum_laplace_of_isRightContinuous
    {α M : ℝ} (hα : 0 < α) (hM0 : 0 ≤ M) {ψ : ℝ≥0 → ℝ}
    (hψ_rc : IsRightContinuous ψ) (hψ_bdd : ∀ t : ℝ≥0, |ψ t| ≤ M) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ dyadicFin N,
        dyadicW α N j * ψ (((j : ℝ) / (2 : ℝ) ^ N).toNNReal)) atTop (𝓝 (Lcc α ψ)) := by
  let c : ℕ → ℕ → ℝ := fun N j ↦
    Real.exp (-(α * ((j : ℝ) / (2 : ℝ) ^ N))) * ψ (((j : ℝ) / (2 : ℝ) ^ N).toNNReal)
  let g : ℕ → ℝ → ℝ := fun N t ↦ ∑ j ∈ dyadicFin N, (dyadicIoc N j).indicator (fun _ ↦ c N j) t
  have hint_eq : ∀ N, ∫ t in Set.Ioi (0 : ℝ), g N t =
      ∑ j ∈ dyadicFin N, dyadicW α N j * ψ (((j : ℝ) / (2 : ℝ) ^ N).toNNReal) := fun N ↦ by
    simpa only [dyadicW, c, mul_assoc] using dyadicStep_integral_eq N (c N)
  simp_rw [← hint_eq]
  refine tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-α * t) * M)
    (fun _ ↦ (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
    (fun N ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ ?_)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_)
  · by_cases hex : ∃ j ∈ dyadicFin N, t ∈ dyadicIoc N j
    · obtain ⟨j, hj, htj⟩ := hex
      rw [show g N t = c N j from dyadicIoc_sum_single (c N) hj htj,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_mul]
      exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left htj.2 hα.le)))
        (hψ_bdd _) (abs_nonneg _) (Real.exp_pos _).le
    · push Not at hex
      rw [show g N t = 0 from Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _,
        norm_zero]; exact mul_nonneg (Real.exp_pos _).le hM0
  · let u : ℕ → ℝ := fun N ↦ ((Nat.ceil (t * (2 : ℝ) ^ N) : ℕ) : ℝ) / (2 : ℝ) ^ N
    have hu_ge : ∀ N, t ≤ u N := fun N ↦ (le_div_iff₀ (by positivity)).mpr (Nat.le_ceil _)
    have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hu_tend : Tendsto u atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (by simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hpow)
      hu_ge fun N ↦ ((div_lt_iff₀ (by positivity)).mpr (by
        rw [add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]
        exact Nat.ceil_lt_add_one (by positivity))).le
    have hψ_tend : Tendsto (fun N ↦ ψ (u N).toNNReal) atTop (𝓝 (ψ t.toNNReal)) :=
      (continuousWithinAt_Ioi_iff_Ici.mp (hψ_rc t.toNNReal)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).comp hu_tend,
          Eventually.of_forall fun N ↦ Real.toNNReal_le_toNNReal (hu_ge N)⟩)
    refine (((Real.continuous_exp.tendsto _).comp
      (by simpa only [neg_mul] using (tendsto_const_nhds.mul hu_tend).neg)).mul hψ_tend).congr' ?_
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge t
    filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
    let j := Nat.ceil (t * (2 : ℝ) ^ N); have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hj_mem : j ∈ dyadicFin N := Finset.mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos ht h2pos)).ne', Nat.ceil_le.mpr
        (by push_cast; exact mul_le_mul_of_nonneg_right (hN₀.trans (Nat.cast_le.mpr hN)) h2pos.le)⟩
    have htj : t ∈ dyadicIoc N j := ⟨(div_lt_iff₀ h2pos).mpr (lt_of_not_ge fun hle ↦ not_le_of_gt
      (Nat.sub_lt (Nat.ceil_pos.mpr (mul_pos ht h2pos)) Nat.zero_lt_one) (Nat.ceil_le.mpr hle)),
      hu_ge N⟩
    exact (dyadicIoc_sum_single (c N) hj_mem htj).symm
private lemma measurable_laplace_of_isRightContinuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {α M : ℝ} (hα : 0 < α) (hM0 : 0 ≤ M) {G : Ω → ℝ≥0 → ℝ}
    (hG_meas : ∀ t : ℝ≥0, @Measurable Ω ℝ mΩ _ (fun ω ↦ G ω t))
    (hG_rc : ∀ ω, IsRightContinuous (G ω)) (hG_bd : ∀ ω t, |G ω t| ≤ M) :
    @Measurable Ω ℝ mΩ _ (fun ω ↦ Lcc α (G ω)) := by
  let _ : MeasurableSpace Ω := mΩ
  exact measurable_of_tendsto_metrizable (f := fun N ω ↦ ∑ j ∈ dyadicFin N,
      dyadicW α N j * G ω (((j : ℝ) / (2 : ℝ) ^ N).toNNReal))
    (fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul (hG_meas _))
    (tendsto_pi_nhds.mpr fun ω ↦
      tendsto_dyadicRiemannSum_laplace_of_isRightContinuous hα hM0 (hG_rc ω) (hG_bd ω))
private lemma measurable_uncurry_of_isRightContinuous
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {G : Ω → ℝ≥0 → ℝ}
    (hG_meas : ∀ t : ℝ≥0, @Measurable Ω ℝ mΩ _ (fun ω ↦ G ω t))
    (hG_rc : ∀ ω : Ω, IsRightContinuous (G ω)) :
    @Measurable (Ω × ℝ) ℝ (mΩ.prod inferInstance) _ (fun p ↦ G p.1 p.2.toNNReal) := by
  let _ : MeasurableSpace Ω := mΩ
  let step : ℕ → ℝ → ℕ := fun n t ↦ Nat.floor (max t 0 * (2 : ℝ) ^ n) + 1
  refine measurable_of_tendsto_metrizable (f := fun n (p : Ω × ℝ) ↦
    G p.1 (((step n p.2 : ℝ) / (2 : ℝ) ^ n).toNNReal)) (fun n ↦
    (measurable_from_prod_countable_left fun k ↦ hG_meas (((k : ℝ) / (2 : ℝ) ^ n).toNNReal)
      : Measurable (fun q : Ω × ℕ ↦ G q.1 (((q.2 : ℝ) / (2 : ℝ) ^ n).toNNReal))).comp
      (measurable_fst.prodMk (((Nat.measurable_floor.comp
        ((measurable_id.max measurable_const).mul_const _)).add measurable_const).comp
          measurable_snd))) (tendsto_pi_nhds.mpr fun p ↦ ?_)
  have hmax_eq : (max p.2 0).toNNReal = p.2.toNNReal := by ext; simp [Real.coe_toNNReal']
  have hgt : ∀ n, max p.2 0 < (step n p.2 : ℝ) / (2 : ℝ) ^ n := fun n ↦
    (lt_div_iff₀ (by positivity)).mpr (by push_cast [step]; exact Nat.lt_floor_add_one _)
  have hpow : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hreal := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := max p.2 0)).add hpow)
    (fun n ↦ (hgt n).le) fun n ↦ (div_le_iff₀ (by positivity)).mpr (by
      rw [add_mul, inv_pow, inv_mul_cancel₀ (by positivity)]; push_cast [step]
      linarith [Nat.floor_le (by positivity : 0 ≤ max p.2 0 * (2 : ℝ) ^ n)])
  refine (hG_rc p.1 p.2.toNNReal).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hmax_eq ▸ (continuous_real_toNNReal.tendsto (max p.2 0)).comp hreal,
      Eventually.of_forall fun n ↦ by
        change p.2.toNNReal < ((step n p.2 : ℝ) / (2 : ℝ) ^ n).toNNReal; rw [← hmax_eq]
        exact (Real.toNNReal_lt_toNNReal_iff (lt_of_le_of_lt (le_max_right _ _) (hgt n))).mpr
          (hgt n)⟩)
private lemma measurable_of_isRightContinuous {ψ : ℝ≥0 → ℝ} (hψ : IsRightContinuous ψ) :
    Measurable (fun t : ℝ ↦ ψ t.toNNReal) :=
  (measurable_uncurry_of_isRightContinuous (Ω := Unit) (mΩ := ⊤) (G := fun _ t ↦ ψ t)
    (fun _ ↦ measurable_const) (fun _ ↦ hψ)).comp
    ((measurable_const (a := ())).prodMk measurable_id)
private lemma tendsto_laplace_of_dominated {α M : ℝ} (hα : 0 < α) {ψn : ℕ → ℝ≥0 → ℝ} {ψ : ℝ≥0 → ℝ}
    (hrc : ∀ n, IsRightContinuous (ψn n)) (hbd : ∀ n t, |ψn n t| ≤ M)
    (htend : ∀ t : ℝ≥0, Tendsto (fun n ↦ ψn n t) atTop (𝓝 (ψ t))) :
    Tendsto (fun n ↦ Lcc α (ψn n)) atTop (𝓝 (Lcc α ψ)) :=
  tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-α * t) * M)
    (fun n ↦ (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
      (measurable_of_isRightContinuous (hrc n))).aestronglyMeasurable)
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
    (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hbd n _) (Real.exp_pos _).le)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
      tendsto_const_nhds.mul (htend t.toNNReal))
private lemma isRightContinuous_integral_of_dominated {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {M : ℝ} {G : Ω → ℝ≥0 → ℝ}
    (hGm : ∀ s, Measurable (fun ω ↦ G ω s)) (hGbd : ∀ ω s, |G ω s| ≤ M)
    (hGrc : ∀ ω, IsRightContinuous (G ω)) : IsRightContinuous (fun s ↦ ∫ ω, G ω s ∂μ) := fun s₀ ↦ by
  rw [ContinuousWithinAt, tendsto_iff_seq_tendsto]; intro u hu
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ M)
    (fun n ↦ (hGm (u n)).aestronglyMeasurable) (integrable_const M)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hGbd _ _)
    (Eventually.of_forall fun ω ↦ ((hGrc ω s₀).tendsto).comp hu)
private lemma integrable_exp_mul_of_isRightContinuous {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {α M : ℝ} (hα : 0 < α) {G : Ω → ℝ≥0 → ℝ}
    (hGm : ∀ s, Measurable (fun ω ↦ G ω s)) (hGrc : ∀ ω, IsRightContinuous (G ω))
    (hGbd : ∀ ω s, |G ω s| ≤ M) :
    Integrable (Function.uncurry fun ω (s : ℝ) ↦ Real.exp (-α * s) * G ω s.toNNReal)
      (μ.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
  ((integrable_const M).mul_prod (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0)).mono'
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      measurable_snd).mul (measurable_uncurry_of_isRightContinuous hGm hGrc)).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ by
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hGbd p.1 _) (Real.exp_pos _).le)
private lemma exists_rat_seq_gt {a : ℝ} (ha : 0 ≤ a) :
    ∃ qSeq : ℕ → {q : ℚ // 0 < q},
      (∀ n, a < ((qSeq n).1 : ℝ)) ∧ Tendsto (fun n ↦ ((qSeq n).1 : ℝ)) atTop (𝓝 a) := by
  have hex : ∀ n : ℕ, ∃ q : {q : ℚ // 0 < q},
      a < (q.1 : ℝ) ∧ (q.1 : ℝ) < a + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
      (lt_add_of_pos_right a (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨⟨r, by exact_mod_cast lt_of_le_of_lt ha hr1⟩, hr1, hr2⟩
  choose qSeq hgt hlt using hex
  exact ⟨qSeq, hgt, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    (fun n ↦ (hgt n).le) (fun n ↦ (hlt n).le)⟩
private lemma dyadic_toNNReal_eq (N j : ℕ) (q : {q : ℚ // 0 < q}) (hq : q.1 = (j : ℚ) / 2 ^ N) :
    ((j : ℝ) / (2 : ℝ) ^ N).toNNReal = (⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩ : ℝ≥0) := by
  ext; change (((j : ℝ) / (2 : ℝ) ^ N).toNNReal : ℝ) = (q.1 : ℝ)
  rw [Real.coe_toNNReal _ (by positivity), hq]; push_cast; rfl
private lemma restrict_dirac_of_mem {α : Type*} [MeasurableSpace α] (c : α) {S : Set α}
    (hS : MeasurableSet S) (hc : c ∈ S) : (Measure.dirac c).restrict S = Measure.dirac c :=
  Measure.ext fun A hA ↦ by
    rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS), Measure.dirac_apply' _ hA]
    by_cases hA' : c ∈ A <;> simp [hc, hA']
private lemma restrict_dirac_of_notMem {α : Type*} [MeasurableSpace α] (c : α) {S : Set α}
    (hS : MeasurableSet S) (hc : c ∉ S) : (Measure.dirac c).restrict S = 0 :=
  Measure.ext fun A hA ↦ by
    rw [Measure.restrict_apply hA, Measure.dirac_apply' _ (hA.inter hS), FunLike.coe_zero,
      Pi.zero_apply]
    exact Set.indicator_of_notMem (fun (h : c ∈ A ∩ S) ↦ hc h.2) _
private lemma indicator_iUnion_tsum {α : Type*} {S : ℕ → Set α}
    (hdisj : Pairwise (Function.onFun Disjoint S)) (x : α) :
    (⋃ i, S i).indicator (1 : α → ℝ≥0∞) x = ∑' i, (S i).indicator 1 x := by
  by_cases hx : x ∈ ⋃ i, S i
  · obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp hx
    rw [Set.indicator_of_mem hx, tsum_eq_single i₀ fun i hne ↦ Set.indicator_of_notMem
      (fun hi ↦ (hdisj hne).le_bot ⟨hi, hi₀⟩) _, Set.indicator_of_mem hi₀]
  · rw [Set.indicator_of_notMem hx]
    exact ((tsum_congr fun i ↦ Set.indicator_of_notMem
      (fun hi ↦ hx (mem_iUnion.mpr ⟨i, hi⟩)) _).trans tsum_zero).symm
private lemma measurable_ind_one {E : Type u} [MeasurableSpace E] {S : Set E}
    (hS : MeasurableSet S) : Measurable (S.indicator (1 : E → ℝ≥0∞)) :=
  measurable_const.indicator hS

section TopHelpers
variable {E : Type u} [TopologicalSpace E]

private lemma exists_bound_cc (f : C_c(E, ℝ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : OnePoint E, |Option.elim y 0 (f : E → ℝ)| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (onePointExtendCc f).continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun y ↦ by
    rw [← onePointExtendCc_eq_option_elim]; exact (hM y (mem_univ y)).trans (le_max_left _ _)⟩
private lemma measurable_option_elim_cc (f : C_c(E, ℝ)) :
    @Measurable (OnePoint E) ℝ (borel (OnePoint E)) _ (fun y ↦ Option.elim y 0 (f : E → ℝ)) := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  rw [show (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) = onePointExtendCc f from
    funext fun y ↦ (onePointExtendCc_eq_option_elim f y).symm]
  exact (onePointExtendCc f).continuous.measurable
private lemma integrable_option_elim_cc {μ : @Measure (OnePoint E) (borel (OnePoint E))}
    [@IsFiniteMeasure (OnePoint E) (borel (OnePoint E)) μ] (f : C_c(E, ℝ)) :
    Integrable (fun y : OnePoint E ↦ Option.elim y 0 (f : E → ℝ)) μ := by
  let _ := borel (OnePoint E); obtain ⟨M, _, hM⟩ := exists_bound_cc f
  exact Integrable.of_bound (measurable_option_elim_cc f).aestronglyMeasurable M
    (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hM y)
private lemma measurable_integral_kernel_cc
    {κ : @Kernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E))}
    [@IsSFiniteKernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E)) κ]
    (f : C_c(E, ℝ)) :
    @Measurable (OnePoint E) ℝ (borel (OnePoint E)) _
      (fun y ↦ ∫ z, Option.elim z 0 (f : E → ℝ) ∂(κ y)) := by
  let _ := borel (OnePoint E)
  exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ)
    (f := fun (_ : OnePoint E) (z : OnePoint E) ↦ Option.elim z 0 (f : E → ℝ))
    ((measurable_option_elim_cc f).comp measurable_snd).stronglyMeasurable).measurable
private lemma isRightContinuous_cadlagEval_add_cc (γ : CadlagAbsorbedPath E) (s : ℝ≥0)
    (f : C_c(E, ℝ)) :
    IsRightContinuous (fun t : ℝ≥0 ↦ Option.elim (cadlagEval (s + t) γ) 0 (f : E → ℝ)) := by
  intro t₀; change Tendsto _ _ _
  have hadd : Tendsto (fun t : ℝ≥0 ↦ s + t) (𝓝[Set.Ioi t₀] t₀) (𝓝[Set.Ioi (s + t₀)] (s + t₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_const.add continuous_id).continuousWithinAt,
      eventually_nhdsWithin_of_forall fun _ ht ↦ add_lt_add_right ht s⟩
  simpa only [Function.comp_def, onePointExtendCc_eq_option_elim] using
    ((onePointExtendCc f).continuous.tendsto _).comp
      (((isCadlag_cadlagEval γ).isRightContinuous (s + t₀)).tendsto.comp hadd)
private lemma inter_lt_nat_eq_biUnion_dyadic {τ : CadlagAbsorbedPath E → WithTop ℝ≥0}
    (B : Set (CadlagAbsorbedPath E)) (T n : ℕ) :
    B ∩ {γ | τ γ < ((T : ℝ≥0) : WithTop ℝ≥0)} =
      ⋃ k ∈ Finset.range (T * 2 ^ n), (B ∩ {γ | dyadicStopApprox n τ γ =
        ((((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0)}) := by
  ext γ; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_range,
    dyadicStopApprox_eq_iff]
  refine ⟨fun ⟨hγB, hlt⟩ ↦ ?_, fun ⟨k, hk, hγB, _, hlt⟩ ↦ ⟨hγB, hlt.trans_le (WithTop.coe_le_coe.mpr
    ((div_le_iff₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)).mpr
      (by exact_mod_cast Nat.succ_le_of_lt hk)))⟩⟩
  cases hτγ : τ γ with
  | top => rw [hτγ] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe s =>
    rw [hτγ, WithTop.coe_lt_coe] at hlt; have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    refine ⟨Nat.floor ((s : ℝ) * (2 : ℝ) ^ n), ?_, hγB, WithTop.coe_le_coe.mpr (by
      exact_mod_cast (div_le_iff₀ h2pos).mpr (Nat.floor_le (mul_nonneg s.2 (by positivity)))),
      WithTop.coe_lt_coe.mpr (by
        have hlt1 : (s : ℝ) < ((Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by
          rw [lt_div_iff₀ h2pos, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
        exact_mod_cast hlt1)⟩
    exact_mod_cast (show (Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) : ℝ) < ((T * 2 ^ n : ℕ) : ℝ) by
      push_cast; exact (Nat.floor_le (by positivity)).trans_lt
        (mul_lt_mul_of_pos_right (by exact_mod_cast hlt) h2pos))
private lemma measurableSet_inter_lt_nat {τ : CadlagAbsorbedPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (cadlagRightContFilt E) τ) {B : Set (CadlagAbsorbedPath E)}
    (hB : MeasurableSet[hτ.measurableSpace] B) (T : ℕ) :
    MeasurableSet[cadlagMeasurableSpace E] (B ∩ {γ | τ γ < ((T : ℝ≥0) : WithTop ℝ≥0)}) :=
  inter_lt_nat_eq_biUnion_dyadic B T 0 ▸ Finset.measurableSet_biUnion _ fun k _ ↦
    (cadlagNatFilt E).le _ _ (measurableSet_inter_dyadicStopApprox_eq hτ hB 0 k)
private lemma inter_lt_top_eq_iUnion {τ : CadlagAbsorbedPath E → WithTop ℝ≥0}
    (B : Set (CadlagAbsorbedPath E)) :
    B ∩ {γ | τ γ < ⊤} = ⋃ T : ℕ, (B ∩ {γ | τ γ < ((T : ℝ≥0) : WithTop ℝ≥0)}) := by
  ext γ; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion]
  refine ⟨fun ⟨hγB, hlt⟩ ↦ ?_, fun ⟨_, hγB, hlt⟩ ↦ ⟨hγB, hlt.trans (WithTop.coe_lt_top _)⟩⟩
  cases hτγ : τ γ with
  | top => rw [hτγ] at hlt; exact absurd hlt (not_lt_of_ge le_top)
  | coe s => obtain ⟨T, hT⟩ := exists_nat_gt (s : ℝ)
             exact ⟨T, hγB, WithTop.coe_lt_coe.mpr (by exact_mod_cast hT)⟩
private lemma measurable_option_elim [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {β : Type*} [MeasurableSpace β] (b : β) {g : E → β} (hg : Measurable g) :
    @Measurable (OnePoint E) β (borel (OnePoint E)) _ (fun y ↦ Option.elim y b g) := by
  classical
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  intro S hS
  rw [show (fun y : OnePoint E ↦ Option.elim y b g) ⁻¹' S =
      (OnePoint.some '' (g ⁻¹' S)) ∪ (if b ∈ S then {OnePoint.infty} else ∅) from by
    ext y; cases y with
    | infty =>
      simp only [mem_preimage, mem_union, mem_image, OnePoint.coe_ne_infty, and_false, exists_false,
        false_or, option_elim_infty]; by_cases hb : b ∈ S <;> simp [hb]
    | coe a =>
      simp only [mem_preimage, mem_union, mem_image, option_elim_some]
      refine ⟨fun ha ↦ Or.inl ⟨a, ha, rfl⟩, fun h ↦ h.elim (fun ⟨_, hc, hca⟩ ↦
        onePoint_some_inj hca ▸ hc) fun hinf ↦ by
          by_cases hb : b ∈ S <;> simp [hb, OnePoint.coe_ne_infty] at hinf⟩]
  refine ((measurableSet_onePoint_some_image_iff (E := E)).mpr (hg hS)).union ?_
  by_cases hb : b ∈ S <;> simp [hb, isClosed_singleton.measurableSet]
private lemma measurable_extZero [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    @Measurable (OnePoint E) ℝ≥0∞ (borel (OnePoint E)) _ (extZero g) :=
  measurable_option_elim (0 : ℝ≥0∞) hg
private lemma lintegral_extZero_iSup [T2Space E] [MeasurableSpace E] [BorelSpace E]
    {μ : @Measure (OnePoint E) (borel (OnePoint E))} {g : ℕ → E → ℝ≥0∞} {f : E → ℝ≥0∞}
    (hg_m : ∀ n, Measurable (g n)) (hg_mono : ∀ ⦃i j⦄, i ≤ j → ∀ a, g i a ≤ g j a)
    (hsup : ∀ a, f a = ⨆ n, g n a) :
    ∫⁻ y : OnePoint E, extZero f y ∂μ = ⨆ n, ∫⁻ y : OnePoint E, extZero (g n) y ∂μ := by
  let _ := borel (OnePoint E)
  rw [← lintegral_iSup (fun n ↦ measurable_extZero (hg_m n)) (fun _ _ hij y ↦ by
    cases y with | infty => rfl | coe a => exact hg_mono hij a)]
  exact lintegral_congr fun y ↦ by
    cases y with | infty => simp [extZero_infty] | coe a => simp [extZero_some, hsup a]
private lemma exists_monotone_cc_of_isOpen [LocallyCompactSpace E] [T2Space E]
    [SecondCountableTopology E] {W : Set E} (hW : IsOpen W) :
    ∃ φ : ℕ → C_c(E, ℝ), Monotone φ ∧
      (∀ n x, 0 ≤ φ n x ∧ φ n x ≤ W.indicator (fun _ ↦ (1 : ℝ)) x) ∧
      ∀ x : E, Tendsto (fun n ↦ φ n x) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  obtain ⟨φ, _, hmo, hbd, ht⟩ := exists_monotone_tendsto_indicator_open (E := E) (S := Set.univ)
    (fun g _ _ ↦ ⟨g, mem_univ _, fun _ ↦ by simpa only [sub_self, abs_zero]⟩)
    (fun _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (mem_univ _) hW
  exact ⟨φ, hmo, hbd, ht⟩
end TopHelpers

variable {E : Type u} [TopologicalSpace E] [LocallyCompactSpace E] [T2Space E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [IsFiniteMeasureOnCompacts m] {ℰ : SymmetricDirichletForm m}

/-! ### Section 1: Continuous-Time Transition Kernels and Laplace Identification -/

/-- The continuous-time Markov transition kernel `huntTransition rts t` on
`(OnePoint E, borel (OnePoint E))`, given by the marginal law of `cadlagEval t` under
`huntProb rts x`. -/
noncomputable def huntTransition (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0) :
    @Kernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E)) :=
  let _ := borel (OnePoint E); let _ := cadlagMeasurableSpace E
  Kernel.mk (fun x ↦ (huntProb rts x).map (cadlagEval t)) <|
    Measure.measurable_of_measurable_coe _ fun A hA ↦ by
      rw [show (fun x ↦ (huntProb rts x).map (cadlagEval t) A) =
        fun x ↦ huntProb rts x (cadlagEval t ⁻¹' A) from
        funext fun x ↦ Measure.map_apply (cadlagEval_measurable t) hA]
      exact measurable_huntProb_apply rts (cadlagEval_measurable t hA)

/-- Pointwise evaluation of `huntTransition rts t` as the pushforward of `huntProb rts x`. -/
theorem huntTransition_apply (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0) (x : OnePoint E) :
    huntTransition rts t x =
      @Measure.map (CadlagAbsorbedPath E) (OnePoint E) (cadlagMeasurableSpace E)
        (borel (OnePoint E)) (cadlagEval t) (huntProb rts x) := by rw [huntTransition]; rfl

/-- Every continuous-time transition kernel `huntTransition rts t` is a Markov kernel. -/
instance isMarkovKernel_huntTransition (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0) :
    @IsMarkovKernel (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E))
      (huntTransition rts t) := by
  let _ := borel (OnePoint E); let _ := cadlagMeasurableSpace E
  refine ⟨fun x ↦ ?_⟩; rw [huntTransition_apply]
  have _ : IsProbabilityMeasure (huntProb rts x) := isProbabilityMeasure_huntProb rts x
  exact ⟨by rw [Measure.map_apply (cadlagEval_measurable t) MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The cemetery state `OnePoint.infty` is absorbing for `huntTransition rts t`. -/
@[simp]
theorem huntTransition_infty (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0) :
    huntTransition rts t OnePoint.infty =
      @Measure.dirac (OnePoint E) (borel (OnePoint E)) OnePoint.infty := by
  let _ := borel (OnePoint E); let _ := cadlagMeasurableSpace E
  rw [huntTransition_apply, huntProb_infty, Measure.map_dirac' (cadlagEval_measurable t),
    cadlagEval_cadlagConst]

/-- At positive rational times `q`, `huntTransition rts` coincides with `rts.kernel q`. -/
theorem huntTransition_rat (rts : RationalTransitionSemigroup ℰ) (q : {q : ℚ // 0 < q}) :
    huntTransition rts ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩ = rts.kernel q :=
  @Kernel.ext (OnePoint E) (OnePoint E) (borel (OnePoint E)) (borel (OnePoint E)) _ _ fun x ↦ by
    let t : ℝ≥0 := ⟨(q.1 : ℝ), (Rat.cast_pos.mpr q.2).le⟩
    change huntTransition rts t x = rts.kernel q x
    rw [huntTransition_apply]; exact huntProb_map_eval_rat rts x q
private lemma huntTransition_trap_of_mem_exc (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0)
    {x : E} (hx : x ∈ rts.exc) :
    huntTransition rts t (OnePoint.some x) =
      @Measure.dirac (OnePoint E) (borel (OnePoint E)) (OnePoint.some x) := by
  let _ := borel (OnePoint E); let _ := cadlagMeasurableSpace E
  rw [huntTransition_apply, huntProb_trap_of_mem_exc rts hx,
    Measure.map_dirac' (cadlagEval_measurable t), cadlagEval_cadlagConst]
omit [LocallyCompactSpace E] [T2Space E] [SecondCountableTopology E] in
private lemma option_elim_resBorel_eq_resMod (rts : RationalTransitionSemigroup ℰ)
    (α : {q : ℚ // 0 < q}) (f : rts.core) {y : OnePoint E}
    (hy : y ∈ (OnePoint.some '' rts.exc)ᶜ) :
    Option.elim y 0 (rts.resBorel α f) = Option.elim y 0 (rts.rcn.resMod α f) := by
  cases y with
  | infty => rfl
  | coe a => exact rts.resBorel_eq_on_compl α f a fun hm ↦ hy (mem_image_of_mem _ hm)
private noncomputable abbrev Pcc (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0)
    (f : C_c(E, ℝ)) (x : OnePoint E) : ℝ :=
  ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ) ∂(huntTransition rts t x)

/-- For every `f : C_c(E, ℝ)` and `x : OnePoint E`, the transition expectation
`t ↦ ∫ y, Option.elim y 0 f ∂(huntTransition rts t x)` is right-continuous on `ℝ≥0`. -/
theorem isRightContinuous_huntTransition_integral_cc (rts : RationalTransitionSemigroup ℰ)
    (f : C_c(E, ℝ)) (x : OnePoint E) :
    IsRightContinuous
      (fun t : ℝ≥0 ↦ ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ) ∂(huntTransition rts t x)) := by
  let _ := borel (OnePoint E); let _ := cadlagMeasurableSpace E
  have _ := isProbabilityMeasure_huntProb rts x
  obtain ⟨M, _, hM⟩ := exists_bound_cc f
  simp_rw [show ∀ t : ℝ≥0, Pcc rts t f x =
    ∫ γ, Option.elim (cadlagEval t γ) 0 (f : E → ℝ) ∂(huntProb rts x) from fun t ↦ by
      rw [Pcc, huntTransition_apply]
      exact integral_map (cadlagEval_measurable t).aemeasurable
        (measurable_option_elim_cc f).aestronglyMeasurable]
  exact isRightContinuous_integral_of_dominated (M := M)
    (fun s ↦ (measurable_option_elim_cc f).comp (cadlagEval_measurable s)) (fun _ _ ↦ hM _)
    (fun γ ↦ by simpa only [zero_add] using isRightContinuous_cadlagEval_add_cc γ 0 f)

/-- Pointwise Laplace transform identification on `(OnePoint.some '' rts.exc)ᶜ`: for every
positive rational `α` and core function `f : rts.core`, the Laplace transform of
`huntTransition rts` applied to `f` equals `Option.elim x 0 (rts.resBorel α f)`. -/
theorem huntTransition_laplace_core (rts : RationalTransitionSemigroup ℰ)
    (α : {q : ℚ // 0 < q}) (f : rts.core) {x : OnePoint E}
    (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t) *
        ∫ y : OnePoint E, Option.elim y 0 (f.1 : E → ℝ) ∂(huntTransition rts t.toNNReal x) =
      Option.elim x 0 (rts.resBorel α f) := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  cases x with
  | infty =>
    simp only [huntTransition_infty, integral_dirac, option_elim_infty, mul_zero, integral_zero]
  | coe a =>
    have ha : a ∉ rts.exc := fun hm ↦ hx (mem_image_of_mem _ hm)
    have hnot : a ∉ ⋂ k, rts.rcn.nest k := fun hm ↦ ha (rts.iInter_nest_subset_exc hm)
    rw [mem_iInter] at hnot; push Not at hnot; obtain ⟨k, hk0⟩ := hnot
    have hk : OnePoint.some a ∈ (OnePoint.some '' rts.rcn.nest k)ᶜ :=
      fun ⟨_, hb, hba⟩ ↦ hk0 (onePoint_some_inj hba ▸ hb)
    obtain ⟨M, hM0, hM⟩ := exists_bound_cc f.1; let Nseq := rts.rcn.riemannSeq
    have h1 := (tendsto_dyadicRiemannSum_laplace_of_isRightContinuous (Rat.cast_pos.mpr α.2) hM0
      (isRightContinuous_huntTransition_integral_cc rts f.1 (OnePoint.some a)) (fun t ↦ by
        have _ : IsProbabilityMeasure (huntTransition rts t (OnePoint.some a)) :=
          (isMarkovKernel_huntTransition rts t).isProbabilityMeasure _
        exact abs_integral_prob_le (μ := huntTransition rts t (OnePoint.some a)) hM)).comp
        rts.rcn.strictMono_riemannSeq.tendsto_atTop
    rw [option_elim_resBorel_eq_resMod rts α f hx]
    refine tendsto_nhds_unique (h1.congr fun r ↦ Finset.sum_congr rfl fun j hj ↦ ?_)
      ((rts.rcn.tendstoUniformlyOn_riemannSum k α f).tendsto_at hk)
    have hjpos := pos_of_mem_dyadicFin hj
    simp only [hjpos, ↓reduceDIte, option_elim_some]; congr 1
    rw [dyadic_toNNReal_eq (Nseq r) j (qDyadic (Nseq r) j hjpos) rfl,
      huntTransition_rat rts (qDyadic (Nseq r) j hjpos)]
    exact rts.kernel_integral_core _ f a ha
omit [SecondCountableTopology E] in
private lemma exists_core_seq_uniform_and_dominated (rts : RationalTransitionSemigroup ℰ)
    (f : C_c(E, ℝ)) :
    ∃ (φ : C_c(E, ℝ)) (fn : ℕ → rts.core),
      (∀ n (x : E), |(fn n).1 x - f x| < 1 / ((n : ℝ) + 1)) ∧
      (∀ n (x : E), |(fn n).1 x| ≤ φ x) ∧ (∀ x : E, |f x| ≤ φ x) := by
  obtain ⟨χ, hχ1, _, hχ_supp, _⟩ := exists_continuous_one_zero_of_isCompact
    f.hasCompactSupport isClosed_empty (Set.disjoint_empty _)
  obtain ⟨h, hh_mem, hh_close⟩ := rts.core_dense ((2 : ℝ) • ⟨χ, hχ_supp⟩) (1 / 2) (by norm_num)
  obtain ⟨M, hM0, hM⟩ := exists_bound_cc f; obtain ⟨Q, hQ⟩ := exists_nat_gt M
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := lt_of_le_of_lt hM0 hQ
  let φ : C_c(E, ℝ) := ((Q : ℚ) : ℝ) • (h ⊔ 0)
  have hφ_mem : φ ∈ rts.core := rts.core_closed_smul (Q : ℚ) (h ⊔ 0)
    (rts.core_closed_ops h hh_mem 0 rts.core_zero).2.2.2.1
  have hf_le_φ : ∀ x : E, |f x| ≤ φ x := fun x ↦ by
    rw [show φ x = (Q : ℝ) * max (h x) 0 by simp [φ]]
    by_cases hx : x ∈ tsupport (f : E → ℝ)
    · have hc := hh_close x; change |h x - (2 : ℝ) * χ x| < 1 / 2 at hc
      rw [show χ x = 1 from hχ1 hx, mul_one] at hc
      have hfx : |f x| ≤ (Q : ℝ) :=
        (show |f x| ≤ M by simpa only [option_elim_some] using hM (OnePoint.some x)).trans hQ.le
      exact hfx.trans ((by linarith : (Q : ℝ) ≤ (Q : ℝ) * 1).trans
        (mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith [(abs_lt.mp hc).1])) hQ_pos.le))
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg hQ_pos.le (le_max_right _ _)
  choose g hg_mem hg_close using fun n : ℕ ↦ rts.core_dense f (1 / ((n : ℝ) + 1)) (by positivity)
  let fn : ℕ → rts.core := fun n ↦ ⟨(g n ⊓ φ) ⊔ (((-1 : ℚ) : ℝ) • φ),
    (rts.core_closed_ops (g n ⊓ φ) (rts.core_closed_ops (g n) (hg_mem n) φ hφ_mem).2.2.2.2
      (((-1 : ℚ) : ℝ) • φ) (rts.core_closed_smul (-1 : ℚ) φ hφ_mem)).2.2.2.1⟩
  refine ⟨φ, fn, fun n x ↦ ?_, fun n x ↦ ?_, hf_le_φ⟩
  · rw [show (fn n).1 x = max (min (g n x) (φ x)) (-φ x) by simp [fn], abs_lt]
    have hfx := abs_le.mp (hf_le_φ x); have hgx := abs_lt.mp (hg_close n x)
    refine ⟨?_, by rw [sub_lt_iff_lt_add, max_lt_iff]
                   exact ⟨(min_le_left _ _).trans_lt (by linarith), by linarith⟩⟩
    rw [lt_sub_iff_add_lt, lt_max_iff]; left
    rcases le_total (g n x) (φ x) with hle | hle
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hle]; linarith
  · rw [show (fn n).1 x = max (min (g n x) (φ x)) (-φ x) by simp [fn], abs_le]
    exact ⟨le_max_right _ _,
      max_le (min_le_right _ _) (by linarith [(abs_nonneg (f x)).trans (hf_le_φ x)])⟩
private lemma huntTransition_resolvent_ae_eq_rat (rts : RationalTransitionSemigroup ℰ)
    (α : {q : ℚ // 0 < q}) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) :
    (fun x : E ↦ Lcc (α.1 : ℝ) (fun s ↦ Pcc rts s f (OnePoint.some x))) =ᵐ[m]
      ((ℰ.resolvent (Rat.cast_pos.mpr α.2) (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ) := by
  let _ := borel (OnePoint E)
  have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
  have hnot_exc : ∀ᵐ x ∂m, x ∉ rts.exc := by
    rw [ae_iff]; simp only [not_not]; exact (measure_eq_zero_of_isPolarZero ℰ) rts.exc_polar
  have hcore : ∀ g : rts.core,
      (fun x : E ↦ Lcc (α.1 : ℝ) (fun s ↦ Pcc rts s g.1 (OnePoint.some x))) =ᵐ[m]
        ((ℰ.resolvent hα ((memLp_two_of_cc (m := m) g.1).toLp (g.1 : E → ℝ)) : ℰ.domain) :
          E → ℝ) := fun g ↦ by
    filter_upwards [hnot_exc, rts.rcn.resMod_ae α g] with x hx hmod
    rw [Lcc, huntTransition_laplace_core rts α g (fun ⟨_, hb, hbx⟩ ↦
      hx (onePoint_some_inj hbx ▸ hb)), option_elim_some, rts.resBorel_eq_on_compl α g x hx, hmod]
  obtain ⟨φ, fn, hfn_unif, hfn_dom, hf_dom⟩ := exists_core_seq_uniform_and_dominated rts f
  let u_n : ℕ → Lp ℝ 2 m := fun n ↦ (memLp_two_of_cc (m := m) (fn n).1).toLp ((fn n).1 : E → ℝ)
  let u : Lp ℝ 2 m := hf2.toLp (f : E → ℝ)
  have hu_tend : Tendsto u_n atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun n ↦ ∫ x : E, ‖(fn n).1 x - f x‖ ^ 2 ∂m) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) ∂m from (integral_zero _ _).symm]
      refine tendsto_integral_of_dominated_convergence (fun x : E ↦ (2 * φ x) ^ 2)
        (fun n ↦ (((fn n).1.continuous.sub f.continuous).norm.pow
          2).measurable.aestronglyMeasurable)
        (by simpa only [Real.norm_eq_abs, sq_abs] using
          ((memLp_two_of_cc (m := m) φ).const_mul 2).integrable_sq)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (by linarith [abs_sub ((fn n).1 x) (f x), hfn_dom n x, hf_dom x]) 2)
        (Eventually.of_forall fun x ↦ by
          simpa only [Real.norm_eq_abs, zero_pow two_ne_zero] using
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ abs_nonneg _)
              (fun n ↦ (hfn_unif n x).le)).pow 2)
    simp_rw [show ∀ n, ‖u_n n - u‖ = Real.sqrt (∫ x : E, ‖(fn n).1 x - f x‖ ^ 2 ∂m) from fun n ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _)]; congr 1; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (u_n n) u, (memLp_two_of_cc (m := m) (fn n).1).coeFn_toLp,
        hf2.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, sq]]
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hsq
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((ℰ.domain.subtypeL.comp (ℰ.resolvent hα)).continuous.tendsto u).comp
      hu_tend)).exists_seq_tendsto_ae
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_bound_cc φ
  have hlhs_tend : ∀ x : E, Tendsto
      (fun n ↦ Lcc (α.1 : ℝ) (fun s ↦ Pcc rts s (fn n).1 (OnePoint.some x))) atTop
      (𝓝 (Lcc (α.1 : ℝ) (fun s ↦ Pcc rts s f (OnePoint.some x)))) := fun x ↦
    tendsto_laplace_of_dominated hα (M := Mφ)
      (fun n ↦ isRightContinuous_huntTransition_integral_cc rts (fn n).1 _)
      (fun n t ↦ by
        have _ : IsProbabilityMeasure (huntTransition rts t (OnePoint.some x)) :=
          (isMarkovKernel_huntTransition rts t).isProbabilityMeasure _
        exact abs_integral_prob_le fun y ↦ by cases y with
          | infty => rw [option_elim_infty, abs_zero]; exact hMφ0
          | coe b =>
            rw [option_elim_some]
            exact (hfn_dom n b).trans ((le_abs_self _).trans (by
              simpa only [option_elim_some] using hMφ (OnePoint.some b))))
      fun t ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; refine ⟨N, fun n hn ↦ ?_⟩; rw [Real.dist_eq]
        have _ : IsProbabilityMeasure (huntTransition rts t (OnePoint.some x)) :=
          (isMarkovKernel_huntTransition rts t).isProbabilityMeasure _
        have hdiff : |Pcc rts t (fn n).1 (OnePoint.some x) - Pcc rts t f (OnePoint.some x)| ≤
            1 / ((n : ℝ) + 1) := by
          rw [Pcc, Pcc, ← integral_sub (integrable_option_elim_cc (fn n).1)
            (integrable_option_elim_cc f)]
          refine abs_integral_prob_le fun y ↦ by cases y with
            | infty => rw [option_elim_infty, option_elim_infty, sub_self, abs_zero]; positivity
            | coe b => rw [option_elim_some, option_elim_some]; exact (hfn_unif n b).le
        exact hdiff.trans_lt ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN)
  filter_upwards [ae_all_iff.mpr fun k ↦ hcore (fn (ns k)), hns_ae] with x hcore_x hres_x
  exact tendsto_nhds_unique (((hlhs_tend x).comp hns_mono.tendsto_atTop).congr hcore_x) hres_x

/-- Identification of the Laplace transform of `huntTransition rts` with `ℰ.resolvent` in `L²(m)`
for every positive real `α` and every `f : C_c(E, ℝ)`. -/
theorem huntTransition_resolvent_ae_eq (rts : RationalTransitionSemigroup ℰ)
    {α : ℝ} (hα : 0 < α) (f : C_c(E, ℝ)) (hf2 : MemLp (f : E → ℝ) 2 m) :
    (fun x : E ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-α * t) *
        ∫ y : OnePoint E, Option.elim y 0 (f : E → ℝ)
          ∂(huntTransition rts t.toNNReal (OnePoint.some x))) =ᵐ[m]
      ((ℰ.resolvent hα (hf2.toLp (f : E → ℝ)) : ℰ.domain) : E → ℝ) := by
  let _ := borel (OnePoint E)
  obtain ⟨αSeq, hα_gt, hα_tend⟩ := exists_rat_seq_gt hα.le; let u : Lp ℝ 2 m := hf2.toLp (f : E → ℝ)
  have hres_tend : Tendsto
      (fun n ↦ ((ℰ.resolvent (Rat.cast_pos.mpr (αSeq n).2) u : ℰ.domain) : Lp ℝ 2 m))
      atTop (𝓝 ((ℰ.resolvent hα u : ℰ.domain) : Lp ℝ 2 m)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n ↦ |α - ((αSeq n).1 : ℝ)| / α *
        ‖((ℰ.resolvent hα u : ℰ.domain) : Lp ℝ 2 m)‖) atTop
        (𝓝 (|α - α| / α * ‖((ℰ.resolvent hα u : ℰ.domain) : Lp ℝ 2 m)‖)) :=
      (((tendsto_const_nhds.sub hα_tend).abs).div_const α).mul tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [sub_self, abs_zero, zero_div, zero_mul] using h0)
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hid := congr_arg (fun w : ℰ.domain ↦ (w : Lp ℝ 2 m))
      (ℰ.resolvent_identity (Rat.cast_pos.mpr (αSeq n).2) hα u)
    simp only [Submodule.coe_sub, SetLike.val_smul] at hid; rw [hid, norm_smul, Real.norm_eq_abs]
    have hle : ‖((ℰ.resolvent (Rat.cast_pos.mpr (αSeq n).2)
        ((ℰ.resolvent hα u : ℰ.domain) : Lp ℝ 2 m) : ℰ.domain) : Lp ℝ 2 m)‖ ≤
        ‖((ℰ.resolvent hα u : ℰ.domain) : Lp ℝ 2 m)‖ / α := by
      rw [le_div_iff₀ hα, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hα_gt n).le (norm_nonneg _)).trans
        (ℰ.norm_resolvent_le (Rat.cast_pos.mpr (αSeq n).2) _)
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (by ring)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hres_tend).exists_seq_tendsto_ae
  obtain ⟨M, _, hM⟩ := exists_bound_cc f
  have hlhs_tend : ∀ x : E, Tendsto
      (fun n ↦ Lcc ((αSeq n).1 : ℝ) (fun s ↦ Pcc rts s f (OnePoint.some x))) atTop
      (𝓝 (Lcc α (fun s ↦ Pcc rts s f (OnePoint.some x)))) := fun x ↦
    tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ Real.exp (-α * t) * M)
      (fun _ ↦ (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable).mul
        (measurable_of_isRightContinuous
          (isRightContinuous_huntTransition_integral_cc rts f
            (OnePoint.some x)))).aestronglyMeasurable)
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).mul_const M)
      (fun n ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ by
        have _ : IsProbabilityMeasure (huntTransition rts t.toNNReal (OnePoint.some x)) :=
          (isMarkovKernel_huntTransition rts t.toNNReal).isProbabilityMeasure _
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hα_gt n]))
          (abs_integral_prob_le hM) (abs_nonneg _) (Real.exp_pos _).le)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
        ((Real.continuous_exp.tendsto _).comp (hα_tend.neg.mul tendsto_const_nhds)).mul
          tendsto_const_nhds)
  filter_upwards [ae_all_iff.mpr fun k ↦
      huntTransition_resolvent_ae_eq_rat rts (αSeq (ns k)) f hf2, hns_ae] with x hrat_x hres_x
  exact tendsto_nhds_unique (((hlhs_tend x).comp hns_mono.tendsto_atTop).congr hrat_x) hres_x

/-! ### Section 2: Strong Markov Property, Chapman–Kolmogorov, and `m`-Symmetry -/

private abbrev stopLt (τ : CadlagAbsorbedPath E → WithTop ℝ≥0) (T : ℕ) :
    Set (CadlagAbsorbedPath E) := {γ | τ γ < ((T : ℝ≥0) : WithTop ℝ≥0)}
private lemma huntProb_markov_rat_integral_cc (rts : RationalTransitionSemigroup ℰ)
    (x : OnePoint E) (d : ℚ≥0) (r : {q : ℚ // 0 < q}) {B : Set (CadlagAbsorbedPath E)}
    (hB : MeasurableSet[cadlagNatFilt E (d : ℝ≥0)] B) (g : C_c(E, ℝ)) :
    let dr : ℝ≥0 := (d : ℝ≥0) + ⟨(r.1 : ℝ), (Rat.cast_pos.mpr r.2).le⟩
    ∫ γ in B, Option.elim (cadlagEval dr γ) 0 (g : E → ℝ) ∂(huntProb rts x) =
      ∫ γ in B, (∫ y, Option.elim y 0 (g : E → ℝ) ∂(rts.kernel r (cadlagEval (d : ℝ≥0) γ)))
        ∂(huntProb rts x) := by
  let _ := borel (OnePoint E); let _ := cadlagMeasurableSpace E
  have _ := rts.isMarkovKernel; have _ := isProbabilityMeasure_huntProb rts x
  intro dr; let μB := (huntProb rts x).restrict B
  have hmeas_eq : μB.map (cadlagEval dr) = (μB.map (cadlagEval (d : ℝ≥0))).bind (rts.kernel r) :=
    Measure.ext fun A hA ↦ by
      rw [Measure.map_apply (cadlagEval_measurable dr) hA,
        Measure.bind_apply hA (rts.kernel r).measurable.aemeasurable,
        lintegral_map (Kernel.measurable_coe (rts.kernel r) hA) (cadlagEval_measurable (d : ℝ≥0))]
      dsimp only [μB]; rw [Measure.restrict_apply (cadlagEval_measurable dr hA), Set.inter_comm]
      exact huntProb_markov_rat rts x d r hB hA
  have _ : IsFiniteMeasure (μB.map (cadlagEval dr)) := ⟨by
    rw [Measure.map_apply (cadlagEval_measurable dr) MeasurableSet.univ, preimage_univ]
    exact measure_lt_top μB Set.univ⟩
  rw [← integral_map (cadlagEval_measurable dr).aemeasurable
      (measurable_option_elim_cc g).aestronglyMeasurable (μ := μB),
    hmeas_eq, Measure.integral_bind (rts.kernel r).measurable.aemeasurable
      (hmeas_eq ▸ integrable_option_elim_cc g),
    integral_map (cadlagEval_measurable (d : ℝ≥0)).aemeasurable
      (measurable_integral_kernel_cc (κ := rts.kernel r) g).aestronglyMeasurable]
private lemma huntProb_laplace_rat_natFilt (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ) (d : ℚ≥0)
    {B : Set (CadlagAbsorbedPath E)} (hB : MeasurableSet[cadlagNatFilt E (d : ℝ≥0)] B)
    (α : {q : ℚ // 0 < q}) (f : rts.core) :
    ∫ γ in B, Lcc (α.1 : ℝ) (fun s ↦ Option.elim (cadlagEval ((d : ℝ≥0) + s) γ) 0 f.1)
        ∂(huntProb rts x) =
      ∫ γ in B, Option.elim (cadlagEval (d : ℝ≥0) γ) 0 (rts.resBorel α f) ∂(huntProb rts x) := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E; have _ := rts.isMarkovKernel
  have _ := isProbabilityMeasure_huntProb rts x
  have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
  obtain ⟨M, hM0, hM⟩ := exists_bound_cc f.1
  let Iα : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t); let Nseq := rts.rcn.riemannSeq
  let cR : ℕ → ℕ → CadlagAbsorbedPath E → ℝ := fun r j γ ↦ if hj : 0 < j then
    ∫ y, Option.elim y 0 (f.1 : E → ℝ) ∂(rts.kernel (qDyadic (Nseq r) j hj)
      (cadlagEval (d : ℝ≥0) γ)) else 0
  let SL : ℕ → CadlagAbsorbedPath E → ℝ := fun r γ ↦ ∑ j ∈ dyadicFin (Nseq r),
    dyadicW (α.1 : ℝ) (Nseq r) j *
      Option.elim (cadlagEval ((d : ℝ≥0) + ((j : ℝ) / (2 : ℝ) ^ Nseq r).toNNReal) γ) 0 f.1
  let SR : ℕ → CadlagAbsorbedPath E → ℝ := fun r γ ↦
    ∑ j ∈ dyadicFin (Nseq r), dyadicW (α.1 : ℝ) (Nseq r) j * cR r j γ
  have hsum_bd : ∀ (r : ℕ) (c : ℕ → ℝ), (∀ j ∈ dyadicFin (Nseq r), |c j| ≤ M) →
      ‖∑ j ∈ dyadicFin (Nseq r), dyadicW (α.1 : ℝ) (Nseq r) j * c j‖ ≤ M * Iα := fun r c hc ↦ by
    rw [Real.norm_eq_abs]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
      (g := fun j ↦ dyadicW (α.1 : ℝ) (Nseq r) j * M) fun j hj ↦ by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (hc j hj) (by positivity))).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (dyadicRiemannSum_exp_le hα (Nseq r)) hM0
  have hcR_m : ∀ r j, Measurable (cR r j) := fun r j ↦ by
    dsimp only [cR]; split_ifs with hj
    · exact (measurable_integral_kernel_cc (κ := rts.kernel (qDyadic (Nseq r) j hj)) f.1).comp
        (cadlagEval_measurable (d : ℝ≥0))
    · exact measurable_const
  have hcR_bd : ∀ r j γ, |cR r j γ| ≤ M := fun r j γ ↦ by
    dsimp only [cR]; split_ifs with hj
    · exact abs_integral_prob_le hM
    · rw [abs_zero]; exact hM0
  have hEq : ∀ r, ∫ γ in B, SL r γ ∂(huntProb rts x) = ∫ γ in B, SR r γ ∂(huntProb rts x) :=
    fun r ↦ by
    dsimp only [SL, SR]; rw [integral_finset_sum', integral_finset_sum']
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjpos := pos_of_mem_dyadicFin hj
      simp only [cR, hjpos, ↓reduceDIte, integral_const_mul]; congr 1
      rw [dyadic_toNNReal_eq (Nseq r) j (qDyadic (Nseq r) j hjpos) rfl]
      exact huntProb_markov_rat_integral_cc rts x d (qDyadic (Nseq r) j hjpos) hB f.1
    · exact fun j _ ↦ (Integrable.of_bound (hcR_m r j).aestronglyMeasurable M
        (Eventually.of_forall fun γ ↦ by rw [Real.norm_eq_abs]; exact hcR_bd r j γ)).const_mul _
    · exact fun _ _ ↦ (Integrable.of_bound ((measurable_option_elim_cc f.1).comp
        (cadlagEval_measurable _)).aestronglyMeasurable M
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hM _)).const_mul _
  have hL_tend := tendsto_integral_of_dominated_convergence (μ := (huntProb rts x).restrict B)
    (fun _ ↦ M * Iα) (fun _ ↦ (Finset.measurable_sum _ fun _ _ ↦ measurable_const.mul
      ((measurable_option_elim_cc f.1).comp (cadlagEval_measurable _))).aestronglyMeasurable)
    (integrable_const _) (fun r ↦ Eventually.of_forall fun _ ↦ hsum_bd r _ fun _ _ ↦ hM _)
    (Eventually.of_forall fun γ ↦ (tendsto_dyadicRiemannSum_laplace_of_isRightContinuous hα hM0
      (isRightContinuous_cadlagEval_add_cc γ (d : ℝ≥0) f.1) (fun _ ↦ hM _)).comp
        rts.rcn.strictMono_riemannSeq.tendsto_atTop)
  have hR_tend : Tendsto (fun r ↦ ∫ γ in B, SR r γ ∂(huntProb rts x)) atTop
      (𝓝 (∫ γ in B, Option.elim (cadlagEval (d : ℝ≥0) γ) 0 (rts.resBorel α f) ∂(huntProb rts x))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M * Iα)
      (fun r ↦ (Finset.measurable_sum _ fun j _ ↦
        measurable_const.mul (hcR_m r j)).aestronglyMeasurable)
      (integrable_const _) (fun r ↦ Eventually.of_forall fun γ ↦ hsum_bd r _ fun j _ ↦ hcR_bd r j γ)
      <| by
      filter_upwards [ae_restrict_of_ae (huntProb_ae_stay_in_nest rts hx),
        ae_restrict_of_ae (huntProb_ae_avoid_exc rts hx)] with γ hnest havoid
      obtain ⟨T, hT⟩ := exists_nat_gt ((d : ℝ≥0) : ℝ); obtain ⟨k, hk, _⟩ := hnest T
      have hy_exc : cadlagEval (d : ℝ≥0) γ ∈ (OnePoint.some '' rts.exc)ᶜ := havoid.1 (d : ℝ≥0)
      rw [option_elim_resBorel_eq_resMod rts α f hy_exc]
      refine ((rts.rcn.tendstoUniformlyOn_riemannSum k α f).tendsto_at
        (hk (d : ℝ≥0) (by exact_mod_cast hT))).congr fun r ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [cR, pos_of_mem_dyadicFin hj, ↓reduceDIte]; congr 1
      cases hy : cadlagEval (d : ℝ≥0) γ with
      | infty => rw [option_elim_infty, rts.kernel_infty, integral_dirac, option_elim_infty]
      | coe a =>
        rw [option_elim_some]
        exact (rts.kernel_integral_core _ f a fun hm ↦ hy_exc (hy ▸ mem_image_of_mem _ hm)).symm
  exact tendsto_nhds_unique (hL_tend.congr hEq) hR_tend
private lemma huntProb_strong_markov_laplace_core_bdd (rts : RationalTransitionSemigroup ℰ)
    {x : OnePoint E} (hx : x ∈ (OnePoint.some '' rts.exc)ᶜ)
    {τ : CadlagAbsorbedPath E → WithTop ℝ≥0} (hτ : IsStoppingTime (cadlagRightContFilt E) τ)
    {B : Set (CadlagAbsorbedPath E)} (hB : MeasurableSet[hτ.measurableSpace] B)
    (α : {q : ℚ // 0 < q}) (f : rts.core) (T : ℕ) :
    ∫ γ in B ∩ stopLt τ T,
        Lcc (α.1 : ℝ) (fun s ↦ Option.elim (cadlagEval ((τ γ).untopD 0 + s) γ) 0 f.1)
        ∂(huntProb rts x) =
      ∫ γ in B ∩ stopLt τ T,
        Option.elim (cadlagEval ((τ γ).untopD 0) γ) 0 (rts.resBorel α f) ∂(huntProb rts x) := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E; have _ := isProbabilityMeasure_huntProb rts x
  have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2
  obtain ⟨M, hM0, hM⟩ := exists_bound_cc f.1; obtain ⟨Mres, hMres0, hMres⟩ := rts.resBorel_bdd α f
  let Iα : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t); let B' := B ∩ stopLt τ T
  have hB'_m : MeasurableSet B' := measurableSet_inter_lt_nat hτ hB T
  let S : ℕ → ℕ → Set (CadlagAbsorbedPath E) := fun n k ↦
    B ∩ {γ | dyadicStopApprox n τ γ = ((((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ≥0) : WithTop ℝ≥0)}
  have hpart : ∀ n, B' = ⋃ k ∈ Finset.range (T * 2 ^ n), S n k := inter_lt_nat_eq_biUnion_dyadic B T
  let FL : ℕ → CadlagAbsorbedPath E → ℝ := fun n γ ↦
    Lcc (α.1 : ℝ) (fun s ↦ Option.elim (cadlagEval ((dyadicStopApprox n τ γ).untopD 0 + s) γ) 0 f.1)
  let FR : ℕ → CadlagAbsorbedPath E → ℝ := fun n γ ↦
    Option.elim (cadlagEval ((dyadicStopApprox n τ γ).untopD 0) γ) 0 (rts.resBorel α f)
  have hres_bd : ∀ y : OnePoint E, |Option.elim y 0 (rts.resBorel α f)| ≤ Mres := fun y ↦ by
    cases y with | infty => rw [option_elim_infty, abs_zero]; exact hMres0 | coe a => exact hMres a
  have hpiece_m : ∀ (n : ℕ) (H : ℝ≥0 → CadlagAbsorbedPath E → ℝ), (∀ s, Measurable (H s)) →
      AEStronglyMeasurable (fun γ ↦ H ((dyadicStopApprox n τ γ).untopD 0) γ)
        ((huntProb rts x).restrict B') := fun n H hH ↦
    (Finset.measurable_sum (Finset.range (T * 2 ^ n)) fun k _ ↦
      (hH (((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)).indicator ((cadlagNatFilt E).le _ _
        (measurableSet_inter_dyadicStopApprox_eq hτ hB n k))).aestronglyMeasurable.congr
      ((ae_restrict_iff' hB'_m).mpr (Eventually.of_forall fun γ hγ ↦ by
        obtain ⟨k, hk⟩ := mem_iUnion.mp (hpart n ▸ hγ); obtain ⟨hk_mem, hγk⟩ := mem_iUnion.mp hk
        dsimp only
        rw [Finset.sum_eq_single k (fun k' _ hne ↦ Set.indicator_of_notMem
            (fun (hγk' : γ ∈ S n k') ↦ (pairwise_disjoint_dyadicStopApprox_eq n τ hne).le_bot
              ⟨hγk'.2, hγk.2⟩) _) (fun hn ↦ absurd hk_mem hn),
          Set.indicator_of_mem hγk, hγk.2, WithTop.untopD_coe]))
  have hFL_m : ∀ n, AEStronglyMeasurable (FL n) ((huntProb rts x).restrict B') := fun n ↦
    hpiece_m n _ fun s ↦ measurable_laplace_of_isRightContinuous hα hM0
      (fun _ ↦ (measurable_option_elim_cc f.1).comp (cadlagEval_measurable _))
      (fun γ ↦ isRightContinuous_cadlagEval_add_cc γ s f.1) (fun _ _ ↦ hM _)
  have hFR_m : ∀ n, AEStronglyMeasurable (FR n) ((huntProb rts x).restrict B') := fun n ↦
    hpiece_m n (fun s γ ↦ Option.elim (cadlagEval s γ) 0 (rts.resBorel α f))
      (fun s ↦ (measurable_option_elim (0 : ℝ) (rts.resBorel_measurable α f)).comp
        (cadlagEval_measurable s))
  have hstep_eq : ∀ n, ∫ γ in B', FL n γ ∂(huntProb rts x) = ∫ γ in B', FR n γ ∂(huntProb rts x) :=
    fun n ↦ by
    have hSm : ∀ k ∈ Finset.range (T * 2 ^ n), MeasurableSet (S n k) := fun k _ ↦
      (cadlagNatFilt E).le _ _ (measurableSet_inter_dyadicStopApprox_eq hτ hB n k)
    have hSdisj : (↑(Finset.range (T * 2 ^ n)) : Set ℕ).Pairwise (Function.onFun Disjoint (S n)) :=
      fun _ _ _ _ hne ↦ (pairwise_disjoint_dyadicStopApprox_eq n τ hne).mono
        inter_subset_right inter_subset_right
    rw [hpart n, integral_biUnion_finset _ hSm hSdisj (fun k hk ↦ Integrable.of_bound
        ((hFL_m n).mono_measure (Measure.restrict_mono (hpart n ▸ subset_biUnion_of_mem hk) le_rfl))
        (M * Iα) (Eventually.of_forall fun _ ↦ norm_laplace_le hα fun _ ↦ hM _)),
      integral_biUnion_finset _ hSm hSdisj (fun k hk ↦ Integrable.of_bound
        ((hFR_m n).mono_measure (Measure.restrict_mono (hpart n ▸ subset_biUnion_of_mem hk) le_rfl))
        Mres (Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hres_bd _))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    let dq : ℚ≥0 := ⟨((k + 1 : ℕ) : ℚ) / 2 ^ n, by positivity⟩
    have hd_eq : (dq : ℝ≥0) = ((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n := by
      ext; change (((((k + 1 : ℕ) : ℚ) / 2 ^ n : ℚ)) : ℝ) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
      push_cast; rfl
    have hL_eq : ∫ γ in S n k, FL n γ ∂(huntProb rts x) = ∫ γ in S n k,
        Lcc (α.1 : ℝ) (fun s ↦ Option.elim (cadlagEval ((dq : ℝ≥0) + s) γ) 0 f.1)
          ∂(huntProb rts x) := setIntegral_congr_fun (hSm k hk) fun γ hγ ↦ by
      dsimp only [FL]; rw [hγ.2, WithTop.untopD_coe, ← hd_eq]
    have hR_eq : ∫ γ in S n k, FR n γ ∂(huntProb rts x) = ∫ γ in S n k,
        Option.elim (cadlagEval (dq : ℝ≥0) γ) 0 (rts.resBorel α f) ∂(huntProb rts x) :=
      setIntegral_congr_fun (hSm k hk) fun γ hγ ↦ by
        dsimp only [FR]; rw [hγ.2, WithTop.untopD_coe, ← hd_eq]
    rw [hL_eq, hR_eq, show S n k = B ∩ {γ | dyadicStopApprox n τ γ = ((dq : ℝ≥0) : WithTop ℝ≥0)} by
        simp only [S, hd_eq]]
    exact huntProb_laplace_rat_natFilt rts hx dq
      (hd_eq ▸ measurableSet_inter_dyadicStopApprox_eq hτ hB n k) α f
  have hL_lim := tendsto_integral_of_dominated_convergence (μ := (huntProb rts x).restrict B')
    (fun _ ↦ M * Iα) hFL_m (integrable_const _)
    (fun _ ↦ Eventually.of_forall fun _ ↦ norm_laplace_le hα fun _ ↦ hM _)
    (ae_restrict_of_forall_mem hB'_m fun γ hγ ↦ tendsto_laplace_of_dominated hα (M := M)
      (fun _ ↦ isRightContinuous_cadlagEval_add_cc γ _ f.1) (fun _ _ ↦ hM _) fun _ ↦ by
      have hbase := tendsto_nhdsWithin_iff.mp
        (tendsto_dyadicStopApprox_untopD (hγ.2.trans (WithTop.coe_lt_top _)))
      simpa only [Function.comp_def, onePointExtendCc_eq_option_elim] using
        ((onePointExtendCc f.1).continuous.tendsto _).comp
          (((isCadlag_cadlagEval γ).isRightContinuous _).tendsto.comp
            (tendsto_nhdsWithin_iff.mpr ⟨hbase.1.add tendsto_const_nhds,
              hbase.2.mono fun _ hn ↦ add_lt_add_left hn _⟩)))
  have hR_lim : Tendsto (fun n ↦ ∫ γ in B', FR n γ ∂(huntProb rts x)) atTop
      (𝓝 (∫ γ in B', Option.elim (cadlagEval ((τ γ).untopD 0) γ) 0 (rts.resBorel α f)
        ∂(huntProb rts x))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Mres) hFR_m (integrable_const Mres)
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hres_bd _) <| by
      filter_upwards [ae_restrict_mem hB'_m, ae_restrict_of_ae (huntProb_ae_stay_in_nest rts hx),
        ae_restrict_of_ae (huntProb_ae_avoid_exc rts hx)] with γ hγ hnest havoid
      have hγ2 : τ γ < ((T : ℝ≥0) : WithTop ℝ≥0) := hγ.2
      have hτlt : τ γ < ⊤ := hγ2.trans (WithTop.coe_lt_top _); obtain ⟨k, hk, _⟩ := hnest (T + 1)
      have hlt_T : (τ γ).untopD 0 < (T : ℝ≥0) := by cases hτγ : τ γ with
        | top => exact absurd hτγ hτlt.ne
        | coe s => rw [WithTop.untopD_coe]; rw [hτγ, WithTop.coe_lt_coe] at hγ2; exact hγ2
      rw [option_elim_resBorel_eq_resMod rts α f (havoid.1 _)]
      exact ((rts.rcn.continuousOn_resMod k α f _
        (hk _ (hlt_T.trans (by exact_mod_cast Nat.lt_succ_self T)))).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨((isCadlag_cadlagEval γ).isRightContinuous _).tendsto.comp
          (tendsto_dyadicStopApprox_untopD hτlt), Eventually.of_forall fun n ↦ hk _
            ((lt_dyadicStopApprox n hτlt).2.trans_lt ((add_lt_add_of_lt_of_le hlt_T
              (pow_le_one₀ (by positivity) (by norm_num))).trans_eq (by push_cast; rfl)))⟩)).congr
        fun _ ↦ (option_elim_resBorel_eq_resMod rts α f (havoid.1 _)).symm
  exact tendsto_nhds_unique (hL_lim.congr hstep_eq) hR_lim

/-- Strong Markov Laplace transform identity on `rts.core`: for any right-continuous stopping
time `τ`, `B ∈ hτ.measurableSpace`, positive rational `α`, and `f ∈ rts.core`, the `B ∩ {τ < ⊤}`
expectation of the post-`τ` Laplace transform equals that of the `huntTransition` Laplace
transform evaluated at `X_τ`. -/
theorem huntProb_strong_markov_laplace_core (rts : RationalTransitionSemigroup ℰ)
    (x : OnePoint E) {τ : CadlagAbsorbedPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (cadlagRightContFilt E) τ)
    {B : Set (CadlagAbsorbedPath E)} (hB : MeasurableSet[hτ.measurableSpace] B)
    (α : {q : ℚ // 0 < q}) (f : rts.core) :
    ∫ γ in B ∩ {γ | τ γ < ⊤},
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t) *
          Option.elim (cadlagEval ((τ γ).untopD 0 + t.toNNReal) γ) 0 (f.1 : E → ℝ))
        ∂(huntProb rts x) =
      ∫ γ in B ∩ {γ | τ γ < ⊤},
        (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t) *
          ∫ y : OnePoint E, Option.elim y 0 (f.1 : E → ℝ)
            ∂(huntTransition rts t.toNNReal (cadlagEval ((τ γ).untopD 0) γ)))
        ∂(huntProb rts x) := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E; have _ := isProbabilityMeasure_huntProb rts x
  have hB_top_eq := inter_lt_top_eq_iUnion (τ := τ) B
  have hB_top_m : MeasurableSet (B ∩ {γ | τ γ < ⊤}) :=
    hB_top_eq ▸ MeasurableSet.iUnion fun T ↦ measurableSet_inter_lt_nat hτ hB T
  have hα : (0 : ℝ) < (α.1 : ℝ) := Rat.cast_pos.mpr α.2; obtain ⟨M, hM0, hM⟩ := exists_bound_cc f.1
  let gL : CadlagAbsorbedPath E → ℝ := fun γ ↦
    Lcc (α.1 : ℝ) (fun s ↦ Option.elim (cadlagEval ((τ γ).untopD 0 + s) γ) 0 f.1)
  have hgL_m : Measurable gL := measurable_laplace_of_isRightContinuous hα hM0
    (fun _ ↦ (measurable_option_elim_cc f.1).comp (measurable_cadlagEval_stoppingTime_add hτ _))
    (fun γ ↦ isRightContinuous_cadlagEval_add_cc γ _ f.1) (fun _ _ ↦ hM _)
  by_cases hx : x ∈ OnePoint.some '' rts.exc
  · obtain ⟨x₀, hx₀, rfl⟩ := hx
    let gR0 : CadlagAbsorbedPath E → ℝ := fun γ ↦
      Lcc (α.1 : ℝ) (fun s ↦ Pcc rts s f.1 (cadlagEval ((τ γ).untopD 0) γ))
    have hgR0_m : Measurable gR0 := measurable_laplace_of_isRightContinuous hα hM0
      (fun _ ↦ (measurable_integral_kernel_cc f.1).comp (measurable_cadlagEval_stoppingTime hτ))
      (fun _ ↦ isRightContinuous_huntTransition_integral_cc rts f.1 _)
      (fun _ _ ↦ abs_integral_prob_le hM)
    change ∫ γ in B ∩ {γ | τ γ < ⊤}, gL γ ∂(huntProb rts (OnePoint.some x₀)) =
      ∫ γ in B ∩ {γ | τ γ < ⊤}, gR0 γ ∂(huntProb rts (OnePoint.some x₀))
    rw [huntProb_trap_of_mem_exc rts hx₀]
    by_cases hmem : cadlagConst (OnePoint.some x₀) ∈ B ∩ {γ | τ γ < ⊤}
    · rw [restrict_dirac_of_mem _ hB_top_m hmem, integral_dirac' _ _ hgL_m.stronglyMeasurable,
        integral_dirac' _ _ hgR0_m.stronglyMeasurable]
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      dsimp only [Pcc]; rw [cadlagEval_cadlagConst, cadlagEval_cadlagConst,
        huntTransition_trap_of_mem_exc rts _ hx₀, integral_dirac]
    · rw [restrict_dirac_of_notMem _ hB_top_m hmem, integral_zero_measure, integral_zero_measure]
  · obtain ⟨Mres, hMres0, hMres⟩ := rts.resBorel_bdd α f
    let Iα : ℝ := ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(α.1 : ℝ) * t)
    rw [integral_congr_ae (ae_restrict_of_ae ((huntProb_ae_avoid_exc rts hx).mono fun γ hγ ↦
      huntTransition_laplace_core rts α f (hγ.1 _)))]
    have htend_of : ∀ (G : CadlagAbsorbedPath E → ℝ) (C : ℝ), Measurable G → 0 ≤ C →
        (∀ γ, ‖G γ‖ ≤ C) → Tendsto (fun T : ℕ ↦ ∫ γ in B ∩ stopLt τ T, G γ ∂(huntProb rts x))
          atTop (𝓝 (∫ γ in B ∩ {γ | τ γ < ⊤}, G γ ∂(huntProb rts x))) := fun G C hGm hC0 hCbd ↦ by
      simp_rw [← integral_indicator (measurableSet_inter_lt_nat hτ hB _)]
      rw [← integral_indicator hB_top_m]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun T ↦ (hGm.indicator (measurableSet_inter_lt_nat hτ hB T)).aestronglyMeasurable)
        (integrable_const C) (fun T ↦ Eventually.of_forall fun γ ↦ by
          by_cases hγ : γ ∈ B ∩ stopLt τ T
          · rw [Set.indicator_of_mem hγ]; exact hCbd γ
          · rw [Set.indicator_of_notMem hγ, norm_zero]; exact hC0) (Eventually.of_forall fun γ ↦ by
          by_cases hγ : γ ∈ B ∩ {γ | τ γ < ⊤}
          · rw [Set.indicator_of_mem hγ]; obtain ⟨T₀, hT₀⟩ := mem_iUnion.mp (hB_top_eq ▸ hγ)
            have hT₀2 : τ γ < ((T₀ : ℝ≥0) : WithTop ℝ≥0) := hT₀.2
            exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨T₀, fun T hT ↦
              (Set.indicator_of_mem (show γ ∈ B ∩ stopLt τ T from
                ⟨hT₀.1, hT₀2.trans_le (WithTop.coe_le_coe.mpr (by exact_mod_cast hT))⟩) _).symm⟩)
          · rw [Set.indicator_of_notMem hγ]
            refine tendsto_const_nhds.congr fun T ↦ (Set.indicator_of_notMem (fun h ↦ ?_) _).symm
            have h2 : τ γ < ((T : ℝ≥0) : WithTop ℝ≥0) := h.2
            exact hγ ⟨h.1, h2.trans (WithTop.coe_lt_top _)⟩)
    exact tendsto_nhds_unique
      ((htend_of gL (M * Iα) hgL_m (mul_nonneg hM0 (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
        (fun _ ↦ norm_laplace_le hα (fun _ ↦ hM _))).congr fun T ↦
          huntProb_strong_markov_laplace_core_bdd rts hx hτ hB α f T)
      (htend_of (fun γ ↦ Option.elim (cadlagEval ((τ γ).untopD 0) γ) 0 (rts.resBorel α f)) Mres
        ((measurable_option_elim (0 : ℝ) (rts.resBorel_measurable α f)).comp
          (measurable_cadlagEval_stoppingTime hτ)) hMres0 fun γ ↦ by
        rw [Real.norm_eq_abs]; cases cadlagEval ((τ γ).untopD 0) γ with
        | infty => rw [option_elim_infty, abs_zero]; exact hMres0
        | coe a => rw [option_elim_some]; exact hMres a)
private lemma measure_onePoint_eq_of_integral_core_eq (rts : RationalTransitionSemigroup ℰ)
    {ν₁ ν₂ : @Measure (OnePoint E) (borel (OnePoint E))}
    [@IsFiniteMeasure (OnePoint E) (borel (OnePoint E)) ν₁]
    [@IsFiniteMeasure (OnePoint E) (borel (OnePoint E)) ν₂] (huniv : ν₁ Set.univ = ν₂ Set.univ)
    (hcore : ∀ f : rts.core, ∫ y, Option.elim y 0 (f.1 : E → ℝ) ∂ν₁ =
      ∫ y, Option.elim y 0 (f.1 : E → ℝ) ∂ν₂) : ν₁ = ν₂ := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ : TopologicalSpace.MetrizableSpace (OnePoint E) := onePoint_metrizableSpace
  let _ : MetricSpace (OnePoint E) := TopologicalSpace.metrizableSpaceMetric (OnePoint E)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F ↦ ?_
  have hdiff : ∀ ε : ℝ, 0 < ε → |∫ y, F y ∂ν₁ - ∫ y, F y ∂ν₂| ≤ 2 * ε * (ν₁ Set.univ).toReal :=
    fun ε hε ↦ by
    obtain ⟨c, g, hg_mem, hclose⟩ := dense_const_add_onePointExtendCc_of_uniformlyDense
      (fun f _ hδ ↦ rts.core_dense f _ hδ) F.toContinuousMap hε
    have hbd : ∀ (ν : Measure (OnePoint E)) [IsFiniteMeasure ν],
        |∫ y, F y ∂ν - ∫ y, (c + Option.elim y 0 (g : E → ℝ)) ∂ν| ≤ ε * (ν Set.univ).toReal :=
      fun ν _ ↦ by
      have hcg : Integrable (fun y : OnePoint E ↦ c + Option.elim y 0 (g : E → ℝ)) ν :=
        (integrable_const c).add (integrable_option_elim_cc g)
      rw [← integral_sub (F.integrable (μ := ν)) hcg, ← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (integrable_const ε)
        (Eventually.of_forall fun y ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_sub_comm, ← onePointExtendCc_eq_option_elim]
          exact (hclose y).le)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm]; rfl))
    have hcg_eq : ∫ y, (c + Option.elim y 0 (g : E → ℝ)) ∂ν₁ =
        ∫ y, (c + Option.elim y 0 (g : E → ℝ)) ∂ν₂ := by
      rw [integral_add (integrable_const c) (integrable_option_elim_cc g),
        integral_add (integrable_const c) (integrable_option_elim_cc g),
        integral_const, integral_const, Measure.real_def, Measure.real_def, huniv,
        hcore ⟨g, hg_mem⟩]
    rw [show ∫ y, F y ∂ν₁ - ∫ y, F y ∂ν₂ =
      (∫ y, F y ∂ν₁ - ∫ y, (c + Option.elim y 0 (g : E → ℝ)) ∂ν₁) -
        (∫ y, F y ∂ν₂ - ∫ y, (c + Option.elim y 0 (g : E → ℝ)) ∂ν₂) by rw [hcg_eq]; ring]
    exact (abs_sub _ _).trans ((add_le_add (hbd ν₁) (huniv ▸ hbd ν₂)).trans_eq (by ring))
  refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
    (abs_nonneg _)))
  rw [zero_add]; let C := (ν₁ Set.univ).toReal + 1; have hCpos : (0 : ℝ) < C := by positivity
  exact (hdiff (δ / (2 * C)) (by positivity)).trans (by
    calc 2 * (δ / (2 * C)) * (ν₁ Set.univ).toReal = δ * ((ν₁ Set.univ).toReal / C) := by field_simp
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hCpos).mpr (by dsimp only [C]; linarith))
          hδ.le
      _ = δ := mul_one δ)

/-- Strong Markov property of `huntProb rts x` with respect to the right-continuous filtration
`cadlagRightContFilt E` and continuous-time transition kernels `huntTransition rts`. -/
theorem huntProb_strong_markov (rts : RationalTransitionSemigroup ℰ)
    (x : OnePoint E) {τ : CadlagAbsorbedPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (cadlagRightContFilt E) τ) (t : ℝ≥0)
    {B : Set (CadlagAbsorbedPath E)} {A : Set (OnePoint E)}
    (hB : MeasurableSet[hτ.measurableSpace] B) (hA : MeasurableSet[borel (OnePoint E)] A) :
    huntProb rts x (B ∩ {γ | τ γ < ⊤} ∩ {γ | cadlagEval ((τ γ).untopD 0 + t) γ ∈ A}) =
      ∫⁻ γ in B ∩ {γ | τ γ < ⊤},
        huntTransition rts t (cadlagEval ((τ γ).untopD 0) γ) A ∂(huntProb rts x) := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  let _ := cadlagMeasurableSpace E; have _ := isProbabilityMeasure_huntProb rts x
  have _ := isMarkovKernel_huntTransition rts
  let μB := (huntProb rts x).restrict (B ∩ {γ | τ γ < ⊤})
  have hμB_le : μB Set.univ ≤ 1 := by
    dsimp only [μB]; rw [Measure.restrict_apply_univ]; exact prob_le_one
  have hcore_t : ∀ f : rts.core,
      ∫ γ, Option.elim (cadlagEval ((τ γ).untopD 0 + t) γ) 0 (f.1 : E → ℝ) ∂μB =
        ∫ γ, Pcc rts t f.1 (cadlagEval ((τ γ).untopD 0) γ) ∂μB := fun f ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_bound_cc f.1
    refine congr_fun (eq_of_laplace_eq_nat_of_isRightContinuous (C := M)
      (f := fun s ↦ ∫ γ, Option.elim (cadlagEval ((τ γ).untopD 0 + s) γ) 0 f.1 ∂μB)
      (g := fun s ↦ ∫ γ, Pcc rts s f.1 (cadlagEval ((τ γ).untopD 0) γ) ∂μB)
      (isRightContinuous_integral_of_dominated
        (fun s ↦ (measurable_option_elim_cc f.1).comp (measurable_cadlagEval_stoppingTime_add hτ s))
        (fun _ _ ↦ hM _) (fun γ ↦ isRightContinuous_cadlagEval_add_cc γ _ f.1))
      (isRightContinuous_integral_of_dominated
        (fun s ↦ (measurable_integral_kernel_cc (κ := huntTransition rts s) f.1).comp
          (measurable_cadlagEval_stoppingTime hτ))
        (fun _ _ ↦ abs_integral_prob_le hM)
        (fun _ ↦ isRightContinuous_huntTransition_integral_cc rts f.1 _))
      (fun _ ↦ abs_integral_le_of_le_one hμB_le hM0 fun _ ↦ hM _)
      (fun _ ↦ abs_integral_le_of_le_one hμB_le hM0 fun _ ↦ abs_integral_prob_le hM) fun n ↦ ?_) t
    let α : {q : ℚ // 0 < q} := ⟨(n : ℚ) + 1, by positivity⟩
    have hsm := huntProb_strong_markov_laplace_core rts x hτ hB α f
    rw [integral_integral_swap (integrable_exp_mul_of_isRightContinuous (Rat.cast_pos.mpr α.2)
          (G := fun γ s ↦ Option.elim (cadlagEval ((τ γ).untopD 0 + s) γ) 0 (f.1 : E → ℝ))
          (fun s ↦ (measurable_option_elim_cc f.1).comp
            (measurable_cadlagEval_stoppingTime_add hτ s))
          (fun γ ↦ isRightContinuous_cadlagEval_add_cc γ _ f.1) (fun _ _ ↦ hM _)),
      integral_integral_swap (integrable_exp_mul_of_isRightContinuous (Rat.cast_pos.mpr α.2)
          (G := fun γ s ↦ Pcc rts s f.1 (cadlagEval ((τ γ).untopD 0) γ))
          (fun s ↦ (measurable_integral_kernel_cc (κ := huntTransition rts s) f.1).comp
            (measurable_cadlagEval_stoppingTime hτ))
          (fun _ ↦ isRightContinuous_huntTransition_integral_cc rts f.1 _)
          (fun _ _ ↦ abs_integral_prob_le hM))] at hsm
    simp_rw [integral_const_mul] at hsm
    simpa only [show (α.1 : ℝ) = (n : ℝ) + 1 by simp [α], neg_mul] using hsm
  let m1 := measurable_cadlagEval_stoppingTime_add hτ t
  let m0 := measurable_cadlagEval_stoppingTime hτ
  let ν₁ := μB.map (fun γ ↦ cadlagEval ((τ γ).untopD 0 + t) γ)
  let ν₂ := (μB.map (fun γ ↦ cadlagEval ((τ γ).untopD 0) γ)).bind (huntTransition rts t)
  have hν₁ : ν₁ Set.univ = μB Set.univ := by
    rw [Measure.map_apply m1 MeasurableSet.univ, preimage_univ]
  have huniv : ν₁ Set.univ = ν₂ Set.univ := by
    rw [hν₁]; dsimp only [ν₂]
    rw [Measure.bind_apply MeasurableSet.univ (huntTransition rts t).measurable.aemeasurable]
    simp_rw [measure_univ, lintegral_one]; rw [Measure.map_apply m0 MeasurableSet.univ,
      preimage_univ]
  have _ : IsFiniteMeasure ν₁ := ⟨hν₁ ▸ measure_lt_top μB Set.univ⟩
  have _ : IsFiniteMeasure ν₂ := ⟨huniv ▸ measure_lt_top ν₁ Set.univ⟩
  have hA_eq := congr_arg (fun ν : Measure (OnePoint E) ↦ ν A)
    (measure_onePoint_eq_of_integral_core_eq rts huniv fun f ↦ by
      rw [integral_map m1.aemeasurable (measurable_option_elim_cc f.1).aestronglyMeasurable,
        Measure.integral_bind (huntTransition rts t).measurable.aemeasurable
          (integrable_option_elim_cc f.1),
        integral_map m0.aemeasurable
          (measurable_integral_kernel_cc (κ := huntTransition rts t) f.1).aestronglyMeasurable]
      exact hcore_t f)
  dsimp only [ν₁, ν₂] at hA_eq
  rw [Measure.map_apply m1 hA, Measure.bind_apply hA (huntTransition rts t).measurable.aemeasurable,
    lintegral_map (Kernel.measurable_coe (huntTransition rts t) hA) m0] at hA_eq
  dsimp only [μB] at hA_eq; rwa [Measure.restrict_apply (m1 hA), Set.inter_comm] at hA_eq

/-- Simple Markov property of `huntProb rts x` at deterministic times `s, t : ℝ≥0` with respect to
the right-continuous filtration `cadlagRightContFilt E`. -/
theorem huntProb_markov_property (rts : RationalTransitionSemigroup ℰ)
    (x : OnePoint E) (s t : ℝ≥0) {B : Set (CadlagAbsorbedPath E)} {A : Set (OnePoint E)}
    (hB : MeasurableSet[cadlagRightContFilt E s] B) (hA : MeasurableSet[borel (OnePoint E)] A) :
    huntProb rts x (B ∩ cadlagEval (s + t) ⁻¹' A) =
      ∫⁻ γ in B, huntTransition rts t (cadlagEval s γ) A ∂(huntProb rts x) := by
  let τ : CadlagAbsorbedPath E → WithTop ℝ≥0 := fun _ ↦ (s : WithTop ℝ≥0)
  have hτ : IsStoppingTime (cadlagRightContFilt E) τ := fun r ↦ by
    by_cases hsr : s ≤ r
    · rw [show {ω | τ ω ≤ (r : WithTop ℝ≥0)} = Set.univ from
        eq_univ_of_forall fun _ ↦ WithTop.coe_le_coe.mpr hsr]
      exact @MeasurableSet.univ _ (cadlagRightContFilt E r)
    · rw [show {ω | τ ω ≤ (r : WithTop ℝ≥0)} = ∅ from
        eq_empty_of_forall_notMem fun _ h ↦ hsr (WithTop.coe_le_coe.mp h)]
      exact @MeasurableSet.empty _ (cadlagRightContFilt E r)
  have hB' : MeasurableSet[hτ.measurableSpace] B :=
    ⟨by rw [iSup_cadlagRightContFilt_eq]; exact (cadlagRightContFilt E).le s B hB, fun r ↦ by
      by_cases hsr : s ≤ r
      · rw [inter_eq_left.mpr fun _ _ ↦ WithTop.coe_le_coe.mpr hsr]
        exact (cadlagRightContFilt E).mono hsr B hB
      · rw [show B ∩ {ω | τ ω ≤ (r : WithTop ℝ≥0)} = ∅ from
          eq_empty_of_forall_notMem fun _ h ↦ hsr (WithTop.coe_le_coe.mp h.2)]
        exact @MeasurableSet.empty _ (cadlagRightContFilt E r)⟩
  have hsm := huntProb_strong_markov rts x hτ t hB' hA
  rw [show {γ | τ γ < ⊤} = Set.univ from eq_univ_of_forall fun _ ↦ WithTop.coe_lt_top s,
    Set.inter_univ] at hsm
  dsimp only [τ] at hsm; simp_rw [WithTop.untopD_coe] at hsm; exact hsm

/-- Chapman–Kolmogorov semigroup identity for `huntTransition rts`:
`huntTransition rts s ∘ₖ huntTransition rts t = huntTransition rts (s + t)`. -/
theorem huntTransition_chapman_kolmogorov (rts : RationalTransitionSemigroup ℰ) (s t : ℝ≥0) :
    @Kernel.comp (OnePoint E) (OnePoint E) (OnePoint E)
      (borel (OnePoint E)) (borel (OnePoint E)) (borel (OnePoint E))
      (huntTransition rts s) (huntTransition rts t) = huntTransition rts (s + t) := by
  let _ := borel (OnePoint E); let _ := cadlagMeasurableSpace E
  refine Kernel.ext fun x ↦ Measure.ext fun A hA ↦ ?_
  rw [Kernel.comp_apply' _ _ _ hA, huntTransition_apply,
    lintegral_map (Kernel.measurable_coe (huntTransition rts s) hA) (cadlagEval_measurable t)]
  have hm := huntProb_markov_property rts x t s MeasurableSet.univ hA
  rw [Set.univ_inter, Measure.restrict_univ, add_comm t s] at hm
  rw [← hm, huntTransition_apply, Measure.map_apply (cadlagEval_measurable (s + t)) hA]
private noncomputable abbrev symmPair (rts : RationalTransitionSemigroup ℰ)
    (t : ℝ≥0) (f g : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x : E, f x * ∫⁻ y : OnePoint E, extZero g y ∂(huntTransition rts t (OnePoint.some x)) ∂m
private lemma measurable_mul_extZero (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0)
    {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x : E ↦ f x *
      ∫⁻ y : OnePoint E, extZero g y ∂(huntTransition rts t (OnePoint.some x))) := by
  let _ := borel (OnePoint E)
  exact hf.mul ((measurable_extZero hg).lintegral_kernel.comp measurable_onePoint_some)
private lemma symmPair_iSup_left (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0)
    {fn : ℕ → E → ℝ≥0∞} {f g : E → ℝ≥0∞} (hfn_m : ∀ n, Measurable (fn n)) (hg : Measurable g)
    (hmono : ∀ ⦃i j⦄, i ≤ j → ∀ a, fn i a ≤ fn j a) (hsup : ∀ a, f a = ⨆ n, fn n a) :
    symmPair rts t f g = ⨆ n, symmPair rts t (fn n) g := by
  let _ := borel (OnePoint E)
  rw [symmPair, ← lintegral_iSup (fun n ↦ measurable_mul_extZero rts t (hfn_m n) hg)
    (fun _ _ hij x ↦ mul_le_mul' (hmono hij x) le_rfl)]
  exact lintegral_congr fun x ↦ by rw [hsup x, ENNReal.iSup_mul]
private lemma symmPair_iSup_right (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0)
    {gn : ℕ → E → ℝ≥0∞} {f g : E → ℝ≥0∞} (hf : Measurable f) (hgn_m : ∀ n, Measurable (gn n))
    (hmono : ∀ ⦃i j⦄, i ≤ j → ∀ a, gn i a ≤ gn j a) (hsup : ∀ a, g a = ⨆ n, gn n a) :
    symmPair rts t f g = ⨆ n, symmPair rts t f (gn n) := by
  let _ := borel (OnePoint E)
  rw [symmPair, ← lintegral_iSup (fun n ↦ measurable_mul_extZero rts t hf (hgn_m n))
    (fun _ _ hij x ↦ mul_le_mul' le_rfl (lintegral_mono fun y ↦ by
      cases y with | infty => rfl | coe a => exact hmono hij a))]
  exact lintegral_congr fun x ↦ by rw [lintegral_extZero_iSup hgn_m hmono hsup, ENNReal.mul_iSup]
private lemma huntTransition_symm_open_extend (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0)
    {U : Set E} (hU : MeasurableSet U) {h : E → ℝ≥0∞} (hh : Measurable h)
    (hopen : ∀ W : Set E, IsOpen W →
      symmPair rts t ((W ∩ U).indicator 1) h = symmPair rts t h ((W ∩ U).indicator 1))
    (hfin : symmPair rts t (U.indicator 1) h ≠ ∞) {A : Set E} (hA : MeasurableSet A) :
    symmPair rts t ((A ∩ U).indicator 1) h = symmPair rts t h ((A ∩ U).indicator 1) := by
  let _ := borel (OnePoint E)
  let ν₁ := Measure.ofMeasurable (fun S _ ↦ symmPair rts t ((S ∩ U).indicator 1) h)
    (by simp [symmPair]) fun S hSm hdisj ↦ by
      rw [symmPair, ← lintegral_tsum fun i ↦ (measurable_mul_extZero rts t
        (measurable_ind_one ((hSm i).inter hU)) hh).aemeasurable]
      exact lintegral_congr fun _ ↦ by
        rw [Set.iUnion_inter, indicator_iUnion_tsum
          (fun _ _ hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left),
          ENNReal.tsum_mul_right]
  let ν₂ := Measure.ofMeasurable (fun S _ ↦ symmPair rts t h ((S ∩ U).indicator 1))
    (by simp_rw [symmPair, show ∀ y : OnePoint E, extZero ((∅ ∩ U).indicator (1 : E → ℝ≥0∞)) y = 0
      from fun y ↦ by cases y with | infty => rfl | coe _ => simp [extZero_some],
      lintegral_zero, mul_zero, lintegral_zero])
    fun S hSm hdisj ↦ by
      rw [symmPair, ← lintegral_tsum fun i ↦ (measurable_mul_extZero rts t hh
        (measurable_ind_one ((hSm i).inter hU))).aemeasurable]
      refine lintegral_congr fun _ ↦ ?_
      rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun i ↦
        (measurable_extZero (measurable_ind_one ((hSm i).inter hU))).aemeasurable]
      congr 1; exact lintegral_congr fun y ↦ by cases y with
        | infty => simp [extZero_infty]
        | coe a =>
          simp only [extZero_some, Set.iUnion_inter]
          exact indicator_iUnion_tsum
            (fun _ _ hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left) a
  have hν_eq := congr_arg (fun μ : Measure E ↦ μ A) (Measure.ext_of_generateFrom_of_iUnion
    {W : Set E | IsOpen W} (fun _ ↦ Set.univ) BorelSpace.measurable_eq
    (fun _ h₁ _ h₂ _ ↦ h₁.inter h₂) (Set.iUnion_const _) (fun _ ↦ isOpen_univ)
    (fun _ ↦ by rw [Measure.ofMeasurable_apply _ MeasurableSet.univ, Set.univ_inter]; exact hfin)
    fun W hW ↦ by
      rw [Measure.ofMeasurable_apply _ hW.measurableSet,
        Measure.ofMeasurable_apply _ hW.measurableSet]; exact hopen W hW : ν₁ = ν₂)
  rwa [Measure.ofMeasurable_apply _ hA, Measure.ofMeasurable_apply _ hA] at hν_eq
private lemma huntTransition_symm_lift_left (rts : RationalTransitionSemigroup ℰ) (t : ℝ≥0)
    {h k : E → ℝ≥0∞} (hh : Measurable h) (hk : Measurable k)
    (hbase : ∀ S : Set E, MeasurableSet S →
      symmPair rts t (S.indicator 1) h = symmPair rts t h (S.indicator 1)) :
    symmPair rts t k h = symmPair rts t h k := by
  let _ := borel (OnePoint E)
  have hsf : ∀ s : SimpleFunc E ℝ≥0∞, symmPair rts t s h = symmPair rts t h s :=
    fun s ↦ SimpleFunc.induction (fun c S hS ↦ by
      rw [show (SimpleFunc.piecewise S hS (SimpleFunc.const E c) (SimpleFunc.const E 0) :
          E → ℝ≥0∞) = fun a ↦ c * S.indicator 1 a from funext fun a ↦ by
        by_cases ha : a ∈ S <;> simp [SimpleFunc.piecewise_apply, ha]]
      calc symmPair rts t (fun a ↦ c * S.indicator 1 a) h
          = c * symmPair rts t (S.indicator 1) h := by
            rw [symmPair, ← lintegral_const_mul _ (measurable_mul_extZero rts t
              (measurable_ind_one hS) hh)]; exact lintegral_congr fun _ ↦ mul_assoc _ _ _
        _ = c * symmPair rts t h (S.indicator 1) := congr_arg (c * ·) (hbase S hS)
        _ = symmPair rts t h (fun a ↦ c * S.indicator 1 a) := by
            rw [symmPair, ← lintegral_const_mul _ (measurable_mul_extZero rts t hh
              (measurable_ind_one hS))]
            refine lintegral_congr fun _ ↦ ?_
            rw [mul_left_comm, ← lintegral_const_mul _ (measurable_extZero (measurable_ind_one hS))]
            congr 1; exact lintegral_congr fun y ↦ by
              cases y with | infty => simp [extZero_infty] | coe _ => simp [extZero_some])
      (fun s₁ s₂ _ h1 h2 ↦ by
        calc symmPair rts t (s₁ + s₂) h
            = symmPair rts t s₁ h + symmPair rts t s₂ h := by
              rw [symmPair, ← lintegral_add_left (measurable_mul_extZero rts t s₁.measurable hh)]
              exact lintegral_congr fun _ ↦ by simp only [Pi.add_apply, add_mul]
          _ = symmPair rts t h s₁ + symmPair rts t h s₂ := by rw [h1, h2]
          _ = symmPair rts t h (s₁ + s₂) := by
              rw [symmPair, ← lintegral_add_left (measurable_mul_extZero rts t hh s₁.measurable)]
              refine lintegral_congr fun _ ↦ ?_
              rw [← mul_add, ← lintegral_add_left (measurable_extZero s₁.measurable)]
              congr 1; exact lintegral_congr fun y ↦ by
                cases y with | infty => simp [extZero_infty] | coe _ => simp [extZero_some]) s
  let e := SimpleFunc.eapprox k
  rw [symmPair_iSup_left rts t (fun n ↦ (e n).measurable) hh
      (fun _ _ hij a ↦ SimpleFunc.monotone_eapprox k hij a)
      (fun a ↦ (SimpleFunc.iSup_eapprox_apply hk a).symm),
    symmPair_iSup_right rts t hh (fun n ↦ (e n).measurable)
      (fun _ _ hij a ↦ SimpleFunc.monotone_eapprox k hij a)
      (fun a ↦ (SimpleFunc.iSup_eapprox_apply hk a).symm)]
  exact iSup_congr fun n ↦ hsf (e n)

/-- `m`-symmetry of `huntTransition rts t` on `E` (with the cemetery state `∞` vanishing) for
every `t : ℝ≥0` and all measurable `f, g : E → ℝ≥0∞`. -/
theorem huntTransition_symmetric (rts : RationalTransitionSemigroup ℰ)
    (t : ℝ≥0) {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x : E, f x *
        ∫⁻ y : OnePoint E, Option.elim y 0 g ∂(huntTransition rts t (OnePoint.some x)) ∂m =
      ∫⁻ x : E, g x *
        ∫⁻ y : OnePoint E, Option.elim y 0 f ∂(huntTransition rts t (OnePoint.some x)) ∂m := by
  let _ := borel (OnePoint E); have _ : BorelSpace (OnePoint E) := ⟨rfl⟩
  have _ := isMarkovKernel_huntTransition rts
  change symmPair rts t f g = symmPair rts t g f
  let ofR : C_c(E, ℝ) → E → ℝ≥0∞ := fun u a ↦ ENNReal.ofReal (u a)
  have hofR_m : ∀ u, Measurable (ofR u) :=
    fun u ↦ ENNReal.measurable_ofReal.comp u.continuous.measurable
  have hcc : ∀ (f₀ g₀ : C_c(E, ℝ)), (∀ x, 0 ≤ f₀ x) → (∀ x, 0 ≤ g₀ x) →
      symmPair rts t (ofR f₀) (ofR g₀) = symmPair rts t (ofR g₀) (ofR f₀) := fun f₀ g₀ hf₀ hg₀ ↦ by
    obtain ⟨qSeq, hq_gt, hq_tend⟩ := exists_rat_seq_gt t.2
    let tSeq : ℕ → ℝ≥0 := fun n ↦ ⟨((qSeq n).1 : ℝ), (Rat.cast_pos.mpr (qSeq n).2).le⟩
    have ht_tend : Tendsto tSeq atTop (𝓝[Set.Ioi t] t) := tendsto_nhdsWithin_iff.mpr
      ⟨NNReal.tendsto_coe.mp hq_tend, Eventually.of_forall fun n ↦ by exact_mod_cast hq_gt n⟩
    have hlim : ∀ (u v : C_c(E, ℝ)), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) →
        Tendsto (fun n ↦ symmPair rts (tSeq n) (ofR u) (ofR v)) atTop
          (𝓝 (symmPair rts t (ofR u) (ofR v))) := fun u v hu0 hv0 ↦ by
      obtain ⟨Mu, _, hMu⟩ := exists_bound_cc u; obtain ⟨Mv, _, hMv⟩ := exists_bound_cc v
      have hinner : ∀ (s : ℝ≥0) (x : E),
          ∫⁻ y : OnePoint E, extZero (ofR v) y ∂(huntTransition rts s (OnePoint.some x)) =
            ENNReal.ofReal (Pcc rts s v (OnePoint.some x)) := fun s x ↦ by
        rw [show extZero (ofR v) = fun y ↦ ENNReal.ofReal (Option.elim y 0 (v : E → ℝ)) from
          funext fun y ↦ by cases y with
            | infty => rw [extZero_infty, option_elim_infty, ENNReal.ofReal_zero]
            | coe _ => rw [extZero_some, option_elim_some]]
        exact (ofReal_integral_eq_lintegral_ofReal (integrable_option_elim_cc v)
          (Eventually.of_forall fun y ↦ by
            cases y with | infty => exact le_rfl | coe a => exact hv0 a)).symm
      refine tendsto_lintegral_of_dominated_convergence
        ((tsupport (u : E → ℝ)).indicator (fun _ ↦ ENNReal.ofReal Mu * ENNReal.ofReal Mv))
        (fun _ ↦ measurable_mul_extZero rts _ (hofR_m u) (hofR_m v))
        (fun _ ↦ Eventually.of_forall fun x ↦ by
          dsimp only; by_cases hx : x ∈ tsupport (u : E → ℝ)
          · rw [Set.indicator_of_mem hx, hinner]
            exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by
              simpa only [option_elim_some, abs_of_nonneg (hu0 x)] using hMu (OnePoint.some x)))
              (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (abs_integral_prob_le hMv)))
          · rw [show ofR u x = 0 by simp [ofR, image_eq_zero_of_notMem_tsupport hx], zero_mul]
            exact bot_le)
        (by
          rw [lintegral_indicator (isClosed_tsupport (u : E → ℝ)).measurableSet, setLIntegral_const]
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            u.hasCompactSupport.measure_lt_top.ne)
        (Eventually.of_forall fun x ↦ by
          simp_rw [hinner]
          exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp
            (((isRightContinuous_huntTransition_integral_cc rts v (OnePoint.some x) t).tendsto).comp
              ht_tend)) (Or.inr ENNReal.ofReal_ne_top))
    refine tendsto_nhds_unique ((hlim f₀ g₀ hf₀ hg₀).congr fun n ↦ ?_) (hlim g₀ f₀ hg₀ hf₀)
    dsimp only [symmPair, tSeq]; rw [huntTransition_rat rts (qSeq n)]
    exact rts.kernel_symmetric (qSeq n) (hofR_m f₀) (hofR_m g₀)
  have hopen : ∀ (U V : Set E), IsOpen U → IsOpen V →
      symmPair rts t (U.indicator 1) (V.indicator 1) =
        symmPair rts t (V.indicator 1) (U.indicator 1) := fun U V hU hV ↦ by
    obtain ⟨φ, hφ_m, hφ_b, hφ_t⟩ := exists_monotone_cc_of_isOpen hU
    obtain ⟨ψ, hψ_m, hψ_b, hψ_t⟩ := exists_monotone_cc_of_isOpen hV
    have hsup : ∀ (W : Set E) (ξ : ℕ → C_c(E, ℝ)), Monotone ξ →
        (∀ x, Tendsto (fun n ↦ ξ n x) atTop (𝓝 (W.indicator (fun _ ↦ (1 : ℝ)) x))) →
        ∀ x : E, W.indicator (1 : E → ℝ≥0∞) x = ⨆ n, ofR (ξ n) x := fun W ξ hmo ht x ↦ by
      have h1 : Tendsto (fun n ↦ ENNReal.ofReal (ξ n x)) atTop
          (𝓝 (ENNReal.ofReal (W.indicator (fun _ ↦ (1 : ℝ)) x))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (ht x)
      dsimp only [ofR]; rw [← tendsto_nhds_unique h1
        (tendsto_atTop_iSup fun _ _ hij ↦ ENNReal.ofReal_le_ofReal (hmo hij x))]
      by_cases hx : x ∈ W <;> simp [hx]
    have hdbl : ∀ (W₁ W₂ : Set E) (_ : IsOpen W₂) (ξ₁ ξ₂ : ℕ → C_c(E, ℝ)), Monotone ξ₁ →
        Monotone ξ₂ → (∀ x, Tendsto (fun n ↦ ξ₁ n x) atTop (𝓝 (W₁.indicator (fun _ ↦ 1) x))) →
        (∀ x, Tendsto (fun n ↦ ξ₂ n x) atTop (𝓝 (W₂.indicator (fun _ ↦ 1) x))) →
        symmPair rts t (W₁.indicator 1) (W₂.indicator 1) =
          ⨆ n, ⨆ k, symmPair rts t (ofR (ξ₁ n)) (ofR (ξ₂ k)) := fun W₁ W₂ hW₂ ξ₁ ξ₂ m1 m2 t1 t2 ↦ by
      rw [symmPair_iSup_left rts t (fun n ↦ hofR_m (ξ₁ n)) (measurable_ind_one hW₂.measurableSet)
        (fun _ _ hij a ↦ ENNReal.ofReal_le_ofReal (m1 hij a)) (hsup W₁ ξ₁ m1 t1)]
      exact iSup_congr fun n ↦ symmPair_iSup_right rts t (hofR_m (ξ₁ n)) (fun k ↦ hofR_m (ξ₂ k))
        (fun _ _ hij a ↦ ENNReal.ofReal_le_ofReal (m2 hij a)) (hsup W₂ ξ₂ m2 t2)
    rw [hdbl U V hV φ ψ hφ_m hψ_m hφ_t hψ_t, hdbl V U hU ψ φ hψ_m hφ_m hψ_t hφ_t, iSup_comm]
    exact iSup_congr fun k ↦ iSup_congr fun n ↦ hcc (φ n) (ψ k) (fun x ↦ (hφ_b n x).1)
      (fun x ↦ (hψ_b k x).1)
  have hind_le_m : ∀ (U S : Set E), MeasurableSet U → m U < ⊤ →
      symmPair rts t (U.indicator 1) (S.indicator 1) ≠ ∞ := fun U S hU hU_fin ↦
    ne_of_lt (lt_of_le_of_lt ((lintegral_mono fun _ ↦ mul_le_mul' le_rfl
      ((lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun y ↦ by cases y with
        | infty => rw [extZero_infty]; exact bot_le
        | coe a => rw [extZero_some]; by_cases ha : a ∈ S <;> simp [ha]).trans_eq
        (by rw [lintegral_one, measure_univ]))).trans_eq
      (by simp [lintegral_indicator_one hU])) hU_fin)
  have hborel : ∀ (A B : Set E), MeasurableSet A → MeasurableSet B →
      symmPair rts t (A.indicator 1) (B.indicator 1) =
        symmPair rts t (B.indicator 1) (A.indicator 1) := fun A B hA hB ↦ by
    obtain ⟨K, hKc, hKint, hKuniv⟩ := exists_compact_exhaustion (E := E)
    let U : ℕ → Set E := fun n ↦ interior (K (n + 1))
    have hU_fin : ∀ n, m (U n) < ⊤ := fun n ↦
      lt_of_le_of_lt (measure_mono interior_subset) (hKc (n + 1)).measure_lt_top
    have hopen_borel : ∀ (V : Set E), IsOpen V → m V < ⊤ →
        symmPair rts t (V.indicator 1) (B.indicator 1) =
          symmPair rts t (B.indicator 1) (V.indicator 1) := fun V hV hV_fin ↦ by
      simpa only [Set.inter_univ] using (huntTransition_symm_open_extend rts t (U := Set.univ)
        MeasurableSet.univ (h := V.indicator (1 : E → ℝ≥0∞)) (measurable_ind_one hV.measurableSet)
        (fun W hW ↦ by simpa only [Set.inter_univ] using hopen W V hW hV)
        (by rw [hopen Set.univ V isOpen_univ hV]
            exact hind_le_m V Set.univ hV.measurableSet hV_fin) hB).symm
    have hsupA : ∀ x : E, A.indicator (1 : E → ℝ≥0∞) x = ⨆ n, (A ∩ U n).indicator 1 x := fun x ↦ by
      by_cases hx : x ∈ A
      · obtain ⟨n, hn⟩ := mem_iUnion.mp
          ((Set.eq_univ_of_subset (Set.iUnion_mono fun n ↦ hKint n) hKuniv).symm ▸ mem_univ x)
        rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact le_antisymm (le_iSup_of_le n (by simp [U, hx, hn]))
          (iSup_le fun k ↦ by by_cases hk : x ∈ A ∩ U k <;> simp [hk])
      · rw [Set.indicator_of_notMem hx]; symm
        exact le_antisymm (iSup_le fun k ↦ by
          rw [Set.indicator_of_notMem (fun (h : x ∈ A ∩ U k) ↦ hx h.1)]) bot_le
    have hmonoA : ∀ ⦃i j⦄, i ≤ j → ∀ a : E,
        (A ∩ U i).indicator (1 : E → ℝ≥0∞) a ≤ (A ∩ U j).indicator 1 a := fun _ _ hij a ↦
      Set.indicator_le_indicator_of_subset (inter_subset_inter_right A
        (monotone_nat_of_le_succ (fun n ↦ interior_subset.trans (hKint (n + 1))) hij))
        (fun _ ↦ bot_le) a
    have hAU_m : ∀ n, Measurable ((A ∩ U n).indicator (1 : E → ℝ≥0∞)) :=
      fun _ ↦ measurable_ind_one (hA.inter isOpen_interior.measurableSet)
    rw [symmPair_iSup_left rts t hAU_m (measurable_ind_one hB) hmonoA hsupA,
      symmPair_iSup_right rts t (measurable_ind_one hB) hAU_m hmonoA hsupA]
    exact iSup_congr fun n ↦ huntTransition_symm_open_extend rts t isOpen_interior.measurableSet
      (measurable_ind_one hB) (fun W hW ↦ hopen_borel (W ∩ U n) (hW.inter isOpen_interior)
        (lt_of_le_of_lt (measure_mono inter_subset_right) (hU_fin n)))
      (hind_le_m (U n) B isOpen_interior.measurableSet (hU_fin n)) hA
  exact huntTransition_symm_lift_left rts t hg hf fun S hS ↦
    (huntTransition_symm_lift_left rts t (measurable_ind_one hS) hg
      (fun T hT ↦ hborel T S hT hS)).symm

end PaperLib.ProbabilityTheory.SymmetricDirichletForm
