module

public import PaperLib.Probability.StatisticalMechanics.DirectedPolymer.Basic
public import PaperLib.Probability.StatisticalMechanics.DirectedPolymer.Concentration

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Directed Polymers: Inverse-Temperature Monotonicity and Kernel Concentration

Inverse-temperature monotonicity of `β ↦ 𝔼[log W_n(ω, x)]` and `β ↦ p(β; x)` on `[0, ∞)`,
critical-point characterizations, and the Markov-kernel Liu–Watbled concentration bridge.

## Main declarations
- `PaperLib.ProbabilityTheory.antitoneOn_integral_log_normalizedPartitionFn`,
  `PaperLib.ProbabilityTheory.antitoneOn_quenchedFreeEnergy`,
  `PaperLib.ProbabilityTheory.isVeryStrongDisorder_of_le`,
  `PaperLib.ProbabilityTheory.quenchedFreeEnergy_eq_zero_of_lt_veryStrongCriticalBeta`,
  `PaperLib.ProbabilityTheory.isVeryStrongDisorder_of_veryStrongCriticalBeta_lt`,
  `PaperLib.ProbabilityTheory.veryStrongCriticalBeta_lt_iff_exists_rat` (and `_of_right` variants)
- `PaperLib.ProbabilityTheory.measureReal_abs_sub_log_normalizedPartitionFn_ge_le`,
  `PaperLib.ProbabilityTheory.normalizedPartitionFn_liuWatbled_concentration`,
  `PaperLib.ProbabilityTheory.normalizedPartitionFn_liuWatbled_concentration_piecewise`,
  `PaperLib.ProbabilityTheory.normalizedPartitionFn_liuWatbled_concentration_of_right`,
  `PaperLib.ProbabilityTheory.normalizedPartitionFn_liuWatbled_concentration_piecewise_of_right`
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### Finite-path expansion of the normalized partition function -/

section FinitePathBridge

private lemma sum_mul_exp_pos {ι : Type*} (S : Finset ι) {w : ι → ℝ}
    (hw_nn : ∀ γ ∈ S, 0 ≤ w γ) (hw_sum : ∑ γ ∈ S, w γ = 1) (f : ι → ℝ) :
    0 < ∑ γ ∈ S, w γ * Real.exp (f γ) := by
  have ⟨γ₀, hγ₀, hpos⟩ : ∃ γ ∈ S, 0 < w γ := by
    by_contra h; push Not at h
    linarith [Finset.sum_eq_zero fun γ hγ ↦ le_antisymm (h γ hγ) (hw_nn γ hγ)]
  exact lt_of_lt_of_le (mul_pos hpos (Real.exp_pos (f γ₀))) (Finset.single_le_sum
    (f := fun γ ↦ w γ * Real.exp (f γ))
    (fun γ hγ ↦ mul_nonneg (hw_nn γ hγ) (Real.exp_nonneg _)) hγ₀)

private lemma exists_finset_prefix_support {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] {κ : Kernel V V} [IsMarkovKernel κ]
    (hκ : HasFiniteStepSupport κ) (x : V) (n : ℕ) :
    ∃ W : Finset (Fin (n + 1) → V), TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
      ((fun (p : ℕ → V) (i : Fin (n + 1)) ↦ p i.1) ⁻¹' (W : Set _)ᶜ) = 0 := by
  classical
  induction n with
  | zero =>
    refine ⟨{fun _ : Fin 1 ↦ x}, measure_mono_null (t := {p : ℕ → V | ¬p 0 = x})
      (fun p hp (h : p 0 = x) ↦ hp (by
        rw [Finset.coe_singleton, Set.mem_singleton_iff]; ext i; rw [Fin.eq_zero i]; exact h))
      (ae_iff.mp (TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) x))⟩
  | succ n ih =>
    obtain ⟨W, hWnull⟩ := ih; choose S hSnull using (hasFiniteStepSupport_iff κ).mp hκ
    let pref : (ℕ → V) → Fin (n + 1) → V := fun p i ↦ p i.1
    refine ⟨W.biUnion fun w ↦ (S (w (Fin.last n))).image (Fin.snoc w),
      measure_mono_null (t := (pref ⁻¹' (W : Set _)ᶜ) ∪ ⋃ w ∈ W,
        (pref ⁻¹' {w} ∩ (fun p : ℕ → V ↦ p (n + 1)) ⁻¹' (S (w (Fin.last n)) : Set V)ᶜ))
      (fun p hp ↦ if hw : pref p ∈ W then Or.inr (by
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_compl_iff, Finset.mem_coe]
        exact ⟨pref p, hw, rfl, fun hs ↦ hp (Finset.mem_biUnion.mpr ⟨pref p, hw,
          Finset.mem_image.mpr ⟨p (n + 1), by simpa [pref] using hs,
            funext (Fin.lastCases (by simp [pref]) fun j ↦ by simp [pref])⟩⟩)⟩) else Or.inl hw)
      (measure_union_null hWnull ((measure_biUnion_null_iff (Finset.countable_toSet W)).mpr
        fun w _ ↦ ?_))⟩
    change TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
      ((fun p ↦ (pref p, p (n + 1))) ⁻¹' ({w} ×ˢ (S (w (Fin.last n)) : Set V)ᶜ)) = 0
    have hpm : Measurable pref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    rw [← Measure.map_apply (hpm.prodMk (measurable_pi_apply (n + 1)))
        (.prod (measurableSet_singleton w) MeasurableSet.of_discrete),
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) κ n,
      Measure.compProd_apply_prod (measurableSet_singleton w) MeasurableSet.of_discrete,
      setLIntegral_congr_fun (measurableSet_singleton w) (fun u hu ↦ by
        rw [Set.mem_singleton_iff.mp hu, Kernel.comap_apply, hSnull]), lintegral_zero]

private lemma exists_finitePath_expansion {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] [Countable V] {κ : Kernel V V} [IsMarkovKernel κ]
    (hκ : HasFiniteStepSupport κ) (x : V) (n : ℕ) :
    ∃ (S : Finset (Fin n → V)) (w : (Fin n → V) → ℝ),
      (∀ γ ∈ S, 0 ≤ w γ) ∧ ∑ γ ∈ S, w γ = 1 ∧ ∀ (ν : Measure ℝ) (β : ℝ) (ω : PolymerEnv V),
        Real.log (normalizedPartitionFn κ ν β n ω x) =
          finitePathLogPartition S w β ω - (n : ℝ) * envLogMGF ν β := by
  classical
  set P := TauCeti.Probability.markovChainLaw (Measure.dirac x) κ
  obtain ⟨W, hWnull⟩ := exists_finset_prefix_support hκ x n
  let tail : (ℕ → V) → Fin n → V := fun p i ↦ p (i.1 + 1)
  let S : Finset (Fin n → V) := W.image fun u (i : Fin n) ↦ u i.succ
  let w : (Fin n → V) → ℝ := fun γ ↦ P.real (tail ⁻¹' {γ})
  let C : (Fin n → V) → Set (ℕ → V) := fun γ ↦ tail ⁻¹' {γ}
  have hCm : ∀ γ ∈ S, MeasurableSet (C γ) := fun γ _ ↦ (measurableSet_singleton γ).preimage
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1))
  have hU : P (⋃ γ ∈ S, C γ)ᶜ = 0 := by
    rw [show (⋃ γ ∈ S, C γ)ᶜ = tail ⁻¹' (S : Set _)ᶜ by ext; simp [C]]
    exact measure_mono_null (t := (fun (p : ℕ → V) (i : Fin (n + 1)) ↦ p i.1) ⁻¹' (W : Set _)ᶜ)
      (fun p hp hw ↦ hp (Finset.mem_image.mpr ⟨fun i ↦ p i.1, hw, rfl⟩)) hWnull
  have hpart : ∀ (F : (ℕ → V) → ℝ) (v : (Fin n → V) → ℝ),
      (∀ γ ∈ S, Set.EqOn F (fun _ ↦ v γ) (C γ)) → ∫ p, F p ∂P = ∑ γ ∈ S, w γ * v γ := by
    intro F v hv
    have hae : F =ᵐ[P] (⋃ γ ∈ S, C γ).indicator F := by
      filter_upwards [compl_mem_ae_iff.mpr hU] with p hp
      rw [Set.indicator_of_mem (by simpa using hp)]
    rw [integral_congr_ae hae, integral_indicator (Finset.measurableSet_biUnion S hCm),
      integral_biUnion_finset S hCm (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
        hne (h1.symm.trans h2)) fun γ hγ ↦ (integrableOn_const (C := v γ)
          (hs := measure_ne_top _ _)).congr_fun (hv γ hγ).symm (hCm γ hγ)]
    exact Finset.sum_congr rfl fun γ hγ ↦ by
      rw [setIntegral_congr_fun (hCm γ hγ) (hv γ hγ), setIntegral_const, smul_eq_mul]
  have hw_sum : ∑ γ ∈ S, w γ = 1 := by
    simpa [integral_const, probReal_univ] using
      (hpart (fun _ ↦ 1) (fun _ ↦ 1) fun _ _ _ _ ↦ rfl).symm
  refine ⟨S, w, fun _ _ ↦ measureReal_nonneg, hw_sum, fun ν β ω ↦ ?_⟩
  have hW_eq : normalizedPartitionFn κ ν β n ω x =
      (∑ γ ∈ S, w γ * Real.exp (β * ∑ i : Fin n, ω (i.1 + 1) (γ i))) *
        Real.exp (-((n : ℝ) * envLogMGF ν β)) := by
    rw [normalizedPartitionFn_def, restrictedPartitionFn_def]; simp_rw [Set.indicator_univ]
    rw [hpart _ (fun γ ↦ Real.exp (β * (∑ i : Fin n, ω (i.1 + 1) (γ i)) -
        (n : ℝ) * envLogMGF ν β)) fun γ _ p hp ↦ by
      dsimp only; rw [show ∑ i : Fin n, ω (i.1 + 1) (γ i) = ∑ i ∈ Finset.Icc 1 n, ω i (p i) from
        Finset.sum_bij (fun (i : Fin n) _ ↦ i.1 + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_of_lt i.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
          (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _,
            by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩)
          fun i _ ↦ congrArg (ω (i.1 + 1)) (congrFun hp i).symm], Finset.sum_mul]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [hW_eq, Real.log_mul (sum_mul_exp_pos S (fun _ _ ↦ measureReal_nonneg) hw_sum _).ne'
    (Real.exp_pos _).ne', Real.log_exp, finitePathLogPartition_def, sub_eq_add_neg]

end FinitePathBridge

/-! ### Inverse-temperature monotonicity and critical-point properties -/

section Monotonicity

private lemma measurePreserving_projFinset {V : Type*} (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (n : ℕ) (T : Finset V) :
    MeasurePreserving (fun (ω : PolymerEnv V) (p : Fin n × T) ↦ ω (p.1.1 + 1) p.2.1)
      (polymerEnvMeasure V ν) (Measure.pi (fun _ : Fin n × T ↦ ν)) := by
  let p₁ : PolymerEnv V → (Fin n → V → ℝ) := fun ω i ↦ ω (i.1 + 1)
  let p₂ : (Fin n → V → ℝ) → (Fin n × T → ℝ) := fun y p ↦ y p.1 p.2.1
  have h1m : Measurable p₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i.1 + 1)
  have h2m : Measurable p₂ :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.2.1).comp (measurable_pi_apply p.1)
  refine ⟨h2m.comp h1m, ?_⟩; change (polymerEnvMeasure V ν).map (p₂ ∘ p₁) = _
  rw [← Measure.map_map h2m h1m, polymerEnvMeasure_def, Measure.map_infinitePi_infinitePi_of_inj
    (fun _ _ h ↦ Fin.ext (Nat.succ.inj h)), Measure.infinitePi_eq_pi]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm; rw [Measure.map_apply h2m (MeasurableSet.univ_pi hs)]
  let r : (V → ℝ) → (T → ℝ) := fun ξ u ↦ ξ u.1
  have hrm : Measurable r := measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1
  rw [show p₂ ⁻¹' Set.univ.pi s = Set.univ.pi (fun i : Fin n ↦
        r ⁻¹' Set.univ.pi (fun u : T ↦ s (i, u))) by ext y; simp [p₂, r], Measure.pi_pi,
    Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.map_apply hrm (MeasurableSet.univ_pi fun u ↦ hs (i, u)),
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : V ↦ ν) Subtype.val_injective,
        Measure.infinitePi_eq_pi, Measure.pi_pi], Fintype.prod_prod_type]

private lemma measurePreserving_update_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (j : ι) :
    MeasurePreserving (fun p : ℝ × (ι → ℝ) ↦ Function.update p.2 j p.1)
      (ν.prod (Measure.pi (fun _ : ι ↦ ν))) (Measure.pi (fun _ : ι ↦ ν)) := by
  have hmeas : Measurable (fun p : ℝ × (ι → ℝ) ↦ Function.update p.2 j p.1) :=
    measurable_pi_iff.mpr fun i ↦ by
      by_cases hij : i = j
      · subst hij; simpa using measurable_fst
      · simp only [Function.update_of_ne hij]; exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hmeas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    show (fun p : ℝ × (ι → ℝ) ↦ Function.update p.2 j p.1) ⁻¹' Set.univ.pi s =
      s j ×ˢ Set.univ.pi (Function.update s j Set.univ) by
      ext ⟨a, x⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      refine ⟨fun h ↦ ⟨by simpa using h j, fun i ↦ ?_⟩, fun ⟨ha, hx⟩ i ↦ ?_⟩
      · by_cases hij : i = j
        · subst hij; simp
        · simpa [Function.update_of_ne hij] using h i
      · by_cases hij : i = j
        · subst hij; simpa using ha
        · simpa [Function.update_of_ne hij] using hx i,
    Measure.prod_prod, Measure.pi_pi,
    show ∏ i : ι, ν (Function.update s j Set.univ i) = ∏ i ∈ Finset.univ.erase j, ν (s i) by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [Function.update_self, measure_univ, one_mul]
      exact Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  exact Finset.mul_prod_erase Finset.univ (fun i ↦ ν (s i)) (Finset.mem_univ j)

private lemma hasDerivAt_envLogMGF_and_zero_mean {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) :
    HasDerivAt (envLogMGF ν) (deriv (envLogMGF ν) β) β ∧
      Integrable (fun r : ℝ ↦ (r - deriv (envLogMGF ν) β) * Real.exp (β * r)) ν ∧
      ∫ r, (r - deriv (envLogMGF ν) β) * Real.exp (β * r) ∂ν = 0 := by
  obtain ⟨a, ha, hνa⟩ := (hasRightExpMoments_iff ν).mp hν
  have hmem : β ∈ interior (integrableExpSet (id : ℝ → ℝ) ν) :=
    hν.mem_interior_integrableExpSet hβ
  have heq_cgf : envLogMGF ν = cgf (id : ℝ → ℝ) ν := funext (envLogMGF_eq_cgf ν)
  have hc : 0 < a / 2 := half_pos ha
  have hrexp : Integrable (fun r : ℝ ↦ r * Real.exp (β * r)) ν := by
    have hdom : Integrable (fun r : ℝ ↦
        (a / 2)⁻¹ * (Real.exp ((β + a / 2) * r) + Real.exp ((β - a / 2) * r))) ν :=
      ((hνa (β + a / 2) (by linarith)).add (hνa (β - a / 2) (by linarith))).const_mul (a / 2)⁻¹
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun r ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have habs : |r| ≤ (a / 2)⁻¹ * (Real.exp ((a / 2) * r) + Real.exp (-(a / 2) * r)) := by
      have h1 : (a / 2) * |r| ≤ Real.exp ((a / 2) * r) + Real.exp (-(a / 2) * r) := by
        rcases le_total 0 r with hr | hr
        · rw [abs_of_nonneg hr]
          linarith [Real.add_one_le_exp ((a / 2) * r), Real.exp_nonneg (-(a / 2) * r)]
        · rw [abs_of_nonpos hr, show (a / 2) * (-r) = -(a / 2) * r by ring]
          linarith [Real.add_one_le_exp (-(a / 2) * r), Real.exp_nonneg ((a / 2) * r)]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    refine (mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)).trans_eq ?_
    rw [mul_assoc, add_mul, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> congr 1 <;> ring
  have hνβ := hν.integrable_exp_of_nonneg hβ
  refine ⟨heq_cgf ▸ (analyticAt_cgf hmem).differentiableAt.hasDerivAt,
    (hrexp.sub (hνβ.const_mul (deriv (envLogMGF ν) β))).congr
      (Eventually.of_forall fun r ↦ by simp [Pi.sub_apply, sub_mul]), ?_⟩
  simp_rw [sub_mul]
  rw [integral_sub hrexp (hνβ.const_mul _), integral_const_mul,
    show deriv (envLogMGF ν) β = (∫ r, r * Real.exp (β * r) ∂ν) / (∫ r, Real.exp (β * r) ∂ν) by
      rw [heq_cgf]; simpa [mgf] using deriv_cgf hmem,
    div_mul_cancel₀ _ (integral_exp_mul_pos_of_nonneg hν hβ).ne', sub_self]

private noncomputable def finGibbsSite {α : Type*} [DecidableEq α] {n : ℕ}
    (S : Finset (Fin n → α)) (w : (Fin n → α) → ℝ) (β : ℝ) (i : Fin n) (v : α)
    (x : Fin n × α → ℝ) : ℝ :=
  (∑ γ ∈ S.filter (fun γ ↦ γ i = v), w γ * Real.exp (β * ∑ j : Fin n, x (j, γ j))) /
    ∑ γ ∈ S, w γ * Real.exp (β * ∑ j : Fin n, x (j, γ j))

private lemma integral_finGibbsSite_sub_mean_nonpos {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : HasRightExpMoments ν)
    (S : Finset (Fin n → α)) {w : (Fin n → α) → ℝ} (hw_nn : ∀ γ ∈ S, 0 ≤ w γ)
    (hw_sum : ∑ γ ∈ S, w γ = 1) {β : ℝ} (hβ : 0 ≤ β) (i : Fin n) (v : α)
    (hQ_m : Measurable (fun x : Fin n × α → ℝ ↦
      finGibbsSite S w β i v x * (x (i, v) - deriv (envLogMGF ν) β)))
    (hQ_int : Integrable (fun x : Fin n × α → ℝ ↦
      finGibbsSite S w β i v x * (x (i, v) - deriv (envLogMGF ν) β))
      (Measure.pi (fun _ : Fin n × α ↦ ν))) :
    ∫ x, finGibbsSite S w β i v x * (x (i, v) - deriv (envLogMGF ν) β)
      ∂(Measure.pi (fun _ : Fin n × α ↦ ν)) ≤ 0 := by
  let μ_ι : Measure (Fin n × α → ℝ) := Measure.pi (fun _ : Fin n × α ↦ ν)
  let m : ℝ := deriv (envLogMGF ν) β
  obtain ⟨_, hsub_int, hzero⟩ := hasDerivAt_envLogMGF_and_zero_mean hν hβ
  have hmp := measurePreserving_update_pi (ι := Fin n × α) ν (i, v)
  have hmap := integral_map (μ := ν.prod μ_ι) hmp.measurable.aemeasurable hQ_m.aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [show ∫ x, finGibbsSite S w β i v x * (x (i, v) - m) ∂μ_ι = ∫ p : ℝ × (Fin n × α → ℝ),
      finGibbsSite S w β i v (Function.update p.2 (i, v) p.1) * (p.1 - m) ∂(ν.prod μ_ι) by
      simpa [m, Function.update_self] using hmap, integral_prod_symm _ (by
      simpa [m, Function.comp_def, Function.update_self] using
        hmp.integrable_comp_of_integrable hQ_int)]
  refine integral_nonpos fun x ↦ ?_
  change ∫ r, finGibbsSite S w β i v (Function.update x (i, v) r) * (r - m) ∂ν ≤ 0
  let A : ℝ := ∑ γ ∈ S.filter (fun γ ↦ γ i = v),
    w γ * Real.exp (β * ∑ j ∈ Finset.univ.erase i, x (j, γ j))
  let B : ℝ := ∑ γ ∈ S.filter (fun γ ↦ γ i ≠ v), w γ * Real.exp (β * ∑ j : Fin n, x (j, γ j))
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun γ hγ ↦
    mul_nonneg (hw_nn γ (Finset.mem_filter.mp hγ).1) (Real.exp_nonneg _)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun γ hγ ↦
    mul_nonneg (hw_nn γ (Finset.mem_filter.mp hγ).1) (Real.exp_nonneg _)
  have hS₁ : ∀ r : ℝ, ∑ γ ∈ S.filter (fun γ ↦ γ i = v), w γ * Real.exp (β * ∑ j : Fin n,
      Function.update x (i, v) r (j, γ j)) = A * Real.exp (β * r) := fun r ↦ by
    dsimp [A]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hrest : ∑ j ∈ Finset.univ.erase i, Function.update x (i, v) r (j, γ j) =
        ∑ j ∈ Finset.univ.erase i, x (j, γ j) := Finset.sum_congr rfl fun j hj ↦
      Function.update_of_ne (fun h ↦ Finset.ne_of_mem_erase hj (congrArg Prod.fst h)) _ _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), (Finset.mem_filter.mp hγ).2,
      Function.update_self, hrest, mul_add, Real.exp_add]; ring
  have hS₂ : ∀ r : ℝ, ∑ γ ∈ S.filter (fun γ ↦ γ i ≠ v), w γ * Real.exp (β * ∑ j : Fin n,
      Function.update x (i, v) r (j, γ j)) = B := fun r ↦
    Finset.sum_congr rfl fun γ hγ ↦ congrArg (w γ * ·) (congrArg Real.exp (congrArg (β * ·)
      (Finset.sum_congr rfl fun j _ ↦ Function.update_of_ne (fun h ↦ by
        have hj : j = i := congrArg Prod.fst h
        subst hj; exact (Finset.mem_filter.mp hγ).2 (congrArg Prod.snd h)) _ _)))
  have hZ : ∀ r : ℝ, ∑ γ ∈ S, w γ * Real.exp (β * ∑ j : Fin n, Function.update x (i, v) r (j, γ j))
      = A * Real.exp (β * r) + B := fun r ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun γ ↦ γ i = v), hS₁ r, hS₂ r]
  have hZ_pos : ∀ r : ℝ, 0 < A * Real.exp (β * r) + B := fun r ↦
    hZ r ▸ sum_mul_exp_pos S hw_nn hw_sum _
  let g : ℝ → ℝ := fun r ↦ A / (A * Real.exp (β * r) + B)
  have hg_anti : Antitone g := fun r₁ r₂ hr ↦ div_le_div_of_nonneg_left hA_nn (hZ_pos r₁)
    (add_le_add (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hβ)) hA_nn) le_rfl)
  simp_rw [show ∀ r : ℝ, finGibbsSite S w β i v (Function.update x (i, v) r) * (r - m) =
      g r * Real.exp (β * r) * (r - m) from fun r ↦ by
    dsimp [finGibbsSite, g]; rw [hS₁ r, hZ r]; ring]
  have hlhs_int : Integrable (fun r : ℝ ↦ g r * Real.exp (β * r) * (r - m)) ν :=
    ((integrable_id_of_hasRightExpMoments hν).abs.add (integrable_const |m|)).mono'
      (((measurable_const.div ((measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul measurable_id))).add measurable_const)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id))).mul
        (measurable_id.sub_const m)).aestronglyMeasurable (Eventually.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (div_nonneg hA_nn (hZ_pos r).le) (Real.exp_nonneg _))]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (show A / (A * Real.exp (β * r) + B) * Real.exp (β * r) ≤ 1 by
            rw [div_mul_eq_mul_div, div_le_one (hZ_pos r)]; linarith)).trans (abs_sub r m))
  refine (integral_mono hlhs_int (hsub_int.const_mul (g m)) fun r ↦ ?_).trans_eq
    (by rw [integral_const_mul, hzero, mul_zero])
  have hcheb : (g r - g m) * (r - m) ≤ 0 := by
    rcases le_total r m with hrm | hmr
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hg_anti hrm)) (sub_nonpos.mpr hrm)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hg_anti hmr)) (sub_nonneg.mpr hmr)
  linarith [mul_nonpos_of_nonpos_of_nonneg hcheb (Real.exp_nonneg (β * r))]

private lemma antitoneOn_integral_finLogPart_sub {α : Type*} [Fintype α]
    {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : HasRightExpMoments ν)
    (S : Finset (Fin n → α)) {w : (Fin n → α) → ℝ} (hw_nn : ∀ γ ∈ S, 0 ≤ w γ)
    (hw_sum : ∑ γ ∈ S, w γ = 1) (hL_int : ∀ β : ℝ, Integrable (fun x : Fin n × α → ℝ ↦
      Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ j : Fin n, x (j, γ j))))
      (Measure.pi (fun _ : Fin n × α ↦ ν))) :
    AntitoneOn (fun β ↦ (∫ x, Real.log (∑ γ ∈ S, w γ * Real.exp (β * ∑ j : Fin n, x (j, γ j)))
      ∂(Measure.pi (fun _ : Fin n × α ↦ ν))) - (n : ℝ) * envLogMGF ν β) (Set.Ici 0) := by
  classical
  let μ_ι : Measure (Fin n × α → ℝ) := Measure.pi (fun _ : Fin n × α ↦ ν)
  let H : (Fin n → α) → (Fin n × α → ℝ) → ℝ := fun γ x ↦ ∑ j : Fin n, x (j, γ j)
  let Z : ℝ → (Fin n × α → ℝ) → ℝ := fun β x ↦ ∑ γ ∈ S, w γ * Real.exp (β * H γ x)
  let L' : ℝ → (Fin n × α → ℝ) → ℝ := fun β x ↦
    (∑ γ ∈ S, w γ * H γ x * Real.exp (β * H γ x)) / Z β x
  have hZ_pos : ∀ β x, 0 < Z β x := fun β x ↦ sum_mul_exp_pos S hw_nn hw_sum fun γ ↦ β * H γ x
  have hH_m : ∀ γ, Measurable (H γ) := fun γ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply (j, γ j)
  have hL'_m : ∀ β, Measurable (L' β) := fun β ↦ (Finset.measurable_sum S fun γ _ ↦
    (measurable_const.mul (hH_m γ)).mul (Real.measurable_exp.comp (measurable_const.mul (hH_m γ))))
    |>.div (Finset.measurable_sum S fun γ _ ↦
      measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (hH_m γ))))
  have hcoord : ∀ p : Fin n × α, Integrable (fun x : Fin n × α → ℝ ↦ |x p|) μ_ι := fun p ↦
    (measurePreserving_eval (fun _ : Fin n × α ↦ ν) p).integrable_comp_of_integrable
      (integrable_id_of_hasRightExpMoments hν).abs
  let bound : (Fin n × α → ℝ) → ℝ := fun x ↦ ∑ γ ∈ S, ∑ j : Fin n, |x (j, γ j)|
  have hbound_int : Integrable bound μ_ι :=
    integrable_finsetSum S fun γ _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hcoord (j, γ j)
  have hnorm_le : ∀ (β : ℝ) (x : Fin n × α → ℝ), ‖L' β x‖ ≤ bound x := fun β x ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hZ_pos β x)]
    calc |∑ γ ∈ S, w γ * H γ x * Real.exp (β * H γ x)| / Z β x
        ≤ (∑ γ ∈ S, |w γ * H γ x * Real.exp (β * H γ x)|) / Z β x :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hZ_pos β x).le
      _ ≤ (∑ γ ∈ S, Z β x * |H γ x|) / Z β x :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun γ hγ ↦ by
            rw [show w γ * H γ x * Real.exp (β * H γ x) = (w γ * Real.exp (β * H γ x)) * H γ x by
              ring, abs_mul, abs_of_nonneg (mul_nonneg (hw_nn γ hγ) (Real.exp_nonneg _))]
            exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
              (f := fun u ↦ w u * Real.exp (β * H u x))
              (fun u hu ↦ mul_nonneg (hw_nn u hu) (Real.exp_nonneg _)) hγ) (abs_nonneg _))
            (hZ_pos β x).le
      _ = ∑ γ ∈ S, |H γ x| := by rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (hZ_pos β x).ne']
      _ ≤ bound x := Finset.sum_le_sum fun γ _ ↦ Finset.abs_sum_le_sum_abs _ _
  have hf_deriv : ∀ β : ℝ, 0 ≤ β → HasDerivAt
      (fun b ↦ (∫ x, Real.log (Z b x) ∂μ_ι) - (n : ℝ) * envLogMGF ν b)
      ((∫ x, L' β x ∂μ_ι) - (n : ℝ) * deriv (envLogMGF ν) β) β := fun β hβ ↦
    ((hasDerivAt_integral_of_dominated_loc_of_deriv_le Filter.univ_mem
      (Eventually.of_forall fun b ↦ (hL_int b).aestronglyMeasurable) (hL_int β)
      (hL'_m β).aestronglyMeasurable (Eventually.of_forall fun x b _ ↦ hnorm_le b x) hbound_int
      (Eventually.of_forall fun x b _ ↦ (HasDerivAt.fun_sum fun γ _ ↦ by
        have h1 : HasDerivAt (fun t ↦ Real.exp (t * H γ x)) (Real.exp (b * H γ x) * H γ x) b := by
          simpa using ((hasDerivAt_id b).mul_const (H γ x)).exp
        convert h1.const_mul (w γ) using 1; ring).log (hZ_pos b x).ne')).2).sub
      ((hasDerivAt_envLogMGF_and_zero_mean hν hβ).1.const_mul (n : ℝ))
  refine antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
    (fun β hβ ↦ (hf_deriv β hβ).continuousAt.continuousWithinAt)
    (fun β hβ ↦ (hf_deriv β (interior_subset hβ)).differentiableAt.differentiableWithinAt)
    fun β hβ_int ↦ ?_
  have hβ0 : 0 ≤ β := interior_subset hβ_int
  rw [(hf_deriv β hβ0).deriv]
  let m : ℝ := deriv (envLogMGF ν) β
  have hP_sum : ∀ (i : Fin n) (x : Fin n × α → ℝ), ∑ v : α, finGibbsSite S w β i v x = 1 :=
    fun i x ↦ by
      dsimp [finGibbsSite]; rw [← Finset.sum_div, Finset.sum_fiberwise_of_maps_to (s := S)
        (t := Finset.univ) (g := fun γ ↦ γ i) (fun _ _ ↦ Finset.mem_univ _),
        div_self (hZ_pos β x).ne']
  have hdecomp : ∀ x, L' β x - (n : ℝ) * m =
      ∑ i : Fin n, ∑ v : α, finGibbsSite S w β i v x * (x (i, v) - m) := fun x ↦ by
    have hsum_v : ∀ i : Fin n, ∑ v : α, finGibbsSite S w β i v x * (x (i, v) - m) =
        (∑ γ ∈ S, w γ * x (i, γ i) * Real.exp (β * H γ x)) / Z β x - m := fun i ↦ by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP_sum i x, one_mul]
      congr 1; dsimp [finGibbsSite]; simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
      rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.univ) (g := fun γ ↦ γ i)
        (fun _ _ ↦ Finset.mem_univ _) (fun γ ↦ w γ * x (i, γ i) * Real.exp (β * H γ x))]
      refine Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2]; ring
    simp_rw [hsum_v, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div]
    congr 1; dsimp [L', H]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  have hQ_m : ∀ (i : Fin n) (v : α),
      Measurable (fun x ↦ finGibbsSite S w β i v x * (x (i, v) - m)) := fun i v ↦
    ((Finset.measurable_sum _ fun γ _ ↦
        measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (hH_m γ)))).div
      (Finset.measurable_sum _ fun γ _ ↦
        measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (hH_m γ))))).mul
      ((measurable_id.sub_const m).comp (measurable_pi_apply (i, v)))
  have hQ_int : ∀ (i : Fin n) (v : α),
      Integrable (fun x ↦ finGibbsSite S w β i v x * (x (i, v) - m)) μ_ι := fun i v ↦
    ((hcoord (i, v)).add (integrable_const |m|)).mono' (hQ_m i v).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have hPnn : 0 ≤ finGibbsSite S w β i v x := div_nonneg (Finset.sum_nonneg fun γ hγ ↦
          mul_nonneg (hw_nn γ (Finset.mem_filter.mp hγ).1) (Real.exp_nonneg _)) (hZ_pos β x).le
        have hle1 : finGibbsSite S w β i v x ≤ 1 := (div_le_one (hZ_pos β x)).mpr
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun γ hγ _ ↦
            mul_nonneg (hw_nn γ hγ) (Real.exp_nonneg _))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hPnn]
        exact (mul_le_of_le_one_left (abs_nonneg _) hle1).trans (abs_sub _ _))
  rw [show (∫ x, L' β x ∂μ_ι) - (n : ℝ) * m = ∫ x, (L' β x - (n : ℝ) * m) ∂μ_ι by
      rw [integral_sub (hbound_int.mono' (hL'_m β).aestronglyMeasurable
        (Eventually.of_forall (hnorm_le β))) (integrable_const _),
        integral_const, probReal_univ, one_smul]]
  simp_rw [hdecomp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun v _ ↦ hQ_int i v]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun v _ ↦ hQ_int i v]
  exact Finset.sum_nonpos fun v _ ↦
    integral_finGibbsSite_sub_mean_nonpos hν S hw_nn hw_sum hβ0 i v (hQ_m i v) (hQ_int i v)

section PublicMonotonicity

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
variable {κ : Kernel V V} [IsMarkovKernel κ] {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **Finite-volume inverse-temperature monotonicity** under `HasRightExpMoments ν`:
`β ↦ 𝔼[log W_n(ω, x)]` is antitone on `[0, ∞)`. -/
theorem antitoneOn_integral_log_normalizedPartitionFn_of_right (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) (n : ℕ) (x : V) :
    AntitoneOn
      (fun β ↦ ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν))
      (Set.Ici 0) := by
  classical
  obtain ⟨S, w, hw_nn, hw_sum, hlog⟩ := exists_finitePath_expansion hκ x n
  let T : Finset V := S.biUnion fun γ ↦ Finset.univ.image γ
  let lift : {γ // γ ∈ S} → (Fin n → T) := fun γ j ↦
    ⟨γ.1 j, Finset.mem_biUnion.mpr ⟨γ.1, γ.2, Finset.mem_image_of_mem γ.1 (Finset.mem_univ j)⟩⟩
  have hlift_inj : Function.Injective lift := fun a b h ↦
    Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun h j))
  let S' : Finset (Fin n → T) := S.attach.image lift
  let w' : (Fin n → T) → ℝ := fun γ ↦ w fun j ↦ (γ j).1
  have hw'_nn : ∀ γ ∈ S', 0 ≤ w' γ := fun γ hγ ↦
    let ⟨u, _, hu⟩ := Finset.mem_image.mp hγ; hu ▸ hw_nn u.1 u.2
  have hw'_sum : ∑ γ ∈ S', w' γ = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
    simpa [w', lift] using (Finset.sum_attach S w).trans hw_sum
  have hmp := measurePreserving_projFinset (V := V) ν n T
  let g : ℝ → (Fin n × T → ℝ) → ℝ := fun β y ↦
    Real.log (∑ γ ∈ S', w' γ * Real.exp (β * ∑ j : Fin n, y (j, γ j)))
  have hgm : ∀ β, Measurable (g β) := fun β ↦ Real.measurable_log.comp (Finset.measurable_sum S'
    fun γ _ ↦ measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply (j, γ j)))))
  have hcomp : ∀ β ω, finitePathLogPartition S w β ω = g β (fun p ↦ ω (p.1.1 + 1) p.2.1) :=
    fun β ω ↦ by
      dsimp [g]; rw [finitePathLogPartition_def, Finset.sum_image (fun _ _ _ _ h ↦ hlift_inj h)]
      congr 1; simpa [w', lift] using (Finset.sum_attach S (fun γ ↦
        w γ * Real.exp (β * ∑ j : Fin n, ω (j.1 + 1) (γ j)))).symm
  have habs_int : Integrable (fun r : ℝ ↦ |r|) ν := (integrable_id_of_hasRightExpMoments hν).abs
  have hF_int : ∀ β, Integrable (finitePathLogPartition S w β) (polymerEnvMeasure V ν) := fun β ↦ by
    rw [polymerEnvMeasure_def]
    exact integrable_finitePathLogPartition_of_abs habs_int S hw_nn hw_sum β
  have hL_int : ∀ β, Integrable (g β) (Measure.pi (fun _ : Fin n × T ↦ ν)) := fun β ↦ by
    rw [← hmp.map_eq]
    exact (integrable_map_measure (hgm β).aestronglyMeasurable hmp.measurable.aemeasurable).mpr
      (by simpa only [Function.comp_def, ← hcomp β] using hF_int β)
  have heq : ∀ β : ℝ, ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν) =
      (∫ y, g β y ∂(Measure.pi (fun _ : Fin n × T ↦ ν))) - (n : ℝ) * envLogMGF ν β := fun β ↦ by
    simp_rw [hlog ν β]
    rw [integral_sub (hF_int β) (integrable_const _), integral_const, probReal_univ, one_smul]
    congr 1; simp_rw [hcomp β]
    have hmap := integral_map (μ := polymerEnvMeasure V ν) hmp.measurable.aemeasurable
      (hgm β).aestronglyMeasurable
    rw [hmp.map_eq] at hmap; exact hmap.symm
  simpa only [heq] using antitoneOn_integral_finLogPart_sub hν S' hw'_nn hw'_sum hL_int

/-- **Finite-volume inverse-temperature monotonicity**: `β ↦ 𝔼[log W_n(ω, x)]` is antitone on
`[0, ∞)`. -/
theorem antitoneOn_integral_log_normalizedPartitionFn (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) (n : ℕ) (x : V) :
    AntitoneOn
      (fun β ↦ ∫ ω, Real.log (normalizedPartitionFn κ ν β n ω x) ∂(polymerEnvMeasure V ν))
      (Set.Ici 0) :=
  antitoneOn_integral_log_normalizedPartitionFn_of_right hκ hν.hasRightExpMoments n x

/-- **Quenched free energy monotonicity** under `HasRightExpMoments ν`:
`β ↦ quenchedFreeEnergy κ ν β x` is antitone on `[0, ∞)`. -/
theorem antitoneOn_quenchedFreeEnergy_of_right (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) (x : V) :
    AntitoneOn (fun β ↦ quenchedFreeEnergy κ ν β x) (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hle; dsimp only; rw [quenchedFreeEnergy_def, quenchedFreeEnergy_def]
  have hlow : ∀ᶠ n : ℕ in atTop, β₂ * ∫ r, r ∂ν - envLogMGF ν β₂ ≤
      (n : ℝ)⁻¹ * ∫ ω, Real.log (normalizedPartitionFn κ ν β₂ n ω x) ∂(polymerEnvMeasure V ν) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← mul_le_mul_iff_right₀ hn_pos, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
    exact (integrable_and_bounds_log_normalizedPartitionFn_of_nonneg hκ hν hβ₂ n x).2.1
  exact limsup_le_limsup (Eventually.of_forall fun n ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_integral_log_normalizedPartitionFn_of_right hκ hν n x hβ₁ hβ₂ hle)
      (inv_nonneg.mpr (Nat.cast_nonneg n)))
    ⟨_, fun _ ha ↦ let ⟨_, h1, h2⟩ := (hlow.and ha).exists; h1.trans h2⟩
    ⟨0, eventually_map.mpr (Eventually.of_forall fun n ↦ mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr (Nat.cast_nonneg n))
      (integrable_and_bounds_log_normalizedPartitionFn_of_nonneg hκ hν hβ₁ n x).2.2)⟩

/-- **Quenched free energy monotonicity**: `β ↦ quenchedFreeEnergy κ ν β x` is antitone on
`[0, ∞)`. -/
theorem antitoneOn_quenchedFreeEnergy (hκ : HasFiniteStepSupport κ) (hν : HasAllExpMoments ν)
    (x : V) : AntitoneOn (fun β ↦ quenchedFreeEnergy κ ν β x) (Set.Ici 0) :=
  antitoneOn_quenchedFreeEnergy_of_right hκ hν.hasRightExpMoments x

/-- Very strong disorder is upward-closed on `[0, ∞)` under `HasRightExpMoments ν`. -/
theorem isVeryStrongDisorder_of_le_of_right (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hle : β₁ ≤ β₂) {x : V}
    (hvsd : IsVeryStrongDisorder κ ν β₁ x) : IsVeryStrongDisorder κ ν β₂ x :=
  (isVeryStrongDisorder_iff κ ν β₂ x).mpr (lt_of_le_of_lt
    (antitoneOn_quenchedFreeEnergy_of_right hκ hν x hβ₁ (hβ₁.trans hle) hle)
    ((isVeryStrongDisorder_iff κ ν β₁ x).mp hvsd))

/-- Very strong disorder is upward-closed on `[0, ∞)`: `0 ≤ β₁ ≤ β₂` and very strong disorder at
`β₁` imply very strong disorder at `β₂`. -/
theorem isVeryStrongDisorder_of_le (hκ : HasFiniteStepSupport κ) (hν : HasAllExpMoments ν)
    {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hle : β₁ ≤ β₂) {x : V}
    (hvsd : IsVeryStrongDisorder κ ν β₁ x) : IsVeryStrongDisorder κ ν β₂ x :=
  isVeryStrongDisorder_of_le_of_right hκ hν.hasRightExpMoments hβ₁ hle hvsd

/-- Below `veryStrongCriticalBeta κ ν x`, the quenched free energy vanishes on
`[0, veryStrongCriticalBeta κ ν x)` under `HasRightExpMoments ν`. -/
theorem quenchedFreeEnergy_eq_zero_of_lt_veryStrongCriticalBeta_of_right
    (hκ : HasFiniteStepSupport κ) (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) {x : V}
    (hlt : β < veryStrongCriticalBeta κ ν x) : quenchedFreeEnergy κ ν β x = 0 :=
  le_antisymm (quenchedFreeEnergy_nonpos_of_nonneg hκ hν hβ x) (le_of_not_gt fun hneg ↦
    not_le_of_gt hlt (veryStrongCriticalBeta_le_of_isVeryStrongDisorder κ ν hβ
      ((isVeryStrongDisorder_iff κ ν β x).mpr hneg)))

/-- Below `veryStrongCriticalBeta κ ν x`, the quenched free energy vanishes on
`[0, veryStrongCriticalBeta κ ν x)`. -/
theorem quenchedFreeEnergy_eq_zero_of_lt_veryStrongCriticalBeta (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) {x : V}
    (hlt : β < veryStrongCriticalBeta κ ν x) : quenchedFreeEnergy κ ν β x = 0 :=
  quenchedFreeEnergy_eq_zero_of_lt_veryStrongCriticalBeta_of_right hκ hν.hasRightExpMoments hβ hlt

/-- Above `veryStrongCriticalBeta κ ν x`, very strong disorder holds under `HasRightExpMoments ν`
whenever `{β ≥ 0 | IsVeryStrongDisorder κ ν β x}` is nonempty. -/
theorem isVeryStrongDisorder_of_veryStrongCriticalBeta_lt_of_right (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {β : ℝ} {x : V}
    (hne : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ IsVeryStrongDisorder κ ν β₀ x)
    (hlt : veryStrongCriticalBeta κ ν x < β) : IsVeryStrongDisorder κ ν β x := by
  have hbdd : BddBelow {b : ℝ | 0 ≤ b ∧ IsVeryStrongDisorder κ ν b x} := ⟨0, fun _ hb ↦ hb.1⟩
  rw [veryStrongCriticalBeta_def, csInf_lt_iff hbdd hne] at hlt
  obtain ⟨b, ⟨hb0, hb_vsd⟩, hb_lt⟩ := hlt
  exact isVeryStrongDisorder_of_le_of_right hκ hν hb0 hb_lt.le hb_vsd

/-- Above `veryStrongCriticalBeta κ ν x`, very strong disorder holds whenever the very strong
disorder set `{β ≥ 0 | IsVeryStrongDisorder κ ν β x}` is nonempty. -/
theorem isVeryStrongDisorder_of_veryStrongCriticalBeta_lt (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) {β : ℝ} {x : V}
    (hne : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ IsVeryStrongDisorder κ ν β₀ x)
    (hlt : veryStrongCriticalBeta κ ν x < β) : IsVeryStrongDisorder κ ν β x :=
  isVeryStrongDisorder_of_veryStrongCriticalBeta_lt_of_right hκ hν.hasRightExpMoments hne hlt

/-- Rational-witness characterization of `veryStrongCriticalBeta κ ν x < t` under
`HasRightExpMoments ν` whenever `{β ≥ 0 | IsVeryStrongDisorder κ ν β x}` is nonempty. -/
theorem veryStrongCriticalBeta_lt_iff_exists_rat_of_right (hκ : HasFiniteStepSupport κ)
    (hν : HasRightExpMoments ν) {x : V}
    (hne : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ IsVeryStrongDisorder κ ν β₀ x) (t : ℝ) :
    veryStrongCriticalBeta κ ν x < t ↔
      ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < t ∧ IsVeryStrongDisorder κ ν (q : ℝ) x := by
  constructor
  · intro hlt
    have hbdd : BddBelow {b : ℝ | 0 ≤ b ∧ IsVeryStrongDisorder κ ν b x} := ⟨0, fun _ hb ↦ hb.1⟩
    rw [veryStrongCriticalBeta_def, csInf_lt_iff hbdd hne] at hlt
    obtain ⟨b, ⟨hb0, hb_vsd⟩, hb_lt⟩ := hlt
    obtain ⟨q, hbq, hqt⟩ := exists_rat_btwn hb_lt
    exact ⟨q, Rat.cast_nonneg.mp (hb0.trans hbq.le), hqt,
      isVeryStrongDisorder_of_le_of_right hκ hν hb0 hbq.le hb_vsd⟩
  · rintro ⟨q, hq0, hqt, hvsd⟩
    exact lt_of_le_of_lt
      (veryStrongCriticalBeta_le_of_isVeryStrongDisorder κ ν (Rat.cast_nonneg.mpr hq0) hvsd) hqt

/-- Rational-witness characterization of `veryStrongCriticalBeta κ ν x < t` whenever the very
strong disorder set `{β ≥ 0 | IsVeryStrongDisorder κ ν β x}` is nonempty. -/
theorem veryStrongCriticalBeta_lt_iff_exists_rat (hκ : HasFiniteStepSupport κ)
    (hν : HasAllExpMoments ν) {x : V}
    (hne : ∃ β₀ : ℝ, 0 ≤ β₀ ∧ IsVeryStrongDisorder κ ν β₀ x) (t : ℝ) :
    veryStrongCriticalBeta κ ν x < t ↔
      ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) < t ∧ IsVeryStrongDisorder κ ν (q : ℝ) x :=
  veryStrongCriticalBeta_lt_iff_exists_rat_of_right hκ hν.hasRightExpMoments hne t

end PublicMonotonicity
end Monotonicity

/-! ### Markov-kernel Liu–Watbled concentration bridge -/

section KernelConcentration

private lemma set_abs_sub_log_normalizedPartitionFn_eq
    {V : Type*} [MeasurableSpace V]
    {κ : Kernel V V} [IsMarkovKernel κ] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {β : ℝ} {x : V} {n : ℕ} (hn : 1 ≤ n) (ε : ℝ)
    {S : Finset (Fin n → V)} {w : (Fin n → V) → ℝ}
    (hF_int : Integrable (finitePathLogPartition S w β) (polymerEnvMeasure V ν))
    (hlog : ∀ ω : PolymerEnv V, Real.log (normalizedPartitionFn κ ν β n ω x) =
      finitePathLogPartition S w β ω - (n : ℝ) * envLogMGF ν β) :
    {ω | ε ≤ |(n : ℝ)⁻¹ * Real.log (normalizedPartitionFn κ ν β n ω x) -
      (n : ℝ)⁻¹ * ∫ ω', Real.log (normalizedPartitionFn κ ν β n ω' x)
        ∂(polymerEnvMeasure V ν)|} =
    {ω | (n : ℝ) * ε ≤ |finitePathLogPartition S w β ω -
      ∫ ω', finitePathLogPartition S w β ω' ∂(polymerEnvMeasure V ν)|} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  ext ω; simp only [Set.mem_ofPred_eq, hlog]
  rw [integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul,
    ← mul_sub, show finitePathLogPartition S w β ω - (n : ℝ) * envLogMGF ν β -
      ((∫ ω', finitePathLogPartition S w β ω' ∂(polymerEnvMeasure V ν)) -
        (n : ℝ) * envLogMGF ν β) =
      finitePathLogPartition S w β ω -
        ∫ ω', finitePathLogPartition S w β ω' ∂(polymerEnvMeasure V ν) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hn_pos), le_inv_mul_iff₀ hn_pos]

/-- **One-sided Liu–Watbled concentration for Markov-kernel directed polymers** (existential
uniform constant): under `HasRightExpMoments ν` and `0 ≤ β`, there exists `c > 0`, depending solely
on `ν` and `β` (independent of `V`, `κ`, `x`, `n`, and `ε`), giving the two-sided exponential tail
bound on `n⁻¹ log W_n(ω, x)`. -/
theorem normalizedPartitionFn_liuWatbled_concentration_of_right
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
        (κ : Kernel V V) [IsMarkovKernel κ], HasFiniteStepSupport κ →
        ∀ (x : V) (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε →
        (polymerEnvMeasure V ν).real
          {ω | ε ≤ |(n : ℝ)⁻¹ * Real.log (normalizedPartitionFn κ ν β n ω x) -
            (n : ℝ)⁻¹ * ∫ ω', Real.log (normalizedPartitionFn κ ν β n ω' x)
              ∂(polymerEnvMeasure V ν)|} ≤
          2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) := by
  obtain ⟨a, ha, hνa⟩ := (hasRightExpMoments_iff ν).mp hν
  obtain ⟨c, hc, hbound⟩ := exists_liuWatbled_concentration_of_right ha hνa hβ
  have habs_int : Integrable (fun r : ℝ ↦ |r|) ν := (integrable_id_of_hasRightExpMoments hν).abs
  refine ⟨c, hc, fun {V} _ _ _ κ _ hκ x n hn ε hε ↦ ?_⟩
  obtain ⟨S, w, hw_nn, hw_sum, hlog⟩ := exists_finitePath_expansion hκ x n
  have hF_int : Integrable (finitePathLogPartition S w β) (polymerEnvMeasure V ν) := by
    rw [polymerEnvMeasure_def]
    exact integrable_finitePathLogPartition_of_abs habs_int S hw_nn hw_sum β
  rw [set_abs_sub_log_normalizedPartitionFn_eq hn ε hF_int (hlog ν β), polymerEnvMeasure_def]
  exact hbound n hn S w hw_nn hw_sum ε hε

/-- **One-sided Liu–Watbled concentration for Markov-kernel directed polymers** (piecewise Gaussian
and exponential tail form) under `HasRightExpMoments ν` and `0 ≤ β`. -/
theorem normalizedPartitionFn_liuWatbled_concentration_piecewise_of_right
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : HasRightExpMoments ν) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
        (κ : Kernel V V) [IsMarkovKernel κ], HasFiniteStepSupport κ →
        ∀ (x : V) (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε →
        (polymerEnvMeasure V ν).real
          {ω | ε ≤ |(n : ℝ)⁻¹ * Real.log (normalizedPartitionFn κ ν β n ω x) -
            (n : ℝ)⁻¹ * ∫ ω', Real.log (normalizedPartitionFn κ ν β n ω' x)
              ∂(polymerEnvMeasure V ν)|} ≤
          if ε ≤ 1 then 2 * Real.exp (-(n : ℝ) * c * ε ^ 2)
          else 2 * Real.exp (-(n : ℝ) * c * ε) := by
  obtain ⟨c, hc, hbound⟩ := normalizedPartitionFn_liuWatbled_concentration_of_right hν hβ
  refine ⟨c, hc, fun κ _ hκ x n hn ε hε ↦ (hbound κ hκ x n hn ε hε).trans_eq ?_⟩
  split_ifs with h1
  · rw [min_eq_left (by nlinarith)]
  · rw [min_eq_right (by nlinarith)]

/-- **Liu–Watbled concentration for Markov-kernel directed polymers** (explicit uniform constant):
for any countable discrete `V`, finite-step-support Markov kernel `κ`, exponential-moment law `ν`,
`β : ℝ`, `x : V`, `n ≥ 1`, and `ε > 0`,
`ℙ(|n⁻¹ log W_n(ω, x) - n⁻¹ 𝔼[log W_n(ω, x)]| ≥ ε) ≤ 2 exp(-n * c * min (ε^2) ε)` with
`c = liuWatbledConstant ν β`. -/
theorem measureReal_abs_sub_log_normalizedPartitionFn_ge_le
    {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
    {κ : Kernel V V} [IsMarkovKernel κ] (hκ : HasFiniteStepSupport κ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : HasAllExpMoments ν)
    (β : ℝ) (x : V) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (polymerEnvMeasure V ν).real
      {ω | ε ≤ |(n : ℝ)⁻¹ * Real.log (normalizedPartitionFn κ ν β n ω x) -
        (n : ℝ)⁻¹ * ∫ ω', Real.log (normalizedPartitionFn κ ν β n ω' x)
          ∂(polymerEnvMeasure V ν)|} ≤
      2 * Real.exp (-(n : ℝ) * liuWatbledConstant ν β * min (ε ^ 2) ε) := by
  obtain ⟨S, w, hw_nn, hw_sum, hlog⟩ := exists_finitePath_expansion hκ x n
  have hν_all := (hasAllExpMoments_iff ν).mp hν
  have hF_int : Integrable (finitePathLogPartition S w β) (polymerEnvMeasure V ν) := by
    rw [polymerEnvMeasure_def]; exact integrable_finitePathLogPartition hν_all S hw_nn hw_sum β
  rw [set_abs_sub_log_normalizedPartitionFn_eq hn ε hF_int (hlog ν β), polymerEnvMeasure_def]
  exact measureReal_abs_sub_finitePathLogPartition_ge_le hν_all hn S hw_nn hw_sum β hε

/-- **Liu–Watbled concentration for Markov-kernel directed polymers** (existential uniform
constant): there exists `c > 0`, depending solely on `ν` and `β` (independent of `V`, `κ`, `x`,
`n`, and `ε`), giving the two-sided exponential tail bound on `n⁻¹ log W_n(ω, x)`. -/
theorem normalizedPartitionFn_liuWatbled_concentration
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : HasAllExpMoments ν) (β : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
        (κ : Kernel V V) [IsMarkovKernel κ], HasFiniteStepSupport κ →
        ∀ (x : V) (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε →
        (polymerEnvMeasure V ν).real
          {ω | ε ≤ |(n : ℝ)⁻¹ * Real.log (normalizedPartitionFn κ ν β n ω x) -
            (n : ℝ)⁻¹ * ∫ ω', Real.log (normalizedPartitionFn κ ν β n ω' x)
              ∂(polymerEnvMeasure V ν)|} ≤
          2 * Real.exp (-(n : ℝ) * c * min (ε ^ 2) ε) :=
  ⟨liuWatbledConstant ν β, liuWatbledConstant_pos ν β, fun _ _ hκ x _ hn _ hε ↦
    measureReal_abs_sub_log_normalizedPartitionFn_ge_le hκ hν β x hn hε⟩

/-- **Liu–Watbled concentration for Markov-kernel directed polymers** (piecewise Gaussian /
exponential tail form): there exists `c > 0`, depending solely on `ν` and `β`, bounding
`ℙ(|n⁻¹ log W_n(ω, x) - n⁻¹ 𝔼[log W_n(ω, x)]| ≥ ε)` by `2 exp(-n c ε^2)` for `0 < ε ≤ 1` and by
`2 exp(-n c ε)` for `ε > 1`. -/
theorem normalizedPartitionFn_liuWatbled_concentration_piecewise
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : HasAllExpMoments ν) (β : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Countable V]
        (κ : Kernel V V) [IsMarkovKernel κ], HasFiniteStepSupport κ →
        ∀ (x : V) (n : ℕ), 1 ≤ n → ∀ ε : ℝ, 0 < ε →
        (polymerEnvMeasure V ν).real
          {ω | ε ≤ |(n : ℝ)⁻¹ * Real.log (normalizedPartitionFn κ ν β n ω x) -
            (n : ℝ)⁻¹ * ∫ ω', Real.log (normalizedPartitionFn κ ν β n ω' x)
              ∂(polymerEnvMeasure V ν)|} ≤
          if ε ≤ 1 then 2 * Real.exp (-(n : ℝ) * c * ε ^ 2)
          else 2 * Real.exp (-(n : ℝ) * c * ε) := by
  obtain ⟨c, hc, hbound⟩ := normalizedPartitionFn_liuWatbled_concentration hν β
  refine ⟨c, hc, fun κ _ hκ x n hn ε hε ↦ (hbound κ hκ x n hn ε hε).trans_eq ?_⟩
  split_ifs with h1
  · rw [min_eq_left (by nlinarith)]
  · rw [min_eq_right (by nlinarith)]

end KernelConcentration

end PaperLib.ProbabilityTheory
