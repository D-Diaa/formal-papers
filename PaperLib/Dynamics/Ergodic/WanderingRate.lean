module

public import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
public import PaperLib.Dynamics.Ergodic.HopfDecomposition
public import PaperLib.Dynamics.Ergodic.MaximalLargeDeviations.TransferOperator
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.Probability.HasLaw

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Wandering Rates, Maharam's Recurrence Theorem, and Strong Distributional Convergence

This module develops foundational tools of infinite ergodic theory under standard Lean axioms on
$\sigma$-finite and general measure spaces $(X, \mathcal{B}, m)$: $\sigma$-finite Radon–Nikodym
transfer operators, Maharam's recurrence theorem, first return layers and Perron–Frobenius
wandering-rate representations, uniform sweeping observables, separated wandering rates across
dynamically separated partitions, and strong distributional convergence with Slutsky rescaling.

## Main declarations

- `MeasureTheory.isTransferOperator_transferOperator_of_sigmaFinite`: transfer-operator duality on
  $\sigma$-finite measure spaces.
- `MeasureTheory.MeasurePreserving.conservative_of_iUnion_preimage_ae_univ`: Maharam's recurrence
  theorem from a finite-measure sweep-out set.
- `MeasureTheory.firstReturnLayer`, `MeasureTheory.measure_firstReturnLayer_eq`,
  `MeasureTheory.Conservative.tendsto_measure_firstReturnLayer_atTop`,
  `MeasureTheory.wanderingRate`, `MeasureTheory.wanderingRate_eq_setIntegral_sum_transferOperator`:
  first return layers, tail-measure identity, conservative decay, and wandering-rate integral.
- `MeasureTheory.IsUniformlySweeping`, `MeasureTheory.DynamicallySeparates`,
  `MeasureTheory.separatedWanderingRate`, `MeasureTheory.separatedWanderingRate_eq_add_sum`,
  `MeasureTheory.separatedWanderingRate_eq_add_sum_setIntegral`: uniform sweeping observables and
  one-sided wandering-rate decomposition.
- `MeasureTheory.TendstoStronglyInDistribution`,
  `MeasureTheory.TendstoStronglyInDistribution.tendstoInDistribution_of_absolutelyContinuous`,
  `MeasureTheory.TendstoStronglyInDistribution.continuous_comp`,
  `MeasureTheory.TendstoStronglyInDistribution.const_mul_of_tendsto`,
  `MeasureTheory.TendstoStronglyInDistribution.rescale_of_tendsto_div`: strong distributional
  convergence and asymptotic rescaling.
- `MeasureTheory.wanderingRate_not_uniformBoolMeasure_singleton_true`,
  `MeasureTheory.isUniformlySweeping_not_uniformBoolMeasure_singleton_true`,
  `MeasureTheory.dynamicallySeparates_int_add_one_zero`,
  `MeasureTheory.tendstoStronglyInDistribution_inv_succ_uniformBoolMeasure`: concrete witnesses.
-/

public section

open Filter Function ProbabilityTheory Set PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Sigma-Finite Perron–Frobenius Transfer Operator -/

section SigmaFiniteTransfer

variable {X : Type*} [MeasurableSpace X]

private lemma sigmaFinite_transferOperator_posPart_duality {f : X → X} {μ : Measure X}
    [SigmaFinite μ] (hmp : MeasurePreserving f μ μ) {ψ : X → ℝ} (hψ : Integrable ψ μ)
    (hψ_nonneg : ∀ y, 0 ≤ ψ y) :
    Integrable
      (fun x ↦ (((μ.withDensity (fun y ↦ ENNReal.ofReal (ψ y))).map f).rnDeriv μ x).toReal) μ ∧
      ∀ g : X → ℝ, MemLp g ∞ μ →
        ∫ x, g x *
          (((μ.withDensity (fun y ↦ ENNReal.ofReal (ψ y))).map f).rnDeriv μ x).toReal ∂μ =
          ∫ y, g (f y) * ψ y ∂μ := by
  let w : X → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ψ y)
  let ν : Measure X := (μ.withDensity w).map f
  have hw_meas : AEMeasurable w μ := hψ.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hw_lt : ∀ᵐ y ∂μ, w y < ∞ := Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ y, w y ∂μ
        ≤ ∫⁻ y, ‖ψ y‖ₑ ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hψ_nonneg y)]
      _ < ∞ := hψ.hasFiniteIntegral
  have hν_ac : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ ?_
    rw [Measure.map_apply hmp.measurable hs, withDensity_apply _ (hmp.measurable hs)]
    have hpre : μ (f ⁻¹' s) = 0 := by rw [hmp.measure_preimage hs.nullMeasurableSet, hμs]
    exact setLIntegral_measure_zero (f ⁻¹' s) w hpre
  have hu_int : Integrable (fun x ↦ (ν.rnDeriv μ x).toReal) μ :=
    integrableOn_univ.mp (Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν Set.univ))
  refine ⟨hu_int, fun g hg ↦ ?_⟩
  have hg_map : AEStronglyMeasurable g ν := hg.aestronglyMeasurable.mono_ac hν_ac
  have h1 : ∫ x, g x * (ν.rnDeriv μ x).toReal ∂μ = ∫ x, g x ∂ν := by
    have h_eq : (fun x ↦ (ν.rnDeriv μ x).toReal • g x) =
        fun x ↦ g x * (ν.rnDeriv μ x).toReal := by
      ext x; rw [smul_eq_mul, mul_comm]
    rw [← h_eq, ← integral_withDensity_eq_integral_toReal_smul
      (Measure.measurable_rnDeriv ν μ) (Measure.rnDeriv_lt_top ν μ),
      Measure.withDensity_rnDeriv_eq ν μ hν_ac]
  have h2 : ∫ x, g x ∂ν = ∫ y, g (f y) ∂(μ.withDensity w) :=
    integral_map hmp.measurable.aemeasurable hg_map
  have h3 : ∫ y, g (f y) ∂(μ.withDensity w) = ∫ y, g (f y) * ψ y ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ hw_meas hw_lt]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [w, smul_eq_mul, ENNReal.toReal_ofReal (hψ_nonneg y)]
    ring
  exact h1.trans (h2.trans h3)

/-- On any $\sigma$-finite measure space, the canonical Radon–Nikodym operator
`MeasureTheory.transferOperator` satisfies the $L^1$–$L^\infty$ transfer-operator duality for
any measure-preserving transformation $f$. -/
theorem isTransferOperator_transferOperator_of_sigmaFinite {f : X → X} {μ : Measure X}
    [SigmaFinite μ] (hmp : MeasurePreserving f μ μ) :
    IsTransferOperator f μ (transferOperator f μ) := by
  rw [isTransferOperator_def]
  intro φ hφ
  let φp : X → ℝ := fun y ↦ max (φ y) 0
  let φm : X → ℝ := fun y ↦ max (-φ y) 0
  have hφp_int : Integrable φp μ := hφ.sup (integrable_zero X ℝ μ)
  have hφm_int : Integrable φm μ := hφ.neg.sup (integrable_zero X ℝ μ)
  have hp := sigmaFinite_transferOperator_posPart_duality hmp hφp_int (fun _ ↦ le_max_right _ _)
  have hm := sigmaFinite_transferOperator_posPart_duality hmp hφm_int (fun _ ↦ le_max_right _ _)
  refine ⟨(hp.1.sub hm.1).congr (ae_of_all _ fun x ↦ (transferOperator_def f μ φ x).symm),
    fun g hg ↦ ?_⟩
  have hgf : MemLp (g ∘ f) ∞ μ := hg.comp_measurePreserving hmp
  have hmul_p : Integrable (fun x ↦ g x *
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (φp y))).map f).rnDeriv μ x).toReal) μ :=
    memLp_one_iff_integrable.mp (hg.mul (memLp_one_iff_integrable.mpr hp.1))
  have hmul_m : Integrable (fun x ↦ g x *
      (((μ.withDensity (fun y ↦ ENNReal.ofReal (φm y))).map f).rnDeriv μ x).toReal) μ :=
    memLp_one_iff_integrable.mp (hg.mul (memLp_one_iff_integrable.mpr hm.1))
  have hrhs_p : Integrable (fun y ↦ g (f y) * φp y) μ :=
    memLp_one_iff_integrable.mp (hgf.mul (memLp_one_iff_integrable.mpr hφp_int))
  have hrhs_m : Integrable (fun y ↦ g (f y) * φm y) μ :=
    memLp_one_iff_integrable.mp (hgf.mul (memLp_one_iff_integrable.mpr hφm_int))
  have hlhs_eq : ∫ x, g x * transferOperator f μ φ x ∂μ =
      ∫ x, g x * (((μ.withDensity (fun y ↦ ENNReal.ofReal (φp y))).map f).rnDeriv μ x).toReal ∂μ -
      ∫ x, g x *
        (((μ.withDensity (fun y ↦ ENNReal.ofReal (φm y))).map f).rnDeriv μ x).toReal ∂μ := by
    rw [← integral_sub hmul_p hmul_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [transferOperator_def, mul_sub]
  have hrhs_eq : ∫ y, g (f y) * φ y ∂μ =
      ∫ y, g (f y) * φp y ∂μ - ∫ y, g (f y) * φm y ∂μ := by
    rw [← integral_sub hrhs_p hrhs_m]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    rcases le_total 0 (φ y) with hy | hy
    · simp [φp, φm, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]
    · simp [φp, φm, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]
  rw [hlhs_eq, hrhs_eq, hp.2 g hg, hm.2 g hg]

end SigmaFiniteTransfer

/-! ### 2. Maharam's Recurrence Theorem -/

section MaharamShellSet

variable {X : Type*}

private def maharamShell (τ : X → X) (M : Set X) : ℕ → Set X
  | 0 => M
  | n + 1 => τ ⁻¹' maharamShell τ M n \ M

private lemma maharamShell_eq_inter_avoidingUpTo (τ : X → X) (M : Set X) (n : ℕ) :
    maharamShell τ M n = τ^[n] ⁻¹' M ∩ avoidingUpTo τ M n := by
  induction n with
  | zero => simp [maharamShell]
  | succ n ih =>
    ext x
    simp only [maharamShell, ih, avoidingUpTo_succ, Function.iterate_succ, Set.preimage_comp,
      Set.mem_sdiff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto

private lemma pairwiseDisjoint_maharamShell (τ : X → X) (M : Set X) :
    Set.PairwiseDisjoint Set.univ (maharamShell τ M) := by
  intro i _ j _ hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rw [maharamShell_eq_inter_avoidingUpTo] at hxi hxj
    exact (mem_avoidingUpTo_iff.mp hxj.2) i hlt hxi.1
  · exact (hij rfl).elim
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rw [maharamShell_eq_inter_avoidingUpTo] at hxi hxj
    exact (mem_avoidingUpTo_iff.mp hxi.2) j hgt hxj.1

private lemma iUnion_maharamShell_eq (τ : X → X) (M : Set X) :
    (⋃ n : ℕ, maharamShell τ M n) = ⋃ n : ℕ, τ^[n] ⁻¹' M := by
  classical
  refine Set.Subset.antisymm (Set.iUnion_mono fun n ↦ ?_) fun x hx ↦ ?_
  · rw [maharamShell_eq_inter_avoidingUpTo]
    exact Set.inter_subset_left
  · rw [Set.mem_iUnion] at hx ⊢
    refine ⟨Nat.find hx, ?_⟩
    rw [maharamShell_eq_inter_avoidingUpTo, Set.mem_inter_iff, mem_avoidingUpTo_iff]
    exact ⟨Nat.find_spec hx, fun k hk ↦ Nat.find_min hx hk⟩

private lemma preimage_maharamShell_eq_union (τ : X → X) (M : Set X) (n : ℕ) :
    τ ⁻¹' maharamShell τ M n = maharamShell τ M (n + 1) ∪ (M ∩ τ ⁻¹' maharamShell τ M n) := by
  ext x
  simp only [maharamShell, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage]
  by_cases hx : x ∈ M <;> simp [hx]

private lemma preimage_orbitSweep_eq_diff_of_isWanderingSet {τ : X → X} {W : Set X}
    (hW : IsWanderingSet τ W) :
    τ ⁻¹' orbitSweep τ W = orbitSweep τ W \ W := by
  ext x
  simp only [orbitSweep_def, Set.preimage_iUnion, Set.mem_sdiff, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩, fun hxW ↦ ?_⟩
    exact isWanderingSet_iff_forall_iterate_notMem.mp hW x hxW (k + 1) (Nat.succ_pos k)
      (by simpa only [Function.iterate_succ_apply] using hk)
  · rintro ⟨⟨_ | k, hk⟩, hxW⟩
    · exact (hxW hk).elim
    · exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩

end MaharamShellSet

section MaharamRecurrence

variable {X : Type*} [MeasurableSpace X]

private lemma measurableSet_maharamShell {τ : X → X} {M : Set X} (hτ : Measurable τ)
    (hM : MeasurableSet M) (n : ℕ) :
    MeasurableSet (maharamShell τ M n) := by
  induction n with
  | zero => exact hM
  | succ n ih => exact (hτ ih).diff hM

private lemma measure_maharamShell_le {τ : X → X} {m : Measure X} (hmp : MeasurePreserving τ m m)
    {M : Set X} (hM : MeasurableSet M) (n : ℕ) :
    m (maharamShell τ M n) ≤ m M := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    calc m (maharamShell τ M (n + 1))
        ≤ m (τ ⁻¹' maharamShell τ M n) := measure_mono Set.sdiff_subset
      _ = m (maharamShell τ M n) :=
        hmp.measure_preimage (measurableSet_maharamShell hmp.measurable hM n).nullMeasurableSet
      _ ≤ m M := ih

private lemma tendsto_sum_measureReal_inter_preimage_maharamShell {τ : X → X} {m : Measure X}
    (hmp : MeasurePreserving τ m m) {M : Set X} (hM : MeasurableSet M)
    (hsweep : (⋃ n : ℕ, τ^[n] ⁻¹' M) =ᵐ[m] Set.univ) {S : Set X} (hS : MeasurableSet S)
    (hmS : m S ≠ ⊤) :
    Tendsto (fun N ↦ ∑ n ∈ Finset.range N, m.real (S ∩ τ ⁻¹' maharamShell τ M n))
      atTop (𝓝 (m.real S)) := by
  let E : ℕ → Set X := fun n ↦ S ∩ τ ⁻¹' maharamShell τ M n
  have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦
    hS.inter (hmp.measurable (measurableSet_maharamShell hmp.measurable hM n))
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦
    ((pairwiseDisjoint_maharamShell τ M (Set.mem_univ i) (Set.mem_univ j) hij).preimage τ).mono
      Set.inter_subset_right Set.inter_subset_right
  have hcompl_null : m (⋃ n : ℕ, maharamShell τ M n)ᶜ = 0 := by
    rw [iUnion_maharamShell_eq]
    simpa [ae_iff] using hsweep.compl
  have hpre_compl_null : m (⋃ n : ℕ, τ ⁻¹' maharamShell τ M n)ᶜ = 0 := by
    have heq : (⋃ n : ℕ, τ ⁻¹' maharamShell τ M n)ᶜ = τ ⁻¹' (⋃ n : ℕ, maharamShell τ M n)ᶜ := by
      ext x; simp
    have hm_compl : MeasurableSet (⋃ n : ℕ, maharamShell τ M n)ᶜ :=
      (MeasurableSet.iUnion (measurableSet_maharamShell hmp.measurable hM)).compl
    rw [heq, hmp.measure_preimage hm_compl.nullMeasurableSet, hcompl_null]
  have hS_eq : m (⋃ n : ℕ, E n) = m S := by
    refine le_antisymm (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)) ?_
    have hsub : S ⊆ (⋃ n : ℕ, E n) ∪ (⋃ n : ℕ, τ ⁻¹' maharamShell τ M n)ᶜ := fun x hxS ↦ by
      by_cases hx : x ∈ ⋃ n : ℕ, τ ⁻¹' maharamShell τ M n
      · rw [Set.mem_iUnion] at hx
        rcases hx with ⟨n, hxn⟩
        exact Or.inl (Set.mem_iUnion.mpr ⟨n, hxS, hxn⟩)
      · exact Or.inr hx
    calc m S ≤ m ((⋃ n : ℕ, E n) ∪ (⋃ n : ℕ, τ ⁻¹' maharamShell τ M n)ᶜ) := measure_mono hsub
      _ ≤ m (⋃ n : ℕ, E n) + m (⋃ n : ℕ, τ ⁻¹' maharamShell τ M n)ᶜ := measure_union_le _ _
      _ = m (⋃ n : ℕ, E n) := by rw [hpre_compl_null, add_zero]
  have htsum : (∑' n : ℕ, m (E n)) = m S := by
    rw [← measure_iUnion hE_disj hE_meas, hS_eq]
  have h_enn : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, m (E n)) atTop (𝓝 (m S)) :=
    htsum ▸ ENNReal.tendsto_nat_tsum fun n ↦ m (E n)
  have h_real : Tendsto (fun N ↦ (∑ n ∈ Finset.range N, m (E n)).toReal) atTop (𝓝 (m.real S)) :=
    (ENNReal.continuousAt_toReal hmS).tendsto.comp h_enn
  refine h_real.congr fun N ↦ ?_
  rw [ENNReal.toReal_sum fun n _ ↦ ne_top_of_le_ne_top hmS (measure_mono Set.inter_subset_left)]
  rfl

/-- **Maharam's recurrence theorem**: if $\tau$ preserves a measure $m$ and a measurable set $M$
of finite measure sweeps out the space almost everywhere ($\bigcup_{n \in \mathbb{N}} \tau^{-n}(M)
=^m X$), then $\tau$ is conservative with respect to $m$. -/
theorem MeasurePreserving.conservative_of_iUnion_preimage_ae_univ {τ : X → X} {m : Measure X}
    (hmp : MeasurePreserving τ m m) {M : Set X} (hM : MeasurableSet M) (hmM : m M ≠ ⊤)
    (hsweep : (⋃ n : ℕ, τ^[n] ⁻¹' M) =ᵐ[m] Set.univ) :
    Conservative τ m := by
  refine hmp.quasiMeasurePreserving.conservative_of_forall_isWanderingSet_null fun W hWm hWw ↦ ?_
  let B : ℕ → Set X := maharamShell τ M
  have hB_meas : ∀ n, MeasurableSet (B n) := measurableSet_maharamShell hmp.measurable hM
  have hB_fin : ∀ n, m (B n) ≠ ⊤ := fun n ↦
    ne_top_of_le_ne_top hmM (measure_maharamShell_le hmp hM n)
  have hB_step : ∀ n, m.real (B n) - m.real (B (n + 1)) = m.real (M ∩ τ ⁻¹' B n) := fun n ↦ by
    have hdisj : Disjoint (B (n + 1)) (M ∩ τ ⁻¹' B n) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.1
    have hmeas_inter : MeasurableSet (M ∩ τ ⁻¹' B n) := hM.inter (hmp.measurable (hB_meas n))
    have hfin_inter : m (M ∩ τ ⁻¹' B n) ≠ ⊤ := ne_top_of_le_ne_top hmM (measure_mono
      Set.inter_subset_left)
    have heq : m.real (B n) = m.real (B (n + 1)) + m.real (M ∩ τ ⁻¹' B n) := by
      calc m.real (B n)
          = (m (τ ⁻¹' B n)).toReal := by
            rw [measureReal_def, hmp.measure_preimage (hB_meas n).nullMeasurableSet]
        _ = (m (B (n + 1) ∪ (M ∩ τ ⁻¹' B n))).toReal :=
            congrArg (fun E ↦ (m E).toReal) (preimage_maharamShell_eq_union τ M n)
        _ = m.real (B (n + 1)) + m.real (M ∩ τ ⁻¹' B n) := by
            rw [measure_union hdisj hmeas_inter, ENNReal.toReal_add (hB_fin (n + 1)) hfin_inter]
            rfl
    linarith
  have hB_tendsto : Tendsto (fun N ↦ m.real (B N)) atTop (𝓝 0) := by
    have htel : ∀ N, m.real M - m.real (B N) = ∑ n ∈ Finset.range N, m.real (M ∩ τ ⁻¹' B n) := by
      intro N
      have h := (Finset.sum_range_sub' (fun n ↦ m.real (B n)) N).symm
      rw [show B 0 = M from rfl] at h
      simp_rw [hB_step] at h
      exact h
    have hsum := tendsto_sum_measureReal_inter_preimage_maharamShell hmp hM hsweep hM hmM
    have hsub : Tendsto (fun N ↦ m.real M - (m.real M - m.real (B N))) atTop
        (𝓝 (m.real M - m.real M)) := tendsto_const_nhds.sub (hsum.congr fun N ↦ (htel N).symm)
    simpa using hsub
  let U : Set X := orbitSweep τ W
  have hU_meas : MeasurableSet U := measurableSet_orbitSweep hmp.measurable hWm
  have hpre_Uc : τ ⁻¹' Uᶜ = Uᶜ ∪ W := by
    have hsub : W ⊆ orbitSweep τ W := subset_orbitSweep τ W
    rw [Set.preimage_compl, preimage_orbitSweep_eq_diff_of_isWanderingSet hWw]
    ext x
    dsimp only [U]
    by_cases hxW : x ∈ W
    · simp [hxW, hsub hxW]
    · simp [hxW]
  have hdisj_Uc_W : Disjoint Uᶜ W :=
    Set.disjoint_left.mpr fun _ hxUc hxW ↦ hxUc (subset_orbitSweep τ W hxW)
  let a : ℕ → ℝ := fun n ↦ m.real (Uᶜ ∩ B n)
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
      (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
    exact measureReal_mono Set.inter_subset_right (hB_fin n)
  let S : Set X := (Uᶜ ∪ W) ∩ M
  have hS_meas : MeasurableSet S := (hU_meas.compl.union hWm).inter hM
  have hS_fin : m S ≠ ⊤ := ne_top_of_le_ne_top hmM (measure_mono Set.inter_subset_right)
  have ha_step : ∀ n, a n - a (n + 1) =
      m.real (W ∩ B (n + 1)) + m.real (S ∩ τ ⁻¹' B n) := fun n ↦ by
    have hpre_eq : τ ⁻¹' (Uᶜ ∩ B n) =
        ((Uᶜ ∩ B (n + 1)) ∪ (W ∩ B (n + 1))) ∪ (S ∩ τ ⁻¹' B n) := by
      calc τ ⁻¹' (Uᶜ ∩ B n)
          = (Uᶜ ∪ W) ∩ τ ⁻¹' B n := by rw [Set.preimage_inter, hpre_Uc]
        _ = (Uᶜ ∪ W) ∩ (B (n + 1) ∪ (M ∩ τ ⁻¹' B n)) :=
            congrArg ((Uᶜ ∪ W) ∩ ·) (preimage_maharamShell_eq_union τ M n)
        _ = ((Uᶜ ∪ W) ∩ B (n + 1)) ∪ ((Uᶜ ∪ W) ∩ (M ∩ τ ⁻¹' B n)) :=
            Set.inter_union_distrib_left _ _ _
        _ = ((Uᶜ ∩ B (n + 1)) ∪ (W ∩ B (n + 1))) ∪ (S ∩ τ ⁻¹' B n) := by
            rw [Set.union_inter_distrib_right, Set.inter_assoc]
    have hd1 : Disjoint (Uᶜ ∩ B (n + 1)) (W ∩ B (n + 1)) :=
      hdisj_Uc_W.mono Set.inter_subset_left Set.inter_subset_left
    have hd2 : Disjoint ((Uᶜ ∩ B (n + 1)) ∪ (W ∩ B (n + 1))) (S ∩ τ ⁻¹' B n) := by
      refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      rcases hx1 with hx1 | hx1
      · exact hx1.2.2 hx2.1.2
      · exact hx1.2.2 hx2.1.2
    have hm2 : MeasurableSet (W ∩ B (n + 1)) := hWm.inter (hB_meas (n + 1))
    have hm3 : MeasurableSet (S ∩ τ ⁻¹' B n) := hS_meas.inter (hmp.measurable (hB_meas n))
    have hf1 : m (Uᶜ ∩ B (n + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hB_fin (n + 1)) (measure_mono Set.inter_subset_right)
    have hf2 : m (W ∩ B (n + 1)) ≠ ⊤ :=
      ne_top_of_le_ne_top (hB_fin (n + 1)) (measure_mono Set.inter_subset_right)
    have hf12 : m ((Uᶜ ∩ B (n + 1)) ∪ (W ∩ B (n + 1))) ≠ ⊤ := by
      rw [measure_union hd1 hm2]
      exact ENNReal.add_ne_top.mpr ⟨hf1, hf2⟩
    have hf3 : m (S ∩ τ ⁻¹' B n) ≠ ⊤ :=
      ne_top_of_le_ne_top hS_fin (measure_mono Set.inter_subset_left)
    have han : a n = a (n + 1) + m.real (W ∩ B (n + 1)) + m.real (S ∩ τ ⁻¹' B n) := by
      rw [show a n = m.real (Uᶜ ∩ B n) from rfl, measureReal_def,
        ← hmp.measure_preimage (hU_meas.compl.inter (hB_meas n)).nullMeasurableSet, hpre_eq,
        measure_union hd2 hm3, ENNReal.toReal_add hf12 hf3, measure_union hd1 hm2,
        ENNReal.toReal_add hf1 hf2]
      rfl
    linarith
  have hS_split : m.real S = a 0 + m.real (W ∩ B 0) := by
    have hEq : S = (Uᶜ ∩ B 0) ∪ (W ∩ B 0) := Set.union_inter_distrib_right Uᶜ W M
    have hd : Disjoint (Uᶜ ∩ B 0) (W ∩ B 0) :=
      hdisj_Uc_W.mono Set.inter_subset_left Set.inter_subset_left
    have hf1 : m (Uᶜ ∩ B 0) ≠ ⊤ :=
      ne_top_of_le_ne_top (hB_fin 0) (measure_mono Set.inter_subset_right)
    have hf2 : m (W ∩ B 0) ≠ ⊤ :=
      ne_top_of_le_ne_top (hB_fin 0) (measure_mono Set.inter_subset_right)
    rw [hEq, measureReal_def, measure_union hd (hWm.inter (hB_meas 0)),
      ENNReal.toReal_add hf1 hf2]
    rfl
  have hW_sum_tendsto : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, m.real (W ∩ B (n + 1)))
      atTop (𝓝 (-m.real (W ∩ B 0))) := by
    have htel : ∀ N, ∑ n ∈ Finset.range N, m.real (W ∩ B (n + 1)) =
        (a 0 - a N) - ∑ n ∈ Finset.range N, m.real (S ∩ τ ⁻¹' B n) := fun N ↦ by
      have h := (Finset.sum_range_sub' a N).symm
      simp_rw [ha_step, Finset.sum_add_distrib] at h
      linarith
    have h1 : Tendsto (fun N ↦ a 0 - a N) atTop (𝓝 (a 0 - 0)) :=
      tendsto_const_nhds.sub ha_tendsto
    have h2 := tendsto_sum_measureReal_inter_preimage_maharamShell hmp hM hsweep hS_meas hS_fin
    have h3 := h1.sub h2
    rw [hS_split, show a 0 - 0 - (a 0 + m.real (W ∩ B 0)) = -m.real (W ∩ B 0) by ring] at h3
    exact h3.congr fun N ↦ (htel N).symm
  have hWB0_real : m.real (W ∩ B 0) = 0 := by
    have hle : 0 ≤ -m.real (W ∩ B 0) := ge_of_tendsto hW_sum_tendsto
      (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
    linarith [@measureReal_nonneg _ _ m (W ∩ B 0)]
  have hWB_null : ∀ n : ℕ, m (W ∩ B n) = 0 := by
    intro n
    have hfin : m (W ∩ B n) ≠ ⊤ :=
      ne_top_of_le_ne_top (hB_fin n) (measure_mono Set.inter_subset_right)
    rw [← measureReal_eq_zero_iff hfin]
    cases n with
    | zero => exact hWB0_real
    | succ k =>
      have h0 : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, m.real (W ∩ B (i + 1))) atTop (𝓝 0) := by
        simpa [hWB0_real] using hW_sum_tendsto
      have hle : m.real (W ∩ B (k + 1)) ≤ 0 := by
        refine ge_of_tendsto h0 (Filter.eventually_atTop.mpr ⟨k + 1, fun N hN ↦ ?_⟩)
        exact Finset.single_le_sum (f := fun i ↦ m.real (W ∩ B (i + 1)))
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_range.mpr hN)
      exact le_antisymm hle measureReal_nonneg
  have hcompl_null : m (⋃ n : ℕ, B n)ᶜ = 0 := by
    rw [iUnion_maharamShell_eq]
    simpa [ae_iff] using hsweep.compl
  have hsub : W ⊆ (⋃ n : ℕ, W ∩ B n) ∪ (⋃ n : ℕ, B n)ᶜ := fun x hxW ↦ by
    by_cases hx : x ∈ ⋃ n : ℕ, B n
    · rw [Set.mem_iUnion] at hx
      rcases hx with ⟨n, hxn⟩
      exact Or.inl (Set.mem_iUnion.mpr ⟨n, hxW, hxn⟩)
    · exact Or.inr hx
  refine measure_mono_null hsub (measure_union_null ?_ hcompl_null)
  exact (measure_iUnion_null_iff).mpr hWB_null

end MaharamRecurrence

/-! ### 3. First Return Layers and Wandering Rates -/

section FirstReturnLayers

variable {X : Type*}

/-- The $n$-th first return (first hitting) layer of $A \subseteq X$ under $\tau$: at level $0$ it
is $A$ itself, and for $n + 1 \ge 1$ it consists of all points outside $A$ whose first hitting time
`MeasureTheory.firstReturnTime` of $A$ equals $n + 1$. -/
def firstReturnLayer (τ : X → X) (A : Set X) : ℕ → Set X
  | 0 => A
  | n + 1 => Aᶜ ∩ {x : X | firstReturnTime τ A x = ((n + 1 : ℕ) : ℕ∞)}

/-- Definitional formula for `MeasureTheory.firstReturnLayer`. -/
lemma firstReturnLayer_def (τ : X → X) (A : Set X) (n : ℕ) :
    firstReturnLayer τ A n =
      match n with
      | 0 => A
      | k + 1 => Aᶜ ∩ {x : X | firstReturnTime τ A x = ((k + 1 : ℕ) : ℕ∞)} := by
  cases n <;> rfl

@[simp]
lemma firstReturnLayer_zero (τ : X → X) (A : Set X) :
    firstReturnLayer τ A 0 = A := by rfl

@[simp]
lemma firstReturnLayer_succ (τ : X → X) (A : Set X) (n : ℕ) :
    firstReturnLayer τ A (n + 1) =
      Aᶜ ∩ {x : X | firstReturnTime τ A x = ((n + 1 : ℕ) : ℕ∞)} := by rfl

/-- Every point of `firstReturnLayer τ A n` enters $A$ at step $n$, i.e. lies in $\tau^{-n}(A)$. -/
lemma firstReturnLayer_subset_preimage_iterate (τ : X → X) (A : Set X) (n : ℕ) :
    firstReturnLayer τ A n ⊆ τ^[n] ⁻¹' A := by
  cases n with
  | zero => simp
  | succ n =>
    intro x hx
    rw [firstReturnLayer_succ] at hx
    exact (firstReturnTime_eq_nat_iff.mp hx.2).2.1

/-- Pulling back `firstReturnLayer τ A n` by one step of $\tau$ gives precisely the locus of points
in $X$ whose first hitting/return time to $A$ equals $n + 1$. -/
lemma preimage_firstReturnLayer_eq (τ : X → X) (A : Set X) (n : ℕ) :
    τ ⁻¹' firstReturnLayer τ A n = {x : X | firstReturnTime τ A x = ((n + 1 : ℕ) : ℕ∞)} := by
  cases n with
  | zero =>
    ext x
    simp only [firstReturnLayer_zero, Set.mem_preimage, Set.mem_ofPred_eq, Nat.zero_add]
    rw [firstReturnTime_eq_nat_iff]
    refine ⟨fun hx ↦ ⟨le_rfl, hx, fun m hm1 hlt ↦ by omega⟩, fun h ↦ h.2.1⟩
  | succ k =>
    ext x
    simp only [firstReturnLayer_succ, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_ofPred_eq, firstReturnTime_eq_nat_iff]
    constructor
    · rintro ⟨hx1, _, hhit, havoid⟩
      refine ⟨by omega, by simpa only [Function.iterate_succ_apply] using hhit, fun m hm1 hlt ↦ ?_⟩
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · exact hx1
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm2
        simpa only [Function.iterate_succ_apply] using
          havoid (j + 1) (by omega) (by omega)
    · rintro ⟨_, hhit, havoid⟩
      refine ⟨havoid 1 le_rfl (by omega), by omega,
        by simpa only [Function.iterate_succ_apply] using hhit, fun m hm1 hlt ↦ ?_⟩
      simpa only [Function.iterate_succ_apply] using havoid (m + 1) (by omega) (by omega)

/-- Disjoint one-step decomposition of $\tau^{-1}(A_n)$ into the exterior layer $A_{n+1}$ and the
exact return cell $\{x \in A : \varphi_A(x) = n + 1\}$. -/
lemma preimage_firstReturnLayer_eq_union (τ : X → X) (A : Set X) (n : ℕ) :
    τ ⁻¹' firstReturnLayer τ A n =
      firstReturnLayer τ A (n + 1) ∪
        {x ∈ A | firstReturnTime τ A x = ((n + 1 : ℕ) : ℕ∞)} := by
  rw [preimage_firstReturnLayer_eq, firstReturnLayer_succ]
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

/-- The first return layers $(A_n)_{n \in \mathbb{N}}$ are pairwise disjoint across all $n$. -/
lemma pairwiseDisjoint_firstReturnLayer (τ : X → X) (A : Set X) :
    Set.PairwiseDisjoint Set.univ (firstReturnLayer τ A) := by
  intro i _ j _ hij
  change Disjoint (firstReturnLayer τ A i) (firstReturnLayer τ A j)
  cases i with
  | zero =>
    cases j with
    | zero => exact (hij rfl).elim
    | succ j =>
      rw [firstReturnLayer_zero, firstReturnLayer_succ]
      exact Set.disjoint_left.mpr fun _ hx0 hxj ↦ hxj.1 hx0
  | succ i =>
    cases j with
    | zero =>
      rw [firstReturnLayer_succ, firstReturnLayer_zero]
      exact Set.disjoint_left.mpr fun _ hxi hx0 ↦ hxi.1 hx0
    | succ j =>
      rw [firstReturnLayer_succ, firstReturnLayer_succ]
      refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
      have heq : (((i + 1 : ℕ) : ℕ∞)) = ((j + 1 : ℕ) : ℕ∞) := hxi.2.symm.trans hxj.2
      exact_mod_cast heq

private lemma tail_firstReturnTime_eq_union (τ : X → X) (A : Set X) (n : ℕ) :
    {x ∈ A | (n : ℕ∞) < firstReturnTime τ A x} =
      {x ∈ A | firstReturnTime τ A x = ((n + 1 : ℕ) : ℕ∞)} ∪
        {x ∈ A | ((n + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} := by
  ext x
  cases h : firstReturnTime τ A x using ENat.recTopCoe with
  | top =>
    have hne : (⊤ : ℕ∞) ≠ ((n + 1 : ℕ) : ℕ∞) := ENat.top_ne_natCast (n + 1)
    have hlt1 : (n : ℕ∞) < ⊤ := ENat.natCast_lt_top n
    have hlt2 : ((n + 1 : ℕ) : ℕ∞) < ⊤ := ENat.natCast_lt_top (n + 1)
    simp only [Set.mem_ofPred_eq, Set.mem_union, h, hne, hlt1, hlt2, and_true, and_false, false_or]
  | coe k =>
    simp only [Set.mem_ofPred_eq, Set.mem_union, h]
    have h1 : ((n : ℕ∞) < (k : ℕ∞)) ↔ n < k := Nat.cast_lt
    have h2 : ((k : ℕ∞) = ((n + 1 : ℕ) : ℕ∞)) ↔ k = n + 1 := Nat.cast_inj
    have h3 : ((((n + 1 : ℕ) : ℕ∞) < (k : ℕ∞))) ↔ n + 1 < k := Nat.cast_lt
    rw [h1, h2, h3]
    refine ⟨fun ⟨hxA, hlt⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
      · exact Or.inl ⟨hxA, rfl⟩
      · exact Or.inr ⟨hxA, hlt'⟩
    · rintro (⟨hxA, rfl⟩ | ⟨hxA, hlt'⟩) <;> exact ⟨hxA, by omega⟩

end FirstReturnLayers

section WanderingRate

variable {X : Type*} [MeasurableSpace X]

/-- Each first return layer `firstReturnLayer τ A n` is measurable when $\tau$ and $A$ are
measurable. -/
lemma measurableSet_firstReturnLayer {τ : X → X} {A : Set X} (hτ : Measurable τ)
    (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (firstReturnLayer τ A n) := by
  cases n with
  | zero =>
    rw [firstReturnLayer_zero]
    exact hA
  | succ n =>
    rw [firstReturnLayer_succ]
    exact hA.compl.inter (measurable_firstReturnTime hτ hA (MeasurableSet.singleton _))

private lemma measurableSet_firstReturnTime_eq_nat {τ : X → X} {A : Set X} (hτ : Measurable τ)
    (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {x ∈ A | firstReturnTime τ A x = (n : ℕ∞)} :=
  hA.inter (measurable_firstReturnTime hτ hA (MeasurableSet.singleton _))

private lemma measurableSet_natCast_lt_firstReturnTime {τ : X → X} {A : Set X} (hτ : Measurable τ)
    (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {x ∈ A | (n : ℕ∞) < firstReturnTime τ A x} := by
  rw [← inter_preimage_avoidingUpTo_eq]
  exact hA.inter (hτ (measurableSet_avoidingUpTo hτ hA n))

/-- For any measure-preserving map $\tau$ and measurable set $A$ of finite measure, the $n$-th
first return layer has the same measure as the return-time tail $\{x \in A : \varphi_A(x) > n\}$. -/
theorem measure_firstReturnLayer_eq {τ : X → X} {m : Measure X} {A : Set X}
    (hmp : MeasurePreserving τ m m) (hA : MeasurableSet A) (hmA : m A ≠ ⊤) (n : ℕ) :
    m (firstReturnLayer τ A n) = m {x ∈ A | (n : ℕ∞) < firstReturnTime τ A x} := by
  induction n with
  | zero =>
    have hEq : {x ∈ A | ((0 : ℕ) : ℕ∞) < firstReturnTime τ A x} = A := by
      ext x
      simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _
      exact lt_of_lt_of_le (by simp) (one_le_firstReturnTime τ A x)
    rw [firstReturnLayer_zero, hEq]
  | succ k ih =>
    let C : Set X := {x ∈ A | firstReturnTime τ A x = ((k + 1 : ℕ) : ℕ∞)}
    have hC_meas : MeasurableSet C := measurableSet_firstReturnTime_eq_nat hmp.measurable hA (k + 1)
    have hC_fin : m C ≠ ⊤ := ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
    have hlhs : m (firstReturnLayer τ A k) = m (firstReturnLayer τ A (k + 1)) + m C := by
      have hd : Disjoint (firstReturnLayer τ A (k + 1)) C := by
        rw [firstReturnLayer_succ]
        exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.1 hx2.1
      rw [← hmp.measure_preimage
        (measurableSet_firstReturnLayer hmp.measurable hA k).nullMeasurableSet,
        preimage_firstReturnLayer_eq_union, measure_union hd hC_meas]
    have hrhs : m {x ∈ A | (k : ℕ∞) < firstReturnTime τ A x} =
        m C + m {x ∈ A | ((k + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} := by
      have hd : Disjoint C {x ∈ A | ((k + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ (ne_of_lt hx2.2) hx1.2.symm
      rw [tail_firstReturnTime_eq_union,
        measure_union hd (measurableSet_natCast_lt_firstReturnTime hmp.measurable hA (k + 1))]
    rw [hlhs, hrhs, add_comm (m (firstReturnLayer τ A (k + 1))) (m C)] at ih
    exact (ENNReal.add_right_inj hC_fin).mp ih

/-- Specialization of `MeasureTheory.measure_firstReturnLayer_eq` to strictly positive indices
$n + 1 \ge 1$. -/
theorem measure_firstReturnLayer_succ_eq {τ : X → X} {m : Measure X} {A : Set X}
    (hmp : MeasurePreserving τ m m) (hA : MeasurableSet A) (hmA : m A ≠ ⊤) (n : ℕ) :
    m (firstReturnLayer τ A (n + 1)) =
      m {x ∈ A | ((n + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} :=
  measure_firstReturnLayer_eq hmp hA hmA (n + 1)

/-- Under a conservative measure-preserving map $\tau$, the measures of the first return layers of
any measurable finite-measure set $A$ converge to $0$ as $n \to \infty$. -/
theorem Conservative.tendsto_measure_firstReturnLayer_atTop {τ : X → X} {m : Measure X}
    {A : Set X} (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m)
    (hA : MeasurableSet A) (hmA : m A ≠ ⊤) :
    Tendsto (fun n ↦ m (firstReturnLayer τ A n)) atTop (𝓝 0) := by
  let T : ℕ → Set X := fun n ↦ {x ∈ A | (n : ℕ∞) < firstReturnTime τ A x}
  have hT_anti : Antitone T := fun i j hij x hx ↦
    ⟨hx.1, lt_of_le_of_lt (Nat.cast_le.mpr hij) hx.2⟩
  have hT_meas : ∀ n, NullMeasurableSet (T n) m := fun n ↦
    (measurableSet_natCast_lt_firstReturnTime hmp.measurable hA n).nullMeasurableSet
  have hT_fin : ∃ n, m (T n) ≠ ⊤ :=
    ⟨0, ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)⟩
  have hT_inter : (⋂ n : ℕ, T n) = {x ∈ A | firstReturnTime τ A x = ⊤} := by
    ext x
    simp only [T, Set.mem_iInter, Set.mem_ofPred_eq]
    cases firstReturnTime τ A x using ENat.recTopCoe with
    | top => simp
    | coe k =>
      simp only [Nat.cast_lt, ENat.natCast_ne_top, and_false, iff_false, not_forall, not_and,
        not_lt]
      exact ⟨k, fun _ ↦ le_rfl⟩
  have htop_null : m {x ∈ A | firstReturnTime τ A x = ⊤} = 0 := by
    have hae := hcons.ae_firstReturnTime_ne_top hA.nullMeasurableSet
    rw [ae_iff] at hae
    refine measure_mono_null (fun x hx ↦ ?_) hae
    push Not
    exact hx
  have htend := tendsto_measure_iInter_atTop hT_meas hT_anti hT_fin
  rw [hT_inter, htop_null] at htend
  exact htend.congr fun n ↦ (measure_firstReturnLayer_eq hmp hA hmA n).symm

/-- The wandering rate $w_N(A) = \sum_{n=0}^{N-1} m\{x \in A : \varphi_A(x) > n\}$ of a subset
$A \subseteq X$ under $(\tau, m)$ at horizon $N \in \mathbb{N}$. -/
noncomputable def wanderingRate (τ : X → X) (m : Measure X) (A : Set X) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, m.real {x ∈ A | (n : ℕ∞) < firstReturnTime τ A x}

/-- Definitional formula for `MeasureTheory.wanderingRate`. -/
lemma wanderingRate_def (τ : X → X) (m : Measure X) (A : Set X) (N : ℕ) :
    wanderingRate τ m A N =
      ∑ n ∈ Finset.range N, m.real {x ∈ A | (n : ℕ∞) < firstReturnTime τ A x} := by rfl

@[simp]
lemma wanderingRate_zero (τ : X → X) (m : Measure X) (A : Set X) :
    wanderingRate τ m A 0 = 0 := by
  simp [wanderingRate_def]

/-- One-step recursion for `MeasureTheory.wanderingRate`. -/
lemma wanderingRate_succ (τ : X → X) (m : Measure X) (A : Set X) (N : ℕ) :
    wanderingRate τ m A (N + 1) =
      wanderingRate τ m A N + m.real {x ∈ A | (N : ℕ∞) < firstReturnTime τ A x} := by
  simp only [wanderingRate_def, Finset.sum_range_succ]

/-- The wandering rate `wanderingRate τ m A N` is always non-negative. -/
lemma wanderingRate_nonneg (τ : X → X) (m : Measure X) (A : Set X) (N : ℕ) :
    0 ≤ wanderingRate τ m A N := by
  rw [wanderingRate_def]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- The wandering rate $N \mapsto w_N(A)$ is monotone non-decreasing. -/
lemma monotone_wanderingRate (τ : X → X) (m : Measure X) (A : Set X) :
    Monotone (wanderingRate τ m A) :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [wanderingRate_succ]
    linarith [@measureReal_nonneg _ _ m {x ∈ A | (N : ℕ∞) < firstReturnTime τ A x}]

/-- Return-layer measure representation of the wandering rate:
$w_N(A) = \sum_{n=0}^{N-1} m(A_n)$ for a finite-measure set $A$. -/
theorem wanderingRate_eq_sum_measureReal_firstReturnLayer {τ : X → X} {m : Measure X} {A : Set X}
    (hmp : MeasurePreserving τ m m) (hA : MeasurableSet A) (hmA : m A ≠ ⊤) (N : ℕ) :
    wanderingRate τ m A N = ∑ n ∈ Finset.range N, m.real (firstReturnLayer τ A n) := by
  rw [wanderingRate_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [measureReal_def, measure_firstReturnLayer_eq hmp hA hmA n]

private lemma setIntegral_iterate_transferOperator_indicator_eq {τ : X → X} {m : Measure X}
    {P : (X → ℝ) → (X → ℝ)} {A S : Set X} (hmp : MeasurePreserving τ m m)
    (hP : IsTransferOperator τ m P) (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hmS : m S ≠ ⊤) (n : ℕ) (hsub : S ⊆ τ^[n] ⁻¹' A) :
    ∫ x in A, P^[n] (S.indicator 1) x ∂m = m.real S := by
  have h_ind_int : Integrable (S.indicator (1 : X → ℝ)) m :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hmS)
  rw [(hP.iterate hmp n).integral_set (hmp.measurable.iterate n) h_ind_int hA,
    integral_indicator hS, Measure.restrict_restrict hS, Set.inter_eq_self_of_subset_left hsub]
  simp [measureReal_def]

private lemma setIntegral_finset_range_sum {μ : Measure X} {A : Set X} (f : ℕ → X → ℝ) (N : ℕ)
    (hint : ∀ n < N, IntegrableOn (f n) A μ) :
    ∫ x in A, (∑ n ∈ Finset.range N, f n x) ∂μ =
      ∑ n ∈ Finset.range N, ∫ x in A, f n x ∂μ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsum_int : IntegrableOn (fun x ↦ ∑ n ∈ Finset.range N, f n x) A μ := by
      clear ih
      induction N with
      | zero => simp
      | succ k ihk =>
        simp_rw [Finset.sum_range_succ]
        exact (ihk fun n hn ↦ hint n (by omega)).add (hint k (by omega))
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsum_int (hint N (Nat.lt_succ_self N)), ih fun n hn ↦ hint n (by omega)]

/-- **Perron–Frobenius wandering-rate identity**: for any measure-preserving map $\tau$, transfer
operator $P$, and finite-measure measurable set $A$,
$w_N(A) = \int_A \sum_{n=0}^{N-1} P^n(\mathbf{1}_{A_n})\,dm$. -/
theorem wanderingRate_eq_setIntegral_sum_transferOperator {τ : X → X} {m : Measure X}
    {P : (X → ℝ) → (X → ℝ)} {A : Set X} (hmp : MeasurePreserving τ m m)
    (hP : IsTransferOperator τ m P) (hA : MeasurableSet A) (hmA : m A ≠ ⊤) (N : ℕ) :
    wanderingRate τ m A N =
      ∫ x in A, (∑ n ∈ Finset.range N, P^[n] ((firstReturnLayer τ A n).indicator 1) x) ∂m := by
  rw [wanderingRate_eq_sum_measureReal_firstReturnLayer hmp hA hmA N]
  have hint : ∀ n < N,
      IntegrableOn (P^[n] ((firstReturnLayer τ A n).indicator 1)) A m := fun n _ ↦ by
    have hLn_meas : MeasurableSet (firstReturnLayer τ A n) :=
      measurableSet_firstReturnLayer hmp.measurable hA n
    have hLn_fin : m (firstReturnLayer τ A n) ≠ ⊤ := by
      rw [measure_firstReturnLayer_eq hmp hA hmA n]
      exact ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
    have h_ind_int : Integrable ((firstReturnLayer τ A n).indicator (1 : X → ℝ)) m :=
      (integrable_indicator_iff hLn_meas).mpr (integrableOn_const hLn_fin)
    exact ((hP.iterate hmp n).integrable h_ind_int).integrableOn
  rw [setIntegral_finset_range_sum _ N hint]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hLn_meas : MeasurableSet (firstReturnLayer τ A n) :=
    measurableSet_firstReturnLayer hmp.measurable hA n
  have hLn_fin : m (firstReturnLayer τ A n) ≠ ⊤ := by
    rw [measure_firstReturnLayer_eq hmp hA hmA n]
    exact ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
  exact (setIntegral_iterate_transferOperator_indicator_eq hmp hP hA hLn_meas hLn_fin n
    (firstReturnLayer_subset_preimage_iterate τ A n)).symm

end WanderingRate

/-! ### 4. Uniform Sweeping Observables and Dynamical Separation -/

section UniformSweeping

variable {X : Type*} [MeasurableSpace X]

/-- A measurable integrable non-negative observable $H : X \to \mathbb{R}$ supported on $A$ is
*uniformly sweeping* on $A$ under $(\tau, m)$ if some finite sum $\sum_{k=0}^K \hat{\tau}^k H$ of
canonical transfer-operator iterates has strictly positive essential infimum on $(A, m|_A)$. -/
def IsUniformlySweeping (τ : X → X) (m : Measure X) (A : Set X) (H : X → ℝ) : Prop :=
  Measurable H ∧ Integrable H m ∧ (∀ x, 0 ≤ H x) ∧ (∀ x ∉ A, H x = 0) ∧
    ∃ K : ℕ, 0 < essInf (fun x ↦ ∑ k ∈ Finset.range (K + 1), (transferOperator τ m)^[k] H x)
      (m.restrict A)

/-- Definitional formula for `MeasureTheory.IsUniformlySweeping`. -/
lemma isUniformlySweeping_def (τ : X → X) (m : Measure X) (A : Set X) (H : X → ℝ) :
    IsUniformlySweeping τ m A H =
      (Measurable H ∧ Integrable H m ∧ (∀ x, 0 ≤ H x) ∧ (∀ x ∉ A, H x = 0) ∧
        ∃ K : ℕ, 0 < essInf (fun x ↦ ∑ k ∈ Finset.range (K + 1), (transferOperator τ m)^[k] H x)
          (m.restrict A)) := by rfl

@[simp]
lemma isUniformlySweeping_iff {τ : X → X} {m : Measure X} {A : Set X} {H : X → ℝ} :
    IsUniformlySweeping τ m A H ↔
      Measurable H ∧ Integrable H m ∧ (∀ x, 0 ≤ H x) ∧ (∀ x ∉ A, H x = 0) ∧
        ∃ K : ℕ, 0 < essInf (fun x ↦ ∑ k ∈ Finset.range (K + 1), (transferOperator τ m)^[k] H x)
          (m.restrict A) := by rfl

private lemma isCoboundedUnder_ge_ae_real {μ : Measure X} (hμ : μ ≠ 0) (f : X → ℝ) :
    IsCoboundedUnder (· ≥ ·) (ae μ) f := by
  have huniv_ne : μ Set.univ ≠ 0 := by
    intro h0
    exact hμ (Measure.measure_univ_eq_zero.mp h0)
  have hcov : (⋃ n : ℕ, {x : X | f x < (n : ℝ)}) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exists_nat_gt (f x)
  have hex : ∃ n : ℕ, μ {x : X | f x < (n : ℝ)} ≠ 0 := by
    by_contra! hall
    exact huniv_ne (hcov ▸ (measure_iUnion_null_iff).mpr hall)
  rcases hex with ⟨n, hn⟩
  refine ⟨(n : ℝ), fun a ha ↦ ?_⟩
  change ∀ᵐ x ∂μ, a ≤ f x at ha
  rw [ae_iff] at ha
  by_contra! hlt
  refine hn (measure_mono_null (fun x hx ↦ ?_) ha)
  simp only [Set.mem_ofPred_eq, not_le] at hx ⊢
  exact lt_trans hx hlt

/-- Any set $A$ admitting a uniformly sweeping observable has strictly positive measure. -/
lemma IsUniformlySweeping.measure_ne_zero {τ : X → X} {m : Measure X} {A : Set X} {H : X → ℝ}
    (hH : IsUniformlySweeping τ m A H) :
    m A ≠ 0 := by
  intro hmA
  rcases isUniformlySweeping_iff.mp hH with ⟨_, _, _, _, K, hpos⟩
  have hrest : m.restrict A = 0 := Measure.restrict_eq_zero.mpr hmA
  rw [hrest, essInf_eq_sSup] at hpos
  simp at hpos

/-- For any transfer operator $P$ of a $\sigma$-finite measure-preserving system $(\tau, m)$, a
uniformly sweeping observable $H$ admits $K \in \mathbb{N}$ and $\delta > 0$ such that
$\sum_{k=0}^K P^k H \ge \delta$ holds $m|_A$-almost everywhere. -/
theorem IsUniformlySweeping.exists_ae_le_sum {τ : X → X} {m : Measure X} [SigmaFinite m]
    {P : (X → ℝ) → (X → ℝ)} {A : Set X} {H : X → ℝ} (hmp : MeasurePreserving τ m m)
    (hP : IsTransferOperator τ m P) (hH : IsUniformlySweeping τ m A H) :
    ∃ K : ℕ, ∃ δ > 0, ∀ᵐ x ∂m.restrict A, δ ≤ ∑ k ∈ Finset.range (K + 1), P^[k] H x := by
  have hP₀ : IsTransferOperator τ m (transferOperator τ m) :=
    isTransferOperator_transferOperator_of_sigmaFinite hmp
  rcases isUniformlySweeping_iff.mp hH with ⟨_, hInt, hNonneg, _, K, hpos⟩
  let S₀ : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (K + 1), (transferOperator τ m)^[k] H x
  have hS₀_nonneg : ∀ᵐ x ∂m.restrict A, 0 ≤ S₀ x := by
    refine ae_restrict_of_ae ?_
    have hk_ae : ∀ k ∈ Finset.range (K + 1), 0 ≤ᵐ[m] (transferOperator τ m)^[k] H := fun k _ ↦
      (hP₀.iterate hmp k).ae_nonneg hInt (Filter.Eventually.of_forall hNonneg)
    have hall : ∀ᵐ x ∂m, ∀ k ∈ Finset.range (K + 1), 0 ≤ (transferOperator τ m)^[k] H x :=
      (Filter.eventually_all_finset (Finset.range (K + 1))).mpr hk_ae
    filter_upwards [hall] with x hx using Finset.sum_nonneg hx
  have hbdd : IsBoundedUnder (· ≥ ·) (ae (m.restrict A)) S₀ := ⟨0, hS₀_nonneg⟩
  have hae_le : ∀ᵐ x ∂m.restrict A, essInf S₀ (m.restrict A) ≤ S₀ x := ae_essInf_le hbdd
  have hsum_ae : S₀ =ᵐ[m.restrict A] fun x ↦ ∑ k ∈ Finset.range (K + 1), P^[k] H x := by
    refine ae_restrict_of_ae ?_
    have hk_eq : ∀ k ∈ Finset.range (K + 1),
        (transferOperator τ m)^[k] H =ᵐ[m] P^[k] H := fun k _ ↦
      (hP₀.iterate hmp k).ae_eq_of_isTransferOperator (hP.iterate hmp k) hInt
    have hall := (Filter.eventually_all_finset (Finset.range (K + 1))).mpr hk_eq
    filter_upwards [hall] with x hx using Finset.sum_congr rfl hx
  refine ⟨K, essInf S₀ (m.restrict A), hpos, ?_⟩
  filter_upwards [hae_le, hsum_ae] with x hx1 hx2 using hx2 ▸ hx1

/-- Pointwise-almost-everywhere lower bound criterion for `MeasureTheory.IsUniformlySweeping` in
terms of any transfer operator $P$ on a $\sigma$-finite measure space. -/
theorem IsUniformlySweeping.of_ae_le_sum {τ : X → X} {m : Measure X} [SigmaFinite m]
    {P : (X → ℝ) → (X → ℝ)} {A : Set X} {H : X → ℝ} (hmp : MeasurePreserving τ m m)
    (hP : IsTransferOperator τ m P) (hMeas : Measurable H) (hInt : Integrable H m)
    (hNonneg : ∀ x, 0 ≤ H x) (hSupp : ∀ x ∉ A, H x = 0) (hmA : m A ≠ 0)
    (hsum : ∃ K : ℕ, ∃ δ > 0, ∀ᵐ x ∂m.restrict A, δ ≤ ∑ k ∈ Finset.range (K + 1), P^[k] H x) :
    IsUniformlySweeping τ m A H := by
  have hP₀ : IsTransferOperator τ m (transferOperator τ m) :=
    isTransferOperator_transferOperator_of_sigmaFinite hmp
  rcases hsum with ⟨K, δ, hδ, hae⟩
  rw [isUniformlySweeping_iff]
  refine ⟨hMeas, hInt, hNonneg, hSupp, K, ?_⟩
  let S₀ : X → ℝ := fun x ↦ ∑ k ∈ Finset.range (K + 1), (transferOperator τ m)^[k] H x
  have hsum_ae : (fun x ↦ ∑ k ∈ Finset.range (K + 1), P^[k] H x) =ᵐ[m.restrict A] S₀ := by
    refine ae_restrict_of_ae ?_
    have hk_eq : ∀ k ∈ Finset.range (K + 1),
        P^[k] H =ᵐ[m] (transferOperator τ m)^[k] H := fun k _ ↦
      (hP.iterate hmp k).ae_eq_of_isTransferOperator (hP₀.iterate hmp k) hInt
    have hall := (Filter.eventually_all_finset (Finset.range (K + 1))).mpr hk_eq
    filter_upwards [hall] with x hx using Finset.sum_congr rfl hx
  have hae₀ : (fun _ : X ↦ δ) ≤ᵐ[m.restrict A] S₀ := by
    filter_upwards [hae, hsum_ae] with x hx1 hx2 using hx2 ▸ hx1
  have hrest_ne : m.restrict A ≠ 0 := by
    intro h0
    have := congrArg (fun ν : Measure X ↦ ν Set.univ) h0
    simp [hmA] at this
  exact lt_of_lt_of_le hδ (le_essInf_of_ae_le δ hae₀ (isCoboundedUnder_ge_ae_real hrest_ne S₀))

/-- Positive scalar multiples $c \cdot \mathbf{1}_A$ ($c > 0$) of the indicator of a measurable set
$A$ with $0 < m(A) < \infty$ are uniformly sweeping on $A$. -/
theorem isUniformlySweeping_smul_indicator {τ : X → X} {m : Measure X} [SigmaFinite m]
    {A : Set X} (hmp : MeasurePreserving τ m m) (hA : MeasurableSet A) (hmA₀ : m A ≠ 0)
    (hmA : m A ≠ ⊤) {c : ℝ} (hc : 0 < c) :
    IsUniformlySweeping τ m A (c • A.indicator 1) := by
  have hP₀ : IsTransferOperator τ m (transferOperator τ m) :=
    isTransferOperator_transferOperator_of_sigmaFinite hmp
  have hMeas : Measurable (c • A.indicator (1 : X → ℝ)) :=
    (measurable_const.indicator hA).const_smul c
  have hInt : Integrable (c • A.indicator (1 : X → ℝ)) m :=
    ((integrable_indicator_iff hA).mpr (integrableOn_const hmA)).smul c
  have hNonneg : ∀ x, 0 ≤ (c • A.indicator (1 : X → ℝ)) x := fun x ↦
    mul_nonneg hc.le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hSupp : ∀ x ∉ A, (c • A.indicator (1 : X → ℝ)) x = 0 := fun x hx ↦ by
    simp [Set.indicator_of_notMem hx]
  refine IsUniformlySweeping.of_ae_le_sum hmp hP₀ hMeas hInt hNonneg hSupp hmA₀ ⟨0, c, hc, ?_⟩
  filter_upwards [ae_restrict_mem hA] with x hx
  simp [Set.indicator_of_mem hx]

end UniformSweeping

section DynamicalSeparationSet

variable {X : Type*}

/-- A set $A \subseteq X$ *dynamically separates* $A_-$ and $A_+$ under $\tau$ if $A_-, A, A_+$ are
pairwise disjoint and every forward orbit passing from $A_-$ to $A_+$ (or from $A_+$ to $A_-$) must
visit $A$ at some strictly intermediate time. -/
def DynamicallySeparates (τ : X → X) (A A_minus A_plus : Set X) : Prop :=
  Disjoint A_minus A ∧ Disjoint A A_plus ∧ Disjoint A_minus A_plus ∧
    ∀ x : X, ∀ k l : ℕ, τ^[k] x ∈ A_minus → τ^[l] x ∈ A_plus →
      ∃ n : ℕ, ((k < n ∧ n < l) ∨ (l < n ∧ n < k)) ∧ τ^[n] x ∈ A

/-- Definitional formula for `MeasureTheory.DynamicallySeparates`. -/
lemma dynamicallySeparates_def (τ : X → X) (A A_minus A_plus : Set X) :
    DynamicallySeparates τ A A_minus A_plus =
      (Disjoint A_minus A ∧ Disjoint A A_plus ∧ Disjoint A_minus A_plus ∧
        ∀ x : X, ∀ k l : ℕ, τ^[k] x ∈ A_minus → τ^[l] x ∈ A_plus →
          ∃ n : ℕ, ((k < n ∧ n < l) ∨ (l < n ∧ n < k)) ∧ τ^[n] x ∈ A) := by rfl

@[simp]
lemma dynamicallySeparates_iff {τ : X → X} {A A_minus A_plus : Set X} :
    DynamicallySeparates τ A A_minus A_plus ↔
      Disjoint A_minus A ∧ Disjoint A A_plus ∧ Disjoint A_minus A_plus ∧
        ∀ x : X, ∀ k l : ℕ, τ^[k] x ∈ A_minus → τ^[l] x ∈ A_plus →
          ∃ n : ℕ, ((k < n ∧ n < l) ∨ (l < n ∧ n < k)) ∧ τ^[n] x ∈ A := by rfl

/-- Symmetry of `MeasureTheory.DynamicallySeparates` in $A_-$ and $A_+$. -/
lemma DynamicallySeparates.symm {τ : X → X} {A A_minus A_plus : Set X}
    (h : DynamicallySeparates τ A A_minus A_plus) :
    DynamicallySeparates τ A A_plus A_minus := by
  rcases dynamicallySeparates_iff.mp h with ⟨hd1, hd2, hd3, hsep⟩
  rw [dynamicallySeparates_iff]
  refine ⟨hd2.symm, hd1.symm, hd3.symm, fun x k l hkp hlm ↦ ?_⟩
  rcases hsep x l k hlm hkp with ⟨n, hbet, hnA⟩
  exact ⟨n, hbet.symm, hnA⟩

private lemma preimage_firstReturnLayer_succ_inter_eq {τ : X → X} {A A_minus A_plus : Set X}
    (hcov : A_minus ∪ A ∪ A_plus = Set.univ) (hsep : DynamicallySeparates τ A A_minus A_plus)
    (k : ℕ) :
    τ ⁻¹' (firstReturnLayer τ A (k + 1) ∩ A_minus) =
      (firstReturnLayer τ A (k + 2) ∩ A_minus) ∪
        {x ∈ A ∩ τ ⁻¹' A_minus | firstReturnTime τ A x = ((k + 2 : ℕ) : ℕ∞)} := by
  rcases dynamicallySeparates_iff.mp hsep with ⟨hd_mA, _, _, hbetween⟩
  have hno_pm : ∀ y : X, y ∈ A_plus → τ y ∈ A_minus → False := fun y hyp hym ↦ by
    rcases hbetween y 1 0 hym hyp with ⟨n, hbet, _⟩
    omega
  have hno_mp : ∀ y : X, y ∈ A_minus → τ y ∈ A_plus → False := fun y hym hyp ↦ by
    rcases hbetween y 0 1 hym hyp with ⟨n, hbet, _⟩
    omega
  rw [Set.preimage_inter, preimage_firstReturnLayer_eq, firstReturnLayer_succ]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hret, hτx⟩
    have hx_univ : x ∈ A_minus ∪ A ∪ A_plus := hcov.symm ▸ Set.mem_univ x
    rcases hx_univ with (hxm | hxA) | hxp
    · exact Or.inl ⟨⟨Set.disjoint_left.mp hd_mA hxm, hret⟩, hxm⟩
    · exact Or.inr ⟨⟨hxA, hτx⟩, hret⟩
    · exact (hno_pm x hxp hτx).elim
  · rintro (⟨⟨_, hret⟩, hxm⟩ | ⟨⟨_, hτx⟩, hret⟩)
    · refine ⟨hret, ?_⟩
      have hτx_notA : τ x ∉ A := by
        have hmem : x ∈ τ ⁻¹' firstReturnLayer τ A (k + 1) := by
          rwa [preimage_firstReturnLayer_eq]
        rw [Set.mem_preimage, firstReturnLayer_succ] at hmem
        exact hmem.1
      have hτx_univ : τ x ∈ A_minus ∪ A ∪ A_plus := hcov.symm ▸ Set.mem_univ (τ x)
      rcases hτx_univ with (hτxm | hτxA) | hτxp
      · exact hτxm
      · exact (hτx_notA hτxA).elim
      · exact (hno_mp x hxm hτxp).elim
    · exact ⟨hret, hτx⟩

end DynamicalSeparationSet

section SeparatedWanderingRate

variable {X : Type*} [MeasurableSpace X]

/-- The one-sided (separated) wandering rate $w_N(A, B) = \sum_{n=0}^{N-1}
m\{x \in A \cap \tau^{-1}(B) : \varphi_A(x) > n\}$ counting excursions from $A$ that immediately
enter $B$. -/
noncomputable def separatedWanderingRate (τ : X → X) (m : Measure X) (A B : Set X) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, m.real {x ∈ A ∩ τ ⁻¹' B | (n : ℕ∞) < firstReturnTime τ A x}

/-- Definitional formula for `MeasureTheory.separatedWanderingRate`. -/
lemma separatedWanderingRate_def (τ : X → X) (m : Measure X) (A B : Set X) (N : ℕ) :
    separatedWanderingRate τ m A B N =
      ∑ n ∈ Finset.range N, m.real {x ∈ A ∩ τ ⁻¹' B | (n : ℕ∞) < firstReturnTime τ A x} := by
  rfl

@[simp]
lemma separatedWanderingRate_zero (τ : X → X) (m : Measure X) (A B : Set X) :
    separatedWanderingRate τ m A B 0 = 0 := by
  simp [separatedWanderingRate_def]

/-- One-step recursion for `MeasureTheory.separatedWanderingRate`. -/
lemma separatedWanderingRate_succ (τ : X → X) (m : Measure X) (A B : Set X) (N : ℕ) :
    separatedWanderingRate τ m A B (N + 1) =
      separatedWanderingRate τ m A B N +
        m.real {x ∈ A ∩ τ ⁻¹' B | (N : ℕ∞) < firstReturnTime τ A x} := by
  simp only [separatedWanderingRate_def, Finset.sum_range_succ]

/-- Non-negativity of `MeasureTheory.separatedWanderingRate`. -/
lemma separatedWanderingRate_nonneg (τ : X → X) (m : Measure X) (A B : Set X) (N : ℕ) :
    0 ≤ separatedWanderingRate τ m A B N := by
  rw [separatedWanderingRate_def]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Monotonicity of $N \mapsto w_N(A, B)$. -/
lemma monotone_separatedWanderingRate (τ : X → X) (m : Measure X) (A B : Set X) :
    Monotone (separatedWanderingRate τ m A B) :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [separatedWanderingRate_succ]
    linarith [@measureReal_nonneg _ _ m {x ∈ A ∩ τ ⁻¹' B | (N : ℕ∞) < firstReturnTime τ A x}]

/-- Under a conservative measure-preserving map $\tau$ and a dynamical separation
$X = A_- \sqcup A \sqcup A_+$, for every $k \in \mathbb{N}$ the measure of the one-sided layer
$A_{k+1} \cap A_-$ equals the excursion-tail measure
$m\{x \in A \cap \tau^{-1}(A_-) : \varphi_A(x) > k + 1\}$. -/
theorem measure_firstReturnLayer_inter_eq {τ : X → X} {m : Measure X} {A A_minus A_plus : Set X}
    (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (hA : MeasurableSet A)
    (hAm : MeasurableSet A_minus) (hmA : m A ≠ ⊤) (hcov : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus) (k : ℕ) :
    m (firstReturnLayer τ A (k + 1) ∩ A_minus) =
      m {x ∈ A ∩ τ ⁻¹' A_minus | ((k + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} := by
  let C : ℕ → Set X := fun j ↦
    {x ∈ A ∩ τ ⁻¹' A_minus | firstReturnTime τ A x = ((k + j + 2 : ℕ) : ℕ∞)}
  have hC_meas : ∀ j, MeasurableSet (C j) := fun j ↦
    (hA.inter (hmp.measurable hAm)).inter
      (measurable_firstReturnTime hmp.measurable hA (MeasurableSet.singleton _))
  have hC_disj : Pairwise (Disjoint on C) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ hij (by
      have heq : (((k + i + 2 : ℕ) : ℕ∞)) = ((k + j + 2 : ℕ) : ℕ∞) :=
        hxi.2.symm.trans hxj.2
      have hnat : k + i + 2 = k + j + 2 := Nat.cast_injective heq
      omega)
  have hstep : ∀ j : ℕ, m (firstReturnLayer τ A (k + j + 1) ∩ A_minus) =
      m (C j) + m (firstReturnLayer τ A (k + (j + 1) + 1) ∩ A_minus) := fun j ↦ by
    have hm_pre : MeasurableSet (firstReturnLayer τ A (k + j + 1) ∩ A_minus) :=
      (measurableSet_firstReturnLayer hmp.measurable hA (k + j + 1)).inter hAm
    have hd : Disjoint (firstReturnLayer τ A (k + j + 2) ∩ A_minus) (C j) := by
      rw [firstReturnLayer_succ]
      exact Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.1.1 hx2.1.1
    calc m (firstReturnLayer τ A (k + j + 1) ∩ A_minus)
        = m (τ ⁻¹' (firstReturnLayer τ A (k + j + 1) ∩ A_minus)) :=
          (hmp.measure_preimage hm_pre.nullMeasurableSet).symm
      _ = m ((firstReturnLayer τ A (k + j + 2) ∩ A_minus) ∪ C j) := by
          rw [preimage_firstReturnLayer_succ_inter_eq hcov hsep (k + j)]
      _ = m (firstReturnLayer τ A (k + j + 2) ∩ A_minus) + m (C j) :=
          measure_union hd (hC_meas j)
      _ = m (C j) + m (firstReturnLayer τ A (k + (j + 1) + 1) ∩ A_minus) := by
          rw [add_comm, show k + j + 2 = k + (j + 1) + 1 by omega]
  have htel : ∀ J : ℕ, m (firstReturnLayer τ A (k + 1) ∩ A_minus) =
      (∑ j ∈ Finset.range J, m (C j)) + m (firstReturnLayer τ A (k + J + 1) ∩ A_minus) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih => rw [ih, hstep J, Finset.sum_range_succ, ← add_assoc]
  have hlayer_tendsto :
      Tendsto (fun J ↦ m (firstReturnLayer τ A (k + J + 1) ∩ A_minus)) atTop (𝓝 0) := by
    have h0' : Tendsto (fun J ↦ m (firstReturnLayer τ A (J + (k + 1)))) atTop (𝓝 0) :=
      (hcons.tendsto_measure_firstReturnLayer_atTop hmp hA hmA).comp
        (tendsto_add_atTop_nat (k + 1))
    have h0 : Tendsto (fun J ↦ m (firstReturnLayer τ A (k + J + 1))) atTop (𝓝 0) :=
      h0'.congr fun J ↦ by congr 2; omega
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ zero_le) fun J ↦ measure_mono Set.inter_subset_left
  have hsum_tendsto : Tendsto (fun J ↦ ∑ j ∈ Finset.range J, m (C j))
      atTop (𝓝 (∑' j : ℕ, m (C j))) :=
    ENNReal.tendsto_nat_tsum fun j ↦ m (C j)
  have hrhs_tendsto : Tendsto
      (fun J ↦ (∑ j ∈ Finset.range J, m (C j)) + m (firstReturnLayer τ A (k + J + 1) ∩ A_minus))
      atTop (𝓝 ((∑' j : ℕ, m (C j)) + 0)) :=
    hsum_tendsto.add hlayer_tendsto
  have hconst_eq : m (firstReturnLayer τ A (k + 1) ∩ A_minus) = ∑' j : ℕ, m (C j) := by
    have hconst : Tendsto (fun _ : ℕ ↦ m (firstReturnLayer τ A (k + 1) ∩ A_minus))
        atTop (𝓝 (m (firstReturnLayer τ A (k + 1) ∩ A_minus))) := tendsto_const_nhds
    simpa using tendsto_nhds_unique hconst (hrhs_tendsto.congr fun J ↦ (htel J).symm)
  rw [hconst_eq, ← measure_iUnion hC_disj hC_meas]
  have htop_null : m {x ∈ A ∩ τ ⁻¹' A_minus | firstReturnTime τ A x = ⊤} = 0 := by
    have hae := hcons.ae_firstReturnTime_ne_top hA.nullMeasurableSet
    rw [ae_iff] at hae
    refine measure_mono_null (fun x hx ↦ ?_) hae
    push Not
    exact ⟨hx.1.1, hx.2⟩
  have hsplit : {x ∈ A ∩ τ ⁻¹' A_minus | ((k + 1 : ℕ) : ℕ∞) < firstReturnTime τ A x} =
      (⋃ j : ℕ, C j) ∪ {x ∈ A ∩ τ ⁻¹' A_minus | firstReturnTime τ A x = ⊤} := by
    ext x
    cases h : firstReturnTime τ A x using ENat.recTopCoe with
    | top =>
      have hne : ∀ j : ℕ, (⊤ : ℕ∞) ≠ ((k + j + 2 : ℕ) : ℕ∞) :=
        fun j ↦ ENat.top_ne_natCast (k + j + 2)
      have hlt : ((k + 1 : ℕ) : ℕ∞) < ⊤ := ENat.natCast_lt_top (k + 1)
      simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, h, hne, hlt, and_true,
        and_false, exists_false, false_or]
    | coe r =>
      simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, h]
      have h1 : (((k + 1 : ℕ) : ℕ∞) < (r : ℕ∞)) ↔ k + 1 < r := Nat.cast_lt
      have h2 : ∀ j : ℕ, ((r : ℕ∞) = ((k + j + 2 : ℕ) : ℕ∞)) ↔ r = k + j + 2 :=
        fun _ ↦ Nat.cast_inj
      simp only [h1, h2, ENat.natCast_ne_top, and_false, or_false]
      refine ⟨fun ⟨hx, hlt⟩ ↦ ⟨r - (k + 2), hx, by omega⟩, ?_⟩
      rintro ⟨j, hx, hr⟩
      exact ⟨hx, by omega⟩
  have hd_top : Disjoint (⋃ j : ℕ, C j)
      {x ∈ A ∩ τ ⁻¹' A_minus | firstReturnTime τ A x = ⊤} := by
    refine Set.disjoint_left.mpr fun x hx htop ↦ ?_
    rw [Set.mem_iUnion] at hx
    rcases hx with ⟨j, hxj⟩
    exact ENat.natCast_ne_top _ (hxj.2.symm.trans htop.2)
  have hm_top : MeasurableSet {x ∈ A ∩ τ ⁻¹' A_minus | firstReturnTime τ A x = ⊤} :=
    (hA.inter (hmp.measurable hAm)).inter
      (measurable_firstReturnTime hmp.measurable hA (MeasurableSet.singleton _))
  rw [hsplit, measure_union hd_top hm_top, htop_null, add_zero]

/-- **Separated wandering-rate decomposition**: when $\tau$ is conservative and measure-preserving
and $A$ dynamically separates $X = A_- \sqcup A \sqcup A_+$, for every $N \ge 1$,
$w_N(A, A_-) = m(A \cap \tau^{-1}(A_-)) + \sum_{n=1}^{N-1} m(A_n \cap A_-)$. -/
theorem separatedWanderingRate_eq_add_sum {τ : X → X} {m : Measure X} {A A_minus A_plus : Set X}
    (hmp : MeasurePreserving τ m m) (hcons : Conservative τ m) (hA : MeasurableSet A)
    (hAm : MeasurableSet A_minus) (hmA : m A ≠ ⊤) (hcov : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus) {N : ℕ} (hN : 1 ≤ N) :
    separatedWanderingRate τ m A A_minus N =
      m.real (A ∩ τ ⁻¹' A_minus) +
        ∑ n ∈ Finset.Ico 1 N, m.real (firstReturnLayer τ A n ∩ A_minus) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [separatedWanderingRate_def, add_comm 1 M, Finset.sum_range_succ']
  have h0 : {x ∈ A ∩ τ ⁻¹' A_minus | ((0 : ℕ) : ℕ∞) < firstReturnTime τ A x} =
      A ∩ τ ⁻¹' A_minus := by
    ext x
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _
    exact lt_of_lt_of_le (by simp) (one_le_firstReturnTime τ A x)
  have hIco : ∑ n ∈ Finset.Ico 1 (M + 1), m.real (firstReturnLayer τ A n ∩ A_minus) =
      ∑ k ∈ Finset.range M, m.real (firstReturnLayer τ A (k + 1) ∩ A_minus) := by
    simpa [add_comm] using
      (Finset.sum_Ico_eq_sum_range (fun n ↦ m.real (firstReturnLayer τ A n ∩ A_minus)) 1 (M + 1))
  rw [h0, hIco, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [measureReal_def, measure_firstReturnLayer_inter_eq hmp hcons hA hAm hmA hcov hsep k]

/-- **Transfer-operator form of the separated wandering rate**: under the hypotheses of
`MeasureTheory.separatedWanderingRate_eq_add_sum` and any transfer operator $P$ for $(\tau, m)$,
$w_N(A, A_-) = m(A \cap \tau^{-1}(A_-)) + \sum_{n=1}^{N-1} \int_A P^n(\mathbf{1}_{A_n \cap A_-})
\,dm$. -/
theorem separatedWanderingRate_eq_add_sum_setIntegral {τ : X → X} {m : Measure X}
    {P : (X → ℝ) → (X → ℝ)} {A A_minus A_plus : Set X} (hmp : MeasurePreserving τ m m)
    (hcons : Conservative τ m) (hP : IsTransferOperator τ m P) (hA : MeasurableSet A)
    (hAm : MeasurableSet A_minus) (hmA : m A ≠ ⊤) (hcov : A_minus ∪ A ∪ A_plus = Set.univ)
    (hsep : DynamicallySeparates τ A A_minus A_plus) {N : ℕ} (hN : 1 ≤ N) :
    separatedWanderingRate τ m A A_minus N =
      m.real (A ∩ τ ⁻¹' A_minus) +
        ∑ n ∈ Finset.Ico 1 N,
          ∫ x in A, P^[n] ((firstReturnLayer τ A n ∩ A_minus).indicator 1) x ∂m := by
  rw [separatedWanderingRate_eq_add_sum hmp hcons hA hAm hmA hcov hsep hN]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hSm : MeasurableSet (firstReturnLayer τ A n ∩ A_minus) :=
    (measurableSet_firstReturnLayer hmp.measurable hA n).inter hAm
  have hSf : m (firstReturnLayer τ A n ∩ A_minus) ≠ ⊤ := by
    have hLn_fin : m (firstReturnLayer τ A n) ≠ ⊤ := by
      rw [measure_firstReturnLayer_eq hmp hA hmA n]
      exact ne_top_of_le_ne_top hmA (measure_mono fun _ hx ↦ hx.1)
    exact ne_top_of_le_ne_top hLn_fin (measure_mono Set.inter_subset_left)
  have hsub : firstReturnLayer τ A n ∩ A_minus ⊆ τ^[n] ⁻¹' A :=
    Set.inter_subset_left.trans (firstReturnLayer_subset_preimage_iterate τ A n)
  exact (setIntegral_iterate_transferOperator_indicator_eq hmp hP hA hSm hSf n hsub).symm

end SeparatedWanderingRate

/-! ### 5. Strong Distributional Convergence and Nontrivial Witnesses -/

section StrongDistributionalConvergence

variable {X : Type*} [MeasurableSpace X]

/-- A sequence of real-valued observables $L_N : X \to \mathbb{R}$ converges *strongly in
distribution* to a Borel probability measure $\mu_{\mathrm{lim}}$ on $\mathbb{R}$ with respect to
a reference measure $m$ on $X$ if each $L_N$ is $m$-almost-everywhere measurable and for every
probability measure $m_1 \ll m$, the pushforward laws $(L_N)_* m_1$ converge weakly to
$\mu_{\mathrm{lim}}$ as $N \to \infty$. -/
def TendstoStronglyInDistribution (m : Measure X) (L : ℕ → X → ℝ) (μ_lim : Measure ℝ)
    [IsProbabilityMeasure μ_lim] : Prop :=
  (∀ N, AEMeasurable (L N) m) ∧
    ∀ (m₁ : Measure X) [IsProbabilityMeasure m₁], m₁ ≪ m →
      Tendsto (fun N : ℕ ↦ (m₁.map (L N)).toProbabilityMeasure) atTop
        (𝓝 μ_lim.toProbabilityMeasure)

/-- Definitional formula for `MeasureTheory.TendstoStronglyInDistribution`. -/
lemma tendstoStronglyInDistribution_def (m : Measure X) (L : ℕ → X → ℝ) (μ_lim : Measure ℝ)
    [IsProbabilityMeasure μ_lim] :
    TendstoStronglyInDistribution m L μ_lim =
      ((∀ N, AEMeasurable (L N) m) ∧
        ∀ (m₁ : Measure X) [IsProbabilityMeasure m₁], m₁ ≪ m →
          Tendsto (fun N : ℕ ↦ (m₁.map (L N)).toProbabilityMeasure) atTop
            (𝓝 μ_lim.toProbabilityMeasure)) := by rfl

@[simp]
lemma tendstoStronglyInDistribution_iff {m : Measure X} {L : ℕ → X → ℝ} {μ_lim : Measure ℝ}
    [IsProbabilityMeasure μ_lim] :
    TendstoStronglyInDistribution m L μ_lim ↔
      (∀ N, AEMeasurable (L N) m) ∧
        ∀ (m₁ : Measure X) [IsProbabilityMeasure m₁], m₁ ≪ m →
          Tendsto (fun N : ℕ ↦ (m₁.map (L N)).toProbabilityMeasure) atTop
            (𝓝 μ_lim.toProbabilityMeasure) := by rfl

/-- Composing a strongly distributionally convergent sequence $L_N$ with any random element
$Y : \Omega \to X$ whose law $P_* Y$ is absolutely continuous with respect to $m$ yields ordinary
distributional convergence (`MeasureTheory.TendstoInDistribution`) to any random variable $Z$
having law $\mu_{\mathrm{lim}}$. -/
theorem TendstoStronglyInDistribution.tendstoInDistribution_of_absolutelyContinuous
    {m : Measure X} {L : ℕ → X → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    (h : TendstoStronglyInDistribution m L μ_lim)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → X}
    (hY : AEMeasurable Y P) (hac : P.map Y ≪ m)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z μ_lim μ') :
    TendstoInDistribution (fun N ω ↦ L N (Y ω)) atTop Z (fun _ ↦ P) μ' := by
  rcases tendstoStronglyInDistribution_iff.mp h with ⟨hL, htend_all⟩
  refine ⟨fun N ↦ ((hL N).mono_ac hac).comp_aemeasurable hY, hZ.aemeasurable, ?_⟩
  have htend := htend_all (P.map Y) hac
  have hlim : (⟨μ'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
      μ_lim.toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    simpa using hZ.map_eq
  rw [hlim]
  refine htend.congr fun N ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Measure.coe_toProbabilityMeasure, ProbabilityMeasure.coe_mk]
  exact AEMeasurable.map_map_of_aemeasurable ((hL N).mono_ac hac) hY

/-- Direct specialization of
`MeasureTheory.TendstoStronglyInDistribution.tendstoInDistribution_of_absolutelyContinuous` to an
absolutely continuous probability measure $m_1 \ll m$ on $X$ and `id` on $(\mathbb{R},
\mu_{\mathrm{lim}})$. -/
theorem TendstoStronglyInDistribution.tendstoInDistribution_id
    {m m₁ : Measure X} [IsProbabilityMeasure m₁] {L : ℕ → X → ℝ} {μ_lim : Measure ℝ}
    [IsProbabilityMeasure μ_lim] (h : TendstoStronglyInDistribution m L μ_lim) (hm₁ : m₁ ≪ m) :
    TendstoInDistribution L atTop id (fun _ ↦ m₁) μ_lim :=
  h.tendstoInDistribution_of_absolutelyContinuous aemeasurable_id
    (by simpa [Measure.map_id] using hm₁) ⟨aemeasurable_id, Measure.map_id⟩

/-- Stability of `MeasureTheory.TendstoStronglyInDistribution` under eventual $m$-almost-everywhere
congruence. -/
theorem TendstoStronglyInDistribution.eventually_congr_ae
    {m : Measure X} {L L' : ℕ → X → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    (h : TendstoStronglyInDistribution m L μ_lim) (hL' : ∀ N, AEMeasurable (L' N) m)
    (heq : ∀ᶠ N in atTop, L N =ᵐ[m] L' N) :
    TendstoStronglyInDistribution m L' μ_lim := by
  rcases tendstoStronglyInDistribution_iff.mp h with ⟨_, htend⟩
  rw [tendstoStronglyInDistribution_iff]
  refine ⟨hL', fun m₁ _ hm₁ ↦ (htend m₁ hm₁).congr' ?_⟩
  filter_upwards [heq] with N hN
  apply ProbabilityMeasure.toMeasure_injective
  simpa using Measure.map_congr (hm₁.ae_eq hN)

/-- Stability of `MeasureTheory.TendstoStronglyInDistribution` under $m$-almost-everywhere
congruence at every index $N$. -/
theorem TendstoStronglyInDistribution.congr_ae
    {m : Measure X} {L L' : ℕ → X → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    (h : TendstoStronglyInDistribution m L μ_lim) (heq : ∀ N, L N =ᵐ[m] L' N) :
    TendstoStronglyInDistribution m L' μ_lim :=
  h.eventually_congr_ae
    (fun N ↦ ((tendstoStronglyInDistribution_iff.mp h).1 N).congr (heq N))
    (Filter.Eventually.of_forall heq)

/-- Continuous mapping theorem for `MeasureTheory.TendstoStronglyInDistribution`. -/
theorem TendstoStronglyInDistribution.continuous_comp
    {m : Measure X} {L : ℕ → X → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    (h : TendstoStronglyInDistribution m L μ_lim) {g : ℝ → ℝ} (hg : Continuous g) :
    TendstoStronglyInDistribution m (fun N x ↦ g (L N x)) (μ_lim.map g) := by
  rcases tendstoStronglyInDistribution_iff.mp h with ⟨hL, htend⟩
  rw [tendstoStronglyInDistribution_iff]
  refine ⟨fun N ↦ hg.measurable.comp_aemeasurable (hL N), fun m₁ _ hm₁ ↦ ?_⟩
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (htend m₁ hm₁) hg
  have hlim : (μ_lim.toProbabilityMeasure).map g = (μ_lim.map g).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    rfl
  rw [← hlim]
  refine hmap.congr fun N ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure]
  exact AEMeasurable.map_map_of_aemeasurable hg.aemeasurable ((hL N).mono_ac hm₁)

/-- Deterministic Slutsky rescaling for `MeasureTheory.TendstoStronglyInDistribution`: if
$r_N \to c$ in $\mathbb{R}$, then $r_N L_N$ converges strongly in distribution to the rescaled
pushforward law $(y \mapsto c y)_* \mu_{\mathrm{lim}}$. -/
theorem TendstoStronglyInDistribution.const_mul_of_tendsto
    {m : Measure X} {L : ℕ → X → ℝ} {μ_lim : Measure ℝ} [IsProbabilityMeasure μ_lim]
    (h : TendstoStronglyInDistribution m L μ_lim) {r : ℕ → ℝ} {c : ℝ}
    (hr : Tendsto r atTop (𝓝 c)) :
    TendstoStronglyInDistribution m (fun N x ↦ r N * L N x) (μ_lim.map (c * ·)) := by
  have hL_meas := (tendstoStronglyInDistribution_iff.mp h).1
  rw [tendstoStronglyInDistribution_iff]
  refine ⟨fun N ↦ (hL_meas N).const_mul (r N), fun m₁ _ hm₁ ↦ ?_⟩
  have hL : TendstoInDistribution L atTop id (fun _ ↦ m₁) μ_lim :=
    h.tendstoInDistribution_id hm₁
  have hr_meas : TendstoInMeasure m₁ (fun N (_ : X) ↦ r N) atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun _ ↦ hr)
  have hslutsky := hL.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (continuous_snd.mul continuous_fst) hr_meas
    (fun _ ↦ aemeasurable_const)
  have hlim : (⟨μ_lim.map (fun ω ↦ c * id ω), inferInstance⟩ : ProbabilityMeasure ℝ) =
      (μ_lim.map (c * ·)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective rfl
  have ht := hslutsky.tendsto
  rw [hlim] at ht
  exact ht.congr fun _ ↦ ProbabilityMeasure.toMeasure_injective rfl

/-- Normalization transfer for `MeasureTheory.TendstoStronglyInDistribution`: if $S_N / a_N$
converges strongly in distribution to $\mu_{\mathrm{lim}}$, $a_N \neq 0$ eventually, and
$a_N / b_N \to c$, then $S_N / b_N$ converges strongly in distribution to
$(y \mapsto c y)_* \mu_{\mathrm{lim}}$. -/
theorem TendstoStronglyInDistribution.rescale_of_tendsto_div
    {m : Measure X} {S : ℕ → X → ℝ} {a b : ℕ → ℝ} {μ_lim : Measure ℝ}
    [IsProbabilityMeasure μ_lim]
    (h : TendstoStronglyInDistribution m (fun N x ↦ S N x / a N) μ_lim)
    (hS : ∀ N, AEMeasurable (S N) m) (ha : ∀ᶠ N in atTop, a N ≠ 0)
    {c : ℝ} (hr : Tendsto (fun N ↦ a N / b N) atTop (𝓝 c)) :
    TendstoStronglyInDistribution m (fun N x ↦ S N x / b N) (μ_lim.map (c * ·)) := by
  refine (h.const_mul_of_tendsto hr).eventually_congr_ae
    (fun N ↦ (hS N).div_const (b N)) ?_
  filter_upwards [ha] with N haN
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [div_mul_div_cancel₀' haN]

/-- Constant sequences converge strongly in distribution to the Dirac measure at the constant. -/
theorem tendstoStronglyInDistribution_const (m : Measure X) (c : ℝ) :
    TendstoStronglyInDistribution m (fun _ _ ↦ c) (Measure.dirac c) := by
  rw [tendstoStronglyInDistribution_iff]
  refine ⟨fun _ ↦ aemeasurable_const, fun m₁ _ _ ↦ ?_⟩
  have hmap : ∀ N : ℕ, (m₁.map (fun _ : X ↦ c)).toProbabilityMeasure =
      (Measure.dirac c).toProbabilityMeasure := fun _ ↦ by
    apply ProbabilityMeasure.toMeasure_injective
    simp [Measure.map_const]
  exact tendsto_const_nhds.congr fun N ↦ (hmap N).symm

end StrongDistributionalConvergence

section Witnesses

/-- Concrete evaluation of the wandering rate at horizon $2$ for Boolean negation on
$(\mathrm{Bool}, \text{`uniformBoolMeasure`})$ with $A = \{\mathrm{true}\}$. -/
theorem wanderingRate_not_uniformBoolMeasure_singleton_true :
    wanderingRate Bool.not uniformBoolMeasure ({true} : Set Bool) 2 = 1 := by
  have hret : firstReturnTime Bool.not ({true} : Set Bool) true = ((2 : ℕ) : ℕ∞) := by
    rw [firstReturnTime_eq_nat_iff]
    refine ⟨by decide, by decide, fun m hm1 hlt ↦ ?_⟩
    have hm : m = 1 := by omega
    subst hm
    decide
  have h0 : {x ∈ ({true} : Set Bool) | ((0 : ℕ) : ℕ∞) < firstReturnTime Bool.not {true} x} =
      {true} := by
    ext b; cases b <;> simp [hret]
  have h1 : {x ∈ ({true} : Set Bool) | ((1 : ℕ) : ℕ∞) < firstReturnTime Bool.not {true} x} =
      {true} := by
    ext b; cases b <;> simp [hret]
  rw [wanderingRate_succ, wanderingRate_succ, wanderingRate_zero, zero_add, h0, h1]
  simp only [measureReal_def, uniformBoolMeasure_singleton]
  norm_num

/-- The indicator observable $\mathbf{1}_{\{\mathrm{true}\}}$ is uniformly sweeping on
$\{\mathrm{true}\}$ for $(\mathrm{Bool}.\mathrm{not}, \text{`uniformBoolMeasure`})$. -/
theorem isUniformlySweeping_not_uniformBoolMeasure_singleton_true :
    IsUniformlySweeping Bool.not uniformBoolMeasure ({true} : Set Bool)
      ((1 : ℝ) • ({true} : Set Bool).indicator 1) := by
  refine isUniformlySweeping_smul_indicator measurePreserving_not_uniformBoolMeasure
    (MeasurableSet.singleton true) ?_ (measure_ne_top _ _) zero_lt_one
  rw [uniformBoolMeasure_singleton]
  exact ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top

/-- On $\mathbb{Z}$ under the unit shift $x \mapsto x + 1$, the singleton $\{0\}$ dynamically
separates $\{x < 0\}$ and $\{x > 0\}$. -/
theorem dynamicallySeparates_int_add_one_zero :
    DynamicallySeparates (· + 1 : ℤ → ℤ) ({0} : Set ℤ) {x : ℤ | x < 0} {x : ℤ | 0 < x} := by
  have hiter : ∀ (n : ℕ) (x : ℤ), ((· + 1 : ℤ → ℤ)^[n]) x = x + (n : ℤ) := by
    intro n x
    induction n generalizing x with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply, ih]; omega
  rw [dynamicallySeparates_iff]
  refine ⟨?_, ?_, ?_, fun x k l hkm hlp ↦ ?_⟩
  · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hz1 hz2; omega
  · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq] at hz1 hz2; omega
  · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
      simp only [Set.mem_ofPred_eq] at hz1 hz2; omega
  · simp only [hiter, Set.mem_ofPred_eq] at hkm hlp
    have hxneg : 0 < -x := by omega
    have hcoe : (((-x).toNat : ℕ) : ℤ) = -x := Int.toNat_of_nonneg hxneg.le
    refine ⟨(-x).toNat, Or.inl ⟨?_, ?_⟩, ?_⟩
    · exact_mod_cast (show (k : ℤ) < ((-x).toNat : ℤ) by linarith [hkm, hcoe])
    · exact_mod_cast (show ((-x).toNat : ℤ) < (l : ℤ) by linarith [hlp, hcoe])
    · simp only [hiter, Set.mem_singleton_iff, hcoe]
      omega

/-- Concrete strong distributional convergence witness: the deterministic vanishing sequence
$L_N(b) = (N + 1)^{-1}$ on $(\mathrm{Bool}, \text{`uniformBoolMeasure`})$ converges strongly in
distribution to $\delta_0$. -/
theorem tendstoStronglyInDistribution_inv_succ_uniformBoolMeasure :
    TendstoStronglyInDistribution uniformBoolMeasure
      (fun N (_ : Bool) ↦ (((N + 1 : ℕ) : ℝ))⁻¹) (Measure.dirac 0) := by
  have h1 := (tendstoStronglyInDistribution_const uniformBoolMeasure 1).const_mul_of_tendsto
    (r := fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹)
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  have hdirac : (Measure.dirac (1 : ℝ)).map ((0 : ℝ) * ·) = Measure.dirac 0 := by
    rw [Measure.map_dirac' (measurable_const_mul (0 : ℝ)) 1, zero_mul]
  simpa [hdirac] using h1

end Witnesses

end MeasureTheory
