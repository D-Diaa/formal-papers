module

public import PaperLib.Probability.Control.PeriodicResetCost.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Tonelli–Fubini Product Representations and Discounted Cost Summability

This module establishes measurability, forward invariance, stationary-to-causal admissibility
embedding, Tonelli–Fubini product and path-space integral representations, discounted cost
summability, finite-horizon convergence, almost-sure pathwise convergence, and non-vacuity
witnesses for periodic-reset controlled transitions:

1. **Regularity hierarchy and policy admissibility**: `IsIntegrableCoreReset` implies
   `IsExpectationBoundedReset`, forward $S$-invariance along admissible causal rollouts
   (`ProbabilityTheory.resetRolloutFin_mem_of_admissibleAt`), and embedding of admissible
   stationary Markov policies into admissible causal policies
   (`ProbabilityTheory.IsAdmissibleStationaryResetPolicy.isAdmissibleCausal`).
2. **Product-measure and path-space representations**: integrability and integral representations
   of `resetStepRealizedCost`, `expectedEpochCost`, `expectedFiniteResetCost`, and
   `expectedInfiniteResetCost` on finite products $(W^{n+1}, \mu^{\otimes (n+1)})$ and on the
   infinite product space $(W^{\mathbb{N}}, \mu^{\otimes \mathbb{N}})$, together with shift
   invariance for stationary policies.
3. **Discounted summability, convergence, and witnesses**: absolute summability of
   $\gamma^n c_n(\pi, x_0, t_0)$, convergence $J_{\pi, N} \to J_\pi$, almost-sure pathwise
   summability and $L^1$ integrability of $\sum_{n=0}^\infty \gamma^n C_n$, and positive and
   negative non-vacuity witnesses on $\mathbb{R}$.

## Main declarations

* `ProbabilityTheory.IsIntegrableCoreReset.isExpectationBounded`: integrable-core regularity implies
  expectation-bounded regularity.
* `ProbabilityTheory.resetRolloutFin_mem_of_admissibleAt`,
  `ProbabilityTheory.IsAdmissibleCausalResetAt.step_mem`: forward $S$-invariance along rollouts.
* `ProbabilityTheory.IsAdmissibleStationaryResetPolicy.isAdmissibleCausal`: embedding of admissible
  stationary Markov policies into admissible causal policies.
* `ProbabilityTheory.integrable_resetStepRealizedCost_pi`,
  `ProbabilityTheory.integrable_resetStepRealizedCost_infinitePi`: product and path-space
  integrability of realized epoch costs.
* `ProbabilityTheory.expectedEpochCost_eq_integral_pi`,
  `ProbabilityTheory.expectedEpochCost_eq_integral_infinitePi`,
  `ProbabilityTheory.expectedFiniteResetCost_eq_sum`,
  `ProbabilityTheory.expectedFiniteResetCost_shift_ofStationary_eq`,
  `ProbabilityTheory.expectedFiniteResetCost_eq_integral_pi`,
  `ProbabilityTheory.expectedFiniteResetCost_eq_integral_infinitePi`: Tonelli–Fubini
  representations and finite-horizon expansions.
* `ProbabilityTheory.summable_discount_expectedEpochCost`,
  `ProbabilityTheory.summable_abs_discount_expectedEpochCost`,
  `ProbabilityTheory.tendsto_expectedFiniteResetCost`,
  `ProbabilityTheory.ae_summable_resetStepRealizedCost`,
  `ProbabilityTheory.integrable_tsum_resetStepRealizedCost`,
  `ProbabilityTheory.expectedInfiniteResetCost_eq_integral_infinitePi`: discounted summability,
  finite-horizon convergence, and infinite-horizon path-space expectation identity.
* `ProbabilityTheory.exists_periodicReset_regular_and_admissible_real`,
  `ProbabilityTheory.exists_not_periodicReset_regular_and_admissible_real`: positive and negative
  non-vacuity witnesses on $\mathbb{R}$.
-/

@[expose] public section

namespace ProbabilityTheory

section ProductMeasureHelpers

open MeasureTheory

variable {W : Type*} [MeasurableSpace W]

private lemma integrable_pi_of_slice_bound (μ : Measure W) [IsProbabilityMeasure μ]
    {n : ℕ} {F : (Fin (n + 1) → W) → ℝ} (hFm : Measurable F) (hF_nn : ∀ v, 0 ≤ F v) {C : ℝ}
    (hslice : ∀ v : Fin n → W, Integrable (fun w : W ↦ F (Fin.snoc v w)) μ ∧
      (∫ w : W, F (Fin.snoc v w) ∂μ) ≤ C) :
    Integrable F (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) ∧
      (∫ v : Fin (n + 1) → W, F v ∂(Measure.pi (fun _ : Fin (n + 1) ↦ μ))) ≤ C := by
  let mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm
  have hsnoc : ∀ p : W × (Fin n → W),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ W) (Fin.last n)).symm p =
        Fin.snoc p.2 p.1 := fun p ↦ by
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hfn : F ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ W) (Fin.last n)).symm =
      fun p : W × (Fin n → W) ↦ F (Fin.snoc p.2 p.1) :=
    funext fun p ↦ congrArg F (hsnoc p)
  have hpm : Measurable (fun p : W × (Fin n → W) ↦ F (Fin.snoc p.2 p.1)) := by
    rw [← hfn]; exact hFm.comp (MeasurableEquiv.measurable _)
  have hint_prod : Integrable (fun p : W × (Fin n → W) ↦ F (Fin.snoc p.2 p.1))
      (μ.prod (Measure.pi (fun _ : Fin n ↦ μ))) := by
    rw [integrable_prod_iff' hpm.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun y ↦ (hslice y).1,
      Integrable.of_bound hpm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable C
        (Filter.Eventually.of_forall fun y ↦ ?_)⟩
    have heq : (∫ x : W, ‖F (Fin.snoc y x)‖ ∂μ) = ∫ x : W, F (Fin.snoc y x) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn _)])
    rw [heq, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x ↦ hF_nn _)]
    exact (hslice y).2
  have hint : Integrable F (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) := by
    rw [← hfn] at hint_prod
    exact (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hint_prod
  refine ⟨hint, ?_⟩
  rw [← mp.integral_comp']
  simp_rw [hsnoc]
  rw [integral_prod_symm _ hint_prod]
  have hC_int : C = ∫ _ : Fin n → W, C ∂(Measure.pi (fun _ : Fin n ↦ μ)) := by simp
  rw [hC_int]
  exact integral_mono hint_prod.integral_prod_right (integrable_const C) fun y ↦ (hslice y).2

private lemma measurePreserving_infinitePi_prefix (μ : Measure W)
    [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (fun ω : ℕ → W ↦ fun i : Fin m ↦ ω i.1)
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) (Measure.pi (fun _ : Fin m ↦ μ)) :=
  ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1, by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]⟩

private lemma integral_infinitePi_prefix (μ : Measure W) [IsProbabilityMeasure μ]
    (m : ℕ) (F : (Fin m → W) → ℝ)
    (hFm : AEStronglyMeasurable F (Measure.pi (fun _ : Fin m ↦ μ))) :
    ∫ ω : ℕ → W, F (fun i : Fin m ↦ ω i.1) ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) =
      ∫ v : Fin m → W, F v ∂(Measure.pi (fun _ : Fin m ↦ μ)) := by
  have mp := measurePreserving_infinitePi_prefix μ m
  rw [← mp.map_eq] at hFm ⊢; exact (integral_map mp.measurable.aemeasurable hFm).symm

end ProductMeasureHelpers

section MeasurableSystemAndFubini

open MeasureTheory Finset

variable {X U W : Type*} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]

private lemma integrable_and_integral_le_of_envelope {μ : Measure W} {f B : W → ℝ}
    (hB : Integrable B μ) (hf_meas : Measurable f) (hf_nn : ∀ w : W, 0 ≤ f w)
    (hf_le : ∀ w : W, f w ≤ B w) :
    Integrable f μ ∧ (∫ w : W, f w ∂μ) ≤ ∫ w : W, B w ∂μ := by
  have hint : Integrable f μ := hB.mono' hf_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn w)]; exact hf_le w)
  exact ⟨hint, integral_mono hint hB hf_le⟩

/-- Under `IsMeasurablePeriodicReset`, $\mu$-integrable-core regularity implies
$\mu$-expectation-bounded regularity with bound $C = \int_W B(w)\,\mathrm{d}\mu(w)$. -/
theorem IsIntegrableCoreReset.isExpectationBounded {μ : Measure W} {S : Set X} {k : ℕ}
    {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ}
    {s : X → ℕ → W → ℝ} (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hc : IsIntegrableCoreReset μ S k U₀ g s) :
    IsExpectationBoundedReset μ S k U₀ g s := by
  rcases hc with ⟨B, hB_int, hB_nn, hg_le, hs_le⟩
  refine ⟨∫ w, B w ∂μ, integral_nonneg hB_nn, fun ξ hξ τ hτ u hu ↦ ?_, fun x hx t ht ↦ ?_⟩
  · exact integrable_and_integral_le_of_envelope hB_int
      (hm.2.1.comp (measurable_const.prodMk
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
      (hm.2.2.2.1 ξ τ u) (hg_le ξ hξ τ hτ u hu)
  · exact integrable_and_integral_le_of_envelope hB_int
      (hm.2.2.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
      (hm.2.2.2.2.1 x t) (hs_le x hx t ht)

/-- Forward invariance of $S$ along finite-prefix causal rollouts under local admissibility. -/
theorem resetRolloutFin_mem_of_admissibleAt {S : Set X} {ζ : X} (hζ : ζ ∈ S) {k : ℕ}
    {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ}
    {s : X → ℕ → W → ℝ} (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    {π : CausalResetPolicy X U W} {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) :
    ∀ (n : ℕ) (v : Fin n → W), (resetRolloutFin ζ h π x₀ t₀ n v).1 ∈ S
  | 0, _ => hx₀
  | n + 1, v => by
    let vInit : Fin n → W := fun i ↦ v i.castSucc
    have hx_n := resetRolloutFin_mem_of_admissibleAt hζ hm hx₀ ha n vInit
    exact hm.2.2.2.2.2.2 _ (pseudoState_mem hζ hx_n _) _ ((ha n).2.2 vInit).2.1
      _ ((ha n).2.2 vInit).2.2 (v (Fin.last n))

/-- One-step forward invariance of $S$ from $(x_0, t_0)$ under local causal admissibility. -/
lemma IsAdmissibleCausalResetAt.step_mem {S : Set X} {ζ : X} (hζ : ζ ∈ S) {k : ℕ}
    {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ}
    {s : X → ℕ → W → ℝ} (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    {π : CausalResetPolicy X U W} {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) (w₀ : W) :
    h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
      (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀ ∈ S :=
  hm.2.2.2.2.2.2 _ (pseudoState_mem hζ hx₀ _) _ ((ha 0).2.2 Fin.elim0).2.1
    _ ((ha 0).2.2 Fin.elim0).2.2 w₀

private lemma measurable_initPrefix (m : ℕ) :
    Measurable (fun v : Fin (m + 1) → W ↦ fun i : Fin m ↦ v i.castSucc) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.castSucc

private lemma measurable_rolloutStep {α : Type*} [MeasurableSpace α] {S : Set X} {ζ : X} {k : ℕ}
    {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ}
    {s : X → ℕ → W → ℝ} (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    {xt : α → X × ℕ} {r : α → Bool} {u : α → U} {w : α → W}
    (hxt : Measurable xt) (hr : Measurable r) (hu : Measurable u) (hw : Measurable w) :
    Measurable (fun a ↦ (h (pseudoState ζ (xt a).1 (r a)) (pseudoAge (xt a).2 (r a)) (u a) (w a),
      pseudoAge (xt a).2 (r a) + 1)) := by
  have hpx : Measurable (fun a ↦ pseudoState ζ (xt a).1 (r a)) := by
    simp_rw [pseudoState_def]; exact Measurable.ite (hr (measurableSet_singleton true))
      measurable_const hxt.fst
  have hpt : Measurable (fun a ↦ pseudoAge (xt a).2 (r a)) := by
    simp_rw [pseudoAge_def]; exact Measurable.ite (hr (measurableSet_singleton true))
      measurable_const hxt.snd
  exact (hm.1.comp (hpx.prodMk (hpt.prodMk (hu.prodMk hw)))).prodMk
    ((measurable_add_const 1).comp hpt)

private lemma measurable_resetRolloutFin_at {S : Set X} {ζ : X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) {π : CausalResetPolicy X U W}
    {x₀ : X} {t₀ : ℕ} (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) :
    ∀ n : ℕ, Measurable (fun v : Fin n → W ↦ resetRolloutFin ζ h π x₀ t₀ n v)
  | 0 => measurable_const
  | m + 1 =>
    let hvInit := measurable_initPrefix (W := W) m
    measurable_rolloutStep hm ((measurable_resetRolloutFin_at hm ha m).comp hvInit)
      (((ha m).1).comp hvInit) (((ha m).2.1).comp hvInit) (measurable_pi_apply (Fin.last m))

private lemma measurable_resetStepRealizedCost_at {S : Set X} {ζ : X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) {π : CausalResetPolicy X U W}
    {x₀ : X} {t₀ : ℕ} (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) (n : ℕ) :
    Measurable (fun v : Fin (n + 1) → W ↦ resetStepRealizedCost ζ h g s π x₀ t₀ n v) := by
  have hvInit := measurable_initPrefix (W := W) n
  have hxt := (measurable_resetRolloutFin_at hm ha n).comp hvInit
  have hrm := ((ha n).1).comp hvInit
  have hum := ((ha n).2.1).comp hvInit
  have hw : Measurable (fun v : Fin (n + 1) → W ↦ v (Fin.last n)) :=
    measurable_pi_apply (Fin.last n)
  have hpx : Measurable (fun v : Fin (n + 1) → W ↦
      pseudoState ζ (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).1
        (π.reset x₀ t₀ n (fun i ↦ v i.castSucc))) := by
    simp_rw [pseudoState_def]; exact Measurable.ite (hrm (measurableSet_singleton true))
      measurable_const hxt.fst
  have hpt : Measurable (fun v : Fin (n + 1) → W ↦
      pseudoAge (resetRolloutFin ζ h π x₀ t₀ n (fun i ↦ v i.castSucc)).2
        (π.reset x₀ t₀ n (fun i ↦ v i.castSucc))) := by
    simp_rw [pseudoAge_def]; exact Measurable.ite (hrm (measurableSet_singleton true))
      measurable_const hxt.snd
  exact (hm.2.1.comp (hpx.prodMk (hpt.prodMk (hum.prodMk hw)))).add
    (Measurable.ite (hrm (measurableSet_singleton true))
      (hm.2.2.1.comp (hxt.fst.prodMk (hxt.snd.prodMk hw))) measurable_const)

private lemma stationaryResetRolloutFin_mem_and_le {S : Set X} {ζ : X} (hζ : ζ ∈ S) {k : ℕ}
    (hk : 1 ≤ k) {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ}
    {s : X → ℕ → W → ℝ} (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    {π : StationaryResetPolicy X U} (hπ : IsAdmissibleStationaryResetPolicy S ζ k U₀ π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    ∀ (n : ℕ) (v : Fin n → W),
      (stationaryResetRolloutFin ζ h π x₀ t₀ n v).1 ∈ S ∧
        (stationaryResetRolloutFin ζ h π x₀ t₀ n v).2 ≤ k
  | 0, _ => ⟨hx₀, ht₀⟩
  | n + 1, v => by
    let vInit : Fin n → W := fun i ↦ v i.castSucc
    have ⟨hx_n, ht_n⟩ := stationaryResetRolloutFin_mem_and_le hζ hk hm hπ hx₀ ht₀ n vInit
    have htau := hπ.pseudoAge_lt hk hx_n ht_n
    exact ⟨hm.2.2.2.2.2.2 _ (pseudoState_mem hζ hx_n _) _ htau _ (hπ.2.2.2 _ hx_n _ ht_n)
        (v (Fin.last n)), Nat.succ_le_of_lt htau⟩

private lemma measurable_stationaryResetRolloutFin {S : Set X} {ζ : X} {k : ℕ} {U₀ : X → ℕ → Set U}
    {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) {π : StationaryResetPolicy X U}
    (hπ : IsAdmissibleStationaryResetPolicy S ζ k U₀ π) (x₀ : X) (t₀ : ℕ) :
    ∀ n : ℕ, Measurable (fun v : Fin n → W ↦ stationaryResetRolloutFin ζ h π x₀ t₀ n v)
  | 0 => measurable_const
  | m + 1 =>
    let hvInit := measurable_initPrefix (W := W) m
    let hxt := (measurable_stationaryResetRolloutFin hm hπ x₀ t₀ m).comp hvInit
    measurable_rolloutStep hm hxt (hπ.1.comp hxt) (hπ.2.1.comp hxt)
      (measurable_pi_apply (Fin.last m))

/-- Every admissible `StationaryResetPolicy` embeds via `CausalResetPolicy.ofStationary` into an
admissible `CausalResetPolicy` when $1 \le k$ and $\zeta \in S$. -/
theorem IsAdmissibleStationaryResetPolicy.isAdmissibleCausal {S : Set X} {ζ : X} (hζ : ζ ∈ S)
    {k : ℕ} (hk : 1 ≤ k) {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X}
    {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) {π : StationaryResetPolicy X U}
    (hπ : IsAdmissibleStationaryResetPolicy S ζ k U₀ π) :
    IsAdmissibleCausalResetPolicy S ζ k U₀ h (CausalResetPolicy.ofStationary ζ h π) := by
  intro x₀ hx₀ t₀ ht₀ n
  have hroll_m := measurable_stationaryResetRolloutFin hm hπ x₀ t₀ n
  refine ⟨hπ.1.comp hroll_m, hπ.2.1.comp hroll_m, fun v ↦ ?_⟩
  simp only [resetRolloutFin_ofStationary, CausalResetPolicy.ofStationary_reset,
    CausalResetPolicy.ofStationary_control]
  have ⟨hx_n, ht_n⟩ := stationaryResetRolloutFin_mem_and_le hζ hk hm hπ hx₀ ht₀ n v
  exact ⟨ht_n, hπ.pseudoAge_lt hk hx_n ht_n, hπ.2.2.2 _ hx_n _ ht_n⟩

section FubiniWithFixedData

variable {μ : Measure W} [IsProbabilityMeasure μ] {S : Set X} {ζ : X} {k : ℕ}
  {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}

private lemma resetStepRealizedCost_pi_integrable_and_le_at (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) {C : ℝ} (hC : 0 ≤ C)
    (hg_bnd : ∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ,
      Integrable (fun w : W ↦ g ξ τ u w) μ ∧ (∫ w : W, g ξ τ u w ∂μ) ≤ C)
    (hs_bnd : ∀ x ∈ S, ∀ t ≤ k,
      Integrable (fun w : W ↦ s x t w) μ ∧ (∫ w : W, s x t w ∂μ) ≤ C)
    {π : CausalResetPolicy X U W} {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) (n : ℕ) :
    Integrable (fun v : Fin (n + 1) → W ↦ resetStepRealizedCost ζ h g s π x₀ t₀ n v)
        (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) ∧
      (∫ v : Fin (n + 1) → W, resetStepRealizedCost ζ h g s π x₀ t₀ n v
        ∂(Measure.pi (fun _ : Fin (n + 1) ↦ μ))) ≤ 2 * C := by
  refine integrable_pi_of_slice_bound μ (measurable_resetStepRealizedCost_at hm ha n)
    (resetStepRealizedCost_nonneg hm.2.2.2.1 hm.2.2.2.2.1 π x₀ t₀ n) fun vInit ↦ ?_
  have hinit_eq : ∀ w : W,
      (fun i : Fin n ↦ (Fin.snoc vInit w : Fin (n + 1) → W) i.castSucc) = vInit := fun w ↦ by
    ext i; simp only [Fin.snoc_castSucc]
  have hfn : (fun w : W ↦ resetStepRealizedCost ζ h g s π x₀ t₀ n (Fin.snoc vInit w)) =
      fun w : W ↦ g
          (pseudoState ζ (resetRolloutFin ζ h π x₀ t₀ n vInit).1 (π.reset x₀ t₀ n vInit))
          (pseudoAge (resetRolloutFin ζ h π x₀ t₀ n vInit).2 (π.reset x₀ t₀ n vInit))
          (π.control x₀ t₀ n vInit) w +
        if π.reset x₀ t₀ n vInit then
          s (resetRolloutFin ζ h π x₀ t₀ n vInit).1 (resetRolloutFin ζ h π x₀ t₀ n vInit).2 w
        else 0 := funext fun w ↦ by rw [resetStepRealizedCost_apply, hinit_eq w, Fin.snoc_last]
  rw [hfn]
  have hx_mem := resetRolloutFin_mem_of_admissibleAt hζ hm hx₀ ha n vInit
  have hpseudo_mem := pseudoState_mem hζ hx_mem (π.reset x₀ t₀ n vInit)
  have ⟨hg_int, hg_le⟩ := hg_bnd _ hpseudo_mem _ ((ha n).2.2 vInit).2.1 _ ((ha n).2.2 vInit).2.2
  have ⟨hr_int, hr_le⟩ : Integrable (fun w : W ↦
        if π.reset x₀ t₀ n vInit then
          s (resetRolloutFin ζ h π x₀ t₀ n vInit).1 (resetRolloutFin ζ h π x₀ t₀ n vInit).2 w
        else 0) μ ∧
      (∫ w : W, (if π.reset x₀ t₀ n vInit then
          s (resetRolloutFin ζ h π x₀ t₀ n vInit).1 (resetRolloutFin ζ h π x₀ t₀ n vInit).2 w
        else 0) ∂μ) ≤ C := by
    cases π.reset x₀ t₀ n vInit <;>
      [simp [hC]; simpa using hs_bnd _ hx_mem _ ((ha n).2.2 vInit).1]
  exact ⟨hg_int.add hr_int, by rw [integral_add hg_int hr_int]; linarith⟩

private lemma integrable_resetStepRealizedCost_pi_at (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) (n : ℕ) :
    Integrable (fun v : Fin (n + 1) → W ↦ resetStepRealizedCost ζ h g s π x₀ t₀ n v)
      (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  exact (resetStepRealizedCost_pi_integrable_and_le_at hζ hm hC hg_bnd hs_bnd hx₀ ha n).1

/-- Finite-product integrability of `resetStepRealizedCost` on $(W^{n+1}, \mu^{\otimes (n+1)})$. -/
theorem integrable_resetStepRealizedCost_pi (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (n : ℕ) :
    Integrable (fun v : Fin (n + 1) → W ↦ resetStepRealizedCost ζ h g s π x₀ t₀ n v)
      (Measure.pi (fun _ : Fin (n + 1) ↦ μ)) :=
  integrable_resetStepRealizedCost_pi_at hζ hm hb hx₀ (hπ x₀ hx₀ t₀ ht₀) n

/-- Cylinder-lift integrability of `resetStepRealizedCost` under
`Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem integrable_resetStepRealizedCost_infinitePi (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (n : ℕ) :
    Integrable (fun ω : ℕ → W ↦ resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  (measurePreserving_infinitePi_prefix μ (n + 1)).integrable_comp_of_integrable
    (integrable_resetStepRealizedCost_pi hζ hm hb hπ hx₀ ht₀ n)

private lemma expectedEpochCost_eq_integral_pi_at (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s) :
    ∀ (n : ℕ) {π : CausalResetPolicy X U W} {x₀ : X} (_ : x₀ ∈ S) {t₀ : ℕ}
      (_ : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀),
      expectedEpochCost μ ζ h g s n π x₀ t₀ =
        ∫ v : Fin (n + 1) → W, resetStepRealizedCost ζ h g s π x₀ t₀ n v
          ∂(Measure.pi (fun _ : Fin (n + 1) ↦ μ))
  | 0, π, x₀, _, t₀, _ => by
    let mp := (measurePreserving_piUnique (X := fun _ : Fin 1 ↦ W) (μ := fun _ : Fin 1 ↦ μ)).symm
    rw [← mp.integral_comp', expectedEpochCost_zero]
    congr with w₀
    have h0 : (fun _ : Fin 0 ↦ w₀) = Fin.elim0 := Subsingleton.elim _ _
    simp [h0]
  | n + 1, π, x₀, hx₀, t₀, ha => by
    have hint := integrable_resetStepRealizedCost_pi_at hζ hm hb hx₀ ha (n + 1)
    rw [TauCeti.integral_pi_succ (fun _ : Fin (n + 2) ↦ μ),
      integral_prod _ (TauCeti.integrable_pi_succ (fun _ : Fin (n + 2) ↦ μ) hint),
      expectedEpochCost_succ]
    congr with w₀
    simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
    rw [expectedEpochCost_eq_integral_pi_at hζ hm hb n (ha.step_mem hζ hm hx₀ w₀) (ha.shift w₀)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦
      (resetStepRealizedCost_cons ζ h g s π x₀ t₀ w₀ n v).symm)

/-- Tonelli–Fubini product representation of `expectedEpochCost` on
$(W^{n+1}, \mu^{\otimes (n+1)})$. -/
theorem expectedEpochCost_eq_integral_pi (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (n : ℕ) :
    expectedEpochCost μ ζ h g s n π x₀ t₀ =
      ∫ v : Fin (n + 1) → W, resetStepRealizedCost ζ h g s π x₀ t₀ n v
        ∂(Measure.pi (fun _ : Fin (n + 1) ↦ μ)) :=
  expectedEpochCost_eq_integral_pi_at hζ hm hb n hx₀ (hπ x₀ hx₀ t₀ ht₀)

/-- Path-space representation of `expectedEpochCost` on
$(W^{\mathbb{N}}, \mu^{\otimes \mathbb{N}})$. -/
theorem expectedEpochCost_eq_integral_infinitePi (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (n : ℕ) :
    expectedEpochCost μ ζ h g s n π x₀ t₀ =
      ∫ ω : ℕ → W, resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  rw [expectedEpochCost_eq_integral_pi hζ hm hb hπ hx₀ ht₀ n]
  exact (integral_infinitePi_prefix μ (n + 1) _
    (measurable_resetStepRealizedCost_at hm (hπ x₀ hx₀ t₀ ht₀) n).aestronglyMeasurable).symm

/-- $\mu$-integrability of the one-epoch shifted expected cost $w_0 \mapsto
c_m(\pi^{(x_0, t_0, w_0)}, x_1(w_0), t_1(w_0))$ under local causal admissibility. -/
lemma integrable_expectedEpochCost_shift (hζ : ζ ∈ S)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ}
    (ha : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀) (m : ℕ) :
    Integrable (fun w₀ : W ↦
      expectedEpochCost μ ζ h g s m (π.shift x₀ t₀ w₀)
        (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
        (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1)) μ := by
  have hint_prod := TauCeti.integrable_pi_succ (fun _ : Fin (m + 2) ↦ μ)
    (integrable_resetStepRealizedCost_pi_at hζ hm hb hx₀ ha (m + 1))
  refine hint_prod.integral_prod_left.congr (Filter.Eventually.of_forall fun w₀ ↦ ?_)
  simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]
  rw [expectedEpochCost_eq_integral_pi_at hζ hm hb m (ha.step_mem hζ hm hx₀ w₀) (ha.shift w₀)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦
    resetStepRealizedCost_cons ζ h g s π x₀ t₀ w₀ m v)

/-- Local-admissibility version of the finite-horizon expansion
$J_{\pi, N}(x_0, t_0) = \sum_{n=0}^{N-1} \gamma^n c_n(\pi, x_0, t_0)$. -/
lemma expectedFiniteResetCost_eq_sum_at (hζ : ζ ∈ S) (γ : ℝ)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s) :
    ∀ (N : ℕ) {π : CausalResetPolicy X U W} {x₀ : X} (_ : x₀ ∈ S) {t₀ : ℕ}
      (_ : IsAdmissibleCausalResetAt ζ k U₀ h π x₀ t₀),
      expectedFiniteResetCost μ ζ γ h g s N π x₀ t₀ =
        ∑ n ∈ range N, γ ^ n * expectedEpochCost μ ζ h g s n π x₀ t₀
  | 0, _, _, _, _, _ => by simp
  | N + 1, π, x₀, hx₀, t₀, ha => by
    rw [expectedFiniteResetCost_succ, sum_range_succ', pow_zero, one_mul, add_comm]; congr 1
    have hcongr : (∫ w₀, expectedFiniteResetCost μ ζ γ h g s N (π.shift x₀ t₀ w₀)
        (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
        (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1) ∂μ) =
      ∫ w₀, (∑ m ∈ range N, γ ^ m *
        expectedEpochCost μ ζ h g s m (π.shift x₀ t₀ w₀)
          (h (pseudoState ζ x₀ (π.reset x₀ t₀ 0 Fin.elim0))
            (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0)) (π.control x₀ t₀ 0 Fin.elim0) w₀)
          (pseudoAge t₀ (π.reset x₀ t₀ 0 Fin.elim0) + 1)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun w₀ ↦
        expectedFiniteResetCost_eq_sum_at hζ γ hm hb N
          (ha.step_mem hζ hm hx₀ w₀) (ha.shift w₀))
    rw [hcongr, integral_finsetSum _ fun m _ ↦
      (integrable_expectedEpochCost_shift hζ hm hb hx₀ ha m).const_mul (γ ^ m), mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, ← mul_assoc, ← pow_succ', expectedEpochCost_succ]

/-- Expansion of the $N$-epoch expected discounted cost as
$J_{\pi, N}(x_0, t_0) = \sum_{n=0}^{N-1} \gamma^n c_n(\pi, x_0, t_0)$. -/
theorem expectedFiniteResetCost_eq_sum (hζ : ζ ∈ S) (γ : ℝ)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (N : ℕ) :
    expectedFiniteResetCost μ ζ γ h g s N π x₀ t₀ =
      ∑ n ∈ range N, γ ^ n * expectedEpochCost μ ζ h g s n π x₀ t₀ :=
  expectedFiniteResetCost_eq_sum_at hζ γ hm hb N hx₀ (hπ x₀ hx₀ t₀ ht₀)

/-- Shift invariance of `expectedFiniteResetCost` for stationary Markov policies embedded via
`CausalResetPolicy.ofStationary`. -/
theorem expectedFiniteResetCost_shift_ofStationary_eq (hζ : ζ ∈ S) (hk : 1 ≤ k) (γ : ℝ)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : StationaryResetPolicy X U} (hπ : IsAdmissibleStationaryResetPolicy S ζ k U₀ π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (w₀ : W) (N : ℕ) :
    expectedFiniteResetCost μ ζ γ h g s N ((CausalResetPolicy.ofStationary ζ h π).shift x₀ t₀ w₀)
      (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
        (π.control x₀ t₀) w₀) (pseudoAge t₀ (π.reset x₀ t₀) + 1) =
      expectedFiniteResetCost μ ζ γ h g s N (CausalResetPolicy.ofStationary ζ h π)
        (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
          (π.control x₀ t₀) w₀) (pseudoAge t₀ (π.reset x₀ t₀) + 1) := by
  have hadm := hπ.isAdmissibleCausal hζ hk hm
  have hadm₀ := hadm x₀ hx₀ t₀ ht₀
  have hx₁ : h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
      (π.control x₀ t₀) w₀ ∈ S := hadm₀.step_mem hζ hm hx₀ w₀
  have ht₁ : pseudoAge t₀ (π.reset x₀ t₀) + 1 ≤ k :=
    Nat.succ_le_of_lt ((hadm₀ 0).2.2 Fin.elim0).2.1
  have hshift_adm : IsAdmissibleCausalResetAt ζ k U₀ h
      ((CausalResetPolicy.ofStationary ζ h π).shift x₀ t₀ w₀)
      (h (pseudoState ζ x₀ (π.reset x₀ t₀)) (pseudoAge t₀ (π.reset x₀ t₀))
        (π.control x₀ t₀) w₀) (pseudoAge t₀ (π.reset x₀ t₀) + 1) := hadm₀.shift w₀
  rw [expectedFiniteResetCost_eq_sum_at hζ γ hm hb N hx₁ hshift_adm,
    expectedFiniteResetCost_eq_sum hζ γ hm hb hadm hx₁ ht₁ N]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [expectedEpochCost_eq_integral_pi_at hζ hm hb m hx₁ hshift_adm,
    expectedEpochCost_eq_integral_pi hζ hm hb hadm hx₁ ht₁ m]
  exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦
    (resetStepRealizedCost_cons ζ h g s (CausalResetPolicy.ofStationary ζ h π)
      x₀ t₀ w₀ m v).symm.trans
      (resetStepRealizedCost_ofStationary_cons ζ h g s π x₀ t₀ w₀ m v))

/-- Finite-product representation of `expectedFiniteResetCost` over $(W^N, \mu^{\otimes N})$. -/
theorem expectedFiniteResetCost_eq_integral_pi (hζ : ζ ∈ S) (γ : ℝ)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (N : ℕ) :
    expectedFiniteResetCost μ ζ γ h g s N π x₀ t₀ =
      ∫ v : Fin N → W, (∑ n : Fin N, γ ^ n.1 * resetStepRealizedCost ζ h g s π x₀ t₀ n.1
        (fun i : Fin (n.1 + 1) ↦ v (Fin.castLE n.is_lt i)))
        ∂(Measure.pi (fun _ : Fin N ↦ μ)) := by
  have hint_term : ∀ n : Fin N, Integrable
      (fun v : Fin N → W ↦ γ ^ n.1 * resetStepRealizedCost ζ h g s π x₀ t₀ n.1
        (fun i : Fin (n.1 + 1) ↦ v (Fin.castLE n.is_lt i)))
      (Measure.pi (fun _ : Fin N ↦ μ)) := fun n ↦
    ((TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin N ↦ μ)
      ⟨Fin.castLE n.is_lt, Fin.castLE_injective n.is_lt⟩).integrable_comp_of_integrable
      (integrable_resetStepRealizedCost_pi hζ hm hb hπ hx₀ ht₀ n.1)).const_mul _
  rw [expectedFiniteResetCost_eq_sum hζ γ hm hb hπ hx₀ ht₀ N,
    integral_finsetSum _ fun n _ ↦ hint_term n, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul]; congr 1
  rw [expectedEpochCost_eq_integral_infinitePi hζ hm hb hπ hx₀ ht₀ n.1]
  have hproj : Measurable
      (fun v : Fin N → W ↦ fun i : Fin (n.1 + 1) ↦ v (Fin.castLE n.is_lt i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castLE n.is_lt i)
  have hm_n := (measurable_resetStepRealizedCost_at hm (hπ x₀ hx₀ t₀ ht₀) n.1).comp hproj
  exact integral_infinitePi_prefix μ N _ hm_n.aestronglyMeasurable

/-- Path-space representation of `expectedFiniteResetCost` on
$(W^{\mathbb{N}}, \mu^{\otimes \mathbb{N}})$. -/
theorem expectedFiniteResetCost_eq_integral_infinitePi (hζ : ζ ∈ S) (γ : ℝ)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) (N : ℕ) :
    expectedFiniteResetCost μ ζ γ h g s N π x₀ t₀ =
      ∫ ω : ℕ → W,
        (∑ n ∈ range N, γ ^ n * resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  rw [expectedFiniteResetCost_eq_sum hζ γ hm hb hπ hx₀ ht₀ N,
    integral_finsetSum _ fun n _ ↦
      (integrable_resetStepRealizedCost_infinitePi hζ hm hb hπ hx₀ ht₀ n).const_mul (γ ^ n)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_const_mul, expectedEpochCost_eq_integral_infinitePi hζ hm hb hπ hx₀ ht₀ n]

/-- Summability of $\sum_{n=0}^\infty \gamma^n c_n(\pi, x_0, t_0)$ for $0 \le \gamma < 1$. -/
theorem summable_discount_expectedEpochCost (hζ : ζ ∈ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    Summable (fun n : ℕ ↦ γ ^ n * expectedEpochCost μ ζ h g s n π x₀ t₀) := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg hγ0 n)
      (expectedEpochCost_nonneg hm.2.2.2.1 hm.2.2.2.2.1 n π x₀ t₀))
    (fun n ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 n))
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (2 * C))
  rw [expectedEpochCost_eq_integral_pi hζ hm ⟨C, hC, hg_bnd, hs_bnd⟩ hπ hx₀ ht₀ n]
  exact (resetStepRealizedCost_pi_integrable_and_le_at hζ hm hC hg_bnd hs_bnd hx₀
    (hπ x₀ hx₀ t₀ ht₀) n).2

/-- Absolute summability of $\sum_{n=0}^\infty \gamma^n c_n(\pi, x_0, t_0)$ for
$0 \le \gamma < 1$. -/
theorem summable_abs_discount_expectedEpochCost (hζ : ζ ∈ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    Summable (fun n : ℕ ↦ |γ ^ n * expectedEpochCost μ ζ h g s n π x₀ t₀|) :=
  (summable_discount_expectedEpochCost hζ hγ0 hγ1 hm hb hπ hx₀ ht₀).abs

/-- Convergence $J_{\pi, N}(x_0, t_0) \to J_\pi(x_0, t_0)$ as $N \to \infty$. -/
theorem tendsto_expectedFiniteResetCost (hζ : ζ ∈ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    Filter.Tendsto (fun N : ℕ ↦ expectedFiniteResetCost μ ζ γ h g s N π x₀ t₀) Filter.atTop
      (nhds (expectedInfiniteResetCost μ ζ γ h g s π x₀ t₀)) := by
  simp_rw [expectedFiniteResetCost_eq_sum hζ γ hm hb hπ hx₀ ht₀]
  exact (summable_discount_expectedEpochCost hζ hγ0 hγ1 hm hb hπ hx₀ ht₀).hasSum.tendsto_sum_nat

private lemma integrable_and_ae_summable_of_nonneg {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : ℕ → α → ℝ} (hf_int : ∀ n, Integrable (f n) ν) (hf_nn : ∀ n a, 0 ≤ f n a)
    (hsum : Summable (fun n ↦ ∫ a, f n a ∂ν)) :
    (∀ᵐ a ∂ν, Summable (fun n ↦ f n a)) ∧ Integrable (fun a ↦ ∑' n, f n a) ν := by
  have hmeas_e : ∀ n, AEMeasurable (fun a ↦ ENNReal.ofReal (f n a)) ν :=
    fun n ↦ (hf_int n).1.aemeasurable.ennreal_ofReal
  have hlint : ∫⁻ a, ∑' n, ENNReal.ofReal (f n a) ∂ν ≠ ⊤ := by
    rw [lintegral_tsum hmeas_e]
    have heq : (fun n ↦ ∫⁻ a, ENNReal.ofReal (f n a) ∂ν) =
        fun n ↦ ENNReal.ofReal (∫ a, f n a ∂ν) :=
      funext fun n ↦ (ofReal_integral_eq_lintegral_ofReal (hf_int n)
        (Filter.Eventually.of_forall (hf_nn n))).symm
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg (hf_nn n)) hsum]
    exact ENNReal.ofReal_ne_top
  have hae_sum : ∀ᵐ a ∂ν, Summable (fun n ↦ f n a) :=
    (ae_lt_top' (AEMeasurable.tsum hmeas_e) hlint).mono fun a ha ↦
      (ENNReal.summable_toReal ha.ne).congr fun n ↦ ENNReal.toReal_ofReal (hf_nn n a)
  refine ⟨hae_sum, (integrable_toReal_of_lintegral_ne_top
    (AEMeasurable.tsum hmeas_e) hlint).congr (hae_sum.mono fun a ha ↦ ?_)⟩
  dsimp only
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hf_nn n a) ha,
    ENNReal.toReal_ofReal (tsum_nonneg fun n ↦ hf_nn n a)]

private lemma summable_integral_discount_stepRealizedCost_infinitePi (hζ : ζ ∈ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    Summable (fun n : ℕ ↦
      ∫ ω : ℕ → W, γ ^ n * resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1)
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) := by
  refine (summable_discount_expectedEpochCost hζ hγ0 hγ1 hm hb hπ hx₀ ht₀).congr fun n ↦ ?_
  rw [integral_const_mul, expectedEpochCost_eq_integral_infinitePi hζ hm hb hπ hx₀ ht₀ n]

/-- Almost-sure pathwise summability of $\sum_{n=0}^\infty \gamma^n C_n(\pi, x_0, t_0;
\omega_{0:n})$ under `Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem ae_summable_resetStepRealizedCost (hζ : ζ ∈ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)),
      Summable (fun n : ℕ ↦ γ ^ n * resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1)) :=
  (integrable_and_ae_summable_of_nonneg
    (fun n ↦ (integrable_resetStepRealizedCost_infinitePi hζ hm hb hπ hx₀ ht₀ n).const_mul (γ ^ n))
    (fun n _ ↦ mul_nonneg (pow_nonneg hγ0 n)
      (resetStepRealizedCost_nonneg hm.2.2.2.1 hm.2.2.2.2.1 π x₀ t₀ n _))
    (summable_integral_discount_stepRealizedCost_infinitePi hζ hγ0 hγ1 hm hb hπ hx₀ ht₀)).1

/-- Integrability of $\omega \mapsto \sum_{n=0}^\infty \gamma^n C_n(\pi, x_0, t_0; \omega_{0:n})$
under `Measure.infinitePi (fun _ : ℕ ↦ μ)`. -/
theorem integrable_tsum_resetStepRealizedCost (hζ : ζ ∈ S) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    Integrable
      (fun ω : ℕ → W ↦ ∑' n : ℕ, γ ^ n * resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  (integrable_and_ae_summable_of_nonneg
    (fun n ↦ (integrable_resetStepRealizedCost_infinitePi hζ hm hb hπ hx₀ ht₀ n).const_mul (γ ^ n))
    (fun n _ ↦ mul_nonneg (pow_nonneg hγ0 n)
      (resetStepRealizedCost_nonneg hm.2.2.2.1 hm.2.2.2.2.1 π x₀ t₀ n _))
    (summable_integral_discount_stepRealizedCost_infinitePi hζ hγ0 hγ1 hm hb hπ hx₀ ht₀)).2

/-- Termwise expectation identity $J_\pi(x_0, t_0) = \int_{W^{\mathbb{N}}} \bigl(\sum_{n=0}^\infty
\gamma^n C_n(\pi, x_0, t_0; \omega_{0:n})\bigr)\,\mathrm{d}\mu^{\otimes \mathbb{N}}(\omega)$. -/
theorem expectedInfiniteResetCost_eq_integral_infinitePi (hζ : ζ ∈ S)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    {π : CausalResetPolicy X U W} (hπ : IsAdmissibleCausalResetPolicy S ζ k U₀ h π)
    {x₀ : X} (hx₀ : x₀ ∈ S) {t₀ : ℕ} (ht₀ : t₀ ≤ k) :
    expectedInfiniteResetCost μ ζ γ h g s π x₀ t₀ =
      ∫ ω : ℕ → W,
        (∑' n : ℕ, γ ^ n * resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1))
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  have hf_int : ∀ n : ℕ, Integrable
      (fun ω : ℕ → W ↦ γ ^ n * resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
    fun n ↦ (integrable_resetStepRealizedCost_infinitePi hζ hm hb hπ hx₀ ht₀ n).const_mul _
  have hsum := summable_integral_discount_stepRealizedCost_infinitePi hζ hγ0 hγ1 hm hb hπ hx₀ ht₀
  have hf_sum : Summable (fun n : ℕ ↦
      ∫ ω : ℕ → W, ‖γ ^ n * resetStepRealizedCost ζ h g s π x₀ t₀ n (fun i ↦ ω i.1)‖
        ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))) := by
    refine hsum.congr fun n ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hγ0 n)
      (resetStepRealizedCost_nonneg hm.2.2.2.1 hm.2.2.2.2.1 π x₀ t₀ n _))]
  rw [← integral_tsum_of_summable_integral_norm hf_int hf_sum, expectedInfiniteResetCost_apply]
  refine tsum_congr fun n ↦ ?_
  rw [integral_const_mul, expectedEpochCost_eq_integral_infinitePi hζ hm hb hπ hx₀ ht₀ n]

end FubiniWithFixedData

end MeasurableSystemAndFubini

section NontrivialWitnesses

open MeasureTheory

private lemma measurable_unitStorage_reset :
    IsMeasurablePeriodicReset (Set.Icc (0 : ℝ) 1) 2 (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ))
      (fun ξ _ u w ↦ max (ξ + u - max w 0) 0) (fun _ _ u _ ↦ |u|) (fun x _ _ ↦ 1 + |x|) := by
  refine ⟨((measurable_fst.add measurable_snd.snd.fst).sub
      (measurable_snd.snd.snd.max measurable_const)).max measurable_const,
    continuous_abs.measurable.comp measurable_snd.snd.fst,
    measurable_const.add (continuous_abs.measurable.comp measurable_fst),
    fun _ _ u _ ↦ abs_nonneg u, fun x _ _ ↦ add_nonneg zero_le_one (abs_nonneg x),
    fun _ hx _ _ ↦ ⟨0, le_rfl, sub_nonneg.mpr hx.2⟩, fun ξ _ _ _ u hu w ↦ ⟨le_max_right _ _, ?_⟩⟩
  exact max_le (sub_le_iff_le_add.mpr ((le_sub_iff_add_le'.mp hu.2).trans
    (le_add_of_nonneg_right (le_max_right w 0)))) zero_le_one

private lemma integrableCore_unitStorage_dirac :
    IsIntegrableCoreReset (Measure.dirac (0 : ℝ)) (Set.Icc (0 : ℝ) 1) 2
      (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)) (fun _ _ u _ ↦ |u|) (fun x _ _ ↦ 1 + |x|) :=
  ⟨fun _ ↦ 2, integrable_const 2, fun _ ↦ zero_le_two,
    fun _ hξ _ _ u hu _ ↦ by dsimp only; rw [abs_of_nonneg hu.1]; linarith [hξ.1, hu.2],
    fun x hx _ _ _ ↦ by dsimp only; rw [abs_of_nonneg hx.1]; linarith [hx.2]⟩

/-- Positive non-vacuity witness on $\mathbb{R}$ for `IsMeasurablePeriodicReset`,
`IsIntegrableCoreReset`, `IsExpectationBoundedReset`, `IsAdmissibleStationaryResetPolicy`, and
`IsAdmissibleCausalResetPolicy`. -/
theorem exists_periodicReset_regular_and_admissible_real :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (S : Set ℝ) (ζ : ℝ) (U₀ : ℝ → ℕ → Set ℝ)
      (h : ℝ → ℕ → ℝ → ℝ → ℝ) (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ)
      (πs : StationaryResetPolicy ℝ ℝ),
      ζ ∈ S ∧ IsMeasurablePeriodicReset S 2 U₀ h g s ∧ IsIntegrableCoreReset μ S 2 U₀ g s ∧
        IsExpectationBoundedReset μ S 2 U₀ g s ∧
        IsAdmissibleStationaryResetPolicy S ζ 2 U₀ πs ∧
        IsAdmissibleCausalResetPolicy S ζ 2 U₀ h (CausalResetPolicy.ofStationary ζ h πs) := by
  let πs : StationaryResetPolicy ℝ ℝ := ⟨fun _ t ↦ decide (2 ≤ t), fun _ _ ↦ 0⟩
  have hπs : IsAdmissibleStationaryResetPolicy (Set.Icc (0 : ℝ) 1) 0 2
      (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)) πs := by
    refine ⟨(Measurable.of_discrete (f := fun t : ℕ ↦ decide (2 ≤ t))).comp measurable_snd,
      measurable_const, fun _ _ ↦ by simp [πs], fun x hx t _ ↦ ?_⟩
    dsimp only [πs]
    cases decide (2 ≤ t)
    · exact ⟨le_rfl, sub_nonneg.mpr hx.2⟩
    · exact ⟨le_rfl, by norm_num⟩
  refine ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure, Set.Icc 0 1, 0,
    fun ξ _ ↦ Set.Icc 0 (1 - ξ), fun ξ _ u w ↦ max (ξ + u - max w 0) 0,
    fun _ _ u _ ↦ |u|, fun x _ _ ↦ 1 + |x|, πs, ⟨le_rfl, zero_le_one⟩,
    measurable_unitStorage_reset, integrableCore_unitStorage_dirac,
    integrableCore_unitStorage_dirac.isExpectationBounded measurable_unitStorage_reset, hπs, ?_⟩
  exact hπs.isAdmissibleCausal (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) (by decide)
    measurable_unitStorage_reset

/-- Negative non-tautology witnesses on $\mathbb{R}$ showing that `IsMeasurablePeriodicReset`,
`IsIntegrableCoreReset`, `IsExpectationBoundedReset`, `IsAdmissibleStationaryResetPolicy`, and
`IsAdmissibleCausalResetPolicy` are non-tautological. -/
theorem exists_not_periodicReset_regular_and_admissible_real :
    (∃ (S : Set ℝ) (U₀ : ℝ → ℕ → Set ℝ) (h : ℝ → ℕ → ℝ → ℝ → ℝ)
        (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ),
        ¬ IsMeasurablePeriodicReset S 2 U₀ h g s) ∧
      (∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (S : Set ℝ) (U₀ : ℝ → ℕ → Set ℝ)
          (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ),
          ¬ IsExpectationBoundedReset μ S 2 U₀ g s ∧ ¬ IsIntegrableCoreReset μ S 2 U₀ g s) ∧
      (∃ (πs : StationaryResetPolicy ℝ ℝ),
          ¬ IsAdmissibleStationaryResetPolicy (Set.Icc (0 : ℝ) 1) 0 2
              (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)) πs) ∧
      (∃ (πc : CausalResetPolicy ℝ ℝ ℝ),
          ¬ IsAdmissibleCausalResetPolicy (Set.Icc (0 : ℝ) 1) 0 2
              (fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)) (fun ξ _ u w ↦ max (ξ + u - max w 0) 0) πc) := by
  refine ⟨⟨Set.Icc 0 1, fun _ _ ↦ ∅, fun _ _ _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ _ _ ↦ 0,
      fun hm ↦ Set.not_nonempty_empty
        (hm.2.2.2.2.2.1 0 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) 0 (by decide))⟩,
    ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure, Set.univ, fun _ _ ↦ Set.univ,
      fun ξ _ _ _ ↦ |ξ|, fun _ _ _ ↦ 0, ?_, ?_⟩,
    ⟨⟨fun _ _ ↦ false, fun _ _ ↦ 0⟩,
      fun hπs ↦ by have hf := hπs.2.2.1 0 ⟨le_rfl, zero_le_one⟩; simp at hf⟩,
    ⟨⟨fun _ _ _ _ ↦ false, fun _ _ _ _ ↦ 0⟩, fun hπc ↦ by
      have hlt := ((hπc 0 ⟨le_rfl, zero_le_one⟩ 2 le_rfl 0).2.2 Fin.elim0).2.1; simp at hlt⟩⟩
  · rintro ⟨C, hC, hg, _⟩
    have hle := (hg (C + 1) trivial 0 (by decide) 0 trivial).2
    simp [abs_of_nonneg (by linarith : 0 ≤ C + 1)] at hle; linarith
  · rintro ⟨B, _, hB0, hg, _⟩
    have hle : |B 0 + 1| ≤ B 0 := hg (B 0 + 1) trivial 0 (by decide) 0 trivial 0
    rw [abs_of_nonneg (by linarith [hB0 0] : 0 ≤ B 0 + 1)] at hle; linarith

end NontrivialWitnesses

end ProbabilityTheory
