module

public import PaperLib.Probability.Diffusion.PolygonalBrownianInvariance
public import TauCeti.Probability.MarkovChain.MarkovProperty

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Order.Filter.ENNReal

/-!
# Diagonal 2D Ornstein–Uhlenbeck Skorokhod Diffusion Limit for Accelerated Markov Chains

This module proves finite-horizon path-measure coincidence on safe subsets
(`markovChainLaw_eq_on_forall_le_mem`) and establishes the general two-dimensional diagonal
Ornstein–Uhlenbeck Skorokhod $J_1$ diffusion limit theorem for accelerated time-homogeneous Markov
chains on `ℝ × ℝ`
(`ProbabilityTheory.tendstoInDistribution_stepPath_stationaryIndependentOU2D_of_markovChain`),
together with its exact discrete Gaussian AR(1) specialization
(`ProbabilityTheory.tendstoInDistribution_stepPath_discreteOU2DKernel`) and a concrete
`[Nontrivial]` witness (`ProbabilityTheory.exists_nontrivial_diagonal_ou_markovChain_limit`).

## Main declarations

* `ProbabilityTheory.markovChainLaw_prefix_eq_of_eqOn`,
  `ProbabilityTheory.markovChainLaw_eq_on_forall_le_mem`:
  exact coincidence of finite-horizon `markovChainLaw` probabilities on `{∀ k ≤ m, ω k ∈ S}`
  whenever two transition kernels agree on `S`.
* `ProbabilityTheory.tendstoInDistribution_stepPath_stationaryIndependentOU2D_of_markovChain`:
  general 2D diagonal Ornstein–Uhlenbeck Skorokhod $J_1$ diffusion limit theorem for accelerated
  time-homogeneous Markov chains on `ℝ × ℝ`.
* `ProbabilityTheory.tendstoInDistribution_stepPath_discreteOU2DKernel`,
  `ProbabilityTheory.exists_nontrivial_diagonal_ou_markovChain_limit`:
  exact discrete Gaussian AR(1) specialization and `[Nontrivial]` witness.
-/

@[expose] public section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. One-Step Markov Conditional Expectations and Prefix Coincidence -/

section MarkovChainStepConditioning

private lemma measurable_piLE_apply {α : Type*} [MeasurableSpace α] {k j : ℕ} (hj : j ≤ k) :
    Measurable[Filtration.piLE (X := fun _ : ℕ ↦ α) k] (fun ω : ℕ → α ↦ ω j) :=
  (Filtration.adapted_piLE (X := fun _ : ℕ ↦ α) j).mono
    ((Filtration.piLE (X := fun _ : ℕ ↦ α)).mono hj) le_rfl

private lemma stronglyMeasurable_piLE_comp_apply {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    {g : α → E} (hg : Measurable g) {k j : ℕ} (hj : j ≤ k) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ α) k] (fun ω : ℕ → α ↦ g (ω j)) :=
  hg.stronglyMeasurable.comp_measurable (measurable_piLE_apply hj)

private lemma memLp_pair_succ_markovChainLaw {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ]
    {g : α × α → ℝ} (hg : Measurable g) {p : ℕ} (hp : p ≠ 0) {C : ℝ}
    (h_lp : ∀ x, MemLp (fun y ↦ g (x, y)) p (κ x))
    (h_bd : ∀ x, ∫ y, |g (x, y)| ^ p ∂κ x ≤ C) (k : ℕ) :
    MemLp (fun ω : ℕ → α ↦ g (ω k, ω (k + 1))) p (markovChainLaw ν κ) := by
  set P := markovChainLaw ν κ
  set νk := P.map (fun ω ↦ ω k)
  have hmap := markovChainLaw_map_pair_succ ν κ k
  have hpair_meas : Measurable (fun ω : ℕ → α ↦ (ω k, ω (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  have hg_pair_meas : Measurable (fun ω : ℕ → α ↦ g (ω k, ω (k + 1))) := hg.comp hpair_meas
  rw [← integrable_norm_rpow_iff hg_pair_meas.aestronglyMeasurable
    (Nat.cast_ne_zero.mpr hp) (by simp)]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  have hnorm_meas : Measurable (fun z : α × α ↦ ‖g z‖ ^ p) := hg.norm.pow_const p
  have hint_compProd : Integrable (fun z : α × α ↦ ‖g z‖ ^ p) (νk ⊗ₘ κ) := by
    rw [Measure.integrable_compProd_iff hnorm_meas.aestronglyMeasurable]
    refine ⟨.of_forall fun x ↦ (h_lp x).integrable_norm_pow hp, ?_⟩
    refine Integrable.mono' (integrable_const C)
      hnorm_meas.stronglyMeasurable.norm.integral_kernel_prod_right.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    have hnn : 0 ≤ ∫ y, ‖‖g (x, y)‖ ^ p‖ ∂κ x := integral_nonneg fun _ ↦ norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    simpa only [Real.norm_eq_abs, abs_pow, abs_abs] using h_bd x
  rw [← hmap] at hint_compProd
  exact (integrable_map_measure hnorm_meas.aestronglyMeasurable hpair_meas.aemeasurable).mp
    hint_compProd

private lemma condExp_pair_succ_markovChainLaw {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (κ : Kernel α α) [IsMarkovKernel κ]
    {g : α × α → ℝ} (hg : Measurable g) {C : ℝ}
    (h_int : ∀ x, Integrable (fun y ↦ g (x, y)) (κ x))
    (h_bd : ∀ x, ∫ y, |g (x, y)| ∂κ x ≤ C) (k : ℕ) :
    (markovChainLaw ν κ)[fun ω ↦ g (ω k, ω (k + 1)) | Filtration.piLE k] =ᵐ[markovChainLaw ν κ]
      fun ω ↦ ∫ y, g (ω k, y) ∂κ (ω k) := by
  have hf_int : Integrable (fun y : ℕ → α ↦ g (y 0, y 1))
      (markovChainLaw ((κ ^ k : Kernel α α) ∘ₘ ν) κ) := by
    have : IsFiniteMeasure ((κ ^ k : Kernel α α) ∘ₘ ν) := by
      rw [← Measure.markovChainLaw_map_eval]; infer_instance
    have hlp := memLp_pair_succ_markovChainLaw ((κ ^ k : Kernel α α) ∘ₘ ν) κ hg one_ne_zero
      (fun x ↦ by simpa using memLp_one_iff_integrable.mpr (h_int x)) (by simpa using h_bd) 0
    have hlp1 : MemLp (fun y : ℕ → α ↦ g (y 0, y 1)) 1
        (markovChainLaw ((κ ^ k : Kernel α α) ∘ₘ ν) κ) := by simpa using hlp
    exact memLp_one_iff_integrable.mp hlp1
  have hce := Measure.condExp_shift_iterate_markovChainLaw ν κ k hf_int
  have hshift_fn : (fun ω : ℕ → α ↦ g ((shift α)^[k] ω 0, (shift α)^[k] ω 1)) =
      fun ω ↦ g (ω k, ω (k + 1)) := by
    ext ω; simp [shift_iterate_apply, Nat.add_comm 1 k]
  rw [hshift_fn] at hce
  refine hce.trans (.of_forall fun ω ↦ ?_)
  set x := ω k
  have hmap_pair := markovChainLaw_map_pair_succ (Measure.dirac x) κ 0
  rw [markovChainLaw_map_eval_zero] at hmap_pair
  have hp01 : Measurable (fun y : ℕ → α ↦ (y 0, y 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hdirac_cp : (Measure.dirac x ⊗ₘ κ) = (κ x).map (fun y ↦ (x, y)) := by
    ext s hs
    rw [Measure.compProd_apply hs, lintegral_dirac' x (Kernel.measurable_kernel_prodMk_left hs),
      Measure.map_apply (by fun_prop) hs]
  calc ∫ y, g (y 0, y 1) ∂markovChainLaw (Measure.dirac x) κ
      = ∫ z, g z ∂((markovChainLaw (Measure.dirac x) κ).map (fun y ↦ (y 0, y 1))) :=
        (integral_map hp01.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂((κ x).map (fun y ↦ (x, y))) := by rw [hmap_pair, hdirac_cp]
    _ = ∫ y, g (x, y) ∂κ x :=
        integral_map (by fun_prop) hg.aestronglyMeasurable

/-- Finite-horizon path-law coincidence on a safe set `S`: if `κ₁ x = κ₂ x` for all `x ∈ S`, then
under the same finite initial measure `ν`, `markovChainLaw ν κ₁` and `markovChainLaw ν κ₂` assign
identical measure to every prefix event contained in `{∀ i : Fin (m + 1), w i ∈ S}`. -/
theorem markovChainLaw_prefix_eq_of_eqOn {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (κ₁ κ₂ : Kernel α α)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {S : Set α} (hS : MeasurableSet S)
    (heq : ∀ x ∈ S, κ₁ x = κ₂ x) :
    ∀ (m : ℕ) {E : Set (Fin (m + 1) → α)}, MeasurableSet E →
      (∀ w ∈ E, ∀ i : Fin (m + 1), w i ∈ S) →
      ((markovChainLaw ν κ₁).map fun ω (i : Fin (m + 1)) ↦ ω i.1) E =
        ((markovChainLaw ν κ₂).map fun ω (i : Fin (m + 1)) ↦ ω i.1) E
  | 0, E, hE, _ => by
      have hc : (fun (ω : ℕ → α) (i : Fin 1) ↦ ω i.1) =
          (fun (a : α) (_ : Fin 1) ↦ a) ∘ (fun ω : ℕ → α ↦ ω 0) := by
        funext ω i; simp [Fin.fin_one_eq_zero i]
      rw [hc, ← Measure.map_map (by fun_prop) (by fun_prop),
        ← Measure.map_map (by fun_prop) (by fun_prop),
        markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
  | m + 1, E, hE, hES => by
      let snocMap : (Fin (m + 1) → α) × α → (Fin (m + 2) → α) := fun p ↦ Fin.snoc p.1 p.2
      have hsnoc : Measurable snocMap :=
        measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [snocMap, Fin.snoc_last]; fun_prop)
          (fun j ↦ by simp only [snocMap, Fin.snoc_castSucc]; fun_prop) i
      have hc : (fun (ω : ℕ → α) (i : Fin (m + 2)) ↦ ω i.1) =
          snocMap ∘ (fun ω : ℕ → α ↦ ((fun i : Fin (m + 1) ↦ ω i.1), ω (m + 1))) := by
        funext ω i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [snocMap]
      let A : Set (Fin (m + 1) → α) := {u | ∀ j : Fin (m + 1), u j ∈ S}
      have hA : MeasurableSet A := by
        have hA_eq : A = ⋂ j : Fin (m + 1), (fun u : Fin (m + 1) → α ↦ u j) ⁻¹' S := by
          ext u; simp [A]
        rw [hA_eq]
        exact MeasurableSet.iInter fun j ↦ hS.preimage (measurable_pi_apply j)
      let E' : Set ((Fin (m + 1) → α) × α) := snocMap ⁻¹' E
      have hE' : MeasurableSet E' := hE.preimage hsnoc
      have hE'_sub : ∀ p ∈ E', p.1 ∈ A := fun p hp j ↦ by
        simpa [snocMap] using hES (snocMap p) hp j.castSucc
      let μ₁ := (markovChainLaw ν κ₁).map fun ω (i : Fin (m + 1)) ↦ ω i.1
      let μ₂ := (markovChainLaw ν κ₂).map fun ω (i : Fin (m + 1)) ↦ ω i.1
      have hμ_restr : μ₁.restrict A = μ₂.restrict A := by
        ext B hB
        rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
        exact markovChainLaw_prefix_eq_of_eqOn ν κ₁ κ₂ hS heq m (hB.inter hA) fun u hu ↦ hu.2
      rw [hc, ← Measure.map_map hsnoc (by fun_prop), ← Measure.map_map hsnoc (by fun_prop),
        markovChainLaw_map_prefix_succ_eq_compProd, markovChainLaw_map_prefix_succ_eq_compProd,
        Measure.map_apply hsnoc hE, Measure.map_apply hsnoc hE,
        Measure.compProd_apply hE', Measure.compProd_apply hE']
      have hind₁ : ∀ u : Fin (m + 1) → α,
          (κ₁.comap (fun w : Fin (m + 1) → α ↦ w (Fin.last m)) (measurable_pi_apply _)) u
            (Prod.mk u ⁻¹' E') =
          A.indicator (fun u ↦ κ₁ (u (Fin.last m)) (Prod.mk u ⁻¹' E')) u := fun u ↦ by
        by_cases hu : u ∈ A
        · simp [hu, Kernel.comap_apply]
        · have hfib : Prod.mk u ⁻¹' E' = ∅ := by
            ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hy; exact hu (hE'_sub (u, y) hy)
          simp [hu, hfib, Kernel.comap_apply]
      have hind₂ : ∀ u : Fin (m + 1) → α,
          (κ₂.comap (fun w : Fin (m + 1) → α ↦ w (Fin.last m)) (measurable_pi_apply _)) u
            (Prod.mk u ⁻¹' E') =
          A.indicator (fun u ↦ κ₁ (u (Fin.last m)) (Prod.mk u ⁻¹' E')) u := fun u ↦ by
        by_cases hu : u ∈ A
        · have hlast : u (Fin.last m) ∈ S := hu (Fin.last m)
          simp [hu, Kernel.comap_apply, heq _ hlast]
        · have hfib : Prod.mk u ⁻¹' E' = ∅ := by
            ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hy; exact hu (hE'_sub (u, y) hy)
          simp [hu, hfib, Kernel.comap_apply]
      change ∫⁻ u, _ ∂μ₁ = ∫⁻ u, _ ∂μ₂
      rw [lintegral_congr hind₁, lintegral_congr hind₂, lintegral_indicator hA,
        lintegral_indicator hA, hμ_restr]

/-- Path-space probability coincidence on any measurable event contained in
`{ω | ∀ k ≤ m, ω k ∈ S}` when `κ₁` and `κ₂` agree on `S`. -/
theorem markovChainLaw_eq_on_forall_le_mem {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsFiniteMeasure ν] (κ₁ κ₂ : Kernel α α)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] {S : Set α} (hS : MeasurableSet S)
    (heq : ∀ x ∈ S, κ₁ x = κ₂ x) (m : ℕ) {B : Set (Fin (m + 1) → α)} (hB : MeasurableSet B)
    (hBS : ∀ w ∈ B, ∀ i : Fin (m + 1), w i ∈ S) :
    markovChainLaw ν κ₁ ((fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' B) =
      markovChainLaw ν κ₂ ((fun ω (i : Fin (m + 1)) ↦ ω i.1) ⁻¹' B) := by
  have hpre : Measurable (fun (ω : ℕ → α) (i : Fin (m + 1)) ↦ ω i.1) := by fun_prop
  rw [← Measure.map_apply hpre hB, ← Measure.map_apply hpre hB]
  exact markovChainLaw_prefix_eq_of_eqOn ν κ₁ κ₂ hS heq m hB hBS

end MarkovChainStepConditioning

/-! ### 2. Globally Uniform Perturbed Linear-Drift Markov Chain Limit -/

section GloballyPerturbedMarkovChainLimit

private lemma abs_pow_four_eq_self (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

private lemma measurable_condDrift_fst {η : Kernel (ℝ × ℝ) (ℝ × ℝ)} [IsMarkovKernel η] :
    Measurable fun x : ℝ × ℝ ↦ ∫ y, (y.1 - x.1) ∂η x :=
  (by fun_prop : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.1 - z.1.1).stronglyMeasurable
    |>.integral_kernel_prod_right.measurable

private lemma measurable_condDrift_snd {η : Kernel (ℝ × ℝ) (ℝ × ℝ)} [IsMarkovKernel η] :
    Measurable fun x : ℝ × ℝ ↦ ∫ y, (y.2 - x.2) ∂η x :=
  (by fun_prop : Measurable fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2.2 - z.1.2).stronglyMeasurable
    |>.integral_kernel_prod_right.measurable

private lemma tendsto_probReal_coord_step_sub_ouDuhamelMap
    {P : ℕ → Measure (ℕ → ℝ × ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    {c ε_dr B : ℕ → ℝ} {A : ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop)
    (hA : 0 ≤ A)
    (hε_nn : ∀ n, 0 ≤ ε_dr n) (hε_lim : Tendsto ε_dr atTop (𝓝 0))
    (hB_nn : ∀ n, 0 ≤ B n) (hB_lim : Tendsto B atTop (𝓝 0))
    (hTight_Y₀ : IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun ω ↦ ω 0)))
    (α : ℝ) (b : ℕ → ℝ × ℝ → ℝ) (d : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ)
    (sel : ℝ × ℝ → ℝ) (hsel_abs : ∀ p : ℝ × ℝ, |sel p| ≤ ‖p‖)
    (hdecomp : ∀ n ω j, sel (ω (j + 1)) - sel (ω j) =
      -(α / c n) * sel (ω j) + (b n (ω j) - -(α / c n) * sel (ω j)) + d n j ω)
    (hdr : ∀ n x, |b n x - -(α / c n) * sel x| ≤ ε_dr n / c n)
    (hd_ad : ∀ n k, StronglyMeasurable[Filtration.piLE k.succ] (d n k))
    (hd_l4 : ∀ n k, MemLp (d n k) (4 : ℕ) (P n))
    (hd_z : ∀ n k, (P n)[d n k | Filtration.piLE k] =ᵐ[P n] 0)
    (hd_sq : ∀ n k, ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d n k ω' ^ 2 | Filtration.piLE k]) ω ≤ A / c n)
    (hd_f4 : ∀ n k, ∫ ω, d n k ω ^ 4 ∂P n ≤ B n / c n)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ∃ t ≤ T, ε ≤
      |sel (SkorokhodSpace.stepPath (c n) ω t) -
        ouDuhamelMap α (sel (ω 0), polygonalPath (c n) (fun k ↦ d n k ω)) t|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  simp only [Real.dist_eq, sub_zero]
  obtain ⟨K₀, hK₀_comp, hK₀_tail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight_Y₀
      (ENNReal.ofReal (η / 4)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨L₀, hL₀_pos, hK₀_sub⟩ := hK₀_comp.isBounded.exists_pos_norm_le
  let C_exp : ℝ := Real.exp (|α| * ((T : ℝ) + 1))
  let C_duh : ℝ := 1 + |α| * (T : ℝ) * Real.exp (|α| * (T : ℝ))
  let C_var : ℝ := 16 * A ^ 2 * ((T : ℝ) + 1) ^ 2 + 1
  have hLM_pos : 0 < (4 * C_var / η) ^ ((1 : ℝ) / 4) + 1 := by positivity
  let L_M : ℝ := (4 * C_var / η) ^ ((1 : ℝ) / 4) + 1
  have hLM4_gt : 4 * C_var / η < L_M ^ 4 := by
    have h1 : (4 * C_var / η) ^ ((1 : ℝ) / 4) < L_M := by dsimp [L_M]; linarith
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by norm_num : 4 ≠ 0)
    have hrp : ((4 * C_var / η) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 4 * C_var / η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    rwa [hrp] at hpow
  let δ_d : ℝ := ε / (4 * (1 + C_duh * |α| * (T : ℝ)))
  have hδ_d_pos : 0 < δ_d := div_pos hε (by positivity)
  let M_x_det (n : ℕ) : ℝ := C_exp * (L₀ + (((T : ℝ) + 1) * ε_dr n) + 2 * L_M)
  let M_r_det (n : ℕ) : ℝ := ((T : ℝ) + 1) * ε_dr n
  let M_inc_det (n : ℕ) : ℝ := (|α| / c n) * M_x_det n + ε_dr n / c n + δ_d
  have hcinv0 : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hc_top
  have hdet_lim : Tendsto (fun n ↦
      ((|α| / c n) * M_x_det n + ε_dr n / c n) +
        C_duh * (M_r_det n + (|α| / c n) * M_x_det n +
          |α| * ((T : ℝ) * ((|α| / c n) * M_x_det n + ε_dr n / c n) +
            (1 / c n) * M_x_det n))) atTop (𝓝 0) := by
    have hcinv : Tendsto (fun n ↦ 1 / c n) atTop (𝓝 0) := by simpa only [one_div] using hcinv0
    have hMx_lim : Tendsto M_x_det atTop (𝓝 (C_exp * (L₀ + 0 + 2 * L_M))) := by
      dsimp only [M_x_det]
      exact ((tendsto_const_nhds.add (by simpa using hε_lim.const_mul ((T : ℝ) + 1))).add
        tendsto_const_nhds).const_mul C_exp
    have h1 : Tendsto (fun n ↦ (|α| / c n) * M_x_det n) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n ↦ |α| / c n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using hcinv0.const_mul |α|
      simpa using hdiv.mul hMx_lim
    have h2 : Tendsto (fun n ↦ ε_dr n / c n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hε_lim.mul hcinv0
    have h3 : Tendsto M_r_det atTop (𝓝 0) := by simpa [M_r_det] using hε_lim.const_mul ((T : ℝ) + 1)
    have h4 : Tendsto (fun n ↦ (1 / c n) * M_x_det n) atTop (𝓝 0) := by
      simpa using hcinv.mul hMx_lim
    have h5 : Tendsto (fun n ↦ |α| * ((T : ℝ) * ((|α| / c n) * M_x_det n + ε_dr n / c n) +
        (1 / c n) * M_x_det n)) atTop (𝓝 0) := by
      simpa using (((h1.add h2).const_mul (T : ℝ)).add h4).const_mul |α|
    simpa using (h1.add h2).add (((h3.add h1).add h5).const_mul C_duh)
  have hc_ge_one : ∀ᶠ n in atTop, 1 ≤ c n := hc_top.eventually (Filter.eventually_ge_atTop 1)
  have hB_small : ∀ᶠ n in atTop, 12 * B n * ((T : ℝ) + 1) ≤ 1 := by
    have hBlim' : Tendsto (fun n ↦ 12 * B n * ((T : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hB_lim.const_mul (12 * ((T : ℝ) + 1))
    exact hBlim'.eventually (Iic_mem_nhds zero_lt_one)
  have hjump_lim : Tendsto (fun n ↦ (((T : ℝ) + 1) * B n) / δ_d ^ 4) atTop (𝓝 0) := by
    simpa using (hB_lim.const_mul ((T : ℝ) + 1)).div_const (δ_d ^ 4)
  filter_upwards [hc_ge_one, hB_small,
    hdet_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / 4)),
    hjump_lim.eventually (Iio_mem_nhds (by positivity : 0 < η / 4))] with n hc1 hB1 hdet_lt hjump_lt
  rw [abs_of_nonneg measureReal_nonneg]
  let K : ℕ := ⌊c n * (T : ℝ)⌋₊
  have hK_div_le : ((K + 1 : ℕ) : ℝ) / c n ≤ (T : ℝ) + 1 := by
    have hfl : (K : ℝ) ≤ c n * (T : ℝ) := Nat.floor_le (mul_nonneg (hc_pos n).le T.coe_nonneg)
    rw [Nat.cast_add, Nat.cast_one, add_div]
    have h1 : (K : ℝ) / c n ≤ (T : ℝ) := (div_le_iff₀ (hc_pos n)).mpr (by linarith)
    have h2 : 1 / c n ≤ 1 := div_le_one_of_le₀ hc1 (hc_pos n).le
    linarith
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ c n * ((T : ℝ) + 1) := by
    linarith [(div_le_iff₀ (hc_pos n)).mp hK_div_le]
  let E₀ : Set (ℕ → ℝ × ℝ) := {ω | L₀ < |sel (ω 0)|}
  let E_M : Set (ℕ → ℝ × ℝ) := {ω | ∃ m ≤ K + 1, L_M ≤ |∑ j ∈ Finset.range m, d n j ω|}
  let E_d : Set (ℕ → ℝ × ℝ) := {ω | ∃ j ≤ K, δ_d ≤ |d n j ω|}
  have hsub_bad :
      {ω | ∃ t ≤ T, ε ≤ |sel (SkorokhodSpace.stepPath (c n) ω t) -
        ouDuhamelMap α (sel (ω 0), polygonalPath (c n) (fun k ↦ d n k ω)) t|} ⊆
      E₀ ∪ E_M ∪ E_d := fun ω ⟨t, ht, hbad⟩ ↦ by
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hnot₀, hnotM⟩, hnotd⟩ := hnot
    have hx0 : |sel (ω 0)| ≤ L₀ := not_lt.mp hnot₀
    have hSM : ∀ m ≤ K + 1, |∑ j ∈ Finset.range m, d n j ω| < L_M := fun m hm ↦
      not_le.mp fun hge ↦ hnotM ⟨m, hm, hge⟩
    have hdj : ∀ j ≤ K, |d n j ω| < δ_d := fun j hj ↦ not_le.mp fun hge ↦ hnotd ⟨j, hj, hge⟩
    let x : ℕ → ℝ := fun j ↦ sel (ω j)
    let r : ℕ → ℝ := fun j ↦ b n (ω j) - -(α / c n) * x j
    have hx_decomp : ∀ j, x (j + 1) - x j = -(α / c n) * x j + r j + d n j ω := hdecomp n ω
    have hMr_le : ∑ j ∈ Finset.range (K + 1), |r j| ≤ M_r_det n := by
      calc ∑ j ∈ Finset.range (K + 1), |r j|
          ≤ ∑ _ ∈ Finset.range (K + 1), (ε_dr n / c n) := Finset.sum_le_sum fun j _ ↦ hdr n (ω j)
        _ = ((K + 1 : ℕ) : ℝ) * (ε_dr n / c n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (c n * ((T : ℝ) + 1)) * (ε_dr n / c n) :=
            mul_le_mul_of_nonneg_right hK1_le (div_nonneg (hε_nn n) (hc_pos n).le)
        _ = M_r_det n := by dsimp [M_r_det]; field_simp [(hc_pos n).ne']
    have hMx_le : (Finset.Iic K).sup' Finset.nonempty_Iic (fun j ↦ |x j|) ≤ M_x_det n := by
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hjK : j ≤ K := Finset.mem_Iic.mp hj
      have hj_div : (j : ℝ) / c n ≤ (T : ℝ) + 1 := by
        have hj1 : (j : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ K + 1)
        exact (div_le_div_of_nonneg_right hj1 (hc_pos n).le).trans hK_div_le
      have hgr := abs_state_le_discrete_gronwall (hc := hc_pos n) (α := α) (x := x)
        (d := fun j ↦ d n j ω) (r := r) hx_decomp j
      have hexp_le : Real.exp (|α| * ((j : ℝ) / c n)) ≤ C_exp :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj_div (abs_nonneg α))
      have hr_sub : ∑ i ∈ Finset.range j, |r i| ≤ M_r_det n :=
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega : j ≤ K + 1)) fun _ _ _ ↦ abs_nonneg _).trans hMr_le
      have hsup_S : (Finset.Iic j).sup' Finset.nonempty_Iic
          (fun m ↦ |∑ i ∈ Finset.range m, d n i ω|) ≤ L_M :=
        Finset.sup'_le _ _ fun m hm ↦ (hSM m ((Finset.mem_Iic.mp hm).trans (by omega))).le
      have hsup_nn : 0 ≤ (Finset.Iic j).sup' Finset.nonempty_Iic
          (fun m ↦ |∑ i ∈ Finset.range m, d n i ω|) :=
        (abs_nonneg _).trans (Finset.le_sup' (f := fun m ↦ |∑ i ∈ Finset.range m, d n i ω|)
          (Finset.mem_Iic.mpr (Nat.zero_le j)))
      have hsum_r_nn : 0 ≤ ∑ i ∈ Finset.range j, |r i| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      calc |x j|
          ≤ Real.exp (|α| * ((j : ℝ) / c n)) *
              (|x 0| + ∑ i ∈ Finset.range j, |r i| +
                2 * (Finset.Iic j).sup' Finset.nonempty_Iic
                  (fun m ↦ |∑ i ∈ Finset.range m, d n i ω|)) := hgr
        _ ≤ C_exp * (L₀ + M_r_det n + 2 * L_M) :=
            mul_le_mul hexp_le (add_le_add (add_le_add hx0 hr_sub) (by linarith))
              (by linarith [abs_nonneg (x 0)]) (Real.exp_nonneg _)
    have hMinc_le :
        (Finset.Iic K).sup' Finset.nonempty_Iic (fun j ↦ |x (j + 1) - x j|) ≤ M_inc_det n := by
      refine Finset.sup'_le _ _ fun j hj ↦ ?_
      have hjK : j ≤ K := Finset.mem_Iic.mp hj
      rw [hx_decomp j]
      have hx_j : |x j| ≤ M_x_det n := (Finset.le_sup' (f := fun i ↦ |x i|) hj).trans hMx_le
      have ht1 := abs_add_le (-(α / c n) * x j + r j) (d n j ω)
      have ht2 := abs_add_le (-(α / c n) * x j) (r j)
      rw [abs_mul, abs_neg, abs_div, abs_of_pos (hc_pos n)] at ht2
      have hm1 : (|α| / c n) * |x j| ≤ (|α| / c n) * M_x_det n :=
        mul_le_mul_of_nonneg_left hx_j (by positivity)
      dsimp only [M_inc_det]; linarith [hdr n (ω j), (hdj j hjK).le]
    have hstep_poly : |sel (SkorokhodSpace.stepPath (c n) ω t) - polygonalTrajectory (c n) x t| ≤
        M_inc_det n := by
      have hst : sel (SkorokhodSpace.stepPath (c n) ω t) = SkorokhodSpace.stepPath (c n) x t := by
        rw [SkorokhodSpace.stepPath_apply_of_nonneg (hc_pos n).le,
          SkorokhodSpace.stepPath_apply_of_nonneg (hc_pos n).le]
      have hd := dist_stepPath_polygonalTrajectory_le (hc_pos n).le x t
      rw [Real.dist_eq] at hd
      have hkt : ⌊c n * (t : ℝ)⌋₊ ≤ K :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) (hc_pos n).le)
      rw [hst]
      exact hd.trans ((Finset.le_sup' (f := fun j ↦ |x (j + 1) - x j|)
        (Finset.mem_Iic.mpr hkt)).trans hMinc_le)
    have hpoly_duh :
        |polygonalTrajectory (c n) x t -
          ouDuhamelMap α (x 0, polygonalPath (c n) (fun k ↦ d n k ω)) t| ≤
        C_duh * (M_r_det n + (|α| / c n) * M_x_det n +
          |α| * ((T : ℝ) * M_inc_det n + (1 / c n) * M_x_det n)) := by
      have h1 := abs_polygonalTrajectory_sub_ouDuhamelMap_le (hc_pos n) α x
        (fun k ↦ d n k ω) r hx_decomp ht
      have hCduh_nn : 0 ≤ 1 + |α| * (T : ℝ) * Real.exp (|α| * (T : ℝ)) := by positivity
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCduh_nn)
      exact add_le_add (add_le_add hMr_le (mul_le_mul_of_nonneg_left hMx_le (by positivity)))
        (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hMinc_le T.coe_nonneg)
          (mul_le_mul_of_nonneg_left hMx_le (by positivity))) (abs_nonneg α))
    have htot : |sel (SkorokhodSpace.stepPath (c n) ω t) -
        ouDuhamelMap α (x 0, polygonalPath (c n) (fun k ↦ d n k ω)) t| < ε := by
      have htri := abs_sub_le (sel (SkorokhodSpace.stepPath (c n) ω t))
        (polygonalTrajectory (c n) x t)
        (ouDuhamelMap α (x 0, polygonalPath (c n) (fun k ↦ d n k ω)) t)
      have hsplit : M_inc_det n + C_duh * (M_r_det n + (|α| / c n) * M_x_det n +
          |α| * ((T : ℝ) * M_inc_det n + (1 / c n) * M_x_det n)) =
          (((|α| / c n) * M_x_det n + ε_dr n / c n) +
            C_duh * (M_r_det n + (|α| / c n) * M_x_det n +
              |α| * ((T : ℝ) * ((|α| / c n) * M_x_det n + ε_dr n / c n) +
                (1 / c n) * M_x_det n))) +
          (1 + C_duh * |α| * (T : ℝ)) * δ_d := by
        dsimp only [M_inc_det]; ring
      have hδ_val : (1 + C_duh * |α| * (T : ℝ)) * δ_d = ε / 4 := by
        dsimp only [δ_d]; field_simp [show 1 + C_duh * |α| * (T : ℝ) ≠ 0 by positivity]
      linarith
    exact not_lt_of_ge hbad htot
  have hP_E₀ : (P n).real E₀ ≤ η / 4 := by
    have hsub₀ : E₀ ⊆ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹' K₀ᶜ := fun ω hω hmem ↦
      not_le_of_gt hω ((hsel_abs (ω 0)).trans (hK₀_sub (ω 0) hmem))
    have hle_enn : P n E₀ ≤ ENNReal.ofReal (η / 4) := by
      calc P n E₀ ≤ P n ((fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹' K₀ᶜ) := measure_mono hsub₀
        _ = ((P n).map (fun ω ↦ ω 0)) K₀ᶜ :=
            (Measure.map_apply (measurable_pi_apply 0) hK₀_comp.isClosed.measurableSet.compl).symm
        _ ≤ ENNReal.ofReal (η / 4) := hK₀_tail _ ⟨n, rfl⟩
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hP_EM : (P n).real E_M < η / 4 := by
    have hdoob := measureReal_exists_le_abs_sum_ge_le_of_martingale_diff
      (μ := P n) (ℱ := Filtration.piLE) (d := d n) (m := K + 1)
      (A := A / c n) (B := B n / c n) (η := L_M) (div_nonneg hA (hc_pos n).le) hLM_pos
      (fun k _ ↦ hd_ad n k) (fun k _ ↦ hd_l4 n k) (fun k _ ↦ hd_z n k)
      (fun k _ ↦ hd_sq n k) (fun k _ ↦ hd_f4 n k)
    have hnum_le : 16 * (A / c n) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 +
        12 * (B n / c n) * ((K + 1 : ℕ) : ℝ) ≤ C_var := by
      have h1 : 16 * (A / c n) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * A ^ 2 * ((T : ℝ) + 1) ^ 2 := by
        have hsq : (((K + 1 : ℕ) : ℝ) / c n) ^ 2 ≤ ((T : ℝ) + 1) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hK_div_le 2
        calc 16 * (A / c n) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2
            = 16 * A ^ 2 * (((K + 1 : ℕ) : ℝ) / c n) ^ 2 := by ring
          _ ≤ 16 * A ^ 2 * ((T : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      have h2 : 12 * (B n / c n) * ((K + 1 : ℕ) : ℝ) ≤ 1 := by
        calc 12 * (B n / c n) * ((K + 1 : ℕ) : ℝ)
            = 12 * B n * (((K + 1 : ℕ) : ℝ) / c n) := by ring
          _ ≤ 12 * B n * ((T : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hK_div_le (mul_nonneg (by norm_num) (hB_nn n))
          _ ≤ 1 := hB1
      dsimp only [C_var]; linarith
    calc (P n).real E_M
        ≤ (16 * (A / c n) ^ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 +
            12 * (B n / c n) * ((K + 1 : ℕ) : ℝ)) / L_M ^ 4 := hdoob
      _ ≤ C_var / L_M ^ 4 := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ < η / 4 := by
          rw [div_lt_iff₀ (by positivity)]
          linarith [(div_lt_iff₀ hη).mp hLM4_gt]
  have hP_Ed : (P n).real E_d < η / 4 := by
    let S_d : (ℕ → ℝ × ℝ) → ℝ := fun ω ↦ ∑ j ∈ Finset.Iic K, d n j ω ^ 4
    have hSd_int : Integrable S_d (P n) :=
      integrable_finsetSum _ fun j _ ↦ by
        refine ((hd_l4 n j).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
          (.of_forall fun ω ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_pow_four_eq_self]
    have hsub_d : E_d ⊆ {ω | δ_d ^ 4 ≤ S_d ω} := by
      rintro ω ⟨j, hj, hle⟩
      have h1 : δ_d ^ 4 ≤ |d n j ω| ^ 4 := pow_le_pow_left₀ hδ_d_pos.le hle 4
      rw [abs_pow_four_eq_self] at h1
      exact h1.trans (Finset.single_le_sum (f := fun i ↦ d n i ω ^ 4)
        (fun i _ ↦ by rw [← abs_pow_four_eq_self]; positivity) (Finset.mem_Iic.mpr hj))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ Finset.sum_nonneg fun i _ ↦ by
        rw [← abs_pow_four_eq_self]; positivity) hSd_int (δ_d ^ 4)
    have hint_Sd : ∫ ω, S_d ω ∂P n ≤ ((T : ℝ) + 1) * B n := by
      rw [integral_finsetSum _ fun j _ ↦ by
        refine ((hd_l4 n j).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr
          (.of_forall fun ω ↦ ?_)
        dsimp only; rw [Real.norm_eq_abs, abs_pow_four_eq_self]]
      calc ∑ j ∈ Finset.Iic K, ∫ ω, d n j ω ^ 4 ∂P n
          ≤ ∑ _ ∈ Finset.Iic K, (B n / c n) := Finset.sum_le_sum fun j _ ↦ hd_f4 n j
        _ = ((K + 1 : ℕ) : ℝ) * (B n / c n) := by
            rw [Finset.sum_const, Nat.card_Iic, nsmul_eq_mul]
        _ = (((K + 1 : ℕ) : ℝ) / c n) * B n := by ring
        _ ≤ ((T : ℝ) + 1) * B n := mul_le_mul_of_nonneg_right hK_div_le (hB_nn n)
    calc (P n).real E_d ≤ (P n).real {ω | δ_d ^ 4 ≤ S_d ω} := measureReal_mono hsub_d
      _ ≤ (∫ ω, S_d ω ∂P n) / δ_d ^ 4 := (le_div_iff₀' (pow_pos hδ_d_pos 4)).mpr hmarkov
      _ ≤ (((T : ℝ) + 1) * B n) / δ_d ^ 4 := div_le_div_of_nonneg_right hint_Sd (by positivity)
      _ < η / 4 := hjump_lt
  calc (P n).real {ω | ∃ t ≤ T, ε ≤ |sel (SkorokhodSpace.stepPath (c n) ω t) -
          ouDuhamelMap α (sel (ω 0), polygonalPath (c n) (fun k ↦ d n k ω)) t|}
      ≤ (P n).real (E₀ ∪ E_M ∪ E_d) := measureReal_mono hsub_bad
    _ ≤ (P n).real (E₀ ∪ E_M) + (P n).real E_d := measureReal_union_le _ _
    _ ≤ (P n).real E₀ + (P n).real E_M + (P n).real E_d :=
        add_le_add_left (measureReal_union_le _ _) _
    _ < η / 4 + η / 4 + η / 4 := by linarith
    _ < η := by linarith

private lemma tendsto_probReal_condExp_sum_of_kernel_bound
    {P : ℕ → Measure (ℕ → ℝ × ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    {c δ : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop)
    {v : ℝ} (hv : 0 ≤ v) (hδ : Tendsto δ atTop (𝓝 0))
    (f_step : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ) (q_ker : ℕ → ℝ × ℝ → ℝ)
    (hce : ∀ n j, (P n)[f_step n j | Filtration.piLE j] =ᵐ[P n] fun ω ↦ q_ker n (ω j))
    (hq : ∀ n x, |q_ker n x - v / c n| ≤ δ n / c n)
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n).real {ω | ε ≤
      |∑ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊, ((P n)[f_step n j | Filtration.piLE j]) ω -
        v * (t : ℝ)|}) atTop (𝓝 0) := by
  have hlim_err : Tendsto (fun n ↦ (t : ℝ) * |δ n| + v / c n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ (t : ℝ) * |δ n|) atTop (𝓝 0) := by
      simpa using (continuous_abs.tendsto 0 |>.comp hδ).const_mul (t : ℝ)
    have h2 : Tendsto (fun n ↦ v / c n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hc_top).const_mul v
    simpa using h1.add h2
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hlim_err.eventually (gt_mem_nhds hε)] with n hn
  symm; rw [measureReal_eq_zero_iff]
  have hae_all : ∀ᵐ ω ∂P n, ∀ j ∈ Finset.range ⌊c n * (t : ℝ)⌋₊,
      ((P n)[f_step n j | Filtration.piLE j]) ω = q_ker n (ω j) :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ hce n j
  refine measure_mono_null (fun ω hω ↦ ?_) hae_all
  intro hall; rw [Set.mem_ofPred_eq] at hω
  let K := ⌊c n * (t : ℝ)⌋₊
  have hK_le : (K : ℝ) ≤ c n * (t : ℝ) := Nat.floor_le (mul_nonneg (hc_pos n).le t.coe_nonneg)
  have hK_gt : c n * (t : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum_eq : ∑ j ∈ Finset.range K, ((P n)[f_step n j | Filtration.piLE j]) ω =
      ∑ j ∈ Finset.range K, q_ker n (ω j) := Finset.sum_congr rfl fun j hj ↦ hall j hj
  have hdiff1 : |∑ j ∈ Finset.range K, q_ker n (ω j) - (K : ℝ) * (v / c n)| ≤
      (t : ℝ) * |δ n| := by
    have hrew : (∑ j ∈ Finset.range K, q_ker n (ω j)) - (K : ℝ) * (v / c n) =
        ∑ j ∈ Finset.range K, (q_ker n (ω j) - v / c n) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hrew]
    calc |∑ j ∈ Finset.range K, (q_ker n (ω j) - v / c n)|
        ≤ ∑ j ∈ Finset.range K, |q_ker n (ω j) - v / c n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range K, (|δ n| / c n) := Finset.sum_le_sum fun j _ ↦
          (hq n (ω j)).trans (div_le_div_of_nonneg_right (le_abs_self _) (hc_pos n).le)
      _ = (K : ℝ) * (|δ n| / c n) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (c n * (t : ℝ)) * (|δ n| / c n) :=
          mul_le_mul_of_nonneg_right hK_le (div_nonneg (abs_nonneg _) (hc_pos n).le)
      _ = (t : ℝ) * |δ n| := by field_simp [(hc_pos n).ne']
  have hdiff2 : |(K : ℝ) * (v / c n) - v * (t : ℝ)| ≤ v / c n := by
    have hle1 : 0 ≤ v * (t : ℝ) - (K : ℝ) * (v / c n) := by
      have hmul := mul_le_mul_of_nonneg_left hK_le hv
      have heq : v * (c n * (t : ℝ)) = c n * (v * (t : ℝ)) := by ring
      have heq2 : v * (K : ℝ) = c n * ((K : ℝ) * (v / c n)) := by field_simp [(hc_pos n).ne']
      nlinarith [hc_pos n]
    have hle2 : v * (t : ℝ) - (K : ℝ) * (v / c n) ≤ v / c n := by
      have hmul := mul_le_mul_of_nonneg_left hK_gt.le hv
      have heq1 : v * (c n * (t : ℝ)) = c n * (v * (t : ℝ)) := by ring
      have heq2 : v * ((K : ℝ) + 1) = c n * ((K : ℝ) * (v / c n) + v / c n) := by
        field_simp [(hc_pos n).ne']
      nlinarith [hc_pos n]
    rw [abs_sub_comm, abs_of_nonneg hle1]; exact hle2
  rw [hsum_eq] at hω
  linarith [abs_sub_le (∑ j ∈ Finset.range K, q_ker n (ω j)) ((K : ℝ) * (v / c n)) (v * (t : ℝ))]

private theorem tendstoInDistribution_stepPath_of_global_kernel_bounds
    {α₁ α₂ v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    {c ε_dr δ₁ δ₂ δ₁₂ B : ℕ → ℝ} {A : ℝ}
    (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop) (hA : 0 ≤ A)
    (hε_nn : ∀ n, 0 ≤ ε_dr n) (hε_lim : Tendsto ε_dr atTop (𝓝 0))
    (hδ₁_lim : Tendsto δ₁ atTop (𝓝 0)) (hδ₂_lim : Tendsto δ₂ atTop (𝓝 0))
    (hδ₁₂_lim : Tendsto δ₁₂ atTop (𝓝 0)) (hB_nn : ∀ n, 0 ≤ B n) (hB_lim : Tendsto B atTop (𝓝 0))
    {μ : ℕ → Measure (ℝ × ℝ)} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : TendstoInDistribution (Ω := fun _ : ℕ ↦ ℝ × ℝ) (fun _ ↦ id) atTop id μ
      ((gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod
        (gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂))))))
    {η : ℕ → Kernel (ℝ × ℝ) (ℝ × ℝ)} [∀ n, IsMarkovKernel (η n)]
    (h_lp₁ : ∀ n x, MemLp (fun y : ℝ × ℝ ↦ y.1 - x.1) (4 : ℕ) (η n x))
    (h_lp₂ : ∀ n x, MemLp (fun y : ℝ × ℝ ↦ y.2 - x.2) (4 : ℕ) (η n x))
    (h_dr₁ : ∀ n x, |∫ y, (y.1 - x.1) ∂η n x - (-(α₁ / c n) * x.1)| ≤ ε_dr n / c n)
    (h_dr₂ : ∀ n x, |∫ y, (y.2 - x.2) ∂η n x - (-(α₂ / c n) * x.2)| ≤ ε_dr n / c n)
    (h_var₁_le : ∀ n x, ∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂η n x) ^ 2 ∂η n x ≤ A / c n)
    (h_var₂_le : ∀ n x, ∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂η n x) ^ 2 ∂η n x ≤ A / c n)
    (h_var₁ : ∀ n x,
      |∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂η n x) ^ 2 ∂η n x - v₁ / c n| ≤ δ₁ n / c n)
    (h_var₂ : ∀ n x,
      |∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂η n x) ^ 2 ∂η n x - v₂ / c n| ≤ δ₂ n / c n)
    (h_cross : ∀ n x,
      |∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂η n x) *
          (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂η n x) ∂η n x| ≤ δ₁₂ n / c n)
    (h_four₁ : ∀ n x, ∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂η n x) ^ 4 ∂η n x ≤ B n / c n)
    (h_four₂ : ∀ n x, ∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂η n x) ^ 4 ∂η n x ≤ B n / c n) :
    TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
        (fun n ω ↦ SkorokhodSpace.stepPath (c n) ω)
        atTop (SkorokhodSpace.ofContinuous ∘ stationaryIndependentOU2D α₁ α₂ v₁ v₂)
        (fun n ↦ markovChainLaw (μ n) (η n)) (stationaryOU2DMeasure α₁ α₂ v₁ v₂) ∧
      ∀ T : ℕ, TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
        (fun n ω ↦ truncStepPath (c n) T ω)
        atTop (SkorokhodSpace.ofContinuous ∘ stopContinuousMap T ∘
          stationaryIndependentOU2D α₁ α₂ v₁ v₂)
        (fun n ↦ markovChainLaw (μ n) (η n)) (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
  let P : ℕ → Measure (ℕ → ℝ × ℝ) := fun n ↦ markovChainLaw (μ n) (η n)
  let ℱ := fun _ : ℕ ↦ Filtration.piLE (X := fun _ : ℕ ↦ ℝ × ℝ)
  let b₁ : ℕ → ℝ × ℝ → ℝ := fun n x ↦ ∫ y, (y.1 - x.1) ∂η n x
  let b₂ : ℕ → ℝ × ℝ → ℝ := fun n x ↦ ∫ y, (y.2 - x.2) ∂η n x
  let g₁ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun n p ↦ p.2.1 - p.1.1 - b₁ n p.1
  let g₂ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun n p ↦ p.2.2 - p.1.2 - b₂ n p.1
  let d₁ : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n k ω ↦ g₁ n (ω k, ω (k + 1))
  let d₂ : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n k ω ↦ g₂ n (ω k, ω (k + 1))
  let Y₀ : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ := fun _ ω ↦ ω 0
  have hg₁_meas (n : ℕ) : Measurable (g₁ n) :=
    ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst)).sub
      (measurable_condDrift_fst.comp measurable_fst)
  have hg₂_meas (n : ℕ) : Measurable (g₂ n) :=
    ((measurable_snd.comp measurable_snd).sub (measurable_snd.comp measurable_fst)).sub
      (measurable_condDrift_snd.comp measurable_fst)
  have hg₁_lp4 (n : ℕ) (x : ℝ × ℝ) : MemLp (fun y ↦ g₁ n (x, y)) (4 : ℕ) (η n x) :=
    (h_lp₁ n x).sub (memLp_const (b₁ n x))
  have hg₂_lp4 (n : ℕ) (x : ℝ × ℝ) : MemLp (fun y ↦ g₂ n (x, y)) (4 : ℕ) (η n x) :=
    (h_lp₂ n x).sub (memLp_const (b₂ n x))
  have hg₁_int4 (n : ℕ) (x : ℝ × ℝ) : Integrable (fun y ↦ |g₁ n (x, y)| ^ 4) (η n x) := by
    simpa [Real.norm_eq_abs] using (hg₁_lp4 n x).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hg₂_int4 (n : ℕ) (x : ℝ × ℝ) : Integrable (fun y ↦ |g₂ n (x, y)| ^ 4) (η n x) := by
    simpa [Real.norm_eq_abs] using (hg₂_lp4 n x).integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
  have hd₁_lp (n k : ℕ) : MemLp (d₁ n k) (4 : ℕ) (P n) :=
    memLp_pair_succ_markovChainLaw (μ n) (η n) (hg₁_meas n) (by norm_num) (hg₁_lp4 n)
      (fun x ↦ by simpa only [abs_pow_four_eq_self] using h_four₁ n x) k
  have hd₂_lp (n k : ℕ) : MemLp (d₂ n k) (4 : ℕ) (P n) :=
    memLp_pair_succ_markovChainLaw (μ n) (η n) (hg₂_meas n) (by norm_num) (hg₂_lp4 n)
      (fun x ↦ by simpa only [abs_pow_four_eq_self] using h_four₂ n x) k
  have hd₁_adapt (n k : ℕ) : StronglyMeasurable[ℱ n (k + 1)] (d₁ n k) :=
    (hg₁_meas n).stronglyMeasurable.comp_measurable
      ((measurable_piLE_apply (Nat.le_succ k)).prodMk (measurable_piLE_apply le_rfl))
  have hd₂_adapt (n k : ℕ) : StronglyMeasurable[ℱ n (k + 1)] (d₂ n k) :=
    (hg₂_meas n).stronglyMeasurable.comp_measurable
      ((measurable_piLE_apply (Nat.le_succ k)).prodMk (measurable_piLE_apply le_rfl))
  have hY₀_sm (n : ℕ) : StronglyMeasurable[ℱ n 0] (Y₀ n) :=
    stronglyMeasurable_piLE_comp_apply measurable_id le_rfl
  have hY₀_dist : TendstoInDistribution Y₀ atTop id P
      ((gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod
        (gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂))))) := by
    refine ⟨fun _ ↦ (measurable_pi_apply 0).aemeasurable, measurable_id.aemeasurable, ?_⟩
    refine hμ.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ n).map id = (P n).map (Y₀ n)
    rw [Measure.map_id]; exact (markovChainLaw_map_eval_zero (μ n) (η n)).symm
  have hg_abs_bd (g : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
      (hlp : ∀ n x, MemLp (fun y ↦ g n (x, y)) (4 : ℕ) (η n x))
      (hvle : ∀ n x, ∫ y, g n (x, y) ^ 2 ∂η n x ≤ A / c n) (n : ℕ) (x : ℝ × ℝ) :
      ∫ y, |g n (x, y)| ∂η n x ≤ 1 + A / c n := by
    have hpt (y : ℝ × ℝ) : |g n (x, y)| ≤ 1 + g n (x, y) ^ 2 := by
      nlinarith [sq_nonneg (|g n (x, y)| - 1), sq_abs (g n (x, y))]
    have h1 := ((hlp n x).mono_exponent (by norm_num)).integrable le_rfl
    have h2 := ((hlp n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
    calc ∫ y, |g n (x, y)| ∂η n x
        ≤ ∫ y, (1 + g n (x, y) ^ 2) ∂η n x := integral_mono h1.abs ((integrable_const 1).add h2) hpt
      _ = 1 + ∫ y, g n (x, y) ^ 2 ∂η n x := by
          rw [integral_add (integrable_const 1) h2, integral_const]; simp
      _ ≤ 1 + A / c n := add_le_add_right (hvle n x) 1
  have hd_zero (g : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (d : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ)
      (hgm : ∀ n, Measurable (g n)) (hlp : ∀ n x, MemLp (fun y ↦ g n (x, y)) (4 : ℕ) (η n x))
      (hvle : ∀ n x, ∫ y, g n (x, y) ^ 2 ∂η n x ≤ A / c n)
      (heq_d : ∀ n k, d n k = fun ω ↦ g n (ω k, ω (k + 1)))
      (hz : ∀ n x, ∫ y, g n (x, y) ∂η n x = 0) (n k : ℕ) : (P n)[d n k | ℱ n k] =ᵐ[P n] 0 := by
    rw [heq_d]; exact (condExp_pair_succ_markovChainLaw (μ n) (η n) (hgm n)
      (fun x ↦ ((hlp n x).mono_exponent (by norm_num)).integrable le_rfl)
      (hg_abs_bd g hlp hvle n) k).trans (.of_forall fun ω ↦ hz n (ω k))
  have hd₁_zero (n k : ℕ) : (P n)[d₁ n k | ℱ n k] =ᵐ[P n] 0 :=
    hd_zero g₁ d₁ hg₁_meas hg₁_lp4 h_var₁_le (fun _ _ ↦ rfl) (fun n x ↦ by
      have hint := ((h_lp₁ n x).mono_exponent (by norm_num)).integrable le_rfl
      dsimp only [g₁, b₁]; rw [integral_sub hint (integrable_const _), integral_const]; simp) n k
  have hd₂_zero (n k : ℕ) : (P n)[d₂ n k | ℱ n k] =ᵐ[P n] 0 :=
    hd_zero g₂ d₂ hg₂_meas hg₂_lp4 h_var₂_le (fun _ _ ↦ rfl) (fun n x ↦ by
      have hint := ((h_lp₂ n x).mono_exponent (by norm_num)).integrable le_rfl
      dsimp only [g₂, b₂]; rw [integral_sub hint (integrable_const _), integral_const]; simp) n k
  have hd_sq_ce (g : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (d : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ)
      (hgm : ∀ n, Measurable (g n)) (hlp : ∀ n x, MemLp (fun y ↦ g n (x, y)) (4 : ℕ) (η n x))
      (hvle : ∀ n x, ∫ y, g n (x, y) ^ 2 ∂η n x ≤ A / c n)
      (heq_d : ∀ n k ω, d n k ω = g n (ω k, ω (k + 1))) (n k : ℕ) :
      (P n)[fun ω' ↦ d n k ω' ^ 2 | ℱ n k] =ᵐ[P n] fun ω ↦ ∫ y, g n (ω k, y) ^ 2 ∂η n (ω k) := by
    simp_rw [heq_d]; exact condExp_pair_succ_markovChainLaw (μ n) (η n) ((hgm n).pow_const 2)
      (fun x ↦ ((hlp n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq)
      (fun x ↦ by
        simpa only [fun y ↦ abs_of_nonneg (sq_nonneg (g n (x, y)))] using hvle n x) k
  have hd₁_sq_ce := hd_sq_ce g₁ d₁ hg₁_meas hg₁_lp4 h_var₁_le fun _ _ _ ↦ rfl
  have hd₂_sq_ce := hd_sq_ce g₂ d₂ hg₂_meas hg₂_lp4 h_var₂_le fun _ _ _ ↦ rfl
  have hd_cross_ce (n k : ℕ) : (P n)[fun ω' ↦ d₁ n k ω' * d₂ n k ω' | ℱ n k] =ᵐ[P n]
      fun ω ↦ ∫ y, g₁ n (ω k, y) * g₂ n (ω k, y) ∂η n (ω k) := by
    refine condExp_pair_succ_markovChainLaw (C := A / c n + A / c n) (μ n) (η n)
      ((hg₁_meas n).mul (hg₂_meas n))
      (fun x ↦ ((hg₁_lp4 n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
        ((hg₂_lp4 n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))) (fun x ↦ ?_) k
    have h1 := ((hg₁_lp4 n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
    have h2 := ((hg₂_lp4 n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
    have hmul_int := ((hg₁_lp4 n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
      ((hg₂_lp4 n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
    calc ∫ y, |g₁ n (x, y) * g₂ n (x, y)| ∂η n x
        ≤ ∫ y, (g₁ n (x, y) ^ 2 + g₂ n (x, y) ^ 2) ∂η n x :=
          integral_mono hmul_int.abs (h1.add h2) fun y ↦ by
            rw [abs_mul]; nlinarith [sq_nonneg (|g₁ n (x, y)| - |g₂ n (x, y)|),
              sq_abs (g₁ n (x, y)), sq_abs (g₂ n (x, y))]
      _ = (∫ y, g₁ n (x, y) ^ 2 ∂η n x) + ∫ y, g₂ n (x, y) ^ 2 ∂η n x := integral_add h1 h2
      _ ≤ A / c n + A / c n := add_le_add (h_var₁_le n x) (h_var₂_le n x)
  have hd₁_sq_le (n k : ℕ) : ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₁ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n := by
    filter_upwards [hd₁_sq_ce n k] with ω hω; rw [hω]; exact h_var₁_le n (ω k)
  have hd₂_sq_le (n k : ℕ) : ∀ᵐ ω ∂P n, ((P n)[fun ω' ↦ d₂ n k ω' ^ 2 | ℱ n k]) ω ≤ A / c n := by
    filter_upwards [hd₂_sq_ce n k] with ω hω; rw [hω]; exact h_var₂_le n (ω k)
  have hd_four_bd (g : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (d : ℕ → ℕ → (ℕ → ℝ × ℝ) → ℝ)
      (hgm : ∀ n, Measurable (g n)) (hg4 : ∀ n x, Integrable (fun y ↦ |g n (x, y)| ^ 4) (η n x))
      (hf4 : ∀ n x, ∫ y, g n (x, y) ^ 4 ∂η n x ≤ B n / c n)
      (heq_d : ∀ n k ω, d n k ω = g n (ω k, ω (k + 1))) (n k : ℕ) :
      ∫ ω, d n k ω ^ 4 ∂P n ≤ B n / c n := by
    have hce := condExp_pair_succ_markovChainLaw (μ n) (η n) ((hgm n).pow_const 4)
      (fun x ↦ by simpa only [abs_pow_four_eq_self] using hg4 n x)
      (fun x ↦ by
        have habs : ∀ y, |g n (x, y) ^ 4| = g n (x, y) ^ 4 := fun y ↦
          abs_of_nonneg (by rw [← abs_pow_four_eq_self]; positivity)
        simpa only [habs] using hf4 n x) k
    simp_rw [heq_d]; rw [← integral_condExp ((ℱ n).le k)]
    refine (integral_mono_ae integrable_condExp (integrable_const (B n / c n)) ?_).trans_eq
      (by simp)
    filter_upwards [hce] with ω hω; rw [hω]; exact hf4 n (ω k)
  have hd₁_four (n k : ℕ) : ∫ ω, d₁ n k ω ^ 4 ∂P n ≤ B n / c n :=
    hd_four_bd g₁ d₁ hg₁_meas hg₁_int4 h_four₁ (fun _ _ _ ↦ rfl) n k
  have hd₂_four (n k : ℕ) : ∫ ω, d₂ n k ω ^ 4 ∂P n ≤ B n / c n :=
    hd_four_bd g₂ d₂ hg₂_meas hg₂_int4 h_four₂ (fun _ _ _ ↦ rfl) n k
  let U : ℕ → (ℕ → ℝ × ℝ) → C(ℝ≥0, ℝ × ℝ) := fun n ω ↦
    ouDuhamelMap2D α₁ α₂ (Y₀ n ω,
      (polygonalPath (c n) (fun k ↦ d₁ n k ω)).prodMk
        (polygonalPath (c n) (fun k ↦ d₂ n k ω)))
  have hU_dist : TendstoInDistribution U atTop
      (stationaryIndependentOU2D α₁ α₂ v₁ v₂) P (stationaryOU2DMeasure α₁ α₂ v₁ v₂) :=
    tendstoInDistribution_ouDuhamelMap2D_of_martingale_diff hc_pos hc_top hA hv₁ hv₂ hB_nn hB_lim
      hY₀_sm hY₀_dist hd₁_adapt hd₂_adapt hd₁_lp hd₂_lp hd₁_zero hd₂_zero hd₁_sq_le hd₂_sq_le
      hd₁_four hd₂_four
      (fun t _ hε ↦ tendsto_probReal_condExp_sum_of_kernel_bound hc_pos hc_top hv₁ hδ₁_lim
        (fun n j ω' ↦ d₁ n j ω' ^ 2) (fun n x ↦ ∫ y, g₁ n (x, y) ^ 2 ∂η n x) hd₁_sq_ce h_var₁ t hε)
      (fun t _ hε ↦ tendsto_probReal_condExp_sum_of_kernel_bound hc_pos hc_top hv₂ hδ₂_lim
        (fun n j ω' ↦ d₂ n j ω' ^ 2) (fun n x ↦ ∫ y, g₂ n (x, y) ^ 2 ∂η n x) hd₂_sq_ce h_var₂ t hε)
      (fun t _ hε ↦ by
        simpa only [zero_mul, sub_zero] using
          tendsto_probReal_condExp_sum_of_kernel_bound hc_pos hc_top le_rfl hδ₁₂_lim
            (fun n j ω' ↦ d₁ n j ω' * d₂ n j ω')
            (fun n x ↦ ∫ y, g₁ n (x, y) * g₂ n (x, y) ∂η n x) hd_cross_ce
            (fun n x ↦ by simpa only [zero_div, sub_zero] using h_cross n x) t hε)
  have hTight_Y₀ : IsTightMeasureSet (Set.range fun n ↦ (P n).map (Y₀ n)) :=
    (ProbabilityMeasure.tendsto_iff_isTightMeasureSet_and_subseq_tendsto.mp hY₀_dist.tendsto).1
  have hprob_step (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
      Tendsto (fun n ↦ P n {ω | ∃ t ≤ T, ε ≤ dist (SkorokhodSpace.stepPath (c n) ω t) (U n ω t)})
        atTop (𝓝 0) := by
    suffices hreal : Tendsto (fun n ↦ (P n).real
        {ω | ∃ t ≤ T, ε ≤ dist (SkorokhodSpace.stepPath (c n) ω t) (U n ω t)}) atTop (𝓝 0) by
      have hconv := ENNReal.continuous_ofReal.tendsto 0 |>.comp hreal
      rw [ENNReal.ofReal_zero] at hconv
      refine hconv.congr fun n ↦ ?_
      dsimp only [Function.comp_apply, measureReal_def]
      exact ENNReal.ofReal_toReal (measure_ne_top (P n) _)
    have h1 := tendsto_probReal_coord_step_sub_ouDuhamelMap
      hc_pos hc_top hA hε_nn hε_lim hB_nn hB_lim hTight_Y₀
      α₁ b₁ d₁ Prod.fst (fun p ↦ le_max_left |p.1| |p.2|)
      (fun n ω j ↦ by dsimp only [d₁, g₁]; ring) h_dr₁
      hd₁_adapt hd₁_lp hd₁_zero hd₁_sq_le hd₁_four T hε
    have h2 := tendsto_probReal_coord_step_sub_ouDuhamelMap
      hc_pos hc_top hA hε_nn hε_lim hB_nn hB_lim hTight_Y₀
      α₂ b₂ d₂ Prod.snd (fun p ↦ le_max_right |p.1| |p.2|)
      (fun n ω j ↦ by dsimp only [d₂, g₂]; ring) h_dr₂
      hd₂_adapt hd₂_lp hd₂_zero hd₂_sq_le hd₂_four T hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using h1.add h2)
    have hsub_union :
        {ω | ∃ t ≤ T, ε ≤ dist (SkorokhodSpace.stepPath (c n) ω t) (U n ω t)} ⊆
        {ω | ∃ t ≤ T, ε ≤ |(SkorokhodSpace.stepPath (c n) ω t).1 -
          ouDuhamelMap α₁ ((ω 0).1, polygonalPath (c n) (fun k ↦ d₁ n k ω)) t|} ∪
        {ω | ∃ t ≤ T, ε ≤ |(SkorokhodSpace.stepPath (c n) ω t).2 -
          ouDuhamelMap α₂ ((ω 0).2, polygonalPath (c n) (fun k ↦ d₂ n k ω)) t|} := by
      rintro ω ⟨t, ht, hdist⟩
      rw [Prod.dist_eq] at hdist
      rcases le_max_iff.mp hdist with hfst | hsnd
      · rw [Real.dist_eq] at hfst; exact Or.inl ⟨t, ht, hfst⟩
      · rw [Real.dist_eq] at hsnd; exact Or.inr ⟨t, ht, hsnd⟩
    exact (measureReal_mono hsub_union).trans (measureReal_union_le _ _)
  refine ⟨tendstoInDistribution_skorokhod_of_continuous_approx_varying
    (fun n ↦ (SkorokhodSpace.measurable_stepPath (c n)).aemeasurable) hU_dist
    (fun T _ hε ↦ hprob_step T hε), fun T ↦ ?_⟩
  have htrunc_meas (n : ℕ) : Measurable (truncStepPath (c n) T : (ℕ → ℝ × ℝ) → _) :=
    (SkorokhodSpace.measurable_stepPath (c n)).comp (measurable_pi_iff.mpr fun j ↦
      measurable_pi_apply (min j ⌊max (c n) 0 * (T : ℝ)⌋₊))
  refine tendstoInDistribution_skorokhod_of_continuous_approx_varying
    (fun n ↦ (htrunc_meas n).aemeasurable)
    (hU_dist.continuous_comp (continuous_stopContinuousMap T)) fun _ _ hε ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hprob_step (T : ℝ≥0) hε) (fun _ ↦ zero_le) fun n ↦ measure_mono ?_
  rintro ω ⟨t, -, hdist⟩
  dsimp only [Function.comp_apply] at hdist
  have hc_nn : 0 ≤ c n := (hc_pos n).le
  rcases le_total t (T : ℝ≥0) with htT | hTt
  · rw [truncStepPath_apply_of_le hc_nn htT, stopContinuousMap_apply, min_eq_left htT] at hdist
    exact ⟨t, htT, hdist⟩
  · rw [truncStepPath_apply_of_ge hc_nn hTt, stopContinuousMap_apply, min_eq_right hTt] at hdist
    exact ⟨(T : ℝ≥0), le_rfl, hdist⟩

end GloballyPerturbedMarkovChainLimit

/-! ### 3. Localization Transfer and General 2D Diagonal OU Markov Chain Limit -/

section LocalizationAndMainTheorem

private lemma map_stepPath_closed_le_of_prefix_eq
    (P Pm : Measure (ℕ → ℝ × ℝ)) [IsProbabilityMeasure P] [IsProbabilityMeasure Pm]
    {c R : ℝ} (hc : 0 < c) {T k : ℕ} (hTk : k ≤ T)
    (heq : ∀ (M : ℕ) (C : Set (Fin (M + 1) → ℝ × ℝ)), MeasurableSet C →
      (∀ w ∈ C, ∀ i : Fin (M + 1), |(w i).1| ≤ R ∧ |(w i).2| ≤ R) →
      P ((fun ω i ↦ ω i.1) ⁻¹' C) = Pm ((fun ω i ↦ ω i.1) ⁻¹' C))
    {F : Set (SkorokhodSpace (ℝ × ℝ))} (hF : IsClosed F) :
    (P.map (SkorokhodSpace.stepPath c)) F ≤
      (Pm.map (truncStepPath c T)) (uniformThickeningVarying F k) +
        (Pm.map (SkorokhodSpace.stepPath c)) (skorokhodExitClosure T R) := by
  have hc_nn : 0 ≤ c := hc.le
  let M : ℕ := ⌊max c 0 * (T : ℝ)⌋₊
  have hM_eq : M = ⌊c * (T : ℝ)⌋₊ := by simp [M, max_eq_left hc_nn]
  let πM : (ℕ → ℝ × ℝ) → (Fin (M + 1) → ℝ × ℝ) := fun ω i ↦ ω i.1
  have hπ_m : Measurable πM := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let extM : (Fin (M + 1) → ℝ × ℝ) → (ℕ → ℝ × ℝ) :=
    fun w j ↦ w ⟨min j M, Nat.lt_succ_of_le (min_le_right j M)⟩
  have hextM_m : Measurable extM := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  let Ak := uniformThickeningVarying F k
  have hAk_m : MeasurableSet Ak := isClosed_closure.measurableSet
  have hEx_m : MeasurableSet (skorokhodExitClosure (E := ℝ × ℝ) T R) :=
    isClosed_closure.measurableSet
  have htrunc_m : Measurable (truncStepPath c T : (ℕ → ℝ × ℝ) → _) :=
    (SkorokhodSpace.measurable_stepPath c).comp (hextM_m.comp hπ_m)
  have hF_sub : SkorokhodSpace.stepPath c ⁻¹' F ⊆ truncStepPath c T ⁻¹' Ak :=
    fun ω hω ↦ subset_closure ⟨SkorokhodSpace.stepPath c ω, hω, fun t ht ↦ by
      rw [truncStepPath_apply_of_le hc_nn (ht.trans (Nat.cast_le.mpr hTk)), dist_self]
      positivity⟩
  let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | |x.1| ≤ R ∧ |x.2| ≤ R}
  have hS_m : MeasurableSet S :=
    ((isClosed_Iic.preimage (continuous_abs.comp continuous_fst)).inter
      (isClosed_Iic.preimage (continuous_abs.comp continuous_snd))).measurableSet
  let G : Set (Fin (M + 1) → ℝ × ℝ) := {w | ∀ i : Fin (M + 1), w i ∈ S}
  have hG_m : MeasurableSet G :=
    (MeasurableSet.univ_pi fun _ ↦ hS_m).congr (by ext w; simp [G])
  let B_in : Set (Fin (M + 1) → ℝ × ℝ) := G ∩ (SkorokhodSpace.stepPath c ∘ extM) ⁻¹' Ak
  have hBin_m : MeasurableSet B_in :=
    hG_m.inter (hAk_m.preimage ((SkorokhodSpace.measurable_stepPath c).comp hextM_m))
  have hP_G : P (πM ⁻¹' G) = Pm (πM ⁻¹' G) := heq M G hG_m fun w hw i ↦ hw i
  have hP_Gc : P (πM ⁻¹' G)ᶜ = Pm (πM ⁻¹' G)ᶜ := by
    rw [measure_compl (hG_m.preimage hπ_m) (measure_ne_top _ _),
      measure_compl (hG_m.preimage hπ_m) (measure_ne_top _ _),
      measure_univ, measure_univ, hP_G]
  have hP_Bin : P (πM ⁻¹' B_in) = Pm (πM ⁻¹' B_in) := heq M B_in hBin_m fun w hw i ↦ hw.1 i
  have hGc_sub : (πM ⁻¹' G)ᶜ ⊆
      SkorokhodSpace.stepPath c ⁻¹' skorokhodExitClosure T R := fun ω hω ↦ by
    simp only [G, πM, S, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, not_forall,
      not_and] at hω
    obtain ⟨i, hi⟩ := hω
    have hiM : i.1 ≤ ⌊c * (T : ℝ)⌋₊ := by rw [← hM_eq]; exact Nat.le_of_lt_succ i.2
    have hnorm : R ≤ ‖ω i.1‖ := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      by_contra hlt; push Not at hlt
      exact hi ((le_max_left _ _).trans hlt.le) ((le_max_right _ _).trans hlt.le)
    exact stepPath_mem_skorokhodExitClosure hc hiM hnorm
  rw [Measure.map_apply (SkorokhodSpace.measurable_stepPath c) hF.measurableSet,
    Measure.map_apply htrunc_m hAk_m,
    Measure.map_apply (SkorokhodSpace.measurable_stepPath c) hEx_m]
  have hsplit : truncStepPath c T ⁻¹' Ak ⊆ πM ⁻¹' B_in ∪ (πM ⁻¹' G)ᶜ := fun ω hω ↦
    (Classical.em (ω ∈ πM ⁻¹' G)).imp (fun hG ↦ ⟨hG, hω⟩) id
  calc P (SkorokhodSpace.stepPath c ⁻¹' F)
      ≤ P (truncStepPath c T ⁻¹' Ak) := measure_mono hF_sub
    _ ≤ P (πM ⁻¹' B_in ∪ (πM ⁻¹' G)ᶜ) := measure_mono hsplit
    _ ≤ P (πM ⁻¹' B_in) + P (πM ⁻¹' G)ᶜ := measure_union_le _ _
    _ = Pm (πM ⁻¹' B_in) + Pm (πM ⁻¹' G)ᶜ := by rw [hP_Bin, hP_Gc]
    _ ≤ Pm (truncStepPath c T ⁻¹' Ak) +
          Pm (SkorokhodSpace.stepPath c ⁻¹' skorokhodExitClosure T R) :=
        add_le_add (measure_mono fun _ h ↦ h.2) (measure_mono hGc_sub)

private lemma limsup_map_stepPath_le_stop
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hZm : Measurable Z) {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    {P : ℕ → Measure (ℕ → ℝ × ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    {F : Set (SkorokhodSpace (ℝ × ℝ))} (hF : IsClosed F) {T k : ℕ} (hTk : k ≤ T)
    (hcutoff : ∀ m : ℕ, ∃ Pm : ℕ → Measure (ℕ → ℝ × ℝ),
      ∃ (_ : ∀ n, IsProbabilityMeasure (Pm n)),
        (∀ᶠ n in atTop, ∀ (M : ℕ) (C : Set (Fin (M + 1) → ℝ × ℝ)), MeasurableSet C →
          (∀ w ∈ C, ∀ i : Fin (M + 1), |(w i).1| ≤ (m + 1 : ℝ) ∧ |(w i).2| ≤ (m + 1 : ℝ)) →
          P n ((fun ω i ↦ ω i.1) ⁻¹' C) = Pm n ((fun ω i ↦ ω i.1) ⁻¹' C)) ∧
        TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
          (fun n ω ↦ SkorokhodSpace.stepPath (c n) ω)
          atTop (SkorokhodSpace.ofContinuous ∘ Z) Pm P' ∧
        ∀ T : ℕ, TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
          (fun n ω ↦ truncStepPath (c n) T ω)
          atTop (SkorokhodSpace.ofContinuous ∘ stopContinuousMap T ∘ Z) Pm P') :
    limsup (fun n ↦ ((P n).map (SkorokhodSpace.stepPath (c n))) F) atTop ≤
      (P'.map (SkorokhodSpace.ofContinuous ∘ stopContinuousMap T ∘ Z))
        (uniformThickeningVarying F k) := by
  have hZ_meas : Measurable (SkorokhodSpace.ofContinuous ∘ Z) :=
    SkorokhodSpace.continuous_ofContinuous.measurable.comp hZm
  have hAk_closed : IsClosed (uniformThickeningVarying F k) := isClosed_closure
  let gZ : Ω' → ℝ := fun ω' ↦ ‖ContinuousMap.restrictIccReal (T + 1) (Z ω')‖
  have hgZ_meas : Measurable gZ :=
    continuous_norm.measurable.comp
      ((ContinuousMap.continuous_restrictIccReal (T + 1)).measurable.comp hZm)
  let E_tail (m : ℕ) : Set Ω' := gZ ⁻¹' Set.Ici (m : ℝ)
  have hE_meas (m : ℕ) : MeasurableSet (E_tail m) := isClosed_Ici.measurableSet.preimage hgZ_meas
  have hE_anti : Antitone E_tail := fun m₁ m₂ hm _ hω' ↦ le_trans (Nat.cast_le.mpr hm) hω'
  have hE_inter : (⋂ m : ℕ, E_tail m) = ∅ := by
    ext ω'; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, E_tail,
      Set.mem_preimage, Set.mem_Ici]
    obtain ⟨m, hm⟩ := exists_nat_gt (gZ ω'); exact ⟨m, not_le.mpr hm⟩
  have hE_zero : Tendsto (fun m ↦ P' (E_tail m)) atTop (𝓝 0) := by
    have ht := tendsto_measure_iInter_atTop (fun m ↦ (hE_meas m).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top P' _⟩
    rwa [hE_inter, measure_empty] at ht
  refine ge_of_tendsto (by simpa only [add_zero] using tendsto_const_nhds.add hE_zero)
    (Eventually.of_forall fun m ↦ ?_)
  obtain ⟨Pm, _, hPm_eq, hη_full, hη_stop⟩ := hcutoff m
  have hEx_closed : IsClosed (skorokhodExitClosure (E := ℝ × ℝ) T (m + 1 : ℝ)) := isClosed_closure
  let u : ℕ → ℝ≥0∞ := fun n ↦ ((Pm n).map (truncStepPath (c n) T)) (uniformThickeningVarying F k)
  let v : ℕ → ℝ≥0∞ := fun n ↦
    ((Pm n).map (SkorokhodSpace.stepPath (c n))) (skorokhodExitClosure T (m + 1 : ℝ))
  have h_ev_n : ∀ᶠ n in atTop, ((P n).map (SkorokhodSpace.stepPath (c n))) F ≤ (u + v) n := by
    filter_upwards [hPm_eq] with n hn_eq
    exact map_stepPath_closed_le_of_prefix_eq (P n) (Pm n) (hc_pos n) hTk hn_eq hF
  have hls1 : limsup u atTop ≤
      (P'.map (SkorokhodSpace.ofContinuous ∘ stopContinuousMap T ∘ Z))
        (uniformThickeningVarying F k) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hη_stop T).tendsto hAk_closed
  have hls2 : limsup v atTop ≤
      (P'.map (SkorokhodSpace.ofContinuous ∘ Z)) (skorokhodExitClosure T (m + 1 : ℝ)) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hη_full.tendsto hEx_closed
  have hexit_le : (P'.map (SkorokhodSpace.ofContinuous ∘ Z))
      (skorokhodExitClosure T (m + 1 : ℝ)) ≤ P' (E_tail m) := by
    rw [Measure.map_apply hZ_meas hEx_closed.measurableSet]
    refine measure_mono fun ω' hω' ↦ ?_
    have hge := norm_restrictIccReal_ge_of_ofContinuous_mem_skorokhodExitClosure hω'
    change (m : ℝ) ≤ gZ ω'; linarith
  exact (limsup_le_limsup h_ev_n).trans
    ((ENNReal.limsup_add_le' u v).trans (add_le_add hls1 (hls2.trans hexit_le)))

private lemma tendstoInDistribution_stepPath_of_localized_cutoff
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → C(ℝ≥0, ℝ × ℝ)} (hZm : Measurable Z) {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n)
    {P : ℕ → Measure (ℕ → ℝ × ℝ)} [∀ n, IsProbabilityMeasure (P n)]
    (hcutoff : ∀ m : ℕ, ∃ Pm : ℕ → Measure (ℕ → ℝ × ℝ), ∃ (_ : ∀ n, IsProbabilityMeasure (Pm n)),
      (∀ᶠ n in atTop, ∀ (M : ℕ) (C : Set (Fin (M + 1) → ℝ × ℝ)), MeasurableSet C →
        (∀ w ∈ C, ∀ i : Fin (M + 1), |(w i).1| ≤ (m + 1 : ℝ) ∧ |(w i).2| ≤ (m + 1 : ℝ)) →
        P n ((fun ω i ↦ ω i.1) ⁻¹' C) = Pm n ((fun ω i ↦ ω i.1) ⁻¹' C)) ∧
      TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
        (fun n ω ↦ SkorokhodSpace.stepPath (c n) ω) atTop (SkorokhodSpace.ofContinuous ∘ Z) Pm P' ∧
      ∀ T : ℕ, TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
        (fun n ω ↦ truncStepPath (c n) T ω)
        atTop (SkorokhodSpace.ofContinuous ∘ stopContinuousMap T ∘ Z) Pm P') :
    TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ) (fun n ω ↦ SkorokhodSpace.stepPath (c n) ω)
      atTop (SkorokhodSpace.ofContinuous ∘ Z) P P' := by
  have hZ_meas : Measurable (SkorokhodSpace.ofContinuous ∘ Z) :=
    SkorokhodSpace.continuous_ofContinuous.measurable.comp hZm
  refine ⟨fun n ↦ (SkorokhodSpace.measurable_stepPath (c n)).aemeasurable, hZ_meas.aemeasurable,
    tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_⟩
  have hAk_closed (k : ℕ) : IsClosed (uniformThickeningVarying F k) := isClosed_closure
  have hAk_tendsto : Tendsto
      (fun k ↦ (P'.map (SkorokhodSpace.ofContinuous ∘ Z)) (uniformThickeningVarying F k))
      atTop (𝓝 ((P'.map (SkorokhodSpace.ofContinuous ∘ Z)) F)) := by
    simpa only [iInter_uniformThickeningVarying_eq hF, Function.comp_def] using
      tendsto_measure_iInter_atTop (fun k ↦ (hAk_closed k).measurableSet.nullMeasurableSet)
        (antitone_uniformThickeningVarying F) ⟨0, measure_ne_top _ _⟩
  refine ge_of_tendsto hAk_tendsto (Eventually.of_forall fun k ↦ ?_)
  have hstop_dist : TendstoInDistribution
      (fun T : ℕ ↦ SkorokhodSpace.ofContinuous ∘ stopContinuousMap T ∘ Z)
      atTop (SkorokhodSpace.ofContinuous ∘ Z) (fun _ ↦ P') P' :=
    tendstoInDistribution_of_ae_tendsto (μ' := P')
      (fun T ↦ (SkorokhodSpace.continuous_ofContinuous.measurable.comp
        ((continuous_stopContinuousMap T).measurable.comp hZm)).aemeasurable)
      hZ_meas.aemeasurable (.of_forall fun ω' ↦
        (SkorokhodSpace.continuous_ofContinuous.tendsto (Z ω')).comp
          (tendsto_stopContinuousMap_atTop (Z ω')))
  exact ((limsup_const (f := atTop) _).symm.trans_le
    (limsup_le_limsup (eventually_atTop.mpr ⟨k, fun T hTk ↦
      limsup_map_stepPath_le_stop hZm hc_pos hF hTk hcutoff⟩))).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hstop_dist.tendsto isClosed_closure)

private lemma bddAbove_and_tendsto_sSup_zero_of_tendstoUniformlyOn {S : Set (ℝ × ℝ)}
    {F : ℕ → ℝ × ℝ → ℝ} (hS : S.Nonempty) (hF_nn : ∀ n x, 0 ≤ F n x)
    (hF_bd : ∀ n, ∀ x ∈ S, F n x ≤ 1) (hF_unif : TendstoUniformlyOn F (fun _ ↦ 0) atTop S) :
    (∀ n, BddAbove (F n '' S)) ∧ (∀ n, 0 ≤ sSup (F n '' S)) ∧
      (∀ n, ∀ x ∈ S, F n x ≤ sSup (F n '' S)) ∧ Tendsto (fun n ↦ sSup (F n '' S)) atTop (𝓝 0) := by
  have hbdd (n : ℕ) : BddAbove (F n '' S) := ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact hF_bd n x hx⟩
  have hne (n : ℕ) : (F n '' S).Nonempty := hS.image (F n)
  obtain ⟨x₀, hx₀⟩ := hS
  have hnn (n : ℕ) : 0 ≤ sSup (F n '' S) :=
    (hF_nn n x₀).trans (le_csSup (hbdd n) ⟨x₀, hx₀, rfl⟩)
  have hle (n : ℕ) (x : ℝ × ℝ) (hx : x ∈ S) : F n x ≤ sSup (F n '' S) :=
    le_csSup (hbdd n) ⟨x, hx, rfl⟩
  refine ⟨hbdd, hnn, hle, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hF_unif) (ε / 2) (half_pos hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn n)]
  refine (csSup_le (hne n) ?_).trans_lt (half_lt_self hε)
  rintro _ ⟨x, hx, rfl⟩
  have hd := hn x hx; rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hF_nn n x)] at hd
  exact hd.le

private lemma centered_coord_moment_bounds {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν]
    {c α x_coord v v_other M_b e_dr e_s e_f4 : ℝ} {Δ : ℝ × ℝ → ℝ}
    (hc1 : 1 ≤ c) (hα : 0 < α) (hv_other : 0 < v_other) (hMb : α * |x_coord| + 1 ≤ M_b)
    (hlp4 : MemLp Δ (4 : ℕ) ν) (hdr_sup : |c * ∫ y, Δ y ∂ν - (-α * x_coord)| ≤ e_dr)
    (hdr_pt : |c * ∫ y, Δ y ∂ν - (-α * x_coord)| ≤ 1 / 2)
    (hs_sup : |c * ∫ y, Δ y ^ 2 ∂ν - v| ≤ e_s) (hs_half : |c * ∫ y, Δ y ^ 2 ∂ν - v| ≤ 1 / 2)
    (hf4_sup : c * ∫ y, Δ y ^ 4 ∂ν ≤ e_f4) :
    let b := ∫ y, Δ y ∂ν
    |b - -(α / c) * x_coord| ≤ e_dr / c ∧ |c * b| ≤ M_b ∧
    ∫ y, (Δ y - b) ^ 2 ∂ν ≤ (v + v_other + 2) / c ∧
    |∫ y, (Δ y - b) ^ 2 ∂ν - v / c| ≤ (e_s + M_b ^ 2 / c) / c ∧
    ∫ y, (Δ y - b) ^ 4 ∂ν ≤ (8 * e_f4 + (8 * M_b ^ 4 + 3 * (v ^ 2 + v_other ^ 2)) / c) / c := by
  intro b
  have hc : 0 < c := by linarith
  have hMb_nn : 0 ≤ M_b := (by positivity : 0 ≤ α * |x_coord| + 1).trans hMb
  have hdr : |b - -(α / c) * x_coord| ≤ e_dr / c := by
    rw [le_div_iff₀ hc, show |b - -(α / c) * x_coord| * c = |c * b - (-α * x_coord)| by
      nth_rw 2 [← abs_of_pos hc]; rw [← abs_mul]; congr 1; field_simp [hc.ne']]
    exact hdr_sup
  have hcb_le : |c * b| ≤ M_b := by
    have htri := abs_sub_le (c * b) (-α * x_coord) 0
    rw [sub_zero] at htri
    have hax : |-α * x_coord - 0| = α * |x_coord| := by
      rw [sub_zero, neg_mul, abs_neg, abs_mul, abs_of_pos hα]
    linarith
  have hb_le : |b| ≤ M_b / c := by
    rw [le_div_iff₀ hc]; simpa [abs_mul, abs_of_pos hc, mul_comm] using hcb_le
  have hint1 := (hlp4.mono_exponent (by norm_num)).integrable le_rfl
  have hint2 := (hlp4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq
  have hvar_eq : ∫ y, (Δ y - b) ^ 2 ∂ν = (∫ y, Δ y ^ 2 ∂ν) - b ^ 2 := by
    have hexp : (fun y : ℝ × ℝ ↦ (Δ y - b) ^ 2) = fun y ↦ (Δ y ^ 2 - (2 * b) * Δ y) + b ^ 2 := by
      ext y; ring
    have hsub_int : Integrable (fun y ↦ Δ y ^ 2 - (2 * b) * Δ y) ν := hint2.sub (hint1.const_mul _)
    rw [hexp, integral_add hsub_int (integrable_const _),
      integral_sub hint2 (hint1.const_mul _), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]; change (∫ y, Δ y ^ 2 ∂ν) - 2 * b * b + b ^ 2 = _; ring
  have hv_le : ∫ y, (Δ y - b) ^ 2 ∂ν ≤ (v + v_other + 2) / c := by
    rw [hvar_eq, le_div_iff₀ hc]
    linarith [(abs_le.mp hs_half).2, show (∫ y, Δ y ^ 2 ∂ν - b ^ 2) * c ≤ c * ∫ y, Δ y ^ 2 ∂ν by
      nlinarith [sq_nonneg b, hc]]
  have hbsq : c * b ^ 2 ≤ M_b ^ 2 / c := by
    rw [le_div_iff₀ hc]; have hsq := pow_le_pow_left₀ (abs_nonneg _) hcb_le 2
    rw [sq_abs] at hsq; linarith [show c * b ^ 2 * c = (c * b) ^ 2 by ring]
  have hv_err : |∫ y, (Δ y - b) ^ 2 ∂ν - v / c| ≤ (e_s + M_b ^ 2 / c) / c := by
    rw [hvar_eq, le_div_iff₀ hc, show |(∫ y, Δ y ^ 2 ∂ν) - b ^ 2 - v / c| * c =
        |(c * ∫ y, Δ y ^ 2 ∂ν - v) - c * b ^ 2| by
      nth_rw 2 [← abs_of_pos hc]; rw [← abs_mul]; congr 1; field_simp [hc.ne']; ring]
    have htri := abs_sub (c * ∫ y, Δ y ^ 2 ∂ν - v) (c * b ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ c * b ^ 2)] at htri; linarith
  have int_pow4 {g : ℝ × ℝ → ℝ} (hg : MemLp g (4 : ℕ) ν) : Integrable (fun y ↦ g y ^ 4) ν :=
    (hg.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_pow_four_eq_self])
  have hf4 : ∫ y, (Δ y - b) ^ 4 ∂ν ≤
      (8 * e_f4 + (8 * M_b ^ 4 + 3 * (v ^ 2 + v_other ^ 2)) / c) / c := by
    have pow4_ineq (a u : ℝ) : (a - u) ^ 4 ≤ 8 * a ^ 4 + 8 * u ^ 4 :=
      calc (a - u) ^ 4 = ((a - u) ^ 2) ^ 2 := by ring
        _ ≤ (2 * a ^ 2 + 2 * u ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (a + u)]) 2
        _ ≤ 8 * a ^ 4 + 8 * u ^ 4 := by nlinarith [sq_nonneg (2 * a ^ 2 - 2 * u ^ 2)]
    have hle : ∫ y, (Δ y - b) ^ 4 ∂ν ≤ 8 * (∫ y, Δ y ^ 4 ∂ν) + 8 * b ^ 4 := by
      calc ∫ y, (Δ y - b) ^ 4 ∂ν
          ≤ ∫ y, (8 * Δ y ^ 4 + 8 * b ^ 4) ∂ν :=
            integral_mono (int_pow4 (hlp4.sub (memLp_const b)))
              (((int_pow4 hlp4).const_mul 8).add (integrable_const _)) (fun y ↦ pow4_ineq (Δ y) b)
        _ = 8 * (∫ y, Δ y ^ 4 ∂ν) + 8 * b ^ 4 := by
            rw [integral_add ((int_pow4 hlp4).const_mul 8) (integrable_const _),
              integral_const_mul, integral_const]; simp
    rw [le_div_iff₀ hc]
    have hb4_le : 8 * b ^ 4 * c ≤ (8 * M_b ^ 4) / c := by
      have hp4 := pow_le_pow_left₀ (abs_nonneg b) hb_le 4; rw [abs_pow_four_eq_self] at hp4
      have hc2_le : c ^ 2 ≤ c ^ 4 := by nlinarith [sq_nonneg (c - 1)]
      have h1 : (M_b / c) ^ 4 * c ^ 2 ≤ M_b ^ 4 := by
        rw [div_pow, div_mul_eq_mul_div]
        exact (div_le_iff₀ (pow_pos hc 4)).mpr
          (mul_le_mul_of_nonneg_left hc2_le (pow_nonneg hMb_nn 4))
      rw [le_div_iff₀ hc]; linarith [mul_le_mul_of_nonneg_right hp4 (sq_nonneg c)]
    linarith [show 0 ≤ 3 * (v ^ 2 + v_other ^ 2) / c by positivity,
      show (8 * (∫ y, Δ y ^ 4 ∂ν) + 8 * b ^ 4) * c =
        8 * (c * ∫ y, Δ y ^ 4 ∂ν) + 8 * b ^ 4 * c by ring,
      mul_le_mul_of_nonneg_right hle hc.le, add_div (8 * M_b ^ 4) (3 * (v ^ 2 + v_other ^ 2)) c]
  exact ⟨hdr, hcb_le, hv_le, hv_err, hf4⟩

private def HasStepBoundsAt (ν : Measure (ℝ × ℝ)) (α₁ α₂ v₁ v₂ c A ε_dr δ₁ δ₂ δ₁₂ B : ℝ)
    (x : ℝ × ℝ) : Prop :=
  MemLp (fun y : ℝ × ℝ ↦ y.1 - x.1) (4 : ℕ) ν ∧ MemLp (fun y : ℝ × ℝ ↦ y.2 - x.2) (4 : ℕ) ν ∧
  |∫ y, (y.1 - x.1) ∂ν - (-(α₁ / c) * x.1)| ≤ ε_dr / c ∧
  |∫ y, (y.2 - x.2) ∂ν - (-(α₂ / c) * x.2)| ≤ ε_dr / c ∧
  ∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂ν) ^ 2 ∂ν ≤ A / c ∧
  ∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂ν) ^ 2 ∂ν ≤ A / c ∧
  |∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂ν) ^ 2 ∂ν - v₁ / c| ≤ δ₁ / c ∧
  |∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂ν) ^ 2 ∂ν - v₂ / c| ≤ δ₂ / c ∧
  |∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂ν) * (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂ν) ∂ν| ≤ δ₁₂ / c ∧
  ∫ y, (y.1 - x.1 - ∫ z, (z.1 - x.1) ∂ν) ^ 4 ∂ν ≤ B / c ∧
  ∫ y, (y.2 - x.2 - ∫ z, (z.2 - x.2) ∂ν) ^ 4 ∂ν ≤ B / c

private lemma hasStepBoundsAt_discreteOU2DKernel {α₁ α₂ v₁ v₂ c A ε_dr δ₁ δ₂ δ₁₂ B : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hc : 0 < c) (hA₁ : v₁ ≤ A) (hA₂ : v₂ ≤ A)
    (hε : 0 ≤ ε_dr) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₁₂ : 0 ≤ δ₁₂)
    (hB : 3 * (v₁ ^ 2 + v₂ ^ 2) / c ≤ B) (x : ℝ × ℝ) :
    HasStepBoundsAt (discreteOU2DKernel α₁ α₂ v₁ v₂ c x) α₁ α₂ v₁ v₂ c A ε_dr δ₁ δ₂ δ₁₂ B x := by
  have hlp := memLp_sub_discreteOU2DKernel α₁ α₂ v₁ v₂ c x
  have hsq := integral_cent_sq_discreteOU2DKernel hv₁ hv₂ hc α₁ α₂ x
  have hcr := integral_cent_cross_discreteOU2DKernel α₁ α₂ v₁ v₂ c x
  have hf4 := integral_cent_pow_four_discreteOU2DKernel hv₁ hv₂ hc α₁ α₂ x
  have hf4_le (v : ℝ) (h_v_sq : v ^ 2 ≤ v₁ ^ 2 + v₂ ^ 2) : 3 * (v / c) ^ 2 ≤ B / c := by
    rw [show 3 * (v / c) ^ 2 = (3 * v ^ 2 / c) / c by ring]
    exact div_le_div_of_nonneg_right
      ((div_le_div_of_nonneg_right (by linarith) hc.le).trans hB) hc.le
  exact ⟨hlp.1, hlp.2,
    by rw [integral_fst_sub_discreteOU2DKernel, sub_self, abs_zero]; positivity,
    by rw [integral_snd_sub_discreteOU2DKernel, sub_self, abs_zero]; positivity,
    by rw [hsq.1]; exact div_le_div_of_nonneg_right hA₁ hc.le,
    by rw [hsq.2]; exact div_le_div_of_nonneg_right hA₂ hc.le,
    by rw [hsq.1, sub_self, abs_zero]; positivity,
    by rw [hsq.2, sub_self, abs_zero]; positivity,
    by rw [hcr, abs_zero]; positivity,
    by rw [hf4.1]; exact hf4_le v₁ (le_add_of_nonneg_right (sq_nonneg v₂)),
    by rw [hf4.2]; exact hf4_le v₂ (le_add_of_nonneg_left (sq_nonneg v₁))⟩

/-- **General 2D diagonal Ornstein–Uhlenbeck Skorokhod $J_1$ diffusion limit theorem for
accelerated time-homogeneous Markov chains**:
let `(κ n)` be a sequence of Markov kernels on `ℝ × ℝ` accelerated at clock rate `c n → ∞`
(`0 < c n`), with initial laws `μ n` converging weakly to the stationary product Gaussian law
`gaussianReal 0 (v₁ / (2 α₁)) ⊗ gaussianReal 0 (v₂ / (2 α₂))` (`0 < α₁, α₂, v₁, v₂`). Suppose each
step increment belongs to `L⁴(κ n x)` and on every compact box
`S_L = {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L}` (`L > 0`) as `n → ∞`:
* `c n * ∫ y, (y.1 - x.1) ∂κ n x → -α₁ * x.1` and `c n * ∫ y, (y.2 - x.2) ∂κ n x → -α₂ * x.2`
  uniformly on `S_L`,
* `c n * ∫ y, (y.1 - x.1)^2 ∂κ n x → v₁` and `c n * ∫ y, (y.2 - x.2)^2 ∂κ n x → v₂` uniformly on
  `S_L`,
* `c n * ∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x → 0` uniformly on `S_L`,
* `c n * ∫ y, (y.1 - x.1)^4 ∂κ n x → 0` and `c n * ∫ y, (y.2 - x.2)^4 ∂κ n x → 0` uniformly on
  `S_L`.

Then under `markovChainLaw (μ n) (κ n)`, the accelerated càdlàg step paths
`ω ↦ SkorokhodSpace.stepPath (c n) ω` converge in distribution in `SkorokhodSpace (ℝ × ℝ)` to
`SkorokhodSpace.ofContinuous ∘ stationaryIndependentOU2D α₁ α₂ v₁ v₂` under
`stationaryOU2DMeasure α₁ α₂ v₁ v₂`. -/
theorem tendstoInDistribution_stepPath_stationaryIndependentOU2D_of_markovChain
    {α₁ α₂ v₁ v₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop)
    {μ : ℕ → Measure (ℝ × ℝ)} [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : TendstoInDistribution (Ω := fun _ : ℕ ↦ ℝ × ℝ) (fun _ ↦ id) atTop id μ
      ((gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod
        (gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂))))))
    {κ : ℕ → Kernel (ℝ × ℝ) (ℝ × ℝ)} [∀ n, IsMarkovKernel (κ n)]
    (h_lp₁ : ∀ n x, MemLp (fun y : ℝ × ℝ ↦ y.1 - x.1) (4 : ℕ) (κ n x))
    (h_lp₂ : ∀ n x, MemLp (fun y : ℝ × ℝ ↦ y.2 - x.2) (4 : ℕ) (κ n x))
    (h_drift₁ : ∀ L > 0, TendstoUniformlyOn
      (fun n (x : ℝ × ℝ) ↦ c n * ∫ y, (y.1 - x.1) ∂κ n x)
      (fun x ↦ -α₁ * x.1) atTop {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L})
    (h_drift₂ : ∀ L > 0, TendstoUniformlyOn
      (fun n (x : ℝ × ℝ) ↦ c n * ∫ y, (y.2 - x.2) ∂κ n x)
      (fun x ↦ -α₂ * x.2) atTop {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L})
    (h_sec₁ : ∀ L > 0, TendstoUniformlyOn
      (fun n (x : ℝ × ℝ) ↦ c n * ∫ y, (y.1 - x.1) ^ 2 ∂κ n x)
      (fun _ ↦ v₁) atTop {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L})
    (h_sec₂ : ∀ L > 0, TendstoUniformlyOn
      (fun n (x : ℝ × ℝ) ↦ c n * ∫ y, (y.2 - x.2) ^ 2 ∂κ n x)
      (fun _ ↦ v₂) atTop {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L})
    (h_cross : ∀ L > 0, TendstoUniformlyOn
      (fun n (x : ℝ × ℝ) ↦ c n * ∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x)
      (fun _ ↦ 0) atTop {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L})
    (h_fourth₁ : ∀ L > 0, TendstoUniformlyOn
      (fun n (x : ℝ × ℝ) ↦ c n * ∫ y, (y.1 - x.1) ^ 4 ∂κ n x)
      (fun _ ↦ 0) atTop {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L})
    (h_fourth₂ : ∀ L > 0, TendstoUniformlyOn
      (fun n (x : ℝ × ℝ) ↦ c n * ∫ y, (y.2 - x.2) ^ 4 ∂κ n x)
      (fun _ ↦ 0) atTop {x : ℝ × ℝ | |x.1| ≤ L ∧ |x.2| ≤ L}) :
    TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
      (fun n ω ↦ SkorokhodSpace.stepPath (c n) ω)
      atTop (SkorokhodSpace.ofContinuous ∘ stationaryIndependentOU2D α₁ α₂ v₁ v₂)
      (fun n ↦ markovChainLaw (μ n) (κ n)) (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
  refine tendstoInDistribution_stepPath_of_localized_cutoff
    (measurable_stationaryIndependentOU2D α₁ α₂ v₁ v₂) hc_pos fun m ↦ ?_
  let R : ℝ := (m + 1 : ℝ)
  have hR_pos : 0 < R := by positivity
  let S : Set (ℝ × ℝ) := {x : ℝ × ℝ | |x.1| ≤ R ∧ |x.2| ≤ R}
  have hS_ne : S.Nonempty := ⟨(0, 0), by simp [S, hR_pos.le]⟩
  have hS_meas : MeasurableSet S :=
    ((isClosed_Iic.preimage (continuous_abs.comp continuous_fst)).inter
      (isClosed_Iic.preimage (continuous_abs.comp continuous_snd))).measurableSet
  have hev_all : ∀ᶠ n in atTop, 1 ≤ c n ∧ ∀ x ∈ S,
      |c n * ∫ y, (y.1 - x.1) ∂κ n x - (-α₁ * x.1)| ≤ 1 / 2 ∧
      |c n * ∫ y, (y.2 - x.2) ∂κ n x - (-α₂ * x.2)| ≤ 1 / 2 ∧
      |c n * ∫ y, (y.1 - x.1) ^ 2 ∂κ n x - v₁| ≤ 1 / 2 ∧
      |c n * ∫ y, (y.2 - x.2) ^ 2 ∂κ n x - v₂| ≤ 1 / 2 ∧
      |c n * ∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x| ≤ 1 / 2 ∧
      |c n * ∫ y, (y.1 - x.1) ^ 4 ∂κ n x| ≤ 1 / 2 ∧
      |c n * ∫ y, (y.2 - x.2) ^ 4 ∂κ n x| ≤ 1 / 2 := by
    have hp : (0 : ℝ) < 1 / 2 := by norm_num
    filter_upwards [hc_top.eventually (Filter.eventually_ge_atTop 1),
      (Metric.tendstoUniformlyOn_iff.mp (h_drift₁ R hR_pos)) (1 / 2) hp,
      (Metric.tendstoUniformlyOn_iff.mp (h_drift₂ R hR_pos)) (1 / 2) hp,
      (Metric.tendstoUniformlyOn_iff.mp (h_sec₁ R hR_pos)) (1 / 2) hp,
      (Metric.tendstoUniformlyOn_iff.mp (h_sec₂ R hR_pos)) (1 / 2) hp,
      (Metric.tendstoUniformlyOn_iff.mp (h_cross R hR_pos)) (1 / 2) hp,
      (Metric.tendstoUniformlyOn_iff.mp (h_fourth₁ R hR_pos)) (1 / 2) hp,
      (Metric.tendstoUniformlyOn_iff.mp (h_fourth₂ R hR_pos)) (1 / 2) hp]
      with n hc1 hd1 hd2 hs1 hs2 hcr hf1 hf2
    have fix_dist {a b : ℝ} (h : dist a b < 1 / 2) : |b - a| ≤ 1 / 2 := by
      rw [Real.dist_eq, abs_sub_comm] at h; exact h.le
    exact ⟨hc1, fun x hx ↦ ⟨fix_dist (hd1 x hx), fix_dist (hd2 x hx), fix_dist (hs1 x hx),
      fix_dist (hs2 x hx), by simpa using fix_dist (hcr x hx),
      by simpa using fix_dist (hf1 x hx), by simpa using fix_dist (hf2 x hx)⟩⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  classical
  let η : ℕ → Kernel (ℝ × ℝ) (ℝ × ℝ) := fun n ↦
    if n < N₀ then discreteOU2DKernel α₁ α₂ v₁ v₂ (c n)
    else Kernel.piecewise hS_meas (κ n) (discreteOU2DKernel α₁ α₂ v₁ v₂ (c n))
  have hη_mk (n : ℕ) : IsMarkovKernel (η n) := by
    change IsMarkovKernel (if n < N₀ then _ else _); split_ifs <;> infer_instance
  have hη_eq : ∀ᶠ n in atTop, ∀ x ∈ S, η n x = κ n x := by
    filter_upwards [Filter.eventually_ge_atTop N₀] with n hn x hx
    simp [η, not_lt.mpr hn, Kernel.piecewise_apply, hx]
  let F_dr : ℕ → ℝ × ℝ → ℝ := fun n x ↦ if n < N₀ then 0 else
    max |c n * ∫ y, (y.1 - x.1) ∂κ n x - (-α₁ * x.1)|
      |c n * ∫ y, (y.2 - x.2) ∂κ n x - (-α₂ * x.2)|
  let F_s₁ : ℕ → ℝ × ℝ → ℝ := fun n x ↦
    if n < N₀ then 0 else |c n * ∫ y, (y.1 - x.1) ^ 2 ∂κ n x - v₁|
  let F_s₂ : ℕ → ℝ × ℝ → ℝ := fun n x ↦
    if n < N₀ then 0 else |c n * ∫ y, (y.2 - x.2) ^ 2 ∂κ n x - v₂|
  let F_cr : ℕ → ℝ × ℝ → ℝ := fun n x ↦
    if n < N₀ then 0 else |c n * ∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x|
  let F_f4 : ℕ → ℝ × ℝ → ℝ := fun n x ↦ if n < N₀ then 0 else
    max |c n * ∫ y, (y.1 - x.1) ^ 4 ∂κ n x| |c n * ∫ y, (y.2 - x.2) ^ 4 ∂κ n x|
  have tunif_abs_sub {G : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hG : TendstoUniformlyOn G g atTop S) :
      TendstoUniformlyOn (fun n x ↦ if n < N₀ then 0 else |G n x - g x|) (fun _ ↦ 0) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Filter.eventually_ge_atTop N₀,
      (Metric.tendstoUniformlyOn_iff.mp hG) ε hε] with n hn hGn x hx
    simp only [not_lt.mpr hn, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg, abs_abs]
    have hd := hGn x hx; rwa [Real.dist_eq, abs_sub_comm] at hd
  have tunif_max_sub {G₁ G₂ : ℕ → ℝ × ℝ → ℝ} {g₁ g₂ : ℝ × ℝ → ℝ}
      (h₁ : TendstoUniformlyOn G₁ g₁ atTop S) (h₂ : TendstoUniformlyOn G₂ g₂ atTop S) :
      TendstoUniformlyOn
        (fun n x ↦ if n < N₀ then 0 else max |G₁ n x - g₁ x| |G₂ n x - g₂ x|)
        (fun _ ↦ 0) atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [Filter.eventually_ge_atTop N₀, (Metric.tendstoUniformlyOn_iff.mp h₁) ε hε,
      (Metric.tendstoUniformlyOn_iff.mp h₂) ε hε] with n hn h1n h2n x hx
    simp only [not_lt.mpr hn, ↓reduceIte, Real.dist_eq, zero_sub, abs_neg]
    have a1 := h1n x hx; rw [Real.dist_eq, abs_sub_comm] at a1
    have a2 := h2n x hx; rw [Real.dist_eq, abs_sub_comm] at a2
    rw [abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]; exact max_lt a1 a2
  have ite_nn {n : ℕ} {a : ℝ} (ha : 0 ≤ a) : (0 : ℝ) ≤ if n < N₀ then 0 else a := by
    by_cases hlt : n < N₀ <;> simp [hlt, ha]
  have ite_le1 {n : ℕ} {a : ℝ} (ha : ¬ n < N₀ → a ≤ 1) :
      (if n < N₀ then (0 : ℝ) else a) ≤ 1 := by
    by_cases hlt : n < N₀
    · simp only [hlt, ↓reduceIte]; norm_num
    · simp only [hlt, ↓reduceIte]; exact ha hlt
  have hF_dr_sup := bddAbove_and_tendsto_sSup_zero_of_tendstoUniformlyOn (F := F_dr) hS_ne
    (fun _ _ ↦ ite_nn (by positivity)) (fun n x hx ↦ ite_le1 fun h ↦
      max_le (((hN₀ n (not_lt.mp h)).2 x hx).1.trans (by norm_num))
        (((hN₀ n (not_lt.mp h)).2 x hx).2.1.trans (by norm_num)))
    (tunif_max_sub (h_drift₁ R hR_pos) (h_drift₂ R hR_pos))
  have hF_s₁_sup := bddAbove_and_tendsto_sSup_zero_of_tendstoUniformlyOn (F := F_s₁) hS_ne
    (fun _ _ ↦ ite_nn (abs_nonneg _)) (fun n x hx ↦ ite_le1 fun h ↦
      ((hN₀ n (not_lt.mp h)).2 x hx).2.2.1.trans (by norm_num))
    (tunif_abs_sub (h_sec₁ R hR_pos))
  have hF_s₂_sup := bddAbove_and_tendsto_sSup_zero_of_tendstoUniformlyOn (F := F_s₂) hS_ne
    (fun _ _ ↦ ite_nn (abs_nonneg _)) (fun n x hx ↦ ite_le1 fun h ↦
      ((hN₀ n (not_lt.mp h)).2 x hx).2.2.2.1.trans (by norm_num))
    (tunif_abs_sub (h_sec₂ R hR_pos))
  have hF_cr_sup := bddAbove_and_tendsto_sSup_zero_of_tendstoUniformlyOn (F := F_cr) hS_ne
    (fun _ _ ↦ ite_nn (abs_nonneg _)) (fun n x hx ↦ ite_le1 fun h ↦
      ((hN₀ n (not_lt.mp h)).2 x hx).2.2.2.2.1.trans (by norm_num))
    (by simpa only [sub_zero] using tunif_abs_sub (h_cross R hR_pos))
  have hF_f4_sup := bddAbove_and_tendsto_sSup_zero_of_tendstoUniformlyOn (F := F_f4) hS_ne
    (fun _ _ ↦ ite_nn (by positivity)) (fun n x hx ↦ ite_le1 fun h ↦
      max_le (((hN₀ n (not_lt.mp h)).2 x hx).2.2.2.2.2.1.trans (by norm_num))
        (((hN₀ n (not_lt.mp h)).2 x hx).2.2.2.2.2.2.trans (by norm_num)))
    (by simpa only [sub_zero] using tunif_max_sub (h_fourth₁ R hR_pos) (h_fourth₂ R hR_pos))
  let M_b : ℝ := (α₁ + α₂) * R + 1
  have hMb_pos : 0 < M_b := by positivity
  have hcinv0 : Tendsto (fun n ↦ (c n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hc_top
  let ε_dr : ℕ → ℝ := fun n ↦ sSup (F_dr n '' S)
  let δ₁ : ℕ → ℝ := fun n ↦ sSup (F_s₁ n '' S) + M_b ^ 2 / c n
  let δ₂ : ℕ → ℝ := fun n ↦ sSup (F_s₂ n '' S) + M_b ^ 2 / c n
  let δ₁₂ : ℕ → ℝ := fun n ↦ sSup (F_cr n '' S) + M_b ^ 2 / c n
  let B : ℕ → ℝ := fun n ↦ 8 * sSup (F_f4 n '' S) + (8 * M_b ^ 4 + 3 * (v₁ ^ 2 + v₂ ^ 2)) / c n
  let A : ℝ := v₁ + v₂ + 2
  have hMb_lim : Tendsto (fun n ↦ M_b ^ 2 / c n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hcinv0.const_mul (M_b ^ 2)
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 8 * sSup (F_f4 n '' S)) atTop (𝓝 0) := by
      simpa using hF_f4_sup.2.2.2.const_mul 8
    have h2 : Tendsto (fun n ↦ (8 * M_b ^ 4 + 3 * (v₁ ^ 2 + v₂ ^ 2)) / c n) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hcinv0.const_mul (8 * M_b ^ 4 + 3 * (v₁ ^ 2 + v₂ ^ 2))
    simpa [B] using h1.add h2
  have ar1_bd (n : ℕ) (x : ℝ × ℝ) :
      HasStepBoundsAt (discreteOU2DKernel α₁ α₂ v₁ v₂ (c n) x)
        α₁ α₂ v₁ v₂ (c n) A (ε_dr n) (δ₁ n) (δ₂ n) (δ₁₂ n) (B n) x := by
    have hc := hc_pos n
    exact hasStepBoundsAt_discreteOU2DKernel hv₁.le hv₂.le hc
      (by change v₁ ≤ v₁ + v₂ + 2; linarith) (by change v₂ ≤ v₁ + v₂ + 2; linarith)
      (hF_dr_sup.2.1 n) (add_nonneg (hF_s₁_sup.2.1 n) (div_nonneg (sq_nonneg M_b) hc.le))
      (add_nonneg (hF_s₂_sup.2.1 n) (div_nonneg (sq_nonneg M_b) hc.le))
      (add_nonneg (hF_cr_sup.2.1 n) (div_nonneg (sq_nonneg M_b) hc.le))
      (by
        have := hF_f4_sup.2.1 n
        change 3 * (v₁ ^ 2 + v₂ ^ 2) / c n ≤
          8 * sSup (F_f4 n '' S) + (8 * M_b ^ 4 + 3 * (v₁ ^ 2 + v₂ ^ 2)) / c n
        rw [add_div]; linarith [show 0 ≤ 8 * M_b ^ 4 / c n by positivity]) x
  have hη_all (n : ℕ) (x : ℝ × ℝ) :
      HasStepBoundsAt (η n x) α₁ α₂ v₁ v₂ (c n) A (ε_dr n) (δ₁ n) (δ₂ n) (δ₁₂ n) (B n) x := by
    by_cases hlt : n < N₀
    · rw [show η n x = discreteOU2DKernel α₁ α₂ v₁ v₂ (c n) x by simp [η, hlt]]; exact ar1_bd n x
    · by_cases hx : x ∈ S
      · rw [show η n x = κ n x by simp [η, hlt, Kernel.piecewise_apply, hx]]
        have hn := not_lt.mp hlt; have hc := hc_pos n; have hc1 := (hN₀ n hn).1
        obtain ⟨hd1_half, hd2_half, hs1_half, hs2_half, _, _⟩ := (hN₀ n hn).2 x hx
        have hFdr_le := hF_dr_sup.2.2.1 n x hx; have hFs1_le := hF_s₁_sup.2.2.1 n x hx
        have hFs2_le := hF_s₂_sup.2.2.1 n x hx; have hFf4_le := hF_f4_sup.2.2.1 n x hx
        change (if n < N₀ then _ else _) ≤ _ at hFdr_le hFs1_le hFs2_le hFf4_le
        simp only [hlt, ↓reduceIte] at hFdr_le hFs1_le hFs2_le hFf4_le
        have hc1_bd := centered_coord_moment_bounds (ν := κ n x) (Δ := fun y ↦ y.1 - x.1)
          (M_b := M_b) (e_dr := ε_dr n) (e_s := sSup (F_s₁ n '' S)) (e_f4 := sSup (F_f4 n '' S))
          hc1 hα₁ hv₂ (by
            have := mul_le_mul_of_nonneg_left hx.1 hα₁.le
            change α₁ * |x.1| + 1 ≤ (α₁ + α₂) * R + 1; nlinarith)
          (h_lp₁ n x) ((le_max_left _ _).trans hFdr_le) hd1_half hFs1_le hs1_half
          ((le_abs_self _).trans ((le_max_left _ _).trans hFf4_le))
        have hc2_bd := centered_coord_moment_bounds (ν := κ n x) (Δ := fun y ↦ y.2 - x.2)
          (M_b := M_b) (e_dr := ε_dr n) (e_s := sSup (F_s₂ n '' S)) (e_f4 := sSup (F_f4 n '' S))
          hc1 hα₂ hv₁ (by
            have := mul_le_mul_of_nonneg_left hx.2 hα₂.le
            change α₂ * |x.2| + 1 ≤ (α₁ + α₂) * R + 1; nlinarith)
          (h_lp₂ n x) ((le_max_right _ _).trans hFdr_le) hd2_half hFs2_le hs2_half
          ((le_abs_self _).trans ((le_max_right _ _).trans hFf4_le))
        refine ⟨h_lp₁ n x, h_lp₂ n x, hc1_bd.1, hc2_bd.1, hc1_bd.2.2.1,
          hc2_bd.2.2.1.trans_eq (by change (v₂ + v₁ + 2) / c n = (v₁ + v₂ + 2) / c n; ring),
          hc1_bd.2.2.2.1, hc2_bd.2.2.2.1, ?_, hc1_bd.2.2.2.2, hc2_bd.2.2.2.2.trans_eq (by
            change (8 * sSup (F_f4 n '' S) + (8 * M_b ^ 4 + 3 * (v₂ ^ 2 + v₁ ^ 2)) / c n) / c n =
              (8 * sSup (F_f4 n '' S) + (8 * M_b ^ 4 + 3 * (v₁ ^ 2 + v₂ ^ 2)) / c n) / c n; ring)⟩
        set b₁ := ∫ y, (y.1 - x.1) ∂κ n x; set b₂ := ∫ y, (y.2 - x.2) ∂κ n x
        have hint1_1 := ((h_lp₁ n x).mono_exponent (by norm_num)).integrable le_rfl
        have hint2_1 := ((h_lp₂ n x).mono_exponent (by norm_num)).integrable le_rfl
        have hmul_int : Integrable (fun y ↦ (y.1 - x.1) * (y.2 - x.2)) (κ n x) :=
          ((h_lp₁ n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_mul
            ((h_lp₂ n x).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4))
        have hcr_eq : ∫ y, (y.1 - x.1 - b₁) * (y.2 - x.2 - b₂) ∂κ n x =
            (∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x) - b₁ * b₂ := by
          have hi1 : Integrable (fun y ↦ b₁ * (y.2 - x.2)) (κ n x) := hint2_1.const_mul b₁
          have hi2 : Integrable (fun y ↦ b₂ * (y.1 - x.1)) (κ n x) := hint1_1.const_mul b₂
          have hi_l : Integrable (fun y ↦ (y.1 - x.1) * (y.2 - x.2) - b₁ * (y.2 - x.2)) (κ n x) :=
            hmul_int.sub hi1
          have hi_r : Integrable (fun y ↦ b₂ * (y.1 - x.1) - b₁ * b₂) (κ n x) :=
            hi2.sub (integrable_const _)
          have hexp : (fun y : ℝ × ℝ ↦ (y.1 - x.1 - b₁) * (y.2 - x.2 - b₂)) =
              fun y ↦ ((y.1 - x.1) * (y.2 - x.2) - b₁ * (y.2 - x.2)) -
                (b₂ * (y.1 - x.1) - b₁ * b₂) := by ext y; ring
          rw [hexp, integral_sub hi_l hi_r, integral_sub hmul_int hi1,
            integral_sub hi2 (integrable_const _), integral_const_mul, integral_const_mul,
            integral_const]
          simp only [probReal_univ, one_smul]
          change _ - b₁ * b₂ - (b₂ * b₁ - b₁ * b₂) = _; ring
        rw [hcr_eq, le_div_iff₀ hc,
          show |(∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x) - b₁ * b₂| * c n =
              |c n * (∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x) - c n * (b₁ * b₂)| by
            rw [← mul_sub, abs_mul, abs_of_pos hc, mul_comm]]
        have hcr_sup : |c n * ∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x| ≤ sSup (F_cr n '' S) := by
          have h := hF_cr_sup.2.2.1 n x hx
          change (if n < N₀ then _ else _) ≤ _ at h; simpa only [hlt, ↓reduceIte] using h
        have hbb_le : |c n * (b₁ * b₂)| ≤ M_b ^ 2 / c n := by
          rw [abs_mul, abs_mul, abs_of_pos hc, le_div_iff₀ hc]
          have hmul := mul_le_mul hc1_bd.2.1 hc2_bd.2.1 (abs_nonneg _) hMb_pos.le
          linarith [show c n * (|b₁| * |b₂|) * c n = |c n * b₁| * |c n * b₂| by
            rw [abs_mul, abs_mul, abs_of_pos hc]; ring]
        have htri := abs_sub (c n * ∫ y, (y.1 - x.1) * (y.2 - x.2) ∂κ n x) (c n * (b₁ * b₂))
        change _ ≤ sSup (F_cr n '' S) + M_b ^ 2 / c n; linarith
      · rw [show η n x = discreteOU2DKernel α₁ α₂ v₁ v₂ (c n) x by
          simp [η, hlt, Kernel.piecewise_apply, hx]]; exact ar1_bd n x
  have hglob := tendstoInDistribution_stepPath_of_global_kernel_bounds
    hv₁.le hv₂.le hc_pos hc_top (by change 0 ≤ v₁ + v₂ + 2; positivity)
    (fun n ↦ hF_dr_sup.2.1 n) hF_dr_sup.2.2.2
    (by simpa using hF_s₁_sup.2.2.2.add hMb_lim) (by simpa using hF_s₂_sup.2.2.2.add hMb_lim)
    (by simpa using hF_cr_sup.2.2.2.add hMb_lim)
    (fun n ↦ by
      have := hF_f4_sup.2.1 n; have := hc_pos n
      change 0 ≤ 8 * sSup (F_f4 n '' S) + (8 * M_b ^ 4 + 3 * (v₁ ^ 2 + v₂ ^ 2)) / c n; positivity)
    hB_lim hμ
    (fun n x ↦ (hη_all n x).1) (fun n x ↦ (hη_all n x).2.1)
    (fun n x ↦ (hη_all n x).2.2.1) (fun n x ↦ (hη_all n x).2.2.2.1)
    (fun n x ↦ (hη_all n x).2.2.2.2.1) (fun n x ↦ (hη_all n x).2.2.2.2.2.1)
    (fun n x ↦ (hη_all n x).2.2.2.2.2.2.1) (fun n x ↦ (hη_all n x).2.2.2.2.2.2.2.1)
    (fun n x ↦ (hη_all n x).2.2.2.2.2.2.2.2.1) (fun n x ↦ (hη_all n x).2.2.2.2.2.2.2.2.2.1)
    (fun n x ↦ (hη_all n x).2.2.2.2.2.2.2.2.2.2)
  refine ⟨fun n ↦ markovChainLaw (μ n) (η n), fun _ ↦ inferInstance, ?_, hglob.1, hglob.2⟩
  filter_upwards [hη_eq] with n hn_eq M C hC_m hC_in
  exact markovChainLaw_eq_on_forall_le_mem (μ n) (κ n) (η n) hS_meas
    (fun x hx ↦ (hn_eq x hx).symm) M hC_m hC_in

/-- **Exact discrete Gaussian AR(1) specialization**: for any `0 < α₁, α₂` and `0 ≤ v₁, v₂`,
the exact 2D discrete Gaussian AR(1) Markov chain with kernel
`discreteOU2DKernel α₁ α₂ v₁ v₂ (c n)` and stationary Gaussian product initial law converges in
distribution in `SkorokhodSpace (ℝ × ℝ)` to
`SkorokhodSpace.ofContinuous ∘ stationaryIndependentOU2D α₁ α₂ v₁ v₂`. -/
theorem tendstoInDistribution_stepPath_discreteOU2DKernel
    {α₁ α₂ v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    {c : ℕ → ℝ} (hc_pos : ∀ n, 0 < c n) (hc_top : Tendsto c atTop atTop) :
    let μ₀ : Measure (ℝ × ℝ) :=
      (gaussianReal 0 (Real.toNNReal (v₁ / (2 * α₁)))).prod
        (gaussianReal 0 (Real.toNNReal (v₂ / (2 * α₂))))
    TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
      (fun n ω ↦ SkorokhodSpace.stepPath (c n) ω)
      atTop (SkorokhodSpace.ofContinuous ∘ stationaryIndependentOU2D α₁ α₂ v₁ v₂)
      (fun n ↦ markovChainLaw μ₀ (discreteOU2DKernel α₁ α₂ v₁ v₂ (c n)))
      (stationaryOU2DMeasure α₁ α₂ v₁ v₂) := by
  intro μ₀
  have hB_lim : Tendsto (fun n ↦ 3 * (v₁ ^ 2 + v₂ ^ 2) / c n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hc_top).const_mul (3 * (v₁ ^ 2 + v₂ ^ 2))
  have hbd (n : ℕ) (x : ℝ × ℝ) :=
    hasStepBoundsAt_discreteOU2DKernel (α₁ := α₁) (α₂ := α₂) hv₁ hv₂ (hc_pos n)
      (le_add_of_nonneg_right hv₂) (le_add_of_nonneg_left hv₁)
      le_rfl le_rfl le_rfl le_rfl le_rfl x
  exact (tendstoInDistribution_stepPath_of_global_kernel_bounds (A := v₁ + v₂)
    (ε_dr := fun _ ↦ 0) (δ₁ := fun _ ↦ 0) (δ₂ := fun _ ↦ 0) (δ₁₂ := fun _ ↦ 0)
    (B := fun n ↦ 3 * (v₁ ^ 2 + v₂ ^ 2) / c n)
    hv₁ hv₂ hc_pos hc_top (add_nonneg hv₁ hv₂)
    (fun _ ↦ le_rfl) tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (fun n ↦ by have := hc_pos n; positivity) hB_lim
    (tendstoInDistribution_const measurable_id.aemeasurable)
    (fun n x ↦ (hbd n x).1) (fun n x ↦ (hbd n x).2.1)
    (fun n x ↦ (hbd n x).2.2.1) (fun n x ↦ (hbd n x).2.2.2.1)
    (fun n x ↦ (hbd n x).2.2.2.2.1) (fun n x ↦ (hbd n x).2.2.2.2.2.1)
    (fun n x ↦ (hbd n x).2.2.2.2.2.2.1) (fun n x ↦ (hbd n x).2.2.2.2.2.2.2.1)
    (fun n x ↦ (hbd n x).2.2.2.2.2.2.2.2.1) (fun n x ↦ (hbd n x).2.2.2.2.2.2.2.2.2.1)
    (fun n x ↦ (hbd n x).2.2.2.2.2.2.2.2.2.2)).1

/-- **Non-vacuity witness** (`[Nontrivial]`): the exact discrete Gaussian AR(1) Markov chain at
unit parameters `α₁ = α₂ = v₁ = v₂ = 1` and acceleration `c n = n + 1` satisfies every hypothesis
of `tendstoInDistribution_stepPath_stationaryIndependentOU2D_of_markovChain` and converges weakly
in `SkorokhodSpace (ℝ × ℝ)` to the non-degenerate 2D stationary Ornstein–Uhlenbeck process with
strictly positive coordinate variance `1 / 2`. -/
theorem exists_nontrivial_diagonal_ou_markovChain_limit :
    ∃ (c : ℕ → ℝ) (μ : ℕ → Measure (ℝ × ℝ)) (κ : ℕ → Kernel (ℝ × ℝ) (ℝ × ℝ))
      (_ : ∀ n, IsProbabilityMeasure (μ n)) (_ : ∀ n, IsMarkovKernel (κ n)),
      (∀ n, 0 < c n) ∧ Tendsto c atTop atTop ∧
      TendstoInDistribution (Ω := fun _ : ℕ ↦ ℕ → ℝ × ℝ)
        (fun n ω ↦ SkorokhodSpace.stepPath (c n) ω)
        atTop (SkorokhodSpace.ofContinuous ∘ stationaryIndependentOU2D 1 1 1 1)
        (fun n ↦ markovChainLaw (μ n) (κ n)) (stationaryOU2DMeasure 1 1 1 1) ∧
      cov[fun ω ↦ (stationaryIndependentOU2D 1 1 1 1 ω 0).1,
        fun ω ↦ (stationaryIndependentOU2D 1 1 1 1 ω 0).1;
        stationaryOU2DMeasure 1 1 1 1] = 1 / 2 := by
  let c : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let μ₀ : Measure (ℝ × ℝ) :=
    (gaussianReal 0 (Real.toNNReal (1 / (2 * 1)))).prod
      (gaussianReal 0 (Real.toNNReal (1 / (2 * 1))))
  have hc_pos : ∀ n, 0 < c n := fun n ↦ by dsimp [c]; positivity
  have hc_top : Tendsto c atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  refine ⟨c, fun _ ↦ μ₀, fun n ↦ discreteOU2DKernel 1 1 1 1 (c n),
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, hc_pos, hc_top,
    tendstoInDistribution_stepPath_discreteOU2DKernel zero_le_one zero_le_one hc_pos hc_top, ?_⟩
  simpa using covariance_stationaryIndependentOU2D_fst (α₂ := 1) (v₂ := 1)
    zero_lt_one zero_lt_one 0 0

end LocalizationAndMainTheorem

end ProbabilityTheory
