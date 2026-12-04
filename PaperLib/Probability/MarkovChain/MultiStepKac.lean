/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.MultiStepRenewal
public import PaperLib.Probability.MarkovChain.RegenerativeKac

import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Multi-Step Nummelin Regeneration: Kac Formula, Regeneration Lengths, and Drift

Kac excursion integration, inter-regeneration time laws and independence, and Foster–Lyapunov
geometric drift exponential moments for the `m`-step Nummelin split Markov chain
(`ProbabilityTheory.multiSplitKernel`) on `(Fin m → S) × Bool` (`1 ≤ m`) over a countably
generated measurable space `(S, 𝒮)` (Nummelin 1978, 1984; Meyn–Tweedie 2009; Adamczak 2008):

1. **General-`m` Kac excursion integration formula**:
   `ProbabilityTheory.lintegral_multiSplitBlockSum_eq`,
   `ProbabilityTheory.integral_multiSplitBlockSum_eq`, and
   `ProbabilityTheory.integral_multiSplitBlockSum_eq_zero` compute the expectation of each
   interior `m`-step block sum `multiSplitBlockSum hm f` starting from `refBlockNuMeasure` as
   `m * (δ * π C)⁻¹ * ∫ f ∂π`, and `0` when `∫ f ∂π = 0`.
2. **Skeleton reduction for regeneration visits and lengths**:
   `ProbabilityTheory.splitVisit_ne_top_all_multiSplit`,
   `ProbabilityTheory.hasLaw_multiSplit_regenTime`, `ProbabilityTheory.multiSplitRegenLen`,
   `ProbabilityTheory.iIndepFun_multiSplitRegenLen`, and
   `ProbabilityTheory.sum_range_multiSplitRegenLen_eq`.
3. **Multi-step Foster–Lyapunov geometric drift**:
   `ProbabilityTheory.exists_gt_one_lintegral_pow_multiSplitRegenTime_lt_top_real` yields `r > 1`
   with a.s. finite `splitRegenTime` and finite `r ^ splitRegenTime` moments under both
   `blockLiftMeasure` and `refBlockNuMeasure`.

## Main declarations

* `ProbabilityTheory.lintegral_multiSplitBlockSum_eq`,
  `ProbabilityTheory.integral_multiSplitBlockSum_eq`,
  `ProbabilityTheory.integral_multiSplitBlockSum_eq_zero`.
* `ProbabilityTheory.splitVisit_ne_top_all_multiSplit`,
  `ProbabilityTheory.hasLaw_multiSplit_regenTime`,
  `ProbabilityTheory.multiSplitRegenLen`, `ProbabilityTheory.one_le_multiSplitRegenLen`,
  `ProbabilityTheory.measurable_multiSplitRegenLen`,
  `ProbabilityTheory.iIndepFun_multiSplitRegenLen`,
  `ProbabilityTheory.sum_range_multiSplitRegenLen_eq`,
  `ProbabilityTheory.exists_gt_one_lintegral_pow_multiSplitRegenTime_lt_top_real`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped ENNReal BigOperators

namespace ProbabilityTheory

/-! ### 1. General-`m` Kac Regenerative Block Integration Formula -/

section KacFormula

private abbrev blockHitKac (S : Type*) (m : ℕ) : (ℕ → (Fin m → S) × Bool) → WithTop ℕ :=
  hittingAfter (fun n (v : ℕ → (Fin m → S) × Bool) ↦ (v n).2) {true} 0

private lemma setLIntegral_lt_splitRegenTime_eval_succ_base
    {α : Type*} [MeasurableSpace α] (η : Measure α) [IsFiniteMeasure η]
    (K : Kernel α α) [IsMarkovKernel K] (t : ℕ) {E : Set (ℕ → α)}
    (hE : MeasurableSet[Filtration.piLE t] E) {φ : α → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ x in E, φ (x (t + 1)) ∂markovChainLaw η K =
      ∫⁻ x in E, (∫⁻ y, φ y ∂K (x t)) ∂markovChainLaw η K := by
  set P := markovChainLaw η K
  rw [Filtration.piLE_eq_comap_prefix] at hE
  obtain ⟨A, hA, rfl⟩ := hE
  let pre : (ℕ → α) → (Fin (t + 1) → α) := fun x i ↦ x i.1
  have hpre : Measurable pre := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let pref : (ℕ → α) → (Fin (t + 1) → α) × α := fun x ↦ (pre x, x (t + 1))
  have hpref : Measurable pref := hpre.prodMk (measurable_pi_apply (t + 1))
  have hL : ∫⁻ x in pre ⁻¹' A, φ (x (t + 1)) ∂P =
      ∫⁻ q in A ×ˢ univ, (φ ∘ Prod.snd) q ∂(P.map pref) := by
    have hpre_eq : pref ⁻¹' (A ×ˢ univ) = pre ⁻¹' A := by ext x; simp [pref]
    rw [← hpre_eq]
    change ∫⁻ x in pref ⁻¹' (A ×ˢ univ), (φ ∘ Prod.snd) (pref x) ∂P = _
    exact (setLIntegral_map (hA.prod .univ) (hφ.comp measurable_snd) hpref).symm
  have hR : ∫⁻ x in pre ⁻¹' A, (∫⁻ y, φ y ∂K (x t)) ∂P =
      ∫⁻ w in A, (∫⁻ y, φ y ∂K (w (Fin.last t))) ∂(P.map pre) := by
    have hKm : Measurable fun x : α ↦ ∫⁻ y, φ y ∂K x := Measurable.lintegral_kernel hφ
    change ∫⁻ x in pre ⁻¹' A, ((fun x : α ↦ ∫⁻ y, φ y ∂K x) ∘
        fun w : Fin (t + 1) → α ↦ w (Fin.last t)) (pre x) ∂P = _
    exact (setLIntegral_map hA (hKm.comp (measurable_pi_apply (Fin.last t))) hpre).symm
  rw [hL, hR, markovChainLaw_map_prefix_succ_eq_compProd,
    Measure.setLIntegral_compProd (hφ.comp measurable_snd) hA MeasurableSet.univ]
  refine setLIntegral_congr_fun hA fun w _ ↦ ?_
  rw [Kernel.comap_apply, setLIntegral_univ]; rfl

private lemma lintegral_blockCoinKernel_comp_fst {S : Type*} [MeasurableSpace S]
    {C : Set S} (hC : MeasurableSet C) {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (μ : Measure (Fin m → S)) {ψ : (Fin m → S) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ p, ψ p.1 ∂(blockCoinKernel hC hm δ ∘ₘ μ) = ∫⁻ B, ψ B ∂μ := by
  have := isMarkovKernel_blockCoinKernel hC hm hδ0 hδ1
  rw [← MeasureTheory.lintegral_map hψ measurable_fst, Measure.map_comp _ _ measurable_fst]
  have hfst : (blockCoinKernel hC hm δ).map Prod.fst = Kernel.id := by
    ext1 B; rw [Kernel.map_apply _ measurable_fst, blockCoinKernel_map_fst hC hm hδ0 hδ1,
      Kernel.id_apply]
  rw [hfst, Measure.lintegral_bind Kernel.id.aemeasurable hψ.aemeasurable]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.id_apply, lintegral_dirac' _ hψ]

private lemma lintegral_multiSplitKernel_fst {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ν : Measure S) (p : (Fin m → S) × Bool) {ψ : (Fin m → S) → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ z, ψ z.1 ∂multiSplitKernel κ hm hC δ ν p =
      ∫⁻ B, ψ B ∂multiSplitStepKernel κ hm hC δ ν p := by
  rw [multiSplitKernel_def, Kernel.comp_apply]
  exact lintegral_blockCoinKernel_comp_fst hC hm hδ0 hδ1 _ hψ

private lemma setLIntegral_lt_splitRegenTime_eval_succ_coord {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    (q : ℕ) (l : Fin (m - 1)) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ V in {V : ℕ → (Fin m → S) × Bool | (q : WithTop ℕ) < splitRegenTime V},
        g ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)
        ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν) =
      ∫⁻ V in {V : ℕ → (Fin m → S) × Bool | (q : WithTop ℕ) < splitRegenTime V},
        (∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm (V q).1)))
        ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν) := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_refBlockNuMeasure hC hm hδ0.le hδ1 ν
  set Ksplit := multiSplitKernel κ hm hC δ ν
  set Pν := markovChainLaw (refBlockNuMeasure hC hm δ ν) Ksplit
  let j : Fin m := ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩
  have hgl_m : Measurable fun B : Fin m → S ↦ g (B j) := hg.comp (measurable_pi_apply j)
  have hκl_m : Measurable fun x : S ↦ ∫⁻ y, g y ∂((κ ^ (l.1 + 1)) x) :=
    Measurable.lintegral_kernel hg
  have hpath_eq (x : S) : ∫⁻ B', g (B' j) ∂pathBlockKernel κ m x =
      ∫⁻ y, g y ∂((κ ^ (l.1 + 1)) x) := by
    rw [← MeasureTheory.lintegral_map hg (measurable_pi_apply j),
      ← Kernel.map_apply (pathBlockKernel κ m) (measurable_pi_apply j),
      pathBlockKernel_map_eval κ m j]
  have hstep_fst (p : (Fin m → S) × Bool) :
      ∫⁻ z, g (z.1 j) ∂Ksplit p = ∫⁻ B, g (B j) ∂multiSplitStepKernel κ hm hC δ ν p :=
    lintegral_multiSplitKernel_fst κ hm hC hδ0.le hδ1 ν p hgl_m
  cases q with
  | zero =>
    have h0 : {V : ℕ → (Fin m → S) × Bool | ((0 : ℕ) : WithTop ℕ) < splitRegenTime V} = univ := by
      ext V; simp only [mem_ofPred_eq, mem_univ, iff_true]
      change ((0 : ℕ) : WithTop ℕ) < blockHitKac S m V + 1
      cases blockHitKac S m V with
      | top => simp
      | coe r => exact WithTop.coe_lt_coe.mpr (Nat.succ_pos r)
    rw [h0, setLIntegral_univ, setLIntegral_univ, zero_add]
    have hL0 : ∫⁻ V : ℕ → (Fin m → S) × Bool, g ((V 1).1 j) ∂Pν =
        ∫⁻ p, (fun B ↦ g (B j)) p.1 ∂(Pν.map fun V ↦ V 1) :=
      (MeasureTheory.lintegral_map (hgl_m.comp measurable_fst) (measurable_pi_apply 1)).symm
    rw [hL0, Measure.markovChainLaw_map_eval, pow_one, Measure.lintegral_bind Ksplit.aemeasurable
      (show Measurable fun p : (Fin m → S) × Bool ↦ g (p.1 j) from
        hgl_m.comp measurable_fst).aemeasurable]
    simp_rw [hstep_fst]
    rw [refBlockNuMeasure_def, Measure.lintegral_bind (blockCoinKernel hC hm δ).aemeasurable
        (Measurable.lintegral_kernel hgl_m).aemeasurable]
    have hcomp_step (B : Fin m → S) :
        ∫⁻ p, (∫⁻ B', g (B' j) ∂multiSplitStepKernel κ hm hC δ ν p) ∂blockCoinKernel hC hm δ B =
          ∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm B)) := by
      have hcs := congrArg (fun k : Kernel (Fin m → S) (Fin m → S) ↦ k B)
        (multiSplitStepKernel_comp_blockCoinKernel κ hm hC hmin hδ0)
      have := isMarkovKernel_blockCoinKernel hC hm hδ0.le hδ1
      rw [← Measure.lintegral_bind (multiSplitStepKernel κ hm hC δ ν).aemeasurable
          hgl_m.aemeasurable, ← Kernel.comp_apply, hcs, blockStepKernel_def, Kernel.comap_apply,
        hpath_eq]
    simp_rw [hcomp_step]
    have hR0 : ∫⁻ V : ℕ → (Fin m → S) × Bool,
          (∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm (V 0).1))) ∂Pν =
        ∫⁻ p, (fun B : Fin m → S ↦ ∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm B))) p.1
          ∂(Pν.map fun V ↦ V 0) :=
      (MeasureTheory.lintegral_map
        (show Measurable fun p : (Fin m → S) × Bool ↦
            ∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm p.1)) from
          (hκl_m.comp (measurable_blockLast hm)).comp measurable_fst)
        (measurable_pi_apply 0)).symm
    rw [hR0, markovChainLaw_map_eval_zero, refBlockNuMeasure_def]
    exact (lintegral_blockCoinKernel_comp_fst hC hm hδ0.le hδ1 _
      (hκl_m.comp (measurable_blockLast hm))).symm
  | succ n =>
    set Sn : Set (ℕ → (Fin m → S) × Bool) :=
      {V | ((n + 1 : ℕ) : WithTop ℕ) < splitRegenTime V}
    have hSn_piLE : MeasurableSet[Filtration.piLE n] Sn := by
      have hEq : Sn = {V | (n : WithTop ℕ) < blockHitKac S m V} := by
        ext V; simp only [Sn, mem_ofPred_eq]
        change ((n + 1 : ℕ) : WithTop ℕ) < blockHitKac S m V + 1 ↔
          ((n : ℕ) : WithTop ℕ) < blockHitKac S m V
        cases blockHitKac S m V with
        | top => simp
        | coe r =>
          change ((n + 1 : ℕ) : WithTop ℕ) < ((r + 1 : ℕ) : WithTop ℕ) ↔
            ((n : ℕ) : WithTop ℕ) < ((r : ℕ) : WithTop ℕ)
          exact ⟨fun h ↦ WithTop.coe_lt_coe.mpr (Nat.lt_of_succ_lt_succ (WithTop.coe_lt_coe.mp h)),
            fun h ↦ WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ (WithTop.coe_lt_coe.mp h))⟩
      rw [hEq]
      exact (adapted_snd_piLE (S := Fin m → S).isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton true)).measurableSet_gt n
    have hSn_piLE1 : MeasurableSet[Filtration.piLE (n + 1)] Sn :=
      Filtration.mono _ (Nat.le_succ n) _ hSn_piLE
    have := isMarkovKernel_multiSplitStepKernel κ hm hC hmin hδ0
    have hstep_m : Measurable fun p : (Fin m → S) × Bool ↦
        ∫⁻ B', g (B' j) ∂multiSplitStepKernel κ hm hC δ ν p :=
      Measurable.lintegral_kernel hgl_m
    rw [setLIntegral_lt_splitRegenTime_eval_succ_base _ Ksplit (n + 1) hSn_piLE1
        (φ := fun p : (Fin m → S) × Bool ↦ g (p.1 j)) (hgl_m.comp measurable_fst)]
    simp_rw [hstep_fst]
    rw [setLIntegral_lt_splitRegenTime_eval_succ_base _ Ksplit n hSn_piLE hstep_m]
    have hcoll (p : (Fin m → S) × Bool) :
        ∫⁻ z, (∫⁻ B', g (B' j) ∂multiSplitStepKernel κ hm hC δ ν z) ∂Ksplit p =
          ∫⁻ z, (∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm z.1))) ∂Ksplit p := by
      have hR : ∫⁻ z, (∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm z.1))) ∂Ksplit p =
          ∫⁻ B, (∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm B)))
            ∂multiSplitStepKernel κ hm hC δ ν p :=
        lintegral_multiSplitKernel_fst κ hm hC hδ0.le hδ1 ν p
          (hκl_m.comp (measurable_blockLast hm))
      have hKsp : Ksplit p = blockCoinKernel hC hm δ ∘ₘ multiSplitStepKernel κ hm hC δ ν p := by
        change multiSplitKernel κ hm hC δ ν p = _
        rw [multiSplitKernel_def, Kernel.comp_apply]
      rw [hR, hKsp,
        Measure.lintegral_bind (blockCoinKernel hC hm δ).aemeasurable hstep_m.aemeasurable]
      have hmid (B : Fin m → S) :
          ∫⁻ z, (∫⁻ B', g (B' j) ∂multiSplitStepKernel κ hm hC δ ν z) ∂blockCoinKernel hC hm δ B =
            ∫⁻ y, g y ∂((κ ^ (l.1 + 1)) (blockLast hm B)) := by
        have hcs := congrArg (fun k : Kernel (Fin m → S) (Fin m → S) ↦ k B)
          (multiSplitStepKernel_comp_blockCoinKernel κ hm hC hmin hδ0)
        have := isMarkovKernel_blockCoinKernel hC hm hδ0.le hδ1
        rw [← Measure.lintegral_bind (multiSplitStepKernel κ hm hC δ ν).aemeasurable
            hgl_m.aemeasurable, ← Kernel.comp_apply, hcs, blockStepKernel_def, Kernel.comap_apply,
          hpath_eq]
      simp_rw [hmid]
    simp_rw [hcoll]
    exact (setLIntegral_lt_splitRegenTime_eval_succ_base _ Ksplit n hSn_piLE
      (hκl_m.comp ((measurable_blockLast hm).comp measurable_fst))).symm

/-- **General-`m` Kac excursion integration formula (`ℝ≥0∞`)**: starting from
`refBlockNuMeasure hC hm δ ν`, the pre-regeneration `multiSplitBlockSum` of a nonnegative
measurable `g : S → ℝ≥0∞` equals `(m : ℝ≥0∞) * (ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ g ∂π`. -/
theorem lintegral_multiSplitBlockSum_eq {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} {δ : ℝ} {ν : Measure S}
    (hacc : IsAccessibleSmallSetMinorized κ m C δ ν) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π)
    [IsMarkovKernel (multiSplitKernel κ hm hacc.measurableSet δ ν)]
    (hmean_lt : ∫⁻ V, ENat.toENNReal (splitRegenTime (S := Fin m → S) V)
      ∂markovChainLaw (refBlockNuMeasure hacc.measurableSet hm δ ν)
        (multiSplitKernel κ hm hacc.measurableSet δ ν) < ∞)
    {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ V, ∑ q ∈ Finset.range ((splitRegenTime (S := Fin m → S) V).untopD 0),
        (g (blockLast hm (V q).1) +
          ∑ l : Fin (m - 1), g ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩))
        ∂markovChainLaw (refBlockNuMeasure hacc.measurableSet hm δ ν)
          (multiSplitKernel κ hm hacc.measurableSet δ ν) =
      (m : ℝ≥0∞) * ((ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ x, g x ∂π) := by
  have hC := hacc.measurableSet
  have hmin := hacc.smallSetDoeblin
  have hδ0 := hacc.delta_pos
  have hδ1 := hacc.delta_le_one
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_refBlockNuMeasure hC hm hδ0.le hδ1 ν
  have := isMarkovKernel_nummelinSplitKernel (κ ^ m) hC hmin hδ1
  set Ksplit := multiSplitKernel κ hm hC δ ν
  set Pν := markovChainLaw (refBlockNuMeasure hC hm δ ν) Ksplit
  set K₁ := nummelinSplitKernel (κ ^ m) hC δ ν hmin
  set Pν₁ := markovChainLaw (nummelinLiftMeasure ν hC δ) K₁
  let proj : (ℕ → (Fin m → S) × Bool) → (ℕ → S × Bool) := fun V q ↦ blockProj hm (V q)
  have hproj_m : Measurable proj :=
    measurable_pi_iff.mpr fun q ↦ (measurable_blockProj hm).comp (measurable_pi_apply q)
  have hPν_proj : Pν.map proj = Pν₁ :=
    markovChainLaw_multiSplitKernel_refBlockNu_map_blockProj κ hm hC hδ0 hmin
  have hsplit_proj (V : ℕ → (Fin m → S) × Bool) :
      splitRegenTime (S := Fin m → S) V = splitRegenTime (S := S) (proj V) :=
    splitRegenTime_eq_of_snd_eq fun _ ↦ rfl
  have hmean₁_lt : ∫⁻ ω, ENat.toENNReal (splitRegenTime ω) ∂Pν₁ < ∞ := by
    have hm1 : Measurable fun ω : ℕ → S × Bool ↦ ENat.toENNReal (splitRegenTime ω) :=
      (measurable_of_countable (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        measurable_splitRegenTime
    rwa [← hPν_proj, MeasureTheory.lintegral_map hm1 hproj_m,
      show (fun V ↦ ENat.toENNReal (splitRegenTime (proj V))) =
        fun V ↦ ENat.toENNReal (splitRegenTime V) from funext fun V ↦ by rw [hsplit_proj V]]
  have hfin : ∀ᵐ V ∂Pν, splitRegenTime (S := Fin m → S) V ≠ ⊤ := by
    have hm1 : Measurable fun V : ℕ → (Fin m → S) × Bool ↦ ENat.toENNReal (splitRegenTime V) :=
      (measurable_of_countable (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        measurable_splitRegenTime
    exact (ae_lt_top hm1 hmean_lt.ne).mono fun V hV htop ↦ hV.ne (by rw [htop]; rfl)
  have hacc_pow := isAccessibleSmallSetMinorized_pow hacc
  have hπ_pow : (κ ^ m).Invariant π := hπ.pow_comp m
  have hm_lt_set (q : ℕ) :
      MeasurableSet {V : ℕ → (Fin m → S) × Bool |
        (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V} :=
    measurableSet_Ioi.preimage measurable_splitRegenTime
  have hexcur (h : S → ℝ≥0∞) (hh : Measurable h) :
      ∑' q : ℕ, ∫⁻ V in {V : ℕ → (Fin m → S) × Bool |
          (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}, h (blockLast hm (V q).1) ∂Pν =
        (ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ x, h x ∂π := by
    have hind (q : ℕ) :
        ∫⁻ V in {V : ℕ → (Fin m → S) × Bool |
            (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}, h (blockLast hm (V q).1) ∂Pν =
          ∫⁻ ω, {ω : ℕ → S × Bool | (q : WithTop ℕ) < splitRegenTime ω}.indicator
            (fun ω ↦ h (ω q).1) ω ∂Pν₁ := by
      have hm_lt : MeasurableSet {ω : ℕ → S × Bool | (q : WithTop ℕ) < splitRegenTime ω} :=
        measurableSet_Ioi.preimage measurable_splitRegenTime
      have hind_m : Measurable fun ω : ℕ → S × Bool ↦
          {ω | (q : WithTop ℕ) < splitRegenTime ω}.indicator (fun ω ↦ h (ω q).1) ω :=
        (hh.comp (measurable_fst.comp (measurable_pi_apply q))).indicator hm_lt
      rw [← lintegral_indicator (hm_lt_set q), ← hPν_proj,
        MeasureTheory.lintegral_map hind_m hproj_m]
      refine lintegral_congr fun V ↦ ?_
      have hmem :
          V ∈ {V : ℕ → (Fin m → S) × Bool | (q : WithTop ℕ) < splitRegenTime V} ↔
            proj V ∈ {ω : ℕ → S × Bool | (q : WithTop ℕ) < splitRegenTime ω} := by
        simp [hsplit_proj V]
      by_cases hV : V ∈ {V : ℕ → (Fin m → S) × Bool | (q : WithTop ℕ) < splitRegenTime V}
      · rw [indicator_of_mem hV, indicator_of_mem (hmem.mp hV)]; rfl
      · rw [indicator_of_notMem hV, indicator_of_notMem (mt hmem.mpr hV)]
    simp_rw [hind]
    have hm_ind (q : ℕ) : Measurable fun ω : ℕ → S × Bool ↦
        {ω | (q : WithTop ℕ) < splitRegenTime ω}.indicator (fun ω ↦ h (ω q).1) ω :=
      (hh.comp (measurable_fst.comp (measurable_pi_apply q))).indicator
        (measurableSet_Ioi.preimage measurable_splitRegenTime)
    rw [← lintegral_tsum fun q ↦ (hm_ind q).aemeasurable]
    exact lintegral_nummelinExcursion_eq_inv_mul (κ ^ m) hacc_pow hπ_pow hmin hmean₁_lt hh
  have hae_tsum :
      (fun V : ℕ → (Fin m → S) × Bool ↦
          ∑ q ∈ Finset.range ((splitRegenTime (S := Fin m → S) V).untopD 0),
            (g (blockLast hm (V q).1) +
              ∑ l : Fin (m - 1), g ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩))) =ᵐ[Pν]
        fun V ↦ (∑' q : ℕ, {V : ℕ → (Fin m → S) × Bool |
              (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}.indicator
            (fun V ↦ g (blockLast hm (V q).1)) V) +
          ∑ l : Fin (m - 1), ∑' q : ℕ, {V : ℕ → (Fin m → S) × Bool |
              (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}.indicator
            (fun V ↦ g ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)) V := by
    filter_upwards [hfin] with V hV
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hV
    have hu : (splitRegenTime (S := Fin m → S) V).untopD 0 = r := by rw [← hr]; rfl
    have hts (φ : ℕ → ℝ≥0∞) :
        ∑' q : ℕ, {V : ℕ → (Fin m → S) × Bool |
              (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}.indicator (fun _ ↦ φ q) V =
          ∑ q ∈ Finset.range r, φ q := by
      rw [tsum_eq_sum (s := Finset.range r) fun q hq ↦ by
        exact indicator_of_notMem (by
          simp only [mem_ofPred_eq, ← hr, not_lt]
          exact WithTop.coe_le_coe.mpr (Nat.le_of_not_lt (Finset.mem_range.not.mp hq))) _]
      exact Finset.sum_congr rfl fun q hq ↦ indicator_of_mem (by
        simp only [mem_ofPred_eq, ← hr]; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hq)) _
    rw [hu, Finset.sum_add_distrib, Finset.sum_comm]
    refine congrArg₂ (· + ·) (hts _).symm (Finset.sum_congr rfl fun l _ ↦ (hts _).symm)
  have hm_head (q : ℕ) : Measurable fun V : ℕ → (Fin m → S) × Bool ↦
      {V : ℕ → (Fin m → S) × Bool |
          (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}.indicator
        (fun V ↦ g (blockLast hm (V q).1)) V :=
    (hg.comp ((measurable_blockLast hm).comp
      (measurable_fst.comp (measurable_pi_apply q)))).indicator (hm_lt_set q)
  have hm_coord (l : Fin (m - 1)) (q : ℕ) : Measurable fun V : ℕ → (Fin m → S) × Bool ↦
      {V : ℕ → (Fin m → S) × Bool |
          (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}.indicator
        (fun V ↦ g ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩)) V :=
    (hg.comp ((measurable_pi_apply _).comp
      (measurable_fst.comp (measurable_pi_apply (q + 1))))).indicator (hm_lt_set q)
  rw [lintegral_congr_ae hae_tsum,
    lintegral_add_left (Measurable.tsum hm_head),
    lintegral_tsum fun q ↦ (hm_head q).aemeasurable,
    lintegral_finsetSum Finset.univ fun l _ ↦ Measurable.tsum (hm_coord l)]
  simp_rw [lintegral_tsum fun q ↦ (hm_coord _ q).aemeasurable, lintegral_indicator (hm_lt_set _)]
  have hhead_val :
      ∑' q : ℕ, ∫⁻ V in {V : ℕ → (Fin m → S) × Bool |
          (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V}, g (blockLast hm (V q).1) ∂Pν =
        (ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ x, g x ∂π := hexcur g hg
  have hcoord_val (l : Fin (m - 1)) :
      ∑' q : ℕ, ∫⁻ V in {V : ℕ → (Fin m → S) × Bool |
            (q : WithTop ℕ) < splitRegenTime (S := Fin m → S) V},
          g ((V (q + 1)).1 ⟨l.1, Nat.lt_of_lt_pred l.isLt⟩) ∂Pν =
        (ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ x, g x ∂π := by
    let hl : S → ℝ≥0∞ := fun x ↦ ∫⁻ y, g y ∂((κ ^ (l.1 + 1)) x)
    have hlm : Measurable hl := Measurable.lintegral_kernel hg
    have hq_eq (q : ℕ) :=
      setLIntegral_lt_splitRegenTime_eval_succ_coord κ hm hC hδ0 hδ1 hmin q l hg
    rw [tsum_congr fun q ↦ hq_eq q, hexcur hl hlm]
    congr 1
    rw [← Measure.lintegral_bind (κ ^ (l.1 + 1)).aemeasurable hg.aemeasurable,
      hπ.pow_comp (l.1 + 1)]
  simp_rw [hhead_val, hcoord_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  set A := (ENNReal.ofReal δ * π C)⁻¹ * ∫⁻ x, g x ∂π
  calc A + ((m - 1 : ℕ) : ℝ≥0∞) * A = (1 + ((m - 1 : ℕ) : ℝ≥0∞)) * A := by ring
    _ = ((1 + (m - 1) : ℕ) : ℝ≥0∞) * A := by push_cast; rfl
    _ = (m : ℝ≥0∞) * A := by rw [Nat.add_sub_of_le hm]

/-- **General-`m` Kac excursion integration formula (`ℝ`)**:
for any bounded measurable `f : S → ℝ`, `multiSplitBlockSum hm f` is integrable under `Pν` with
`∫ multiSplitBlockSum hm f ∂Pν = m * (δ * π.real C)⁻¹ * ∫ f ∂π`. -/
theorem integral_multiSplitBlockSum_eq {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} {δ : ℝ} {ν : Measure S}
    (hacc : IsAccessibleSmallSetMinorized κ m C δ ν) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π)
    [IsMarkovKernel (multiSplitKernel κ hm hacc.measurableSet δ ν)]
    (hmean_lt : ∫⁻ V, ENat.toENNReal (splitRegenTime (S := Fin m → S) V)
      ∂markovChainLaw (refBlockNuMeasure hacc.measurableSet hm δ ν)
        (multiSplitKernel κ hm hacc.measurableSet δ ν) < ∞)
    {f : S → ℝ} {a : ℝ} (hf : Measurable f) (ha : 0 ≤ a) (hbdd : ∀ x, |f x| ≤ a) :
    Integrable (multiSplitBlockSum hm f)
        (markovChainLaw (refBlockNuMeasure hacc.measurableSet hm δ ν)
          (multiSplitKernel κ hm hacc.measurableSet δ ν)) ∧
      ∫ V, multiSplitBlockSum hm f V
          ∂markovChainLaw (refBlockNuMeasure hacc.measurableSet hm δ ν)
            (multiSplitKernel κ hm hacc.measurableSet δ ν) =
        (m : ℝ) * (δ * π.real C)⁻¹ * ∫ x, f x ∂π := by
  have hC := hacc.measurableSet
  have hmin := hacc.smallSetDoeblin
  have hδ0 := hacc.delta_pos
  have hδ1 := hacc.delta_le_one
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_refBlockNuMeasure hC hm hδ0.le hδ1 ν
  set Ksplit := multiSplitKernel κ hm hC δ ν
  set Pν := markovChainLaw (refBlockNuMeasure hC hm δ ν) Ksplit
  have hfin : ∀ᵐ V ∂Pν, splitRegenTime (S := Fin m → S) V ≠ ⊤ := by
    have hm1 : Measurable fun V : ℕ → (Fin m → S) × Bool ↦ ENat.toENNReal (splitRegenTime V) :=
      (measurable_of_countable (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
        measurable_splitRegenTime
    exact (ae_lt_top hm1 hmean_lt.ne).mono fun V hV htop ↦ hV.ne (by rw [htop]; rfl)
  let fp : S → ℝ := fun x ↦ max (f x) 0
  let fm : S → ℝ := fun x ↦ max (-f x) 0
  have hfp_m : Measurable fp := hf.max measurable_const
  have hfm_m : Measurable fm := hf.neg.max measurable_const
  have hfp_nn (x : S) : 0 ≤ fp x := le_max_right _ _
  have hfm_nn (x : S) : 0 ≤ fm x := le_max_right _ _
  have hf_sub (x : S) : f x = fp x - fm x := by
    dsimp only [fp, fm]
    rcases le_total (f x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hfp_bdd (x : S) : fp x ≤ a := max_le ((le_abs_self _).trans (hbdd x)) ha
  have hfm_bdd (x : S) : fm x ≤ a := max_le ((neg_le_abs _).trans (hbdd x)) ha
  have hfp_int_π : Integrable fp π :=
    Integrable.of_bound hfp_m.aestronglyMeasurable a
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hfp_nn x)]; exact hfp_bdd x)
  have hfm_int_π : Integrable fm π :=
    Integrable.of_bound hfm_m.aestronglyMeasurable a
      (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hfm_nn x)]; exact hfm_bdd x)
  have hkac_g : ∀ g : S → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ a) →
      Integrable (multiSplitBlockSum hm g) Pν ∧
        ∫ V, multiSplitBlockSum hm g V ∂Pν = (m : ℝ) * (δ * π.real C)⁻¹ * ∫ x, g x ∂π := by
    intro g hg hgnn hgbdd
    have hnn_blk : ∀ V, 0 ≤ multiSplitBlockSum hm g V := fun V ↦
      Finset.sum_nonneg fun q _ ↦ add_nonneg (hgnn _) (Finset.sum_nonneg fun _ _ ↦ hgnn _)
    have hfin_lint : ∫⁻ V, ENNReal.ofReal (multiSplitBlockSum hm g V) ∂Pν < ∞ := by
      have hm_enat : Measurable fun V : ℕ → (Fin m → S) × Bool ↦
          ENat.toENNReal (splitRegenTime V) :=
        (measurable_of_countable (f := fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
          measurable_splitRegenTime
      have hle : ∫⁻ V, ENNReal.ofReal (multiSplitBlockSum hm g V) ∂Pν ≤
          ENNReal.ofReal ((m : ℝ) * a) * ∫⁻ V, ENat.toENNReal (splitRegenTime V) ∂Pν := by
        rw [← lintegral_const_mul (ENNReal.ofReal ((m : ℝ) * a)) hm_enat]
        refine lintegral_mono_ae (hfin.mono fun V hV ↦ ?_)
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hV
        have hu : WithTop.untopD (0 : ℕ) (splitRegenTime V) = r := by rw [← hr]; rfl
        have hto : ENat.toENNReal (splitRegenTime V) = (r : ℝ≥0∞) := by
          rw [← hr]; exact ENat.toENNReal_coe r
        have hbdd' := abs_multiSplitBlockSum_le hm (fun x ↦ by
          rw [abs_of_nonneg (hgnn x)]; exact hgbdd x) V
        rw [abs_of_nonneg (hnn_blk V), hu] at hbdd'
        rw [hto]
        exact (ENNReal.ofReal_le_ofReal hbdd').trans_eq
          (by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) * a), ENNReal.ofReal_natCast])
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmean_lt)
    have hint_g : Integrable (multiSplitBlockSum hm g) Pν := by
      refine ⟨(measurable_multiSplitBlockSum hm hg).aestronglyMeasurable, ?_⟩
      change ∫⁻ V, ‖multiSplitBlockSum hm g V‖ₑ ∂Pν < ∞
      simpa only [Real.eNorm_eq_ofReal (hnn_blk _)] using hfin_lint
    refine ⟨hint_g, ?_⟩
    have hofReal_blk : ENNReal.ofReal (∫ V, multiSplitBlockSum hm g V ∂Pν) =
        (m : ℝ≥0∞) * ((ENNReal.ofReal δ * π C)⁻¹ * ENNReal.ofReal (∫ x, g x ∂π)) := by
      have hgπ : Integrable g π := Integrable.of_bound hg.aestronglyMeasurable a
        (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hgnn x)]; exact hgbdd x)
      rw [ofReal_integral_eq_lintegral_ofReal hint_g (ae_of_all _ hnn_blk),
        ofReal_integral_eq_lintegral_ofReal hgπ (ae_of_all _ hgnn),
        ← lintegral_multiSplitBlockSum_eq κ hm hacc hπ hmean_lt hg.ennreal_ofReal]
      refine lintegral_congr fun V ↦ ?_
      rw [multiSplitBlockSum_def, ENNReal.ofReal_sum_of_nonneg fun q _ ↦
        add_nonneg (hgnn _) (Finset.sum_nonneg fun _ _ ↦ hgnn _)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [ENNReal.ofReal_add (hgnn _) (Finset.sum_nonneg fun _ _ ↦ hgnn _),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hgnn _]
    have hRHS_eq : ENNReal.ofReal ((m : ℝ) * (δ * π.real C)⁻¹ * ∫ x, g x ∂π) =
        (m : ℝ≥0∞) * ((ENNReal.ofReal δ * π C)⁻¹ * ENNReal.ofReal (∫ x, g x ∂π)) := by
      have hπC_ne : π C ≠ ⊤ := measure_ne_top π C
      have hπC_pos : 0 < π.real C := by
        rw [Measure.real, ENNReal.toReal_pos_iff]
        exact ⟨hacc.measure_smallSet_pos hπ, lt_top_iff_ne_top.mpr hπC_ne⟩
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (mul_pos hδ0 hπC_pos),
        ENNReal.ofReal_mul hδ0.le, Measure.real, ENNReal.ofReal_toReal hπC_ne, mul_assoc]
    have hRHS_nn : 0 ≤ (m : ℝ) * (δ * π.real C)⁻¹ * ∫ x, g x ∂π := by
      have h1 : 0 ≤ (δ * π.real C)⁻¹ := inv_nonneg.mpr (mul_nonneg hδ0.le measureReal_nonneg)
      have h2 : 0 ≤ ∫ x, g x ∂π := integral_nonneg hgnn
      positivity
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn_blk) hRHS_nn).mp
      (hofReal_blk.trans hRHS_eq.symm)
  obtain ⟨hfp_int, hfp_eq⟩ := hkac_g fp hfp_m hfp_nn hfp_bdd
  obtain ⟨hfm_int, hfm_eq⟩ := hkac_g fm hfm_m hfm_nn hfm_bdd
  have hsplit_eq : multiSplitBlockSum hm f =
      fun V ↦ multiSplitBlockSum hm fp V - multiSplitBlockSum hm fm V := by
    funext V
    simp only [multiSplitBlockSum_def, hf_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; ring
  refine ⟨hsplit_eq ▸ hfp_int.sub hfm_int, ?_⟩
  rw [hsplit_eq, integral_sub hfp_int hfm_int, hfp_eq, hfm_eq,
    show f = fun x ↦ fp x - fm x from funext hf_sub, integral_sub hfp_int_π hfm_int_π]
  ring

/-- **General-`m` Kac centering identity**:
when `∫ f ∂π = 0`, `∫ multiSplitBlockSum hm f ∂Pν = 0`. -/
theorem integral_multiSplitBlockSum_eq_zero {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} {δ : ℝ} {ν : Measure S}
    (hacc : IsAccessibleSmallSetMinorized κ m C δ ν) {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π)
    [IsMarkovKernel (multiSplitKernel κ hm hacc.measurableSet δ ν)]
    (hmean_lt : ∫⁻ V, ENat.toENNReal (splitRegenTime (S := Fin m → S) V)
      ∂markovChainLaw (refBlockNuMeasure hacc.measurableSet hm δ ν)
        (multiSplitKernel κ hm hacc.measurableSet δ ν) < ∞)
    {f : S → ℝ} {a : ℝ} (hf : Measurable f) (ha : 0 ≤ a) (hbdd : ∀ x, |f x| ≤ a)
    (hzero : ∫ x, f x ∂π = 0) :
    ∫ V, multiSplitBlockSum hm f V
        ∂markovChainLaw (refBlockNuMeasure hacc.measurableSet hm δ ν)
          (multiSplitKernel κ hm hacc.measurableSet δ ν) = 0 := by
  have h := (integral_multiSplitBlockSum_eq κ hm hacc hπ hmean_lt hf ha hbdd).2
  rw [h, hzero, mul_zero]

end KacFormula

/-! ### 2. Skeleton Reduction, Regeneration Times, and Foster–Lyapunov Drift -/

section SkeletonRenewalAndDrift

private lemma splitVisit_succ_eq_postRegen' {α : Type*} (w : ℕ → α × Bool) {a : ℕ}
    (ha : splitVisit 0 w = (a : WithTop ℕ)) (j : ℕ) :
    splitVisit (j + 1) w =
      splitVisit j (nummelinPostRegen 0 w) + ((a + 1 : ℕ) : WithTop ℕ) := by
  induction j with
  | zero =>
    have ha0 : successiveVisit (fun i (v : ℕ → α × Bool) ↦ (v i).2) true 0 w =
        (a : WithTop ℕ) := by rwa [splitVisit_def] at ha
    rw [nummelinPostRegen_eq_shift_of_eq ha, splitVisit_def,
      successiveVisit_succ_eq_hittingAfter ha0, splitVisit_def, successiveVisit_zero]
    simpa only [zero_add] using hittingAfter_snd_true_add w 0 (a + 1)
  | succ j ihj =>
    by_cases hfin' : splitVisit j (nummelinPostRegen 0 w) = ⊤
    · have h1 : splitVisit (j + 1) w = ⊤ := by rw [ihj, hfin']; rfl
      have h2 : splitVisit (j + 1) (nummelinPostRegen 0 w) = ⊤ :=
        top_le_iff.mp (hfin' ▸ successiveVisit_monotone _ true _ (Nat.le_succ j))
      have h3 : splitVisit (j + 2) w = ⊤ :=
        top_le_iff.mp (h1 ▸ successiveVisit_monotone _ true _ (Nat.le_succ (j + 1)))
      rw [h2, h3]; rfl
    · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hfin'
      have hv1 : successiveVisit (fun i (v : ℕ → α × Bool) ↦ (v i).2) true (j + 1) w =
          ((v + (a + 1) : ℕ) : WithTop ℕ) := by rw [← splitVisit_def, ihj, ← hv]; rfl
      have hv2 : successiveVisit (fun i (v : ℕ → α × Bool) ↦ (v i).2) true j
          ((shift (α × Bool))^[a + 1] w) = (v : WithTop ℕ) := by
        rw [← splitVisit_def, ← nummelinPostRegen_eq_shift_of_eq ha, ← hv]; rfl
      rw [nummelinPostRegen_eq_shift_of_eq ha, splitVisit_def,
        successiveVisit_succ_eq_hittingAfter hv1, splitVisit_def,
        successiveVisit_succ_eq_hittingAfter hv2]
      simpa only [show v + 1 + (a + 1) = v + (a + 1) + 1 by omega] using
        hittingAfter_snd_true_add w (v + 1) (a + 1)

private lemma splitVisit_succ_ne_top_of_tailStrip_map_eq {S : Type*} [MeasurableSpace S]
    {m : ℕ} (hm : 0 < m) {P Pν : Measure (ℕ → (Fin m → S) × Bool)}
    (hstrip : P.map (multiSplitTailStrip hm ∘ nummelinPostRegen 0) =
      Pν.map (multiSplitTailStrip hm))
    (h0 : ∀ᵐ V ∂P, splitVisit (S := Fin m → S) 0 V ≠ ⊤) {k : ℕ}
    (ih : ∀ᵐ V ∂Pν, splitVisit (S := Fin m → S) k V ≠ ⊤) :
    ∀ᵐ V ∂P, splitVisit (S := Fin m → S) (k + 1) V ≠ ⊤ := by
  have hnull_k : P {V | splitVisit (S := Fin m → S) k (nummelinPostRegen 0 V) = ⊤} = 0 := by
    have hm_lift : Measurable (multiSplitTailLift (S := S) m) := measurable_multiSplitTailLift m
    have hm_ev : MeasurableSet (splitVisit (S := Fin m → S) k ⁻¹' {⊤}) :=
      (measurableSet_singleton ⊤).preimage (measurable_splitVisit k)
    have hstep1 := congrArg (fun μ : Measure ((S × Bool) × (ℕ → (Fin m → S) × Bool)) ↦
        μ (multiSplitTailLift m ⁻¹' (splitVisit (S := Fin m → S) k ⁻¹' {⊤}))) hstrip
    rw [Measure.map_apply
          ((measurable_multiSplitTailStrip hm).comp (measurable_nummelinPostRegen 0))
          (hm_ev.preimage hm_lift),
      Measure.map_apply (measurable_multiSplitTailStrip hm) (hm_ev.preimage hm_lift)] at hstep1
    have hpre1 : ((multiSplitTailStrip hm ∘ nummelinPostRegen 0) ⁻¹'
          (multiSplitTailLift m ⁻¹' (splitVisit (S := Fin m → S) k ⁻¹' {⊤}))) =
        {V | splitVisit (S := Fin m → S) k (nummelinPostRegen 0 V) = ⊤} := by
      ext V
      simp only [mem_preimage, Function.comp_apply, mem_singleton_iff, mem_ofPred_eq,
        splitVisit_comp_tailLift_strip]
    have hpre2 : (multiSplitTailStrip hm ⁻¹'
          (multiSplitTailLift m ⁻¹' (splitVisit (S := Fin m → S) k ⁻¹' {⊤}))) =
        {W | splitVisit (S := Fin m → S) k W = ⊤} := by
      ext W
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, splitVisit_comp_tailLift_strip]
    rw [hpre1, hpre2] at hstep1
    exact hstep1.trans (by simpa only [not_not] using ae_iff.mp ih)
  have hpost : ∀ᵐ V ∂P, splitVisit (S := Fin m → S) k (nummelinPostRegen 0 V) ≠ ⊤ :=
    ae_iff.mpr (by simpa only [not_not] using hnull_k)
  filter_upwards [h0, hpost] with V hV0 hVk
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hV0
  obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hVk
  rw [splitVisit_succ_eq_postRegen' V hr.symm k, ← hu, Nat.cast_withTop, ← WithTop.coe_add]
  exact WithTop.coe_ne_top

private lemma markovChainLaw_multiSplitKernel_map_tailStrip_postRegen_zero {S : Type*}
    [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S)
    [IsMarkovKernel κ] {m : ℕ} (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {ν : Measure S}
    (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀]
    (hfin₀ : ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) 0 V ≠ ⊤) :
    (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)).map
        (multiSplitTailStrip hm ∘ nummelinPostRegen 0) =
      (markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν)).map
        (multiSplitTailStrip hm) := by
  have hP0 : (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν))
      {V | splitVisit (S := Fin m → S) 0 V ≠ ⊤} = 1 :=
    (prob_compl_eq_zero_iff ((measurableSet_singleton ⊤).compl.preimage
      (measurable_splitVisit 0))).mp (ae_iff.mp hfin₀)
  have h := markovChainLaw_multiSplitKernel_restrict_map_tailStrip_postRegen
    κ hm hC hδ0 hδ1 hmin μ₀ 0 (A := univ) MeasurableSet.univ
  rwa [univ_inter, Measure.restrict_eq_self_of_ae_mem hfin₀, hP0, one_smul] at h

private lemma splitVisit_ne_top_all_refBlockNu {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    (hfin_ν : ∀ᵐ V ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν),
      splitRegenTime (S := Fin m → S) V ≠ ⊤) :
    ∀ k, ∀ᵐ V ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤ := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_refBlockNuMeasure hC hm hδ0.le hδ1 ν
  have h0 : ∀ᵐ V ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) 0 V ≠ ⊤ :=
    hfin_ν.mono fun V hV htop ↦ hV (by rw [splitRegenTime_eq_splitVisit_zero_add_one, htop]; rfl)
  have hstrip := markovChainLaw_multiSplitKernel_map_tailStrip_postRegen_zero
    κ hm hC hδ0 hδ1 hmin (refBlockNuMeasure hC hm δ ν) h0
  intro k; induction k with
  | zero => exact h0
  | succ k ih => exact splitVisit_succ_ne_top_of_tailStrip_map_eq hm hstrip h0 ih

/-- Almost-sure finiteness of all successive atom visits `splitVisit k` for the multi-step split
chain started from `μ₀` when `splitRegenTime ≠ ⊤` a.s. under both `μ₀` and `refBlockNuMeasure`. -/
theorem splitVisit_ne_top_all_multiSplit {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    (hfin_ν : ∀ᵐ V ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν),
      splitRegenTime (S := Fin m → S) V ≠ ⊤)
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀]
    (hfin₀ : ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitRegenTime (S := Fin m → S) V ≠ ⊤) :
    ∀ k, ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤ := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_refBlockNuMeasure hC hm hδ0.le hδ1 ν
  have hν_all := splitVisit_ne_top_all_refBlockNu κ hm hC hδ0 hδ1 hmin hfin_ν
  have h0 : ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) 0 V ≠ ⊤ :=
    hfin₀.mono fun V hV htop ↦ hV (by rw [splitRegenTime_eq_splitVisit_zero_add_one, htop]; rfl)
  have hstrip := markovChainLaw_multiSplitKernel_map_tailStrip_postRegen_zero
    κ hm hC hδ0 hδ1 hmin μ₀ h0
  intro k
  cases k with
  | zero => exact h0
  | succ k => exact splitVisit_succ_ne_top_of_tailStrip_map_eq hm hstrip h0 (hν_all k)

private lemma proj_splitVisit_eq {S : Type*} {m : ℕ} (hm : 0 < m)
    (k : ℕ) (V : ℕ → (Fin m → S) × Bool) :
    splitVisit (S := S) k (fun q ↦ blockProj hm (V q)) = splitVisit (S := Fin m → S) k V :=
  splitVisit_eq_of_snd_eq k fun _ ↦ rfl

private lemma proj_splitRegenTime_eq {S : Type*} {m : ℕ} (hm : 0 < m)
    (V : ℕ → (Fin m → S) × Bool) :
    splitRegenTime (S := S) (fun q ↦ blockProj hm (V q)) = splitRegenTime (S := Fin m → S) V :=
  splitRegenTime_eq_of_snd_eq fun _ ↦ rfl

private lemma proj_nummelinPostRegen_eq {S : Type*} {m : ℕ} (hm : 0 < m) (k : ℕ)
    (V : ℕ → (Fin m → S) × Bool) :
    (fun q ↦ blockProj hm (nummelinPostRegen k V q)) =
      nummelinPostRegen k (fun q ↦ blockProj hm (V q)) := by
  have heq : regenEpoch 1 k (fun q ↦ blockProj hm (V q)) = regenEpoch 1 k V := by
    rw [regenEpoch_one_eq_splitVisit_add_one, regenEpoch_one_eq_splitVisit_add_one,
      proj_splitVisit_eq hm k V]
  change (fun q ↦ blockProj hm (((shift ((Fin m → S) × Bool))^[
      (regenEpoch (S := Fin m → S) 1 k V).untopA] V) q)) =
    (shift (S × Bool))^[(regenEpoch (S := S) 1 k (fun q ↦ blockProj hm (V q))).untopA]
      (fun q ↦ blockProj hm (V q))
  rw [heq]; funext q; simp [shift_iterate_apply]

/-- **Common law of post-initial inter-regeneration times** on the multi-step split chain. -/
theorem hasLaw_multiSplit_regenTime {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀] {k : ℕ}
    (hfin : ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤) :
    HasLaw (nummelinRegenBlock (splitRegenTime (S := Fin m → S)) k)
      ((markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν)).map
        splitRegenTime)
      (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)) := by
  have := hmin.isProbabilityMeasure
  have := isProbabilityMeasure_refBlockNuMeasure hC hm hδ0.le hδ1 ν
  have := isMarkovKernel_nummelinSplitKernel (κ ^ m) hC hmin hδ1
  set Ksplit := multiSplitKernel κ hm hC δ ν
  set Pμ := markovChainLaw μ₀ Ksplit
  set Pν := markovChainLaw (refBlockNuMeasure hC hm δ ν) Ksplit
  set K₁ := nummelinSplitKernel (κ ^ m) hC δ ν hmin
  let proj : (ℕ → (Fin m → S) × Bool) → (ℕ → S × Bool) := fun V q ↦ blockProj hm (V q)
  have hproj_m : Measurable proj :=
    measurable_pi_iff.mpr fun q ↦ (measurable_blockProj hm).comp (measurable_pi_apply q)
  have hPμ_proj : Pμ.map proj = markovChainLaw (μ₀.map (blockProj hm)) K₁ :=
    Measure.markovChainLaw_map_comp μ₀ Ksplit K₁ (measurable_blockProj hm)
      fun p ↦ multiSplitKernel_map_blockProj κ hm hC hmin hδ0 p
  have hPν_proj : Pν.map proj = markovChainLaw (nummelinLiftMeasure ν hC δ) K₁ :=
    markovChainLaw_multiSplitKernel_refBlockNu_map_blockProj κ hm hC hδ0 hmin
  have hfin₁ : ∀ᵐ ω ∂markovChainLaw (μ₀.map (blockProj hm)) K₁, splitVisit k ω ≠ ⊤ := by
    have hm_ne : MeasurableSet {ω : ℕ → S × Bool | splitVisit k ω ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage (measurable_splitVisit k)
    rw [← hPμ_proj, ae_map_iff hproj_m.aemeasurable hm_ne]
    exact hfin.mono fun V hV ↦ by simpa [proj, proj_splitVisit_eq hm k V] using hV
  have hlaw₁ := hasLaw_nummelinRegenTime (κ ^ m) hC hmin (μ₀.map (blockProj hm)) hfin₁
  refine ⟨(measurable_splitRegenTime.comp (measurable_nummelinPostRegen k)).aemeasurable, ?_⟩
  have hcompL : nummelinRegenBlock (splitRegenTime (S := Fin m → S)) k =
      nummelinRegenBlock (splitRegenTime (S := S)) k ∘ proj := by
    funext V
    dsimp only [Function.comp_apply, proj]
    rw [nummelinRegenBlock_def, nummelinRegenBlock_def,
      ← proj_splitRegenTime_eq hm (nummelinPostRegen k V), proj_nummelinPostRegen_eq hm k V]
  have hcompR : (splitRegenTime (S := Fin m → S)) = splitRegenTime (S := S) ∘ proj :=
    funext fun V ↦ (proj_splitRegenTime_eq hm V).symm
  have hmeas_rb : Measurable (nummelinRegenBlock (splitRegenTime (S := S)) k) :=
    measurable_splitRegenTime.comp (measurable_nummelinPostRegen k)
  rw [hcompL, hcompR, ← Measure.map_map hmeas_rb hproj_m,
    ← Measure.map_map measurable_splitRegenTime hproj_m, hPμ_proj, hPν_proj, hlaw₁.map_eq]

/-- Canonical positive `ℕ`-valued inter-regeneration time sequence on the multi-step split chain:
`T_0 = (splitRegenTime V).untopD 1` and
`T_{k+1} = (splitRegenTime (nummelinPostRegen k V)).untopD 1`. -/
@[expose] def multiSplitRegenLen {S : Type*} (m : ℕ) : ℕ → (ℕ → (Fin m → S) × Bool) → ℕ
  | 0, V => (splitRegenTime V).untopD 1
  | k + 1, V => (nummelinRegenBlock (splitRegenTime (S := Fin m → S)) k V).untopD 1

/-- Definitional characterization of `multiSplitRegenLen` at index `0`. -/
@[simp, grind =] theorem multiSplitRegenLen_zero {S : Type*} (m : ℕ) (V : ℕ → (Fin m → S) × Bool) :
    multiSplitRegenLen m 0 V = (splitRegenTime V).untopD 1 := rfl

/-- Definitional characterization of `multiSplitRegenLen` at index `k + 1`. -/
@[simp, grind =] theorem multiSplitRegenLen_succ {S : Type*} (m k : ℕ)
    (V : ℕ → (Fin m → S) × Bool) :
    multiSplitRegenLen m (k + 1) V =
      (nummelinRegenBlock (splitRegenTime (S := Fin m → S)) k V).untopD 1 := rfl

/-- Every inter-regeneration length `multiSplitRegenLen m j V` is at least `1`. -/
theorem one_le_multiSplitRegenLen {S : Type*} (m j : ℕ) (V : ℕ → (Fin m → S) × Bool) :
    1 ≤ multiSplitRegenLen m j V := by
  have h1 : ∀ W : ℕ → (Fin m → S) × Bool, 1 ≤ (splitRegenTime W).untopD 1 := fun W ↦ by
    rw [splitRegenTime_def]
    cases hittingAfter (fun k (u : ℕ → (Fin m → S) × Bool) ↦ (u k).2) {true} 0 W with
    | top => simp
    | coe r =>
      have hu : WithTop.untopD 1 ((r : ℕ∞) + 1) = r + 1 := rfl
      exact hu ▸ Nat.le_add_left 1 r
  cases j with
  | zero => exact h1 V
  | succ k => exact h1 (nummelinPostRegen k V)

/-- Measurability of `multiSplitRegenLen m j`. -/
@[fun_prop] theorem measurable_multiSplitRegenLen {S : Type*} [MeasurableSpace S] (m j : ℕ) :
    Measurable (multiSplitRegenLen (S := S) m j) := by
  have hm1 : Measurable fun W : ℕ → (Fin m → S) × Bool ↦ (splitRegenTime W).untopD 1 :=
    (measurable_of_countable (f := fun x : WithTop ℕ ↦ x.untopD 1)).comp measurable_splitRegenTime
  cases j with
  | zero => exact hm1
  | succ k => exact hm1.comp (measurable_nummelinPostRegen k)

private def splitRegenLenOne {S : Type*} : ℕ → (ℕ → S × Bool) → ℕ
  | 0, ω => (splitRegenTime ω).untopD 1
  | k + 1, ω => (nummelinRegenBlock (splitRegenTime (S := S)) k ω).untopD 1

private lemma iIndepFun_splitRegenLenOne {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) {C : Set S} {δ : ℝ} {ν : Measure S} (hC : MeasurableSet C)
    (hmin : IsSmallSetDoeblinMinorized κ C δ ν) [IsMarkovKernel (nummelinSplitKernel κ hC δ ν hmin)]
    (μ₀ : Measure (S × Bool)) [IsProbabilityMeasure μ₀]
    (hfin_all : ∀ k, ∀ᵐ ω ∂markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin),
      splitVisit k ω ≠ ⊤) :
    iIndepFun (splitRegenLenOne (S := S))
      (markovChainLaw μ₀ (nummelinSplitKernel κ hC δ ν hmin)) := by
  set Ksplit := nummelinSplitKernel κ hC δ ν hmin
  set Pξ := markovChainLaw μ₀ Ksplit
  set Pν := markovChainLaw (nummelinLiftMeasure ν hC δ) Ksplit
  let T := splitRegenLenOne (S := S)
  have hTm : ∀ j, Measurable (T j) := fun j ↦ by
    have hm1 : Measurable fun w : ℕ → S × Bool ↦ (splitRegenTime w).untopD 1 :=
      (measurable_of_countable (f := fun x : WithTop ℕ ↦ x.untopD 1)).comp
        measurable_splitRegenTime
    cases j with
    | zero => exact hm1
    | succ k => exact hm1.comp (measurable_nummelinPostRegen k)
  have htail_ind : iIndepFun (fun k : ℕ ↦ T (k + 1)) Pξ :=
    (iIndepFun_nummelinRegenTime κ hC hmin μ₀ hfin_all).comp
      (fun _ t ↦ t.untopD 1) fun _ ↦ measurable_of_countable _
  have hT0_stop : ∀ {B : Set ℕ}, MeasurableSet B →
      MeasurableSet[(isStoppingTime_splitVisit (S := S) 0).measurableSpace] (T 0 ⁻¹' B) := by
    intro B _
    have hH := isStoppingTime_splitVisit (S := S) 0
    have hT0_eq : T 0 = fun ω ↦ (splitVisit 0 ω + 1).untopD 1 := by
      funext ω; simp [T, splitRegenLenOne, splitRegenTime_eq_splitVisit_zero_add_one]
    rw [hT0_eq]
    exact ((measurable_of_countable (f := fun x : WithTop ℕ ↦ (x + 1).untopD 1)).comp
      hH.measurable) (Set.to_countable B).measurableSet
  have hshift_T : ∀ᵐ ω ∂Pξ, ∀ k : ℕ, T (k + 1) ω = T k (nummelinPostRegen 0 ω) := by
    refine (ae_all_iff.mpr hfin_all).mono fun ω hω k ↦ ?_
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hω 0)
      have hsv_eq := splitVisit_succ_eq_postRegen' ω hr.symm k
      have hfin' : splitVisit k (nummelinPostRegen 0 ω) ≠ ⊤ := fun htop ↦ by
        rw [htop] at hsv_eq; exact hω (k + 1) (hsv_eq.trans rfl)
      obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hfin'
      have hkm : splitVisit (k + 1) ω = ((v + (r + 1) : ℕ) : WithTop ℕ) := by
        rw [hsv_eq, ← hv, Nat.cast_withTop, ← WithTop.coe_add, Nat.cast_withTop]
      change (splitRegenTime (nummelinPostRegen (k + 1) ω)).untopD 1 =
        (splitRegenTime (nummelinPostRegen k (nummelinPostRegen 0 ω))).untopD 1
      rw [nummelinPostRegen_eq_shift_of_eq hkm, nummelinPostRegen_eq_shift_of_eq hv.symm,
        nummelinPostRegen_eq_shift_of_eq hr.symm]
      congr 2; funext j; simp only [shift_iterate_apply]; congr 1; omega
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A hA
  by_cases h0 : (0 : ℕ) ∈ s
  · set s' := (s.erase 0).image (· - 1)
    have hs_eq : s = insert 0 (s'.image (· + 1)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, s']
      rcases j with _ | j
      · simp [h0]
      · constructor
        · intro hj; right; exact ⟨j, ⟨j + 1, ⟨Nat.succ_ne_zero j, hj⟩, by omega⟩, rfl⟩
        · rintro (h | ⟨k, ⟨i, ⟨hi0, his⟩, rfl⟩, hk⟩)
          · omega
          · have : i = j + 1 := by omega
            rwa [← this]
    have h0_not : (0 : ℕ) ∉ s'.image (· + 1) := by simp
    set Etail : Set (ℕ → S × Bool) := ⋂ k ∈ s', T k ⁻¹' A (k + 1)
    have hEtail_m : MeasurableSet Etail :=
      Finset.measurableSet_biInter s' fun k _ ↦ (Set.to_countable _).measurableSet.preimage (hTm k)
    have hdrop1 : Pξ (⋂ i ∈ s, T i ⁻¹' A i) =
        Pξ (nummelinPostRegen 0 ⁻¹' Etail ∩ (T 0 ⁻¹' A 0 ∩ {ω | splitVisit 0 ω ≠ ⊤})) := by
      refine measure_congr ?_
      filter_upwards [hshift_T, hfin_all 0] with ω hsh h0fin
      simp only [mem_iInter, mem_inter_iff, mem_preimage, mem_ofPred_eq, Etail]
      constructor
      · intro h
        refine ⟨fun k hk ↦ ?_, h 0 h0, h0fin⟩
        rw [← hsh k]
        exact h (k + 1) (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hk))
      · rintro ⟨htail, h0A, _⟩ i hi
        rw [hs_eq, Finset.mem_insert, Finset.mem_image] at hi
        rcases hi with rfl | ⟨k, hk, rfl⟩
        · exact h0A
        · rw [hsh k]; exact htail k hk
    have hsm := congrArg (fun m : Measure (ℕ → S × Bool) ↦ m Etail)
      (markovChainLaw_nummelinSplitKernel_restrict_map_postRegen κ hC hmin μ₀ 0
        (hT0_stop (hA 0 h0)))
    rw [Measure.map_apply (measurable_nummelinPostRegen 0) hEtail_m,
      Measure.restrict_apply (hEtail_m.preimage (measurable_nummelinPostRegen 0)),
      _root_.smul_apply, smul_eq_mul] at hsm
    have hdropA : Pξ (T 0 ⁻¹' A 0 ∩ {ω | splitVisit 0 ω ≠ ⊤}) = Pξ (T 0 ⁻¹' A 0) :=
      measure_congr ((hfin_all 0).mono fun _ h ↦ ⟨And.left, fun h1 ↦ ⟨h1, h⟩⟩)
    have hP0_univ : Pξ {ω | splitVisit 0 ω ≠ ⊤} = 1 :=
      (prob_compl_eq_zero_iff ((measurableSet_singleton ⊤).compl.preimage
        (measurable_splitVisit 0))).mp (ae_iff.mp (hfin_all 0))
    have hlaw0 : Pξ.map (nummelinPostRegen 0) = Pν := by
      have h := markovChainLaw_nummelinSplitKernel_restrict_map_postRegen κ hC hmin μ₀ 0
        (A := univ) MeasurableSet.univ
      rwa [univ_inter, Measure.restrict_eq_self_of_ae_mem (hfin_all 0), hP0_univ, one_smul] at h
    have hPν_tail : Pν Etail = Pξ (⋂ k ∈ s', T (k + 1) ⁻¹' A (k + 1)) := by
      rw [← hlaw0, Measure.map_apply (measurable_nummelinPostRegen 0) hEtail_m]
      refine measure_congr (hshift_T.mono fun ω hsh ↦ ?_)
      simp only [mem_preimage, mem_iInter, Etail]
      exact forall₂_congr fun k _ ↦ by rw [hsh k]
    rw [hdrop1, hsm, hdropA, hPν_tail,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp htail_ind) s'
        (fun k _ ↦ (Set.to_countable _).measurableSet),
      hs_eq, Finset.prod_insert h0_not, Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  · set s' := s.image (· - 1)
    have hs_eq : s = s'.image (· + 1) := by
      ext j; simp only [Finset.mem_image, s']
      rcases j with _ | j
      · simp [h0]
      · constructor
        · intro hj; exact ⟨j, ⟨j + 1, hj, by omega⟩, rfl⟩
        · rintro ⟨k, ⟨i, his, rfl⟩, hk⟩
          have hi0 : i ≠ 0 := fun e ↦ h0 (e ▸ his)
          have : i = j + 1 := by omega
          rwa [← this]
    rw [hs_eq]
    have hinter : (⋂ i ∈ s'.image (· + 1), T i ⁻¹' A i) =
        ⋂ k ∈ s', T (k + 1) ⁻¹' A (k + 1) := by ext ω; simp
    rw [hinter, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp htail_ind) s'
      (fun k _ ↦ (Set.to_countable _).measurableSet),
      Finset.prod_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]

/-- **Mutual independence of all inter-regeneration lengths `multiSplitRegenLen`**, proved by
projecting along `blockProj hm` to the `m = 1` skeleton split chain of `κ ^ m`. -/
theorem iIndepFun_multiSplitRegenLen {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    (μ₀ : Measure ((Fin m → S) × Bool)) [IsProbabilityMeasure μ₀]
    (hfin_all : ∀ k, ∀ᵐ V ∂markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν),
      splitVisit (S := Fin m → S) k V ≠ ⊤) :
    iIndepFun (multiSplitRegenLen (S := S) m)
      (markovChainLaw μ₀ (multiSplitKernel κ hm hC δ ν)) := by
  have := hmin.isProbabilityMeasure
  have := isMarkovKernel_nummelinSplitKernel (κ ^ m) hC hmin hδ1
  set Ksplit := multiSplitKernel κ hm hC δ ν
  set Pμ := markovChainLaw μ₀ Ksplit
  set K₁ := nummelinSplitKernel (κ ^ m) hC δ ν hmin
  let proj : (ℕ → (Fin m → S) × Bool) → (ℕ → S × Bool) := fun V q ↦ blockProj hm (V q)
  have hproj_m : Measurable proj :=
    measurable_pi_iff.mpr fun q ↦ (measurable_blockProj hm).comp (measurable_pi_apply q)
  have hPμ_proj : Pμ.map proj = markovChainLaw (μ₀.map (blockProj hm)) K₁ :=
    Measure.markovChainLaw_map_comp μ₀ Ksplit K₁ (measurable_blockProj hm)
      fun p ↦ multiSplitKernel_map_blockProj κ hm hC hmin hδ0 p
  have hfin₁ : ∀ k, ∀ᵐ ω ∂markovChainLaw (μ₀.map (blockProj hm)) K₁, splitVisit k ω ≠ ⊤ :=
    fun k ↦ by
      have hm_ne : MeasurableSet {ω : ℕ → S × Bool | splitVisit k ω ≠ ⊤} :=
        (measurableSet_singleton ⊤).compl.preimage (measurable_splitVisit k)
      rw [← hPμ_proj, ae_map_iff hproj_m.aemeasurable hm_ne]
      exact (hfin_all k).mono fun V hV ↦ by simpa [proj, proj_splitVisit_eq hm k V] using hV
  have hInd₁ := iIndepFun_splitRegenLenOne (κ ^ m) hC hmin (μ₀.map (blockProj hm)) hfin₁
  have hfac : ∀ j V, multiSplitRegenLen (S := S) m j V = splitRegenLenOne j (proj V) := fun j V ↦ by
    cases j with
    | zero => exact congrArg (·.untopD 1) (proj_splitRegenTime_eq hm V).symm
    | succ k =>
      dsimp only [multiSplitRegenLen, splitRegenLenOne, proj]
      rw [nummelinRegenBlock_def, nummelinRegenBlock_def,
        ← proj_splitRegenTime_eq hm (nummelinPostRegen k V), proj_nummelinPostRegen_eq hm k V]
  have hT₁m : ∀ j, Measurable (splitRegenLenOne (S := S) j) := fun j ↦ by
    have hm1 : Measurable fun w : ℕ → S × Bool ↦ (splitRegenTime w).untopD 1 :=
      (measurable_of_countable (f := fun x : WithTop ℕ ↦ x.untopD 1)).comp
        measurable_splitRegenTime
    cases j with
    | zero => exact hm1
    | succ k => exact hm1.comp (measurable_nummelinPostRegen k)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro s A hA
  have hpre : (⋂ i ∈ s, multiSplitRegenLen (S := S) m i ⁻¹' A i) =
      proj ⁻¹' (⋂ i ∈ s, splitRegenLenOne i ⁻¹' A i) := by
    ext V; simp [hfac]
  rw [hpre, ← Measure.map_apply hproj_m
      (Finset.measurableSet_biInter s fun i _ ↦
        (Set.to_countable _).measurableSet.preimage (hT₁m i)),
    hPμ_proj, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hInd₁) s hA]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← hPμ_proj, Measure.map_apply hproj_m ((Set.to_countable _).measurableSet.preimage (hT₁m i))]
  congr 1; ext V; simp [hfac]

/-- Partial-sum identification for `multiSplitRegenLen`:
`∑ i ∈ range (j + 1), multiSplitRegenLen m i V = (splitVisit j V).untopD 0 + 1`
whenever all successive visits `splitVisit k V` are finite. -/
theorem sum_range_multiSplitRegenLen_eq {S : Type*} (m : ℕ) {V : ℕ → (Fin m → S) × Bool}
    (hV : ∀ k, splitVisit (S := Fin m → S) k V ≠ ⊤) (j : ℕ) :
    ∑ i ∈ Finset.range (j + 1), multiSplitRegenLen m i V =
      (splitVisit (S := Fin m → S) j V).untopD 0 + 1 := by
  induction j with
  | zero =>
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (hV 0)
    rw [Finset.sum_range_one, multiSplitRegenLen_zero, splitRegenTime_eq_splitVisit_zero_add_one,
      ← hr, ← WithTop.coe_one, ← WithTop.coe_add, WithTop.untopD_coe, WithTop.untopD_coe]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    obtain ⟨r₀, hr₀⟩ := WithTop.ne_top_iff_exists.mp (hV j)
    obtain ⟨r₁, hr₁⟩ := WithTop.ne_top_iff_exists.mp (hV (j + 1))
    have hlt : r₀ < r₁ := WithTop.coe_lt_coe.mp
      (by rw [hr₀, hr₁, splitVisit_def, splitVisit_def]; exact successiveVisit_lt_succ (hV j))
    have hTsucc : multiSplitRegenLen m (j + 1) V = r₁ - r₀ := by
      change (splitRegenTime (nummelinPostRegen j V)).untopD 1 = r₁ - r₀
      have hsum := splitRegenTime_nummelinPostRegen_add_eq hr₀.symm
      rw [← hr₁] at hsum
      have hne : splitRegenTime (nummelinPostRegen j V) ≠ ⊤ := fun ht' ↦ by
        rw [ht', WithTop.top_add] at hsum; exact WithTop.coe_ne_top hsum.symm
      obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
      simp only [← hs, Nat.cast_withTop, ← WithTop.coe_add] at hsum
      have hs_eq : s + r₀ = r₁ := WithTop.coe_eq_coe.mp hsum
      rw [← hs, WithTop.untopD_coe]; omega
    rw [hTsucc, ← hr₀, ← hr₁, WithTop.untopD_coe, WithTop.untopD_coe]
    omega

/-- **Multi-step Foster–Lyapunov geometric drift implies exponential regeneration moments**:
if `V : S → ℝ` (`1 ≤ V x`) satisfies geometric drift for the skeleton kernel `κ ^ m` with
`IsSmallSetDoeblinMinorized (κ ^ m) C δ ν` (`0 < δ ≤ 1`), and `V` is integrable under both
`(κ ^ (m - 1)) ∘ₘ ξ` and `ν`, then there exists `r > 1` such that `splitRegenTime` is a.s.
finite and `(ENNReal.ofReal r) ^ splitRegenTime` is integrable under both `blockLiftMeasure` and
`refBlockNuMeasure`. -/
theorem exists_gt_one_lintegral_pow_multiSplitRegenTime_lt_top_real {S : Type*} [MeasurableSpace S]
    [MeasurableSpace.CountablyGenerated S] (κ : Kernel S S) [IsMarkovKernel κ] {m : ℕ}
    (hm : 0 < m) {C : Set S} (hC : MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {ν : Measure S} (hmin : IsSmallSetDoeblinMinorized (κ ^ m) C δ ν)
    [IsMarkovKernel (multiSplitKernel κ hm hC δ ν)]
    {V : S → ℝ} (hVm : Measurable V) (hV1 : ∀ x, 1 ≤ V x) {lam b : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hb0 : 0 ≤ b)
    (hV_int_κm : ∀ x, Integrable V ((κ ^ m) x))
    (hout : ∀ x, x ∉ C → ∫ y, V y ∂(κ ^ m) x ≤ lam * V x)
    (hin : ∀ x, x ∈ C → ∫ y, V y ∂(κ ^ m) x ≤ b)
    (ξ : Measure S) [IsFiniteMeasure ξ]
    (hVξm : Integrable V ((κ ^ (m - 1) : Kernel S S) ∘ₘ ξ)) (hVν : Integrable V ν) :
    ∃ r : ℝ, 1 < r ∧
      (∀ᵐ W ∂markovChainLaw (blockLiftMeasure κ hC hm δ ξ) (multiSplitKernel κ hm hC δ ν),
        splitRegenTime (S := Fin m → S) W ≠ ⊤) ∧
      ∫⁻ W, (ENNReal.ofReal r) ^ ((splitRegenTime (S := Fin m → S) W).untopD 0)
        ∂markovChainLaw (blockLiftMeasure κ hC hm δ ξ) (multiSplitKernel κ hm hC δ ν) < ∞ ∧
      (∀ᵐ W ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν),
        splitRegenTime (S := Fin m → S) W ≠ ⊤) ∧
      ∫⁻ W, (ENNReal.ofReal r) ^ ((splitRegenTime (S := Fin m → S) W).untopD 0)
        ∂markovChainLaw (refBlockNuMeasure hC hm δ ν) (multiSplitKernel κ hm hC δ ν) < ∞ := by
  have := hmin.isProbabilityMeasure
  have := isMarkovKernel_nummelinSplitKernel (κ ^ m) hC hmin hδ1
  have : IsFiniteMeasure ((κ ^ (m - 1) : Kernel S S) ∘ₘ ξ) := inferInstance
  obtain ⟨r, hr, hfin₁ξ, hint₁ξ, hfin₁ν, hint₁ν⟩ :=
    exists_gt_one_lintegral_pow_splitRegenTime_lt_top_real (κ ^ m) hC hδ0 hδ1 hmin
      hVm hV1 hlam0 hlam1 hb0 hV_int_κm hout hin ((κ ^ (m - 1) : Kernel S S) ∘ₘ ξ) hVξm hVν
  let proj : (ℕ → (Fin m → S) × Bool) → (ℕ → S × Bool) := fun W q ↦ blockProj hm (W q)
  have hproj_m : Measurable proj :=
    measurable_pi_iff.mpr fun q ↦ (measurable_blockProj hm).comp (measurable_pi_apply q)
  have hPξ_proj := markovChainLaw_multiSplitKernel_map_blockProj κ hm hC hδ0 hmin ξ
  have hPν_proj := markovChainLaw_multiSplitKernel_refBlockNu_map_blockProj κ hm hC hδ0 hmin
  have hpow_m : Measurable fun ω : ℕ → S × Bool ↦
      (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0) :=
    Measurable.pow measurable_const
      ((measurable_of_countable (f := fun t : WithTop ℕ ↦ t.untopD 0)).comp
        measurable_splitRegenTime)
  have hfin_pull {P : Measure (ℕ → (Fin m → S) × Bool)}
      {P₁ : Measure (ℕ → S × Bool)} (hmap : P.map proj = P₁)
      (hfin₁ : ∀ᵐ ω ∂P₁, splitRegenTime ω ≠ ⊤) :
      ∀ᵐ W ∂P, splitRegenTime (S := Fin m → S) W ≠ ⊤ := by
    have hm_ne : MeasurableSet {ω : ℕ → S × Bool | splitRegenTime ω ≠ ⊤} :=
      (measurableSet_singleton ⊤).compl.preimage measurable_splitRegenTime
    have h₁ : ∀ᵐ W ∂P, splitRegenTime (S := S) (proj W) ≠ ⊤ :=
      (ae_map_iff hproj_m.aemeasurable hm_ne).mp (hmap.symm ▸ hfin₁)
    exact h₁.mono fun W hW ↦ by simpa [proj, proj_splitRegenTime_eq hm W] using hW
  have hint_pull {P : Measure (ℕ → (Fin m → S) × Bool)}
      {P₁ : Measure (ℕ → S × Bool)} (hmap : P.map proj = P₁)
      (hint₁ : ∫⁻ ω, (ENNReal.ofReal r) ^ ((splitRegenTime ω).untopD 0) ∂P₁ < ∞) :
      ∫⁻ W, (ENNReal.ofReal r) ^ ((splitRegenTime (S := Fin m → S) W).untopD 0) ∂P < ∞ := by
    have heq : (fun W ↦ (ENNReal.ofReal r) ^ ((splitRegenTime (S := Fin m → S) W).untopD 0)) =
        fun W ↦ (ENNReal.ofReal r) ^ ((splitRegenTime (S := S) (proj W)).untopD 0) :=
      funext fun W ↦ by rw [proj_splitRegenTime_eq hm W]
    rwa [heq, ← MeasureTheory.lintegral_map hpow_m hproj_m, hmap]
  exact ⟨r, hr, hfin_pull hPξ_proj hfin₁ξ, hint_pull hPξ_proj hint₁ξ,
    hfin_pull hPν_proj hfin₁ν, hint_pull hPν_proj hint₁ν⟩

end SkeletonRenewalAndDrift

end ProbabilityTheory
