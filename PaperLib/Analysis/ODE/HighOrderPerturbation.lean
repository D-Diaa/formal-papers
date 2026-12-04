/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.HighOrderComparison
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Perturbed Existence, Uniqueness, and Weak Comparison for High-Order Scalar ODEs

Picard–Lindelöf uniqueness, uniform constant-forcing perturbation existence, weak comparison on
`[t₀, a]`, and sharpness witnesses for `n`-th order scalar ODEs
$x^{(n)}(t) = F(t, x(t), x'(t), \dots, x^{(n-1)}(t))$ ($n \ge 1$):

1. **Uniqueness and perturbed existence**: `ODE.eqOn_of_isHighOrderODESolOn` and
   `ODE.exists_perturbed_highOrderODESolOn`.
2. **Weak `n`-th order comparison**: `ODE.highOrder_le_comparison_integral` and
   `ODE.highOrder_le_comparison` (`f ≤ g` on `[t₀, a] × D₀`).
3. **Positive and sharpness witnesses**: `ODE.exists_highOrder_comparison_witness`,
   `ODE.exists_highOrder_comparison_endpoint_eq`, and
   `ODE.exists_highOrder_comparison_nonmonotone_counterexample`.

## Main declarations

* `ODE.eqOn_of_isHighOrderODESolOn`, `ODE.exists_perturbed_highOrderODESolOn`,
  `ODE.highOrder_le_comparison_integral`, `ODE.highOrder_le_comparison`.
* `ODE.exists_highOrder_comparison_witness`, `ODE.exists_highOrder_comparison_endpoint_eq`,
  `ODE.exists_highOrder_comparison_nonmonotone_counterexample`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

section PerturbedAndWeak

private lemma companionField_apply_lt {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ}
    {z : Fin n → ℝ} {i : Fin n} (hi : i.1 + 1 < n) :
    companionField n F t z i = z ⟨i.1 + 1, hi⟩ := by
  rw [companionField_apply]; split_ifs; rfl

private lemma lipschitzOnWith_companionField {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ}
    {S : Set (Fin n → ℝ)} {K : ℝ≥0} (hK : LipschitzOnWith K (F t) S) :
    LipschitzOnWith (max 1 K) (companionField n F t) S := by
  refine LipschitzOnWith.of_dist_le_mul fun z hz w hw ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  by_cases hi : i.1 + 1 < n
  · rw [Pi.sub_apply, companionField_apply_lt hi, companionField_apply_lt hi]
    calc ‖z ⟨i.1 + 1, hi⟩ - w ⟨i.1 + 1, hi⟩‖
      _ ≤ ‖z - w‖ := norm_le_pi_norm (z - w) ⟨i.1 + 1, hi⟩
      _ ≤ (max (1 : ℝ≥0) K : ℝ) * ‖z - w‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast le_max_left (1 : ℝ≥0) K)
  · rw [Pi.sub_apply, companionField_apply, companionField_apply,
      dite_eq_right_iff.mpr fun h ↦ (hi h).elim, dite_eq_right_iff.mpr fun h ↦ (hi h).elim]
    calc ‖F t z - F t w‖
      _ ≤ (K : ℝ) * ‖z - w‖ := by simpa only [dist_eq_norm] using hK.dist_le_mul z hz w hw
      _ ≤ (max (1 : ℝ≥0) K : ℝ) * ‖z - w‖ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (1 : ℝ≥0) K) (norm_nonneg _)

private lemma continuousOn_companionField {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ} {I : Set ℝ}
    {S : Set (Fin n → ℝ)} (hF : ContinuousOn (uncurry F) (I ×ˢ S)) :
    ContinuousOn (uncurry (companionField n F)) (I ×ˢ S) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  by_cases hi : i.1 + 1 < n
  · have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦ uncurry (companionField n F) p i)
        (fun p : ℝ × (Fin n → ℝ) ↦ p.2 ⟨i.1 + 1, hi⟩) (I ×ˢ S) := fun p _ ↦
      companionField_apply_lt hi
    exact (((continuous_apply (⟨i.1 + 1, hi⟩ : Fin n)).comp continuous_snd).continuousOn).congr
      heq
  · have heq : EqOn (fun p : ℝ × (Fin n → ℝ) ↦ uncurry (companionField n F) p i)
        (uncurry F) (I ×ˢ S) := fun p _ ↦ by
      dsimp only [uncurry]; rw [companionField_apply]
      exact dite_eq_right_iff.mpr fun h ↦ (hi h).elim
    exact hF.congr heq

private lemma min_mul_le_of_div_add_one {ε₀ C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η) :
    min ε₀ (η / (C + 1)) * C ≤ η := by
  calc min ε₀ (η / (C + 1)) * C
    _ ≤ (η / (C + 1)) * C := mul_le_mul_of_nonneg_right (min_le_right _ _) hC
    _ ≤ (η / (C + 1)) * (C + 1) := by gcongr; linarith
    _ = η := by field_simp

/-- **Uniqueness of `n`-th order ODE solutions on `[t₀, a]`.**
Under local-in-`z` Lipschitz continuity of `F` on `D₀` (locally uniform in `t ∈ [t₀, a]`), any
two `ODE.IsHighOrderODESolOn` solutions with identical initial jet `y₀` whose trajectories remain in
`D₀` coincide on `[t₀, a]`. -/
theorem eqOn_of_isHighOrderODESolOn {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {D₀ : Set (Fin n → ℝ)} {y₀ : Fin n → ℝ} {x₁ x₂ : ℝ → ℝ}
    (hn : 0 < n) (hta : t₀ < a)
    (hx₁ : IsHighOrderODESolOn n F t₀ a y₀ x₁) (hx₂ : IsHighOrderODESolOn n F t₀ a y₀ x₂)
    (hx₁_mem : ∀ t ∈ Icc t₀ a, companionVec n x₁ (Icc t₀ a) t ∈ D₀)
    (hx₂_mem : ∀ t ∈ Icc t₀ a, companionVec n x₂ (Icc t₀ a) t ∈ D₀)
    (hF_lip : ∀ t₀' ∈ Icc t₀ a, ∀ z₀ ∈ D₀, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Icc t₀ a ∩ Metric.ball t₀' δ, LipschitzOnWith K (F t) (Metric.ball z₀ r)) :
    EqOn x₁ x₂ (Icc t₀ a) := by
  let z₁ := companionVec n x₁ (Icc t₀ a)
  let z₂ := companionVec n x₂ (Icc t₀ a)
  have hz₁_cont :=
    continuousOn_companionVec hta (hx₁.contDiffOn.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)))
  have hz₂_cont :=
    continuousOn_companionVec hta (hx₂.contDiffOn.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)))
  have hz₁_d := isHighOrderODESolOn_companionVec_derivWithin hta hx₁
  have hz₂_d := isHighOrderODESolOn_companionVec_derivWithin hta hx₂
  let S : Set ℝ := { T ∈ Icc t₀ a | ∀ s ∈ Icc t₀ T, z₁ s = z₂ s }
  have hS0 : t₀ ∈ S := ⟨left_mem_Icc.mpr hta.le, fun s hs ↦ by
    obtain rfl : s = t₀ := le_antisymm hs.2 hs.1
    dsimp only [z₁, z₂]; rw [hx₁.companionVec_init, hx₂.companionVec_init]⟩
  have hS_ne : S.Nonempty := ⟨t₀, hS0⟩
  have hS_bdd : BddAbove S := ⟨a, fun _ hx ↦ hx.1.2⟩
  let T : ℝ := sSup S
  have hT_Icc : T ∈ Icc t₀ a := ⟨le_csSup hS_bdd hS0, csSup_le hS_ne fun _ hx ↦ hx.1.2⟩
  have hT_eq_Ico : ∀ s ∈ Ico t₀ T, z₁ s = z₂ s := fun s hs ↦ by
    obtain ⟨U, hUS, hsU⟩ := exists_lt_of_lt_csSup hS_ne hs.2
    exact hUS.2 s ⟨hs.1, hsU.le⟩
  have hT_eq : ∀ s ∈ Icc t₀ T, z₁ s = z₂ s := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hs_lt
    · rcases hT_Icc.1.eq_or_lt with hT0 | hT_gt
      · dsimp only [z₁, z₂]; rw [← hT0, hx₁.companionVec_init, hx₂.companionVec_init]
      · have hlim1 := (hz₁_cont T hT_Icc).tendsto.mono_left
          (nhdsWithin_mono T (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hT_Icc.2)))
        have hlim2 := (hz₂_cont T hT_Icc).tendsto.mono_left
          (nhdsWithin_mono T (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hT_Icc.2)))
        rw [nhdsWithin_Ioo_eq_nhdsLT hT_gt] at hlim1 hlim2
        refine tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 ?_
        filter_upwards [Ioo_mem_nhdsLT hT_gt] with u hu
        exact hT_eq_Ico u ⟨hu.1.le, hu.2⟩
    · exact hT_eq_Ico s ⟨hs.1, hs_lt⟩
  have hT_eq_a : T = a := by
    by_contra hne
    have hTa : T < a := lt_of_le_of_ne hT_Icc.2 hne
    obtain ⟨δ, hδ, r, hr, K, hK⟩ := hF_lip T hT_Icc (z₁ T) (hx₁_mem T hT_Icc)
    have hball2 : Metric.ball (z₁ T) r ∈ 𝓝 (z₂ T) := by
      rw [← hT_eq T ⟨hT_Icc.1, le_rfl⟩]; exact Metric.ball_mem_nhds _ hr
    have hcomb := ((hz₁_cont T hT_Icc).eventually (Metric.ball_mem_nhds _ hr)).and
      ((hz₂_cont T hT_Icc).eventually hball2)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
    obtain ⟨ρ, hρ, hρ_ball⟩ := hcomb
    let η : ℝ := min (δ / 2) (min ((a - T) / 2) (ρ / 2))
    have hη_pos : 0 < η := lt_min (half_pos hδ) (lt_min (by linarith) (half_pos hρ))
    let T' : ℝ := T + η
    have hT'_le_a : T' ≤ a := by
      dsimp [T', η]; linarith [min_le_right (δ / 2) (min ((a - T) / 2) (ρ / 2)),
        min_le_left ((a - T) / 2) (ρ / 2)]
    have hsub : Icc T T' ⊆ Icc t₀ a := Icc_subset_Icc hT_Icc.1 hT'_le_a
    have hbound : ∀ s ∈ Icc T T',
        ‖companionField n F s (z₁ s) - companionField n F s (z₂ s)‖ ≤
          (max (1 : ℝ≥0) K : ℝ) * ‖z₁ s - z₂ s‖ + 0 := fun s hs ↦ by
      rw [add_zero]
      have hs_δ : s ∈ Icc t₀ a ∩ Metric.ball T δ := ⟨hsub hs, by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_left (δ / 2) (min ((a - T) / 2) (ρ / 2))]⟩
      have hs_ρ : dist s T < ρ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, min_le_right (δ / 2) (min ((a - T) / 2) (ρ / 2)),
          min_le_right ((a - T) / 2) (ρ / 2)]
      obtain ⟨hb1, hb2⟩ := hρ_ball hs_ρ (hsub hs)
      dsimp only [z₁, z₂]
      simpa only [dist_eq_norm, NNReal.coe_max, NNReal.coe_one] using
        (lipschitzOnWith_companionField (hK s hs_δ)).dist_le_mul _ hb1 _ hb2
    have hinit0 : ‖(z₁ - z₂) T‖ ≤ 0 := by
      dsimp only [Pi.sub_apply]; rw [hT_eq T ⟨hT_Icc.1, le_rfl⟩, sub_self, norm_zero]
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (left_mem_Icc.mpr (le_add_of_nonneg_right hη_pos.le))
      (fun s hs ↦ ((hz₁_d s (hsub hs)).mono hsub).sub ((hz₂_d s (hsub hs)).mono hsub))
      hinit0 hbound
    have hT'_in_S : T' ∈ S := by
      refine ⟨⟨hT_Icc.1.trans (le_add_of_nonneg_right hη_pos.le), hT'_le_a⟩, fun s hs ↦ ?_⟩
      rcases le_or_gt s T with hsT | hsT
      · exact hT_eq s ⟨hs.1, hsT⟩
      · have hle0 := hgron s ⟨hsT.le, hs.2⟩
        rw [gronwallBound_ε0_δ0] at hle0
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)
    have hle_sup := le_csSup hS_bdd hT'_in_S
    dsimp [T'] at hle_sup; linarith
  intro t ht
  exact congrFun (hT_eq t ⟨ht.1, ht.2.trans hT_eq_a.ge⟩) ⟨0, hn⟩

private lemma exists_tube_bounds {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {D₀ : Set (Fin n → ℝ)} {zψ : ℝ → Fin n → ℝ}
    (hta : t₀ < a) (hD₀ : IsOpen D₀) (hz_cont : ContinuousOn zψ (Icc t₀ a))
    (hz_mem : ∀ t ∈ Icc t₀ a, zψ t ∈ D₀)
    (hF_cont : ContinuousOn (uncurry F) (Icc t₀ a ×ˢ D₀))
    (hF_lip : ∀ t₀' ∈ Icc t₀ a, ∀ z₀ ∈ D₀, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Icc t₀ a ∩ Metric.ball t₀' δ, LipschitzOnWith K (F t) (Metric.ball z₀ r)) :
    ∃ (ρ : ℝ) (K L : ℝ≥0), 0 < ρ ∧
      (∀ t ∈ Icc t₀ a, Metric.closedBall (zψ t) ρ ⊆ D₀) ∧
      (∀ t ∈ Icc t₀ a, LipschitzOnWith K (F t) (Metric.closedBall (zψ t) ρ)) ∧
      (∀ t ∈ Icc t₀ a, ∀ z ∈ Metric.closedBall (zψ t) ρ, ‖companionField n F t z‖ ≤ L) := by
  classical
  have hpt : ∀ t : Icc t₀ a, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
      Metric.ball (zψ t.1) r ⊆ D₀ ∧
      (∀ s ∈ Icc t₀ a ∩ Metric.ball t.1 δ, LipschitzOnWith K (F s) (Metric.ball (zψ t.1) r)) ∧
      (∀ s ∈ Icc t₀ a, dist s t.1 < δ → dist (zψ s) (zψ t.1) < r / 2) := fun t ↦ by
    obtain ⟨r₀, hr₀, hball0⟩ := Metric.isOpen_iff.mp hD₀ (zψ t.1) (hz_mem t.1 t.2)
    obtain ⟨δ₁, hδ₁, r₁, hr₁, K₁, hK₁⟩ := hF_lip t.1 t.2 (zψ t.1) (hz_mem t.1 t.2)
    let r : ℝ := min r₀ r₁
    have hr_pos : 0 < r := lt_min hr₀ hr₁
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := (Metric.continuousWithinAt_iff.mp (hz_cont t.1 t.2))
      (r / 2) (half_pos hr_pos)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, r, hr_pos, K₁,
      (Metric.ball_subset_ball (min_le_left _ _)).trans hball0, fun s hs ↦
      (hK₁ s ⟨hs.1, Metric.ball_subset_ball (min_le_left _ _) hs.2⟩).mono
        (Metric.ball_subset_ball (min_le_right _ _)), fun s hs hdist ↦
      hδ₂_sub hs (lt_of_lt_of_le hdist (min_le_right _ _))⟩
  choose δ hδ r hr K hball_D₀ hK_sub hψ_cont using hpt
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Icc t₀ a ↦ Metric.ball t.1 (δ t)) (fun _ ↦ Metric.isOpen_ball)
    fun s hs ↦ Set.mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ _)⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨t, htS, _⟩ := Set.mem_iUnion₂.mp (hS_cov (left_mem_Icc.mpr hta.le))
    exact ⟨t, htS⟩
  let ρ : ℝ := (S.inf' hS_ne r) / 4
  have hρ_pos : 0 < ρ :=
    div_pos ((Finset.lt_inf'_iff hS_ne).mpr fun t _ ↦ hr t) (by norm_num)
  let K_max : ℝ≥0 := S.sup' hS_ne K
  have hρ_le : ∀ t ∈ S, ρ < r t / 2 := fun t ht ↦ by
    have h1 := Finset.inf'_le r ht; have h2 := hr t; dsimp [ρ]; linarith
  have hball_of_cov : ∀ u ∈ Icc t₀ a, ∀ t ∈ S, u ∈ Metric.ball t.1 (δ t) →
      Metric.closedBall (zψ u) ρ ⊆ Metric.ball (zψ t.1) (r t) := fun u hu t htS hut z hz ↦
    calc dist z (zψ t.1) ≤ dist z (zψ u) + dist (zψ u) (zψ t.1) := dist_triangle _ _ _
      _ ≤ ρ + dist (zψ u) (zψ t.1) := add_le_add_left (Metric.mem_closedBall.mp hz) _
      _ < r t / 2 + r t / 2 := add_lt_add (hρ_le t htS) (hψ_cont t u hu (Metric.mem_ball.mp hut))
      _ = r t := add_halves _
  have hsub_D₀ : ∀ u ∈ Icc t₀ a, Metric.closedBall (zψ u) ρ ⊆ D₀ := fun u hu z hz ↦ by
    obtain ⟨t, htS, hut⟩ := Set.mem_iUnion₂.mp (hS_cov hu)
    exact hball_D₀ t (hball_of_cov u hu t htS hut hz)
  have hlip_tube : ∀ u ∈ Icc t₀ a, LipschitzOnWith K_max (F u) (Metric.closedBall (zψ u) ρ) :=
    fun u hu ↦ by
      obtain ⟨t, htS, hut⟩ := Set.mem_iUnion₂.mp (hS_cov hu)
      exact ((hK_sub t u ⟨hu, hut⟩).mono (hball_of_cov u hu t htS hut)).weaken
        (Finset.le_sup' K htS)
  let tube : Set (ℝ × (Fin n → ℝ)) :=
    (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, zψ p.1 + p.2)) ''
      (Icc t₀ a ×ˢ Metric.closedBall (0 : Fin n → ℝ) ρ)
  have htube_cont : ContinuousOn (fun p : ℝ × (Fin n → ℝ) ↦ (p.1, zψ p.1 + p.2))
      (Icc t₀ a ×ˢ Metric.closedBall (0 : Fin n → ℝ) ρ) :=
    continuousOn_fst.prodMk ((hz_cont.comp (continuousOn_fst : ContinuousOn Prod.fst
      (Icc t₀ a ×ˢ Metric.closedBall (0 : Fin n → ℝ) ρ)) fun _ h ↦ h.1).add continuousOn_snd)
  have htube_sub : tube ⊆ Icc t₀ a ×ˢ D₀ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    refine ⟨hu, hsub_D₀ u hu ?_⟩
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, sub_zero] using hv
  have hcomp_tube :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : Fin n → ℝ) ρ)).image_of_continuousOn htube_cont
  obtain ⟨M, hM⟩ :=
    hcomp_tube.exists_bound_of_continuousOn ((continuousOn_companionField hF_cont).mono htube_sub)
  refine ⟨ρ, K_max, ⟨max M 0, le_max_right M 0⟩, hρ_pos, hsub_D₀, hlip_tube, fun t ht z hz ↦ ?_⟩
  have hmem : (t, z) ∈ tube := ⟨(t, z - zψ t), ⟨ht, by
    simpa only [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hz⟩, by simp⟩
  exact (hM (t, z) hmem).trans (le_max_left M 0)

private lemma exists_local_companionField_sol {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a T₁ T₂ : ℝ} {D₀ : Set (Fin n → ℝ)} {zψ : ℝ → Fin n → ℝ} {ρ δ : ℝ}
    {K L : ℝ≥0} {z₁ : Fin n → ℝ} {c : ℝ}
    (ht12 : T₁ < T₂) (hsub : Icc T₁ T₂ ⊆ Icc t₀ a) (hstep : T₂ - T₁ ≤ δ)
    (hc_bound : |c| ≤ 1) (hρ : 0 < ρ)
    (hstep_mul : ((L + 1 : ℝ≥0) : ℝ) * δ ≤ ρ / 4)
    (hsub_D₀ : ∀ t ∈ Icc t₀ a, Metric.closedBall (zψ t) ρ ⊆ D₀)
    (hlip : ∀ t ∈ Icc t₀ a, LipschitzOnWith K (F t) (Metric.closedBall (zψ t) ρ))
    (hbound : ∀ t ∈ Icc t₀ a, ∀ z ∈ Metric.closedBall (zψ t) ρ, ‖companionField n F t z‖ ≤ L)
    (hdzψ : ∀ t ∈ Icc t₀ a, HasDerivWithinAt zψ (companionField n F t (zψ t)) (Icc t₀ a) t)
    (hF_cont : ContinuousOn (uncurry F) (Icc t₀ a ×ˢ D₀))
    (hz₁ : z₁ ∈ Metric.closedBall (zψ T₁) (ρ / 4)) :
    ∃ w : ℝ → Fin n → ℝ, w T₁ = z₁ ∧
      (∀ t ∈ Icc T₁ T₂, w t ∈ Metric.closedBall (zψ t) ρ) ∧
      ∀ t ∈ Icc T₁ T₂, HasDerivWithinAt w
        (companionField n (fun s u ↦ F s u + c) t (w t)) (Icc T₁ T₂) t := by
  let Fc : ℝ → (Fin n → ℝ) → ℝ := fun s u ↦ F s u + c
  let rBall : ℝ≥0 := ⟨ρ / 4, by positivity⟩
  let L₁ : ℝ≥0 := L + 1
  have hψ_mv : ∀ t ∈ Icc T₁ T₂, ‖zψ t - zψ T₁‖ ≤ (L : ℝ) * (t - T₁) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht ↦ (hdzψ t (hsub ht)).mono hsub)
      fun t ht ↦ hbound t (hsub ⟨ht.1, ht.2.le⟩) (zψ t) (Metric.mem_closedBall_self hρ.le)
  have hball_tube : ∀ t ∈ Icc T₁ T₂, Metric.closedBall z₁ rBall ⊆ Metric.closedBall (zψ t) ρ :=
    fun t ht w hw ↦ by
      have hdzψ : dist (zψ T₁) (zψ t) ≤ ρ / 4 := by
        rw [dist_comm, dist_eq_norm]
        calc ‖zψ t - zψ T₁‖ ≤ (L : ℝ) * (t - T₁) := hψ_mv t ht
          _ ≤ ((L + 1 : ℝ≥0) : ℝ) * δ :=
            mul_le_mul (by exact_mod_cast (le_self_add : L ≤ L + 1)) (by linarith [ht.2])
              (sub_nonneg.mpr ht.1) (by positivity)
          _ ≤ ρ / 4 := hstep_mul
      calc dist w (zψ t) ≤ dist w z₁ + dist z₁ (zψ T₁) + dist (zψ T₁) (zψ t) := by
            linarith [dist_triangle w z₁ (zψ t), dist_triangle z₁ (zψ T₁) (zψ t)]
        _ ≤ ρ / 4 + ρ / 4 + ρ / 4 := add_le_add (add_le_add hw hz₁) hdzψ
        _ ≤ ρ := by linarith
  have hpl : IsPicardLindelof (companionField n Fc)
      (⟨T₁, left_mem_Icc.mpr ht12.le⟩ : Icc T₁ T₂) z₁ rBall 0 L₁ (max 1 K) := by
    refine ⟨fun t ht ↦ ?_, fun w hw ↦ ?_, fun t ht w hw ↦ ?_, ?_⟩
    · have hlip_Fc : LipschitzOnWith K (Fc t) (Metric.closedBall (zψ t) ρ) :=
        LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
          simpa only [Fc, dist_eq_norm, add_sub_add_right_eq_sub] using
            (hlip t (hsub ht)).dist_le_mul u hu v hv
      exact (lipschitzOnWith_companionField hlip_Fc).mono (hball_tube t ht)
    · exact (continuousOn_companionField (hF_cont.add continuousOn_const)).comp
        (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨hsub ht, hsub_D₀ t (hsub ht) (hball_tube t ht hw)⟩
    · have hdiff_c : ‖companionField n Fc t w - companionField n F t w‖ ≤ |c| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg c)]
        intro i
        by_cases hi : i.1 + 1 < n
        · rw [Pi.sub_apply, companionField_apply_lt hi, companionField_apply_lt hi,
            sub_self, norm_zero]
          exact abs_nonneg _
        · simp [companionField_apply, dite_eq_right_iff.mpr fun h ↦ (hi h).elim, Fc]
      calc ‖companionField n Fc t w‖
        _ ≤ ‖companionField n F t w‖ + ‖companionField n Fc t w - companionField n F t w‖ := by
          simpa only [add_sub_cancel] using
            norm_add_le (companionField n F t w) (companionField n Fc t w - companionField n F t w)
        _ ≤ (L : ℝ) + |c| := add_le_add (hbound t (hsub ht) w (hball_tube t ht hw)) hdiff_c
        _ ≤ (L : ℝ) + 1 := by gcongr
        _ = (L₁ : ℝ) := by norm_cast
    · simp only [sub_self, max_eq_left (sub_nonneg.mpr ht12.le), NNReal.coe_zero, sub_zero]
      exact (mul_le_mul_of_nonneg_left hstep L₁.coe_nonneg).trans hstep_mul
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (Metric.mem_closedBall_self le_rfl)
  refine ⟨α.compProj, ?_, fun t ht ↦ hball_tube t ht (α.compProj_mem_closedBall hpl.mul_max_le),
    fun t ht ↦ ?_⟩
  · change α.compProj (⟨T₁, left_mem_Icc.mpr ht12.le⟩ : Icc T₁ T₂).1 = z₁
    rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  · refine (ODE.hasDerivWithinAt_picard_Icc (left_mem_Icc.mpr ht12.le) hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le)
      z₁ ht).congr_of_mem (fun t' ht' ↦ ?_) ht
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

private lemma hasDerivWithinAt_piecewise_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E → E} {t₀ T₁ T₂ : ℝ} {z w : ℝ → E}
    (ht01 : t₀ < T₁) (ht12 : T₁ < T₂) (hw0 : w T₁ = z T₁)
    (hz_d : ∀ t ∈ Icc t₀ T₁, HasDerivWithinAt z (G t (z t)) (Icc t₀ T₁) t)
    (hw_d : ∀ t ∈ Icc T₁ T₂, HasDerivWithinAt w (G t (w t)) (Icc T₁ T₂) t) :
    ∀ t ∈ Icc t₀ T₂, HasDerivWithinAt (fun u ↦ if u ≤ T₁ then z u else w u)
      (G t (if t ≤ T₁ then z t else w t)) (Icc t₀ T₂) t := by
  let z' : ℝ → E := fun u ↦ if u ≤ T₁ then z u else w u
  intro t ht
  rcases lt_trichotomy t T₁ with ht_lt | ht_eq | ht_gt
  · have hmem : Icc t₀ T₁ ∈ 𝓝[Icc t₀ T₂] t := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Iio T₁, Iio_mem_nhds ht_lt, fun _ ⟨h1, h2⟩ ↦ ⟨h2.1, h1.le⟩⟩
    have hcongr : z' =ᶠ[𝓝[Icc t₀ T₁] t] z := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact ite_eq_left_iff.mpr fun h ↦ (h hu.2).elim
    have hz'_t : z' t = z t := ite_eq_left_iff.mpr fun h ↦ (h ht_lt.le).elim
    rw [show (if t ≤ T₁ then z t else w t) = z' t from rfl, hz'_t]
    exact ((hz_d t ⟨ht.1, ht_lt.le⟩).congr_of_eventuallyEq hcongr hz'_t).mono_of_mem_nhdsWithin hmem
  · rw [ht_eq]
    have hl_eq : ∀ u ∈ Icc t₀ T₁, z' u = z u := fun u hu ↦ ite_eq_left_iff.mpr fun h ↦ (h hu.2).elim
    have hr_eq : ∀ u ∈ Icc T₁ T₂, z' u = w u := fun u hu ↦ by
      rcases hu.1.eq_or_lt with hu_eq | hu_gt
      · rw [← hu_eq, hl_eq T₁ (right_mem_Icc.mpr ht01.le), hw0]
      · exact ite_eq_right_iff.mpr fun h ↦ (hu_gt.not_ge h).elim
    have hleft : HasDerivWithinAt z' (G T₁ (z' T₁)) (Icc t₀ T₁) T₁ := by
      rw [hl_eq T₁ (right_mem_Icc.mpr ht01.le)]
      exact (hz_d T₁ (right_mem_Icc.mpr ht01.le)).congr_of_mem hl_eq (right_mem_Icc.mpr ht01.le)
    have hright : HasDerivWithinAt z' (G T₁ (z' T₁)) (Icc T₁ T₂) T₁ := by
      rw [hr_eq T₁ (left_mem_Icc.mpr ht12.le)]
      exact (hw_d T₁ (left_mem_Icc.mpr ht12.le)).congr_of_mem hr_eq (left_mem_Icc.mpr ht12.le)
    simpa only [Icc_union_Icc_eq_Icc ht01.le ht12.le] using hleft.union hright
  · have hmem : Icc T₁ T₂ ∈ 𝓝[Icc t₀ T₂] t := mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi T₁, Ioi_mem_nhds ht_gt, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2.2⟩⟩
    have hcongr : ∀ᶠ u in 𝓝[Icc T₁ T₂] t, z' u = w u := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Ioi_mem_nhds ht_gt] with u hu _
      exact ite_eq_right_iff.mpr fun h ↦ (hu.not_ge h).elim
    have hz'_t : z' t = w t := ite_eq_right_iff.mpr fun h ↦ (ht_gt.not_ge h).elim
    rw [show (if t ≤ T₁ then z t else w t) = z' t from rfl, hz'_t]
    exact ((hw_d t ⟨ht_gt.le, ht.2⟩).congr_of_eventuallyEq hcongr hz'_t).mono_of_mem_nhdsWithin hmem

/-- **Perturbed high-order ODE existence, uniqueness, and uniform Grönwall convergence.**
Suppose `n ≥ 1`, `t₀ < a`, `D₀` is open, `ψ` solves `ODE.IsHighOrderODESolOn n F t₀ a y₀ ψ`
inside `D₀`, `F` is jointly continuous on `[t₀, a] × D₀`, and `F` is locally Lipschitz in `z` on
`D₀` (locally uniformly in `t ∈ [t₀, a]`). Then there exist `ε₀ > 0` and `C ≥ 0` such that for
every `|c| ≤ ε₀`, `x^{(n)} = F(t, x, ..., x^{(n-1)}) + c` admits a unique `ODE.IsHighOrderODESolOn`
solution `x` on `[t₀, a]` inside `D₀`, with
`‖companionVec n x (Icc t₀ a) t - companionVec n ψ (Icc t₀ a) t‖ ≤ |c| * C` and
`|x t - ψ t| ≤ |c| * C` on `[t₀, a]`. -/
theorem exists_perturbed_highOrderODESolOn {n : ℕ} {F : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {D₀ : Set (Fin n → ℝ)} {y₀ : Fin n → ℝ} {ψ : ℝ → ℝ}
    (hn : 0 < n) (hta : t₀ < a) (hD₀ : IsOpen D₀)
    (hψ : IsHighOrderODESolOn n F t₀ a y₀ ψ)
    (hψ_mem : ∀ t ∈ Icc t₀ a, companionVec n ψ (Icc t₀ a) t ∈ D₀)
    (hF_cont : ContinuousOn (uncurry F) (Icc t₀ a ×ˢ D₀))
    (hF_lip : ∀ t₀' ∈ Icc t₀ a, ∀ z₀ ∈ D₀, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Icc t₀ a ∩ Metric.ball t₀' δ, LipschitzOnWith K (F t) (Metric.ball z₀ r)) :
    ∃ (ε₀ C : ℝ), 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ c : ℝ, |c| ≤ ε₀ →
        ∃ x : ℝ → ℝ, IsHighOrderODESolOn n (fun t z ↦ F t z + c) t₀ a y₀ x ∧
          (∀ t ∈ Icc t₀ a, companionVec n x (Icc t₀ a) t ∈ D₀) ∧
          (∀ t ∈ Icc t₀ a,
            ‖companionVec n x (Icc t₀ a) t - companionVec n ψ (Icc t₀ a) t‖ ≤ |c| * C) ∧
          (∀ t ∈ Icc t₀ a, |x t - ψ t| ≤ |c| * C) ∧
          ∀ y : ℝ → ℝ, IsHighOrderODESolOn n (fun t z ↦ F t z + c) t₀ a y₀ y →
            (∀ t ∈ Icc t₀ a, companionVec n y (Icc t₀ a) t ∈ D₀) → EqOn y x (Icc t₀ a) := by
  let zψ := companionVec n ψ (Icc t₀ a)
  have hzψ_cont :=
    continuousOn_companionVec hta (hψ.contDiffOn.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)))
  obtain ⟨ρ, K, L, hρ, hsub_D₀, hlip, hbound⟩ :=
    exists_tube_bounds hta hD₀ hzψ_cont hψ_mem hF_cont hF_lip
  have hdzψ := isHighOrderODESolOn_companionVec_derivWithin hta hψ
  let K_c : ℝ≥0 := max 1 K
  let L₁ : ℝ≥0 := L + 1
  let C : ℝ := (a - t₀) * Real.exp ((K_c : ℝ) * (a - t₀))
  have hC_nonneg : 0 ≤ C := mul_nonneg (sub_pos.mpr hta).le (Real.exp_pos _).le
  let ε₀ : ℝ := min 1 (ρ / (4 * (C + 1)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (div_pos hρ (by linarith))
  have hL₁_pos : (0 : ℝ) < L₁ := by exact_mod_cast (by positivity : (0 : ℝ≥0) < L + 1)
  let δ : ℝ := (ρ / 4) / (L₁ : ℝ)
  have hδ_pos : 0 < δ := div_pos (by linarith) hL₁_pos
  have hstep_mul : ((L + 1 : ℝ≥0) : ℝ) * δ ≤ ρ / 4 := by
    change (L₁ : ℝ) * ((ρ / 4) / (L₁ : ℝ)) ≤ ρ / 4; rw [mul_div_cancel₀ _ hL₁_pos.ne']
  have hε₀_C : ε₀ * C ≤ ρ / 4 := by
    have h := min_mul_le_of_div_add_one hC_nonneg (by positivity : 0 ≤ ρ / 4) (ε₀ := 1)
    simpa [ε₀, div_div, mul_comm 4] using h
  refine ⟨ε₀, C, hε₀_pos, hC_nonneg, fun c hc ↦ ?_⟩
  have hc_one : |c| ≤ 1 := hc.trans (min_le_left _ _)
  let Fc : ℝ → (Fin n → ℝ) → ℝ := fun t z ↦ F t z + c
  let T : ℕ → ℝ := fun m ↦ min a (t₀ + ((m + 1 : ℕ) : ℝ) * δ)
  have hT_gt : ∀ m, t₀ < T m := fun m ↦
    lt_min hta (by linarith [show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * δ by positivity])
  have hT_le : ∀ m, T m ≤ a := fun m ↦ min_le_left _ _
  have hgronwall : ∀ (T' : ℝ) (z : ℝ → Fin n → ℝ), t₀ < T' → T' ≤ a → z t₀ = y₀ →
      (∀ t ∈ Icc t₀ T', z t ∈ Metric.closedBall (zψ t) ρ) →
      (∀ t ∈ Icc t₀ T', HasDerivWithinAt z (companionField n Fc t (z t)) (Icc t₀ T') t) →
      ∀ t ∈ Icc t₀ T', ‖z t - zψ t‖ ≤ |c| * C := fun T' z ht0T' hT'a hz0 hz_mem hz_d t ht ↦ by
    have hsub : Icc t₀ T' ⊆ Icc t₀ a := Icc_subset_Icc_right hT'a
    have hbd : ∀ s ∈ Icc t₀ T', ‖companionField n Fc s (z s) - companionField n F s (zψ s)‖ ≤
        (K_c : ℝ) * ‖z s - zψ s‖ + |c| := fun s hs ↦ by
      have h1 : ‖companionField n Fc s (z s) - companionField n F s (z s)‖ ≤ |c| := by
        rw [pi_norm_le_iff_of_nonneg (abs_nonneg c)]
        intro i
        by_cases hi : i.1 + 1 < n
        · rw [Pi.sub_apply, companionField_apply_lt hi, companionField_apply_lt hi,
            sub_self, norm_zero]
          exact abs_nonneg _
        · simp [companionField_apply, dite_eq_right_iff.mpr fun h ↦ (hi h).elim, Fc]
      have h2 : ‖companionField n F s (z s) - companionField n F s (zψ s)‖ ≤
          (K_c : ℝ) * ‖z s - zψ s‖ := by
        have hlip_s := lipschitzOnWith_companionField (hlip s (hsub hs))
        simpa only [dist_eq_norm] using
          hlip_s.dist_le_mul (z s) (hz_mem s hs) (zψ s) (Metric.mem_closedBall_self hρ.le)
      calc ‖companionField n Fc s (z s) - companionField n F s (zψ s)‖
        _ ≤ ‖companionField n Fc s (z s) - companionField n F s (z s)‖ +
            ‖companionField n F s (z s) - companionField n F s (zψ s)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ |c| + (K_c : ℝ) * ‖z s - zψ s‖ := add_le_add h1 h2
        _ = (K_c : ℝ) * ‖z s - zψ s‖ + |c| := add_comm _ _
    have hinit0 : ‖(z - zψ) t₀‖ ≤ 0 := by
      dsimp only [Pi.sub_apply]
      rw [hz0, show zψ t₀ = y₀ from hψ.companionVec_init, sub_self, norm_zero]
    have hle1 : ‖z t - zψ t‖ ≤ |c| * |t - t₀| * Real.exp ((K_c : ℝ) * |t - t₀|) :=
      (TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (left_mem_Icc.mpr ht0T'.le)
        (fun s hs ↦ (hz_d s hs).sub ((hdzψ s (hsub hs)).mono hsub)) hinit0 hbd t ht).trans
        (TauCeti.gronwallBound_zero_le_mul_exp K_c.coe_nonneg (abs_nonneg c))
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hle1
    have hle2 : |c| * (t - t₀) * Real.exp ((K_c : ℝ) * (t - t₀)) ≤ |c| * C := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
      have ht_sub : t - t₀ ≤ a - t₀ := sub_le_sub_right (ht.2.trans hT'a) t₀
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_sub K_c.coe_nonneg)
      exact mul_le_mul ht_sub hexp (Real.exp_pos _).le (sub_pos.mpr hta).le
    exact hle1.trans hle2
  have hsteps : ∀ m : ℕ, ∃ z : ℝ → Fin n → ℝ, z t₀ = y₀ ∧
      (∀ t ∈ Icc t₀ (T m), z t ∈ Metric.closedBall (zψ t) ρ) ∧
      (∀ t ∈ Icc t₀ (T m), HasDerivWithinAt z (companionField n Fc t (z t)) (Icc t₀ (T m)) t) ∧
      ‖z (T m) - zψ (T m)‖ ≤ ρ / 4 := fun m ↦ by
    induction m with
    | zero =>
      have hT0_sub : T 0 - t₀ ≤ δ := by
        have h : T 0 ≤ t₀ + δ := by
          simp [T]
        linarith
      obtain ⟨w, hw0, hw_tube, hw_d⟩ := exists_local_companionField_sol (hT_gt 0)
        (Icc_subset_Icc_right (hT_le 0)) hT0_sub hc_one hρ hstep_mul hsub_D₀ hlip hbound hdzψ
        hF_cont (z₁ := y₀) (by rw [hψ.companionVec_init]
                               exact Metric.mem_closedBall_self (by positivity))
      exact ⟨w, hw0, hw_tube, hw_d, (hgronwall (T 0) w (hT_gt 0) (hT_le 0) hw0 hw_tube hw_d (T 0)
        (right_mem_Icc.mpr (hT_gt 0).le)).trans ((mul_le_mul_of_nonneg_right hc hC_nonneg).trans
        hε₀_C)⟩
    | succ m ih =>
      obtain ⟨z, hz0, hz_tube, hz_d, hz_end⟩ := ih
      rcases le_or_gt (T (m + 1)) (T m) with hle | hlt
      · have heq : T (m + 1) = T m := le_antisymm hle (min_le_min_left a (by
          gcongr; omega))
        exact heq ▸ ⟨z, hz0, hz_tube, hz_d, hz_end⟩
      · have hstep_m : T (m + 1) - T m ≤ δ := by
          dsimp [T]
          have h1 := min_le_right a (t₀ + ((m + 1 + 1 : ℕ) : ℝ) * δ)
          have h2 : T m < a := lt_of_lt_of_le hlt (hT_le (m + 1))
          have h3 : min a (t₀ + ((m + 1 : ℕ) : ℝ) * δ) = t₀ + ((m + 1 : ℕ) : ℝ) * δ :=
            min_eq_right (by by_contra hlt_a; push Not at hlt_a
                             linarith [hT_le (m + 1), show T m = a from min_eq_left hlt_a.le])
          push_cast at h1 h3 ⊢; linarith
        obtain ⟨w, hw0, hw_tube, hw_d⟩ := exists_local_companionField_sol hlt
          (Icc_subset_Icc (hT_gt m).le (hT_le (m + 1))) hstep_m hc_one hρ hstep_mul hsub_D₀ hlip
          hbound hdzψ hF_cont (z₁ := z (T m)) hz_end
        let z' : ℝ → Fin n → ℝ := fun t ↦ if t ≤ T m then z t else w t
        have hz'_0 : z' t₀ = y₀ := by
          dsimp [z']; rw [ite_eq_left_iff.mpr fun h ↦ (h (hT_gt m).le).elim, hz0]
        have hz'_tube : ∀ t ∈ Icc t₀ (T (m + 1)), z' t ∈ Metric.closedBall (zψ t) ρ := fun t ht ↦ by
          dsimp [z']; split_ifs with htm
          · exact hz_tube t ⟨ht.1, htm⟩
          · exact hw_tube t ⟨(lt_of_not_ge htm).le, ht.2⟩
        have hz'_d := hasDerivWithinAt_piecewise_Icc (hT_gt m) hlt hw0 hz_d hw_d
        exact ⟨z', hz'_0, hz'_tube, hz'_d, (hgronwall (T (m + 1)) z' (hT_gt (m + 1))
          (hT_le (m + 1)) hz'_0 hz'_tube hz'_d (T (m + 1))
          (right_mem_Icc.mpr (hT_gt (m + 1)).le)).trans
          ((mul_le_mul_of_nonneg_right hc hC_nonneg).trans hε₀_C)⟩
  let M : ℕ := ⌈(a - t₀) / δ⌉₊
  have hTM : T M = a := by
    dsimp [T]; refine min_eq_left ?_
    have h2 : a - t₀ ≤ (M : ℝ) * δ := (div_le_iff₀ hδ_pos).mp (Nat.le_ceil _)
    have h3 : (M : ℝ) * δ ≤ ((M + 1 : ℕ) : ℝ) * δ := by gcongr; exact_mod_cast Nat.le_succ M
    linarith
  obtain ⟨z, hz0, hz_tube, hz_d, _⟩ := hsteps M
  rw [hTM] at hz_tube hz_d
  have hz_mem_D₀ : ∀ t ∈ Icc t₀ a, z t ∈ D₀ := fun t ht ↦ hsub_D₀ t ht (hz_tube t ht)
  have hFc_cont : ContinuousOn (fun t ↦ Fc t (z t)) (Icc t₀ a) :=
    (hF_cont.add continuousOn_const).comp
      (continuousOn_id.prodMk (HasDerivWithinAt.continuousOn hz_d))
      fun t ht ↦ ⟨ht, hz_mem_D₀ t ht⟩
  obtain ⟨hx_sol, hx_comp⟩ := isHighOrderODESolOn_of_companionField hn hta hz0 hz_d hFc_cont
  have hgr_all := hgronwall a z hta le_rfl hz0 hz_tube hz_d
  refine ⟨fun t ↦ z t ⟨0, hn⟩, hx_sol, fun t ht ↦ hx_comp t ht ▸ hz_mem_D₀ t ht,
    fun t ht ↦ hx_comp t ht ▸ hgr_all t ht, fun t ht ↦ ?_, fun y hy hy_mem ↦ ?_⟩
  · exact (norm_le_pi_norm (z t - zψ t) ⟨0, hn⟩).trans (hgr_all t ht)
  · refine eqOn_of_isHighOrderODESolOn hn hta hy hx_sol hy_mem
      (fun t ht ↦ hx_comp t ht ▸ hz_mem_D₀ t ht) fun t₀' ht₀' z₀ hz₀ ↦ ?_
    obtain ⟨δ', hδ', r', hr', K', hK'⟩ := hF_lip t₀' ht₀' z₀ hz₀
    exact ⟨δ', hδ', r', hr', K', fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
      simpa only [Fc, dist_eq_norm, add_sub_add_right_eq_sub] using
        (hK' t ht).dist_le_mul u hu v hv⟩

/-- **Weak `n`-th order integral / Carathéodory comparison theorem on `[t₀, a]`.**
Let `n ≥ 1`, `t₀ < a`, and `D₀` be open. Suppose `ψ` is an integral solution of
`x^{(n)} = f(t, x, ..., x^{(n-1)})` and `Ψ` is a classical `C^n` solution of
`x^{(n)} = g(t, x, ..., x^{(n-1)})` on `[t₀, a]` with common initial jet `y₀` at `t₀` and
trajectories inside `D₀`. If `g` is continuous on `[t₀, a] × D₀` and locally Lipschitz in `z`,
`f ≤ g` on `[t₀, a] × D₀`, and at least one of `f` or `g` is nondecreasing in `z₀, ..., z_{n-2}`
(with `z_{n-1}` fixed), then `ψ t ≤ Ψ t` for every `t ∈ [t₀, a]`. -/
theorem highOrder_le_comparison_integral {n : ℕ} {f g : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {D₀ : Set (Fin n → ℝ)} {y₀ : Fin n → ℝ} {ψ Ψ : ℝ → ℝ}
    (hn : 0 < n) (hta : t₀ < a) (hD₀ : IsOpen D₀)
    (hψ : IsHighOrderIntegralSolOn n f t₀ a y₀ ψ) (hΨ : IsHighOrderODESolOn n g t₀ a y₀ Ψ)
    (hψ_mem : ∀ t ∈ Icc t₀ a, companionVec n ψ (Icc t₀ a) t ∈ D₀)
    (hΨ_mem : ∀ t ∈ Icc t₀ a, companionVec n Ψ (Icc t₀ a) t ∈ D₀)
    (hg_cont : ContinuousOn (uncurry g) (Icc t₀ a ×ˢ D₀))
    (hg_lip : ∀ t₀' ∈ Icc t₀ a, ∀ z₀ ∈ D₀, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Icc t₀ a ∩ Metric.ball t₀' δ, LipschitzOnWith K (g t) (Metric.ball z₀ r))
    (hfg : ∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, f t z ≤ g t z)
    (hmono :
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        f t z ≤ f t w) ∨
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        g t z ≤ g t w)) :
    ∀ t ∈ Icc t₀ a, ψ t ≤ Ψ t := by
  obtain ⟨ε₀, C, hε₀, hC, hpert⟩ :=
    exists_perturbed_highOrderODESolOn hn hta hD₀ hΨ hΨ_mem hg_cont hg_lip
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht_gt
  · have hψ0 : ψ t₀ = y₀ ⟨0, hn⟩ := by
      simpa only [iteratedDerivWithin_zero] using hψ.init ⟨0, hn⟩
    have hΨ0 : Ψ t₀ = y₀ ⟨0, hn⟩ := by
      simpa only [iteratedDerivWithin_zero] using hΨ.init ⟨0, hn⟩
    rw [hψ0, hΨ0]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let ε : ℝ := min ε₀ (η / (C + 1))
  have hε_pos : 0 < ε := lt_min hε₀ (div_pos hη (by linarith))
  obtain ⟨Ψε, hΨε_sol, hΨε_mem, _, hΨε_dist, _⟩ :=
    hpert ε (by rw [abs_of_pos hε_pos]; exact min_le_left _ _)
  have hlt := highOrder_strict_comparison_integral hn hta hD₀ hψ hΨε_sol hψ_mem hΨε_mem
    (hg_cont.add continuousOn_const) ⟨ε, hε_pos, fun s hs z hz ↦ add_le_add_left (hfg s hs z hz) ε⟩
    (hmono.imp id fun hg s hs z hz w hw hc hl ↦ add_le_add_left (hg s hs z hz w hw hc hl) ε)
    t ⟨ht_gt, ht.2⟩
  have hdist := hΨε_dist t ht
  rw [abs_of_pos hε_pos] at hdist
  linarith [(abs_le.mp hdist).2, min_mul_le_of_div_add_one hC hη.le (ε₀ := ε₀)]

/-- **Weak `n`-th order ODE comparison theorem on `[t₀, a]`.**
Let `n ≥ 1`, `t₀ < a`, and `D₀` be open. Suppose `ψ` and `Ψ` solve
`x^{(n)} = f(t, x, ..., x^{(n-1)})` and `x^{(n)} = g(t, x, ..., x^{(n-1)})` on `[t₀, a]` with
common initial jet `y₀` at `t₀` and trajectories inside `D₀`. If `f` and `g` are continuous on
`[t₀, a] × D₀`, at least one of `f` or `g` is locally Lipschitz in `z`, `f ≤ g` on `[t₀, a] × D₀`,
and at least one of `f` or `g` is nondecreasing in `z₀, ..., z_{n-2}` (with `z_{n-1}` fixed), then
`ψ t ≤ Ψ t` for every `t ∈ [t₀, a]`. -/
theorem highOrder_le_comparison {n : ℕ} {f g : ℝ → (Fin n → ℝ) → ℝ}
    {t₀ a : ℝ} {D₀ : Set (Fin n → ℝ)} {y₀ : Fin n → ℝ} {ψ Ψ : ℝ → ℝ}
    (hn : 0 < n) (hta : t₀ < a) (hD₀ : IsOpen D₀)
    (hψ : IsHighOrderODESolOn n f t₀ a y₀ ψ) (hΨ : IsHighOrderODESolOn n g t₀ a y₀ Ψ)
    (hψ_mem : ∀ t ∈ Icc t₀ a, companionVec n ψ (Icc t₀ a) t ∈ D₀)
    (hΨ_mem : ∀ t ∈ Icc t₀ a, companionVec n Ψ (Icc t₀ a) t ∈ D₀)
    (hf_cont : ContinuousOn (uncurry f) (Icc t₀ a ×ˢ D₀))
    (hg_cont : ContinuousOn (uncurry g) (Icc t₀ a ×ˢ D₀))
    (hlip :
      (∀ t₀' ∈ Icc t₀ a, ∀ z₀ ∈ D₀, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
        ∀ t ∈ Icc t₀ a ∩ Metric.ball t₀' δ, LipschitzOnWith K (f t) (Metric.ball z₀ r)) ∨
      (∀ t₀' ∈ Icc t₀ a, ∀ z₀ ∈ D₀, ∃ δ > 0, ∃ r > 0, ∃ K : ℝ≥0,
        ∀ t ∈ Icc t₀ a ∩ Metric.ball t₀' δ, LipschitzOnWith K (g t) (Metric.ball z₀ r)))
    (hfg : ∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, f t z ≤ g t z)
    (hmono :
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        f t z ≤ f t w) ∨
      (∀ t ∈ Icc t₀ a, ∀ z ∈ D₀, ∀ w ∈ D₀,
        (∀ i : Fin n, i.1 + 1 < n → z i ≤ w i) →
        z ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = w ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ →
        g t z ≤ g t w)) :
    ∀ t ∈ Icc t₀ a, ψ t ≤ Ψ t := by
  rcases hlip with hf_lip | hg_lip
  · obtain ⟨ε₀, C, hε₀, hC, hpert⟩ :=
      exists_perturbed_highOrderODESolOn hn hta hD₀ hψ hψ_mem hf_cont hf_lip
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_gt
    · have hψ0 : ψ t₀ = y₀ ⟨0, hn⟩ := by
        simpa only [iteratedDerivWithin_zero] using hψ.init ⟨0, hn⟩
      have hΨ0 : Ψ t₀ = y₀ ⟨0, hn⟩ := by
        simpa only [iteratedDerivWithin_zero] using hΨ.init ⟨0, hn⟩
      rw [hψ0, hΨ0]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let ε : ℝ := min ε₀ (η / (C + 1))
    have hε_pos : 0 < ε := lt_min hε₀ (div_pos hη (by linarith))
    obtain ⟨ψε, hψε_sol, hψε_mem, _, hψε_dist, _⟩ :=
      hpert (-ε) (by rw [abs_neg, abs_of_pos hε_pos]; exact min_le_left _ _)
    have hlt := highOrder_strict_comparison hn hta hψε_sol hΨ hψε_mem hΨ_mem
      (fun s hs z hz ↦ by linarith [hfg s hs z hz])
      (hmono.imp (fun hf s hs z hz w hw hc hl ↦ add_le_add_left (hf s hs z hz w hw hc hl) (-ε))
        id)
      t ⟨ht_gt, ht.2⟩
    have hdist := hψε_dist t ht
    rw [abs_neg, abs_of_pos hε_pos] at hdist
    linarith [(abs_le.mp hdist).1, min_mul_le_of_div_add_one hC hη.le (ε₀ := ε₀)]
  · have hzψ_cont :=
      continuousOn_companionVec hta (hψ.contDiffOn.of_le (Nat.cast_le.mpr (Nat.sub_le n 1)))
    exact highOrder_le_comparison_integral hn hta hD₀
      (hψ.to_isHighOrderIntegralSolOn hn hta.le
        (hf_cont.comp (continuousOn_id.prodMk hzψ_cont) fun t ht ↦ ⟨ht, hψ_mem t ht⟩))
      hΨ hψ_mem hΨ_mem hg_cont hg_lip hfg hmono

end PerturbedAndWeak

/-! ## 4. Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive second-order strict comparison witness on `[0, 1]`.**
Comparing `x'' = x` (`ψ = 0`) against `x'' = x + 1` (`Ψ(t) = cosh t - 1`) with initial jet
`(0, 0)` gives `ψ 0 = Ψ 0` and `ψ t < Ψ t` for every `t ∈ (0, 1]`. -/
theorem exists_highOrder_comparison_witness :
    ∃ (f g : ℝ → (Fin 2 → ℝ) → ℝ) (ψ Ψ : ℝ → ℝ),
      IsHighOrderODESolOn 2 f 0 1 0 ψ ∧
      IsHighOrderODESolOn 2 g 0 1 0 Ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, f t z < g t z) ∧
      ψ 0 = Ψ 0 ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ψ t < Ψ t := by
  let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ z ↦ z 0
  let g : ℝ → (Fin 2 → ℝ) → ℝ := fun _ z ↦ z 0 + 1
  let ψ : ℝ → ℝ := fun _ ↦ 0
  let Ψ : ℝ → ℝ := fun t ↦ Real.cosh t - 1
  have hΨ_d1 : deriv Ψ = Real.sinh := funext fun t ↦ by
    simpa only [Ψ] using ((Real.hasDerivAt_cosh t).sub_const 1).deriv
  have hΨ_d2 : ∀ t, iteratedDeriv 2 Ψ t = Real.cosh t := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hΨ_d1]
    exact (Real.hasDerivAt_sinh t).deriv
  have hψ_sol : IsHighOrderODESolOn 2 f 0 1 0 ψ :=
    isHighOrderODESolOn_of_contDiff zero_lt_one contDiff_const
      (fun i ↦ by fin_cases i <;> simp [ψ]) (fun _ _ ↦ by simp [f, ψ])
  have hΨ_sol : IsHighOrderODESolOn 2 g 0 1 0 Ψ :=
    isHighOrderODESolOn_of_contDiff zero_lt_one (Real.contDiff_cosh.sub contDiff_const)
      (fun i ↦ by fin_cases i <;> simp [Ψ, iteratedDeriv_one])
      (fun t _ ↦ by simp [g, hΨ_d2 t, Ψ])
  have hfg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z, f t z < g t z := fun _ _ z ↦ lt_add_one (z 0)
  have hmono : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ (Set.univ : Set (Fin 2 → ℝ)),
      ∀ w ∈ (Set.univ : Set (Fin 2 → ℝ)),
      (∀ i : Fin 2, i.1 + 1 < 2 → z i ≤ w i) → z ⟨1, by omega⟩ = w ⟨1, by omega⟩ →
      f t z ≤ f t w := fun _ _ z _ w _ hc _ ↦ hc 0 (by omega)
  exact ⟨f, g, ψ, Ψ, hψ_sol, hΨ_sol, hfg, by simp [ψ, Ψ],
    highOrder_strict_comparison (n := 2) (by omega) zero_lt_one hψ_sol hΨ_sol
      (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) (fun t ht z _ ↦ hfg t ht z)
      (Or.inl hmono)⟩

/-- **Sharpness of weak comparison and initial-endpoint equality on `[0, 1]`.**
Under `f(t, z) = 0 ≤ (max (z 0) 0)^2 = g(t, z)` (strictly separated on `{z | z 0 > 0}`,
monotone in `z 0`, and locally Lipschitz), both `ψ = 0` and `Ψ = 0` solve the second-order ODEs
with `ψ 1 = Ψ 1`, showing weak comparison cannot be upgraded to `<` on `(t₀, a]`. -/
theorem exists_highOrder_comparison_endpoint_eq :
    ∃ (f g : ℝ → (Fin 2 → ℝ) → ℝ) (ψ Ψ : ℝ → ℝ),
      IsHighOrderODESolOn 2 f 0 1 0 ψ ∧
      IsHighOrderODESolOn 2 g 0 1 0 Ψ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, f t z ≤ g t z) ∧
      (∃ z : Fin 2 → ℝ, f 0 z < g 0 z) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z w : Fin 2 → ℝ, z 0 ≤ w 0 → g t z ≤ g t w) ∧
      ψ 1 = Ψ 1 := by
  let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ _ ↦ 0
  let g : ℝ → (Fin 2 → ℝ) → ℝ := fun _ z ↦ (max (z 0) 0) ^ 2
  let ψ : ℝ → ℝ := fun _ ↦ 0
  refine ⟨f, g, ψ, ψ,
    isHighOrderODESolOn_of_contDiff zero_lt_one contDiff_const
      (fun i ↦ by fin_cases i <;> simp [ψ]) (fun _ _ ↦ by simp [f, ψ]),
    isHighOrderODESolOn_of_contDiff zero_lt_one contDiff_const
      (fun i ↦ by fin_cases i <;> simp [ψ]) (fun _ _ ↦ by simp [g, ψ]),
    fun _ _ _ ↦ sq_nonneg _, ⟨fun _ ↦ 1, by norm_num [f, g]⟩,
    fun _ _ z w hzw ↦ pow_le_pow_left₀ (le_max_right _ _) (max_le_max hzw le_rfl) 2, rfl⟩

/-- **Sharpness counterexample without monotonicity in `z₀, ..., z_{n-2}`.**
For `n = 2`, `f(t, z₀, z₁) = -4 z₀` and `g(t, z₀, z₁) = -4 z₀ + 4 + 3 cos t` satisfy
`f(t, z) + 1 ≤ g(t, z)` everywhere on `[0, π] × ℝ²` (uniform strict separation, smooth, globally
Lipschitz), yet `ψ(t) = 0` and `Ψ(t) = 1 + cos t - 2 cos(2t)` share initial jet `(0, 0)` at `0`
while `Ψ(π) = -2 < 0 = ψ(π)`. -/
theorem exists_highOrder_comparison_nonmonotone_counterexample :
    ∃ (f g : ℝ → (Fin 2 → ℝ) → ℝ) (ψ Ψ : ℝ → ℝ),
      IsHighOrderODESolOn 2 f 0 Real.pi 0 ψ ∧
      IsHighOrderODESolOn 2 g 0 Real.pi 0 Ψ ∧
      (∀ t ∈ Icc (0 : ℝ) Real.pi, ∀ z, f t z + 1 ≤ g t z) ∧
      Ψ Real.pi < ψ Real.pi := by
  let f : ℝ → (Fin 2 → ℝ) → ℝ := fun _ z ↦ -4 * z 0
  let g : ℝ → (Fin 2 → ℝ) → ℝ := fun t z ↦ -4 * z 0 + (4 + 3 * Real.cos t)
  let ψ : ℝ → ℝ := fun _ ↦ 0
  let Ψ : ℝ → ℝ := fun t ↦ 1 + Real.cos t - 2 * Real.cos (2 * t)
  have hΨ_cd : ContDiff ℝ 2 Ψ := (contDiff_const.add Real.contDiff_cos).sub
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))
  have hΨ_d1 : deriv Ψ = fun t ↦ -Real.sin t + 4 * Real.sin (2 * t) := funext fun t ↦ by
    have hd1 := (hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_cos t)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hd2 := ((Real.hasDerivAt_cos (2 * t)).comp t h2).const_mul 2
    exact ((hd1.sub hd2).congr_deriv (by ring)).deriv
  have hΨ_d2 : ∀ t, iteratedDeriv 2 Ψ t = -Real.cos t + 8 * Real.cos (2 * t) := fun t ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hΨ_d1]
    have hd1 := (Real.hasDerivAt_sin t).neg
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    have hd2 := ((Real.hasDerivAt_sin (2 * t)).comp t h2).const_mul 4
    exact ((hd1.add hd2).congr_deriv (by ring)).deriv
  refine ⟨f, g, ψ, Ψ,
    isHighOrderODESolOn_of_contDiff Real.pi_pos contDiff_const
      (fun i ↦ by fin_cases i <;> simp [ψ]) (fun _ _ ↦ by simp [f, ψ]),
    isHighOrderODESolOn_of_contDiff Real.pi_pos hΨ_cd
      (fun i ↦ by fin_cases i <;> simp [Ψ, iteratedDeriv_one, hΨ_d1]; norm_num)
      (fun t _ ↦ by simp [g, hΨ_d2 t, Ψ]; ring),
    fun t _ _ ↦ by dsimp [f, g]; linarith [Real.neg_one_le_cos t], ?_⟩
  dsimp [ψ, Ψ]
  rw [Real.cos_pi, Real.cos_two_pi]
  norm_num

end Witnesses

end ODE

end
