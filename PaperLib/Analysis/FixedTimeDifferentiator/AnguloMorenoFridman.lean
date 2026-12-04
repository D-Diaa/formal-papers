/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.Defs

import PaperLib.Analysis.FixedTimeDifferentiator.PostStageAccuracy
import PaperLib.Analysis.FixedTimeDifferentiator.PreStageCompression
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Angulo–Moreno–Fridman Uniform Arbitrary-Order Differentiator

Complete proof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
Angulo–Moreno–Fridman arbitrary-order uniform Filippov differentiator theorem, its noisy and
noiseless corollaries, and base-case and hypothesis-sharpness witnesses in `ODE`:

1. **Uniform arbitrary-order differentiator theorem**
   (`ODE.anguloMorenoFridman_uniform_differentiator`):
   for every order `m ≥ 1`, top-derivative Lipschitz bound `L ≥ 0`, and Hurwitz observer gain
   vector `k : Fin m → ℝ`, there exist a homogeneity degree threshold `αBar > 0` and positive
   sliding-mode gains `κ : Fin m → ℝ` with `κ_{m-1} > L` such that for every `α ∈ (0, αBar)` and
   switching time `Tu > 0`, global forward Filippov solutions exist from every initial state `z₀`
   and achieve initial-state-independent optimal noisy derivative-estimation bounds
   `|z t i - y^(i)(t)| ≤ c i * η ^ ((m - i) / m)` after `tConv η > Tu`.
2. **Almost-everywhere noisy, smooth $C^m$, and noiseless fixed-time corollaries**
   (`ODE.isUniformDifferentiatorSol_congr_ae`,
   `ODE.anguloMorenoFridman_lipschitz_ae_noisy`,
   `ODE.anguloMorenoFridman_lipschitz_ae_noiseless`,
   `ODE.anguloMorenoFridman_contDiff_noisy`,
   `ODE.anguloMorenoFridman_noiseless_exact`):
   almost-everywhere measurement congruence on `[0, ∞)`, extension to almost-everywhere bounded
   measurable noise on `[0, ∞)`, global boundedness of all differentiation errors on `[0, ∞)`,
   global observer-state boundedness and ultimate state bounds whenever the true derivative jet is
   bounded on `[0, ∞)`, smooth `C^m` signal specialization, and uniform exact fixed-time
   convergence `z t i = y^(i)(t)` in the noiseless regime.
3. **Constant-signal invariance and ramp unboundedness witnesses**
   (`ODE.isUniformDifferentiatorSol_signalJet_const`,
   `ODE.not_bddAbove_state_of_ramp_exact_convergence`):
   global exact invariance of constant-signal derivative jets across the entire horizon `[0, ∞)`
   (including `[0, Tu]`), and unboundedness of the observer state on `[0, ∞)` along the admissible
   ramp `y(t) = t` (`m ≥ 2`), proving sharpness of the bounded-jet hypothesis for global
   observer-state boundedness.

## Main declarations

- `ODE.anguloMorenoFridman_uniform_differentiator`.
- `ODE.isUniformDifferentiatorSol_congr_ae`,
  `ODE.anguloMorenoFridman_lipschitz_ae_noisy`,
  `ODE.anguloMorenoFridman_lipschitz_ae_noiseless`,
  `ODE.anguloMorenoFridman_contDiff_noisy`,
  `ODE.anguloMorenoFridman_noiseless_exact`.
- `ODE.isUniformDifferentiatorSol_signalJet_const`,
  `ODE.not_bddAbove_state_of_ramp_exact_convergence`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace ODE

open PaperLib.ODE

/-! ## 1. Uniform Arbitrary-Order Differentiator Theorem -/

section UniformDifferentiator

/-- **Angulo–Moreno–Fridman Uniform Arbitrary-Order Differentiator Theorem**
(Angulo–Moreno–Fridman 2013, *Automatica* 49(8), 2489–2495; building on Levant 2003, *Int. J.
Control* 76(9–10), 924–941, and Andrieu–Praly–Astolfi 2008, *SIAM J. Control Optim.* 47(4),
1814–1850): for every order `m ≥ 1`, top-derivative Lipschitz bound `L ≥ 0`, and Hurwitz observer
gain vector `k : Fin m → ℝ`, there exist a homogeneity threshold `αBar > 0` and positive
sliding-mode gains `κ : Fin m → ℝ` with `L < κ ⟨m - 1, _⟩` such that for every `0 < α < αBar` and
every switching instant `0 < Tu`, there exist constants `c : Fin m → ℝ` (`0 < c i`) and a
convergence-time map `tConv : ℝ → ℝ` (`Tu < tConv η` for `0 ≤ η`) for which every `C^{m-1}` signal
`y` with `L`-Lipschitz `(m - 1)`-th derivative and every measurable noise `n` bounded by `η ≥ 0` on
`[0, ∞)` admit global forward Filippov differentiator solutions from every `z₀ : Fin m → ℝ`, and
every such solution satisfies `|z t i - y^(i)(t)| ≤ c i * η ^ ((m - i) / m)` for all
`t ≥ tConv η`. -/
theorem anguloMorenoFridman_uniform_differentiator
    (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {k : Fin m → ℝ} (hk : IsHurwitzObserverGains k) :
    ∃ (αBar : ℝ) (κ : Fin m → ℝ),
      0 < αBar ∧ (∀ i : Fin m, 0 < κ i) ∧ L < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      ∀ {α Tu : ℝ}, 0 < α → α < αBar → 0 < Tu →
        ∃ (c : Fin m → ℝ) (tConv : ℝ → ℝ),
          (∀ i : Fin m, 0 < c i) ∧
          (∀ η : ℝ, 0 ≤ η → Tu < tConv η) ∧
          ∀ {y n : ℝ → ℝ} {η : ℝ},
            ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y →
            LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y) →
            Measurable n →
            0 ≤ η →
            (∀ t ≥ 0, |n t| ≤ η) →
            (∀ z₀ : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ,
              z 0 = z₀ ∧
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z) ∧
            (∀ z : ℝ → Fin m → ℝ,
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z →
              ∀ t ≥ tConv η, ∀ i : Fin m,
                |z t i - iteratedDeriv i.val y t| ≤
                  c i * η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ))) := by
  obtain ⟨αBar, hαBar, hPre⟩ := exists_preStageAlphaBar_and_compression m hm hL hk
  obtain ⟨κ, c, hκ_pos, hLκ, hc_pos, hPost⟩ := exists_postStageSolFrom_and_accuracy m hm hL
  refine ⟨αBar, κ, hαBar, hκ_pos, hLκ, fun {α Tu} hα0 hαBar' hTu ↦ ?_⟩
  obtain ⟨rSwitch, _, hPreSol⟩ := hPre hα0 hαBar' hTu
  obtain ⟨tConv, htConv, hPostSol⟩ := hPost α hTu rSwitch
  refine ⟨c, tConv, hc_pos, htConv, fun {y n η} hy_cd hy_lip hn_meas hη hn_bdd ↦ ?_⟩
  let yHat : ℝ → ℝ := fun t ↦ y t + n t
  let F := uniformDifferentiatorField m Tu α κ k yHat
  have hPreInst := hPreSol κ hy_cd hy_lip hn_meas hη hn_bdd
  have hPostInst := hPostSol k hy_cd hy_lip hn_meas hη hn_bdd
  refine ⟨fun z₀ ↦ ?_, fun z hz t ht i ↦ ?_⟩
  · obtain ⟨z₁, hz₁_0, hz₁_sol⟩ := hPreInst.1 z₀
    obtain ⟨z₂, hz₂_Tu, hz₂_sol⟩ := hPostInst.1 (z₁ Tu)
    rw [isNonautDiffInclusionSolFrom_iff] at hz₂_sol
    let z : ℝ → Fin m → ℝ := fun t ↦ if t ≤ Tu then z₁ t else z₂ t
    have hz_le : ∀ t ≤ Tu, z t = z₁ t := fun t ht ↦ ite_eq_left ht
    have hz_ge : ∀ t ≥ Tu, z t = z₂ t := fun t ht ↦
      ht.eq_or_lt.elim (fun h ↦ by simp [z, ← h, hz₂_Tu]) fun h ↦ ite_eq_right (not_le_of_gt h)
    have hz_cont : ContinuousOn z (Set.Ici 0) := by
      have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 Tu ∪ Set.Ici Tu := by
        ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc]
        exact ⟨fun ht ↦ (le_total t Tu).imp (fun h ↦ ⟨ht, h⟩) id,
          fun h ↦ h.elim And.left hTu.le.trans⟩
      rw [hunion]
      exact ContinuousOn.union_of_isClosed
        ((hz₁_sol.isAbsolutelyContinuousOn.continuousOn hTu.le).congr fun t ht ↦ hz_le t ht.2)
        (hz₂_sol.1.congr fun t ht ↦ hz_ge t ht) isClosed_Icc isClosed_Ici
    refine ⟨z, by rw [hz_le 0 hTu.le, hz₁_0], ?_⟩
    rw [isUniformDifferentiatorSol_iff, isNonautDiffInclusionSolFrom_iff]
    refine ⟨hz_cont, fun T hT ↦ ?_⟩
    rcases le_or_gt T Tu with hTTu | hTuT
    · obtain ⟨v, hv, hrep, hae⟩ :=
        isNonautDiffInclusionSolOn_iff.mp (hz₁_sol.mono le_rfl hT.le hTTu)
      refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, fun s hs ↦ ?_,
        (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun s ⟨h1, h2⟩ ↦
          by rwa [hz_le s (h2.2.trans hTTu)]⟩
      rw [hz_le s (hs.2.trans hTTu), hz_le 0 hTu.le]; exact hrep s hs
    · exact hz₁_sol.concat hTu.le hTuT.le (hz₂_sol.2 T hTuT) hz₂_Tu
  · rw [isUniformDifferentiatorSol_iff, isNonautDiffInclusionSolFrom_iff] at hz
    have hbox : ∀ j : Fin m, |z Tu j - iteratedDeriv j.val y Tu| ≤ rSwitch η j :=
      hPreInst.2 z (hz.2 Tu hTu)
    have hz_post : IsNonautDiffInclusionSolFrom F Tu z :=
      isNonautDiffInclusionSolFrom_iff.mpr
        ⟨hz.1.mono (Set.Ici_subset_Ici.mpr hTu.le),
         fun T hT ↦ (hz.2 T (hTu.trans hT)).mono hTu.le hT.le le_rfl⟩
    exact hPostInst.2 z hz_post hbox t ht i

end UniformDifferentiator

/-! ## 2. Measurement Congruence and Noisy / Noiseless Corollaries -/

section Helpers

/-- Global forward Filippov solutions of `ODE.IsUniformDifferentiatorSol` depend only on the
almost-everywhere equivalence class of the measured signal `yHat` on `[0, ∞)`. -/
theorem isUniformDifferentiatorSol_congr_ae {m : ℕ} {Tu α : ℝ} {κ k : Fin m → ℝ}
    {yHat₁ yHat₂ : ℝ → ℝ} {z : ℝ → Fin m → ℝ}
    (hae : yHat₁ =ᵐ[volume.restrict (Set.Ici 0)] yHat₂) :
    IsUniformDifferentiatorSol m Tu α κ k yHat₁ z ↔
      IsUniformDifferentiatorSol m Tu α κ k yHat₂ z := by
  have aux : ∀ {u₁ u₂ : ℝ → ℝ}, u₁ =ᵐ[volume.restrict (Set.Ici 0)] u₂ →
      IsUniformDifferentiatorSol m Tu α κ k u₁ z →
      IsUniformDifferentiatorSol m Tu α κ k u₂ z := fun {u₁ u₂} h₁₂ hsol ↦ by
    rw [isUniformDifferentiatorSol_iff, isNonautDiffInclusionSolFrom_iff] at hsol ⊢
    refine ⟨hsol.1, fun T hT ↦ ?_⟩
    obtain ⟨v, hv_int, hrep, hv_mem⟩ := isNonautDiffInclusionSolOn_iff.mp (hsol.2 T hT)
    refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, ?_⟩
    have hsub : u₁ =ᵐ[volume.restrict (Set.Icc 0 T)] u₂ :=
      ae_restrict_of_ae_restrict_of_subset Set.Icc_subset_Ici_self h₁₂
    filter_upwards [hv_mem, hsub] with t hmem heq
    rw [mem_uniformDifferentiatorField_iff] at hmem ⊢
    simpa only [heq] using hmem
  exact ⟨aux hae, aux hae.symm⟩

private lemma bddAbove_range_Ici_of_continuousOn_le {g : ℝ → ℝ} {T M : ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) (hM : ∀ t ≥ T, g t ≤ M) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ g t) := by
  obtain ⟨M₀, hM₀⟩ :=
    isCompact_Icc.bddAbove_image (hg.mono (Set.Icc_subset_Ici_self : Set.Icc 0 T ⊆ Set.Ici 0))
  refine ⟨max M₀ M, ?_⟩
  rintro _ ⟨⟨t, ht0⟩, rfl⟩
  rcases le_or_gt t T with htT | htT
  · exact (hM₀ ⟨t, ⟨ht0, htT⟩, rfl⟩).trans (le_max_left M₀ M)
  · exact (hM t htT.le).trans (le_max_right M₀ M)

private lemma bddAbove_abs_of_bddAbove_sub_and_target {u w : ℝ → ℝ}
    (herr : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |u t - w t|))
    (hw : BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |w t|)) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |u t|) := by
  obtain ⟨E, hE⟩ := herr
  obtain ⟨B, hB⟩ := hw
  refine ⟨E + B, ?_⟩
  rintro _ ⟨t, rfl⟩
  calc |u t| = |(u t - w t) + w t| := by ring_nf
    _ ≤ |u t - w t| + |w t| := abs_add_le _ _
    _ ≤ E + B := add_le_add (hE ⟨t, rfl⟩) (hB ⟨t, rfl⟩)

private lemma bddAbove_error_of_sol {m : ℕ} (hm : 1 ≤ m) {Tu α : ℝ} {κ k : Fin m → ℝ}
    {y yHat : ℝ → ℝ} {z : ℝ → Fin m → ℝ} {T : ℝ} {M : Fin m → ℝ}
    (hy_cd : ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y)
    (hz : IsUniformDifferentiatorSol m Tu α κ k yHat z)
    (hacc : ∀ t ≥ T, ∀ i : Fin m, |z t i - iteratedDeriv i.val y t| ≤ M i)
    (i : Fin m) :
    BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |z t i - iteratedDeriv i.val y t|) := by
  have hcont_z : ContinuousOn (fun t : ℝ ↦ z t i) (Set.Ici 0) :=
    (continuous_apply i).comp_continuousOn hz.continuousOn
  have hcont_y : Continuous (fun t : ℝ ↦ iteratedDeriv i.val y t) :=
    hy_cd.continuous_iteratedDeriv i.val (by exact_mod_cast (by omega : i.val ≤ m - 1))
  exact bddAbove_range_Ici_of_continuousOn_le (hcont_z.sub hcont_y.continuousOn).abs
    fun t ht ↦ hacc t ht i

end Helpers

section Corollaries

/-- **Bounded-jet and almost-everywhere noisy corollary for $C^{m-1, 1}_L$ signals**: under the
hypotheses of `ODE.anguloMorenoFridman_uniform_differentiator`, if `n` is measurable and satisfies
`|n t| ≤ η` almost everywhere on `[0, ∞)` (`0 ≤ η`), then global Filippov solutions exist from
every `z₀`, all differentiation errors are globally bounded on `[0, ∞)`, boundedness of the true
jet yields global observer-state boundedness and explicit ultimate bounds
`|z t i| ≤ B i + c i * η ^ ((m - i) / m)` for `t ≥ tConv η`, and the optimal noisy accuracy bound
holds on `[tConv η, ∞)`. -/
theorem anguloMorenoFridman_lipschitz_ae_noisy
    (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {k : Fin m → ℝ} (hk : IsHurwitzObserverGains k) :
    ∃ (αBar : ℝ) (κ : Fin m → ℝ),
      0 < αBar ∧ (∀ i : Fin m, 0 < κ i) ∧ L < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      ∀ {α Tu : ℝ}, 0 < α → α < αBar → 0 < Tu →
        ∃ (c : Fin m → ℝ) (tConv : ℝ → ℝ),
          (∀ i : Fin m, 0 < c i) ∧
          (∀ η : ℝ, 0 ≤ η → Tu < tConv η) ∧
          ∀ {y n : ℝ → ℝ} {η : ℝ},
            ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y →
            LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y) →
            Measurable n →
            0 ≤ η →
            (∀ᵐ t ∂(volume.restrict (Set.Ici 0)), |n t| ≤ η) →
            (∀ z₀ : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ,
              z 0 = z₀ ∧
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z) ∧
            (∀ z : ℝ → Fin m → ℝ,
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z →
              (∀ i : Fin m,
                BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
                  |z t i - iteratedDeriv i.val y t|)) ∧
              ((∀ i : Fin m,
                BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
                  |iteratedDeriv i.val y t|)) →
                ∀ i : Fin m,
                  BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |z t i|)) ∧
              (∀ {B : Fin m → ℝ},
                (∀ t ≥ 0, ∀ i : Fin m, |iteratedDeriv i.val y t| ≤ B i) →
                ∀ t ≥ tConv η, ∀ i : Fin m,
                  |z t i| ≤ B i + c i * η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ))) ∧
              (∀ t ≥ tConv η, ∀ i : Fin m,
                |z t i - iteratedDeriv i.val y t| ≤
                  c i * η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ)))) := by
  obtain ⟨αBar, κ, hαBar, hκ_pos, hLκ, hmain⟩ :=
    anguloMorenoFridman_uniform_differentiator m hm hL hk
  refine ⟨αBar, κ, hαBar, hκ_pos, hLκ, fun {α Tu} hα0 hαBar' hTu ↦ ?_⟩
  obtain ⟨c, tConv, hc_pos, htConv, hsol_acc⟩ := hmain hα0 hαBar' hTu
  refine ⟨c, tConv, hc_pos, htConv, fun {y n η} hy_cd hy_lip hn hη hae_n ↦ ?_⟩
  let nClamp : ℝ → ℝ := fun t ↦ if |n t| ≤ η then n t else 0
  have hnClamp_meas : Measurable nClamp :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hn) measurable_const) hn
      measurable_const
  have hnClamp_le : ∀ t ≥ 0, |nClamp t| ≤ η := fun t _ ↦ by
    dsimp only [nClamp]
    split_ifs with h
    · exact h
    · rw [abs_zero]; exact hη
  have hae_eq : (fun t ↦ y t + n t) =ᵐ[volume.restrict (Set.Ici 0)]
      fun t ↦ y t + nClamp t := by
    filter_upwards [hae_n] with t ht
    simp only [nClamp, ite_eq_left ht]
  obtain ⟨hex, hacc⟩ := hsol_acc hy_cd hy_lip hnClamp_meas hη hnClamp_le
  have htConv_nn : 0 ≤ tConv η := (hTu.trans (htConv η hη)).le
  refine ⟨fun z₀ ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨z, hz0, hz_sol⟩ := hex z₀
    exact ⟨z, hz0, (isUniformDifferentiatorSol_congr_ae hae_eq).mpr hz_sol⟩
  · have hz' : IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + nClamp t) z :=
      (isUniformDifferentiatorSol_congr_ae hae_eq).mp hz
    have hacc_z := hacc z hz'
    have herr_bdd : ∀ i : Fin m,
        BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |z t i - iteratedDeriv i.val y t|) :=
      bddAbove_error_of_sol hm hy_cd hz hacc_z
    refine ⟨herr_bdd, fun hjet_bdd i ↦
      bddAbove_abs_of_bddAbove_sub_and_target (u := fun s ↦ z s i) (herr_bdd i) (hjet_bdd i),
      fun {B} hB t ht i ↦ ?_, hacc_z⟩
    calc |z t i| = |iteratedDeriv i.val y t + (z t i - iteratedDeriv i.val y t)| := by ring_nf
      _ ≤ |iteratedDeriv i.val y t| + |z t i - iteratedDeriv i.val y t| := abs_add_le _ _
      _ ≤ B i + c i * η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ)) :=
          add_le_add (hB t (htConv_nn.trans ht) i) (hacc_z t ht i)

/-- **Almost-everywhere noiseless exact convergence for $C^{m-1, 1}_L$ signals**: if `n` is
measurable and vanishes almost everywhere on `[0, ∞)`, every global forward Filippov solution
converges exactly to the true derivative jet by time `T₁ > Tu` independently of `y` and `z₀`. -/
theorem anguloMorenoFridman_lipschitz_ae_noiseless
    (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {k : Fin m → ℝ} (hk : IsHurwitzObserverGains k) :
    ∃ (αBar : ℝ) (κ : Fin m → ℝ),
      0 < αBar ∧ (∀ i : Fin m, 0 < κ i) ∧ L < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      ∀ {α Tu : ℝ}, 0 < α → α < αBar → 0 < Tu →
        ∃ T₁ : ℝ, Tu < T₁ ∧
          ∀ {y n : ℝ → ℝ},
            ContDiff ℝ ((m - 1 : ℕ) : WithTop ℕ∞) y →
            LipschitzWith L.toNNReal (iteratedDeriv (m - 1) y) →
            Measurable n →
            (∀ᵐ t ∂(volume.restrict (Set.Ici 0)), n t = 0) →
            (∀ z₀ : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ,
              z 0 = z₀ ∧
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z) ∧
            (∀ z : ℝ → Fin m → ℝ,
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z →
              ∀ t ≥ T₁, ∀ i : Fin m, z t i = iteratedDeriv i.val y t) := by
  obtain ⟨αBar, κ, hαBar, hκ_pos, hLκ, hmain⟩ :=
    anguloMorenoFridman_lipschitz_ae_noisy m hm hL hk
  refine ⟨αBar, κ, hαBar, hκ_pos, hLκ, fun {α Tu} hα0 hαBar' hTu ↦ ?_⟩
  obtain ⟨c, tConv, _, htConv, hsol⟩ := hmain hα0 hαBar' hTu
  refine ⟨tConv 0, htConv 0 le_rfl, fun {y n} hy_cd hy_lip hn hae0 ↦ ?_⟩
  have hae_le : ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), |n t| ≤ 0 := by
    filter_upwards [hae0] with t ht; simp [ht]
  obtain ⟨hex, hacc⟩ := hsol hy_cd hy_lip hn le_rfl hae_le
  refine ⟨hex, fun z hz t ht i ↦ ?_⟩
  have hexp_pos : 0 < ((m - i.val : ℕ) : ℝ) / (m : ℝ) := by
    have hsub_pos : 0 < m - i.val := Nat.sub_pos_of_lt i.isLt
    positivity
  have hle := (hacc z hz).2.2.2 t ht i
  rw [Real.zero_rpow hexp_pos.ne', mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- **Smooth $C^m$ noisy uniform differentiator corollary**: for `y` of class `C^m` with globally
bounded `m`-th derivative `|y^(m)(t)| ≤ L` and measurable noise `|n t| ≤ η` on `[0, ∞)`, global
Filippov solutions exist from every initial state `z₀`, all differentiation errors are globally
bounded on `[0, ∞)`, boundedness of the true derivative jet implies global boundedness of the
observer state on `[0, ∞)`, and the uniform `η ^ ((m - i) / m)` error bound holds on
`[tConv η, ∞)`. -/
theorem anguloMorenoFridman_contDiff_noisy
    (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {k : Fin m → ℝ} (hk : IsHurwitzObserverGains k) :
    ∃ (αBar : ℝ) (κ : Fin m → ℝ),
      0 < αBar ∧ (∀ i : Fin m, 0 < κ i) ∧ L < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      ∀ {α Tu : ℝ}, 0 < α → α < αBar → 0 < Tu →
        ∃ (c : Fin m → ℝ) (tConv : ℝ → ℝ),
          (∀ i : Fin m, 0 < c i) ∧
          (∀ η : ℝ, 0 ≤ η → Tu < tConv η) ∧
          ∀ {y n : ℝ → ℝ} {η : ℝ},
            ContDiff ℝ (m : WithTop ℕ∞) y →
            (∀ t : ℝ, |iteratedDeriv m y t| ≤ L) →
            Measurable n →
            0 ≤ η →
            (∀ t ≥ 0, |n t| ≤ η) →
            (∀ z₀ : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ,
              z 0 = z₀ ∧
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z) ∧
            (∀ z : ℝ → Fin m → ℝ,
              IsUniformDifferentiatorSol m Tu α κ k (fun t ↦ y t + n t) z →
              (∀ i : Fin m,
                BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
                  |z t i - iteratedDeriv i.val y t|)) ∧
              ((∀ i : Fin m,
                BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
                  |iteratedDeriv i.val y t|)) →
                ∀ i : Fin m,
                  BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |z t i|)) ∧
              (∀ t ≥ tConv η, ∀ i : Fin m,
                |z t i - iteratedDeriv i.val y t| ≤
                  c i * η ^ (((m - i.val : ℕ) : ℝ) / (m : ℝ)))) := by
  obtain ⟨αBar, κ, hαBar, hκ_pos, hLκ, hmain⟩ :=
    anguloMorenoFridman_lipschitz_ae_noisy m hm hL hk
  refine ⟨αBar, κ, hαBar, hκ_pos, hLκ, fun {α Tu} hα0 hαBar' hTu ↦ ?_⟩
  obtain ⟨c, tConv, hc_pos, htConv, hsol⟩ := hmain hα0 hαBar' hTu
  refine ⟨c, tConv, hc_pos, htConv, fun {y n η} hy hbdd hn hη hn_le ↦ ?_⟩
  obtain ⟨hy_cd, hy_lip⟩ := lipschitzWith_iteratedDeriv_sub_one_of_contDiff hm hy hL hbdd
  have hae_n : ∀ᵐ t ∂(volume.restrict (Set.Ici 0)), |n t| ≤ η :=
    (ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall hn_le)
  obtain ⟨hex, hacc⟩ := hsol hy_cd hy_lip hn hη hae_n
  exact ⟨hex, fun z hz ↦ ⟨(hacc z hz).1, (hacc z hz).2.1, (hacc z hz).2.2.2⟩⟩

/-- **Smooth $C^m$ noiseless exact fixed-time differentiator corollary**: for `1 ≤ m`, `0 ≤ L`, and
Hurwitz observer gains `k`, there exist `αBar > 0` and positive gains `κ` (`L < κ ⟨m - 1, _⟩`) such
that for every `0 < α < αBar` and `0 < Tu`, there exists a uniform convergence time `T₁ > Tu`
(independent of `y` and `z₀`) such that for every `C^m` signal `y` with `|y^(m)(t)| ≤ L`, global
Filippov solutions exist from every `z₀`, all differentiation errors (and observer states when the
true jet is bounded) are bounded on `[0, ∞)`, and `z t i = y^(i)(t)` holds identically for all
`t ≥ T₁` and `i : Fin m`. -/
theorem anguloMorenoFridman_noiseless_exact
    (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L)
    {k : Fin m → ℝ} (hk : IsHurwitzObserverGains k) :
    ∃ (αBar : ℝ) (κ : Fin m → ℝ),
      0 < αBar ∧ (∀ i : Fin m, 0 < κ i) ∧ L < κ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ∧
      ∀ {α Tu : ℝ}, 0 < α → α < αBar → 0 < Tu →
        ∃ T₁ : ℝ, Tu < T₁ ∧
          ∀ {y : ℝ → ℝ},
            ContDiff ℝ (m : WithTop ℕ∞) y →
            (∀ t : ℝ, |iteratedDeriv m y t| ≤ L) →
            (∀ z₀ : Fin m → ℝ, ∃ z : ℝ → Fin m → ℝ,
              z 0 = z₀ ∧ IsUniformDifferentiatorSol m Tu α κ k y z) ∧
            (∀ z : ℝ → Fin m → ℝ,
              IsUniformDifferentiatorSol m Tu α κ k y z →
              (∀ i : Fin m,
                BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
                  |z t i - iteratedDeriv i.val y t|)) ∧
              ((∀ i : Fin m,
                BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
                  |iteratedDeriv i.val y t|)) →
                ∀ i : Fin m,
                  BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦ |z t i|)) ∧
              (∀ t ≥ T₁, ∀ i : Fin m, z t i = iteratedDeriv i.val y t)) := by
  obtain ⟨αBar, κ, hαBar, hκ_pos, hLκ, hmain⟩ :=
    anguloMorenoFridman_contDiff_noisy m hm hL hk
  refine ⟨αBar, κ, hαBar, hκ_pos, hLκ, fun {α Tu} hα0 hαBar' hTu ↦ ?_⟩
  obtain ⟨c, tConv, _, htConv, hsol⟩ := hmain hα0 hαBar' hTu
  refine ⟨tConv 0, htConv 0 le_rfl, fun {y} hy hbdd ↦ ?_⟩
  have hzero : (fun t : ℝ ↦ y t + (0 : ℝ)) = y := funext fun t ↦ add_zero (y t)
  obtain ⟨hex, hprop⟩ :=
    hsol (n := fun _ ↦ 0) (η := 0) hy hbdd measurable_const le_rfl (fun _ _ ↦ by simp)
  rw [hzero] at hex hprop
  refine ⟨hex, fun z hz ↦ ?_⟩
  obtain ⟨herr, hstate, hacc⟩ := hprop z hz
  refine ⟨herr, hstate, fun t ht i ↦ ?_⟩
  have hexp_pos : 0 < ((m - i.val : ℕ) : ℝ) / (m : ℝ) := by
    have hsub_pos : 0 < m - i.val := Nat.sub_pos_of_lt i.isLt
    positivity
  have hle := hacc t ht i
  rw [Real.zero_rpow hexp_pos.ne', mul_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end Corollaries

/-! ## 3. Base Cases and Sharpness Counterexamples -/

section StandardAxiomsWitnesses

/-- **Global constant-signal invariance**: for every order `1 ≤ m`, parameters `Tu α : ℝ`, gain
vectors `κ k : Fin m → ℝ`, and constant amplitude `A : ℝ`, the true derivative jet
`ODE.signalJet m (fun _ ↦ A)` (`z t 0 = A` and `z t i = 0` for `i > 0`) is a global forward
Filippov solution `ODE.IsUniformDifferentiatorSol` on ALL of `[0, ∞)` (including the pre-switching
interval `[0, Tu]`), matching `iteratedDeriv i.val (fun _ ↦ A) t` identically. -/
theorem isUniformDifferentiatorSol_signalJet_const
    {m : ℕ} (hm : 1 ≤ m) (Tu α : ℝ) (κ k : Fin m → ℝ) (A : ℝ) :
    IsUniformDifferentiatorSol m Tu α κ k (fun _ ↦ A) (signalJet m (fun _ ↦ A)) ∧
      (∀ t : ℝ, signalJet m (fun _ ↦ A) t ⟨0, hm⟩ = A) ∧
      (∀ t : ℝ, ∀ i : Fin m, 0 < i.val → signalJet m (fun _ ↦ A) t i = 0) ∧
      (∀ t ≥ 0, ∀ i : Fin m,
        signalJet m (fun _ ↦ A) t i = iteratedDeriv i.val (fun _ ↦ A) t) := by
  have hjet0 : ∀ t : ℝ, signalJet m (fun _ ↦ A) t ⟨0, hm⟩ = A := fun t ↦ by
    simp [signalJet_apply, iteratedDeriv_zero]
  have hjet_pos : ∀ t : ℝ, ∀ i : Fin m, 0 < i.val → signalJet m (fun _ ↦ A) t i = 0 :=
    fun t i hi ↦ by
      rw [signalJet_apply]
      obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [hp, iteratedDeriv_succ', deriv_const']
      simp
  have hconst : ∀ t : ℝ, signalJet m (fun _ ↦ A) t = signalJet m (fun _ ↦ A) 0 := fun t ↦ by
    ext i
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0
      rw [hi, hjet0 t, hjet0 0]
    · rw [hjet_pos t i hipos, hjet_pos 0 i hipos]
  refine ⟨?_, hjet0, hjet_pos, fun _ _ _ ↦ rfl⟩
  rw [isUniformDifferentiatorSol_iff, isNonautDiffInclusionSolFrom_iff]
  refine ⟨(continuous_signalJet hm contDiff_const).continuousOn, fun T _ ↦ ?_⟩
  refine isNonautDiffInclusionSolOn_iff.mpr
    ⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ ?_, ?_⟩
  · rw [intervalIntegral.integral_zero, add_zero, hconst t]
  · refine Filter.Eventually.of_forall fun t ↦ mem_uniformDifferentiatorField_iff.mpr fun i ↦ ?_
    have he1 : signalJet m (fun _ ↦ A) t ⟨0, i.pos⟩ - A = 0 := by
      have h0 : (⟨0, i.pos⟩ : Fin m) = ⟨0, hm⟩ := rfl
      rw [h0, hjet0 t, sub_self]
    dsimp only
    rw [he1]
    by_cases h : i.val + 1 < m
    · simp only [dite_eq_left h, Pi.zero_apply, signedRpow_zero_right, mul_zero, sub_self,
        zero_add]
      exact (hjet_pos t ⟨i.val + 1, h⟩ (Nat.succ_pos _)).symm
    · simp only [dite_eq_right h, Pi.zero_apply, signedRpow_zero_right, mul_zero, sub_zero]
      exact ⟨0, by simpa only [scalarSgn_zero] using scalarSgn_mem_setValuedSgn 0, by ring⟩

/-- **Sharpness of the bounded-jet hypothesis for global observer-state boundedness**: for every
order `2 ≤ m`, bound `0 ≤ L`, and convergence time `T₁ : ℝ`, the linear ramp `y := fun t : ℝ ↦ t`
belongs to `C^m(ℝ)` with `|iteratedDeriv m y t| = 0 ≤ L` everywhere, yet every trajectory
`z : ℝ → Fin m → ℝ` converging to the true derivative jet on `[T₁, ∞)` has unbounded first
coordinate `|z t 0|` on `[0, ∞)`. -/
theorem not_bddAbove_state_of_ramp_exact_convergence
    {m : ℕ} (hm : 2 ≤ m) {L : ℝ} (hL : 0 ≤ L) (T₁ : ℝ) :
    ContDiff ℝ (m : WithTop ℕ∞) (fun t : ℝ ↦ t) ∧
      (∀ t : ℝ, |iteratedDeriv m (fun s : ℝ ↦ s) t| ≤ L) ∧
      ∀ z : ℝ → Fin m → ℝ,
        (∀ t ≥ T₁, ∀ i : Fin m, z t i = iteratedDeriv i.val (fun s : ℝ ↦ s) t) →
        ¬ BddAbove (Set.range fun t : Set.Ici (0 : ℝ) ↦
          |z t ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩|) := by
  have hm_eq : m = (m - 2) + 1 + 1 := by omega
  have hderiv_m : ∀ t : ℝ, iteratedDeriv m (fun s : ℝ ↦ s) t = 0 := fun t ↦ by
    rw [hm_eq, iteratedDeriv_succ', deriv_id'', iteratedDeriv_succ', deriv_const']
    simp
  refine ⟨contDiff_id, fun t ↦ by rw [hderiv_m t, abs_zero]; exact hL, fun z hz hbdd ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbdd
  let i₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hm⟩
  let t : ℝ := max 0 (max T₁ (B + 1))
  have ht0 : 0 ≤ t := le_max_left _ _
  have htT₁ : T₁ ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have htB : B + 1 ≤ t := (le_max_right _ _).trans (le_max_right _ _)
  have hle : |z t i₀| ≤ B := hB ⟨⟨t, ht0⟩, rfl⟩
  have heq : z t i₀ = t := by
    simpa only [i₀, iteratedDeriv_zero] using hz t htT₁ i₀
  rw [heq, abs_of_nonneg ht0] at hle
  linarith

end StandardAxiomsWitnesses

end ODE
