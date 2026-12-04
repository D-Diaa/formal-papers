/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Flow.Consensus.Contraction

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Normed.Module.Ball.Retraction

/-!
# Time-Delayed Multiagent Consensus: Global Existence and Concrete Witnesses

Global forward Cauchy–Peano existence by the method of steps and concrete two-dimensional
consensus / disconnected-cluster witnesses for time-delayed Hegselmann–Krause / averaging
systems over finite agent ensembles `ι`, external leaders `κ`, and proper real inner product
spaces `E`:

1. **Method-of-steps global existence (`PaperLib.Dynamics.exists_delayedAveraging_of_continuous`)**:
   Given continuous nonnegative bounded influence weights `ψ : ι → ι → ℝ → E → E → ℝ` (with
   positive delay lower bound `τ_min ≤ τMat i j` whenever `ψ i j` is not identically zero) and
   optional external-leader couplings `φ : ι → κ → ℝ → E → E → ℝ` (`0 ≤ σMat i l ≤ τ`, allowing
   `σMat i l = 0`), any continuous initial histories `x₀ : ι → ℝ → E` on `[-τ, 0]` and continuous
   external trajectories `y : κ → ℝ → E` on `[-τ, ∞)` admit a global forward solution
   `x : ι → ℝ → E` continuous on `[-τ, ∞)` and satisfying `HasDerivAt` at every `t > 0`
   (together with a priori ball trapping `‖x i t - x₀_center‖ ≤ R`).
2. **Autonomous specialization (`PaperLib.Dynamics.exists_isDelayedAveragingOn_of_continuous`)**:
   When `κ = Empty` (no external leaders), produces a global `IsDelayedAveragingOn x w τMat τ 0`
   trajectory with `w i j t = ψ i j t (x i t) (x j (t - τMat i j))`.
3. **Concrete non-vacuity and sharpness witnesses (private, in `EuclideanSpace ℝ (Fin 2)`)**:
   internal sanity checks verifying non-vacuity of three-agent nonlinear exponential consensus and
   sharpness of bounded-confidence disconnected clusters.

## Main declarations

* `PaperLib.Dynamics.exists_delayedAveraging_of_continuous`
* `PaperLib.Dynamics.exists_isDelayedAveragingOn_of_continuous`
-/

public section

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace PaperLib.Dynamics

/-! ### Global forward Cauchy–Peano existence by the method of steps -/

section PeanoStepExistence

private lemma continuousOn_finset_max_norm {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    {z : ι → ℝ → E} {x_c : E} {a b : ℝ} (hz : ∀ i : ι, ContinuousOn (z i) (Set.Icc a b)) :
    ∀ i : ι, ∃ C : ℝ, ∀ s ∈ Set.Icc a b, ‖z i s - x_c‖ ≤ C := by
  intro i
  by_cases hne : (Set.Icc a b).Nonempty
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hz i).sub continuousOn_const)
    exact ⟨C, hC⟩
  · refine ⟨0, fun s hs ↦ (hne ⟨s, hs⟩).elim⟩

private lemma maxNormBound_Icc {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E]
    (z : ι → ℝ → E) (x_c : E) (a b : ℝ) (hz : ∀ i : ι, ContinuousOn (z i) (Set.Icc a b)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i : ι, ∀ s ∈ Set.Icc a b, ‖z i s - x_c‖ ≤ R := by
  classical
  cases nonempty_fintype ι
  have h1 : ∀ i : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Icc a b, ‖z i s - x_c‖ ≤ C := fun i ↦ by
    obtain ⟨C, hC⟩ := continuousOn_finset_max_norm hz i
    exact ⟨max C 0, le_max_right _ _, fun s hs ↦ (hC s hs).trans (le_max_left _ _)⟩
  choose C hC0 hC using h1
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i₀, hi₀⟩ := hne
    refine ⟨Finset.univ.sup' ⟨i₀, hi₀⟩ C,
      (hC0 i₀).trans (Finset.le_sup' C hi₀), fun i s hs ↦ ?_⟩
    exact (hC i s hs).trans (Finset.le_sup' C (Finset.mem_univ i))
  · refine ⟨0, le_rfl, fun i _ _ ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩

private lemma continuous_finset_sum_aux {ι X M : Type*} [TopologicalSpace X]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → X → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
    have h2 : Continuous (fun x : X ↦ ∑ i ∈ t, f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x : X ↦ ∑ i ∈ insert a t, f i x) = fun x : X ↦ f a x + ∑ i ∈ t, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

private lemma unit_smul_inv_norm_le_one_ex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : F} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hu).ne']

private lemma inner_unit_self_ex {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : F} (hu : u ≠ 0) : ‖u‖ = ⟪u, ‖u‖⁻¹ • u⟫ := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
    inv_mul_cancel₀ hu_pos.ne', one_mul]

private lemma barrier_le_on_Icc {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ}
    {a b M : ℝ} (hab : a ≤ b) (hcont : ∀ j, ContinuousOn (f j) (Set.Icc a b))
    (hinit : ∀ j, f j a ≤ M)
    (hderiv : ∀ ε > 0, ∀ S ∈ Set.Ioc a b, ∀ k : ι,
      (∀ j, ∀ s ∈ Set.Icc a S, f j s ≤ M + ε * (1 + (s - a))) →
      f k S = M + ε * (1 + (S - a)) →
      ∃ d, HasDerivWithinAt (f k) d (Set.Iic S) S ∧ d ≤ 0) :
    ∀ k, f k b ≤ M := by
  have hlt_eps : ∀ ε > 0, ∀ s ∈ Set.Icc a b, ∀ k : ι, f k s < M + ε * (1 + (s - a)) := by
    intro ε hε
    by_contra hfail
    push Not at hfail
    obtain ⟨s₀, hs₀, k₀, hk₀⟩ := hfail
    let g : ι → ℝ → ℝ := fun j s ↦ f j s - (M + ε * (1 + (s - a)))
    let B : Set ℝ := {s ∈ Set.Icc a b | ∃ j, 0 ≤ g j s}
    have hB_ne : B.Nonempty := ⟨s₀, hs₀, k₀, sub_nonneg.mpr hk₀⟩
    have hB_bdd : BddBelow B := ⟨a, fun _ hs ↦ hs.1.1⟩
    have hg_cont : ∀ j, ContinuousOn (g j) (Set.Icc a b) := fun j ↦
      (hcont j).sub (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_const.add (continuousOn_id.sub continuousOn_const))))
    have hB_eq : B = ⋃ j : ι, (Set.Icc a b ∩ (g j) ⁻¹' Set.Ici 0) := by
      ext s
      simp [B]
    have hB_closed : IsClosed B := by
      rw [hB_eq]
      exact isClosed_iUnion_of_finite fun j ↦
        (hg_cont j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let S : ℝ := sInf B
    have hS_mem : S ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    obtain ⟨hS_Icc, k, hkS_nonneg⟩ := hS_mem
    have hg_a_neg : ∀ j, g j a < 0 := fun j ↦ by linarith [hinit j]
    have haS : a < S := lt_of_le_of_ne hS_Icc.1 fun hEq ↦ by
      rw [← hEq] at hkS_nonneg
      exact (hg_a_neg k).not_ge hkS_nonneg
    have hIco_neg : ∀ j, ∀ s ∈ Set.Ico a S, g j s < 0 := by
      intro j s hs
      by_contra hge
      push Not at hge
      have hsB : s ∈ B := ⟨⟨hs.1, hs.2.le.trans hS_Icc.2⟩, j, hge⟩
      exact (csInf_le hB_bdd hsB).not_gt hs.2
    have hIco_mem : Set.Ico a S ∈ 𝓝[<] S := Ico_mem_nhdsLT haS
    have hg_S_le : ∀ j, g j S ≤ 0 := by
      intro j
      have hcwa : ContinuousWithinAt (g j) (Set.Icc a S) S :=
        (hg_cont j).mono (Set.Icc_subset_Icc_right hS_Icc.2) S ⟨haS.le, le_rfl⟩
      have hsub_mem : Set.Icc a S ∈ 𝓝[<] S :=
        Filter.mem_of_superset hIco_mem fun _ hs ↦ ⟨hs.1, hs.2.le⟩
      have hle_within : 𝓝[<] S ≤ 𝓝[Set.Icc a S] S :=
        le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hsub_mem)
      have htend : Tendsto (g j) (𝓝[<] S) (𝓝 (g j S)) := hcwa.tendsto.mono_left hle_within
      exact le_of_tendsto htend (Filter.mem_of_superset hIco_mem fun s hs ↦ (hIco_neg j s hs).le)
    have h_all_le : ∀ j, ∀ s ∈ Set.Icc a S, f j s ≤ M + ε * (1 + (s - a)) := by
      intro j s hs
      rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
      · exact sub_nonpos.mp (hIco_neg j s ⟨hs.1, hs_lt⟩).le
      · exact sub_nonpos.mp (hg_S_le j)
    have hkS_eq : f k S = M + ε * (1 + (S - a)) := by
      have hk0 : g k S = 0 := le_antisymm (hg_S_le k) hkS_nonneg
      exact sub_eq_zero.mp hk0
    obtain ⟨d, hd, hd_le⟩ := hderiv ε hε S ⟨haS, hS_Icc.2⟩ k h_all_le hkS_eq
    have hlin_deriv : HasDerivWithinAt (fun s : ℝ ↦ M + ε * (1 + (s - a))) ε (Set.Iic S) S := by
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ 1 + (s - a)) 1 (Set.Iic S) S := by
        simpa using ((hasDerivWithinAt_id S (Set.Iic S)).sub_const a).const_add (1 : ℝ)
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ ε * (1 + (s - a))) (ε * 1) (Set.Iic S) S :=
        h1.const_mul ε
      simpa using h2.const_add M
    have hgk_deriv : HasDerivWithinAt (g k) (d - ε) (Set.Iic S) S := hd.sub hlin_deriv
    have hgk_Iio : HasDerivWithinAt (g k) (d - ε) (Set.Iio S) S := hgk_deriv.Iio_of_Iic
    have hslope_tend : Tendsto (slope (g k) S) (𝓝[<] S) (𝓝 (d - ε)) :=
      (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Iio.mpr le_rfl)).mp hgk_Iio
    have hslope_nonneg : ∀ᶠ s in 𝓝[<] S, 0 ≤ slope (g k) S s := by
      refine Filter.mem_of_superset hIco_mem fun s hs ↦ ?_
      change 0 ≤ slope (g k) S s
      rw [slope_def_field]
      have hnum : g k s - g k S ≤ 0 := by
        linarith [(hIco_neg k s hs).le]
      have hden : s - S < 0 := sub_neg.mpr hs.2
      exact div_nonneg_of_nonpos hnum hden.le
    have hd_ge : 0 ≤ d - ε := ge_of_tendsto hslope_tend hslope_nonneg
    linarith
  intro k
  have hpos : 0 < 1 + (b - a) := by linarith
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  have hε : 0 < δ / (1 + (b - a)) := div_pos hδ hpos
  have hstep := hlt_eps (δ / (1 + (b - a))) hε b ⟨hab, le_rfl⟩ k
  have hmul : δ / (1 + (b - a)) * (1 + (b - a)) = δ := div_mul_cancel₀ δ hpos.ne'
  linarith

private lemma oneStep_peano_retracted_extension
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {τ τ_min K : ℝ} (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ) (hK : 0 ≤ K)
    {τMat : ι → ι → ℝ} (hτ_upper : ∀ i j, τMat i j ≤ τ)
    {σMat : ι → κ → ℝ} (hσ_nonneg : ∀ i l, 0 ≤ σMat i l) (hσ_upper : ∀ i l, σMat i l ≤ τ)
    {ψ : ι → ι → ℝ → E → E → ℝ}
    (hψ_cont : ∀ i j, Continuous (fun p : ℝ × E × E ↦ ψ i j p.1 p.2.1 p.2.2))
    (hψ_range : ∀ i j t p q, 0 ≤ ψ i j t p q ∧ ψ i j t p q ≤ K)
    (hψ_min : ∀ i j, τ_min ≤ τMat i j ∨ ∀ t p q, ψ i j t p q = 0)
    {φ : ι → κ → ℝ → E → E → ℝ}
    (hφ_cont : ∀ i l, Continuous (fun p : ℝ × E × E ↦ φ i l p.1 p.2.1 p.2.2))
    (hφ_range : ∀ i l t p q, 0 ≤ φ i l t p q ∧ φ i l t p q ≤ K)
    {y : κ → ℝ → E} (hy_cont : ∀ l, ContinuousOn (y l) (Set.Ici (-τ)))
    {a_k : ℝ} (ha_k : 0 ≤ a_k)
    {x_prev : ι → ℝ → E} (hx_cont : ∀ i, ContinuousOn (x_prev i) (Set.Icc (-τ) a_k)) :
    ∃ u : ℝ → (ι → E), Continuous u ∧ (∀ i, u a_k i = x_prev i a_k) ∧
      (∀ t ∈ Set.Icc a_k (a_k + τ_min), ∀ i,
        HasDerivWithinAt (fun s ↦ u s i)
          (∑ j : ι, ψ i j t (u t i) (x_prev j (t - τMat i j)) •
              (x_prev j (t - τMat i j) - u t i) +
            ∑ l : κ, φ i l t (u t i) (y l (t - σMat i l)) •
              (y l (t - σMat i l) - u t i))
          (Set.Icc a_k (a_k + τ_min)) t) := by
  let b_k : ℝ := a_k + τ_min
  let x_c : E := 0
  have hx_win_cont : ∀ i, ContinuousOn (x_prev i) (Set.Icc (a_k - τ) a_k) := fun i ↦
    (hx_cont i).mono fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  have hy_win_cont : ∀ l, ContinuousOn (y l) (Set.Icc (a_k - τ) b_k) := fun l ↦
    (hy_cont l).mono fun s hs ↦ by
      have hs1 : a_k - τ ≤ s := hs.1
      change -τ ≤ s
      linarith
  obtain ⟨Rx, _, hRx⟩ := maxNormBound_Icc x_prev x_c (a_k - τ) a_k hx_win_cont
  obtain ⟨Ry, _, hRy⟩ := maxNormBound_Icc y x_c (a_k - τ) b_k hy_win_cont
  let Rk : ℝ := max 1 (max Rx Ry)
  have hRk_ge1 : 1 ≤ Rk := le_max_left _ _
  have hRk_nonneg : 0 ≤ Rk := by linarith
  have hRx_le : Rx ≤ Rk := (le_max_left _ _).trans (le_max_right _ _)
  have hRy_le : Ry ≤ Rk := (le_max_right _ _).trans (le_max_right _ _)
  let Rtilde : ℝ := Rk + 1
  have hRtilde_nonneg : 0 ≤ Rtilde := by linarith
  let ρ : E → E := TauCeti.centeredRadialRetraction x_c Rtilde
  have hρ_cont : Continuous ρ :=
    (TauCeti.lipschitzWith_centeredRadialRetraction hRtilde_nonneg).continuous
  have hρ_mem : ∀ w, ‖ρ w - x_c‖ ≤ Rtilde := fun w ↦ by
    have hmem := TauCeti.centeredRadialRetraction_mem_closedBall (x₀ := x_c) hRtilde_nonneg w
    rwa [Metric.mem_closedBall, dist_eq_norm] at hmem
  have hρ_id : ∀ w, ‖w - x_c‖ ≤ Rtilde → ρ w = w := fun w hw ↦
    TauCeti.centeredRadialRetraction_of_mem_closedBall (Metric.mem_closedBall.mpr
      (by simpa [dist_eq_norm] using hw))
  have hx_win_le : a_k - τ ≤ a_k := by linarith [hτ_min, hτ_le]
  have hy_win_le : a_k - τ ≤ b_k := by dsimp [b_k]; linarith [hτ_min, hτ_le]
  let x_clamp : ι → ℝ → E :=
    fun j s ↦ x_prev j (Set.projIcc (a_k - τ) a_k hx_win_le s : ℝ)
  let y_clamp : κ → ℝ → E :=
    fun l s ↦ y l (Set.projIcc (a_k - τ) b_k hy_win_le s : ℝ)
  have hx_clamp_cont : ∀ j, Continuous (x_clamp j) := fun j ↦
    (hx_win_cont j).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc (a_k - τ) a_k hx_win_le s).2
  have hy_clamp_cont : ∀ l, Continuous (y_clamp l) := fun l ↦
    (hy_win_cont l).comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc (a_k - τ) b_k hy_win_le s).2
  have hx_clamp_eq : ∀ i j, ∀ t ∈ Set.Icc a_k b_k, τ_min ≤ τMat i j →
      x_clamp j (t - τMat i j) = x_prev j (t - τMat i j) := by
    intro i j t ht hmin
    have hmem : t - τMat i j ∈ Set.Icc (a_k - τ) a_k :=
      ⟨by linarith [ht.1, hτ_upper i j], by linarith [ht.2]⟩
    simp only [x_clamp, Set.projIcc_of_mem hx_win_le hmem]
  have hy_clamp_eq : ∀ i l, ∀ t ∈ Set.Icc a_k b_k,
      y_clamp l (t - σMat i l) = y l (t - σMat i l) := by
    intro i l t ht
    have hmem : t - σMat i l ∈ Set.Icc (a_k - τ) b_k :=
      ⟨by linarith [ht.1, hσ_upper i l], by linarith [ht.2, hσ_nonneg i l]⟩
    simp only [y_clamp, Set.projIcc_of_mem hy_win_le hmem]
  have hx_clamp_bound : ∀ j s, ‖x_clamp j s - x_c‖ ≤ Rk := fun j s ↦
    (hRx j _ (Set.projIcc (a_k - τ) a_k hx_win_le s).2).trans hRx_le
  have hy_clamp_bound : ∀ l s, ‖y_clamp l s - x_c‖ ≤ Rk := fun l s ↦
    (hRy l _ (Set.projIcc (a_k - τ) b_k hy_win_le s).2).trans hRy_le
  let Ftilde : ℝ → (ι → E) → (ι → E) := fun t v i ↦
    ∑ j : ι,
        (if τ_min ≤ τMat i j then ψ i j t (ρ (v i)) (x_clamp j (t - τMat i j)) else 0) •
          (x_clamp j (t - τMat i j) - ρ (v i)) +
      ∑ l : κ, φ i l t (ρ (v i)) (y_clamp l (t - σMat i l)) •
        (y_clamp l (t - σMat i l) - ρ (v i))
  have hF_cont : Continuous (Function.uncurry Ftilde) := by
    refine continuous_pi fun i ↦ Continuous.add
      (continuous_finset_sum_aux _ fun j _ ↦ ?_)
      (continuous_finset_sum_aux _ fun l _ ↦ ?_)
    · by_cases hmin : τ_min ≤ τMat i j
      · simp only [hmin, ↓reduceIte]
        have harg : Continuous (fun p : ℝ × (ι → E) ↦
            (p.1, ρ (p.2 i), x_clamp j (p.1 - τMat i j))) :=
          continuous_fst.prodMk
            ((hρ_cont.comp ((continuous_apply i).comp continuous_snd)).prodMk
              ((hx_clamp_cont j).comp (continuous_fst.sub continuous_const)))
        exact ((hψ_cont i j).comp harg).smul
          (((hx_clamp_cont j).comp (continuous_fst.sub continuous_const)).sub
            (hρ_cont.comp ((continuous_apply i).comp continuous_snd)))
      · simp only [hmin, ↓reduceIte, zero_smul]
        exact continuous_const
    · have harg : Continuous (fun p : ℝ × (ι → E) ↦
          (p.1, ρ (p.2 i), y_clamp l (p.1 - σMat i l))) :=
        continuous_fst.prodMk
          ((hρ_cont.comp ((continuous_apply i).comp continuous_snd)).prodMk
            ((hy_clamp_cont l).comp (continuous_fst.sub continuous_const)))
      exact ((hφ_cont i l).comp harg).smul
        (((hy_clamp_cont l).comp (continuous_fst.sub continuous_const)).sub
          (hρ_cont.comp ((continuous_apply i).comp continuous_snd)))
  let L : ℝ := K * ((Fintype.card ι : ℝ) + (Fintype.card κ : ℝ)) * (Rk + Rtilde)
  have hL : 0 ≤ L := by positivity
  have hF_bound : ∀ t v, ‖Ftilde t v‖ ≤ L := fun t v ↦ by
    rw [pi_norm_le_iff_of_nonneg hL]
    intro i
    dsimp [Ftilde]
    have h1 : ‖∑ j : ι,
        (if τ_min ≤ τMat i j then ψ i j t (ρ (v i)) (x_clamp j (t - τMat i j)) else 0) •
          (x_clamp j (t - τMat i j) - ρ (v i))‖ ≤
        ∑ _j : ι, K * (Rk + Rtilde) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul]
      have hw_nonneg : 0 ≤
          (if τ_min ≤ τMat i j then ψ i j t (ρ (v i)) (x_clamp j (t - τMat i j)) else 0) := by
        split_ifs
        · exact (hψ_range i j t _ _).1
        · exact le_rfl
      have hw_le :
          (if τ_min ≤ τMat i j then ψ i j t (ρ (v i)) (x_clamp j (t - τMat i j)) else 0) ≤ K := by
        split_ifs
        · exact (hψ_range i j t _ _).2
        · exact hK
      have hdiff : ‖x_clamp j (t - τMat i j) - ρ (v i)‖ ≤ Rk + Rtilde := by
        calc ‖x_clamp j (t - τMat i j) - ρ (v i)‖
            = ‖(x_clamp j (t - τMat i j) - x_c) - (ρ (v i) - x_c)‖ := by abel_nf
          _ ≤ ‖x_clamp j (t - τMat i j) - x_c‖ + ‖ρ (v i) - x_c‖ := norm_sub_le _ _
          _ ≤ Rk + Rtilde := add_le_add (hx_clamp_bound j _) (hρ_mem (v i))
      rw [Real.norm_of_nonneg hw_nonneg]
      exact mul_le_mul hw_le hdiff (norm_nonneg _) hK
    have h2 : ‖∑ l : κ, φ i l t (ρ (v i)) (y_clamp l (t - σMat i l)) •
          (y_clamp l (t - σMat i l) - ρ (v i))‖ ≤
        ∑ _l : κ, K * (Rk + Rtilde) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (hφ_range i l t _ _).1]
      have hdiff : ‖y_clamp l (t - σMat i l) - ρ (v i)‖ ≤ Rk + Rtilde := by
        calc ‖y_clamp l (t - σMat i l) - ρ (v i)‖
            = ‖(y_clamp l (t - σMat i l) - x_c) - (ρ (v i) - x_c)‖ := by abel_nf
          _ ≤ ‖y_clamp l (t - σMat i l) - x_c‖ + ‖ρ (v i) - x_c‖ := norm_sub_le _ _
          _ ≤ Rk + Rtilde := add_le_add (hy_clamp_bound l _) (hρ_mem (v i))
      exact mul_le_mul (hφ_range i l t _ _).2 hdiff (norm_nonneg _) hK
    have hsum1 : (∑ _j : ι, K * (Rk + Rtilde)) = (Fintype.card ι : ℝ) * (K * (Rk + Rtilde)) := by
      simp
    have hsum2 : (∑ _l : κ, K * (Rk + Rtilde)) = (Fintype.card κ : ℝ) * (K * (Rk + Rtilde)) := by
      simp
    calc ‖∑ j : ι, _ + ∑ l : κ, _‖
        ≤ ‖∑ j : ι, _‖ + ‖∑ l : κ, _‖ := norm_add_le _ _
      _ ≤ (∑ _j : ι, K * (Rk + Rtilde)) + (∑ _l : κ, K * (Rk + Rtilde)) := add_le_add h1 h2
      _ = L := by rw [hsum1, hsum2]; dsimp [L]; ring
  let u₀ : ι → E := fun i ↦ x_prev i a_k
  let a_step : ℝ := L * τ_min + 1
  have ha_step : 0 ≤ a_step := by positivity
  have hmul_step : L * max (b_k - a_k) (a_k - a_k) ≤ a_step := by
    have hmax : max (b_k - a_k) (a_k - a_k) = τ_min := by
      rw [show b_k - a_k = τ_min by dsimp [b_k]; ring, sub_self, max_eq_left hτ_min.le]
    rw [hmax]
    dsimp [a_step]
    linarith
  obtain ⟨u, hu_cont, hu_init, _, hu_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (E := ι → E) (x₀ := u₀) ⟨le_rfl, by linarith [hτ_min]⟩ ha_step hL hmul_step
      hF_cont.continuousOn (fun t _ v _ ↦ hF_bound t v)
  have hu_coord_init : ∀ i, u a_k i = x_prev i a_k := fun i ↦ congrFun hu_init i
  have hu_coord_deriv : ∀ t ∈ Set.Icc a_k b_k, ∀ i,
      HasDerivWithinAt (fun s ↦ u s i) (Ftilde t (u t) i) (Set.Icc a_k b_k) t := fun t ht i ↦
    (hasDerivWithinAt_pi.mp (hu_deriv t ht)) i
  have hu_lt_half : ∀ t ∈ Set.Icc a_k b_k, ∀ i, ‖u t i - x_c‖ < Rk + 1 / 2 := by
    by_contra hfail
    push Not at hfail
    obtain ⟨t₀, ht₀, i₀, hi₀⟩ := hfail
    let thresh : ℝ := Rk + 1 / 2
    let B : Set ℝ := {t ∈ Set.Icc a_k b_k | ∃ i : ι, thresh ≤ ‖u t i - x_c‖}
    have hB_ne : B.Nonempty := ⟨t₀, ht₀, i₀, hi₀⟩
    have hB_bdd : BddBelow B := ⟨a_k, fun _ hs ↦ hs.1.1⟩
    have hB_closed : IsClosed B := by
      have hBeq : B =
          ⋃ i : ι, (Set.Icc a_k b_k ∩ (fun t ↦ ‖u t i - x_c‖) ⁻¹' Set.Ici thresh) := by
        ext t; simp [B]
      rw [hBeq]
      refine isClosed_iUnion_of_finite fun i ↦ ?_
      have hc : Continuous (fun t ↦ ‖u t i - x_c‖) :=
        (((continuous_apply i).comp hu_cont).sub continuous_const).norm
      exact isClosed_Icc.inter (isClosed_Ici.preimage hc)
    let t₁ : ℝ := sInf B
    have ht₁_mem : t₁ ∈ B := hB_closed.csInf_mem hB_ne hB_bdd
    have ht₁_Icc : t₁ ∈ Set.Icc a_k b_k := ht₁_mem.1
    have hlt_a : a_k < t₁ := by
      refine lt_of_le_of_ne ht₁_Icc.1 fun hEq ↦ ?_
      obtain ⟨i, hi⟩ := ht₁_mem.2
      rw [← hEq, hu_coord_init i] at hi
      have hle := (hRx i a_k ⟨sub_le_self _ (hτ_min.le.trans hτ_le), le_rfl⟩).trans hRx_le
      dsimp [thresh] at hi
      linarith
    have hle_t₁ : ∀ s ∈ Set.Icc a_k t₁, ∀ i, ‖u s i - x_c‖ ≤ thresh := by
      intro s hs i
      rcases lt_or_eq_of_le hs.2 with hslt | rfl
      · by_contra hgt
        push Not at hgt
        have hsB : s ∈ B := ⟨⟨hs.1, hslt.le.trans ht₁_Icc.2⟩, i, hgt.le⟩
        exact (csInf_le hB_bdd hsB).not_gt hslt
      · by_contra hgt
        push Not at hgt
        have hc : Continuous (fun t ↦ ‖u t i - x_c‖) :=
          (((continuous_apply i).comp hu_cont).sub continuous_const).norm
        have hev : ∀ᶠ r in 𝓝 t₁, thresh < ‖u r i - x_c‖ :=
          hc.continuousAt (isOpen_Ioi.mem_nhds hgt)
        obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
        let r : ℝ := max a_k (t₁ - δ / 2)
        have hr_lt : r < t₁ := max_lt hlt_a (by linarith)
        have hr_ge : a_k ≤ r := le_max_left _ _
        have hr_mem : r ∈ Metric.ball t₁ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt)]
          have hge' : t₁ - δ / 2 ≤ r := le_max_right _ _
          linarith
        have hrB : r ∈ B := ⟨⟨hr_ge, hr_lt.le.trans ht₁_Icc.2⟩, i, (hball hr_mem).le⟩
        exact (csInf_le hB_bdd hrB).not_gt hr_lt
    have hRk_bar : ∀ i, ‖u t₁ i - x_c‖ ≤ Rk := by
      intro i
      by_cases huz : u t₁ i - x_c = 0
      · rw [huz, norm_zero]; exact hRk_nonneg
      let uvec : E := u t₁ i - x_c
      let v : E := ‖uvec‖⁻¹ • uvec
      have hv_norm : ‖v‖ ≤ 1 := unit_smul_inv_norm_le_one_ex huz
      have hcont : ∀ j, ContinuousOn (fun s ↦ ⟪u s j - x_c, v⟫) (Set.Icc a_k t₁) := fun j ↦
        ((((continuous_apply j).comp hu_cont).sub continuous_const).inner
          continuous_const).continuousOn
      have hinit : ∀ j, ⟪u a_k j - x_c, v⟫ ≤ Rk := fun j ↦ by
        rw [hu_coord_init j]
        have hle := (hRx j a_k ⟨sub_le_self _ (hτ_min.le.trans hτ_le), le_rfl⟩).trans hRx_le
        exact (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans
          hle)
      have htrap := barrier_le_on_Icc hlt_a.le hcont hinit (fun ε hε S hS k _hle hkS ↦ ?_) i
      · have hnorm_eq : ‖uvec‖ = ⟪uvec, v⟫ := inner_unit_self_ex huz
        linarith
      · have hS_Icc : S ∈ Set.Icc a_k b_k := ⟨hS.1.le, hS.2.trans ht₁_Icc.2⟩
        have hd_u := ((hu_coord_deriv S hS_Icc k).mono
          (Set.Icc_subset_Icc_right ht₁_Icc.2)).sub_const x_c
        have hd_inner : HasDerivWithinAt (fun s ↦ ⟪u s k - x_c, v⟫)
            ⟪Ftilde S (u S) k, v⟫ (Set.Icc a_k t₁) S := by
          simpa using HasDerivWithinAt.inner ℝ hd_u (hasDerivWithinAt_const S _ v)
        have hd_Iic : HasDerivWithinAt (fun s ↦ ⟪u s k - x_c, v⟫)
            ⟪Ftilde S (u S) k, v⟫ (Set.Iic S) S := by
          have hsub_mem : Set.Icc a_k t₁ ∈ 𝓝[<] S :=
            Filter.mem_of_superset (Ico_mem_nhdsLT hS.1) fun r hr ↦ ⟨hr.1, hr.2.le.trans hS.2⟩
          exact (hd_inner.mono_of_mem_nhdsWithin hsub_mem).Iic_of_Iio
        refine ⟨⟪Ftilde S (u S) k, v⟫, hd_Iic, ?_⟩
        have hS_Rk : ‖u S k - x_c‖ ≤ Rtilde := by
          have h1 := hle_t₁ S ⟨hS.1.le, hS.2⟩ k
          dsimp [thresh, Rtilde] at h1 ⊢
          linarith
        have hρ_eq : ρ (u S k) = u S k := hρ_id (u S k) hS_Rk
        dsimp [Ftilde]
        rw [hρ_eq, inner_add_left, sum_inner, sum_inner]
        refine add_nonpos (Finset.sum_nonpos fun j _ ↦ ?_) (Finset.sum_nonpos fun l _ ↦ ?_)
        · by_cases hmin : τ_min ≤ τMat k j
          · simp only [hmin, ↓reduceIte, real_inner_smul_left]
            have hw_nonneg : 0 ≤ ψ k j S (u S k) (x_clamp j (S - τMat k j)) :=
              (hψ_range k j S _ _).1
            refine mul_nonpos_of_nonneg_of_nonpos hw_nonneg ?_
            have hsub : x_clamp j (S - τMat k j) - u S k =
                (x_clamp j (S - τMat k j) - x_c) - (u S k - x_c) := by abel
            rw [hsub, inner_sub_left, sub_nonpos, hkS]
            have hxb : ⟪x_clamp j (S - τMat k j) - x_c, v⟫ ≤ Rk :=
              (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans
                (hx_clamp_bound j _))
            have hpos : 0 < 1 + (S - a_k) := by linarith [hS.1]
            nlinarith
          · simp [hmin]
        · rw [real_inner_smul_left]
          have hw_nonneg : 0 ≤ φ k l S (u S k) (y_clamp l (S - σMat k l)) :=
            (hφ_range k l S _ _).1
          refine mul_nonpos_of_nonneg_of_nonpos hw_nonneg ?_
          have hsub : y_clamp l (S - σMat k l) - u S k =
              (y_clamp l (S - σMat k l) - x_c) - (u S k - x_c) := by abel
          rw [hsub, inner_sub_left, sub_nonpos, hkS]
          have hyb : ⟪y_clamp l (S - σMat k l) - x_c, v⟫ ≤ Rk :=
            (real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv_norm).trans
              (hy_clamp_bound l _))
          have hpos : 0 < 1 + (S - a_k) := by linarith [hS.1]
          nlinarith
    obtain ⟨i_hit, hi_hit⟩ := ht₁_mem.2
    have hi_le := hRk_bar i_hit
    dsimp [thresh] at hi_hit
    linarith
  refine ⟨u, hu_cont, hu_coord_init, fun t ht i ↦ ?_⟩
  have hρ_eq : ρ (u t i) = u t i := by
    refine hρ_id (u t i) ?_
    have h1 := hu_lt_half t ht i
    dsimp [Rtilde]
    linarith
  have hderiv_raw := hu_coord_deriv t ht i
  have hF_eq : Ftilde t (u t) i =
      ∑ j : ι, ψ i j t (u t i) (x_prev j (t - τMat i j)) •
          (x_prev j (t - τMat i j) - u t i) +
        ∑ l : κ, φ i l t (u t i) (y l (t - σMat i l)) •
          (y l (t - σMat i l) - u t i) := by
    dsimp [Ftilde]
    rw [hρ_eq]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hmin : τ_min ≤ τMat i j
      · simp only [hmin, ↓reduceIte, hx_clamp_eq i j t ht hmin]
      · simp only [hmin, ↓reduceIte]
        have hzero := (hψ_min i j).resolve_left hmin
        rw [hzero, zero_smul, zero_smul]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hy_clamp_eq i l t ht]
  rwa [hF_eq] at hderiv_raw

private noncomputable def stepExtendRec
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (τ τ_min K : ℝ) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ) (hK : 0 ≤ K)
    (τMat : ι → ι → ℝ) (hτ_upper : ∀ i j, τMat i j ≤ τ)
    (σMat : ι → κ → ℝ) (hσ_nonneg : ∀ i l, 0 ≤ σMat i l) (hσ_upper : ∀ i l, σMat i l ≤ τ)
    (ψ : ι → ι → ℝ → E → E → ℝ)
    (hψ_cont : ∀ i j, Continuous (fun p : ℝ × E × E ↦ ψ i j p.1 p.2.1 p.2.2))
    (hψ_range : ∀ i j t p q, 0 ≤ ψ i j t p q ∧ ψ i j t p q ≤ K)
    (hψ_min : ∀ i j, τ_min ≤ τMat i j ∨ ∀ t p q, ψ i j t p q = 0)
    (φ : ι → κ → ℝ → E → E → ℝ)
    (hφ_cont : ∀ i l, Continuous (fun p : ℝ × E × E ↦ φ i l p.1 p.2.1 p.2.2))
    (hφ_range : ∀ i l t p q, 0 ≤ φ i l t p q ∧ φ i l t p q ≤ K)
    (x₀ : ι → ℝ → E) (hx₀_cont : ∀ i, ContinuousOn (x₀ i) (Set.Icc (-τ) 0))
    (y : κ → ℝ → E) (hy_cont : ∀ l, ContinuousOn (y l) (Set.Ici (-τ))) (k : ℕ) :
    { f : ι → ℝ → E //
      (∀ i, ContinuousOn (f i) (Set.Icc (-τ) ((k : ℝ) * τ_min))) ∧
      (∀ i, ∀ t ∈ Set.Icc (-τ) 0, f i t = x₀ i t) ∧
      (∀ m < k, ∀ t ∈ Set.Icc ((m : ℝ) * τ_min) (((m + 1 : ℕ) : ℝ) * τ_min), ∀ i,
        HasDerivWithinAt (f i)
          (∑ j : ι, ψ i j t (f i t) (f j (t - τMat i j)) • (f j (t - τMat i j) - f i t) +
            ∑ l : κ, φ i l t (f i t) (y l (t - σMat i l)) • (y l (t - σMat i l) - f i t))
          (Set.Icc ((m : ℝ) * τ_min) (((m + 1 : ℕ) : ℝ) * τ_min)) t) } :=
  Nat.rec
    ⟨x₀, fun i ↦ by simpa using hx₀_cont i, fun _ _ _ ↦ rfl, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
    (fun k prev ↦ by
      classical
      let x_prev := prev.1
      have hx_cont := prev.2.1
      have hx_init := prev.2.2.1
      have hx_deriv := prev.2.2.2
      let a_k : ℝ := (k : ℝ) * τ_min
      have ha_k : 0 ≤ a_k := mul_nonneg (Nat.cast_nonneg k) hτ_min.le
      have hstep_ex := oneStep_peano_retracted_extension hτ_min hτ_le hK hτ_upper hσ_nonneg
        hσ_upper hψ_cont hψ_range hψ_min hφ_cont hφ_range hy_cont ha_k hx_cont
      let u := Classical.choose hstep_ex
      have hu_spec := Classical.choose_spec hstep_ex
      have hu_cont : Continuous u := hu_spec.1
      have hu_init : ∀ i, u a_k i = x_prev i a_k := hu_spec.2.1
      have hu_deriv : ∀ t ∈ Set.Icc a_k (a_k + τ_min), ∀ i,
          HasDerivWithinAt (fun s ↦ u s i)
            (∑ j : ι, ψ i j t (u t i) (x_prev j (t - τMat i j)) •
                (x_prev j (t - τMat i j) - u t i) +
              ∑ l : κ, φ i l t (u t i) (y l (t - σMat i l)) •
                (y l (t - σMat i l) - u t i))
            (Set.Icc a_k (a_k + τ_min)) t := hu_spec.2.2
      let f_next : ι → ℝ → E := fun i t ↦ if t ≤ a_k then x_prev i t else u t i
      have hf_eq_prev : ∀ i, ∀ t ≤ a_k, f_next i t = x_prev i t := fun i t ht ↦ by
        simp [f_next, ht]
      have hf_eq_u : ∀ i, ∀ t ≥ a_k, f_next i t = u t i := fun i t ht ↦ by
        dsimp [f_next]
        split_ifs with hle
        · rw [le_antisymm hle ht, hu_init i]
        · rfl
      have ha_k1 : (((k + 1 : ℕ) : ℝ) * τ_min) = a_k + τ_min := by
        push_cast; dsimp [a_k]; ring
      have hf_cont : ∀ i, ContinuousOn (f_next i) (Set.Icc (-τ) (((k + 1 : ℕ) : ℝ) * τ_min)) := by
        intro i
        rw [ha_k1]
        have hunion : Set.Icc (-τ) (a_k + τ_min) =
            Set.Icc (-τ) a_k ∪ Set.Icc a_k (a_k + τ_min) := by
          ext t
          simp only [Set.mem_Icc, Set.mem_union]
          constructor
          · intro ht
            rcases le_total t a_k with hle | hge
            · exact Or.inl ⟨ht.1, hle⟩
            · exact Or.inr ⟨hge, ht.2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans (by linarith)⟩
            · exact ⟨(by linarith [hτ_min, hτ_le, ha_k] : -τ ≤ a_k).trans h1, h2⟩
        rw [hunion]
        have h1 : ContinuousOn (f_next i) (Set.Icc (-τ) a_k) :=
          (hx_cont i).congr fun t ht ↦ hf_eq_prev i t ht.2
        have h2 : ContinuousOn (f_next i) (Set.Icc a_k (a_k + τ_min)) :=
          ((continuous_apply i).comp hu_cont).continuousOn.congr fun t ht ↦ hf_eq_u i t ht.1
        exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
      have hf_init : ∀ i, ∀ t ∈ Set.Icc (-τ) 0, f_next i t = x₀ i t := fun i t ht ↦ by
        rw [hf_eq_prev i t (ht.2.trans ha_k)]
        exact hx_init i t ht
      have hf_deriv : ∀ m < k + 1,
          ∀ t ∈ Set.Icc ((m : ℝ) * τ_min) (((m + 1 : ℕ) : ℝ) * τ_min), ∀ i,
            HasDerivWithinAt (f_next i)
              (∑ j : ι, ψ i j t (f_next i t) (f_next j (t - τMat i j)) •
                  (f_next j (t - τMat i j) - f_next i t) +
                ∑ l : κ, φ i l t (f_next i t) (y l (t - σMat i l)) •
                  (y l (t - σMat i l) - f_next i t))
              (Set.Icc ((m : ℝ) * τ_min) (((m + 1 : ℕ) : ℝ) * τ_min)) t := by
        intro m hm t ht i
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm_lt | rfl
        · have hmk_le : ((m + 1 : ℕ) : ℝ) * τ_min ≤ a_k := by
            dsimp [a_k]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hm_lt) hτ_min.le
          have hprev_d := hx_deriv m hm_lt t ht i
          have hcongr : ∀ s ∈ Set.Icc ((m : ℝ) * τ_min) (((m + 1 : ℕ) : ℝ) * τ_min),
              f_next i s = x_prev i s := fun s hs ↦ hf_eq_prev i s (hs.2.trans hmk_le)
          have hsub_t : t ≤ a_k := ht.2.trans hmk_le
          have hderiv1 : HasDerivWithinAt (f_next i)
              (∑ j : ι, ψ i j t (x_prev i t) (x_prev j (t - τMat i j)) •
                  (x_prev j (t - τMat i j) - x_prev i t) +
                ∑ l : κ, φ i l t (x_prev i t) (y l (t - σMat i l)) •
                  (y l (t - σMat i l) - x_prev i t))
              (Set.Icc ((m : ℝ) * τ_min) (((m + 1 : ℕ) : ℝ) * τ_min)) t :=
            hprev_d.congr hcongr (hcongr t ht)
          have h_eq_rhs :
              (∑ j : ι, ψ i j t (x_prev i t) (x_prev j (t - τMat i j)) •
                  (x_prev j (t - τMat i j) - x_prev i t) +
                ∑ l : κ, φ i l t (x_prev i t) (y l (t - σMat i l)) •
                  (y l (t - σMat i l) - x_prev i t)) =
              (∑ j : ι, ψ i j t (f_next i t) (f_next j (t - τMat i j)) •
                  (f_next j (t - τMat i j) - f_next i t) +
                ∑ l : κ, φ i l t (f_next i t) (y l (t - σMat i l)) •
                  (y l (t - σMat i l) - f_next i t)) := by
            rw [hf_eq_prev i t hsub_t]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hmin : τ_min ≤ τMat i j
            · have hdel_le : t - τMat i j ≤ a_k := by linarith [hsub_t, hmin]
              rw [hf_eq_prev j _ hdel_le]
            · have hzero := (hψ_min i j).resolve_left hmin
              rw [hzero, hzero, zero_smul, zero_smul]
          rwa [← h_eq_rhs]
        · rw [ha_k1] at ht ⊢
          have hu_d := hu_deriv t ht i
          have hcongr : ∀ s ∈ Set.Icc a_k (a_k + τ_min), f_next i s = u s i := fun s hs ↦
            hf_eq_u i s hs.1
          have hderiv1 : HasDerivWithinAt (f_next i)
              (∑ j : ι, ψ i j t (u t i) (x_prev j (t - τMat i j)) •
                  (x_prev j (t - τMat i j) - u t i) +
                ∑ l : κ, φ i l t (u t i) (y l (t - σMat i l)) •
                  (y l (t - σMat i l) - u t i))
              (Set.Icc a_k (a_k + τ_min)) t :=
            hu_d.congr hcongr (hcongr t ht)
          have h_eq_rhs :
              (∑ j : ι, ψ i j t (u t i) (x_prev j (t - τMat i j)) •
                  (x_prev j (t - τMat i j) - u t i) +
                ∑ l : κ, φ i l t (u t i) (y l (t - σMat i l)) •
                  (y l (t - σMat i l) - u t i)) =
              (∑ j : ι, ψ i j t (f_next i t) (f_next j (t - τMat i j)) •
                  (f_next j (t - τMat i j) - f_next i t) +
                ∑ l : κ, φ i l t (f_next i t) (y l (t - σMat i l)) •
                  (y l (t - σMat i l) - f_next i t)) := by
            rw [hf_eq_u i t ht.1]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hmin : τ_min ≤ τMat i j
            · have hdel_le : t - τMat i j ≤ a_k := by linarith [ht.2, hmin]
              rw [hf_eq_prev j _ hdel_le]
            · have hzero := (hψ_min i j).resolve_left hmin
              rw [hzero, hzero, zero_smul, zero_smul]
          rwa [← h_eq_rhs]
      exact ⟨f_next, hf_cont, hf_init, hf_deriv⟩)
    k

private lemma stepExtendRec_agree
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (τ τ_min K : ℝ) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ) (hK : 0 ≤ K)
    (τMat : ι → ι → ℝ) (hτ_upper : ∀ i j, τMat i j ≤ τ)
    (σMat : ι → κ → ℝ) (hσ_nonneg : ∀ i l, 0 ≤ σMat i l) (hσ_upper : ∀ i l, σMat i l ≤ τ)
    (ψ : ι → ι → ℝ → E → E → ℝ)
    (hψ_cont : ∀ i j, Continuous (fun p : ℝ × E × E ↦ ψ i j p.1 p.2.1 p.2.2))
    (hψ_range : ∀ i j t p q, 0 ≤ ψ i j t p q ∧ ψ i j t p q ≤ K)
    (hψ_min : ∀ i j, τ_min ≤ τMat i j ∨ ∀ t p q, ψ i j t p q = 0)
    (φ : ι → κ → ℝ → E → E → ℝ)
    (hφ_cont : ∀ i l, Continuous (fun p : ℝ × E × E ↦ φ i l p.1 p.2.1 p.2.2))
    (hφ_range : ∀ i l t p q, 0 ≤ φ i l t p q ∧ φ i l t p q ≤ K)
    (x₀ : ι → ℝ → E) (hx₀_cont : ∀ i, ContinuousOn (x₀ i) (Set.Icc (-τ) 0))
    (y : κ → ℝ → E) (hy_cont : ∀ l, ContinuousOn (y l) (Set.Ici (-τ))) :
    ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → ∀ i t, t ≤ (k₁ : ℝ) * τ_min →
      (stepExtendRec τ τ_min K hτ_min hτ_le hK τMat hτ_upper σMat hσ_nonneg hσ_upper
        ψ hψ_cont hψ_range hψ_min φ hφ_cont hφ_range x₀ hx₀_cont y hy_cont k₂).1 i t =
      (stepExtendRec τ τ_min K hτ_min hτ_le hK τMat hτ_upper σMat hσ_nonneg hσ_upper
        ψ hψ_cont hψ_range hψ_min φ hφ_cont hφ_range x₀ hx₀_cont y hy_cont k₁).1 i t := by
  intro k₁ k₂ hk
  induction hk with
  | refl => intro i t _; rfl
  | @step k hk ih =>
    intro i t ht
    have ht_le_k : t ≤ (k : ℝ) * τ_min := ht.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hτ_min.le)
    have hsucc :
        (stepExtendRec τ τ_min K hτ_min hτ_le hK τMat hτ_upper σMat hσ_nonneg hσ_upper
          ψ hψ_cont hψ_range hψ_min φ hφ_cont hφ_range x₀ hx₀_cont y hy_cont (k + 1)).1 i t =
        (stepExtendRec τ τ_min K hτ_min hτ_le hK τMat hτ_upper σMat hσ_nonneg hσ_upper
          ψ hψ_cont hψ_range hψ_min φ hφ_cont hφ_range x₀ hx₀_cont y hy_cont k).1 i t := by
      dsimp only [stepExtendRec]
      simp [ht_le_k]
    rw [hsucc, ih i t ht]

/-- **Global Forward Cauchy–Peano Existence by the Method of Steps**:
On a proper real inner product space `E` (in particular any finite-dimensional Euclidean space),
suppose `τ ≥ τ_min > 0`, `K ≥ 0`, all internal delays `τMat i j ∈ [0, τ]` satisfy
`τ_min ≤ τMat i j` whenever `ψ i j` is not identically zero, all external delays
`σMat i l ∈ [0, τ]`, and `ψ`, `φ` are continuous with values in `[0, K]`. Then for any continuous
initial histories `x₀ : ι → ℝ → E` on `[-τ, 0]` and continuous external leader trajectories
`y : κ → ℝ → E` on `[-τ, ∞)`, there exists a global forward trajectory `x : ι → ℝ → E` continuous
on `[-τ, ∞)`, agreeing with `x₀` on `[-τ, 0]`, and satisfying the delayed convex-averaging ODE
for every `t > 0`. Moreover, any initial and leader ball containment around a center `x_c`
propagates globally for all `t ≥ -τ`. -/
theorem exists_delayedAveraging_of_continuous
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {τ τ_min K : ℝ} (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ) (hK : 0 ≤ K)
    {τMat : ι → ι → ℝ} (hτ_nonneg : ∀ i j, 0 ≤ τMat i j) (hτ_upper : ∀ i j, τMat i j ≤ τ)
    {σMat : ι → κ → ℝ} (hσ_nonneg : ∀ i l, 0 ≤ σMat i l) (hσ_upper : ∀ i l, σMat i l ≤ τ)
    {ψ : ι → ι → ℝ → E → E → ℝ}
    (hψ_cont : ∀ i j, Continuous (fun p : ℝ × E × E ↦ ψ i j p.1 p.2.1 p.2.2))
    (hψ_range : ∀ i j t p q, 0 ≤ ψ i j t p q ∧ ψ i j t p q ≤ K)
    (hψ_min : ∀ i j, τ_min ≤ τMat i j ∨ ∀ t p q, ψ i j t p q = 0)
    {φ : ι → κ → ℝ → E → E → ℝ}
    (hφ_cont : ∀ i l, Continuous (fun p : ℝ × E × E ↦ φ i l p.1 p.2.1 p.2.2))
    (hφ_range : ∀ i l t p q, 0 ≤ φ i l t p q ∧ φ i l t p q ≤ K)
    (x₀ : ι → ℝ → E) (hx₀_cont : ∀ i, ContinuousOn (x₀ i) (Set.Icc (-τ) 0))
    (y : κ → ℝ → E) (hy_cont : ∀ l, ContinuousOn (y l) (Set.Ici (-τ))) :
    ∃ x : ι → ℝ → E,
      (∀ i : ι, ContinuousOn (x i) (Set.Ici (-τ))) ∧
      (∀ i : ι, ∀ t ∈ Set.Icc (-τ) 0, x i t = x₀ i t) ∧
      (∀ i : ι, ∀ t : ℝ, 0 < t →
        HasDerivAt (x i)
          (∑ j : ι, ψ i j t (x i t) (x j (t - τMat i j)) • (x j (t - τMat i j) - x i t) +
            ∑ l : κ, φ i l t (x i t) (y l (t - σMat i l)) • (y l (t - σMat i l) - x i t)) t) ∧
      (∀ x_c : E, ∀ R : ℝ, 0 ≤ R →
        (∀ i : ι, ∀ s ∈ Set.Icc (-τ) 0, ‖x₀ i s - x_c‖ ≤ R) →
        (∀ l : κ, ∀ s ≥ -τ, ‖y l s - x_c‖ ≤ R) →
        ∀ i : ι, ∀ t ≥ -τ, ‖x i t - x_c‖ ≤ R) := by
  let recSeq := stepExtendRec τ τ_min K hτ_min hτ_le hK τMat hτ_upper σMat hσ_nonneg hσ_upper
    ψ hψ_cont hψ_range hψ_min φ hφ_cont hφ_range x₀ hx₀_cont y hy_cont
  let kOf : ℝ → ℕ := fun t ↦ if t ≤ 0 then 0 else Nat.floor (t / τ_min) + 1
  have hkOf_gt : ∀ t : ℝ, t ≤ (kOf t : ℝ) * τ_min := fun t ↦ by
    dsimp [kOf]
    split_ifs with ht
    · simpa using ht
    · push Not at ht
      have hlt : t / τ_min < (Nat.floor (t / τ_min) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle : t < ((Nat.floor (t / τ_min) : ℝ) + 1) * τ_min := (div_lt_iff₀ hτ_min).mp hlt
      push_cast
      exact hle.le
  let x : ι → ℝ → E := fun i t ↦ (recSeq (kOf t)).1 i t
  have hx_eq_rec : ∀ k : ℕ, ∀ i, ∀ t ≤ (k : ℝ) * τ_min, x i t = (recSeq k).1 i t := by
    intro k i t ht
    dsimp [x]
    rcases le_total k (kOf t) with hle | hge
    · exact stepExtendRec_agree τ τ_min K hτ_min hτ_le hK τMat hτ_upper σMat hσ_nonneg hσ_upper
        ψ hψ_cont hψ_range hψ_min φ hφ_cont hφ_range x₀ hx₀_cont y hy_cont k (kOf t) hle i t ht
    · exact (stepExtendRec_agree τ τ_min K hτ_min hτ_le hK τMat hτ_upper σMat hσ_nonneg hσ_upper
        ψ hψ_cont hψ_range hψ_min φ hφ_cont hφ_range x₀ hx₀_cont y hy_cont
        (kOf t) k hge i t (hkOf_gt t)).symm
  have hx_init : ∀ i, ∀ t ∈ Set.Icc (-τ) 0, x i t = x₀ i t := fun i t ht ↦ by
    rw [hx_eq_rec 0 i t (by simpa using ht.2)]
    exact (recSeq 0).2.2.1 i t ht
  have hx_cont : ∀ i : ι, ContinuousOn (x i) (Set.Ici (-τ)) := by
    intro i t ht
    obtain ⟨k, hk⟩ := exists_nat_gt (t / τ_min)
    have ht_lt : t < ((k + 1 : ℕ) : ℝ) * τ_min := by
      have ht_lt_k : t < (k : ℝ) * τ_min := (div_lt_iff₀ hτ_min).mp hk
      have hle : (k : ℝ) * τ_min ≤ ((k + 1 : ℕ) : ℝ) * τ_min :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hτ_min.le
      exact lt_of_lt_of_le ht_lt_k hle
    have hrec_c := (recSeq (k + 1)).2.1 i t ⟨ht, ht_lt.le⟩
    have hev : Set.Ici (-τ) ∩ Set.Iio (((k + 1 : ℕ) : ℝ) * τ_min) ∈ 𝓝[Set.Ici (-τ)] t :=
      inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds ht_lt)
    have hc_eq :
        ContinuousWithinAt (x i) (Set.Ici (-τ) ∩ Set.Iio (((k + 1 : ℕ) : ℝ) * τ_min)) t := by
      have hmono : ContinuousWithinAt ((recSeq (k + 1)).1 i)
          (Set.Ici (-τ) ∩ Set.Iio (((k + 1 : ℕ) : ℝ) * τ_min)) t :=
        hrec_c.mono fun s hs ↦ ⟨hs.1, hs.2.le⟩
      exact hmono.congr (fun s hs ↦ hx_eq_rec (k + 1) i s hs.2.le)
        (hx_eq_rec (k + 1) i t ht_lt.le)
    exact hc_eq.mono_of_mem_nhdsWithin hev
  have hx_deriv : ∀ i : ι, ∀ t : ℝ, 0 < t →
      HasDerivAt (x i)
        (∑ j : ι, ψ i j t (x i t) (x j (t - τMat i j)) • (x j (t - τMat i j) - x i t) +
          ∑ l : κ, φ i l t (x i t) (y l (t - σMat i l)) • (y l (t - σMat i l) - x i t)) t := by
    intro i t ht
    let m : ℕ := Nat.floor (t / τ_min)
    have hm_le : (m : ℝ) * τ_min ≤ t :=
      (le_div_iff₀ hτ_min).mp (Nat.floor_le (div_nonneg ht.le hτ_min.le))
    have ht_lt : t < ((m + 1 : ℕ) : ℝ) * τ_min := by
      push_cast
      exact (div_lt_iff₀ hτ_min).mp (Nat.lt_floor_add_one (t / τ_min))
    let k : ℕ := m + 1
    have hRHS_eq : ∀ s : ℝ, s ≤ (k : ℝ) * τ_min → ∀ j : ι,
        ψ i j s (x i s) (x j (s - τMat i j)) • (x j (s - τMat i j) - x i s) =
        ψ i j s ((recSeq k).1 i s) ((recSeq k).1 j (s - τMat i j)) •
          ((recSeq k).1 j (s - τMat i j) - (recSeq k).1 i s) := by
      intro s hs j
      have hdel_le : s - τMat i j ≤ (k : ℝ) * τ_min := by linarith [hτ_nonneg i j]
      rw [hx_eq_rec k i s hs, hx_eq_rec k j (s - τMat i j) hdel_le]
    have hyRHS_eq : ∀ s : ℝ, s ≤ (k : ℝ) * τ_min → ∀ l : κ,
        φ i l s (x i s) (y l (s - σMat i l)) • (y l (s - σMat i l) - x i s) =
        φ i l s ((recSeq k).1 i s) (y l (s - σMat i l)) •
          (y l (s - σMat i l) - (recSeq k).1 i s) := by
      intro s hs l
      rw [hx_eq_rec k i s hs]
    rcases lt_or_eq_of_le hm_le with hm_lt | ht_eq
    · have hrec_d := (recSeq k).2.2.2 m (Nat.lt_succ_self m) t ⟨hm_lt.le, ht_lt.le⟩ i
      have hmem_nhds : Set.Icc ((m : ℝ) * τ_min) ((k : ℝ) * τ_min) ∈ 𝓝 t :=
        Icc_mem_nhds hm_lt ht_lt
      have h_at := hrec_d.hasDerivAt hmem_nhds
      have hcongr_ev : x i =ᶠ[𝓝 t] (recSeq k).1 i :=
        Filter.mem_of_superset hmem_nhds fun s hs ↦ hx_eq_rec k i s hs.2
      have h_at' := h_at.congr_of_eventuallyEq hcongr_ev
      have heq_t :
          (∑ j : ι, ψ i j t ((recSeq k).1 i t) ((recSeq k).1 j (t - τMat i j)) •
              ((recSeq k).1 j (t - τMat i j) - (recSeq k).1 i t) +
            ∑ l : κ, φ i l t ((recSeq k).1 i t) (y l (t - σMat i l)) •
              (y l (t - σMat i l) - (recSeq k).1 i t)) =
          (∑ j : ι, ψ i j t (x i t) (x j (t - τMat i j)) • (x j (t - τMat i j) - x i t) +
            ∑ l : κ, φ i l t (x i t) (y l (t - σMat i l)) • (y l (t - σMat i l) - x i t)) := by
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ (hRHS_eq t ht_lt.le j).symm
        · exact Finset.sum_congr rfl fun l _ ↦ (hyRHS_eq t ht_lt.le l).symm
      rwa [heq_t] at h_at'
    · rw [← ht_eq]
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hp
        · rw [hm0] at ht_eq
          simp [← ht_eq] at ht
        · exact hp
      obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have ht_eq_m' : ((m' + 1 : ℕ) : ℝ) * τ_min = (m : ℝ) * τ_min := by rw [hm']
      have hm_lt_k : (m : ℝ) * τ_min < (k : ℝ) * τ_min := ht_eq.trans_lt ht_lt
      have hR_raw := (recSeq k).2.2.2 m (Nat.lt_succ_self m) ((m : ℝ) * τ_min)
        ⟨le_rfl, hm_lt_k.le⟩ i
      have hR_congr : HasDerivWithinAt (x i)
          (∑ j : ι, ψ i j ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (x j ((m : ℝ) * τ_min - τMat i j)) •
              (x j ((m : ℝ) * τ_min - τMat i j) - x i ((m : ℝ) * τ_min)) +
            ∑ l : κ, φ i l ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (y l ((m : ℝ) * τ_min - σMat i l)) •
              (y l ((m : ℝ) * τ_min - σMat i l) - x i ((m : ℝ) * τ_min)))
          (Set.Icc ((m : ℝ) * τ_min) ((k : ℝ) * τ_min)) ((m : ℝ) * τ_min) := by
        refine (hR_raw.congr (fun s hs ↦ hx_eq_rec k i s hs.2)
          (hx_eq_rec k i _ hm_lt_k.le)).congr_deriv ?_
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ (hRHS_eq ((m : ℝ) * τ_min) hm_lt_k.le j).symm
        · exact Finset.sum_congr rfl fun l _ ↦ (hyRHS_eq ((m : ℝ) * τ_min) hm_lt_k.le l).symm
      have hR_Ici : HasDerivWithinAt (x i)
          (∑ j : ι, ψ i j ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (x j ((m : ℝ) * τ_min - τMat i j)) •
              (x j ((m : ℝ) * τ_min - τMat i j) - x i ((m : ℝ) * τ_min)) +
            ∑ l : κ, φ i l ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (y l ((m : ℝ) * τ_min - σMat i l)) •
              (y l ((m : ℝ) * τ_min - σMat i l) - x i ((m : ℝ) * τ_min)))
          (Set.Ici ((m : ℝ) * τ_min)) ((m : ℝ) * τ_min) :=
        hR_congr.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hm_lt_k)
      have hm'_lt : m' < k := by dsimp [k]; omega
      have hL_raw := (recSeq k).2.2.2 m' hm'_lt ((m : ℝ) * τ_min)
        ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m' ≤ m)) hτ_min.le,
          ht_eq_m'.ge⟩ i
      have hL_congr : HasDerivWithinAt (x i)
          (∑ j : ι, ψ i j ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (x j ((m : ℝ) * τ_min - τMat i j)) •
              (x j ((m : ℝ) * τ_min - τMat i j) - x i ((m : ℝ) * τ_min)) +
            ∑ l : κ, φ i l ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (y l ((m : ℝ) * τ_min - σMat i l)) •
              (y l ((m : ℝ) * τ_min - σMat i l) - x i ((m : ℝ) * τ_min)))
          (Set.Icc ((m' : ℝ) * τ_min) (((m' + 1 : ℕ) : ℝ) * τ_min)) ((m : ℝ) * τ_min) := by
        refine (hL_raw.congr (fun s hs ↦ hx_eq_rec k i s ((hs.2.trans ht_eq_m'.le).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hτ_min.le)))
          (hx_eq_rec k i _ hm_lt_k.le)).congr_deriv ?_
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ (hRHS_eq ((m : ℝ) * τ_min) hm_lt_k.le j).symm
        · exact Finset.sum_congr rfl fun l _ ↦ (hyRHS_eq ((m : ℝ) * τ_min) hm_lt_k.le l).symm
      have hm'_lt_m : (m' : ℝ) * τ_min < (m : ℝ) * τ_min := by
        rw [hm']; push_cast; linarith
      have hIcc_L : Set.Icc ((m' : ℝ) * τ_min) (((m' + 1 : ℕ) : ℝ) * τ_min) =
          Set.Icc ((m' : ℝ) * τ_min) ((m : ℝ) * τ_min) := by rw [ht_eq_m']
      rw [hIcc_L] at hL_congr
      have hL_Iic : HasDerivWithinAt (x i)
          (∑ j : ι, ψ i j ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (x j ((m : ℝ) * τ_min - τMat i j)) •
              (x j ((m : ℝ) * τ_min - τMat i j) - x i ((m : ℝ) * τ_min)) +
            ∑ l : κ, φ i l ((m : ℝ) * τ_min) (x i ((m : ℝ) * τ_min))
              (y l ((m : ℝ) * τ_min - σMat i l)) •
              (y l ((m : ℝ) * τ_min - σMat i l) - x i ((m : ℝ) * τ_min)))
          (Set.Iic ((m : ℝ) * τ_min)) ((m : ℝ) * τ_min) :=
        hL_congr.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hm'_lt_m)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
      exact hL_Iic.union hR_Ici
  refine ⟨x, hx_cont, hx_init, hx_deriv, fun x_c R hR hx0_b hy_b i t ht ↦ ?_⟩
  have hx_cont0 : ∀ i : ι, ContinuousOn (x i) (Set.Ici (0 - τ)) := by
    simpa [zero_sub] using hx_cont
  have hx0_b0 : ∀ i : ι, ∀ s ∈ Set.Icc (0 - τ) 0, ‖x i s - x_c‖ ≤ R := fun i s hs ↦ by
    rw [zero_sub] at hs
    rw [hx_init i s hs]
    exact hx0_b i s hs
  have hy_b0 : ∀ l : κ, ∀ s ≥ 0 - τ, ‖y l s - x_c‖ ≤ R := fun l s hs ↦ by
    rw [zero_sub] at hs
    exact hy_b l s hs
  exact norm_sub_center_le_of_external_coupling (T₀ := 0) (hτ_min.le.trans hτ_le) hR hx_cont0
    (fun i j ↦ ⟨hτ_nonneg i j, hτ_upper i j⟩) (fun i l ↦ ⟨hσ_nonneg i l, hσ_upper i l⟩)
    (fun i j s _ ↦ (hψ_range i j s _ _).1) (fun i l s _ ↦ (hφ_range i l s _ _).1)
    hx0_b0 hy_b0 hx_deriv i t (by simpa [zero_sub] using ht)

/-- **Autonomous Global Forward Cauchy–Peano Existence**:
Specialization of `PaperLib.Dynamics.exists_delayedAveraging_of_continuous` without external
leaders,
returning a trajectory `z : ι → ℝ → E` satisfying `IsDelayedAveragingOn z w τMat τ 0` for the
state-dependent weights `w i j t = ψ i j t (z i t) (z j (t - τMat i j))`. -/
theorem exists_isDelayedAveragingOn_of_continuous
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {τ τ_min K : ℝ} (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ) (hK : 0 ≤ K)
    {τMat : ι → ι → ℝ} (hτ_nonneg : ∀ i j, 0 ≤ τMat i j) (hτ_upper : ∀ i j, τMat i j ≤ τ)
    {ψ : ι → ι → ℝ → E → E → ℝ}
    (hψ_cont : ∀ i j, Continuous (fun p : ℝ × E × E ↦ ψ i j p.1 p.2.1 p.2.2))
    (hψ_range : ∀ i j t p q, 0 ≤ ψ i j t p q ∧ ψ i j t p q ≤ K)
    (hψ_min : ∀ i j, τ_min ≤ τMat i j ∨ ∀ t p q, ψ i j t p q = 0)
    (x₀ : ι → ℝ → E) (hx₀_cont : ∀ i, ContinuousOn (x₀ i) (Set.Icc (-τ) 0)) :
    ∃ z : ι → ℝ → E,
      (∀ i : ι, ∀ t ∈ Set.Icc (-τ) 0, z i t = x₀ i t) ∧
      IsDelayedAveragingOn z (fun i j t ↦ ψ i j t (z i t) (z j (t - τMat i j))) τMat τ 0 := by
  obtain ⟨z, hz_cont, hz_init, hz_deriv, _⟩ :=
    exists_delayedAveraging_of_continuous (κ := Empty) hτ_min hτ_le hK hτ_nonneg hτ_upper
      (σMat := fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l)
      hψ_cont hψ_range hψ_min (φ := fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l)
      (fun _ l ↦ Empty.elim l) x₀ hx₀_cont (fun l ↦ Empty.elim l) (fun l ↦ Empty.elim l)
  refine ⟨z, hz_init, ⟨?_, hτ_nonneg, hτ_upper, fun i j t _ ↦ (hψ_range i j t _ _).1, ?_⟩⟩
  · simpa [zero_sub] using hz_cont
  · intro i t ht
    simpa using hz_deriv i t ht

end PeanoStepExistence

/-! ### Concrete consensus and disconnected-cluster witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section PlanarWitnesses

private lemma norm_sub_three_le {F : Type*} [SeminormedAddCommGroup F] (a b c d : F) :
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := by
  calc ‖a - d‖ = ‖(a - b) + (b - c) + (c - d)‖ := by abel_nf
    _ ≤ ‖(a - b) + (b - c)‖ + ‖c - d‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ + ‖b - c‖ + ‖c - d‖ := add_le_add (norm_add_le _ _) le_rfl

/-- **Concrete nonlinear three-agent consensus witness in `EuclideanSpace ℝ (Fin 2)`**:
With unit delay `τ = 1`, algebraic-decay weights `1 / (2 * (1 + ‖p - q‖ ^ 2))` for `i ≠ j`
(and `0` on the diagonal), and constant initial histories `(1, 0)`, `(0, 1)`, `(-1, 0)`, there
exists a global forward solution `z` with `windowDiam z 1 0 = 2`, explicit exponential decay
`configDiam z t ≤ 2 * exp (-γ * (t - 2))` for all `t ≥ 0` where
`C = contractionFactorOne (1 / 10) 1 1 ∈ (0, 1)` and `γ = threeStepRate 1 1 C > 0`, and
asymptotic consensus `ConvergesToConsensus z`. -/
private theorem witness_nonlinear_threeAgent_consensus :
    let ψ : Fin 3 → Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i j _ p q ↦ if i = j then 0 else 1 / (2 * (1 + ‖p - q‖ ^ 2))
    let τMat : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
    let z₀ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i _ ↦
      WithLp.toLp 2 (if i = 0 then ![1, 0] else if i = 1 then ![0, 1] else ![-1, 0])
    let C : ℝ := contractionFactorOne (1 / 10) 1 1
    let γ : ℝ := threeStepRate 1 1 C
    ∃ z : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 0, z i t = z₀ i t) ∧
      IsDelayedAveragingOn z (fun i j t ↦ ψ i j t (z i t) (z j (t - τMat i j))) τMat 1 0 ∧
      windowDiam z 1 0 = 2 ∧
      0 < γ ∧
      (∀ t ≥ 0, configDiam z t ≤ 2 * Real.exp (-γ * (t - 2))) ∧
      ConvergesToConsensus z := by
  intro ψ τMat z₀ C γ
  have hψ_cont : ∀ i j : Fin 3, Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦ ψ i j p.1 p.2.1 p.2.2) := by
    intro i j
    dsimp [ψ]
    split_ifs
    · exact continuous_const
    · refine continuous_const.div ?_ fun p ↦ by positivity
      refine continuous_const.mul (continuous_const.add ?_)
      exact ((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)).norm.pow 2
  have hψ_range : ∀ i j : Fin 3, ∀ t : ℝ, ∀ p q : EuclideanSpace ℝ (Fin 2),
      0 ≤ ψ i j t p q ∧ ψ i j t p q ≤ (1 / 2 : ℝ) := by
    intro i j t p q
    dsimp [ψ]
    split_ifs
    · norm_num
    · have hden : (2 : ℝ) ≤ 2 * (1 + ‖p - q‖ ^ 2) := by nlinarith [sq_nonneg ‖p - q‖]
      refine ⟨by positivity, ?_⟩
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hz₀_cont : ∀ i : Fin 3, ContinuousOn (z₀ i) (Set.Icc (-1 : ℝ) 0) :=
    fun i ↦ continuousOn_const
  obtain ⟨z, hz_init, hz_avg⟩ := exists_isDelayedAveragingOn_of_continuous
    (τ := 1) (τ_min := 1) (K := 1 / 2) zero_lt_one le_rfl (by norm_num)
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) hψ_cont hψ_range
    (fun _ _ ↦ Or.inl le_rfl) z₀ hz₀_cont
  have hD0 : windowDiam z 1 0 = 2 := by
    have hcontWin : ∀ i : Fin 3, ContinuousOn (z i) (Set.Icc ((0 : ℕ) * 1 - 1) ((0 : ℕ) * 1)) := by
      intro i
      refine (hz_avg.continuousOn i).mono fun s hs ↦ ?_
      change 0 - 1 ≤ s
      linarith [hs.1]
    have hnorm_p02 : ‖z 0 0 - z 2 0‖ = 2 := by
      have h0 : z 0 0 = z₀ 0 0 := hz_init 0 0 ⟨by norm_num, le_rfl⟩
      have h2 : z 2 0 = z₀ 2 0 := hz_init 2 0 ⟨by norm_num, le_rfl⟩
      rw [h0, h2]
      dsimp [z₀]
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply]
      exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr (by norm_num)
    have hge : 2 ≤ windowDiam z 1 0 := by
      have hmem : (0 : ℝ) ∈ Set.Icc ((0 : ℕ) * (1 : ℝ) - 1) ((0 : ℕ) * 1) := by norm_num
      simpa [hnorm_p02] using norm_sub_le_windowDiam_of_mem hcontWin 0 2 hmem hmem
    have hle : windowDiam z 1 0 ≤ 2 := by
      rw [windowDiam_le_iff zero_le_one hcontWin]
      intro i j s hs t ht
      simp only [Nat.cast_zero, zero_mul, zero_sub] at hs ht
      rw [hz_init i s hs, hz_init j t ht]
      dsimp [z₀]
      fin_cases i <;> fin_cases j <;>
        · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply]
          exact Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
    exact le_antisymm hle hge
  have hw_sum : ∀ m : Fin 3, ∀ t : ℝ, 0 < t →
      ∑ l : Fin 3, ψ m l t (z m t) (z l (t - τMat m l)) ≤ (1 : ℝ) := by
    intro m t _
    have hm_zero : ψ m m t (z m t) (z m (t - τMat m m)) = 0 := by simp [ψ]
    have hle' : ∑ l : Fin 3, ψ m l t (z m t) (z l (t - τMat m l)) ≤
        (Finset.univ.erase m).sum (fun _ ↦ (1 / 2 : ℝ)) := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun l ↦ ψ m l t (z m t) (z l (t - τMat m l))) (Finset.mem_univ m)
      rw [← hsplit, hm_zero, zero_add]
      exact Finset.sum_le_sum fun l _ ↦ (hψ_range m l t _ _).2
    have hcard : (Finset.univ.erase m).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_fin]
    have hconst : (Finset.univ.erase m).sum (fun _ ↦ (1 / 2 : ℝ)) = 1 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
    exact hle'.trans_eq hconst
  have hw_lower : ∀ i k : Fin 3, i ≠ k → ∀ t : ℝ, 0 ≤ t →
      (1 / 10 : ℝ) ≤ ψ i k t (z i t) (z k (t - τMat i k)) := by
    intro i k hik t ht
    have hdel : ((0 : ℕ) : ℝ) * 1 - 1 ≤ t - 1 := by norm_num; linarith
    have hcur : ((0 : ℕ) : ℝ) * 1 - 1 ≤ t := by norm_num; linarith
    have hdist : ‖z i t - z k (t - 1)‖ ≤ 2 := by
      simpa [hD0] using hz_avg.norm_sub_le_windowDiam zero_le_one 0 i k hcur hdel
    have hsq : ‖z i t - z k (t - 1)‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg (z i t - z k (t - 1))]
    dsimp [ψ, τMat]
    rw [ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hstep : ∀ n : ℕ, 2 ≤ n →
      configDiam z ((n : ℝ) * 1) ≤ C * windowDiam z 1 (n - 2) := by
    intro n hn
    refine hz_avg.configDiam_le_contractionFactorOne zero_lt_one (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : (1 / 10 : ℝ) ≤ 1) hw_sum hn fun i j hij ↦ ?_
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
      revert hij
      fin_cases i <;> fin_cases j <;> decide
    refine Or.inl ⟨k, rfl, fun t ht ↦ ?_⟩
    have ht_nonneg : 0 ≤ t := by
      have h1 : ((n - 1 : ℕ) : ℝ) * 1 < t := ht.1
      linarith
    exact ⟨hw_lower i k hki.symm t ht_nonneg, hw_lower j k hkj.symm t ht_nonneg⟩
  have hC0 : 0 < C := contractionFactorOne_pos zero_lt_one (by norm_num) zero_lt_one
  have hC1 : C < 1 := contractionFactorOne_lt_one (by norm_num) zero_lt_one zero_lt_one
  have hγ_pos : 0 < γ := threeStepRate_pos zero_le_one zero_lt_one hC0 hC1
  have hdecay : ∀ t ≥ 0, configDiam z t ≤ 2 * Real.exp (-γ * (t - 2)) := fun t ht ↦ by
    simpa [hD0, γ, C] using hz_avg.configDiam_le_mul_exp zero_lt_one zero_le_one hw_sum hC0 hC1
      hstep ht
  have hconv : ConvergesToConsensus z :=
    hz_avg.convergesToConsensus_of_contraction zero_lt_one zero_le_one hw_sum hC0 hC1 hstep
  exact ⟨z, hz_init, hz_avg, hD0, hγ_pos, hdecay, hconv⟩

/-- **Disconnected two-cluster sharpness counterexample in `EuclideanSpace ℝ (Fin 2)`**:
For bounded-confidence weights `ψ _ _ _ p q = max 0 (1 - ‖p - q‖)`, unit delay `τ = 1`, and
two initially separated pairs `(0, 0), (0, 1/2)` and `(3, 0), (3, 1/2)`, there exists a global
delayed averaging trajectory `z` satisfying `IsDelayedAveragingOn z w τMat 1 0` with row sums
`≤ 4` (so all trapping and Grönwall estimates of `PaperLib.Dynamics.Flow.Consensus.Basic`
and `PaperLib.Dynamics.Flow.Consensus.Contraction`
hold), yet the inter-cluster distance stays at least `2` for all `t ≥ 0` and `z` fails to converge
to consensus. -/
private theorem witness_disconnected_twoCluster_noConsensus :
    let ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ p q ↦ max 0 (1 - ‖p - q‖)
    let τMat : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 1
    let z₀ : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i _ ↦
      WithLp.toLp 2 (if i = 0 then ![0, 0] else if i = 1 then ![0, 1 / 2] else
        if i = 2 then ![3, 0] else ![3, 1 / 2])
    ∃ z : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ i, ∀ t ∈ Set.Icc (-1 : ℝ) 0, z i t = z₀ i t) ∧
      IsDelayedAveragingOn z (fun i j t ↦ ψ t (z i t) (z j (t - τMat i j))) τMat 1 0 ∧
      (∀ i : Fin 4, ∀ t : ℝ, 0 < t → ∑ j : Fin 4, ψ t (z i t) (z j (t - τMat i j)) ≤ 4) ∧
      (∀ t ≥ 0, 2 ≤ configDiam z t) ∧
      ¬ ConvergesToConsensus z := by
  intro ψ τMat z₀
  have hψ_cont : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ψ p.1 p.2.1 p.2.2) := by
    dsimp [ψ]
    exact continuous_const.max (continuous_const.sub
      ((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).norm)
  have hψ_range : ∀ t p q, 0 ≤ ψ t p q ∧ ψ t p q ≤ (1 : ℝ) := fun t p q ↦ by
    dsimp [ψ]
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [norm_nonneg (p - q)])⟩
  let c₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let c₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
  let x₁₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i s ↦
    z₀ (⟨i.1, by omega⟩ : Fin 4) s
  let x₂₀ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i s ↦
    z₀ (⟨i.1 + 2, by omega⟩ : Fin 4) s
  obtain ⟨z₁, hz₁_cont, hz₁_init, hz₁_deriv, hz₁_ball⟩ :=
    exists_delayedAveraging_of_continuous (ι := Fin 2) (κ := Empty) zero_lt_one le_rfl
      zero_le_one (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
      (σMat := fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l)
      (fun _ _ ↦ hψ_cont) (fun _ _ t p q ↦ hψ_range t p q) (fun _ _ ↦ Or.inl le_rfl)
      (φ := fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l)
      x₁₀ (fun _ ↦ continuousOn_const) (fun l ↦ Empty.elim l) (fun l ↦ Empty.elim l)
  obtain ⟨z₂, hz₂_cont, hz₂_init, hz₂_deriv, hz₂_ball⟩ :=
    exists_delayedAveraging_of_continuous (ι := Fin 2) (κ := Empty) zero_lt_one le_rfl
      zero_le_one (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl)
      (σMat := fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l)
      (fun _ _ ↦ hψ_cont) (fun _ _ t p q ↦ hψ_range t p q) (fun _ _ ↦ Or.inl le_rfl)
      (φ := fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l) (fun _ l ↦ Empty.elim l)
      x₂₀ (fun _ ↦ continuousOn_const) (fun l ↦ Empty.elim l) (fun l ↦ Empty.elim l)
  have hz₁_rad : ∀ i : Fin 2, ∀ t ≥ -1, ‖z₁ i t - c₁‖ ≤ 1 / 2 := by
    refine hz₁_ball c₁ (1 / 2) (by norm_num) (fun i s _ ↦ ?_) (fun l ↦ Empty.elim l)
    fin_cases i <;>
      · dsimp [x₁₀, z₀, c₁]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have hz₂_rad : ∀ i : Fin 2, ∀ t ≥ -1, ‖z₂ i t - c₂‖ ≤ 1 / 2 := by
    refine hz₂_ball c₂ (1 / 2) (by norm_num) (fun i s _ ↦ ?_) (fun l ↦ Empty.elim l)
    fin_cases i <;>
      · dsimp [x₂₀, z₀, c₂]
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, by norm_num⟩
  have hc_dist : ‖c₁ - c₂‖ = 3 := by
    dsimp [c₁, c₂]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.sub_apply]
    exact (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr (by norm_num)
  let z : Fin 4 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i t ↦
    if h : i.1 < 2 then z₁ ⟨i.1, h⟩ t else z₂ ⟨i.1 - 2, by omega⟩ t
  have hz_init : ∀ i : Fin 4, ∀ t ∈ Set.Icc (-1 : ℝ) 0, z i t = z₀ i t := by
    intro i t ht
    fin_cases i <;> simp [z, hz₁_init, hz₂_init, x₁₀, x₂₀, z₀, ht]
  have hz_cont : ∀ i : Fin 4, ContinuousOn (z i) (Set.Ici (0 - 1)) := by
    intro i
    rw [zero_sub]
    fin_cases i <;> simp [z, hz₁_cont, hz₂_cont]
  have hdecouple12 : ∀ (i : Fin 2) (j : Fin 2), ∀ t : ℝ, 0 < t →
      ψ t (z₁ i t) (z₂ j (t - 1)) = 0 := by
    intro i j t ht
    have hnorm1 := hz₁_rad i t (by linarith)
    have hnorm2 := hz₂_rad j (t - 1) (by linarith)
    have htri := norm_sub_three_le c₁ (z₁ i t) (z₂ j (t - 1)) c₂
    have hgt : 2 ≤ ‖z₁ i t - z₂ j (t - 1)‖ := by
      rw [norm_sub_rev c₁ (z₁ i t), hc_dist] at htri
      linarith
    dsimp [ψ]
    exact max_eq_left (by linarith)
  have hdecouple21 : ∀ (i : Fin 2) (j : Fin 2), ∀ t : ℝ, 0 < t →
      ψ t (z₂ i t) (z₁ j (t - 1)) = 0 := by
    intro i j t ht
    have hnorm1 := hz₂_rad i t (by linarith)
    have hnorm2 := hz₁_rad j (t - 1) (by linarith)
    have htri := norm_sub_three_le c₁ (z₁ j (t - 1)) (z₂ i t) c₂
    have hgt : 2 ≤ ‖z₂ i t - z₁ j (t - 1)‖ := by
      rw [norm_sub_rev c₁ (z₁ j (t - 1)), norm_sub_rev (z₁ j (t - 1)) (z₂ i t), hc_dist] at htri
      linarith
    dsimp [ψ]
    exact max_eq_left (by linarith)
  have hz_deriv : ∀ i : Fin 4, ∀ t : ℝ, 0 < t →
      HasDerivAt (z i)
        (∑ j : Fin 4, ψ t (z i t) (z j (t - τMat i j)) • (z j (t - τMat i j) - z i t)) t := by
    intro i t ht
    have hsplit : ∀ f : Fin 4 → EuclideanSpace ℝ (Fin 2),
        ∑ j : Fin 4, f j = f 0 + f 1 + (f 2 + f 3) := by
      intro f; rw [Fin.sum_univ_four]; abel
    fin_cases i
    · have hd := hz₁_deriv 0 t ht
      simp only [Fin.sum_univ_two, Empty.elim] at hd
      convert hd using 1
      · ext s; simp [z]
      · rw [hsplit]
        simp [z, τMat, hdecouple12 0 0 t ht, hdecouple12 0 1 t ht]
    · have hd := hz₁_deriv 1 t ht
      simp only [Fin.sum_univ_two, Empty.elim] at hd
      convert hd using 1
      · ext s; simp [z]
      · rw [hsplit]
        simp [z, τMat, hdecouple12 1 0 t ht, hdecouple12 1 1 t ht]
    · have hd := hz₂_deriv 0 t ht
      simp only [Fin.sum_univ_two, Empty.elim] at hd
      convert hd using 1
      · ext s; simp [z]
      · rw [hsplit]
        simp [z, τMat, hdecouple21 0 0 t ht, hdecouple21 0 1 t ht]
    · have hd := hz₂_deriv 1 t ht
      simp only [Fin.sum_univ_two, Empty.elim] at hd
      convert hd using 1
      · ext s; simp [z]
      · rw [hsplit]
        simp [z, τMat, hdecouple21 1 0 t ht, hdecouple21 1 1 t ht]
  have hz_avg : IsDelayedAveragingOn z (fun i j t ↦ ψ t (z i t) (z j (t - τMat i j))) τMat 1 0 :=
    ⟨hz_cont, fun _ _ ↦ zero_le_one, fun _ _ ↦ le_rfl, fun _ _ t _ ↦ (hψ_range t _ _).1, hz_deriv⟩
  have hw_sum : ∀ i : Fin 4, ∀ t : ℝ, 0 < t →
      ∑ j : Fin 4, ψ t (z i t) (z j (t - τMat i j)) ≤ 4 := by
    intro i t _
    calc ∑ j : Fin 4, ψ t (z i t) (z j (t - τMat i j))
        ≤ ∑ _j : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hψ_range t _ _).2
      _ = 4 := by simp
  have hdiam_ge : ∀ t ≥ 0, 2 ≤ configDiam z t := by
    intro t ht
    have hnorm1 := hz₁_rad 0 t (by linarith)
    have hnorm2 := hz₂_rad 0 t (by linarith)
    have htri := norm_sub_three_le c₁ (z₁ 0 t) (z₂ 0 t) c₂
    have hge2 : 2 ≤ ‖z 0 t - z 2 t‖ := by
      have hz0 : z 0 t = z₁ 0 t := by simp [z]
      have hz2 : z 2 t = z₂ 0 t := by simp [z]
      rw [hz0, hz2]
      rw [norm_sub_rev c₁ (z₁ 0 t), hc_dist] at htri
      linarith
    exact hge2.trans (norm_sub_le_configDiam z t 0 2)
  have hnot_conv : ¬ ConvergesToConsensus z := by
    intro hconv
    rw [convergesToConsensus_iff, Metric.tendsto_atTop] at hconv
    obtain ⟨N, hN⟩ := hconv 1 zero_lt_one
    have hge := hdiam_ge (max N 0) (le_max_right N 0)
    have hlt := hN (max N 0) (le_max_left N 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (configDiam_nonneg z _)] at hlt
    linarith
  exact ⟨z, hz_init, hz_avg, hw_sum, hdiam_ge, hnot_conv⟩

end PlanarWitnesses

end PaperLib.Dynamics
