/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.TakensEmbedding.PeriodicOrbit
public import TauCeti.Geometry.Diffeomorphism.Topology

import PaperLib.Dynamics.TakensEmbedding.LocalPerturbation
import PaperLib.Dynamics.TakensEmbedding.PeriodicOpenness
import PaperLib.Dynamics.TakensEmbedding.Sard
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Density of Diffeomorphisms with Elementary Periodic Points

This module proves that on a compact Hausdorff boundaryless $C^\infty$ manifold $M$ modelled on a
finite-dimensional real normed space $E$, the set of $C^2$ diffeomorphisms having $N$-elementary
periodic points is dense in $\mathrm{Diff}^2(M)$ for the weak Whitney $C^2$ topology, proved
unconditionally under standard Lean axioms and accompanying
(`\label{sec:takens-periodic-perturbation}`).

This is the Kupka–Smale periodic-orbit perturbation step required in Takens' delay-embedding
theorem: every $C^2$ diffeomorphism can be approximated in the weak Whitney $C^2$ topology by one
whose periodic points of period at most $N$ are all $N$-elementary (meaning that at every minimal
periodic point of period $1 \le p \le N$, the return differential has separable characteristic
polynomial and no $m$-th root of unity as an eigenvalue for $1 \le m \le N$).

## Main declarations

* `Dynamics.dense_hasElementaryPeriodicPoints`: density in $\mathrm{Diff}^2(M)$ of the set of
  $C^2$ diffeomorphisms with $N$-elementary periodic points.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold TauCeti.ManifoldWeakWhitney TauCeti.DiffeomorphWeakWhitney

namespace Dynamics

section InductiveSetup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem contMDiff_diffeomorph_iterate (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :
    ∀ k : ℕ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (φ^[k])
  | 0 => contMDiff_id
  | k + 1 => by
    rw [Function.iterate_succ']
    exact φ.contMDiff.comp (contMDiff_diffeomorph_iterate φ k)

private def HasElementaryPeriodicPointsUpTo (N k : ℕ)
    (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ k → ∀ x : M, IsMinimalPeriodicPoint φ p x →
    IsElementaryEnd N (mfderivEnd (E := E) (φ^[p]) x)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem HasElementaryPeriodicPointsUpTo.bijective_mfderivEnd_iterate_sub_id
    {N k : ℕ} {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : HasElementaryPeriodicPointsUpTo N k φ)
    {j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) {x : M}
    (hx_per : ∃ p : ℕ, 1 ≤ p ∧ p ≤ k ∧ φ^[p] x = x) (hxj : φ^[j] x = x) :
    Function.Bijective (mfderivEnd (E := E) (φ^[j]) x - ContinuousLinearMap.id ℝ E) := by
  obtain ⟨p, ⟨m, hm_eq⟩, hmin⟩ := exists_isMinimalPeriodicPoint_of_iterate_eq hj1 hxj
  have ⟨hp1, hpx, hpmin⟩ := (isMinimalPeriodicPoint_def _ _ _).mp hmin
  obtain ⟨q, hq1, hqk, hxq⟩ := hx_per
  have hpq : p ≤ q := by
    by_contra hlt
    push Not at hlt
    exact hpmin q hq1 hlt hxq
  have hpk : p ≤ k := le_trans hpq hqk
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hm_eq
      omega
    · omega
  have hmN : m ≤ N := le_trans (Nat.le_mul_of_pos_left m hp1) (hm_eq ▸ hjN)
  have hmd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ := φ.contMDiff.mdifferentiable (by decide)
  rw [hm_eq, mfderivEnd_iterate_mul_of_fixed hmd hpx m]
  exact ((isElementaryEnd_def N _).mp (hφ p hp1 hpk x hmin)).1 m hm1 hmN

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem HasElementaryPeriodicPointsUpTo.finite_periodicPoints
    {N k : ℕ} (hkN : k ≤ N) {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ : HasElementaryPeriodicPointsUpTo N k φ) :
    {x : M | ∃ p : ℕ, 1 ≤ p ∧ p ≤ k ∧ φ^[p] x = x}.Finite := by
  have heq : {x : M | ∃ p : ℕ, 1 ≤ p ∧ p ≤ k ∧ φ^[p] x = x} =
      ⋃ p ∈ Finset.Icc 1 k, {x : M | φ^[p] x = x} := by
    ext x
    simp [Finset.mem_Icc, and_assoc]
  rw [heq]
  refine (Finset.finite_toSet _).biUnion fun p hp ↦ ?_
  simp only [Finset.mem_coe, Finset.mem_Icc] at hp
  exact finite_setOf_fixed_of_bijective_mfderivEnd_sub_id (contMDiff_diffeomorph_iterate φ p)
    fun x hx ↦
      hφ.bijective_mfderivEnd_iterate_sub_id hp.1 (le_trans hp.2 hkN) ⟨p, hp.1, hp.2, hx⟩ hx

private theorem exists_open_sep_periodic
    {N k : ℕ} (hkN : k + 1 ≤ N) {φ₀ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ₀ : HasElementaryPeriodicPointsUpTo N k φ₀) :
    let P_k : Set M := {x : M | ∃ p : ℕ, 1 ≤ p ∧ p ≤ k ∧ φ₀^[p] x = x}
    ∃ V₁ : Set M, IsOpen V₁ ∧ P_k ⊆ V₁ ∧
      ∀ z ∈ V₁ \ P_k, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → φ₀^[j] z ≠ z := by
  intro P_k
  have hloc : ∀ x ∈ P_k, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ z ∈ U, z ≠ x → ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → φ₀^[j] z ≠ z := by
    intro x hxP
    have hj_loc : ∀ j ∈ Finset.Icc 1 (k + 1), ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
        ∀ z ∈ U, z ≠ x → φ₀^[j] z ≠ z := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      by_cases hfix : φ₀^[j] x = x
      · have hnd := hφ₀.bijective_mfderivEnd_iterate_sub_id hj.1 (le_trans hj.2 hkN) hxP hfix
        obtain ⟨O, hO, hxO, hev⟩ := exists_mem_nhds_uniform_unique_fixed hfix hnd
        exact ⟨O, hO, hxO, fun z hzO hne hzf ↦ hne (hev.self_of_nhds z hzO x hxO hzf hfix)⟩
      · have hopen : IsOpen {z : M | φ₀^[j] z ≠ z} :=
          isClosed_diagonal.isOpen_compl.preimage
            ((φ₀.continuous.iterate j).prodMk continuous_id)
        exact ⟨{z : M | φ₀^[j] z ≠ z}, hopen, hfix, fun z hz _ ↦ hz⟩
    choose U hU_open hU_mem hU_neq using fun j : {j // j ∈ Finset.Icc 1 (k + 1)} ↦ hj_loc j.1 j.2
    refine ⟨⋂ j : {j // j ∈ Finset.Icc 1 (k + 1)}, U j,
      isOpen_iInter_of_finite fun j ↦ hU_open j,
      mem_iInter.mpr fun j ↦ hU_mem j, fun z hz hne j hj1 hjk ↦ ?_⟩
    exact hU_neq ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩⟩ z
      (mem_iInter.mp hz ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjk⟩⟩) hne
  have hcov : ∀ x : M, ∃ U : Set M, IsOpen U ∧ (x ∈ P_k → x ∈ U) ∧
      (x ∈ P_k → ∀ z ∈ U, z ≠ x → ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → φ₀^[j] z ≠ z) := by
    intro x
    by_cases hx : x ∈ P_k
    · obtain ⟨U, hU, hxU, hneq⟩ := hloc x hx
      exact ⟨U, hU, fun _ ↦ hxU, fun _ ↦ hneq⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hx, fun h ↦ absurd h hx⟩
  choose U hU_open hU_mem hU_neq using hcov
  refine ⟨⋃ x ∈ P_k, U x, isOpen_biUnion fun x _ ↦ hU_open x,
    fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hU_mem x hx⟩, fun z ⟨hzV, hznotP⟩ j hj1 hjk ↦ ?_⟩
  obtain ⟨x, hxP, hzU⟩ := mem_iUnion₂.mp hzV
  exact hU_neq x hxP z hzU (fun heq ↦ hznotP (heq ▸ hxP)) j hj1 hjk

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
private theorem exists_open_closure_subset_of_isCompact {C V : Set M}
    (hC : IsCompact C) (hV : IsOpen V) (hCV : C ⊆ V) :
    ∃ W : Set M, IsOpen W ∧ C ⊆ W ∧ closure W ⊆ V := by
  obtain ⟨W, U, hW_open, hU_open, hCW, hVcU, hdisj⟩ := normal_separation hC.isClosed
    hV.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hCV)
  refine ⟨W, hW_open, hCW, fun z hz ↦ ?_⟩
  by_contra hzV
  obtain ⟨y, hyU, hyW⟩ := mem_closure_iff.mp hz U hU_open (hVcU hzV)
  exact Set.disjoint_left.mp hdisj hyW hyU

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] in
private theorem iterate_eq_of_eq_on_preimage
    {φ₀ φ : M → M} {W₁ : Set M} (hinv : ∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w)
    {k : ℕ} {z : M} (hz : ∀ j ∈ Finset.range (k + 2), φ₀^[j] z ∈ W₁) :
    ∀ j : ℕ, j ≤ k + 1 → φ^[j] z = φ₀^[j] z
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := iterate_eq_of_eq_on_preimage hinv hz j (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact hinv (φ₀^[j] z) (by
      rw [← Function.iterate_succ_apply' φ₀]
      exact hz (j + 1) (Finset.mem_range.mpr (by omega)))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem inv_trans_of_eq_id_on
    {φ₀ : M → M} {φ σ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {W₁ : Set M}
    (hinv : ∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w)
    (hσ : ∀ y ∈ W₁, σ y = y) :
    ∀ w : M, φ₀ w ∈ W₁ → (φ.trans σ) w = φ₀ w := by
  intro w hw
  change σ (φ w) = φ₀ w
  rw [hinv w hw, hσ (φ₀ w) hw]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem hasElementaryPeriodicPointsUpTo_of_inv
    {N k : ℕ} {φ₀ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {W₁ V_safe B K : Set M}
    (hφ₀ : HasElementaryPeriodicPointsUpTo N k φ₀)
    (hV_open : IsOpen V_safe)
    (hV_eq : V_safe = ⋂ j ∈ Finset.range (k + 2), φ₀^[j] ⁻¹' W₁)
    (hM_cov : ∀ z : M, z ∈ V_safe ∨ z ∈ B ∨ z ∈ K)
    (hB_no : ∀ z ∈ B, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 → φ^[j] z ≠ z)
    (hK_no : ∀ z ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ k → φ^[j] z ≠ z)
    (hinv : ∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w) :
    HasElementaryPeriodicPointsUpTo N k φ := by
  intro p hp1 hpk x hmin
  have ⟨hp1', hpx, hpmin⟩ := (isMinimalPeriodicPoint_def _ _ _).mp hmin
  have hxV : x ∈ V_safe := by
    rcases hM_cov x with h | h | h
    · exact h
    · exact absurd hpx (hB_no x h p hp1 (by omega))
    · exact absurd hpx (hK_no x h p hp1 hpk)
  have hagree : ∀ z ∈ V_safe, ∀ j : ℕ, j ≤ k + 1 → φ^[j] z = φ₀^[j] z := by
    intro z hz j hj
    rw [hV_eq] at hz
    exact iterate_eq_of_eq_on_preimage hinv (fun r hr ↦ (mem_iInter₂.mp hz r hr)) j hj
  have hmin₀ : IsMinimalPeriodicPoint φ₀ p x := by
    rw [isMinimalPeriodicPoint_def]
    refine ⟨hp1', (hagree x hxV p (by omega)).symm.trans hpx, fun q hq1 hqp ↦ ?_⟩
    rw [← hagree x hxV q (by omega)]
    exact hpmin q hq1 hqp
  have hev : (φ^[p]) =ᶠ[𝓝 x] (φ₀^[p]) := by
    filter_upwards [hV_open.mem_nhds hxV] with z hz
    exact hagree z hz p (by omega)
  have hmf : mfderivEnd (E := E) (φ^[p]) x = mfderivEnd (E := E) (φ₀^[p]) x := by
    ext v
    rw [mfderivEnd_apply, mfderivEnd_apply, hev.mfderiv_eq]
    rfl
  rw [hmf]
  exact hφ₀ p hp1 hpk x hmin₀

end InductiveSetup

section StepA_Nondegeneracy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] in
private theorem iterate_trans_eq_of_disjoint_support
    {φ σ : M → M} {S : Set M} (hσ : ∀ y ∉ S, σ y = y)
    {k : ℕ} {z : M} (hdisj : ∀ j : ℕ, 1 ≤ j → j ≤ k → φ^[j] z ∉ S) :
    (∀ j : ℕ, j ≤ k → (σ ∘ φ)^[j] z = φ^[j] z) ∧
      (σ ∘ φ)^[k + 1] z = σ (φ^[k + 1] z) := by
  have hle : ∀ j : ℕ, j ≤ k → (σ ∘ φ)^[j] z = φ^[j] z := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega),
        Function.comp_apply]
      rw [← Function.iterate_succ_apply' φ]
      exact hσ _ (hdisj (j + 1) (by omega) hj)
  refine ⟨hle, ?_⟩
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hle k le_rfl, Function.comp_apply]

private theorem perturb_nondegenerate_on_chart_compact
    {k : ℕ} {W₁ : Set M} {x : M} {r δ : ℝ}
    {τ : E → (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    (hδ : 0 < δ)
    (hrt : closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ (extChartAt 𝓘(ℝ, E) x).target)
    (hrW : (extChartAt 𝓘(ℝ, E) x).symm '' closedBall (extChartAt 𝓘(ℝ, E) x x) r ⊆ (closure W₁)ᶜ)
    (hτ_cont : Continuous τ)
    (hτ0 : τ 0 = Diffeomorph.refl 𝓘(ℝ, E) M 2)
    (hτ_supp : ∀ d, ∀ z ∉ (extChartAt 𝓘(ℝ, E) x).symm '' closedBall (extChartAt 𝓘(ℝ, E) x x) r,
      τ d z = z)
    (hτ_trans : ∀ d, ‖d‖ < δ → ∀ z, z ∈ (extChartAt 𝓘(ℝ, E) x).source →
      extChartAt 𝓘(ℝ, E) x z ∈ closedBall (extChartAt 𝓘(ℝ, E) x x) (r / 2) →
      τ d z ∈ (extChartAt 𝓘(ℝ, E) x).source ∧
        extChartAt 𝓘(ℝ, E) x (τ d z) = extChartAt 𝓘(ℝ, E) x z + d)
    {D : Set M} {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {𝒲 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    (h𝒲_open : IsOpen 𝒲) (hφ𝒲 : φ ∈ 𝒲)
    (hD_src : D ⊆ (extChartAt 𝓘(ℝ, E) x).source)
    (hD_disj : ∀ z ∈ D, ∀ j : ℕ, 1 ≤ j → j ≤ k →
      φ^[j] z ∉ (extChartAt 𝓘(ℝ, E) x).symm '' closedBall (extChartAt 𝓘(ℝ, E) x x) r)
    (hD_ball : ∀ z ∈ D, φ^[k + 1] z ∈
      (extChartAt 𝓘(ℝ, E) x).symm '' ball (extChartAt 𝓘(ℝ, E) x x) (r / 2)) :
    ∃ d : E, ‖d‖ < δ ∧ φ.trans (τ d) ∈ 𝒲 ∧
      (∀ y ∈ W₁, τ d y = y) ∧
      ∀ z ∈ D, (φ.trans (τ d))^[k + 1] z = z →
        Function.Bijective
          (mfderivEnd (E := E) ((φ.trans (τ d))^[k + 1]) z - ContinuousLinearMap.id ℝ E) := by
  set e := extChartAt 𝓘(ℝ, E) x
  set c := e x
  set S : Set M := e.symm '' closedBall c r
  set B : Set M := e.symm '' ball c (r / 2)
  have hS_closed : IsClosed S :=
    ((isCompact_closedBall c r).image_of_continuousOn
      ((continuousOn_extChartAt_symm x).mono hrt)).isClosed
  have hB_open : IsOpen B := by
    have hBeq : B = e.source ∩ e ⁻¹' ball c (r / 2) := by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hut : u ∈ e.target := hrt (ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [Metric.nonempty_ball.mp ⟨u, hu⟩]) hu))
        refine ⟨e.map_target hut, ?_⟩
        change e (e.symm u) ∈ ball c (r / 2)
        rwa [e.right_inv hut]
      · rintro ⟨hzs, hzb⟩
        exact ⟨e z, hzb, e.left_inv hzs⟩
    rw [hBeq]
    exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
      Metric.isOpen_ball
  have hcont_pert : Continuous (fun d : E ↦ φ.trans (τ d)) :=
    continuous_diffeomorph_trans.comp (continuous_const.prodMk hτ_cont)
  have hpert0 : φ.trans (τ 0) = φ := by
    ext z
    simp [hτ0]
  have hnhds : (fun d : E ↦ φ.trans (τ d)) ⁻¹' 𝒲 ∈ 𝓝 (0 : E) :=
    (h𝒲_open.preimage hcont_pert).mem_nhds (by simpa [hpert0] using hφ𝒲)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp hnhds
  set δ' : ℝ := min δ δ₁
  have hδ' : 0 < δ' := lt_min hδ hδ₁
  let f : E → E := fun u ↦ e (φ^[k + 1] (e.symm u)) - u
  have hf_diff : ∀ u ∈ e '' D, DifferentiableAt ℝ f u := by
    rintro _ ⟨z, hzD, rfl⟩
    have hzs : z ∈ e.source := hD_src hzD
    have hzt : e z ∈ e.target := e.map_source hzs
    have hfzB : φ^[k + 1] z ∈ B := hD_ball z hzD
    have hfz_src : φ^[k + 1] z ∈ e.source := by
      rcases hfzB with ⟨u, hu, heq⟩
      rw [← heq]
      exact e.map_target (hrt (ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [Metric.nonempty_ball.mp ⟨u, hu⟩]) hu)))
    have hmd_it : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[k + 1]) z :=
      (contMDiff_diffeomorph_iterate φ (k + 1)).mdifferentiable (by decide) z
    have hmd_e : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (φ^[k + 1] z) :=
      mdifferentiableAt_extChartAt (by simpa [e, extChartAt_source] using hfz_src)
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e z) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hzt
      rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
    have hcomp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ φ^[k + 1] ∘ e.symm) (e z) :=
      hmd_e.comp_of_eq (e z) (hmd_it.comp_of_eq (e z) hmd_symm (e.left_inv hzs))
        (congrArg (φ^[k + 1]) (e.left_inv hzs))
    exact (mdifferentiableAt_iff_differentiableAt.mp hcomp).sub differentiableAt_id
  obtain ⟨y, hy_norm, hy_reg⟩ := exists_regular_value_norm_lt hf_diff hδ'
  set d : E := -y
  have hd_norm : ‖d‖ < δ' := by simpa [d] using hy_norm
  have hd_lt : ‖d‖ < δ := lt_of_lt_of_le hd_norm (min_le_left _ _)
  have hd_mem : φ.trans (τ d) ∈ 𝒲 :=
    hball₁ (mem_ball_zero_iff.mpr (lt_of_lt_of_le hd_norm (min_le_right _ _)))
  refine ⟨d, hd_lt, hd_mem, fun w hwW ↦ hτ_supp d w fun hwS ↦ hrW hwS (subset_closure hwW), ?_⟩
  intro z hzD hzf
  set φ' := φ.trans (τ d)
  have hφ'_coe : (⇑φ' : M → M) = (⇑(τ d)) ∘ ⇑φ := rfl
  have hdisj_ev : ∀ᶠ w in 𝓝 z, ∀ j ∈ Finset.Icc 1 k, φ^[j] w ∉ S := by
    refine (Finset.finite_toSet (Finset.Icc 1 k)).eventually_all.mpr fun j hj ↦ ?_
    simp only [Finset.mem_coe, Finset.mem_Icc] at hj
    exact (hS_closed.isOpen_compl.preimage (φ.continuous.iterate j)).mem_nhds
      (hD_disj z hzD j hj.1 hj.2)
  have hball_ev : ∀ᶠ w in 𝓝 z, φ^[k + 1] w ∈ B :=
    (hB_open.preimage (φ.continuous.iterate (k + 1))).mem_nhds (hD_ball z hzD)
  have hiter_ev : (φ'^[k + 1]) =ᶠ[𝓝 z] (fun w ↦ τ d (φ^[k + 1] w)) := by
    filter_upwards [hdisj_ev] with w hw
    rw [hφ'_coe]
    exact (iterate_trans_eq_of_disjoint_support (hτ_supp d)
      (fun j hj1 hjk ↦ hw j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩))).2
  have hchart_ev : (fun u ↦ e (φ'^[k + 1] (e.symm u)) - u) =ᶠ[𝓝 (e z)] (fun u ↦ f u + d) := by
    have hzs : z ∈ e.source := hD_src hzD
    have hcont_symm : ContinuousAt e.symm (e z) :=
      (continuousOn_extChartAt_symm x).continuousAt
        ((isOpen_extChartAt_target x).mem_nhds (e.map_source hzs))
    have hpre1 : ∀ᶠ u in 𝓝 (e z), φ'^[k + 1] (e.symm u) = τ d (φ^[k + 1] (e.symm u)) :=
      hcont_symm.eventually (by rw [e.left_inv hzs]; exact hiter_ev)
    have hpre2 : ∀ᶠ u in 𝓝 (e z), φ^[k + 1] (e.symm u) ∈ B :=
      hcont_symm.eventually (by rw [e.left_inv hzs]; exact hball_ev)
    filter_upwards [hpre1, hpre2] with u hu1 hu2
    rcases hu2 with ⟨v, hv, hv_eq⟩
    have hvt : v ∈ e.target := hrt (ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [Metric.nonempty_ball.mp ⟨v, hv⟩]) hv))
    have hsrc_v : φ^[k + 1] (e.symm u) ∈ e.source := hv_eq ▸ e.map_target hvt
    have hcb_v : e (φ^[k + 1] (e.symm u)) ∈ closedBall c (r / 2) := by
      rw [← hv_eq, e.right_inv hvt]
      exact ball_subset_closedBall hv
    have htrans := (hτ_trans d hd_lt _ hsrc_v hcb_v).2
    rw [hu1, htrans]
    dsimp only [f]
    abel
  have hval : f (e z) = y := by
    have h0 := hchart_ev.self_of_nhds
    dsimp only at h0
    rw [e.left_inv (hD_src hzD), hzf, sub_self] at h0
    have : f (e z) + (-y) = 0 := h0.symm
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
  have hbij_f : Function.Bijective (fderiv ℝ f (e z)) :=
    hy_reg (e z) ⟨z, hzD, rfl⟩ hval
  have hfd_eq : fderiv ℝ (fun u ↦ e (φ'^[k + 1] (e.symm u)) - u) (e z) = fderiv ℝ f (e z) := by
    rw [hchart_ev.fderiv_eq]
    exact ((hf_diff (e z) ⟨z, hzD, rfl⟩).hasFDerivAt.add (hasFDerivAt_const d (e z))).fderiv.trans
      (by simp)
  have hmd_φ' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ'^[k + 1]) z :=
    (contMDiff_diffeomorph_iterate φ' (k + 1)).mdifferentiable (by decide) z
  have hfd_sub : fderiv ℝ (fun u ↦ e (φ'^[k + 1] (e.symm u)) - u) (e z) =
      fderiv ℝ (e ∘ φ'^[k + 1] ∘ e.symm) (e z) - ContinuousLinearMap.id ℝ E := by
    have hzs : z ∈ e.source := hD_src hzD
    have hzt : e z ∈ e.target := e.map_source hzs
    have hmd_e : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e (φ'^[k + 1] z) :=
      mdifferentiableAt_extChartAt (by simpa [e, extChartAt_source, hzf] using hzs)
    have hmd_symm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e z) := by
      have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E)) hzt
      rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
    have hda : DifferentiableAt ℝ (e ∘ φ'^[k + 1] ∘ e.symm) (e z) :=
      mdifferentiableAt_iff_differentiableAt.mp
        (hmd_e.comp_of_eq (e z) (hmd_φ'.comp_of_eq (e z) hmd_symm (e.left_inv hzs))
          (congrArg (φ'^[k + 1]) (e.left_inv hzs)))
    exact (hda.hasFDerivAt.sub (hasFDerivAt_id (e z))).fderiv
  rw [← hfd_eq, hfd_sub] at hbij_f
  exact (bijective_fderiv_extChartAt_sub_id_iff hmd_φ' (hD_src hzD) hzf).mp hbij_f

private theorem exists_nondegenerate_on_compact
    {k : ℕ} {φ₀ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    {W₁ K : Set M} {𝒰₁ : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ (closure W₁)ᶜ)
    (h𝒰₁_open : IsOpen 𝒰₁) (hφ₀𝒰₁ : φ₀ ∈ 𝒰₁)
    (hK_no : ∀ z ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ k → φ₀^[j] z ≠ z) :
    ∃ φ₁ ∈ 𝒰₁, (∀ w : M, φ₀ w ∈ W₁ → φ₁ w = φ₀ w) ∧
      ∀ z ∈ K, φ₁^[k + 1] z = z →
        Function.Bijective
          (mfderivEnd (E := E) (φ₁^[k + 1]) z - ContinuousLinearMap.id ℝ E) := by
  classical
  have hcover_point : ∀ x ∈ K, ∃ D : Set M, IsCompact D ∧ x ∈ interior D ∧
      ∃ 𝒪 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), IsOpen 𝒪 ∧ φ₀ ∈ 𝒪 ∧
      (∀ φ ∈ 𝒪, ∀ 𝒲 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), IsOpen 𝒲 → φ ∈ 𝒲 →
        (∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w) →
        ∃ φ' ∈ 𝒲, (∀ w : M, φ₀ w ∈ W₁ → φ' w = φ₀ w) ∧
          ∀ z ∈ D, φ'^[k + 1] z = z →
            Function.Bijective
              (mfderivEnd (E := E) (φ'^[k + 1]) z - ContinuousLinearMap.id ℝ E)) := by
    intro x hxK
    by_cases hfix : φ₀^[k + 1] x = x
    · set F_orb : Set M := Set.range (fun j : Fin k ↦ φ₀^[j.1 + 1] x)
      have hF_closed : IsClosed F_orb := (Set.finite_range _).isClosed
      have hx_not_F : x ∉ F_orb := by
        rintro ⟨j, hj⟩
        exact hK_no x hxK (j.1 + 1) (by omega) j.2 hj
      let U : Set M := (closure W₁)ᶜ ∩ F_orbᶜ
      have hU_open : IsOpen U := isClosed_closure.isOpen_compl.inter hF_closed.isOpen_compl
      have hxU : x ∈ U := ⟨hK_sub hxK, hx_not_F⟩
      obtain ⟨r, hr, δ, hδ, τ, hrt, hrU, hτ_cont, hτ0, hτ_supp, hτ_trans⟩ :=
        exists_chart_translation_diffeomorph_family (E := E) x hU_open hxU
      set e := extChartAt 𝓘(ℝ, E) x
      set S : Set M := e.symm '' closedBall (e x) r
      set B : Set M := e.symm '' ball (e x) (r / 2)
      have hS_closed : IsClosed S :=
        ((isCompact_closedBall (e x) r).image_of_continuousOn
          ((continuousOn_extChartAt_symm x).mono hrt)).isClosed
      have hB_open : IsOpen B := by
        have hBeq : B = e.source ∩ e ⁻¹' ball (e x) (r / 2) := by
          ext z
          constructor
          · rintro ⟨u, hu, rfl⟩
            have hut : u ∈ e.target := hrt (ball_subset_closedBall
              (Metric.ball_subset_ball (by linarith) hu))
            refine ⟨e.map_target hut, ?_⟩
            change e (e.symm u) ∈ ball (e x) (r / 2)
            rwa [e.right_inv hut]
          · rintro ⟨hzs, hzb⟩
            exact ⟨e z, hzb, e.left_inv hzs⟩
        rw [hBeq]
        exact (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
          Metric.isOpen_ball
      let O : Set M :=
        e.source ∩ (⋂ j ∈ Finset.Icc 1 k, φ₀^[j] ⁻¹' Sᶜ) ∩ φ₀^[k + 1] ⁻¹' B
      have hO_open : IsOpen O :=
        ((isOpen_extChartAt_source x).inter
          (isOpen_biInter_finset fun j _ ↦
            hS_closed.isOpen_compl.preimage (φ₀.continuous.iterate j))).inter
          (hB_open.preimage (φ₀.continuous.iterate (k + 1)))
      have hxO : x ∈ O := by
        refine ⟨⟨mem_extChartAt_source x, mem_iInter₂.mpr fun j hj ↦ ?_⟩, ?_⟩
        · rw [Finset.mem_Icc] at hj
          intro hmemS
          have hmemU : φ₀^[j] x ∈ U := hrU hmemS
          exact hmemU.2 ⟨⟨j - 1, by omega⟩, by
            dsimp only
            rw [Nat.sub_add_cancel hj.1]⟩
        · change φ₀^[k + 1] x ∈ B
          rw [hfix]
          exact ⟨e x, Metric.mem_ball_self (half_pos hr), e.left_inv (mem_extChartAt_source x)⟩
      obtain ⟨D, hD_open, hxD, hD_cl⟩ :=
        exists_open_closure_subset_of_isCompact isCompact_singleton hO_open
          (singleton_subset_iff.mpr hxO)
      set D' : Set M := closure D
      have hD'_cpt : IsCompact D' := isClosed_closure.isCompact
      have hx_int : x ∈ interior D' := by
        have hxD_int : x ∈ interior D := by
          rw [hD_open.interior_eq]
          exact hxD rfl
        exact interior_mono subset_closure hxD_int
      let 𝒪 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
        (⋂ j ∈ Finset.Icc 1 k, {φ | ∀ z ∈ D', φ^[j] z ∈ Sᶜ}) ∩
          {φ | ∀ z ∈ D', φ^[k + 1] z ∈ B}
      have h𝒪_open : IsOpen 𝒪 :=
        (isOpen_biInter_finset fun j _ ↦
          isOpen_setOf_mapsTo_on_compact hD'_cpt hS_closed.isOpen_compl j).inter
          (isOpen_setOf_mapsTo_on_compact hD'_cpt hB_open (k + 1))
      have hφ₀𝒪 : φ₀ ∈ 𝒪 := by
        refine ⟨mem_iInter₂.mpr fun j hj z hzD' ↦ ?_, fun z hzD' ↦ (hD_cl hzD').2⟩
        exact mem_iInter₂.mp (hD_cl hzD').1.2 j hj
      refine ⟨D', hD'_cpt, hx_int, 𝒪, h𝒪_open, hφ₀𝒪, fun φ hφ𝒪 𝒲 h𝒲_open hφ𝒲 hinv ↦ ?_⟩
      obtain ⟨d, _, hmem𝒲, hτW₁, hnd⟩ := perturb_nondegenerate_on_chart_compact
        hδ hrt (hrU.trans inter_subset_left) hτ_cont hτ0 hτ_supp hτ_trans
        h𝒲_open hφ𝒲 (fun z hz ↦ (hD_cl hz).1.1)
        (fun z hz j hj1 hjk ↦ mem_iInter₂.mp hφ𝒪.1 j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) z hz)
        hφ𝒪.2
      exact ⟨φ.trans (τ d), hmem𝒲, inv_trans_of_eq_id_on hinv hτW₁, hnd⟩
    · have hopen_neq : IsOpen {z : M | φ₀^[k + 1] z ≠ z} :=
        isClosed_diagonal.isOpen_compl.preimage
          ((φ₀.continuous.iterate (k + 1)).prodMk continuous_id)
      obtain ⟨D, hD_open, hxD, hD_cl⟩ :=
        exists_open_closure_subset_of_isCompact isCompact_singleton hopen_neq
          (singleton_subset_iff.mpr hfix)
      set D' : Set M := closure D
      have hD'_cpt : IsCompact D' := isClosed_closure.isCompact
      have hx_int : x ∈ interior D' := by
        have hxD_int : x ∈ interior D := by
          rw [hD_open.interior_eq]
          exact hxD rfl
        exact interior_mono subset_closure hxD_int
      let 𝒪 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := {φ | ∀ z ∈ D', φ^[k + 1] z ≠ z}
      refine ⟨D', hD'_cpt, hx_int, 𝒪, isOpen_setOf_no_fixed_on_compact hD'_cpt (k + 1),
        fun z hz ↦ hD_cl hz, fun φ hφ𝒪 𝒲 _ hφ𝒲 hinv ↦
          ⟨φ, hφ𝒲, hinv, fun z hzD' hzf ↦ absurd hzf (hφ𝒪 z hzD')⟩⟩
  have hcov : ∀ x : M, ∃ D : Set M, IsCompact D ∧ (x ∈ K → x ∈ interior D) ∧
      ∃ 𝒪 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), IsOpen 𝒪 ∧ φ₀ ∈ 𝒪 ∧
      (x ∈ K → ∀ φ ∈ 𝒪, ∀ 𝒲 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M), IsOpen 𝒲 → φ ∈ 𝒲 →
        (∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w) →
        ∃ φ' ∈ 𝒲, (∀ w : M, φ₀ w ∈ W₁ → φ' w = φ₀ w) ∧
          ∀ z ∈ D, φ'^[k + 1] z = z →
            Function.Bijective
              (mfderivEnd (E := E) (φ'^[k + 1]) z - ContinuousLinearMap.id ℝ E)) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨D, hDc, hxint, 𝒪, h𝒪o, hφ₀𝒪, hstep⟩ := hcover_point x hx
      exact ⟨D, hDc, fun _ ↦ hxint, 𝒪, h𝒪o, hφ₀𝒪, fun _ ↦ hstep⟩
    · exact ⟨∅, isCompact_empty, fun h ↦ absurd h hx, Set.univ, isOpen_univ, trivial,
        fun h ↦ absurd h hx⟩
  choose D hD_cpt hD_int 𝒪 h𝒪_open hφ₀𝒪 hstep using hcov
  obtain ⟨t, htK, ht_fin, ht_cov⟩ := hK_cpt.elim_finite_subcover_image
    (fun x _ ↦ isOpen_interior (s := D x))
    fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hD_int x hx⟩
  let 𝒰₂ : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) := 𝒰₁ ∩ ⋂ x ∈ ht_fin.toFinset, 𝒪 x
  have h𝒰₂_open : IsOpen 𝒰₂ :=
    h𝒰₁_open.inter (isOpen_biInter_finset fun x _ ↦ h𝒪_open x)
  have hφ₀𝒰₂ : φ₀ ∈ 𝒰₂ := ⟨hφ₀𝒰₁, mem_iInter₂.mpr fun x _ ↦ hφ₀𝒪 x⟩
  have hind : ∀ l : List M, (∀ x ∈ l, x ∈ ht_fin.toFinset) →
      ∃ φ ∈ 𝒰₂, (∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w) ∧
        ∀ x ∈ l, ∀ z ∈ D x, φ^[k + 1] z = z →
          Function.Bijective
            (mfderivEnd (E := E) (φ^[k + 1]) z - ContinuousLinearMap.id ℝ E) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨φ₀, hφ₀𝒰₂, fun _ _ ↦ rfl, fun _ hx ↦ by simp at hx⟩
    | cons x xs ih =>
      intro hl
      obtain ⟨φ, hφ𝒰₂, hinv, hprev⟩ := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
      have hx_mem : x ∈ ht_fin.toFinset := hl x List.mem_cons_self
      have hxK : x ∈ K := htK (ht_fin.mem_toFinset.mp hx_mem)
      let D_prev : Set M := ⋃ y ∈ xs.toFinset, D y
      have hD_prev_cpt : IsCompact D_prev :=
        Finset.isCompact_biUnion _ fun y _ ↦ hD_cpt y
      let 𝒲 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
        𝒰₂ ∩ {ψ | ∀ z ∈ D_prev, ψ^[k + 1] z = z →
          Function.Bijective
            (mfderivEnd (E := E) (ψ^[k + 1]) z - ContinuousLinearMap.id ℝ E)}
      have h𝒲_open : IsOpen 𝒲 :=
        h𝒰₂_open.inter (isOpen_setOf_fixed_nondegenerate_on_compact hD_prev_cpt (k + 1))
      have hφ𝒲 : φ ∈ 𝒲 := by
        refine ⟨hφ𝒰₂, fun z hzD hzf ↦ ?_⟩
        obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hzD
        exact hprev y (List.mem_toFinset.mp hy) z hzy hzf
      obtain ⟨φ', hφ'𝒲, hinv', hnd_x⟩ := hstep x hxK φ
        (mem_iInter₂.mp hφ𝒰₂.2 x hx_mem) 𝒲 h𝒲_open hφ𝒲 hinv
      refine ⟨φ', hφ'𝒲.1, hinv', fun y hy z hzD hzf ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hyxs
      · exact hnd_x z hzD hzf
      · exact hφ'𝒲.2 z (mem_iUnion₂.mpr ⟨y, List.mem_toFinset.mpr hyxs, hzD⟩) hzf
  obtain ⟨φ₁, hφ₁𝒰₂, hinv₁, hnd₁⟩ := hind ht_fin.toFinset.toList fun x hx ↦
    Finset.mem_toList.mp hx
  refine ⟨φ₁, hφ₁𝒰₂.1, hinv₁, fun z hzK hzf ↦ ?_⟩
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht_cov hzK)
  exact hnd₁ x (Finset.mem_toList.mpr (ht_fin.mem_toFinset.mpr hx)) z (interior_subset hzx) hzf

end StepA_Nondegeneracy

section StepB_ElementaryAndMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem isElementaryEnd_mfderivEnd_iterate_orbit
    {N k : ℕ} {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {x : M}
    (hfix : φ^[k] x = x)
    (hel : IsElementaryEnd N (mfderivEnd (E := E) (φ^[k]) x)) (j : ℕ) :
    IsElementaryEnd N (mfderivEnd (E := E) (φ^[k]) (φ^[j] x)) := by
  have hmd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) φ := φ.contMDiff.mdifferentiable (by decide)
  have hbij : Function.Bijective (mfderivEnd (E := E) (φ^[j]) x) :=
    bijective_mfderivEnd_iterate φ j x
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (mfderivEnd (E :=
      E) (φ^[j]) x).toLinearMap hbij).toContinuousLinearEquiv
  have he_apply : ∀ v : E, e v = mfderivEnd (E := E) (φ^[j]) x v := fun _ ↦ rfl
  have hcomm :
      (mfderivEnd (E := E) (φ^[k]) (φ^[j] x)).comp (mfderivEnd (E := E) (φ^[j]) x) =
        (mfderivEnd (E := E) (φ^[j]) x).comp (mfderivEnd (E := E) (φ^[k]) x) := by
    rw [← mfderivEnd_iterate_add hmd k j x, add_comm k j, mfderivEnd_iterate_add hmd j k x, hfix]
  have hconj : mfderivEnd (E := E) (φ^[k]) (φ^[j] x) =
      (e.toContinuousLinearMap.comp (mfderivEnd (E := E) (φ^[k]) x)).comp
        e.symm.toContinuousLinearMap := by
    ext v
    have h1 := DFunLike.congr_fun hcomm (e.symm v)
    simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
    rw [← he_apply, e.apply_symm_apply, ← he_apply] at h1
    exact h1
  rw [hconj]
  exact (isElementaryEnd_conj e N _).mpr hel

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
private theorem eventuallyEq_iterate_trans_of_notMem_closure
    {φ σ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M} {U : Set M}
    (hσ : ∀ w ∉ U, σ w = w) {y : M} :
    ∀ m : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ m → φ^[j] y ∉ closure U) →
      ((φ.trans σ)^[m]) =ᶠ[𝓝 y] (φ^[m])
  | 0, _ => Filter.EventuallyEq.rfl
  | m + 1, h => by
    have ih : ((φ.trans σ)^[m]) =ᶠ[𝓝 y] (φ^[m]) :=
      eventuallyEq_iterate_trans_of_notMem_closure hσ m fun j hj1 hjm ↦ h j hj1 (by omega)
    have hopen : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    have hlast : φ^[m + 1] y ∈ (closure U)ᶜ := h (m + 1) (by omega) le_rfl
    have hev_out : ∀ᶠ z in 𝓝 y, φ (φ^[m] z) ∉ closure U := by
      have h1 : (φ^[m + 1]) ⁻¹' (closure U)ᶜ ∈ 𝓝 y :=
        (hopen.preimage (φ.continuous.iterate (m + 1))).mem_nhds hlast
      filter_upwards [h1] with z hz
      simpa only [mem_preimage, mem_compl_iff, Function.iterate_succ_apply'] using hz
    filter_upwards [ih, hev_out] with z hz_ih hz_out
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hz_ih]
    exact hσ (φ (φ^[m] z)) fun hmem ↦ hz_out (subset_closure hmem)

private theorem perturb_orbit_elementary
    {N k : ℕ} (hkN : k + 1 ≤ N)
    {φ₀ φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    {W₁ : Set M} {𝒰₁ : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)}
    (h𝒰₁_open : IsOpen 𝒰₁) (hφ𝒰₁ : φ ∈ 𝒰₁)
    (hinv : ∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w)
    (hnd_all : ∀ y : M, φ^[k + 1] y = y →
      Function.Bijective (mfderivEnd (E := E) (φ^[k + 1]) y - ContinuousLinearMap.id ℝ E))
    {x : M} (hxW : x ∈ (closure W₁)ᶜ) (hmin_x : IsMinimalPeriodicPoint φ (k + 1) x) :
    ∃ φ' ∈ 𝒰₁, (∀ w : M, φ₀ w ∈ W₁ → φ' w = φ₀ w) ∧
      {y : M | φ'^[k + 1] y = y} = {y : M | φ^[k + 1] y = y} ∧
      (∀ y : M, φ^[k + 1] y = y → φ' y = φ y) ∧
      (∀ y : M, φ^[k + 1] y = y → (∀ r : ℕ, φ^[r] x ≠ y) →
        mfderivEnd (E := E) (φ'^[k + 1]) y = mfderivEnd (E := E) (φ^[k + 1]) y) ∧
      (∀ r : ℕ, IsElementaryEnd N (mfderivEnd (E := E) (φ'^[k + 1]) (φ'^[r] x))) ∧
      (∀ y : M, φ'^[k + 1] y = y →
        Function.Bijective (mfderivEnd (E := E) (φ'^[k + 1]) y - ContinuousLinearMap.id ℝ E)) := by
  have ⟨_, hmin_fix, hmin_lt⟩ := (isMinimalPeriodicPoint_def _ _ _).mp hmin_x
  set S_fix : Set M := {y : M | φ^[k + 1] y = y}
  have hcont_it : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (φ^[k + 1]) :=
    contMDiff_diffeomorph_iterate φ (k + 1)
  have hS_fin : S_fix.Finite :=
    finite_setOf_fixed_of_bijective_mfderivEnd_sub_id hcont_it hnd_all
  have hS_diff_closed : IsClosed (S_fix \ {x}) := (hS_fin.subset sdiff_subset).isClosed
  let V_open : Set M := (closure W₁)ᶜ ∩ (S_fix \ {x})ᶜ
  have hV_open : IsOpen V_open := isClosed_closure.isOpen_compl.inter hS_diff_closed.isOpen_compl
  have hxV : x ∈ V_open := ⟨hxW, fun h ↦ h.2 rfl⟩
  obtain ⟨U_x, hU_open, hxU, hU_cl⟩ :=
    exists_open_closure_subset_of_isCompact isCompact_singleton hV_open
      (singleton_subset_iff.mpr hxV)
  have hxU' : x ∈ U_x := hxU rfl
  obtain ⟨L, t₀, ht₀, hray⟩ := exists_linear_perturbation_ray_isElementaryEnd
    (mfderivEnd (E := E) (φ^[k + 1]) x) (bijective_mfderivEnd_iterate φ (k + 1) x) N
  obtain ⟨δ, hδ, σ, hσ_cont, hσ0, hσ_supp, hσ_fix, hσ_fd⟩ :=
    exists_chart_linear_diffeomorph_family (E := E) x hU_open hxU' L
  have hcont_pert : Continuous (fun t : ℝ ↦ φ.trans (σ t)) :=
    continuous_diffeomorph_trans.comp (continuous_const.prodMk hσ_cont)
  have hpert0 : φ.trans (σ 0) = φ := by
    ext z
    simp [hσ0]
  have hfix_ev := exists_mem_nhds_fixed_eq_of_nondegenerate hnd_all
  have hboth_nhds : {ψ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M |
      ψ ∈ 𝒰₁ ∧ ((∀ y : M, φ^[k + 1] y = y → ψ^[k + 1] y = y) →
        {y : M | ψ^[k + 1] y = y} = S_fix)} ∈ 𝓝 φ :=
    Filter.inter_mem (h𝒰₁_open.mem_nhds hφ𝒰₁) hfix_ev
  have ht_nhds : (fun t : ℝ ↦ φ.trans (σ t)) ⁻¹' {ψ |
      ψ ∈ 𝒰₁ ∧ ((∀ y : M, φ^[k + 1] y = y → ψ^[k + 1] y = y) →
        {y : M | ψ^[k + 1] y = y} = S_fix)} ∈ 𝓝 (0 : ℝ) :=
    hcont_pert.continuousAt.preimage_mem_nhds (by simpa [hpert0] using hboth_nhds)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.mp ht_nhds
  set t : ℝ := min (min δ t₀) δ₁ / 2
  have ht_pos : 0 < t := by positivity
  have ht_lt_δ : t < δ := by
    have : t < min (min δ t₀) δ₁ := half_lt_self (lt_min (lt_min hδ ht₀) hδ₁)
    exact lt_of_lt_of_le this ((min_le_left _ _).trans (min_le_left _ _))
  have ht_lt_t₀ : t < t₀ := by
    have : t < min (min δ t₀) δ₁ := half_lt_self (lt_min (lt_min hδ ht₀) hδ₁)
    exact lt_of_lt_of_le this ((min_le_left _ _).trans (min_le_right _ _))
  have ht_lt_δ₁ : t < δ₁ := by
    have : t < min (min δ t₀) δ₁ := half_lt_self (lt_min (lt_min hδ ht₀) hδ₁)
    exact lt_of_lt_of_le this (min_le_right _ _)
  have hmem_ball : t ∈ Metric.ball (0 : ℝ) δ₁ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_δ₁
  set φ' : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M := φ.trans (σ t)
  have hφ'_props := hball₁ hmem_ball
  have hσ_W₁ : ∀ w ∈ W₁, σ t w = w := fun w hw ↦
    hσ_supp t w fun hwU ↦ (hU_cl (subset_closure hwU)).1 (subset_closure hw)
  have hinv' : ∀ w : M, φ₀ w ∈ W₁ → φ' w = φ₀ w := inv_trans_of_eq_id_on hinv hσ_W₁
  have hS_inv : ∀ y ∈ S_fix, φ y ∈ S_fix := fun y hy ↦ by
    change φ^[k + 1] (φ y) = φ y
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hy]
  have hagree_S : ∀ y : M, φ^[k + 1] y = y → φ' y = φ y := fun y hy ↦ by
    change σ t (φ y) = φ y
    by_cases hfy : φ y = x
    · rw [hfy, hσ_fix t]
    · exact hσ_supp t (φ y) fun hmem ↦ (hU_cl (subset_closure hmem)).2 ⟨hS_inv y hy, hfy⟩
  have hagree_S_iter : ∀ y : M, φ^[k + 1] y = y → ∀ m : ℕ, φ'^[m] y = φ^[m] y := by
    intro y hy m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      have hfm : φ^[m] y ∈ S_fix := by
        change φ^[k + 1] (φ^[m] y) = φ^[m] y
        rw [← Function.iterate_add_apply, add_comm (k + 1) m, Function.iterate_add_apply, hy]
      exact hagree_S (φ^[m] y) hfm
  have hfix_eq : {y : M | φ'^[k + 1] y = y} = S_fix :=
    hφ'_props.2 fun y hy ↦ (hagree_S_iter y hy (k + 1)).trans hy
  have hmf_other : ∀ y : M, φ^[k + 1] y = y → (∀ r : ℕ, φ^[r] x ≠ y) →
      mfderivEnd (E := E) (φ'^[k + 1]) y = mfderivEnd (E := E) (φ^[k + 1]) y := by
    intro y hy hnot_orb
    have hev : (φ'^[k + 1]) =ᶠ[𝓝 y] (φ^[k + 1]) := by
      refine eventuallyEq_iterate_trans_of_notMem_closure (hσ_supp t) (k + 1) fun j _ _ hcl ↦ ?_
      have hfjS : φ^[j] y ∈ S_fix := by
        change φ^[k + 1] (φ^[j] y) = φ^[j] y
        rw [← Function.iterate_add_apply, add_comm (k + 1) j, Function.iterate_add_apply, hy]
      have hne_x : φ^[j] y ≠ x := by
        intro heq
        have hper : φ^[k + 1 - j % (k + 1)] x = y := by
          have h1 : φ^[j % (k + 1)] y = x := by
            have hdiv : j = (k + 1) * (j / (k + 1)) + j % (k + 1) :=
              (Nat.div_add_mod j (k + 1)).symm
            have h2 : φ^[j] y = φ^[j % (k + 1)] y := by
              conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply]
              have hmul : φ^[(k + 1) * (j / (k + 1))] y = y := by
                rw [Function.iterate_mul]
                exact Function.IsFixedPt.iterate hy (j / (k + 1))
              rw [hmul]
            exact h2.symm.trans heq
          rw [← h1, ← Function.iterate_add_apply,
            Nat.sub_add_cancel (Nat.mod_lt j (Nat.succ_pos k)).le, hy]
        exact hnot_orb (k + 1 - j % (k + 1)) hper
      exact (hU_cl hcl).2 ⟨hfjS, hne_x⟩
    ext v
    rw [mfderivEnd_apply, mfderivEnd_apply, hev.mfderiv_eq]
    rfl
  have hmf_x_eq : mfderivEnd (E := E) (φ'^[k + 1]) x =
      (ContinuousLinearMap.id ℝ E + t • L).comp (mfderivEnd (E := E) (φ^[k + 1]) x) := by
    have hk_ev : (φ'^[k]) =ᶠ[𝓝 x] (φ^[k]) := by
      refine eventuallyEq_iterate_trans_of_notMem_closure (hσ_supp t) k fun j hj1 hjk hcl ↦ ?_
      have hfjS : φ^[j] x ∈ S_fix := by
        change φ^[k + 1] (φ^[j] x) = φ^[j] x
        rw [← Function.iterate_add_apply, add_comm (k + 1) j, Function.iterate_add_apply, hmin_fix]
      exact (hU_cl hcl).2 ⟨hfjS, hmin_lt j hj1 (by omega)⟩
    have hkp1_ev : (φ'^[k + 1]) =ᶠ[𝓝 x] (⇑(σ t) ∘ φ^[k + 1]) := by
      filter_upwards [hk_ev] with z hz
      rw [Function.iterate_succ_apply', hz]
      change σ t (φ (φ^[k] z)) = σ t (φ^[k + 1] z)
      rw [← Function.iterate_succ_apply' φ]
    have hmd_σ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (σ t) x :=
      (σ t).contMDiff.mdifferentiable (by decide) x
    have hmd_it : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ^[k + 1]) x :=
      hcont_it.mdifferentiable (by decide) x
    have hcomp : mfderivEnd (E := E) (φ'^[k + 1]) x =
        (mfderivEnd (E := E) (σ t) x).comp (mfderivEnd (E := E) (φ^[k + 1]) x) := by
      ext v
      rw [mfderivEnd_apply, ContinuousLinearMap.comp_apply, mfderivEnd_apply, mfderivEnd_apply,
        hkp1_ev.mfderiv_eq, mfderiv_comp x (hmin_fix.symm ▸ hmd_σ) hmd_it, hmin_fix]
      rfl
    have hσ_mf : mfderivEnd (E := E) (σ t) x = ContinuousLinearMap.id ℝ E + t • L := by
      ext v
      rw [mfderivEnd_apply, hmd_σ.mfderiv_eq_fderiv_extChartAt_conj (y := x) (hσ_fix t),
        hσ_fd t (by rwa [abs_of_pos ht_pos])]
      rfl
    rw [hcomp, hσ_mf]
  have hel_x : IsElementaryEnd N (mfderivEnd (E := E) (φ'^[k + 1]) x) := by
    rw [hmf_x_eq]
    exact hray t ht_pos ht_lt_t₀
  have hfix'_x : φ'^[k + 1] x = x := (hagree_S_iter x hmin_fix (k + 1)).trans hmin_fix
  have hel_orb : ∀ r : ℕ, IsElementaryEnd N (mfderivEnd (E := E) (φ'^[k + 1]) (φ'^[r] x)) :=
    isElementaryEnd_mfderivEnd_iterate_orbit hfix'_x hel_x
  have hnd' : ∀ y : M, φ'^[k + 1] y = y →
      Function.Bijective (mfderivEnd (E := E) (φ'^[k + 1]) y - ContinuousLinearMap.id ℝ E) := by
    intro y hy'
    have hy : φ^[k + 1] y = y := by
      have : y ∈ {z : M | φ'^[k + 1] z = z} := hy'
      rwa [hfix_eq] at this
    by_cases horb : ∃ r : ℕ, φ^[r] x = y
    · obtain ⟨r, rfl⟩ := horb
      rw [← hagree_S_iter x hmin_fix r]
      have helr := (isElementaryEnd_def N _).mp (hel_orb r)
      simpa only [pow_one] using helr.1 1 le_rfl (by omega)
    · push Not at horb
      rw [hmf_other y hy horb]
      exact hnd_all y hy
  exact ⟨φ', hφ'_props.1, hinv', hfix_eq, hagree_S, hmf_other, hel_orb, hnd'⟩

private theorem step_elementary_periodic_points
    {N k : ℕ} (hkN : k + 1 ≤ N)
    {φ₀ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M}
    (hφ₀ : HasElementaryPeriodicPointsUpTo N k φ₀)
    {𝒰 : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)} (h𝒰_open : IsOpen 𝒰) (hφ₀𝒰 : φ₀ ∈ 𝒰) :
    ∃ φ ∈ 𝒰, HasElementaryPeriodicPointsUpTo N (k + 1) φ := by
  classical
  set P_k : Set M := {x : M | ∃ p : ℕ, 1 ≤ p ∧ p ≤ k ∧ φ₀^[p] x = x}
  have hP_fin : P_k.Finite := hφ₀.finite_periodicPoints (by omega)
  obtain ⟨V₁, hV₁_open, hP_V₁, hV₁_sep⟩ := exists_open_sep_periodic hkN hφ₀
  have hP_inv : ∀ j : ℕ, ∀ x ∈ P_k, φ₀^[j] x ∈ P_k := by
    rintro j x ⟨p, hp1, hpk, hxp⟩
    refine ⟨p, hp1, hpk, ?_⟩
    rw [← Function.iterate_add_apply, add_comm p j, Function.iterate_add_apply, hxp]
  let V_pre : Set M := ⋂ j ∈ Finset.range (k + 2), φ₀.symm^[j] ⁻¹' V₁
  have hV_pre_open : IsOpen V_pre :=
    isOpen_biInter_finset fun j _ ↦ hV₁_open.preimage (φ₀.symm.continuous.iterate j)
  have hP_V_pre : P_k ⊆ V_pre := by
    intro x hxP
    refine mem_iInter₂.mpr fun j _ ↦ hP_V₁ ?_
    obtain ⟨p, hp1, hpk, hxp⟩ := hxP
    refine ⟨p, hp1, hpk, ?_⟩
    have hsymm_comm : ∀ m : ℕ, φ₀^[p] (φ₀.symm^[m] x) = φ₀.symm^[m] (φ₀^[p] x) := by
      have hstep : ∀ y : M, φ₀^[p] (φ₀.symm y) = φ₀.symm (φ₀^[p] y) := by
        intro y
        apply φ₀.injective
        change φ₀ (φ₀^[p] (φ₀.symm y)) = φ₀ (φ₀.symm (φ₀^[p] y))
        rw [φ₀.apply_symm_apply, ← Function.iterate_succ_apply' φ₀,
          Function.iterate_succ_apply φ₀, φ₀.apply_symm_apply]
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
    rw [hsymm_comm j, hxp]
  obtain ⟨W₀, hW₀_open, hP_W₀, hW₀_cl⟩ :=
    exists_open_closure_subset_of_isCompact hP_fin.isCompact hV_pre_open hP_V_pre
  obtain ⟨W₁, hW₁_open, hP_W₁, hW₁_cl⟩ :=
    exists_open_closure_subset_of_isCompact hP_fin.isCompact hW₀_open hP_W₀
  let V_safe : Set M := ⋂ j ∈ Finset.range (k + 2), φ₀^[j] ⁻¹' W₁
  let U_buf : Set M := ⋃ j ∈ Finset.range (k + 2), φ₀^[j] ⁻¹' W₀
  let K : Set M := U_bufᶜ
  let B : Set M := closure U_buf \ V_safe
  have hV_safe_open : IsOpen V_safe :=
    isOpen_biInter_finset fun j _ ↦ hW₁_open.preimage (φ₀.continuous.iterate j)
  have hU_buf_open : IsOpen U_buf :=
    isOpen_biUnion fun j _ ↦ hW₀_open.preimage (φ₀.continuous.iterate j)
  have hP_Vsafe : P_k ⊆ V_safe := fun x hx ↦
    mem_iInter₂.mpr fun j _ ↦ hP_W₁ (hP_inv j x hx)
  have hK_cpt : IsCompact K := hU_buf_open.isClosed_compl.isCompact
  have hB_cpt : IsCompact B := (isClosed_closure.inter hV_safe_open.isClosed_compl).isCompact
  have hcl_Ubuf : closure U_buf ⊆ V₁ := by
    have hcl_eq : closure U_buf = ⋃ j ∈ Finset.range (k + 2), closure (φ₀^[j] ⁻¹' W₀) :=
      (Finset.finite_toSet _).closure_biUnion _
    rw [hcl_eq]
    refine iUnion₂_subset fun j hj z hz ↦ ?_
    have hpre_cl : closure (φ₀^[j] ⁻¹' W₀) ⊆ φ₀^[j] ⁻¹' closure W₀ :=
      (φ₀.continuous.iterate j).closure_preimage_subset W₀
    have hmem : φ₀^[j] z ∈ closure W₀ := hpre_cl hz
    have hsymm_eq : φ₀.symm^[j] (φ₀^[j] z) = z := by
      have : Function.LeftInverse φ₀.symm φ₀ := φ₀.symm_apply_apply
      exact this.iterate j z
    have hmemV : φ₀.symm^[j] (φ₀^[j] z) ∈ V₁ := mem_iInter₂.mp (hW₀_cl hmem) j hj
    rwa [hsymm_eq] at hmemV
  have hB_sub : B ⊆ V₁ \ P_k := fun z ⟨hz1, hz2⟩ ↦ ⟨hcl_Ubuf hz1, fun hP ↦ hz2 (hP_Vsafe hP)⟩
  have hK_sub_W₁ : K ⊆ (closure W₁)ᶜ := fun z hzK hclW₁ ↦
    hzK (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), hW₁_cl hclW₁⟩)
  have hK_no₀ : ∀ z ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ k → φ₀^[j] z ≠ z := fun z hzK j hj1 hjk hzf ↦
    hzK (mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), hP_W₀ ⟨j, hj1, hjk, hzf⟩⟩)
  have hM_cov : ∀ z : M, z ∈ V_safe ∨ z ∈ B ∨ z ∈ K := fun z ↦ by
    by_cases h1 : z ∈ V_safe
    · exact Or.inl h1
    · by_cases h2 : z ∈ closure U_buf
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inr fun hU ↦ h2 (subset_closure hU))
  let 𝒰₁ : Set (M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) :=
    𝒰 ∩ (⋂ j ∈ Finset.Icc 1 (k + 1), {φ | ∀ z ∈ B, φ^[j] z ≠ z}) ∩
      (⋂ j ∈ Finset.Icc 1 k, {φ | ∀ z ∈ K, φ^[j] z ≠ z})
  have h𝒰₁_open : IsOpen 𝒰₁ :=
    (h𝒰_open.inter
      (isOpen_biInter_finset fun j _ ↦ isOpen_setOf_no_fixed_on_compact hB_cpt j)).inter
      (isOpen_biInter_finset fun j _ ↦ isOpen_setOf_no_fixed_on_compact hK_cpt j)
  have hφ₀𝒰₁ : φ₀ ∈ 𝒰₁ := by
    refine ⟨⟨hφ₀𝒰, mem_iInter₂.mpr fun j hj z hzB ↦ ?_⟩, mem_iInter₂.mpr fun j hj z hzK ↦ ?_⟩
    · rw [Finset.mem_Icc] at hj
      exact hV₁_sep z (hB_sub hzB) j hj.1 hj.2
    · rw [Finset.mem_Icc] at hj
      exact hK_no₀ z hzK j hj.1 hj.2
  -- Step A: perturb to make all fixed points of `φ₁^[k+1]` on `K` nondegenerate
  obtain ⟨φ₁, hφ₁𝒰₁, hinv₁, hnd₁_K⟩ :=
    exists_nondegenerate_on_compact hK_cpt hK_sub_W₁ h𝒰₁_open hφ₀𝒰₁ hK_no₀
  have hagree_V_safe : ∀ (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M),
      (∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w) →
      ∀ z ∈ V_safe, ∀ j : ℕ, j ≤ k + 1 → φ^[j] z = φ₀^[j] z := by
    intro φ hinv z hz j hj
    exact iterate_eq_of_eq_on_preimage hinv (fun r hr ↦ mem_iInter₂.mp hz r hr) j hj
  have hVsafe_sub_Ubuf : V_safe ⊆ U_buf := fun z hz ↦
    mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega),
      hW₁_cl (subset_closure (mem_iInter₂.mp hz 0 (Finset.mem_range.mpr (by omega))))⟩
  have hnd₁_all : ∀ y : M, φ₁^[k + 1] y = y →
      Function.Bijective (mfderivEnd (E := E) (φ₁^[k + 1]) y - ContinuousLinearMap.id ℝ E) := by
    intro y hy
    rcases hM_cov y with hyV | hyB | hyK
    · have hy₀ : φ₀^[k + 1] y = y := (hagree_V_safe φ₁ hinv₁ y hyV (k + 1) le_rfl).symm.trans hy
      have hyP : y ∈ P_k := by
        by_contra hnotP
        exact hV₁_sep y ⟨hcl_Ubuf (subset_closure (hVsafe_sub_Ubuf hyV)), hnotP⟩
          (k + 1) (by omega) le_rfl hy₀
      have hev : (φ₁^[k + 1]) =ᶠ[𝓝 y] (φ₀^[k + 1]) := by
        filter_upwards [hV_safe_open.mem_nhds hyV] with z hz
        exact hagree_V_safe φ₁ hinv₁ z hz (k + 1) le_rfl
      have hmf : mfderivEnd (E := E) (φ₁^[k + 1]) y = mfderivEnd (E := E) (φ₀^[k + 1]) y := by
        ext v
        rw [mfderivEnd_apply, mfderivEnd_apply, hev.mfderiv_eq]
        rfl
      rw [hmf]
      exact hφ₀.bijective_mfderivEnd_iterate_sub_id (by omega) hkN hyP hy₀
    · exact absurd hy
        (mem_iInter₂.mp hφ₁𝒰₁.1.2 (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) y hyB)
    · exact hnd₁_K y hyK hy
  -- Step B: induct over the finite set `F = Fix(φ₁^[k+1]) \ P_k` to make all orbits N-elementary
  set S_fix : Set M := {y : M | φ₁^[k + 1] y = y}
  have hS_fin : S_fix.Finite :=
    finite_setOf_fixed_of_bijective_mfderivEnd_sub_id (contMDiff_diffeomorph_iterate φ₁ (k + 1))
      hnd₁_all
  have hF_sub_K : S_fix \ P_k ⊆ K := by
    intro y ⟨hyS, hynotP⟩
    rcases hM_cov y with hyV | hyB | hyK
    · have hy₀ : φ₀^[k + 1] y = y := (hagree_V_safe φ₁ hinv₁ y hyV (k + 1) le_rfl).symm.trans hyS
      exact absurd hy₀ (hV₁_sep y ⟨hcl_Ubuf (subset_closure (hVsafe_sub_Ubuf hyV)), hynotP⟩
        (k + 1) (by omega) le_rfl)
    · exact absurd hyS (mem_iInter₂.mp hφ₁𝒰₁.1.2 (k + 1)
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) y hyB)
    · exact hyK
  have hF_fin : (S_fix \ P_k).Finite := hS_fin.subset sdiff_subset
  let F_fin : Finset M := hF_fin.toFinset
  have hstepB : ∀ (n : ℕ), ∀ (φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M) (G : Finset M),
      φ ∈ 𝒰₁ →
      (∀ w : M, φ₀ w ∈ W₁ → φ w = φ₀ w) →
      {y : M | φ^[k + 1] y = y} = S_fix →
      (∀ y : M, φ^[k + 1] y = y →
        Function.Bijective (mfderivEnd (E := E) (φ^[k + 1]) y - ContinuousLinearMap.id ℝ E)) →
      G ⊆ F_fin →
      (∀ y ∈ G, IsElementaryEnd N (mfderivEnd (E := E) (φ^[k + 1]) y)) →
      (F_fin \ G).card ≤ n →
      ∃ φ' ∈ 𝒰₁, (∀ w : M, φ₀ w ∈ W₁ → φ' w = φ₀ w) ∧
        {y : M | φ'^[k + 1] y = y} = S_fix ∧
        ∀ y ∈ F_fin, IsElementaryEnd N (mfderivEnd (E := E) (φ'^[k + 1]) y) := by
    intro n
    induction n with
    | zero =>
      intro φ G hφ𝒰₁ hinv hS_eq _ _ hG hcard
      have hemp : F_fin \ G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hsub : F_fin ⊆ G := Finset.sdiff_eq_empty_iff_subset.mp hemp
      exact ⟨φ, hφ𝒰₁, hinv, hS_eq, fun y hy ↦ hG y (hsub hy)⟩
    | succ n ih =>
      intro φ G hφ𝒰₁ hinv hS_eq hnd hG_sub hG hcard
      by_cases hemp : (F_fin \ G).Nonempty
      · obtain ⟨x, hx_sdiff⟩ := hemp
        have hxF_fin : x ∈ F_fin := (Finset.mem_sdiff.mp hx_sdiff).1
        have hxF : x ∈ S_fix \ P_k := hF_fin.mem_toFinset.mp hxF_fin
        have hxK : x ∈ K := hF_sub_K hxF
        have hx_fix : φ^[k + 1] x = x := by
          have : x ∈ S_fix := hxF.1
          rwa [← hS_eq] at this
        have hmin_x : IsMinimalPeriodicPoint φ (k + 1) x := by
          rw [isMinimalPeriodicPoint_def]
          refine ⟨by omega, hx_fix, fun q hq1 hqlt ↦ ?_⟩
          exact mem_iInter₂.mp hφ𝒰₁.2 q (Finset.mem_Icc.mpr ⟨hq1, by omega⟩) x hxK
        obtain ⟨φ', hφ'𝒰₁, hinv', hfix_eq', hagree_S, hmf_other, hel_orb, hnd'⟩ :=
          perturb_orbit_elementary hkN h𝒰₁_open hφ𝒰₁ hinv hnd (hK_sub_W₁ hxK) hmin_x
        have hS_eq' : {y : M | φ'^[k + 1] y = y} = S_fix := hfix_eq'.trans hS_eq
        let G' : Finset M := insert x G
        have hG'_sub : G' ⊆ F_fin := Finset.insert_subset_iff.mpr ⟨hxF_fin, hG_sub⟩
        have hcard' : (F_fin \ G').card ≤ n := by
          have hlt : (F_fin \ G').card < (F_fin \ G).card := by
            refine Finset.card_lt_card ⟨fun y hy ↦ ?_, fun hsub ↦ ?_⟩
            · rw [Finset.mem_sdiff] at hy ⊢
              exact ⟨hy.1, fun hyG ↦ hy.2 (Finset.mem_insert_of_mem hyG)⟩
            · have := hsub hx_sdiff
              rw [Finset.mem_sdiff] at this
              exact this.2 (Finset.mem_insert_self x G)
          omega
        have hG' : ∀ y ∈ G', IsElementaryEnd N (mfderivEnd (E := E) (φ'^[k + 1]) y) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hyG
          · simpa using hel_orb 0
          · have hyS : y ∈ S_fix := (hF_fin.mem_toFinset.mp (hG_sub hyG)).1
            have hy_fix : φ^[k + 1] y = y := by rwa [← hS_eq] at hyS
            by_cases horb : ∃ r : ℕ, φ^[r] x = y
            · obtain ⟨r, rfl⟩ := horb
              have hiter_eq : ∀ m : ℕ, φ'^[m] x = φ^[m] x := by
                intro m
                induction m with
                | zero => rfl
                | succ m ihm =>
                  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihm]
                  have hfm : φ^[k + 1] (φ^[m] x) = φ^[m] x := by
                    rw [← Function.iterate_add_apply, add_comm (k + 1) m,
                      Function.iterate_add_apply, hx_fix]
                  exact hagree_S (φ^[m] x) hfm
              rw [← hiter_eq r]
              exact hel_orb r
            · push Not at horb
              rw [hmf_other y hy_fix horb]
              exact hG y hyG
        exact ih φ' G' hφ'𝒰₁ hinv' hS_eq' hnd' hG'_sub hG' hcard'
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hsub : F_fin ⊆ G := Finset.sdiff_eq_empty_iff_subset.mp hemp
        exact ⟨φ, hφ𝒰₁, hinv, hS_eq, fun y hy ↦ hG y (hsub hy)⟩
  obtain ⟨φ₂, hφ₂𝒰₁, hinv₂, hS_eq₂, hel₂⟩ :=
    hstepB F_fin.card φ₁ ∅ hφ₁𝒰₁ hinv₁ rfl hnd₁_all (Finset.empty_subset _)
      (fun _ h ↦ by simp at h) (by simp)
  refine ⟨φ₂, hφ₂𝒰₁.1.1, ?_⟩
  have hup_k : HasElementaryPeriodicPointsUpTo N k φ₂ :=
    hasElementaryPeriodicPointsUpTo_of_inv hφ₀ hV_safe_open rfl hM_cov
      (fun z hz j hj1 hjk ↦ mem_iInter₂.mp hφ₂𝒰₁.1.2 j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) z hz)
      (fun z hz j hj1 hjk ↦ mem_iInter₂.mp hφ₂𝒰₁.2 j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩) z hz)
      hinv₂
  intro p hp1 hpk x hmin
  by_cases hle : p ≤ k
  · exact hup_k p hp1 hle x hmin
  · have hp_eq : p = k + 1 := by omega
    subst hp_eq
    have ⟨_, hmin_fix, hmin_lt⟩ := (isMinimalPeriodicPoint_def _ _ _).mp hmin
    have hxS : x ∈ S_fix := by
      rw [← hS_eq₂]
      exact hmin_fix
    have hxnotP : x ∉ P_k := by
      rintro ⟨q, hq1, hqk, hxq⟩
      have hxq₂ : φ₂^[q] x = x :=
        (hagree_V_safe φ₂ hinv₂ x (hP_Vsafe ⟨q, hq1, hqk, hxq⟩) q (by omega)).trans hxq
      exact hmin_lt q hq1 (by omega) hxq₂
    exact hel₂ x (hF_fin.mem_toFinset.mpr ⟨hxS, hxnotP⟩)

/-- **Density of $C^2$ diffeomorphisms with $N$-elementary periodic points.** On a compact
Hausdorff boundaryless $C^\infty$ manifold $M$ modelled on a finite-dimensional real normed space
$E$, the set of $C^2$ diffeomorphisms whose periodic points of period at most $N$ are all
$N$-elementary is dense in $\mathrm{Diff}^2(M)$ for the weak Whitney $C^2$ topology. -/
theorem dense_hasElementaryPeriodicPoints (N : ℕ) :
    Dense {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M | HasElementaryPeriodicPoints N φ} := by
  have hind : ∀ k : ℕ, k ≤ N →
      Dense {φ : M ≃ₘ^2⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M | HasElementaryPeriodicPointsUpTo N k φ} := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [dense_iff_inter_open]
      intro 𝒰 _ ⟨φ₀, hφ₀⟩
      exact ⟨φ₀, hφ₀, fun p hp1 hp0 ↦ by omega⟩
    | succ k ih =>
      intro hkN
      rw [dense_iff_inter_open]
      intro 𝒰 h𝒰_open h𝒰_ne
      obtain ⟨φ₀, hφ₀𝒰, hφ₀_up⟩ := (dense_iff_inter_open.mp (ih (by omega))) 𝒰 h𝒰_open h𝒰_ne
      obtain ⟨φ, hφ𝒰, hφ_up⟩ := step_elementary_periodic_points hkN hφ₀_up h𝒰_open hφ₀𝒰
      exact ⟨φ, hφ𝒰, hφ_up⟩
  simpa only [HasElementaryPeriodicPointsUpTo, hasElementaryPeriodicPoints_def] using hind N le_rfl

end StepB_ElementaryAndMain

end Dynamics
