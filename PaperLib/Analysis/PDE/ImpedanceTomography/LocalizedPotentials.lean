module

public import PaperLib.Analysis.PDE.ImpedanceTomography.GradientAdjoint

import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Localized Potentials for Piecewise-Constant Conductivities

This module develops adjoint range non-inclusion theorems and localized-potentials blowup
sequences for piecewise-constant conductivities on bounded Lipschitz partitions in
`WithLp 2 (ℝ × E)` (`[Nontrivial E]`), formalized under standard Lean axioms.

For any partition `P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))` into nonempty pairwise disjoint
bounded Lipschitz subdomains with preconnected cumulative interiors `cumulInterior P k`, a
boundary patch `Γ₀ ⊆ ∂P_0 ∩ Γ` isolated from `closure (Ω \setminus P_0)`, and a uniformly
elliptic conductivity `σ` that is constant on each cell `P_j`, we combine the Hilbert-space
adjoint trace identifications of `GradientAdjoint` with the interior unique continuation,
zero-Cauchy boundary unique continuation, and interface propagation results of `PiecewiseHarmonic`
to prove adjoint range non-inclusion `¬ (range L₂* ≤ range L₁*)` and Gebauer's
localized-potentials blowup in both the perfectly conducting and perfectly insulating regimes,
followed by a concrete two-cell slab benchmark on `TauCeti.unitSquareOpens`.

## Main declarations

* `PaperLib.ImpedanceTomography.not_range_conductorCellGradientL_adjoint_le`,
  `PaperLib.ImpedanceTomography.exists_seq_tendsto_atBot_conductor`: adjoint range non-inclusion and
  localized-potentials blowup in the perfectly conducting regime.
* `PaperLib.ImpedanceTomography.not_range_insulatorCellGradientL_adjoint_le`,
  `PaperLib.ImpedanceTomography.exists_seq_tendsto_atBot_insulator`: adjoint range non-inclusion and
  localized-potentials blowup in the perfectly insulating regime.
* `PaperLib.ImpedanceTomography.exists_localizedPotentials_twoCellSlab`: concrete two-cell slab
  benchmark on `TauCeti.unitSquareOpens`.
-/

public section

noncomputable section

namespace PaperLib.ImpedanceTomography

open Bornology Filter Function MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Private cumulative-partition and Sobolev helpers -/

section CumulativePartitionHelpers

variable {E : Type*} [NormedAddCommGroup E]

private lemma cumulInterior_mono {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E)))
    {k₁ k₂ : Fin (m + 1)} (hk : k₁.1 ≤ k₂.1) : cumulInterior P k₁ ≤ cumulInterior P k₂ := by
  change (cumulInterior P k₁ : Set (WithLp 2 (ℝ × E))) ⊆ (cumulInterior P k₂ : Set _)
  rw [coe_cumulInterior, coe_cumulInterior, cumulClosure_def, cumulClosure_def]
  exact interior_mono (iUnion₂_subset fun j (hj : j.1 ≤ k₁.1) ↦
    subset_iUnion₂_of_subset j (hj.trans hk) Subset.rfl)

private lemma cumulClosure_succ_eq {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E)))
    {n : ℕ} (hn : n < m) :
    cumulClosure P ⟨n + 1, Nat.succ_lt_succ hn⟩ =
      cumulClosure P ⟨n, Nat.lt_succ_of_lt hn⟩ ∪
        closure (SetLike.coe (P ⟨n + 1, Nat.succ_lt_succ hn⟩)) := by
  ext x; simp only [cumulClosure_def, mem_iUnion, exists_prop, mem_union]; constructor
  · rintro ⟨j, hj, hxj⟩; rcases Nat.of_le_succ hj with hle | heq
    · exact Or.inl ⟨j, hle, hxj⟩
    · exact Or.inr ((Fin.ext heq : j = ⟨n + 1, Nat.succ_lt_succ hn⟩) ▸ hxj)
  · rintro (⟨j, hj, hxj⟩ | hxk)
    · exact ⟨j, Nat.le_succ_of_le hj, hxj⟩
    · exact ⟨⟨n + 1, Nat.succ_lt_succ hn⟩, le_rfl, hxk⟩

private lemma cumulClosure_subset_closure_cumulInterior {m : ℕ}
    (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) (k : Fin (m + 1)) :
    cumulClosure P k ⊆ closure (SetLike.coe (cumulInterior P k)) := by
  rw [cumulClosure_def]; exact iUnion₂_subset fun _ hj ↦ closure_mono (cell_le_cumulInterior P hj)

private lemma disjoint_cumulInterior_cell_of_lt {m : ℕ}
    {P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))}
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    {k' k : Fin (m + 1)} (hlt : k'.1 < k.1) :
    Disjoint (SetLike.coe (cumulInterior P k')) (SetLike.coe (P k)) := by
  rw [Set.disjoint_left]; intro x hxU hxPk
  have hxcl : x ∈ cumulClosure P k' := interior_subset (coe_cumulInterior P k' ▸ hxU)
  rw [cumulClosure_def, mem_iUnion] at hxcl; obtain ⟨j, hj⟩ := hxcl
  rw [mem_iUnion] at hj; obtain ⟨hjk', hxj⟩ := hj
  have hne : j ≠ k := fun h ↦ by subst h; omega
  obtain ⟨y, hyPk, hyPj⟩ := mem_closure_iff.mp hxj (SetLike.coe (P k)) (P k).isOpen hxPk
  exact Set.disjoint_left.mp (hP_disj hne) hyPj hyPk
end CumulativePartitionHelpers

section AnalyticHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma gradient_extendByZeroL_ae {Ω U : Opens (WithLp 2 (ℝ × E))}
    (hUΩ : U ≤ Ω) (u : W1p0 volume U 2) :
    W1p.gradient ((W1p0.extendByZeroL (p := 2) hUΩ u : W1p0 volume Ω 2) : W1p volume Ω 2)
      =ᵐ[volume.restrict (SetLike.coe Ω)] (SetLike.coe U).indicator (W1p.gradient u.1) := by
  rw [W1p0.gradient_extendByZeroL]
  exact coeFn_extendByZeroLpₗᵢ ℝ U.isOpen.measurableSet.nullMeasurableSet hUΩ (W1p.gradient u.1)

private lemma gradient_restrictL_ofTestFunction_top_ae
    {Ω : Opens (WithLp 2 (ℝ × E))} (φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ)) :
    W1p.gradient (W1p.restrictL (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 φ))
      =ᵐ[volume.restrict (SetLike.coe Ω)] fun x ↦ ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x := by
  filter_upwards [W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 φ),
    ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := 2) φ)] with x h1 h2
  exact h1.trans h2

private lemma extendByZero_ofTestFunction_gradient_ae
    {Ω U : Opens (WithLp 2 (ℝ × E))} (hUΩ : U ≤ Ω) (φ : 𝓓(U, ℝ)) :
    W1p.gradient ((W1p0.extendByZeroL (p := 2) hUΩ
      ⟨W1p.ofTestFunctionₗ volume U 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
        W1p0 volume Ω 2) : W1p volume Ω 2) =ᵐ[volume.restrict (SetLike.coe Ω)]
      (SetLike.coe U).indicator (fun x ↦ ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x) := by
  have hgradU : W1p.gradient (W1p.ofTestFunctionₗ volume U 2 φ)
      =ᵐ[volume.restrict (SetLike.coe U)] fun x ↦ ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x := by
    rw [W1p.gradient_ofTestFunctionₗ (Omega := U) (p := 2) φ]
    exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) 2 φ
  filter_upwards [gradient_extendByZeroL_ae hUΩ
    ⟨W1p.ofTestFunctionₗ volume U 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩,
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).mp hgradU)] with x h1 h2
  rw [h1]; by_cases hxU : x ∈ SetLike.coe U
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, h2 hxU]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

private lemma setIntegral_sigma_gradient_extendByZero
    {Ω U : Opens (WithLp 2 (ℝ × E))} (hUΩ : U ≤ Ω)
    (σ : WithLp 2 (ℝ × E) → ℝ) (w : W1p volume Ω 2) (φ : 𝓓(U, ℝ)) :
    ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient w x,
      W1p.gradient ((W1p0.extendByZeroL (p := 2) hUΩ
        ⟨W1p.ofTestFunctionₗ volume U 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
          W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ =
      ∫ x in SetLike.coe U,
        σ x * ⟪W1p.gradient (W1p.restrictL hUΩ w) x, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ := by
  have h1 : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient w x,
      W1p.gradient ((W1p0.extendByZeroL (p := 2) hUΩ
        ⟨W1p.ofTestFunctionₗ volume U 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩ :
          W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ =
      ∫ x in SetLike.coe Ω, (SetLike.coe U).indicator
        (fun y ↦ σ y * ⟪W1p.gradient w y, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) y⟫_ℝ) x := by
    refine integral_congr_ae ?_
    filter_upwards [extendByZero_ofTestFunction_gradient_ae hUΩ φ] with x hx
    rw [hx]; by_cases hxU : x ∈ SetLike.coe U
    · rw [indicator_of_mem hxU, indicator_of_mem hxU]
    · rw [indicator_of_notMem hxU, indicator_of_notMem hxU, inner_zero_right, mul_zero]
  rw [h1, setIntegral_indicator U.isOpen.measurableSet, inter_eq_right.mpr hUΩ]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae hUΩ w] with x hx; rw [hx]

private lemma sub_mean_mem_h1MeanZero
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    [IsFiniteMeasure (volume.restrict (SetLike.coe Ω))]
    {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ) (u : W1p volume Ω 2) :
    ∃ c : ℝ, u - W1p.const c ∈
      h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet := by
  have hpos : 0 < (boundaryPatchMeasure Γ).real univ :=
    ENNReal.toReal_pos (hpatch.boundaryPatchMeasure_pos hΩ).ne' (measure_ne_top _ _)
  let tr := patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
  let c : ℝ := (∫ x, (tr u : WithLp 2 (ℝ × E) → ℝ) x ∂boundaryPatchMeasure Γ) /
    (boundaryPatchMeasure Γ).real univ
  refine ⟨c, (mem_h1MeanZeroSubmodule_iff_integral_eq_zero _ _ _ _ _).mpr ?_⟩
  have hval_c : W1p.value (W1p.const (mu := volume) (Omega := Ω) (p := 2) c) =ᵐ[
      volume.restrict (SetLike.coe Ω)] fun _ ↦ c := by
    filter_upwards [Lp.ext_iff.mp (W1p.value_const (mu := volume) (Omega := Ω) (p := 2) c),
      Lp.coeFn_const 2 (volume.restrict (SetLike.coe Ω)) c] with x h1 h2; exact h1.trans h2
  have htr_c := patchTraceL_ae_eq_of_continuousOn hΩ hb hpatch.subset_frontier
    hpatch.measurableSet (continuousOn_const (c := c)) hval_c
  have hsub_ae : (tr (u - W1p.const c) : WithLp 2 (ℝ × E) → ℝ) =ᵐ[boundaryPatchMeasure Γ]
      fun x ↦ (tr u : WithLp 2 (ℝ × E) → ℝ) x - c := by
    filter_upwards [Lp.coeFn_sub (tr u) (tr (W1p.const c)), htr_c] with x h1 h2
    rw [map_sub, h1, Pi.sub_apply, h2]
  rw [integral_congr_ae hsub_ae,
    integral_sub ((Lp.memLp (tr u)).integrable one_le_two) (integrable_const c),
    integral_const, smul_eq_mul, mul_div_cancel₀ _ hpos.ne', sub_self]

private lemma value_restrictL_ae_eq_of_eq {U V Ω : Opens (WithLp 2 (ℝ × E))}
    (hU : U ≤ Ω) (hV : V ≤ Ω) (hUV : U = V) (w : W1p volume Ω 2)
    (hw : W1p.value (W1p.restrictL hV w) =ᵐ[volume.restrict (SetLike.coe V)] 0) :
    W1p.value (W1p.restrictL hU w) =ᵐ[volume.restrict (SetLike.coe U)] 0 := hUV ▸ hw

private lemma gradient_sub_const {Ω : Opens (WithLp 2 (ℝ × E))}
    [IsFiniteMeasure (volume.restrict (SetLike.coe Ω))] (u : W1p volume Ω 2) (c : ℝ) :
    W1p.gradient (u - W1p.const c) = W1p.gradient u := by
  simpa only [W1p.gradientL_apply, W1p.gradient_const, sub_zero] using
    map_sub (W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)) u (W1p.const c)

private lemma integrable_mul_inner_memLp {X J : Type*} [MeasurableSpace X]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] {μ : Measure X} {w : X → ℝ}
    (hw : MemLp w ⊤ μ) (U V : Lp J 2 μ) : Integrable (fun x ↦ w x * ⟪U x, V x⟫_ℝ) μ :=
  ((((ContinuousLinearMap.id ℝ ℝ).smulRight (innerSL ℝ (E := J))).comp_memLp'
    hw).integrable_bilinear_apply (Lp.memLp U) (Lp.memLp V)).congr <| Eventually.of_forall
    fun _ ↦ by simp only [Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul]; rfl

private lemma setIntegral_ball_dipole_source {P_last U : Opens (WithLp 2 (ℝ × E))}
    {x_B : WithLp 2 (ℝ × E)} {r : ℝ} (hball : ball x_B r ⊆ SetLike.coe P_last)
    {e₁ : WithLp 2 (ℝ × E)}
    {hG_mem : MemLp ((ball x_B r).indicator (fun _ ↦ e₁)) 2
      (volume.restrict (SetLike.coe P_last))} (φ : W1p volume U 2) :
    ∫ x in SetLike.coe P_last, ⟪hG_mem.toLp _ x, W1p.gradient φ x⟫_ℝ =
      ∫ x in ball x_B r, ⟪e₁, W1p.gradient φ x⟫_ℝ := by
  have hae : (fun x ↦ ⟪hG_mem.toLp _ x, W1p.gradient φ x⟫_ℝ)
      =ᵐ[volume.restrict (SetLike.coe P_last)]
      (ball x_B r).indicator (fun x ↦ ⟪e₁, W1p.gradient φ x⟫_ℝ) := by
    filter_upwards [hG_mem.coeFn_toLp] with x hx; rw [hx]
    by_cases hxb : x ∈ ball x_B r
    · rw [indicator_of_mem hxb, indicator_of_mem hxb]
    · rw [indicator_of_notMem hxb, indicator_of_notMem hxb, inner_zero_left]
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_ball, inter_eq_right.mpr hball]

private lemma setIntegral_sigma_gradient_sub {Ω : Opens (WithLp 2 (ℝ × E))}
    {σ : WithLp 2 (ℝ × E) → ℝ} (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω)))
    (u₁ u₂ φ : W1p volume Ω 2) :
    ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient (u₁ - u₂) x, W1p.gradient φ x⟫_ℝ =
      (∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient u₁ x, W1p.gradient φ x⟫_ℝ) -
      (∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient u₂ x, W1p.gradient φ x⟫_ℝ) := by
  have hgsub : W1p.gradient (u₁ - u₂) = W1p.gradient u₁ - W1p.gradient u₂ := by
    rw [← W1p.gradientL_apply (mu := volume) (Omega := Ω) (p := 2), map_sub,
      W1p.gradientL_apply, W1p.gradientL_apply]
  have hae : (fun x ↦ σ x * ⟪W1p.gradient (u₁ - u₂) x, W1p.gradient φ x⟫_ℝ)
      =ᵐ[volume.restrict (SetLike.coe Ω)]
      fun x ↦ σ x * ⟪W1p.gradient u₁ x, W1p.gradient φ x⟫_ℝ -
        σ x * ⟪W1p.gradient u₂ x, W1p.gradient φ x⟫_ℝ := by
    filter_upwards [hgsub ▸ Lp.coeFn_sub (W1p.gradient u₁) (W1p.gradient u₂)] with x hx
    rw [hx, Pi.sub_apply, inner_sub_left, mul_sub]
  rw [integral_congr_ae hae]
  exact integral_sub (integrable_mul_inner_memLp hσ (W1p.gradient u₁) (W1p.gradient φ))
    (integrable_mul_inner_memLp hσ (W1p.gradient u₂) (W1p.gradient φ))

private lemma setIntegral_sigma_sdiff_eq_of_zero {Ω D : Opens (WithLp 2 (ℝ × E))} (hDΩ : D ≤ Ω)
    {σ : WithLp 2 (ℝ × E) → ℝ} (hσ : MemLp σ ⊤ (volume.restrict (SetLike.coe Ω)))
    (u φ : W1p volume Ω 2)
    (hD0 : ∫ x in SetLike.coe D, σ x * ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ = 0) :
    ∫ x in SetLike.coe Ω \ SetLike.coe D, σ x * ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ =
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ := by
  let F : WithLp 2 (ℝ × E) → ℝ := fun x ↦ σ x * ⟪W1p.gradient u x, W1p.gradient φ x⟫_ℝ
  have hintF : IntegrableOn F (SetLike.coe Ω) volume :=
    integrable_mul_inner_memLp hσ (W1p.gradient u) (W1p.gradient φ)
  have hsp := setIntegral_union (f := F) disjoint_sdiff_left D.isOpen.measurableSet
    (hintF.mono_set sdiff_subset) (hintF.mono_set hDΩ)
  rw [sdiff_union_of_subset hDΩ, hD0, add_zero] at hsp; exact hsp.symm

private lemma propagate_zero_across_cumulInterior_succ
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j)
    {n : ℕ} (hn : n < m) {K : Set (WithLp 2 (ℝ × E))} (hKcpt : IsCompact K)
    (hKP : K ⊆ SetLike.coe (P ⟨n + 1, Nat.succ_lt_succ hn⟩))
    {V : Opens (WithLp 2 (ℝ × E))} (hVP : V ≤ P ⟨n + 1, Nat.succ_lt_succ hn⟩)
    (hVeq : SetLike.coe V = SetLike.coe (P ⟨n + 1, Nat.succ_lt_succ hn⟩) \ K)
    (hV_conn : IsPreconnected (SetLike.coe V)) (w : W1p volume Ω 2)
    (hprev : W1p.value (W1p.restrictL (cumulInterior_le hΩ hP_le ⟨n, Nat.lt_succ_of_lt hn⟩) w)
      =ᵐ[volume.restrict (SetLike.coe (cumulInterior P ⟨n, Nat.lt_succ_of_lt hn⟩))] 0)
    (hpde : ∀ φ : 𝓓(cumulInterior P ⟨n + 1, Nat.succ_lt_succ hn⟩, ℝ),
      Disjoint (tsupport (φ : WithLp 2 (ℝ × E) → ℝ)) K →
      ∫ x in SetLike.coe (cumulInterior P ⟨n + 1, Nat.succ_lt_succ hn⟩),
        σ x * ⟪W1p.gradient
          (W1p.restrictL (cumulInterior_le hΩ hP_le ⟨n + 1, Nat.succ_lt_succ hn⟩) w) x,
          ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0) :
    W1p.value (W1p.restrictL (hVP.trans (hP_le ⟨n + 1, Nat.succ_lt_succ hn⟩)) w) =ᵐ[
      volume.restrict (SetLike.coe V)] 0 := by
  let k' : Fin (m + 1) := ⟨n, Nat.lt_succ_of_lt hn⟩
  let k : Fin (m + 1) := ⟨n + 1, Nat.succ_lt_succ hn⟩
  obtain ⟨γ_k, hγk_pos, hσ_Pk⟩ := hσ_pc k
  have hstep := value_ae_eq_zero_across_connected_interior
    (U₀ := cumulInterior P k') (P₁ := P k) (U₁ := cumulInterior P k) (V := V)
    (cumulInterior_mono P (Nat.le_succ n)) (cell_le_cumulInterior P le_rfl) hVP
    ((hP_ne 0).mono (cell_le_cumulInterior P (Nat.zero_le n)))
    (disjoint_cumulInterior_cell_of_lt hP_disj (k' := k') (k := k) (Nat.lt_succ_self n))
    (by
      rw [coe_cumulInterior]
      exact Subset.antisymm (interior_maximal subset_closure isOpen_interior)
        (interior_mono ((isClosed_cumulClosure P k').closure_subset_iff.mpr interior_subset)))
    (hP_lip k) (hb.subset (hP_le k)) (hU_conn k)
    (by
      have h1 : SetLike.coe (cumulInterior P k) ⊆ cumulClosure P k := by
        rw [coe_cumulInterior]; exact interior_subset
      rw [cumulClosure_succ_eq P hn] at h1
      exact h1.trans (union_subset_union_left _ (cumulClosure_subset_closure_cumulInterior P k')))
    hV_conn hKcpt hKP hVeq (w := W1p.restrictL (cumulInterior_le hΩ hP_le k) w)
    (by
      filter_upwards [W1p.value_restrictL_ae (cumulInterior_mono P (Nat.le_succ n))
        (W1p.restrictL (cumulInterior_le hΩ hP_le k) w),
        ae_restrict_of_ae_restrict_of_subset (cumulInterior_mono P (Nat.le_succ n))
          (W1p.value_restrictL_ae (cumulInterior_le hΩ hP_le k) w),
        W1p.value_restrictL_ae (cumulInterior_le hΩ hP_le k') w, hprev] with x h1 h2 h3 h4
      exact h1.trans (h2.trans (h3.symm.trans h4))) hγk_pos hσ_Pk hpde
  filter_upwards [W1p.value_restrictL_ae (hVP.trans (hP_le k)) w,
    ae_restrict_of_ae_restrict_of_subset (hVP.trans (cell_le_cumulInterior P le_rfl))
      (W1p.value_restrictL_ae (cumulInterior_le hΩ hP_le k) w),
    W1p.value_restrictL_ae (hVP.trans (cell_le_cumulInterior P le_rfl))
      (W1p.restrictL (cumulInterior_le hΩ hP_le k) w), hstep] with x h1 h2 h3 h4
  exact h1.trans (h2.symm.trans (h3.symm.trans h4))

private lemma not_exists_piecewise_source_solution
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    {Γ : Set (WithLp 2 (ℝ × E))}
    (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe Ω) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe (P 0))))
    {E_out : Set (WithLp 2 (ℝ × E))} (hE_cl : IsClosed E_out) (hE_disj : Disjoint Γ₀ E_out)
    {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j)
    {x_B : WithLp 2 (ℝ × E)} {r : ℝ} (hr : 0 < r)
    (hball_Pm : closedBall x_B (2 * r) ⊆ SetLike.coe (P (Fin.last m)))
    {e₁ : WithLp 2 (ℝ × E)} (he₁ : e₁ ≠ 0) [Nontrivial E] :
    ¬ ∃ w : W1p volume Ω 2,
      patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet w = 0 ∧
      (∀ φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ),
        tsupport (φ : WithLp 2 (ℝ × E) → ℝ) ⊆ (closure (SetLike.coe Ω \ SetLike.coe (P 0)))ᶜ →
        tsupport (φ : WithLp 2 (ℝ × E) → ℝ) ⊆ E_outᶜ →
        Disjoint (tsupport (φ : WithLp 2 (ℝ × E) → ℝ)) (closedBall x_B r) →
        ∫ x in SetLike.coe Ω,
          σ x * ⟪W1p.gradient w x, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0) ∧
      (∀ (k : Fin (m + 1)) (φ : 𝓓(cumulInterior P k, ℝ)),
        Disjoint (tsupport (φ : WithLp 2 (ℝ × E) → ℝ)) (closedBall x_B r) →
        ∫ x in SetLike.coe (cumulInterior P k),
          σ x * ⟪W1p.gradient (W1p.restrictL (cumulInterior_le hΩ hP_le k) w) x,
            ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ = 0) ∧
      (∀ φ : 𝓓(P (Fin.last m), ℝ),
        ∫ x in SetLike.coe (P (Fin.last m)),
          σ x * ⟪W1p.gradient (W1p.restrictL (hP_le (Fin.last m)) w) x,
            ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ =
        - ∫ x in ball x_B r, ⟪e₁, ∇ (φ : WithLp 2 (ℝ × E) → ℝ) x⟫_ℝ) := by
  rintro ⟨w, htr_w, hNeu_w, hInt_w, hBall_w⟩
  let K_ball : Set (WithLp 2 (ℝ × E)) := closedBall x_B r
  let P_last_punct : Opens (WithLp 2 (ℝ × E)) :=
    ⟨SetLike.coe (P (Fin.last m)) \ K_ball, (P (Fin.last m)).isOpen.sdiff isClosed_closedBall⟩
  let V_cell : Fin (m + 1) → Opens (WithLp 2 (ℝ × E)) := fun k ↦
    if k.1 = m then P_last_punct else P k
  have hV_le_P : ∀ k : Fin (m + 1), V_cell k ≤ P k := fun k ↦ by
    dsimp [V_cell]; split_ifs with hkm
    · rw [(Fin.ext hkm : k = Fin.last m)]; exact sdiff_subset
    · exact le_rfl
  have hV_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (V_cell k)) := fun k ↦ by
    dsimp [V_cell]; split_ifs with hkm
    · exact isPreconnected_diff_closedBall_withLp (hP_conn (Fin.last m)) hr hball_Pm
    · exact hP_conn k
  obtain ⟨γ₀_val, hγ₀_pos, hσ_P0⟩ := hσ_pc 0
  have hV0_zero :
      W1p.value (W1p.restrictL ((hV_le_P 0).trans (hP_le 0)) w) =ᵐ[
        volume.restrict (SetLike.coe (V_cell 0))] 0 := by
    rw [isOpenBoundaryPatch_iff] at hpatch₀
    obtain ⟨_, ⟨x₀, hx₀Γ₀⟩, U_Γ₀, hU_Γ₀_open, hΓ₀_eq⟩ := hpatch₀
    let W : Set (WithLp 2 (ℝ × E)) :=
      U_Γ₀ \ (closure (SetLike.coe Ω \ SetLike.coe (P 0)) ∪ K_ball ∪ E_out)
    have hW_open : IsOpen W :=
      hU_Γ₀_open.sdiff ((isClosed_closure.union isClosed_closedBall).union hE_cl)
    have hx₀W : x₀ ∈ W := by
      change x₀ ∈ U_Γ₀ \ (closure (SetLike.coe Ω \ SetLike.coe (P 0)) ∪ K_ball ∪ E_out)
      refine ⟨(hΓ₀_eq ▸ hx₀Γ₀).2, ?_⟩
      rintro ((hx_cl | hx_K) | hx_E)
      · exact hΓ₀_disj.notMem_of_mem_left hx₀Γ₀ hx_cl
      · exact (Ω.isOpen.frontier_eq ▸ (hΓ₀_eq ▸ hx₀Γ₀).1).2
          (hP_le (Fin.last m) (hball_Pm (closedBall_subset_closedBall (by linarith) hx_K)))
      · exact hE_disj.notMem_of_mem_left hx₀Γ₀ hx_E
    have hWV : W ∩ SetLike.coe Ω ⊆ SetLike.coe (V_cell 0) := by
      intro x ⟨hxW, hxΩ⟩
      have hxP0 : x ∈ SetLike.coe (P 0) := by
        by_contra h; exact hxW.2 (Or.inl (Or.inl (subset_closure ⟨hxΩ, h⟩)))
      by_cases hm0 : (0 : Fin (m + 1)).1 = m
      · have h0 : V_cell 0 = P_last_punct := by
          dsimp only [V_cell]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hm0)
        rw [h0]; change x ∈ SetLike.coe (P (Fin.last m)) \ K_ball
        exact ⟨(Fin.ext hm0 : (0 : Fin (m + 1)) = Fin.last m) ▸ hxP0,
          fun hxK ↦ hxW.2 (Or.inl (Or.inr hxK))⟩
      · have h0 : V_cell 0 = P 0 := by
          dsimp only [V_cell]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hm0 h)
        rw [h0]; exact hxP0
    have htr_W : LpToLpRestrictCLM (WithLp 2 (ℝ × E)) ℝ ℝ
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (SetLike.coe Ω)))
        2 W (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb w) = 0 := by
      refine Lp.ext ?_
      let μF := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (frontier (SetLike.coe Ω))
      have hμ_le : μF.restrict W ≤ boundaryPatchMeasure Γ₀ := by
        rw [Measure.restrict_restrict hW_open.measurableSet, boundaryPatchMeasure_def]
        exact Measure.restrict_mono
          (fun x (hx : x ∈ W ∩ frontier (SetLike.coe Ω)) ↦ hΓ₀_eq ▸ ⟨hx.2, (hx.1 : x ∈ U_Γ₀ \ _).1⟩)
          le_rfl
      have htr_Γ : (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb w :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[boundaryPatchMeasure Γ] 0 := by
        filter_upwards [patchTraceL_coeFn_ae hΩ hb hpatch.subset_frontier hpatch.measurableSet w,
          Lp.coeFn_zero ℝ 2 (boundaryPatchMeasure Γ)] with x h1 h2; rw [← h1, htr_w, h2]
      have htr_Γ₀ : (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb w :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[boundaryPatchMeasure Γ₀] 0 :=
        htr_Γ.filter_mono (ae_mono (by
          rw [boundaryPatchMeasure_def, boundaryPatchMeasure_def]
          exact Measure.restrict_mono (hΓ₀_sub.trans inter_subset_right) le_rfl))
      filter_upwards [LpToLpRestrictCLM_coeFn (μ := μF) (p := 2) ℝ W
        (W1p.frontierTrace ENNReal.ofNat_ne_top hΩ hb w),
        htr_Γ₀.filter_mono (ae_mono hμ_le), Lp.coeFn_zero ℝ 2 (μF.restrict W)] with x h1 h2 h3
      rw [h1, h2, h3]
    refine value_ae_eq_zero_of_zero_frontierTrace_patch ((hV_le_P 0).trans (hP_le 0))
      hΩ hb (hV_conn 0) (hΓ₀_eq ▸ hx₀Γ₀).1 hW_open hx₀W hWV htr_W ?_ ?_
    · intro φ hφW
      have h0 := hNeu_w φ (fun x hx hxc ↦ (hφW hx).2 (Or.inl (Or.inl hxc)))
        (fun x hx hxE ↦ (hφW hx).2 (Or.inr hxE))
        (Set.disjoint_left.mpr fun x hx hxK ↦ (hφW hx).2 (Or.inl (Or.inr hxK)))
      have hae : (fun x ↦ σ x * ⟪W1p.gradient w x, ∇ (φ : _ → ℝ) x⟫_ℝ)
          =ᵐ[volume.restrict (SetLike.coe Ω)]
          fun x ↦ γ₀_val * ⟪W1p.gradient w x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hxΩ
        by_cases hxP0 : x ∈ SetLike.coe (P 0)
        · rw [hσ_P0 x hxP0]
        · rw [gradient_of_notMem_tsupport
            (fun hts ↦ hxP0 (hV_le_P 0 (hWV ⟨hφW hts, hxΩ⟩))), inner_zero_right, mul_zero, mul_zero]
      rw [integral_congr_ae hae, integral_const_mul, mul_eq_zero] at h0
      exact h0.resolve_left hγ₀_pos.ne'
    · intro φ
      let Φ : 𝓓(cumulInterior P 0, ℝ) := TestFunction.monoCLM ℝ φ
      have hΦ_fun : (Φ : WithLp 2 (ℝ × E) → ℝ) = (φ : WithLp 2 (ℝ × E) → ℝ) := by
        dsimp [Φ]; rw [TestFunction.monoCLM_apply]; split_ifs with hcond
        · rfl
        · exact False.elim (hcond ⟨le_rfl, (hV_le_P 0).trans (cell_le_cumulInterior P le_rfl)⟩)
      have hΦ_K : Disjoint (tsupport (Φ : WithLp 2 (ℝ × E) → ℝ)) K_ball := by
        rw [hΦ_fun, Set.disjoint_left]; intro x hx hxK
        have hxV : x ∈ SetLike.coe (V_cell 0) := φ.tsupport_subset hx
        dsimp only [V_cell] at hxV
        split_ifs at hxV with hm0
        · exact hxV.2 hxK
        · exact Set.disjoint_left.mp
            (hP_disj (fun h ↦ hm0 (by simpa using congrArg Fin.val h)))
            hxV (hball_Pm (closedBall_subset_closedBall (by linarith) hxK))
      have h0 := hInt_w 0 Φ hΦ_K
      have hU0_eq : SetLike.coe (cumulInterior P 0) = SetLike.coe (P 0) :=
        congrArg SetLike.coe (cumulInterior_zero (hP_lip 0))
      have hae : (fun x ↦ σ x * ⟪W1p.gradient (W1p.restrictL (cumulInterior_le hΩ hP_le 0) w) x,
          ∇ (Φ : _ → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (SetLike.coe (cumulInterior P 0))]
          fun x ↦ γ₀_val * ⟪W1p.gradient w x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
        filter_upwards [W1p.gradient_restrictL_ae (cumulInterior_le hΩ hP_le 0) w,
          ae_restrict_mem (cumulInterior P 0).isOpen.measurableSet] with x hg hxU0
        rw [hg, hΦ_fun, hσ_P0 x (hU0_eq ▸ hxU0)]
      rw [integral_congr_ae hae, integral_const_mul, mul_eq_zero] at h0
      have hint_P0 : ∫ x in SetLike.coe (P 0), ⟪W1p.gradient w x, ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := by
        rw [← hU0_eq]; exact h0.resolve_left hγ₀_pos.ne'
      have h1 : ∫ x in SetLike.coe (V_cell 0),
          ⟪W1p.gradient (W1p.restrictL ((hV_le_P 0).trans (hP_le 0)) w) x, ∇ (φ : _ → ℝ) x⟫_ℝ =
          ∫ x, ⟪W1p.gradient w x, ∇ (φ : _ → ℝ) x⟫_ℝ := by
        refine (integral_congr_ae ?_).trans (setIntegral_eq_integral_of_forall_compl_eq_zero
          fun x hxV ↦ ?_)
        · filter_upwards [W1p.gradient_restrictL_ae ((hV_le_P 0).trans (hP_le 0)) w] with x hg
          rw [hg]
        · rw [gradient_of_notMem_tsupport (fun ht ↦ hxV (φ.tsupport_subset ht)), inner_zero_right]
      have h2 : ∫ x in SetLike.coe (P 0), ⟪W1p.gradient w x, ∇ (φ : _ → ℝ) x⟫_ℝ =
          ∫ x, ⟪W1p.gradient w x, ∇ (φ : _ → ℝ) x⟫_ℝ :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxP ↦ by
          rw [gradient_of_notMem_tsupport (fun ht ↦ hxP (hV_le_P 0 (φ.tsupport_subset ht))),
            inner_zero_right]
      exact h1.trans (h2.symm.trans hint_P0)
  have h_ind : ∀ (n : ℕ) (hn : n < m),
      W1p.value (W1p.restrictL (cumulInterior_le hΩ hP_le ⟨n, Nat.lt_succ_of_lt hn⟩) w) =ᵐ[
        volume.restrict (SetLike.coe (cumulInterior P ⟨n, Nat.lt_succ_of_lt hn⟩))] 0 := by
    intro n; induction n with
    | zero =>
      intro hn
      have hV0_eq_P0 : V_cell 0 = P 0 := by dsimp [V_cell]; simp [Nat.ne_of_lt hn]
      exact value_restrictL_ae_eq_of_eq (cumulInterior_le hΩ hP_le ⟨0, Nat.lt_succ_of_lt hn⟩)
        ((hV_le_P 0).trans (hP_le 0)) ((cumulInterior_zero (hP_lip 0)).trans hV0_eq_P0.symm)
        w hV0_zero
    | succ n ih =>
      intro hns
      let k' : Fin (m + 1) := ⟨n, Nat.lt_succ_of_lt (Nat.lt_of_succ_lt hns)⟩
      let k : Fin (m + 1) := ⟨n + 1, Nat.lt_succ_of_lt hns⟩
      have hprev := ih (Nat.lt_of_succ_lt hns)
      have hPk_zero :
          W1p.value (W1p.restrictL (hP_le k) w) =ᵐ[volume.restrict (SetLike.coe (P k))] 0 := by
        refine propagate_zero_across_cumulInterior_succ hΩ hb P hP_lip hP_ne hP_le hP_disj hU_conn
          hσ_pc (Nat.lt_of_succ_lt hns) (K := ∅) isCompact_empty (empty_subset _) le_rfl
          sdiff_empty.symm (hP_conn k) w hprev fun φ _ ↦ hInt_w k φ (Set.disjoint_left.mpr ?_)
        intro x hts hxK
        exact Set.disjoint_left.mp
          (disjoint_cumulInterior_cell_of_lt hP_disj (k' := k) (k := Fin.last m) hns)
          (φ.tsupport_subset hts) (hball_Pm (closedBall_subset_closedBall (by linarith) hxK))
      have hfront_null :=
        volume_frontier_eq_zero_of_isLipschitzDomainWith (hP_lip k) (hb.subset (hP_le k))
      filter_upwards [W1p.value_restrictL_ae (cumulInterior_le hΩ hP_le k) w,
        ae_restrict_of_ae ((ae_restrict_iff' (cumulInterior P k').isOpen.measurableSet).mp
          ((W1p.value_restrictL_ae (cumulInterior_le hΩ hP_le k') w).symm.trans hprev)),
        ae_restrict_of_ae ((ae_restrict_iff' (P k).isOpen.measurableSet).mp
          ((W1p.value_restrictL_ae (hP_le k) w).symm.trans hPk_zero)),
        ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hfront_null),
        ae_restrict_mem (cumulInterior P k).isOpen.measurableSet] with x h1 hp1 hp2 hnf hxUk
      rw [h1]; by_cases hxPk : x ∈ SetLike.coe (P k)
      · exact hp2 hxPk
      · have hx_not_cl : x ∉ closure (SetLike.coe (P k)) := by
          rw [closure_eq_self_union_frontier]; exact fun h ↦ h.elim hxPk hnf
        have hsub : SetLike.coe (cumulInterior P k) \ closure (SetLike.coe (P k)) ⊆
            cumulClosure P k' := by
          intro y ⟨hyUk, hy_not_cl⟩
          have hycl : y ∈ cumulClosure P k := interior_subset (coe_cumulInterior P k ▸ hyUk)
          rw [cumulClosure_succ_eq P (Nat.lt_of_succ_lt hns)] at hycl
          exact hycl.resolve_right hy_not_cl
        exact hp1 (coe_cumulInterior P k' ▸
          interior_maximal hsub ((cumulInterior P k).isOpen.sdiff isClosed_closure)
            ⟨hxUk, hx_not_cl⟩)
  have hVm_zero :
      W1p.value (W1p.restrictL (hP_le (Fin.last m)) w) =ᵐ[
        volume.restrict (SetLike.coe P_last_punct)] 0 := by
    cases m with
    | zero =>
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (W1p.value_restrictL_ae (hP_le 0) w),
        W1p.value_restrictL_ae ((hV_le_P 0).trans (hP_le 0)) w, hV0_zero] with x h1 h2 h3
      exact h1.trans (h2.symm.trans h3)
    | succ m' =>
      let k : Fin (m' + 1 + 1) := Fin.last (m' + 1)
      have hVk_eq : V_cell k = P_last_punct := by dsimp [V_cell]; simp [k]
      have hstep := propagate_zero_across_cumulInterior_succ hΩ hb P hP_lip hP_ne hP_le
        hP_disj hU_conn hσ_pc (Nat.lt_succ_self m') (K := K_ball) (isCompact_closedBall x_B r)
        ((closedBall_subset_closedBall (by linarith)).trans hball_Pm) (hV_le_P k)
        (congrArg SetLike.coe hVk_eq) (hV_conn k) w (h_ind m' (Nat.lt_succ_self m'))
        (fun φ hdisj ↦ hInt_w k φ hdisj)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (W1p.value_restrictL_ae (hP_le k) w),
        W1p.value_restrictL_ae (sdiff_subset.trans (hP_le k)) w,
        value_restrictL_ae_eq_of_eq (sdiff_subset.trans (hP_le k)) ((hV_le_P k).trans (hP_le k))
          hVk_eq.symm w hstep] with x h1 h2 h3
      exact h1.trans (h2.symm.trans h3)
  obtain ⟨γ_m, hγm_pos, hσ_Pm⟩ := hσ_pc (Fin.last m)
  refine not_exists_ae_zero_outside_closedBall_and_inner_gradient_eq_ball
    (P := P (Fin.last m)) hr hball_Pm γ_m (neg_ne_zero.mpr he₁)
    ⟨W1p.restrictL (hP_le (Fin.last m)) w, hVm_zero, fun φ ↦ ?_⟩
  have h0 := hBall_w φ
  have hae : (fun x ↦ σ x * ⟪W1p.gradient (W1p.restrictL (hP_le (Fin.last m)) w) x,
      ∇ (φ : _ → ℝ) x⟫_ℝ) =ᵐ[volume.restrict (SetLike.coe (P (Fin.last m)))]
      fun x ↦ γ_m * ⟪W1p.gradient (W1p.restrictL (hP_le (Fin.last m)) w) x,
        ∇ (φ : _ → ℝ) x⟫_ℝ := by
    filter_upwards [ae_restrict_mem (P (Fin.last m)).isOpen.measurableSet] with x hxPm
    rw [hσ_Pm x hxPm]
  rw [integral_congr_ae hae, integral_const_mul] at h0
  rw [h0, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ (inner_neg_left _ _).symm)

private lemma exists_ball_dipole_source {P_last : Opens (WithLp 2 (ℝ × E))}
    (hne : (SetLike.coe P_last).Nonempty) [Nontrivial E] :
    ∃ (x_B : WithLp 2 (ℝ × E)) (r : ℝ) (e₁ : WithLp 2 (ℝ × E)),
      MemLp ((ball x_B r).indicator (fun _ ↦ e₁)) 2 (volume.restrict (SetLike.coe P_last)) ∧
      0 < r ∧ closedBall x_B (2 * r) ⊆ SetLike.coe P_last ∧ e₁ ≠ 0 := by
  obtain ⟨x_B, hx_B⟩ := hne
  obtain ⟨R, hR, hball_R⟩ := Metric.isOpen_iff.mp P_last.isOpen x_B hx_B
  obtain ⟨e_E, he_E⟩ := exists_ne (0 : E)
  let e₁ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), e_E)
  have hball_lt : (volume.restrict (SetLike.coe P_last)) (ball x_B (R / 3)) ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt
      (measure_ball_lt_top (μ := volume) (x := x_B) (r := R / 3))).ne
  refine ⟨x_B, R / 3, e₁,
    memLp_indicator_const (μ := volume.restrict (SetLike.coe P_last))
      2 measurableSet_ball.nullMeasurableSet e₁ (Or.inr hball_lt),
    by positivity, (closedBall_subset_ball (by linarith)).trans hball_R, fun h0 ↦
      he_E (by simpa [e₁] using congrArg (fun z : WithLp 2 (ℝ × E) ↦ z.snd) h0)⟩

private lemma extendByZero_gradient_sdiff_ae_zero
    {Ω U_dom : Opens (WithLp 2 (ℝ × E))} (hUΩ : U_dom ≤ Ω) (u : W1p0 volume U_dom 2) :
    W1p.gradient ((W1p0.extendByZeroL (p := 2) hUΩ u : W1p0 volume Ω 2) : W1p volume Ω 2)
      =ᵐ[volume.restrict (SetLike.coe Ω \ SetLike.coe U_dom)] 0 := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
    (gradient_extendByZeroL_ae hUΩ u),
    ae_restrict_mem (Ω.isOpen.measurableSet.diff U_dom.isOpen.measurableSet)] with x h1 hxd
  rw [h1, indicator_of_notMem hxd.2]; rfl

private lemma not_exists_solution_of_master_source
    {Ω U_dom D_cond : Opens (WithLp 2 (ℝ × E))} {LU : ℝ≥0} (hb : IsBounded (SetLike.coe Ω))
    (hU : (SetLike.coe U_dom).IsLipschitzDomainWith LU) (hUΩ : U_dom ≤ Ω) (hD_cond : D_cond ≤ U_dom)
    {Γ : Set (WithLp 2 (ℝ × E))}
    (hpatchU : IsOpenBoundaryPatch (SetLike.coe U_dom) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_U : ∀ j : Fin (m + 1), P j ≤ U_dom)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hD_disj : ∀ j : Fin (m + 1), Disjoint (SetLike.coe (P j)) (SetLike.coe D_cond))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe U_dom) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe U_dom \ SetLike.coe (P 0))))
    (hU_ext : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe U_dom)))
    {σ : WithLp 2 (ℝ × E) → ℝ}
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j)
    {x_B : WithLp 2 (ℝ × E)} {r : ℝ} (hr : 0 < r)
    (hball_Pm : closedBall x_B (2 * r) ⊆ SetLike.coe (P (Fin.last m)))
    {e₁ : WithLp 2 (ℝ × E)} (he₁ : e₁ ≠ 0) [Nontrivial E] (w : W1p volume U_dom 2)
    (htr_w : patchTraceL hU (hb.subset hUΩ) hpatchU.subset_frontier hpatchU.measurableSet w = 0)
    (h_master : ∀ (φ_U : W1p volume U_dom 2) (φ_Ω : W1p volume Ω 2),
      W1p.gradient (W1p.restrictL hUΩ φ_Ω) = W1p.gradient φ_U →
      W1p.gradient φ_Ω =ᵐ[volume.restrict (SetLike.coe Ω \ SetLike.coe U_dom)] 0 →
      W1p.gradient φ_U =ᵐ[volume.restrict (SetLike.coe D_cond)] 0 →
      ∫ x in SetLike.coe U_dom, σ x * ⟪W1p.gradient w x, W1p.gradient φ_U x⟫_ℝ =
        - ∫ x in ball x_B r, ⟪e₁, W1p.gradient φ_U x⟫_ℝ) :
    False := by
  have hPmU : P (Fin.last m) ≤ U_dom := hP_U (Fin.last m)
  have hball_U : closedBall x_B r ⊆ SetLike.coe U_dom :=
    ((closedBall_subset_closedBall (by linarith)).trans hball_Pm).trans hPmU
  refine not_exists_piecewise_source_solution hU (hb.subset hUΩ) hpatchU P hP_lip hP_ne
    hP_conn hP_U hP_disj hU_conn hpatch₀ hΓ₀_sub hΓ₀_disj isClosed_closure hU_ext
    hσ_pc hr hball_Pm he₁ ⟨w, htr_w, ?_, ?_, ?_⟩
  · intro φ hφ_cl hφ_ext hφ_K
    let φ_U : W1p volume U_dom 2 := W1p.restrictL (le_top : U_dom ≤ ⊤)
      (W1p.ofTestFunctionₗ volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 φ)
    let φ_Ω : W1p volume Ω 2 := W1p.restrictL (le_top : Ω ≤ ⊤)
      (W1p.ofTestFunctionₗ volume (⊤ : Opens (WithLp 2 (ℝ × E))) 2 φ)
    have hgrad_φU := gradient_restrictL_ofTestFunction_top_ae (Ω := U_dom) φ
    have hgrad_ext0 :
        W1p.gradient φ_Ω =ᵐ[volume.restrict (SetLike.coe Ω \ SetLike.coe U_dom)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sdiff_subset
        (gradient_restrictL_ofTestFunction_top_ae (Ω := Ω) φ),
        ae_restrict_mem (Ω.isOpen.measurableSet.diff U_dom.isOpen.measurableSet)] with x h1 hxd
      rw [h1, gradient_of_notMem_tsupport (fun hts ↦ hφ_ext hts (subset_closure hxd))]; rfl
    have hgrad_D0 : W1p.gradient φ_U =ᵐ[volume.restrict (SetLike.coe D_cond)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hD_cond hgrad_φU,
        ae_restrict_mem D_cond.isOpen.measurableSet] with x h1 hxD
      rw [h1, gradient_of_notMem_tsupport (fun hts ↦
        hφ_cl hts (subset_closure ⟨hD_cond hxD, (hD_disj 0).notMem_of_mem_right hxD⟩))]; rfl
    have hball_0 : ∫ x in ball x_B r, ⟪e₁, W1p.gradient φ_U x⟫_ℝ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (ball_subset_closedBall.trans hball_U) hgrad_φU,
        ae_restrict_mem measurableSet_ball] with x hx hxb
      rw [hx, gradient_of_notMem_tsupport
        (fun hts ↦ Set.disjoint_left.mp hφ_K hts (ball_subset_closedBall hxb)), inner_zero_right]
      rfl
    have hm0 := h_master φ_U φ_Ω
      (by simp only [φ_Ω, φ_U, W1p.restrictL_restrictL (le_top : Ω ≤ ⊤) hUΩ]) hgrad_ext0 hgrad_D0
    rw [hball_0, neg_zero] at hm0
    refine (integral_congr_ae ?_).symm.trans hm0
    filter_upwards [hgrad_φU] with x hx; rw [hx]
  · intro k φ hφ_K
    have hUk_le : cumulInterior P k ≤ U_dom := cumulInterior_le hU hP_U k
    let u₀_U : W1p0 volume U_dom 2 := W1p0.extendByZeroL (p := 2) hUk_le
      ⟨W1p.ofTestFunctionₗ volume (cumulInterior P k) 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    let u₀_Ω : W1p0 volume Ω 2 := W1p0.extendByZeroL (p := 2) hUΩ u₀_U
    have hgrad_D0 : W1p.gradient u₀_U.1 =ᵐ[volume.restrict (SetLike.coe D_cond)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hD_cond
        (extendByZero_ofTestFunction_gradient_ae hUk_le φ),
        ae_restrict_mem D_cond.isOpen.measurableSet] with x hx1 hxD
      have hx_not_Uk : x ∉ SetLike.coe (cumulInterior P k) := fun hxUk ↦ by
        obtain ⟨j, _, hxj⟩ :=
          (mem_cumulClosure_iff P k x).mp (interior_subset (coe_cumulInterior P k ▸ hxUk))
        obtain ⟨y, hyD, hyPj⟩ := mem_closure_iff.mp hxj _ D_cond.isOpen hxD
        exact Set.disjoint_left.mp (hD_disj j) hyPj hyD
      rw [hx1, indicator_of_notMem hx_not_Uk]; rfl
    have hball_0 : ∫ x in ball x_B r, ⟪e₁, W1p.gradient u₀_U.1 x⟫_ℝ = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (ball_subset_closedBall.trans hball_U)
        (extendByZero_ofTestFunction_gradient_ae hUk_le φ),
        ae_restrict_mem measurableSet_ball] with x hx1 hxb
      rw [hx1]; by_cases hxU : x ∈ SetLike.coe (cumulInterior P k)
      · rw [indicator_of_mem hxU, gradient_of_notMem_tsupport
          (fun hts ↦ Set.disjoint_left.mp hφ_K hts (ball_subset_closedBall hxb)),
          inner_zero_right]; rfl
      · rw [indicator_of_notMem hxU, inner_zero_right]; rfl
    have hm0 := h_master u₀_U.1 u₀_Ω.1
      (congrArg W1p.gradient (W1p0.restrictL_extendByZeroL hUΩ u₀_U))
      (extendByZero_gradient_sdiff_ae_zero hUΩ u₀_U) hgrad_D0
    rw [hball_0, neg_zero] at hm0
    exact (setIntegral_sigma_gradient_extendByZero hUk_le σ w φ).symm.trans hm0
  · intro φ
    let u₀_U : W1p0 volume U_dom 2 := W1p0.extendByZeroL (p := 2) hPmU
      ⟨W1p.ofTestFunctionₗ volume (P (Fin.last m)) 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    let u₀_Ω : W1p0 volume Ω 2 := W1p0.extendByZeroL (p := 2) hUΩ u₀_U
    have hgrad_D0 : W1p.gradient u₀_U.1 =ᵐ[volume.restrict (SetLike.coe D_cond)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hD_cond
        (extendByZero_ofTestFunction_gradient_ae hPmU φ),
        ae_restrict_mem D_cond.isOpen.measurableSet] with x hx1 hxD
      rw [hx1, indicator_of_notMem ((hD_disj (Fin.last m)).notMem_of_mem_right hxD)]; rfl
    have hm0 := h_master u₀_U.1 u₀_Ω.1
      (congrArg W1p.gradient (W1p0.restrictL_extendByZeroL hUΩ u₀_U))
      (extendByZero_gradient_sdiff_ae_zero hUΩ u₀_U) hgrad_D0
    have hrhs_ball : ∫ x in ball x_B r, ⟪e₁, W1p.gradient u₀_U.1 x⟫_ℝ =
        ∫ x in ball x_B r, ⟪e₁, ∇ (φ : _ → ℝ) x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (ball_subset_closedBall.trans hball_U)
        (extendByZero_ofTestFunction_gradient_ae hPmU φ),
        ae_restrict_mem measurableSet_ball] with x hx1 hxb
      rw [hx1, indicator_of_mem
        (hball_Pm (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxb)))]
    rw [← setIntegral_sigma_gradient_extendByZero hPmU σ w φ, hm0, hrhs_ball]

end AnalyticHelpers

/-! ### 2. Perfectly conducting regime -/

section ConductorLocalizedPotentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]

private lemma conductor_adjoint_range_contradiction
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe Ω) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe (P 0))))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j)
    (D : Opens (WithLp 2 (ℝ × E))) (hDΩ : D ≤ Ω)
    (hD_disj : ∀ j : Fin (m + 1), Disjoint (SetLike.coe (P j)) (SetLike.coe D)) :
    ¬ (LinearMap.range
          (conductorCellGradientL hΩ hb hconn hpatch D hDΩ (hσ.mono sdiff_subset)
            (SetLike.coe (P (Fin.last m))) (hP_le (Fin.last m))).adjoint.toLinearMap ≤
        LinearMap.range
          (conductorExteriorGradientL hΩ hb hconn hpatch hσ
            (SetLike.coe D) hDΩ).adjoint.toLinearMap) := by
  intro hle
  let Pm := P (Fin.last m)
  let hPmΩ : Pm ≤ Ω := hP_le (Fin.last m)
  let hσD : IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe D) σ σ₀ Mσ :=
    hσ.mono sdiff_subset
  let hσ_bot :
      IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))))
        σ σ₀ Mσ :=
    hσ.mono sdiff_subset
  have : IsFiniteMeasure (volume.restrict (SetLike.coe Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hdip := exists_ball_dipole_source (hP_ne (Fin.last m))
  let x_B := hdip.choose
  let r := hdip.choose_spec.choose
  let e₁ := hdip.choose_spec.choose_spec.choose
  have hdip_spec := hdip.choose_spec.choose_spec.choose_spec
  let G₂ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Pm)) := hdip_spec.1.toLp _
  have hex₂ := existsUnique_conductorSourcePotential hΩ hb hconn hpatch D hDΩ hσD hPmΩ G₂
  let v₂ := hex₂.choose
  have hv₂ := hex₂.choose_spec.1
  have hG₁_ex := hle ⟨G₂, rfl⟩
  let G₁ := hG₁_ex.choose
  have hG₁ : (conductorExteriorGradientL hΩ hb hconn hpatch hσ (SetLike.coe D) hDΩ).adjoint G₁ =
      (conductorCellGradientL hΩ hb hconn hpatch D hDΩ hσD (SetLike.coe Pm) hPmΩ).adjoint G₂ :=
    hG₁_ex.choose_spec
  have hex₁ := existsUnique_conductorSourcePotential hΩ hb hconn hpatch ⊥ bot_le hσ_bot hDΩ G₁
  let v₁_c := hex₁.choose
  have hv₁_c := hex₁.choose_spec.1
  let v₁ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet :=
    ⟨v₁_c.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
      hpatch.measurableSet).le v₁_c.2⟩
  have hsdiff : SetLike.coe Ω \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))) = SetLike.coe Ω := by
    simp only [Opens.coe_bot, sdiff_empty]
  have hv₁' : ∀ ψ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet,
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient ψ.1 x⟫_ℝ =
        ∫ x in SetLike.coe D, ⟪G₁ x, W1p.gradient ψ.1 x⟫_ℝ := fun ψ ↦
    (congrArg (fun S ↦ ∫ x in S, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient ψ.1 x⟫_ℝ)
      hsdiff.symm).trans (hv₁_c ⟨ψ.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
        hpatch.measurableSet).ge ψ.2⟩)
  have hadj₁ := adjoint_conductorExteriorGradientL_eq hΩ hb hconn hpatch hσ hDΩ G₁ v₁ hv₁'
  have hadj₂ :=
    adjoint_conductorCellGradientL_eq hΩ hb hconn hpatch D hDΩ hσD hPmΩ G₂ v₂ hv₂
  have htr_w :
      patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet (v₁_c.1 - v₂.1) = 0 := by
    have h1 : ((meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le v₁_c : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ)) =
        ((meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
          D hDΩ v₂ : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ)) :=
      congrArg Subtype.val (hadj₁.symm.trans (hG₁.trans hadj₂))
    rw [coe_meanZeroConductorTraceL_apply, coe_meanZeroConductorTraceL_apply] at h1
    rw [map_sub, h1, sub_self]
  refine not_exists_solution_of_master_source hb hΩ le_rfl hDΩ hpatch P hP_lip hP_ne hP_conn
    hP_le hP_disj hD_disj hU_conn hpatch₀ hΓ₀_sub hΓ₀_disj
    (by rw [Set.sdiff_self, closure_empty]; exact disjoint_empty _) hσ_pc
    hdip_spec.2.1 hdip_spec.2.2.1 hdip_spec.2.2.2 (v₁_c.1 - v₂.1) htr_w ?_
  intro φ_U φ_Ω _ _ hgrad_φ_D
  have hc_ex := sub_mean_mem_h1MeanZero hΩ hb hpatch φ_U
  let φ_c : h1ConductorSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet D hDΩ :=
    ⟨φ_U - W1p.const hc_ex.choose, by
      rw [mem_h1ConductorSubmodule_iff_mem_h1MeanZero]; refine ⟨hc_ex.choose_spec, Lp.ext ?_⟩
      filter_upwards [W1p.gradient_restrictL_ae hDΩ (φ_U - W1p.const hc_ex.choose), hgrad_φ_D,
        Lp.coeFn_zero (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe D))] with x h1 h2 h3
      rw [h1, gradient_sub_const, h2, h3]⟩
  have heq₁ := hv₁' ⟨φ_U - W1p.const hc_ex.choose, hc_ex.choose_spec⟩
  have heq₁' : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_U x⟫_ℝ =
      ∫ x in SetLike.coe D, ⟪G₁ x, W1p.gradient φ_U x⟫_ℝ := by
    have hlhs : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_U x⟫_ℝ =
        ∫ x in SetLike.coe Ω,
          σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient (φ_U - W1p.const hc_ex.choose) x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe Ω,
        σ x * ⟪W1p.gradient v₁_c.1 x, g x⟫_ℝ) (gradient_sub_const φ_U hc_ex.choose).symm
    have hrhs : ∫ x in SetLike.coe D, ⟪G₁ x, W1p.gradient (φ_U - W1p.const hc_ex.choose) x⟫_ℝ =
        ∫ x in SetLike.coe D, ⟪G₁ x, W1p.gradient φ_U x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe D, ⟪G₁ x, g x⟫_ℝ)
        (gradient_sub_const φ_U hc_ex.choose)
    exact hlhs.trans (heq₁.trans hrhs)
  have heq₂' : ∫ x in SetLike.coe Ω \ SetLike.coe D,
      σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient φ_U x⟫_ℝ =
      ∫ x in SetLike.coe Pm, ⟪G₂ x, W1p.gradient φ_U x⟫_ℝ := by
    have hlhs : ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient φ_U x⟫_ℝ =
        ∫ x in SetLike.coe Ω \ SetLike.coe D,
          σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient φ_c.1 x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe Ω \ SetLike.coe D,
        σ x * ⟪W1p.gradient v₂.1 x, g x⟫_ℝ) (gradient_sub_const φ_U hc_ex.choose).symm
    have hrhs : ∫ x in SetLike.coe Pm, ⟪G₂ x, W1p.gradient φ_c.1 x⟫_ℝ =
        ∫ x in SetLike.coe Pm, ⟪G₂ x, W1p.gradient φ_U x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe Pm, ⟪G₂ x, g x⟫_ℝ)
        (gradient_sub_const φ_U hc_ex.choose)
    exact hlhs.trans ((hv₂ φ_c).trans hrhs)
  have hG₁_0 : ∫ x in SetLike.coe D, ⟪G₁ x, W1p.gradient φ_U x⟫_ℝ = 0 :=
    integral_eq_zero_of_ae (hgrad_φ_D.mono fun x hx ↦ by
      simp only [hx, Pi.zero_apply, inner_zero_right])
  have hv₂_Ω := setIntegral_sigma_sdiff_eq_of_zero hDΩ hσ.memLp_top v₂.1 φ_U
    (integral_eq_zero_of_ae <|
      (gradient_ae_eq_zero_of_mem_h1ConductorSubmodule v₂).mono fun x hx ↦ by
        simp only [hx, Pi.zero_apply, inner_zero_left, mul_zero])
  have hball_Pm' : ball x_B r ⊆ SetLike.coe Pm :=
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hdip_spec.2.1]))).trans hdip_spec.2.2.1
  have h1 : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_U x⟫_ℝ = 0 :=
    heq₁'.trans hG₁_0
  have h2 : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient φ_U x⟫_ℝ =
      ∫ x in ball x_B r, ⟪e₁, W1p.gradient φ_U x⟫_ℝ :=
    hv₂_Ω.symm.trans (heq₂'.trans (setIntegral_ball_dipole_source (U := Ω) hball_Pm' φ_U))
  exact (setIntegral_sigma_gradient_sub hσ.memLp_top v₁_c.1 v₂.1 φ_U).trans
    ((congrArg₂ (· - ·) h1 h2).trans (zero_sub _))

/-- **Adjoint range non-inclusion in the perfectly conducting regime** (`Lemma 5.3`). -/
theorem not_range_conductorCellGradientL_adjoint_le
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe Ω) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe (P 0))))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j) :
    ¬ (LinearMap.range
          (conductorCellGradientL hΩ hb hconn hpatch (cumulExterior Ω P) (cumulExterior_le Ω P)
            (hσ.mono (sdiff_subset : SetLike.coe Ω \ SetLike.coe (cumulExterior Ω P) ⊆
              SetLike.coe Ω))
            (SetLike.coe (P (Fin.last m)))
            (hP_le (Fin.last m) :
              SetLike.coe (P (Fin.last m)) ⊆ SetLike.coe Ω)).adjoint.toLinearMap ≤
        LinearMap.range
          (conductorExteriorGradientL hΩ hb hconn hpatch hσ
            (SetLike.coe (cumulExterior Ω P)) (cumulExterior_subset Ω P)).adjoint.toLinearMap) :=
  conductor_adjoint_range_contradiction hΩ hb hconn hpatch P hP_lip hP_ne hP_conn hP_le hP_disj
    hU_conn hpatch₀ hΓ₀_sub hΓ₀_disj hσ hσ_pc (cumulExterior Ω P) (cumulExterior_le Ω P)
    (fun j ↦ Set.disjoint_left.mpr fun x hxPj hxD ↦
      ((coe_cumulExterior Ω P ▸ hxD : x ∈ SetLike.coe Ω \ cumulClosure P (Fin.last m)).2
        ((mem_cumulClosure_iff P (Fin.last m) x).mpr ⟨j, Fin.is_le j, subset_closure hxPj⟩)))

/-- **Localized potentials in the perfectly conducting regime** (`Lemma 5.3`). For every `K > 0`
and `ε > 0`, there exists a sequence `f : ℕ → l2MeanZeroSubmodule Γ` driving
`K * ∫_{Ω \setminus Q_m} ‖∇u_{f_i}‖ ^ 2 - ε * ∫_{P_m} ‖∇û_{f_i}‖ ^ 2` to `-∞`. -/
theorem exists_seq_tendsto_atBot_conductor
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe Ω) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe (P 0))))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    ∃ f : ℕ → l2MeanZeroSubmodule Γ,
      Tendsto (fun i ↦
        K * (∫ x in SetLike.coe (cumulExterior Ω P),
              ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2) -
        ε * (∫ x in SetLike.coe (P (Fin.last m)),
              ‖W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch (cumulExterior Ω P)
                (cumulExterior_le Ω P)
                (hσ.mono (sdiff_subset : SetLike.coe Ω \ SetLike.coe (cumulExterior Ω P) ⊆
                  SetLike.coe Ω)) (f i)).1 x‖ ^ 2))
        atTop atBot := by
  have hnot := not_range_conductorCellGradientL_adjoint_le hΩ hb hconn hpatch P hP_lip hP_ne
    hP_conn hP_le hP_disj hU_conn hpatch₀ hΓ₀_sub hΓ₀_disj hσ hσ_pc
  obtain ⟨f, hf⟩ := exists_seq_tendsto_atBot_of_not_range_adjoint_le hnot hK hε
  refine ⟨f, hf.congr fun i ↦ ?_⟩
  exact congrArg₂ (· - ·)
    (congrArg (K * ·) (norm_conductorExteriorGradientL_sq hΩ hb hconn hpatch hσ
      (SetLike.coe (cumulExterior Ω P)) (cumulExterior_subset Ω P) (f i)))
    (congrArg (ε * ·) (norm_conductorCellGradientL_sq hΩ hb hconn hpatch (cumulExterior Ω P)
      (cumulExterior_le Ω P) (hσ.mono sdiff_subset) (SetLike.coe (P (Fin.last m)))
      (hP_le (Fin.last m)) (f i)))

end ConductorLocalizedPotentials

/-! ### 3. Perfectly insulating regime -/

section InsulatorLocalizedPotentials

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {Γ : Set (WithLp 2 (ℝ × E))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]

omit [Nontrivial E] in
private lemma setIntegral_sigma_gradient_restrictL_eq
    {Ω U_m : Opens (WithLp 2 (ℝ × E))} (hUΩ : U_m ≤ Ω)
    (σ : WithLp 2 (ℝ × E) → ℝ) (u φ_Ω : W1p volume Ω 2) (φ_U : W1p volume U_m 2)
    (hgrad_eq : W1p.gradient (W1p.restrictL hUΩ φ_Ω) = W1p.gradient φ_U) :
    ∫ x in SetLike.coe U_m, σ x * ⟪W1p.gradient u x, W1p.gradient φ_Ω x⟫_ℝ =
      ∫ x in SetLike.coe U_m,
        σ x * ⟪W1p.gradient (W1p.restrictL hUΩ u) x, W1p.gradient φ_U x⟫_ℝ := by
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_restrictL_ae hUΩ u,
    W1p.gradient_restrictL_ae hUΩ φ_Ω] with x h1 h2
  rw [← h1, ← h2, hgrad_eq]

private lemma insulator_adjoint_range_contradiction
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {LU : ℝ≥0} (U_m : Opens (WithLp 2 (ℝ × E))) (hUΩ : U_m ≤ Ω)
    (hU_lip : (SetLike.coe U_m).IsLipschitzDomainWith LU)
    (hU_conn_m : IsPreconnected (SetLike.coe U_m))
    (hΓU_disj : Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe U_m)))
    (hPmU : P (Fin.last m) ≤ U_m) (hP_le_Um : ∀ j : Fin (m + 1), P j ≤ U_m)
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe Ω) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe (P 0))))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j) :
    ¬ (LinearMap.range
          (insulatorCellGradientL hU_lip (hb.subset hUΩ) hU_conn_m
            (hpatch.restrict_subdomain hUΩ hΓU_disj) hUΩ hσ
            (SetLike.coe (P (Fin.last m))) hPmU).adjoint.toLinearMap ≤
        LinearMap.range
          (insulatorExteriorGradientL hΩ hb hconn hpatch hσ U_m).adjoint.toLinearMap) := by
  have hpatchU := hpatch.restrict_subdomain hUΩ hΓU_disj
  intro hle
  let Pm := P (Fin.last m)
  let hσ_bot :
      IsEllipticConductivityOn (SetLike.coe Ω \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))))
        σ σ₀ Mσ :=
    hσ.mono sdiff_subset
  have : IsFiniteMeasure (volume.restrict (SetLike.coe Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have : IsFiniteMeasure (volume.restrict (SetLike.coe U_m)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hb.subset hUΩ).measure_lt_top⟩
  have hdip := exists_ball_dipole_source (hP_ne (Fin.last m))
  let x_B := hdip.choose
  let r := hdip.choose_spec.choose
  let e₁ := hdip.choose_spec.choose_spec.choose
  have hdip_spec := hdip.choose_spec.choose_spec.choose_spec
  let G₂ : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (SetLike.coe Pm)) := hdip_spec.1.toLp _
  have hex₂ := existsUnique_conductorSourcePotential hU_lip (hb.subset hUΩ)
    hU_conn_m hpatchU ⊥ bot_le ((hσ.mono hUΩ).mono sdiff_subset) hPmU G₂
  let v₂_c := hex₂.choose
  have hv₂_c := hex₂.choose_spec.1
  let v₂ : h1MeanZeroSubmodule hU_lip (hb.subset hUΩ) hpatchU.subset_frontier
      hpatchU.measurableSet :=
    ⟨v₂_c.1, (h1ConductorSubmodule_bot hU_lip (hb.subset hUΩ) hpatchU.subset_frontier
      hpatchU.measurableSet).le v₂_c.2⟩
  have hG₁_ex := hle ⟨G₂, rfl⟩
  let G₁ := hG₁_ex.choose
  have hG₁ : (insulatorExteriorGradientL hΩ hb hconn hpatch hσ U_m).adjoint G₁ =
      (insulatorCellGradientL hU_lip (hb.subset hUΩ) hU_conn_m
        hpatchU hUΩ hσ (SetLike.coe Pm) hPmU).adjoint G₂ :=
    hG₁_ex.choose_spec
  have hex₁ := existsUnique_conductorSourcePotential hΩ hb hconn hpatch ⊥ bot_le
    hσ_bot (sdiff_subset : SetLike.coe Ω \ SetLike.coe U_m ⊆ SetLike.coe Ω) G₁
  let v₁_c := hex₁.choose
  have hv₁_c := hex₁.choose_spec.1
  let v₁ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet :=
    ⟨v₁_c.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
      hpatch.measurableSet).le v₁_c.2⟩
  have hsdiffΩ : SetLike.coe Ω \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))) = SetLike.coe Ω := by
    simp only [Opens.coe_bot, sdiff_empty]
  have hsdiffU :
      SetLike.coe U_m \ SetLike.coe (⊥ : Opens (WithLp 2 (ℝ × E))) = SetLike.coe U_m := by
    simp only [Opens.coe_bot, sdiff_empty]
  have hv₁' : ∀ ψ : h1MeanZeroSubmodule hΩ hb hpatch.subset_frontier hpatch.measurableSet,
      ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient ψ.1 x⟫_ℝ =
        ∫ x in SetLike.coe Ω \ SetLike.coe U_m, ⟪G₁ x, W1p.gradient ψ.1 x⟫_ℝ := fun ψ ↦
    (congrArg (fun S ↦ ∫ x in S, σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient ψ.1 x⟫_ℝ)
      hsdiffΩ.symm).trans (hv₁_c ⟨ψ.1, (h1ConductorSubmodule_bot hΩ hb hpatch.subset_frontier
        hpatch.measurableSet).ge ψ.2⟩)
  have hv₂' : ∀ ψ : h1MeanZeroSubmodule hU_lip (hb.subset hUΩ) hpatchU.subset_frontier
      hpatchU.measurableSet,
      ∫ x in SetLike.coe U_m, σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient ψ.1 x⟫_ℝ =
        ∫ x in SetLike.coe Pm, ⟪G₂ x, W1p.gradient ψ.1 x⟫_ℝ := fun ψ ↦
    (congrArg (fun S ↦ ∫ x in S, σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient ψ.1 x⟫_ℝ)
      hsdiffU.symm).trans (hv₂_c ⟨ψ.1, (h1ConductorSubmodule_bot hU_lip (hb.subset hUΩ)
        hpatchU.subset_frontier hpatchU.measurableSet).ge ψ.2⟩)
  have hadj₁ := adjoint_insulatorExteriorGradientL_eq hΩ hb hconn hpatch hσ U_m G₁ v₁ hv₁'
  have hadj₂ := adjoint_insulatorCellGradientL_eq hU_lip (hb.subset hUΩ) hU_conn_m
    hpatchU hUΩ hσ hPmU G₂ v₂ hv₂'
  have htr_w : patchTraceL hU_lip (hb.subset hUΩ) hpatchU.subset_frontier
      hpatchU.measurableSet (W1p.restrictL hUΩ v₁_c.1 - v₂_c.1) = 0 := by
    have hcomp := DFunLike.congr_fun
      (patchTraceL_comp_restrictL hΩ hb hUΩ hU_lip (hb.subset hUΩ)
        hpatch.subset_frontier hpatchU.subset_frontier hpatch.measurableSet) v₁_c.1
    have h1 : ((meanZeroConductorTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet
        ⊥ bot_le v₁_c : l2MeanZeroSubmodule Γ) : Lp ℝ 2 (boundaryPatchMeasure Γ)) =
        ((meanZeroConductorTraceL hU_lip (hb.subset hUΩ) hpatchU.subset_frontier
          hpatchU.measurableSet ⊥ bot_le v₂_c : l2MeanZeroSubmodule Γ) :
            Lp ℝ 2 (boundaryPatchMeasure Γ)) :=
      congrArg Subtype.val (hadj₁.symm.trans (hG₁.trans hadj₂))
    have h1' : patchTraceL hΩ hb hpatch.subset_frontier hpatch.measurableSet v₁_c.1 =
        patchTraceL hU_lip (hb.subset hUΩ) hpatchU.subset_frontier hpatchU.measurableSet v₂_c.1 :=
      (coe_meanZeroConductorTraceL_apply hΩ hb hpatch.subset_frontier
        hpatch.measurableSet ⊥ bot_le v₁_c).symm.trans
        (h1.trans (coe_meanZeroConductorTraceL_apply hU_lip (hb.subset hUΩ)
          hpatchU.subset_frontier hpatchU.measurableSet ⊥ bot_le v₂_c))
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr (hcomp.trans h1'))
  have hUm_sdiff_sub :
      SetLike.coe U_m \ SetLike.coe (P 0) ⊆ SetLike.coe Ω \ SetLike.coe (P 0) :=
    sdiff_le_sdiff_right (fun _ hx ↦ hUΩ hx)
  refine not_exists_solution_of_master_source hb hU_lip hUΩ bot_le hpatchU P hP_lip hP_ne hP_conn
    hP_le_Um hP_disj (fun _ ↦ disjoint_bot_right) hU_conn
    (hpatch₀.restrict_subdomain hUΩ (hΓU_disj.mono_left (hΓ₀_sub.trans inter_subset_right)))
    hΓ₀_sub (hΓ₀_disj.mono_right (closure_mono hUm_sdiff_sub))
    (hΓU_disj.mono_left (hΓ₀_sub.trans inter_subset_right))
    hσ_pc hdip_spec.2.1 hdip_spec.2.2.1 hdip_spec.2.2.2 (W1p.restrictL hUΩ v₁_c.1 - v₂_c.1) htr_w ?_
  intro φ_U φ_Ω hgrad_eq hgrad_ext0 _
  have hc₁ := sub_mean_mem_h1MeanZero hΩ hb hpatch φ_Ω
  have hc₂ := sub_mean_mem_h1MeanZero hU_lip (hb.subset hUΩ) hpatchU φ_U
  have heq₁ := hv₁' ⟨φ_Ω - W1p.const hc₁.choose, hc₁.choose_spec⟩
  have heq₂ := hv₂' ⟨φ_U - W1p.const hc₂.choose, hc₂.choose_spec⟩
  have heq₁' : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_Ω x⟫_ℝ =
      ∫ x in SetLike.coe Ω \ SetLike.coe U_m, ⟪G₁ x, W1p.gradient φ_Ω x⟫_ℝ := by
    have hlhs : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_Ω x⟫_ℝ =
        ∫ x in SetLike.coe Ω,
          σ x * ⟪W1p.gradient v₁.1 x, W1p.gradient (φ_Ω - W1p.const hc₁.choose) x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe Ω,
        σ x * ⟪W1p.gradient v₁_c.1 x, g x⟫_ℝ) (gradient_sub_const φ_Ω hc₁.choose).symm
    have hrhs : ∫ x in SetLike.coe Ω \ SetLike.coe U_m,
        ⟪G₁ x, W1p.gradient (φ_Ω - W1p.const hc₁.choose) x⟫_ℝ =
        ∫ x in SetLike.coe Ω \ SetLike.coe U_m, ⟪G₁ x, W1p.gradient φ_Ω x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe Ω \ SetLike.coe U_m, ⟪G₁ x, g x⟫_ℝ)
        (gradient_sub_const φ_Ω hc₁.choose)
    exact hlhs.trans (heq₁.trans hrhs)
  have heq₂' : ∫ x in SetLike.coe U_m, σ x * ⟪W1p.gradient v₂_c.1 x, W1p.gradient φ_U x⟫_ℝ =
      ∫ x in SetLike.coe Pm, ⟪G₂ x, W1p.gradient φ_U x⟫_ℝ := by
    have hlhs : ∫ x in SetLike.coe U_m, σ x * ⟪W1p.gradient v₂_c.1 x, W1p.gradient φ_U x⟫_ℝ =
        ∫ x in SetLike.coe U_m,
          σ x * ⟪W1p.gradient v₂.1 x, W1p.gradient (φ_U - W1p.const hc₂.choose) x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe U_m,
        σ x * ⟪W1p.gradient v₂_c.1 x, g x⟫_ℝ) (gradient_sub_const φ_U hc₂.choose).symm
    have hrhs : ∫ x in SetLike.coe Pm,
        ⟪G₂ x, W1p.gradient (φ_U - W1p.const hc₂.choose) x⟫_ℝ =
        ∫ x in SetLike.coe Pm, ⟪G₂ x, W1p.gradient φ_U x⟫_ℝ :=
      congrArg (fun g ↦ ∫ x in SetLike.coe Pm, ⟪G₂ x, g x⟫_ℝ)
        (gradient_sub_const φ_U hc₂.choose)
    exact hlhs.trans (heq₂.trans hrhs)
  have hG₁_0 : ∫ x in SetLike.coe Ω \ SetLike.coe U_m, ⟪G₁ x, W1p.gradient φ_Ω x⟫_ℝ = 0 :=
    integral_eq_zero_of_ae (hgrad_ext0.mono fun x hx ↦ by
      simp only [hx, Pi.zero_apply, inner_zero_right])
  have hv₁_split : ∫ x in SetLike.coe Ω, σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_Ω x⟫_ℝ =
      ∫ x in SetLike.coe U_m,
        σ x * ⟪W1p.gradient (W1p.restrictL hUΩ v₁_c.1) x, W1p.gradient φ_U x⟫_ℝ := by
    have hintF : IntegrableOn
        (fun x ↦ σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_Ω x⟫_ℝ)
        (SetLike.coe Ω) volume :=
      integrable_mul_inner_memLp hσ.memLp_top (W1p.gradient v₁_c.1) (W1p.gradient φ_Ω)
    have hUΩ_sub : (SetLike.coe U_m : Set (WithLp 2 (ℝ × E))) ⊆ SetLike.coe Ω := hUΩ
    have hsp := setIntegral_union (s := SetLike.coe Ω \ SetLike.coe U_m) (t := SetLike.coe U_m)
      (f := fun x ↦ σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_Ω x⟫_ℝ)
      disjoint_sdiff_left U_m.isOpen.measurableSet
      (hintF.mono_set sdiff_subset) (hintF.mono_set hUΩ_sub)
    rw [sdiff_union_of_subset hUΩ_sub] at hsp
    have h_out0 : ∫ x in SetLike.coe Ω \ SetLike.coe U_m,
        σ x * ⟪W1p.gradient v₁_c.1 x, W1p.gradient φ_Ω x⟫_ℝ = 0 :=
      integral_eq_zero_of_ae (hgrad_ext0.mono fun x hx ↦ by
        simp only [hx, Pi.zero_apply, inner_zero_right, mul_zero])
    rw [hsp, h_out0, zero_add]
    exact setIntegral_sigma_gradient_restrictL_eq hUΩ σ v₁_c.1 φ_Ω φ_U hgrad_eq
  have hball_Pm' : ball x_B r ⊆ SetLike.coe Pm :=
    (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith [hdip_spec.2.1]))).trans hdip_spec.2.2.1
  have h1 : ∫ x in SetLike.coe U_m,
      σ x * ⟪W1p.gradient (W1p.restrictL hUΩ v₁_c.1) x, W1p.gradient φ_U x⟫_ℝ = 0 :=
    hv₁_split.symm.trans (heq₁'.trans hG₁_0)
  have h2 : ∫ x in SetLike.coe U_m, σ x * ⟪W1p.gradient v₂_c.1 x, W1p.gradient φ_U x⟫_ℝ =
      ∫ x in ball x_B r, ⟪e₁, W1p.gradient φ_U x⟫_ℝ :=
    heq₂'.trans (setIntegral_ball_dipole_source (U := U_m) hball_Pm' φ_U)
  exact (setIntegral_sigma_gradient_sub (hσ.mono hUΩ).memLp_top
      (W1p.restrictL hUΩ v₁_c.1) v₂_c.1 φ_U).trans ((congrArg₂ (· - ·) h1 h2).trans (zero_sub _))

/-- **Adjoint range non-inclusion in the perfectly insulating regime** (`Lemma 5.2`). -/
theorem not_range_insulatorCellGradientL_adjoint_le
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {LU : ℝ≥0} (hU_lip : (SetLike.coe (cumulInterior P (Fin.last m))).IsLipschitzDomainWith LU)
    (hΓU_disj :
      Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe (cumulInterior P (Fin.last m)))))
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe Ω) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe (P 0))))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j) :
    ¬ (LinearMap.range
          (insulatorCellGradientL hU_lip (hb.subset (cumulInterior_le hΩ hP_le (Fin.last m)))
            (hU_conn (Fin.last m))
            (hpatch.restrict_subdomain (cumulInterior_le hΩ hP_le (Fin.last m)) hΓU_disj)
            (cumulInterior_le hΩ hP_le (Fin.last m)) hσ (SetLike.coe (P (Fin.last m)))
            (cell_le_cumulInterior P le_rfl)).adjoint.toLinearMap ≤
        LinearMap.range
          (insulatorExteriorGradientL hΩ hb hconn hpatch hσ
            (cumulInterior P (Fin.last m))).adjoint.toLinearMap) :=
  insulator_adjoint_range_contradiction hΩ hb hconn hpatch P hP_lip hP_ne hP_conn
    hP_disj hU_conn (cumulInterior P (Fin.last m)) (cumulInterior_le hΩ hP_le (Fin.last m))
    hU_lip (hU_conn (Fin.last m)) hΓU_disj (cell_le_cumulInterior P le_rfl)
    (fun j ↦ cell_le_cumulInterior P (Fin.is_le j))
    hpatch₀ hΓ₀_sub hΓ₀_disj hσ hσ_pc

/-- **Localized potentials in the perfectly insulating regime** (`Lemma 5.2`). For every `K₀ > 0`
and `ε̃ > 0`, there exists a sequence `f : ℕ → l2MeanZeroSubmodule Γ` driving
`K₀ * ∫_{Ω \setminus U_m} ‖∇u_{f_i}‖ ^ 2 - ε̃ * ∫_{P_m} ‖∇ǔ_{f_i}‖ ^ 2` to `-∞`. -/
theorem exists_seq_tendsto_atBot_insulator
    (hΩ : (SetLike.coe Ω).IsLipschitzDomainWith L) (hb : IsBounded (SetLike.coe Ω))
    (hconn : IsPreconnected (SetLike.coe Ω)) (hpatch : IsOpenBoundaryPatch (SetLike.coe Ω) Γ)
    {m : ℕ} (P : Fin (m + 1) → Opens (WithLp 2 (ℝ × E))) {LP : Fin (m + 1) → ℝ≥0}
    (hP_lip : ∀ j : Fin (m + 1), (SetLike.coe (P j)).IsLipschitzDomainWith (LP j))
    (hP_ne : ∀ j : Fin (m + 1), (SetLike.coe (P j)).Nonempty)
    (hP_conn : ∀ j : Fin (m + 1), IsPreconnected (SetLike.coe (P j)))
    (hP_le : ∀ j : Fin (m + 1), P j ≤ Ω)
    (hP_disj : Pairwise (Disjoint on fun j : Fin (m + 1) ↦ (SetLike.coe (P j))))
    (hU_conn : ∀ k : Fin (m + 1), IsPreconnected (SetLike.coe (cumulInterior P k)))
    {LU : ℝ≥0} (hU_lip : (SetLike.coe (cumulInterior P (Fin.last m))).IsLipschitzDomainWith LU)
    (hΓU_disj :
      Disjoint Γ (closure (SetLike.coe Ω \ SetLike.coe (cumulInterior P (Fin.last m)))))
    {Γ₀ : Set (WithLp 2 (ℝ × E))} (hpatch₀ : IsOpenBoundaryPatch (SetLike.coe Ω) Γ₀)
    (hΓ₀_sub : Γ₀ ⊆ frontier (SetLike.coe (P 0)) ∩ Γ)
    (hΓ₀_disj : Disjoint Γ₀ (closure (SetLike.coe Ω \ SetLike.coe (P 0))))
    {σ : WithLp 2 (ℝ × E) → ℝ} {σ₀ Mσ : ℝ}
    (hσ : IsEllipticConductivityOn (SetLike.coe Ω) σ σ₀ Mσ)
    (hσ_pc : ∀ j : Fin (m + 1), ∃ γ_j : ℝ, 0 < γ_j ∧ ∀ x ∈ (SetLike.coe (P j)), σ x = γ_j)
    {K₀ εt : ℝ} (hK₀ : 0 < K₀) (hεt : 0 < εt) :
    ∃ f : ℕ → l2MeanZeroSubmodule Γ,
      Tendsto (fun i ↦
        K₀ * (∫ x in SetLike.coe Ω \ SetLike.coe (cumulInterior P (Fin.last m)),
              ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2) -
        εt * (∫ x in SetLike.coe (P (Fin.last m)),
              ‖W1p.gradient
                (potentialMap hU_lip (hb.subset (cumulInterior_le hΩ hP_le (Fin.last m)))
                  (hU_conn (Fin.last m))
                  (hpatch.restrict_subdomain (cumulInterior_le hΩ hP_le (Fin.last m)) hΓU_disj)
                  (hσ.mono (cumulInterior_le hΩ hP_le (Fin.last m) :
                    SetLike.coe (cumulInterior P (Fin.last m)) ⊆ SetLike.coe Ω))
                  (f i)).1 x‖ ^ 2))
        atTop atBot := by
  have hnot := not_range_insulatorCellGradientL_adjoint_le hΩ hb hconn hpatch P hP_lip hP_ne
    hP_conn hP_le hP_disj hU_conn hU_lip hΓU_disj hpatch₀ hΓ₀_sub hΓ₀_disj hσ hσ_pc
  obtain ⟨f, hf⟩ := exists_seq_tendsto_atBot_of_not_range_adjoint_le hnot hK₀ hεt
  refine ⟨f, hf.congr fun i ↦ ?_⟩
  exact congrArg₂ (· - ·)
    (congrArg (K₀ * ·) (norm_insulatorExteriorGradientL_sq hΩ hb hconn hpatch hσ
      (cumulInterior P (Fin.last m)) (f i)))
    (congrArg (εt * ·) (norm_insulatorCellGradientL_sq hU_lip
      (hb.subset (cumulInterior_le hΩ hP_le (Fin.last m))) (hU_conn (Fin.last m))
      (hpatch.restrict_subdomain (cumulInterior_le hΩ hP_le (Fin.last m)) hΓU_disj)
      (cumulInterior_le hΩ hP_le (Fin.last m)) hσ (SetLike.coe (P (Fin.last m)))
      (cell_le_cumulInterior P le_rfl) (f i)))

end InsulatorLocalizedPotentials

/-! ### 4. Concrete two-cell slab benchmark on `unitSquareOpens` -/

section TwoCellSlabBenchmark

open TauCeti

private def twoCellSlabPartition : Fin 2 → Opens (WithLp 2 (ℝ × ℝ)) := fun j ↦
  if j = 0 then ⟨openRect 0 1 0 (1 / 2), isOpen_openRect 0 1 0 (1 / 2)⟩
  else ⟨openRect 0 1 (1 / 2) 1, isOpen_openRect 0 1 (1 / 2) 1⟩

private def twoCellSlabSigma : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ if x.snd < 1 / 2 then 1 else 2

private lemma twoCellSlab_hypotheses {L : ℝ≥0}
    (hΩ : (SetLike.coe unitSquareOpens).IsLipschitzDomainWith L) :
    (∃ LP : Fin 2 → ℝ≥0,
      ∀ j : Fin 2, (SetLike.coe (twoCellSlabPartition j)).IsLipschitzDomainWith (LP j)) ∧
    (∀ j : Fin 2, (SetLike.coe (twoCellSlabPartition j)).Nonempty) ∧
    (∀ j : Fin 2, IsPreconnected (SetLike.coe (twoCellSlabPartition j))) ∧
    (∀ j : Fin 2, twoCellSlabPartition j ≤ unitSquareOpens) ∧
    Pairwise (Disjoint on fun j : Fin 2 ↦ (SetLike.coe (twoCellSlabPartition j))) ∧
    cumulInterior twoCellSlabPartition (Fin.last 1) = unitSquareOpens ∧
    (∀ k : Fin 2, IsPreconnected (SetLike.coe (cumulInterior twoCellSlabPartition k))) ∧
    (unitSquareBottomPatch ⊆
      frontier (SetLike.coe (twoCellSlabPartition 0)) ∩ unitSquareBottomPatch) ∧
    Disjoint unitSquareBottomPatch
      (closure (SetLike.coe unitSquareOpens \ SetLike.coe (twoCellSlabPartition 0))) ∧
    IsEllipticConductivityOn (SetLike.coe unitSquareOpens) twoCellSlabSigma 1 2 ∧
    (∀ j : Fin 2, ∃ γ_j : ℝ, 0 < γ_j ∧
      ∀ x ∈ (SetLike.coe (twoCellSlabPartition j)), twoCellSlabSigma x = γ_j) := by
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  have hpoly0 := isBoundedLipschitzPolyhedron_openRect
    (x₀ := 0) (x₁ := 1) (y₀ := 0) (y₁ := 1 / 2) zero_lt_one (by norm_num)
  have hpoly1 := isBoundedLipschitzPolyhedron_openRect
    (x₀ := 0) (x₁ := 1) (y₀ := 1 / 2) (y₁ := 1) zero_lt_one (by norm_num)
  obtain ⟨L₀, hL₀⟩ := hpoly0.exists_isLipschitzDomainWith
  obtain ⟨L₁, hL₁⟩ := hpoly1.exists_isLipschitzDomainWith
  have hP_lip : ∀ j : Fin 2, (SetLike.coe (twoCellSlabPartition j)).IsLipschitzDomainWith
      (if j = 0 then L₀ else L₁) := fun j ↦ by fin_cases j <;> [exact hL₀; exact hL₁]
  have hP_ne : ∀ j : Fin 2, (SetLike.coe (twoCellSlabPartition j)).Nonempty := fun j ↦ by
    fin_cases j <;> [exact hpoly0.nonempty; exact hpoly1.nonempty]
  have hP_conn : ∀ j : Fin 2, IsPreconnected (SetLike.coe (twoCellSlabPartition j)) := fun j ↦ by
    fin_cases j <;>
      [exact hpoly0.isConnected.isPreconnected; exact hpoly1.isConnected.isPreconnected]
  have hP_le : ∀ j : Fin 2, twoCellSlabPartition j ≤ unitSquareOpens := fun j x hx ↦ by
    change x ∈ SetLike.coe unitSquareOpens; rw [unitSquareOpens_coe, mem_openRect_iff]
    fin_cases j
    · change x ∈ openRect 0 1 0 (1 / 2) at hx; rw [mem_openRect_iff] at hx
      exact ⟨hx.1, hx.2.1, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
    · change x ∈ openRect 0 1 (1 / 2) 1 at hx; rw [mem_openRect_iff] at hx
      exact ⟨hx.1, hx.2.1, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have hP_disj : Pairwise (Disjoint on fun j : Fin 2 ↦ (SetLike.coe (twoCellSlabPartition j))) :=
    fun i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
      fin_cases i <;> fin_cases j <;> simp at hij
      · change x ∈ openRect 0 1 0 (1 / 2) at hxi; rw [mem_openRect_iff] at hxi
        change x ∈ openRect 0 1 (1 / 2) 1 at hxj; rw [mem_openRect_iff] at hxj
        linarith [hxi.2.2.2, hxj.2.2.1]
      · change x ∈ openRect 0 1 (1 / 2) 1 at hxi; rw [mem_openRect_iff] at hxi
        change x ∈ openRect 0 1 0 (1 / 2) at hxj; rw [mem_openRect_iff] at hxj
        linarith [hxi.2.2.1, hxj.2.2.2]
  have hU1_eq : cumulInterior twoCellSlabPartition (Fin.last 1) = unitSquareOpens := by
    apply Opens.ext
    have hcl1 : cumulClosure twoCellSlabPartition (Fin.last 1) =
        closure (SetLike.coe unitSquareOpens) := by
      have h0 : cumulClosure twoCellSlabPartition ⟨0, Nat.zero_lt_two⟩ =
          closure (SetLike.coe (twoCellSlabPartition 0)) := by ext x; simp [cumulClosure_def]
      change cumulClosure twoCellSlabPartition ⟨1, Nat.one_lt_two⟩ = _
      rw [cumulClosure_succ_eq twoCellSlabPartition (n := 0) Nat.zero_lt_one, h0]
      have hc0 :=
        closure_openRect (x₀ := 0) (x₁ := 1) (y₀ := 0) (y₁ := 1 / 2) zero_lt_one (by norm_num)
      have hc1 :=
        closure_openRect (x₀ := 0) (x₁ := 1) (y₀ := 1 / 2) (y₁ := 1) zero_lt_one (by norm_num)
      change closure (openRect 0 1 0 (1 / 2)) ∪ closure (openRect 0 1 (1 / 2) 1) = _
      rw [hc0, hc1, unitSquareOpens_coe, closure_openRect zero_lt_one zero_lt_one]
      ext x; simp only [mem_union, mem_ofPred_eq]; constructor
      · rintro (h | h) <;> exact ⟨h.1, h.2.1, by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
      · rintro ⟨hx0, hx1, hy0, hy1⟩
        rcases le_total x.snd (1 / 2) with hle | hge
        · exact Or.inl ⟨hx0, hx1, hy0, hle⟩
        · exact Or.inr ⟨hx0, hx1, hge, hy1⟩
    rw [coe_cumulInterior, hcl1, interior_closure_eq_of_isLipschitzDomainWith hΩ]
  have hU_conn : ∀ k : Fin 2, IsPreconnected (SetLike.coe (cumulInterior twoCellSlabPartition k)) :=
    fun k ↦ by
      fin_cases k
      · change IsPreconnected (SetLike.coe (cumulInterior twoCellSlabPartition 0))
        rw [cumulInterior_zero (hP_lip 0)]; exact hP_conn 0
      · change IsPreconnected (SetLike.coe (cumulInterior twoCellSlabPartition (Fin.last 1)))
        rw [hU1_eq]; exact hsq.isConnected.isPreconnected
  let hpatch := isOpenBoundaryPatch_unitSquareBottomPatch.1
  have hΓ₀_sub : unitSquareBottomPatch ⊆
      frontier (SetLike.coe (twoCellSlabPartition 0)) ∩ unitSquareBottomPatch := by
    refine subset_inter (fun x hx ↦ ?_) Subset.rfl
    have hxF := hpatch.subset_frontier hx
    rw [unitSquareBottomPatch_def] at hx
    have hxU : x.snd < 1 / 2 := (hx.2 : _ ∧ x.snd < 1 / 2).2
    rw [unitSquareOpens_coe, (isOpen_openRect 0 1 0 1).frontier_eq,
      closure_openRect zero_lt_one zero_lt_one] at hxF
    change x ∈ frontier (openRect 0 1 0 (1 / 2))
    rw [(isOpen_openRect 0 1 0 (1 / 2)).frontier_eq,
      closure_openRect zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)]
    simp only [Set.mem_sdiff, mem_ofPred_eq, mem_openRect_iff] at hxF ⊢
    exact ⟨⟨hxF.1.1, hxF.1.2.1, hxF.1.2.2.1, hxU.le⟩,
      fun h ↦ hxF.2 ⟨h.1, h.2.1, h.2.2.1, by linarith [h.2.2.2]⟩⟩
  have hΓ₀_disj : Disjoint unitSquareBottomPatch
      (closure (SetLike.coe unitSquareOpens \ SetLike.coe (twoCellSlabPartition 0))) := by
    rw [Set.disjoint_left]; intro x hx hx_cl
    rw [unitSquareBottomPatch_def] at hx
    have hxU : x.snd < 1 / 2 := (hx.2 : _ ∧ x.snd < 1 / 2).2
    let R_top : Set (WithLp 2 (ℝ × ℝ)) :=
      {y | 0 ≤ y.fst ∧ y.fst ≤ 1 ∧ 1 / 2 ≤ y.snd ∧ y.snd ≤ 1}
    have hR_cl : IsClosed R_top := by
      have heq := closure_openRect (x₀ := 0) (x₁ := 1) (y₀ := 1 / 2) (y₁ := 1)
        zero_lt_one (by norm_num)
      dsimp only [R_top]; rw [← heq]; exact isClosed_closure
    have hsub : SetLike.coe unitSquareOpens \ SetLike.coe (twoCellSlabPartition 0) ⊆ R_top := by
      intro y ⟨hyΩ, hyP0⟩
      rw [unitSquareOpens_coe, mem_openRect_iff] at hyΩ
      change y ∉ openRect 0 1 0 (1 / 2) at hyP0; rw [mem_openRect_iff] at hyP0
      have hy_ge : 1 / 2 ≤ y.snd := by
        by_contra hlt; push Not at hlt; exact hyP0 ⟨hyΩ.1, hyΩ.2.1, hyΩ.2.2.1, hlt⟩
      exact ⟨hyΩ.1.le, hyΩ.2.1.le, hy_ge, hyΩ.2.2.2.le⟩
    have hmem := hR_cl.closure_subset_iff.mpr hsub hx_cl; linarith [hmem.2.2.1]
  have hσ : IsEllipticConductivityOn (SetLike.coe unitSquareOpens) twoCellSlabSigma 1 2 := by
    rw [isEllipticConductivityOn_iff]
    have hmeas : Measurable twoCellSlabSigma :=
      Measurable.ite (measurableSet_lt (WithLp.continuous_snd 2 ℝ ℝ).measurable measurable_const)
        measurable_const measurable_const
    refine ⟨one_pos, by norm_num, hmeas.aestronglyMeasurable, Eventually.of_forall fun x ↦ ?_⟩
    dsimp only [twoCellSlabSigma]; split_ifs <;> norm_num
  have hσ_pc : ∀ j : Fin 2, ∃ γ_j : ℝ, 0 < γ_j ∧
      ∀ x ∈ (SetLike.coe (twoCellSlabPartition j)), twoCellSlabSigma x = γ_j := fun j ↦ by
    fin_cases j
    · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
      change x ∈ openRect 0 1 0 (1 / 2) at hx; rw [mem_openRect_iff] at hx
      dsimp only [twoCellSlabSigma]; split_ifs with hlt <;> [rfl; linarith [hx.2.2.2]]
    · refine ⟨2, by norm_num, fun x hx ↦ ?_⟩
      change x ∈ openRect 0 1 (1 / 2) 1 at hx; rw [mem_openRect_iff] at hx
      dsimp only [twoCellSlabSigma]; split_ifs with hlt <;> [linarith [hx.2.2.1]; rfl]
  exact ⟨⟨_, hP_lip⟩, hP_ne, hP_conn, hP_le, hP_disj, hU1_eq, hU_conn, hΓ₀_sub, hΓ₀_disj, hσ, hσ_pc⟩

private lemma integral_gradient_potentialMap_eq_of_eq
    {U₁ U₂ : Opens (WithLp 2 (ℝ × ℝ))} {LU : ℝ≥0}
    {Γ : Set (WithLp 2 (ℝ × ℝ))} [IsFiniteMeasure (boundaryPatchMeasure Γ)]
    (hU₁ : (SetLike.coe U₁).IsLipschitzDomainWith LU)
    (hU₂ : (SetLike.coe U₂).IsLipschitzDomainWith LU)
    (hb₁ : IsBounded (SetLike.coe U₁)) (hb₂ : IsBounded (SetLike.coe U₂))
    (hc₁ : IsPreconnected (SetLike.coe U₁)) (hc₂ : IsPreconnected (SetLike.coe U₂))
    (hp₁ : IsOpenBoundaryPatch (SetLike.coe U₁) Γ)
    (hp₂ : IsOpenBoundaryPatch (SetLike.coe U₂) Γ)
    (hσ₁ : IsEllipticConductivityOn (SetLike.coe U₁) twoCellSlabSigma 1 2)
    (hσ₂ : IsEllipticConductivityOn (SetLike.coe U₂) twoCellSlabSigma 1 2)
    (hEq : U₁ = U₂) (f : l2MeanZeroSubmodule Γ) :
    (∫ x in SetLike.coe (twoCellSlabPartition (Fin.last 1)),
      ‖W1p.gradient (potentialMap hU₁ hb₁ hc₁ hp₁ hσ₁ f).1 x‖ ^ 2) =
    (∫ x in SetLike.coe (twoCellSlabPartition (Fin.last 1)),
      ‖W1p.gradient (potentialMap hU₂ hb₂ hc₂ hp₂ hσ₂ f).1 x‖ ^ 2) := by
  subst hEq; rfl

private lemma exists_localizedPotentials_twoCellSlab_aux {L : ℝ≥0}
    (hΩ : (SetLike.coe unitSquareOpens).IsLipschitzDomainWith L)
    {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    let P := twoCellSlabPartition; let σ := twoCellSlabSigma
    ∃ (_ : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch))
      (hσ : IsEllipticConductivityOn (SetLike.coe unitSquareOpens) σ 1 2)
      (hb : IsBounded (SetLike.coe unitSquareOpens))
      (hconn : IsPreconnected (SetLike.coe unitSquareOpens))
      (hpatch : IsOpenBoundaryPatch (SetLike.coe unitSquareOpens) unitSquareBottomPatch),
      (∃ f : ℕ → l2MeanZeroSubmodule unitSquareBottomPatch,
        Tendsto (fun i ↦
          K * (∫ x in SetLike.coe (cumulExterior unitSquareOpens P),
                ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2) -
          ε * (∫ x in SetLike.coe (P (Fin.last 1)),
                ‖W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch
                  (cumulExterior unitSquareOpens P) (cumulExterior_le unitSquareOpens P)
                  (hσ.mono (sdiff_subset : SetLike.coe unitSquareOpens \
                    SetLike.coe (cumulExterior unitSquareOpens P) ⊆
                    SetLike.coe unitSquareOpens)) (f i)).1 x‖ ^ 2)) atTop atBot) ∧
      (∃ f : ℕ → l2MeanZeroSubmodule unitSquareBottomPatch,
        Tendsto (fun i ↦
          K * (∫ x in SetLike.coe unitSquareOpens \ SetLike.coe (cumulInterior P (Fin.last 1)),
                ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2) -
          ε * (∫ x in SetLike.coe (P (Fin.last 1)),
                ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2))
          atTop atBot) := by
  have hsq := isBoundedLipschitzPolyhedron_unitSquareOpens
  let hb := hsq.isBounded; let hconn := hsq.isConnected.isPreconnected
  let hpatch := isOpenBoundaryPatch_unitSquareBottomPatch.1
  have hfin : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch) :=
    hpatch.isFiniteMeasure hΩ hb
  have : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch) := hfin
  have hhyp := twoCellSlab_hypotheses hΩ
  let hσ := hhyp.2.2.2.2.2.2.2.2.2.1; have hU1_eq := hhyp.2.2.2.2.2.1
  have hU_lip :
      (SetLike.coe (cumulInterior twoCellSlabPartition (Fin.last 1))).IsLipschitzDomainWith L := by
    rw [hU1_eq]; exact hΩ
  have hΓU_disj : Disjoint unitSquareBottomPatch
      (closure (SetLike.coe unitSquareOpens \
        SetLike.coe (cumulInterior twoCellSlabPartition (Fin.last 1)))) := by
    rw [hU1_eq, Set.sdiff_self, closure_empty]; exact disjoint_empty _
  have hcond_ex := exists_seq_tendsto_atBot_conductor hΩ hb hconn hpatch twoCellSlabPartition
    hhyp.1.choose_spec hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2.1 hhyp.2.2.2.2.1
    hhyp.2.2.2.2.2.2.1 hpatch hhyp.2.2.2.2.2.2.2.1 hhyp.2.2.2.2.2.2.2.2.1
    hσ hhyp.2.2.2.2.2.2.2.2.2.2 hK hε
  have hins_ex := exists_seq_tendsto_atBot_insulator hΩ hb hconn hpatch twoCellSlabPartition
    hhyp.1.choose_spec hhyp.2.1 hhyp.2.2.1 hhyp.2.2.2.1 hhyp.2.2.2.2.1
    hhyp.2.2.2.2.2.2.1 hU_lip hΓU_disj hpatch hhyp.2.2.2.2.2.2.2.1
    hhyp.2.2.2.2.2.2.2.2.1 hσ hhyp.2.2.2.2.2.2.2.2.2.2 hK hε
  obtain ⟨f_ins, hf_ins⟩ := hins_ex
  have hf_ins' := hf_ins.congr fun i ↦ congrArg (fun z : ℝ ↦
    K * (∫ x in SetLike.coe unitSquareOpens \
          SetLike.coe (cumulInterior twoCellSlabPartition (Fin.last 1)),
          ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f_ins i)).1 x‖ ^ 2) - ε * z)
    (integral_gradient_potentialMap_eq_of_eq hU_lip hΩ
      (hb.subset (cumulInterior_le hΩ hhyp.2.2.2.1 (Fin.last 1))) hb
      (hhyp.2.2.2.2.2.2.1 (Fin.last 1)) hconn
      (hpatch.restrict_subdomain (cumulInterior_le hΩ hhyp.2.2.2.1 (Fin.last 1)) hΓU_disj)
      hpatch (hσ.mono (cumulInterior_le hΩ hhyp.2.2.2.1 (Fin.last 1) :
        SetLike.coe (cumulInterior twoCellSlabPartition (Fin.last 1)) ⊆
          SetLike.coe unitSquareOpens)) hσ hU1_eq (f_ins i))
  exact ⟨hfin, hσ, hb, hconn, hpatch, hcond_ex, ⟨f_ins, hf_ins'⟩⟩

/-- **Concrete two-cell slab benchmark on `unitSquareOpens`**: partitioning `(0, 1)^2` into bottom
slab `P_0 = (0, 1) × (0, 1/2)` and top slab `P_1 = (0, 1) × (1/2, 1)` with bottom boundary patch
`Γ = Γ₀ = unitSquareBottomPatch` and piecewise-constant conductivity `σ(x) = 1` on `P_0` and `2`
on `P_1` satisfies all hypotheses of both conducting and insulating localized-potentials
blowup. -/
theorem exists_localizedPotentials_twoCellSlab {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    let P : Fin 2 → Opens (WithLp 2 (ℝ × ℝ)) := fun j ↦
      if j = 0 then ⟨openRect 0 1 0 (1 / 2), isOpen_openRect 0 1 0 (1 / 2)⟩
      else ⟨openRect 0 1 (1 / 2) 1, isOpen_openRect 0 1 (1 / 2) 1⟩
    let σ : WithLp 2 (ℝ × ℝ) → ℝ := fun x ↦ if x.snd < 1 / 2 then 1 else 2
    ∃ (L : ℝ≥0) (hΩ : (SetLike.coe unitSquareOpens).IsLipschitzDomainWith L)
      (_ : IsFiniteMeasure (boundaryPatchMeasure unitSquareBottomPatch))
      (hσ : IsEllipticConductivityOn (SetLike.coe unitSquareOpens) σ 1 2)
      (hb : IsBounded (SetLike.coe unitSquareOpens))
      (hconn : IsPreconnected (SetLike.coe unitSquareOpens))
      (hpatch : IsOpenBoundaryPatch (SetLike.coe unitSquareOpens) unitSquareBottomPatch),
      (∃ f : ℕ → l2MeanZeroSubmodule unitSquareBottomPatch,
        Tendsto (fun i ↦
          K * (∫ x in SetLike.coe (cumulExterior unitSquareOpens P),
                ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2) -
          ε * (∫ x in SetLike.coe (P (Fin.last 1)),
                ‖W1p.gradient (conductorPotentialMap hΩ hb hconn hpatch
                  (cumulExterior unitSquareOpens P) (cumulExterior_le unitSquareOpens P)
                  (hσ.mono (sdiff_subset :
                    SetLike.coe unitSquareOpens \ SetLike.coe (cumulExterior unitSquareOpens P) ⊆
                      SetLike.coe unitSquareOpens)) (f i)).1 x‖ ^ 2)) atTop atBot) ∧
      (∃ f : ℕ → l2MeanZeroSubmodule unitSquareBottomPatch,
        Tendsto (fun i ↦
          K * (∫ x in SetLike.coe unitSquareOpens \
                SetLike.coe (cumulInterior P (Fin.last 1)),
                ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2) -
          ε * (∫ x in SetLike.coe (P (Fin.last 1)),
                ‖W1p.gradient (potentialMap hΩ hb hconn hpatch hσ (f i)).1 x‖ ^ 2))
          atTop atBot) := by
  let L := isBoundedLipschitzPolyhedron_unitSquareOpens.exists_isLipschitzDomainWith.choose
  have hΩ := isBoundedLipschitzPolyhedron_unitSquareOpens.exists_isLipschitzDomainWith.choose_spec
  exact ⟨L, hΩ, exists_localizedPotentials_twoCellSlab_aux hΩ hK hε⟩

end TwoCellSlabBenchmark

end PaperLib.ImpedanceTomography

end
