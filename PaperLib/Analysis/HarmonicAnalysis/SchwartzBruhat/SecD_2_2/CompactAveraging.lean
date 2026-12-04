/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Topology.Algebra.Module.Equiv.Submodule
import TauCeti.RepresentationTheory.Compact.Averaging

/-!
# Compact Group Averaging on Complete Locally Convex Spaces

Haar measure invariance under topological group automorphisms of compact groups, the locally convex
Haar integral `lcsHaarIntegral` of continuous functions on a compact group valued in a complete
Hausdorff locally convex space, and the compact group averaging projection `compactAverageOp`
identifying maximal Hausdorff coinvariants with invariants.

## Main declarations

- `SchwartzBruhat.measurePreserving_haarProb_mulEquiv`,
  `SchwartzBruhat.normalized_haar_eq_haarProb`: automorphism invariance and normalization uniqueness
  of `TauCeti.haarProb` on a compact topological group.
- `SchwartzBruhat.lcsHaarIntegral`, `SchwartzBruhat.toLocalCompletion_lcsHaarIntegral`,
  `SchwartzBruhat.eq_lcsHaarIntegral_iff`, `SchwartzBruhat.lcsHaarIntegral_add`,
  `SchwartzBruhat.lcsHaarIntegral_zero`, `SchwartzBruhat.lcsHaarIntegral_smul`,
  `SchwartzBruhat.lcsHaarIntegral_smul_complex`, `SchwartzBruhat.lcsHaarIntegral_const`,
  `SchwartzBruhat.seminorm_lcsHaarIntegral_le`,
  `SchwartzBruhat.seminorm_lcsHaarIntegral_le_of_forall_le`,
  `SchwartzBruhat.lcsHaarIntegral_comp_mulLeft`, `SchwartzBruhat.lcsHaarIntegral_comp_mulRight`,
  `SchwartzBruhat.lcsHaarIntegral_comp_inv`, `SchwartzBruhat.lcsHaarIntegral_comp_mulEquiv`,
  `SchwartzBruhat.map_lcsHaarIntegral`, `SchwartzBruhat.map_lcsHaarIntegral_complex`,
  `SchwartzBruhat.lcsHaarIntegral_eq_bochner`, `SchwartzBruhat.dual_lcsHaarIntegral`,
  `SchwartzBruhat.dual_complex_lcsHaarIntegral`,
  `SchwartzBruhat.toLocalCompletion_lcsHaarIntegral_eq_normalized`,
  `SchwartzBruhat.dual_complex_lcsHaarIntegral_eq_normalized`: locally convex Haar integration on
  compact groups via projective local Banach completions.
- `SchwartzBruhat.actionInvariants`, `SchwartzBruhat.mem_actionInvariants_iff`,
  `SchwartzBruhat.isClosed_actionInvariants`, `SchwartzBruhat.completeSpace_actionInvariants`,
  `SchwartzBruhat.compactAverageOp`, `SchwartzBruhat.compactAverageOp_apply`,
  `SchwartzBruhat.compactAverageOp_apply_act`, `SchwartzBruhat.act_compactAverageOp_apply`,
  `SchwartzBruhat.compactAverageOp_mem_invariants`,
  `SchwartzBruhat.compactAverageOp_apply_of_mem_invariants`,
  `SchwartzBruhat.isIdempotentElem_compactAverageOp`, `SchwartzBruhat.range_compactAverageOp`,
  `SchwartzBruhat.isClosed_ker_compactAverageOp`, `SchwartzBruhat.compactAverageEquiv`,
  `SchwartzBruhat.compactAverageEquiv_mk`, `SchwartzBruhat.compactAverageEquiv_mkQ`,
  `SchwartzBruhat.compactAverageEquiv_symm_apply`,
  `SchwartzBruhat.completeSpace_quotient_ker_compactAverageOp`,
  `SchwartzBruhat.coinvariantDiffSubmodule`, `SchwartzBruhat.coinvariantDiffSubmodule_def`,
  `SchwartzBruhat.ker_compactAverageOp_eq_topologicalClosure`,
  `SchwartzBruhat.coinvariant_universal_factorization`,
  `SchwartzBruhat.compactAverageOp_intertwine_mulEquiv`,
  `SchwartzBruhat.compactAverageOp_intertwine`: equicontinuous compact group averaging projection,
  topological splitting, completeness of the maximal Hausdorff coinvariant quotient, Hahn–Banach
  closure characterization of the kernel, universal factorization, and automorphism intertwining.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Uniformity

namespace SchwartzBruhat

/-! ### Haar measure automorphism invariance and normalization -/

section HaarAutomorphism

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Every continuous group automorphism of a compact topological group preserves normalized Haar
measure `TauCeti.haarProb K`. -/
theorem measurePreserving_haarProb_mulEquiv (e : K ≃ₜ* K) :
    MeasurePreserving e (TauCeti.haarProb K) (TauCeti.haarProb K) := by
  have he : Measurable e := (map_continuous e).measurable
  refine ⟨he, ?_⟩
  have hHaar : ((TauCeti.haarProb K).map e).IsHaarMeasure :=
    e.isHaarMeasure_map (TauCeti.haarProb K)
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
  rw [Measure.map_apply he .univ, preimage_univ]

/-- Any Haar measure on a compact topological group normalized by its total mass coincides with
`TauCeti.haarProb K`. -/
theorem normalized_haar_eq_haarProb (μ : Measure K) [μ.IsHaarMeasure] :
    (μ univ)⁻¹ • μ = TauCeti.haarProb K := by
  have hsmul : ((μ univ)⁻¹ • μ).IsHaarMeasure :=
    Measure.IsHaarMeasure.smul μ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
      (ENNReal.inv_ne_top.mpr (NeZero.ne _))
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (NeZero.ne _) (measure_ne_top _ _),
    measure_univ]

end HaarAutomorphism

/-! ### Locally convex Haar integral -/

section LCSHaarIntegralHelpers

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

private lemma integrable_toLocalCompletion (p : Seminorm ℝ E) (hp : Continuous p) (f : C(K, E)) :
    Integrable (fun k ↦ p.toLocalCompletion (f k)) (TauCeti.haarProb K) :=
  TauCeti.integrable_continuousMap K
    ⟨fun k ↦ p.toLocalCompletion (f k), (p.continuous_toLocalCompletion hp).comp f.continuous⟩

private lemma localLinkingOfLe_integral_toLocalCompletion {p q : Seminorm ℝ E}
    (hq : Continuous q) (hpq : p ≤ q) (f : C(K, E)) :
    Seminorm.localLinkingOfLe hpq
        (∫ k, q.toLocalCompletion (f k) ∂(TauCeti.haarProb K)) =
      ∫ k, p.toLocalCompletion (f k) ∂(TauCeti.haarProb K) := by
  rw [← (Seminorm.localLinkingOfLe hpq).integral_comp_comm
    (integrable_toLocalCompletion q hq f)]
  congr 1
  ext k
  exact Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq (f k)

end LCSHaarIntegralHelpers

section LCSHaarIntegralSep

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

private lemma eq_of_forall_toLocalCompletion_eq {x y : E}
    (h : ∀ p : Seminorm ℝ E, Continuous p → p.toLocalCompletion x = p.toLocalCompletion y) :
    x = y := by
  by_contra hne
  have hmem : ({x - y}ᶜ : Set E) ∈ 𝓝 (0 : E) :=
    isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.mpr hne).symm
  obtain ⟨p, hp, hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_iff.mp hmem
  have hp0 : p (x - y) = 0 := by
    rw [← Seminorm.norm_toLocalCompletion, map_sub, h p hp, sub_self, norm_zero]
  have hball : x - y ∈ p.ball 0 1 := by
    rw [Seminorm.mem_ball_zero, hp0]
    exact one_pos
  exact hsub hball rfl

end LCSHaarIntegralSep

section LCSHaarIntegralDef

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]

private lemma exists_lcsHaarIntegral (f : C(K, E)) :
    ∃ x : E, ∀ (p : Seminorm ℝ E), Continuous p →
      p.toLocalCompletion x = ∫ k, p.toLocalCompletion (f k) ∂(TauCeti.haarProb K) := by
  let ι := {p : Seminorm ℝ E // Continuous p} × {ε : ℝ // 0 < ε}
  let I : ∀ p : Seminorm ℝ E, p.LocalCompletion :=
    fun p ↦ ∫ k, p.toLocalCompletion (f k) ∂(TauCeti.haarProb K)
  let S : ι → Set E := fun i ↦ {x : E | ‖i.1.1.toLocalCompletion x - I i.1.1‖ < i.2.1}
  have hS_nonempty : ∀ i : ι, (S i).Nonempty := by
    rintro ⟨⟨p, _⟩, ⟨ε, hε⟩⟩
    obtain ⟨x, hx⟩ := p.denseRange_toLocalCompletion.exists_dist_lt (I p) hε
    rw [dist_comm, dist_eq_norm] at hx
    exact ⟨x, hx⟩
  have hS_dir : Directed (· ⊇ ·) S := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨ε₁, hε₁⟩⟩ ⟨⟨p₂, hp₂⟩, ⟨ε₂, hε₂⟩⟩
    have hq : Continuous (p₁ ⊔ p₂) := hp₁.max hp₂
    refine ⟨(⟨p₁ ⊔ p₂, hq⟩, ⟨min ε₁ ε₂, lt_min hε₁ hε₂⟩), ?_, ?_⟩
    · intro x hx
      have hlink : p₁.toLocalCompletion x - I p₁ =
          Seminorm.localLinkingOfLe (le_sup_left : p₁ ≤ p₁ ⊔ p₂)
            ((p₁ ⊔ p₂).toLocalCompletion x - I (p₁ ⊔ p₂)) := by
        rw [map_sub, Seminorm.localLinkingOfLe_apply_toLocalCompletion,
          localLinkingOfLe_integral_toLocalCompletion hq le_sup_left f]
      have hle : ‖p₁.toLocalCompletion x - I p₁‖ ≤
          ‖(p₁ ⊔ p₂).toLocalCompletion x - I (p₁ ⊔ p₂)‖ := by
        rw [hlink]
        exact Seminorm.norm_localLinkingOfLe_apply_le le_sup_left _
      exact (hle.trans_lt hx).trans_le (min_le_left _ _)
    · intro x hx
      have hlink : p₂.toLocalCompletion x - I p₂ =
          Seminorm.localLinkingOfLe (le_sup_right : p₂ ≤ p₁ ⊔ p₂)
            ((p₁ ⊔ p₂).toLocalCompletion x - I (p₁ ⊔ p₂)) := by
        rw [map_sub, Seminorm.localLinkingOfLe_apply_toLocalCompletion,
          localLinkingOfLe_integral_toLocalCompletion hq le_sup_right f]
      have hle : ‖p₂.toLocalCompletion x - I p₂‖ ≤
          ‖(p₁ ⊔ p₂).toLocalCompletion x - I (p₁ ⊔ p₂)‖ := by
        rw [hlink]
        exact Seminorm.norm_localLinkingOfLe_apply_le le_sup_right _
      exact (hle.trans_lt hx).trans_le (min_le_right _ _)
  let ℱ : Filter E := ⨅ i : ι, 𝓟 (S i)
  have hNonempty : Nonempty ι := ⟨(⟨0, continuous_const⟩, ⟨1, one_pos⟩)⟩
  have hBasis : ℱ.HasBasis (fun _ : ι ↦ True) S := hasBasis_iInf_principal hS_dir
  have hNeBot : ℱ.NeBot := hBasis.neBot_iff.mpr fun _ ↦ hS_nonempty _
  have hCauchy : Cauchy ℱ := by
    refine ⟨hNeBot, ?_⟩
    intro U hU
    rw [uniformity_eq_comap_nhds_zero E] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨p, hp, hpV⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_iff.mp hV
    let i : ι := (⟨p, hp⟩, ⟨1 / 2, by norm_num⟩)
    have hSi : S i ∈ ℱ := mem_iInf_of_mem i (mem_principal_self _)
    refine mem_of_superset (prod_mem_prod hSi hSi) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine hVU (hpV ?_)
    rw [Seminorm.mem_ball_zero, ← Seminorm.norm_toLocalCompletion, map_sub]
    have hsub : p.toLocalCompletion y - p.toLocalCompletion x =
        (p.toLocalCompletion y - I p) - (p.toLocalCompletion x - I p) := by abel
    rw [hsub]
    calc ‖(p.toLocalCompletion y - I p) - (p.toLocalCompletion x - I p)‖
      _ ≤ ‖p.toLocalCompletion y - I p‖ + ‖p.toLocalCompletion x - I p‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add hy hx
      _ = 1 := by norm_num
  obtain ⟨x, hx⟩ := CompleteSpace.complete hCauchy
  refine ⟨x, fun p hp ↦ ?_⟩
  have h1 : Tendsto p.toLocalCompletion ℱ (𝓝 (p.toLocalCompletion x)) :=
    ((p.continuous_toLocalCompletion hp).tendsto x).mono_left hx
  have h2 : Tendsto p.toLocalCompletion ℱ (𝓝 (I p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    exact mem_iInf_of_mem (⟨p, hp⟩, ⟨ε, hε⟩) (by
      simp only [mem_principal, S, subset_def, mem_ofPred_eq, dist_eq_norm]
      exact fun y hy ↦ hy)
  exact tendsto_nhds_unique h1 h2

variable (K) in
/-- The locally convex Haar integral of a continuous function `f : C(K, E)` on a compact
topological group `K` valued in a complete locally convex real vector space `E`, characterized
by commuting with every continuous local Banach completion map `p.toLocalCompletion` (and
uniquely determined when `E` is Hausdorff). -/
noncomputable def lcsHaarIntegral (f : C(K, E)) : E :=
  Classical.choose (exists_lcsHaarIntegral f)

/-- Evaluating any continuous local Banach completion map `p.toLocalCompletion` at
`lcsHaarIntegral K f` yields the Bochner integral of `p.toLocalCompletion ∘ f` against normalized
Haar measure `TauCeti.haarProb K`. -/
theorem toLocalCompletion_lcsHaarIntegral (p : Seminorm ℝ E) (hp : Continuous p) (f : C(K, E)) :
    p.toLocalCompletion (lcsHaarIntegral K f) =
      ∫ k, p.toLocalCompletion (f k) ∂(TauCeti.haarProb K) :=
  Classical.choose_spec (exists_lcsHaarIntegral f) p hp

/-- Seminorm triangle inequality for the locally convex Haar integral. -/
theorem seminorm_lcsHaarIntegral_le (p : Seminorm ℝ E) (hp : Continuous p) (f : C(K, E)) :
    p (lcsHaarIntegral K f) ≤ ∫ k, p (f k) ∂(TauCeti.haarProb K) := by
  rw [← Seminorm.norm_toLocalCompletion, toLocalCompletion_lcsHaarIntegral p hp f]
  simpa only [Seminorm.norm_toLocalCompletion] using
    norm_integral_le_integral_norm (fun k ↦ p.toLocalCompletion (f k))

/-- Uniform pointwise seminorm bound for the locally convex Haar integral. -/
theorem seminorm_lcsHaarIntegral_le_of_forall_le {p : Seminorm ℝ E} (hp : Continuous p)
    {f : C(K, E)} {C : ℝ} (hC : ∀ k, p (f k) ≤ C) :
    p (lcsHaarIntegral K f) ≤ C := by
  rw [← Seminorm.norm_toLocalCompletion, toLocalCompletion_lcsHaarIntegral p hp f]
  have hnorm : ∀ k, ‖p.toLocalCompletion (f k)‖ ≤ C := fun k ↦ by
    simpa only [Seminorm.norm_toLocalCompletion] using hC k
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := TauCeti.haarProb K) (Eventually.of_forall hnorm)

end LCSHaarIntegralDef

section LCSHaarIntegral

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E] [CompleteSpace E]

/-- Characterization of `lcsHaarIntegral K f` by its images in all local Banach completions
associated to continuous seminorms on `E`. -/
theorem eq_lcsHaarIntegral_iff (f : C(K, E)) (x : E) :
    x = lcsHaarIntegral K f ↔
      ∀ (p : Seminorm ℝ E), Continuous p →
        p.toLocalCompletion x = ∫ k, p.toLocalCompletion (f k) ∂(TauCeti.haarProb K) := by
  constructor
  · rintro rfl p hp
    exact toLocalCompletion_lcsHaarIntegral p hp f
  · intro hx
    exact eq_of_forall_toLocalCompletion_eq fun p hp ↦
      (hx p hp).trans (toLocalCompletion_lcsHaarIntegral p hp f).symm

/-- Additivity of the locally convex Haar integral. -/
theorem lcsHaarIntegral_add (f g : C(K, E)) :
    lcsHaarIntegral K (f + g) = lcsHaarIntegral K f + lcsHaarIntegral K g := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p hp
  rw [map_add, toLocalCompletion_lcsHaarIntegral p hp f,
    toLocalCompletion_lcsHaarIntegral p hp g,
    ← integral_add (integrable_toLocalCompletion p hp f) (integrable_toLocalCompletion p hp g)]
  congr 1
  ext k
  exact (map_add p.toLocalCompletion (f k) (g k)).symm

/-- The locally convex Haar integral of the zero function is zero. -/
@[simp]
theorem lcsHaarIntegral_zero : lcsHaarIntegral K (0 : C(K, E)) = 0 := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p _
  simp only [map_zero, ContinuousMap.zero_apply, integral_zero]

/-- Real homogeneity of the locally convex Haar integral. -/
theorem lcsHaarIntegral_smul (c : ℝ) (f : C(K, E)) :
    lcsHaarIntegral K (c • f) = c • lcsHaarIntegral K f := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p hp
  rw [map_smul, toLocalCompletion_lcsHaarIntegral p hp f, ← integral_smul]
  congr 1
  ext k
  exact (map_smul p.toLocalCompletion c (f k)).symm

/-- The locally convex Haar integral of a constant function is its constant value. -/
@[simp]
theorem lcsHaarIntegral_const (v : E) :
    lcsHaarIntegral K (ContinuousMap.const K v) = v := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p _
  simp only [ContinuousMap.const_apply, integral_const, probReal_univ, one_smul]

/-- Left-translation invariance of the locally convex Haar integral. -/
@[simp]
theorem lcsHaarIntegral_comp_mulLeft (f : C(K, E)) (g : K) :
    lcsHaarIntegral K (f.comp (ContinuousMap.mulLeft g)) = lcsHaarIntegral K f := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p hp
  rw [toLocalCompletion_lcsHaarIntegral p hp f]
  exact (integral_mul_left_eq_self (fun k ↦ p.toLocalCompletion (f k)) g).symm

/-- Right-translation invariance of the locally convex Haar integral. -/
@[simp]
theorem lcsHaarIntegral_comp_mulRight (f : C(K, E)) (g : K) :
    lcsHaarIntegral K (f.comp (ContinuousMap.mulRight g)) = lcsHaarIntegral K f := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p hp
  rw [toLocalCompletion_lcsHaarIntegral p hp f]
  exact (integral_mul_right_eq_self (fun k ↦ p.toLocalCompletion (f k)) g).symm

/-- Inversion invariance of the locally convex Haar integral. -/
@[simp]
theorem lcsHaarIntegral_comp_inv (f : C(K, E)) :
    lcsHaarIntegral K (f.comp (Homeomorph.inv K : C(K, K))) = lcsHaarIntegral K f := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p hp
  rw [toLocalCompletion_lcsHaarIntegral p hp f]
  exact (integral_inv_eq_self (fun k ↦ p.toLocalCompletion (f k)) (TauCeti.haarProb K)).symm

/-- Continuous group automorphism invariance of the locally convex Haar integral. -/
@[simp]
theorem lcsHaarIntegral_comp_mulEquiv (f : C(K, E)) (e : K ≃ₜ* K) :
    lcsHaarIntegral K (f.comp (e : C(K, K))) = lcsHaarIntegral K f := by
  symm
  rw [eq_lcsHaarIntegral_iff]
  intro p hp
  rw [toLocalCompletion_lcsHaarIntegral p hp f]
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv
      (TauCeti.haarProb K) (TauCeti.haarProb K) :=
    measurePreserving_haarProb_mulEquiv e
  exact (hmp.integral_comp' (fun k ↦ p.toLocalCompletion (f k))).symm

end LCSHaarIntegral

section LCSHaarIntegralMap

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
  [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E]

/-- Any continuous real-linear map from a complete locally convex space to a complete Hausdorff
locally convex space commutes with the locally convex Haar integral. -/
theorem map_lcsHaarIntegral {F : Type*} [AddCommGroup F] [Module ℝ F] [UniformSpace F]
    [IsUniformAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] [T2Space F]
    [CompleteSpace F] (T : E →L[ℝ] F) (f : C(K, E)) :
    T (lcsHaarIntegral K f) = lcsHaarIntegral K ((T : C(E, F)).comp f) := by
  rw [eq_lcsHaarIntegral_iff]
  intro q hq
  let p : Seminorm ℝ E := q.comp T.toLinearMap
  have hp : Continuous p := hq.comp T.continuous
  let L : p.LocalCompletion →L[ℝ] q.LocalCompletion :=
    p.localCompletionLift (q.toLocalCompletion.comp T.toLinearMap) 1 fun x ↦ by
      simp only [LinearMap.comp_apply, Seminorm.norm_toLocalCompletion, one_mul]
      rfl
  calc q.toLocalCompletion (T (lcsHaarIntegral K f))
    _ = L (p.toLocalCompletion (lcsHaarIntegral K f)) := by
        rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
        rfl
    _ = L (∫ k, p.toLocalCompletion (f k) ∂(TauCeti.haarProb K)) := by
        rw [toLocalCompletion_lcsHaarIntegral p hp f]
    _ = ∫ k, L (p.toLocalCompletion (f k)) ∂(TauCeti.haarProb K) :=
        (L.integral_comp_comm (integrable_toLocalCompletion p hp f)).symm
    _ = ∫ k, q.toLocalCompletion (((T : C(E, F)).comp f) k) ∂(TauCeti.haarProb K) := by
        congr 1
        ext k
        rw [Seminorm.localCompletionLift_apply_toLocalCompletion]
        rfl

/-- Any continuous complex-linear map from a complete locally convex space to a complete Hausdorff
locally convex space commutes with the locally convex Haar integral. -/
theorem map_lcsHaarIntegral_complex [Module ℂ E] [IsScalarTower ℝ ℂ E]
    {F : Type*} [AddCommGroup F] [Module ℝ F] [Module ℂ F] [IsScalarTower ℝ ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [T2Space F] [CompleteSpace F] (T : E →L[ℂ] F) (f : C(K, E)) :
    T (lcsHaarIntegral K f) = lcsHaarIntegral K ((T : C(E, F)).comp f) :=
  map_lcsHaarIntegral (T.restrictScalars ℝ) f

/-- Complex homogeneity of the locally convex Haar integral. -/
theorem lcsHaarIntegral_smul_complex [Module ℂ E] [IsScalarTower ℝ ℂ E] [ContinuousConstSMul ℂ E]
    [T2Space E] (c : ℂ) (f : C(K, E)) :
    lcsHaarIntegral K (c • f) = c • lcsHaarIntegral K f := by
  let T : E →L[ℂ] E := c • ContinuousLinearMap.id ℂ E
  have hcomp : ((T : C(E, E)).comp f) = c • f := by
    ext k
    rfl
  rw [← hcomp, ← map_lcsHaarIntegral_complex T f]
  rfl

/-- On a Banach space over `ℝ`, the locally convex Haar integral coincides with the Bochner
integral against `TauCeti.haarProb K`. -/
theorem lcsHaarIntegral_eq_bochner {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] (f : C(K, B)) :
    lcsHaarIntegral K f = ∫ k, f k ∂(TauCeti.haarProb K) := by
  let p : Seminorm ℝ B := normSeminorm ℝ B
  have hp : Continuous p := continuous_norm
  let L : B →L[ℝ] p.LocalCompletion :=
    p.toLocalCompletion.mkContinuous 1 fun x ↦ by
      simp only [Seminorm.norm_toLocalCompletion, one_mul, coe_normSeminorm, p, le_refl]
  have hEq : p.toLocalCompletion (lcsHaarIntegral K f) =
      p.toLocalCompletion (∫ k, f k ∂(TauCeti.haarProb K)) := by
    rw [toLocalCompletion_lcsHaarIntegral p hp f]
    exact (L.integral_comp_comm (TauCeti.integrable_continuousMap K f))
  have hsub : p.toLocalCompletion (lcsHaarIntegral K f - ∫ k, f k ∂(TauCeti.haarProb K)) = 0 := by
    rw [map_sub, hEq, sub_self]
  rw [Seminorm.toLocalCompletion_eq_zero_iff] at hsub
  exact sub_eq_zero.mp (norm_eq_zero.mp hsub)

/-- Every continuous real-linear functional commutes with the locally convex Haar integral. -/
theorem dual_lcsHaarIntegral (φ : StrongDual ℝ E) (f : C(K, E)) :
    φ (lcsHaarIntegral K f) = ∫ k, φ (f k) ∂(TauCeti.haarProb K) := by
  rw [map_lcsHaarIntegral φ f, lcsHaarIntegral_eq_bochner]
  rfl

/-- Every continuous complex-linear functional commutes with the locally convex Haar integral. -/
theorem dual_complex_lcsHaarIntegral [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (φ : StrongDual ℂ E) (f : C(K, E)) :
    φ (lcsHaarIntegral K f) = ∫ k, φ (f k) ∂(TauCeti.haarProb K) := by
  rw [map_lcsHaarIntegral_complex φ f, lcsHaarIntegral_eq_bochner]
  rfl

/-- In every local Banach completion `p.LocalCompletion`, `lcsHaarIntegral K f` equals the
normalized Bochner integral against any Haar measure `μ` on `K`. -/
theorem toLocalCompletion_lcsHaarIntegral_eq_normalized (p : Seminorm ℝ E) (hp : Continuous p)
    (μ : Measure K) [μ.IsHaarMeasure] (f : C(K, E)) :
    p.toLocalCompletion (lcsHaarIntegral K f) =
      ((μ Set.univ).toReal)⁻¹ • ∫ k, p.toLocalCompletion (f k) ∂μ := by
  rw [toLocalCompletion_lcsHaarIntegral p hp f, ← normalized_haar_eq_haarProb μ,
    integral_smul_measure, ENNReal.toReal_inv]

/-- Every continuous complex-linear functional evaluates `lcsHaarIntegral K f` as the normalized
Bochner integral against any Haar measure `μ` on `K`. -/
theorem dual_complex_lcsHaarIntegral_eq_normalized [Module ℂ E] [IsScalarTower ℝ ℂ E]
    (φ : StrongDual ℂ E) (μ : Measure K) [μ.IsHaarMeasure] (f : C(K, E)) :
    φ (lcsHaarIntegral K f) = ((μ Set.univ).toReal)⁻¹ • ∫ k, φ (f k) ∂μ := by
  rw [dual_complex_lcsHaarIntegral φ f, ← normalized_haar_eq_haarProb μ,
    integral_smul_measure, ENNReal.toReal_inv]

end LCSHaarIntegralMap

/-! ### Compact group invariants, coinvariant differences, and averaging projection -/

section ActionSubmodules

variable {K E : Type*} [Monoid K] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]

/-- The `ℂ`-submodule of vectors fixed by a monoid action `ρ : K →* (E →L[ℂ] E)`. -/
def actionInvariants (ρ : K →* (E →L[ℂ] E)) : Submodule ℂ E where
  carrier := {x : E | ∀ k : K, ρ k x = x}
  add_mem' hx hy k := by rw [map_add, hx k, hy k]
  zero_mem' k := map_zero (ρ k)
  smul_mem' c x hx k := by rw [map_smul, hx k]

/-- Membership characterization for `actionInvariants ρ`. -/
theorem mem_actionInvariants_iff (ρ : K →* (E →L[ℂ] E)) {x : E} :
    x ∈ actionInvariants ρ ↔ ∀ k : K, ρ k x = x :=
  Iff.rfl

/-- The submodule of fixed vectors of a continuous linear action on a Hausdorff space is closed. -/
theorem isClosed_actionInvariants [T2Space E] (ρ : K →* (E →L[ℂ] E)) :
    IsClosed (actionInvariants ρ : Set E) := by
  have hEq : (actionInvariants ρ : Set E) = ⋂ k : K, {x : E | ρ k x = x} := by
    ext x
    simp only [SetLike.mem_coe, mem_actionInvariants_iff, mem_iInter, mem_ofPred_eq]
  rw [hEq]
  exact isClosed_iInter fun k ↦ isClosed_eq (ρ k).continuous continuous_id

/-- The `ℂ`-submodule generated by all coboundary differences `x - ρ k x`. -/
def coinvariantDiffSubmodule (ρ : K →* (E →L[ℂ] E)) : Submodule ℂ E :=
  Submodule.span ℂ {v : E | ∃ (x : E) (k : K), v = x - ρ k x}

/-- Definitional characterization of `coinvariantDiffSubmodule ρ`. -/
theorem coinvariantDiffSubmodule_def (ρ : K →* (E →L[ℂ] E)) :
    coinvariantDiffSubmodule ρ = Submodule.span ℂ {v : E | ∃ (x : E) (k : K), v = x - ρ k x} := by
  rfl

end ActionSubmodules

section ActionInvariantsComplete

variable {K E : Type*} [Monoid K] [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [T2Space E] [CompleteSpace E]

/-- The invariant subspace of a continuous linear action on a complete Hausdorff uniform space is
complete. -/
instance completeSpace_actionInvariants (ρ : K →* (E →L[ℂ] E)) :
    CompleteSpace (actionInvariants ρ) :=
  (isClosed_actionInvariants ρ).completeSpace_coe

end ActionInvariantsComplete

section CompactAveragingOp

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
  [T2Space E] [CompleteSpace E]

/-- The compact group averaging operator `P x = ∫_K ρ(k) x dk` for a strongly continuous,
equicontinuous action `ρ : K →* (E →L[ℂ] E)` on a complete Hausdorff locally convex `ℂ`-vector
space `E`. -/
noncomputable def compactAverageOp (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) : E →L[ℂ] E := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let L : E →ₗ[ℂ] E :=
    { toFun := fun x ↦ lcsHaarIntegral K ⟨fun k ↦ ρ k x, hstrong x⟩
      map_add' := fun x y ↦ by
        have hsum : (⟨fun k ↦ ρ k (x + y), hstrong (x + y)⟩ : C(K, E)) =
            ⟨fun k ↦ ρ k x, hstrong x⟩ + ⟨fun k ↦ ρ k y, hstrong y⟩ := by
          ext k
          exact map_add (ρ k) x y
        rw [hsum, lcsHaarIntegral_add]
      map_smul' := fun c x ↦ by
        have hsm : (⟨fun k ↦ ρ k (c • x), hstrong (c • x)⟩ : C(K, E)) =
            c • ⟨fun k ↦ ρ k x, hstrong x⟩ := by
          ext k
          exact map_smul (ρ k) c x
        rw [hsm, lcsHaarIntegral_smul_complex]
        rfl }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  rw [ContinuousAt, map_zero, (PolynormableSpace.hasBasis_zero_ball ℝ E).tendsto_right_iff]
  intro p hp
  have hball_half : p.ball 0 (1 / 2) ∈ 𝓝 (0 : E) := p.ball_mem_nhds hp (by norm_num)
  obtain ⟨V, hV, hVbound⟩ := huc (p.ball 0 (1 / 2)) hball_half
  refine Filter.mem_of_superset hV fun x hx ↦ ?_
  change L x ∈ p.ball 0 1
  rw [Seminorm.mem_ball_zero]
  have hle : p (L x) ≤ 1 / 2 :=
    seminorm_lcsHaarIntegral_le_of_forall_le hp fun k ↦
      (by simpa only [Seminorm.mem_ball_zero] using hVbound k x hx : p (ρ k x) < 1 / 2).le
  linarith

/-- Pointwise formula for `compactAverageOp ρ hstrong huc` via `lcsHaarIntegral`. -/
theorem compactAverageOp_apply [ContinuousSMul ℝ E] (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) (x : E) :
    compactAverageOp ρ hstrong huc x = lcsHaarIntegral K ⟨fun k ↦ ρ k x, hstrong x⟩ := by
  rfl

/-- Right invariance of the compact averaging operator under the group action. -/
@[simp]
theorem compactAverageOp_apply_act (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U)
    (k : K) (x : E) :
    compactAverageOp ρ hstrong huc (ρ k x) = compactAverageOp ρ hstrong huc x := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  rw [compactAverageOp_apply, compactAverageOp_apply]
  have hcomp : (⟨fun h ↦ ρ h (ρ k x), hstrong (ρ k x)⟩ : C(K, E)) =
      (⟨fun h ↦ ρ h x, hstrong x⟩ : C(K, E)).comp (ContinuousMap.mulRight k) := by
    ext h
    change ρ h (ρ k x) = ρ (h * k) x
    rw [map_mul]
    rfl
  rw [hcomp, lcsHaarIntegral_comp_mulRight]

/-- Left invariance of the compact averaging operator under the group action. -/
@[simp]
theorem act_compactAverageOp_apply (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U)
    (k : K) (x : E) :
    ρ k (compactAverageOp ρ hstrong huc x) = compactAverageOp ρ hstrong huc x := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  rw [compactAverageOp_apply, map_lcsHaarIntegral_complex (ρ k)]
  have hcomp : ((ρ k : C(E, E)).comp ⟨fun h ↦ ρ h x, hstrong x⟩) =
      (⟨fun h ↦ ρ h x, hstrong x⟩ : C(K, E)).comp (ContinuousMap.mulLeft k) := by
    ext h
    change ρ k (ρ h x) = ρ (k * h) x
    rw [map_mul]
    rfl
  rw [hcomp, lcsHaarIntegral_comp_mulLeft]

/-- Every value of the compact averaging operator lies in `actionInvariants ρ`. -/
theorem compactAverageOp_mem_invariants (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) (x : E) :
    compactAverageOp ρ hstrong huc x ∈ actionInvariants ρ :=
  fun k ↦ act_compactAverageOp_apply ρ hstrong huc k x

/-- The compact averaging operator fixes every invariant vector. -/
@[simp]
theorem compactAverageOp_apply_of_mem_invariants (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U)
    {x : E} (hx : x ∈ actionInvariants ρ) :
    compactAverageOp ρ hstrong huc x = x := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  rw [compactAverageOp_apply]
  have hconst : (⟨fun k ↦ ρ k x, hstrong x⟩ : C(K, E)) = ContinuousMap.const K x := by
    ext k
    exact hx k
  rw [hconst, lcsHaarIntegral_const]

/-- The compact averaging operator is an idempotent continuous projection. -/
theorem isIdempotentElem_compactAverageOp (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) :
    IsIdempotentElem (compactAverageOp ρ hstrong huc) := by
  ext x
  exact compactAverageOp_apply_of_mem_invariants ρ hstrong huc
    (compactAverageOp_mem_invariants ρ hstrong huc x)

/-- The range of the compact averaging operator equals `actionInvariants ρ`. -/
@[simp]
theorem range_compactAverageOp (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) :
    (compactAverageOp ρ hstrong huc).range = actionInvariants ρ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact compactAverageOp_mem_invariants ρ hstrong huc x
  · intro x hx
    exact ⟨x, compactAverageOp_apply_of_mem_invariants ρ hstrong huc hx⟩

/-- The kernel of the compact averaging operator is closed in `E`. -/
theorem isClosed_ker_compactAverageOp (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) :
    IsClosed ((compactAverageOp ρ hstrong huc).ker : Set E) :=
  isClosed_singleton.preimage (compactAverageOp ρ hstrong huc).continuous

/-- Topological `ℂ`-linear isomorphism between the quotient by the kernel of `compactAverageOp`
and the invariant subspace `actionInvariants ρ`. -/
noncomputable def compactAverageEquiv (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) :
    (E ⧸ (compactAverageOp ρ hstrong huc).ker) ≃L[ℂ] actionInvariants ρ :=
  (Submodule.quotientEquivOfIsTopCompl _ _
      (ContinuousLinearMap.IsIdempotentElem.isTopCompl
        (isIdempotentElem_compactAverageOp ρ hstrong huc)).symm).trans
    (ContinuousLinearEquiv.ofEq _ _ (range_compactAverageOp ρ hstrong huc))

/-- Evaluating `compactAverageEquiv` on a quotient class `Submodule.Quotient.mk x` recovers
`compactAverageOp x`. -/
@[simp]
theorem compactAverageEquiv_mk (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) (x : E) :
    (compactAverageEquiv ρ hstrong huc (Submodule.Quotient.mk x) : E) =
      compactAverageOp ρ hstrong huc x := by
  let P := compactAverageOp ρ hstrong huc
  let y : actionInvariants ρ := ⟨P x, compactAverageOp_mem_invariants ρ hstrong huc x⟩
  have hq : (Submodule.Quotient.mk x : E ⧸ P.ker) = (compactAverageEquiv ρ hstrong huc).symm y := by
    change Submodule.Quotient.mk x = P.ker.mkQ (P x)
    rw [Submodule.mkQ_apply, Submodule.Quotient.eq, LinearMap.mem_ker, map_sub]
    have hPP : P (P x) = P x :=
      compactAverageOp_apply_of_mem_invariants ρ hstrong huc
        (compactAverageOp_mem_invariants ρ hstrong huc x)
    change P x - P (P x) = 0
    rw [hPP, sub_self]
  rw [hq, ContinuousLinearEquiv.apply_symm_apply]

/-- Evaluating `compactAverageEquiv` on a coset `mkQ x` recovers `compactAverageOp x`. -/
theorem compactAverageEquiv_mkQ (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) (x : E) :
    (compactAverageEquiv ρ hstrong huc ((compactAverageOp ρ hstrong huc).ker.mkQ x) : E) =
      compactAverageOp ρ hstrong huc x :=
  compactAverageEquiv_mk ρ hstrong huc x

/-- The inverse of `compactAverageEquiv` sends an invariant vector to its quotient coset. -/
@[simp]
theorem compactAverageEquiv_symm_apply (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U)
    (y : actionInvariants ρ) :
    (compactAverageEquiv ρ hstrong huc).symm y =
      (compactAverageOp ρ hstrong huc).ker.mkQ y.1 := by
  rfl

/-- The quotient `E ⧸ (compactAverageOp ρ hstrong huc).ker` is complete with respect to its
canonical additive topological group uniformity `IsTopologicalAddGroup.rightUniformSpace`. -/
theorem completeSpace_quotient_ker_compactAverageOp (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) :
    @CompleteSpace (E ⧸ (compactAverageOp ρ hstrong huc).ker)
      (IsTopologicalAddGroup.rightUniformSpace _) := by
  let _ : UniformSpace (E ⧸ (compactAverageOp ρ hstrong huc).ker) :=
    IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (E ⧸ (compactAverageOp ρ hstrong huc).ker) :=
    isUniformAddGroup_of_addCommGroup
  have _ : IsUniformAddGroup (actionInvariants ρ) :=
    IsUniformAddGroup.comap (actionInvariants ρ).subtype.toAddMonoidHom
  let e := compactAverageEquiv ρ hstrong huc
  let ue : (E ⧸ (compactAverageOp ρ hstrong huc).ker) ≃ᵤ actionInvariants ρ :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun :=
        uniformContinuous_of_continuousAt_zero e.toLinearMap.toAddMonoidHom
          e.continuous.continuousAt
      uniformContinuous_invFun :=
        uniformContinuous_of_continuousAt_zero e.symm.toLinearMap.toAddMonoidHom
          e.symm.continuous.continuousAt }
  exact ue.completeSpace_iff.mpr (completeSpace_actionInvariants ρ)

/-- The kernel of `compactAverageOp` coincides with the topological closure of the submodule
generated by the coboundary differences `x - ρ k x`. -/
theorem ker_compactAverageOp_eq_topologicalClosure (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U) :
    (compactAverageOp ρ hstrong huc).ker = (coinvariantDiffSubmodule ρ).topologicalClosure := by
  let P := compactAverageOp ρ hstrong huc
  have hle_ker : (coinvariantDiffSubmodule ρ).topologicalClosure ≤ P.ker := by
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_ker_compactAverageOp ρ hstrong huc)
    rw [coinvariantDiffSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, k, rfl⟩
    change P (x - ρ k x) = 0
    rw [map_sub, compactAverageOp_apply_act, sub_self]
  refine le_antisymm ?_ hle_ker
  intro x hx
  by_contra hxD
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  let D : Submodule ℂ E := (coinvariantDiffSubmodule ρ).topologicalClosure
  have hD_conv : Convex ℝ (D : Set E) := (D.restrictScalars ℝ).convex
  have hD_closed : IsClosed (D : Set E) := Submodule.isClosed_topologicalClosure _
  obtain ⟨φ, u, hφD, huφ⟩ := geometric_hahn_banach_closed_point hD_conv hD_closed hxD
  have hu_pos : 0 < u := by
    have h0 := hφD 0 D.zero_mem
    rwa [map_zero] at h0
  have hφ_zero : ∀ a ∈ D, φ a = 0 := by
    intro a ha
    by_contra ha0
    have hsm : (u / φ a) • a ∈ D := by
      have : (u / φ a) • a = (algebraMap ℝ ℂ (u / φ a)) • a :=
        (algebraMap_smul ℂ (u / φ a) a).symm
      rw [this]
      exact D.smul_mem _ ha
    have hlt := hφD ((u / φ a) • a) hsm
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ ha0] at hlt
    exact lt_irrefl u hlt
  have hφ_inv : ∀ k : K, φ (ρ k x) = φ x := by
    intro k
    have hdiff : x - ρ k x ∈ D :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, k, rfl⟩)
    have h0 := hφ_zero (x - ρ k x) hdiff
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have hφPx : φ (P x) = φ x := by
    rw [compactAverageOp_apply, dual_lcsHaarIntegral φ ⟨fun k ↦ ρ k x, hstrong x⟩]
    simp only [ContinuousMap.coe_mk, hφ_inv, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hPx0 : P x = 0 := hx
  rw [hPx0, map_zero] at hφPx
  linarith

/-- Universal property of the maximal Hausdorff coinvariant quotient: every continuous
`ℂ`-linear `K`-invariant map `f : E →L[ℂ] F` into a Hausdorff topological `ℂ`-module `F` factors
uniquely through `E ⧸ (compactAverageOp ρ hstrong huc).ker`. -/
theorem coinvariant_universal_factorization (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U)
    {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [T2Space F]
    (f : E →L[ℂ] F) (hf : ∀ (k : K) (x : E), f (ρ k x) = f x) :
    ∃! g : (E ⧸ (compactAverageOp ρ hstrong huc).ker) →L[ℂ] F,
      g.comp (compactAverageOp ρ hstrong huc).ker.mkQL = f := by
  have hker : (compactAverageOp ρ hstrong huc).ker ≤ f.ker := by
    rw [ker_compactAverageOp_eq_topologicalClosure]
    refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_singleton.preimage f.continuous)
    rw [coinvariantDiffSubmodule_def, Submodule.span_le]
    rintro _ ⟨x, k, rfl⟩
    change f (x - ρ k x) = 0
    rw [map_sub, hf k x, sub_self]
  refine ⟨(compactAverageOp ρ hstrong huc).ker.liftQL f hker, ?_, ?_⟩
  · ext x
    rfl
  · intro g hg
    ext y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h1 := DFunLike.congr_fun hg x
    simpa only [ContinuousLinearMap.comp_apply, Submodule.coe_mkQL, Submodule.mkQ_apply,
      Submodule.liftQL_apply, Submodule.liftQ_apply, ContinuousLinearMap.coe_coe] using h1

/-- Naturality of the compact averaging operator under a continuous `ℂ`-linear map intertwining
two equicontinuous compact group actions up to a continuous group automorphism `α : K ≃ₜ* K`. -/
theorem compactAverageOp_intertwine_mulEquiv
    (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U)
    {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    [T2Space F] [CompleteSpace F]
    (σ : K →* (F →L[ℂ] F))
    (hstrong' : ∀ y : F, Continuous (fun k ↦ σ k y))
    (huc' : ∀ U ∈ 𝓝 (0 : F), ∃ V ∈ 𝓝 (0 : F), ∀ k : K, ∀ y ∈ V, σ k y ∈ U)
    (α : K ≃ₜ* K) (T : E →L[ℂ] F) (hT : ∀ (k : K) (x : E), T (ρ k x) = σ (α k) (T x)) :
    T.comp (compactAverageOp ρ hstrong huc) = (compactAverageOp σ hstrong' huc').comp T := by
  have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul ℂ
  have _ : ContinuousSMul ℝ F := IsScalarTower.continuousSMul ℂ
  ext x
  simp only [ContinuousLinearMap.comp_apply, compactAverageOp_apply]
  rw [map_lcsHaarIntegral_complex T]
  have hcomp : ((T : C(E, F)).comp ⟨fun k ↦ ρ k x, hstrong x⟩) =
      (⟨fun k ↦ σ k (T x), hstrong' (T x)⟩ : C(K, F)).comp (α : C(K, K)) := by
    ext k
    exact hT k x
  rw [hcomp, lcsHaarIntegral_comp_mulEquiv]

/-- Naturality of the compact averaging operator under a `K`-equivariant continuous `ℂ`-linear
map. -/
theorem compactAverageOp_intertwine
    (ρ : K →* (E →L[ℂ] E))
    (hstrong : ∀ x : E, Continuous (fun k ↦ ρ k x))
    (huc : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ k : K, ∀ x ∈ V, ρ k x ∈ U)
    {F : Type*} [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℂ F] [LocallyConvexSpace ℝ F]
    [T2Space F] [CompleteSpace F]
    (σ : K →* (F →L[ℂ] F))
    (hstrong' : ∀ y : F, Continuous (fun k ↦ σ k y))
    (huc' : ∀ U ∈ 𝓝 (0 : F), ∃ V ∈ 𝓝 (0 : F), ∀ k : K, ∀ y ∈ V, σ k y ∈ U)
    (T : E →L[ℂ] F) (hT : ∀ (k : K) (x : E), T (ρ k x) = σ k (T x)) :
    T.comp (compactAverageOp ρ hstrong huc) = (compactAverageOp σ hstrong' huc').comp T :=
  compactAverageOp_intertwine_mulEquiv ρ hstrong huc σ hstrong' huc' (ContinuousMulEquiv.refl K)
    T hT

end CompactAveragingOp

end SchwartzBruhat
