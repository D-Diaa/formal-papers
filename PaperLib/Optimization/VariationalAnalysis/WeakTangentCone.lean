/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.BanachClarke
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import PaperLib.Optimization.VariationalAnalysis.WeakStarCone
public import Mathlib.Analysis.Normed.Module.DoubleDual

import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak Sequential Tangent Cones, Dual Polar Cones, and Reflexive Polarity

This module develops set-algebraic lemmas for dual polar cones, weak sequential Bouligand
(contingent) tangent cones, bipolar characterizations for weak-* closures of conic hulls and
adjoint-range sums, the Mordukhovich–Nghia polarity theorem between Fréchet normal cones and weak
tangent cones in reflexive Banach spaces (alongside finite-dimensional coincidence and Abadie
polarity), curve criteria for `posTangentConeAt`, and infinite-dimensional sharpness witnesses:

1. **Dual polar cone set algebra and bipolarity**: `dualPolarCone_empty`, `dualPolarCone_univ`,
   `dualPolarCone_union`, and weak-* bipolar characterizations for general cones,
   `indexedConicHull`, and sums `C + Set.range (adjointCLM A)` via weak-* Hahn–Banach separation.
2. **Weak sequential Bouligand tangent cone (`weakTangentConeAt`)**: sequential definition via weak
   convergence of difference quotients `(t n)⁻¹ • (u n - xBar)` with `u n ∈ S`, `u n → xBar`,
   and `0 < t n → 0`; eventual-membership equivalence; inclusion of `posTangentConeAt`; positive
   homogeneity, monotonicity, neighborhood localization, translation and closure invariance; and
   coincidence with `posTangentConeAt` in finite dimensions via `toWeakSpaceHomeomorph`.
3. **Polarity theorems**: general-space inclusions `frechetNormalCone S xBar ⊆ dualPolarCone
   (weakTangentConeAt S xBar)` (valid on arbitrary real seminormed spaces without completeness),
   reflexive equality `frechetNormalCone S xBar = dualPolarCone (weakTangentConeAt S xBar)`,
   finite-dimensional equality against `posTangentConeAt S xBar`, and Abadie polarity corollaries.
4. **Curve criterion and sharpness**: `mem_posTangentConeAt_of_exists_curve` and a 1D dyadic
   counterexample showing that `posTangentConeAt` strictly generalizes right-hand curve tangents
   even without continuity assumptions on the remainder.
5. **Infinite-dimensional separation and polarity sharpness**: on `ℓ²(ℕ, ℝ)`, an explicit closed
   set at `0` where `lp.single 2 0 1 ∈ weakTangentConeAt S 0 \ posTangentConeAt S 0` and
   `frechetNormalCone S 0 ≠ dualPolarCone (posTangentConeAt S 0)`, together with a non-membership
   sharpness witness `xBar ∉ S`.

## Main declarations

- `VariationalAnalysis.dualPolarCone_empty`, `VariationalAnalysis.dualPolarCone_univ`,
  `VariationalAnalysis.dualPolarCone_union`.
- `VariationalAnalysis.weakStarClosure_indexedConicHull_eq_dualPolarCone`,
  `VariationalAnalysis.indexedConicHull_eq_dualPolarCone_of_finite`,
  `VariationalAnalysis.bipolar_eq_self_of_isClosed_convex_cone`,
  `VariationalAnalysis.weakStarClosure_add_range_adjointCLM_eq_dualPolarCone`,
  `VariationalAnalysis.weakStarClosure_eq_dualPolarCone`,
  `VariationalAnalysis.weakStarClosure_indexedConicHull_add_range_adjointCLM_eq_dualPolarCone`,
  `VariationalAnalysis.weakStarClosure_comp_add_finsuppCombo_eq_dualPolarCone`.
- `VariationalAnalysis.weakTangentConeAt`, `VariationalAnalysis.weakTangentConeAt_def`,
  `VariationalAnalysis.mem_weakTangentConeAt_iff`,
  `VariationalAnalysis.mem_weakTangentConeAt_iff_eventually`,
  `VariationalAnalysis.posTangentConeAt_subset_weakTangentConeAt`,
  `VariationalAnalysis.zero_mem_weakTangentConeAt_iff`,
  `VariationalAnalysis.smul_mem_weakTangentConeAt`,
  `VariationalAnalysis.weakTangentConeAt_eq_of_eventuallyEq_nhds`,
  `VariationalAnalysis.weakTangentConeAt_closure`,
  `VariationalAnalysis.toWeakSpaceHomeomorph`,
  `VariationalAnalysis.weakTangentConeAt_eq_posTangentConeAt_of_finiteDimensional`.
- `VariationalAnalysis.frechetNormalCone_subset_dualPolarCone_posTangentConeAt`,
  `VariationalAnalysis.frechetNormalCone_subset_dualPolarCone_weakTangentConeAt`,
  `VariationalAnalysis.frechetNormalCone_eq_dualPolarCone_weakTangentConeAt_of_reflexive`,
  `VariationalAnalysis.frechetNormalCone_eq_dualPolarCone_posTangentConeAt_of_finiteDimensional`,
  `VariationalAnalysis.frechetNormalCone_subset_dualPolarCone_of_subset_posTangentConeAt`,
  `VariationalAnalysis.frechetNormalCone_eq_dualPolarCone_of_reflexive_of_weakTangentConeAt_subset`.
- `VariationalAnalysis.mem_posTangentConeAt_of_exists_curve`,
  `VariationalAnalysis.one_mem_posTangentConeAt_dyadic_not_exists_curve`,
  `VariationalAnalysis.exists_mem_posTangentConeAt_not_exists_curve`.
- `VariationalAnalysis.single_zero_mem_weakTangentConeAt_l2_notMem_posTangentConeAt`,
  `VariationalAnalysis.exists_mem_weakTangentConeAt_notMem_posTangentConeAt_l2`,
  `VariationalAnalysis.exists_frechetNormalCone_ne_dualPolarCone_posTangentConeAt_l2`,
  `VariationalAnalysis.exists_notMem_frechetNormalCone_ne_dualPolarCone_weakTangentConeAt`.

## References

* B. S. Mordukhovich, *Variational Analysis and Generalized Differentiation I*, Springer, 2006,
  Section 1.1 (Theorem 1.10 and Corollary 1.11).
-/

@[expose] public section

open Filter Set PaperLib.VariationalAnalysis
open scoped Topology Pointwise InnerProductSpace ENNReal

namespace VariationalAnalysis

/-! ### Dual polar cone set algebra and weak-* bipolarity -/

section DualPolarCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual polar cone of the empty set is all of `StrongDual ℝ E`. -/
@[simp]
theorem dualPolarCone_empty : dualPolarCone (∅ : Set E) = Set.univ := by
  ext ξ; simp [mem_dualPolarCone_iff]

/-- The dual polar cone of the whole space `Set.univ` is `{0}`. -/
@[simp]
theorem dualPolarCone_univ : dualPolarCone (Set.univ : Set E) = {0} := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_) (singleton_subset_iff.2 (zero_mem_dualPolarCone _))
  rw [mem_singleton_iff]
  ext v
  have h1 : ξ v ≤ 0 := hξ v (mem_univ v)
  have h2 : ξ (-v) ≤ 0 := hξ (-v) (mem_univ (-v))
  rw [map_neg] at h2
  change ξ v = 0
  linarith

/-- The dual polar cone of a union is the intersection of the dual polar cones. -/
theorem dualPolarCone_union (S₁ S₂ : Set E) :
    dualPolarCone (S₁ ∪ S₂) = dualPolarCone S₁ ∩ dualPolarCone S₂ := by
  ext ξ
  simp only [mem_dualPolarCone_iff, mem_union, mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩,
    fun ⟨h₁, h₂⟩ v hv ↦ hv.elim (h₁ v) (h₂ v)⟩

end DualPolarCone

section Bipolar

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak-* closure of `indexedConicHull v I` equals the dual polar cone of
`{d : E | ∀ t ∈ I, v t d ≤ 0}`. -/
theorem weakStarClosure_indexedConicHull_eq_dualPolarCone {T : Type*}
    (v : T → StrongDual ℝ E) (I : Set T) :
    weakStarClosure (indexedConicHull v I) = dualPolarCone {d : E | ∀ t ∈ I, v t d ≤ 0} := by
  ext ξ
  rw [mem_weakStarClosure_indexedConicHull_iff, mem_dualPolarCone_iff]
  simp only [mem_ofPred_eq]

/-- For a finite index set `I`, `indexedConicHull v I` equals the dual polar cone of
`{d : E | ∀ t ∈ I, v t d ≤ 0}`. -/
theorem indexedConicHull_eq_dualPolarCone_of_finite {T : Type*}
    (v : T → StrongDual ℝ E) {I : Set T} (hI : I.Finite) :
    indexedConicHull v I = dualPolarCone {d : E | ∀ t ∈ I, v t d ≤ 0} := by
  rw [← weakStarClosure_indexedConicHull_eq_of_finite hI,
    weakStarClosure_indexedConicHull_eq_dualPolarCone]

/-- Primal bipolar theorem: any closed convex cone `S ⊆ E` containing `0` equals the prepolar of
its dual polar cone `{d : E | ∀ ξ ∈ dualPolarCone S, ξ d ≤ 0}`. -/
theorem bipolar_eq_self_of_isClosed_convex_cone {S : Set E} (hS₀ : (0 : E) ∈ S)
    (hS_conv : Convex ℝ S) (hS_closed : IsClosed S)
    (hS_cone : ∀ c : ℝ, 0 ≤ c → ∀ d ∈ S, c • d ∈ S) :
    {d : E | ∀ ξ ∈ dualPolarCone S, ξ d ≤ 0} = S := by
  refine Subset.antisymm ?_ fun d hd _ hξ ↦ hξ d hd
  intro d hd
  by_contra hnot
  have _ : LocallyConvexSpace ℝ E := NormedSpace.toLocallyConvexSpace' ℝ
  obtain ⟨ξ, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hS_conv hS_closed hnot
  have hu : 0 < u := by simpa using hlt 0 hS₀
  have hξ_mem : ξ ∈ dualPolarCone S := by
    intro v hv
    by_contra hpos
    push Not at hpos
    have hstrict := hlt ((u / ξ v) • v) (hS_cone (u / ξ v) (div_nonneg hu.le hpos.le) v hv)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
    exact lt_irrefl u hstrict
  linarith [hd ξ hξ_mem]

/-- **Conic adjoint-range bipolar theorem**: for `A : E →L[ℝ] F` and a convex cone
`C ⊆ StrongDual ℝ E` containing `0`, the weak-* closure of `C + Set.range (adjointCLM A)` equals
`dualPolarCone {d : E | A d = 0 ∧ ∀ ξ ∈ C, ξ d ≤ 0}`. -/
theorem weakStarClosure_add_range_adjointCLM_eq_dualPolarCone
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) {C : Set (StrongDual ℝ E)}
    (hC₀ : (0 : StrongDual ℝ E) ∈ C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ ξ ∈ C, c • ξ ∈ C) :
    weakStarClosure (C + Set.range (adjointCLM A)) =
      dualPolarCone {d : E | A d = 0 ∧ ∀ ξ ∈ C, ξ d ≤ 0} := by
  let S : Set E := {d : E | A d = 0 ∧ ∀ ξ ∈ C, ξ d ≤ 0}
  refine Subset.antisymm ?_ fun η hη ↦ ?_
  · have hsub : C + Set.range (adjointCLM A) ⊆ dualPolarCone S := by
      rintro _ ⟨ξ, hξ, _, ⟨yStar, rfl⟩, rfl⟩ d ⟨hdA, hdC⟩
      change ξ d + adjointCLM A yStar d ≤ 0
      rw [adjointCLM_apply_apply, hdA, map_zero, add_zero]
      exact hdC ξ hξ
    exact (weakStarClosure_mono hsub).trans_eq (weakStarClosure_dualPolarCone S)
  · by_contra hnot
    have hrange_conv : Convex ℝ (Set.range (adjointCLM A)) :=
      fun _ ⟨y₁, hy₁⟩ _ ⟨y₂, hy₂⟩ a b _ _ _ ↦
        ⟨a • y₁ + b • y₂, by rw [map_add, map_smul, map_smul, hy₁, hy₂]⟩
    obtain ⟨d, u, hlt, hgt⟩ :=
      exists_weakStar_sep_of_notMem_weakStarClosure (hC_conv.add hrange_conv) hnot
    have hzero_mem : (0 : StrongDual ℝ E) ∈ C + Set.range (adjointCLM A) :=
      ⟨0, hC₀, 0, ⟨0, map_zero _⟩, add_zero 0⟩
    have hu : 0 < u := by simpa using hlt 0 (subset_weakStarClosure hzero_mem)
    have hdA : A d = 0 := by
      have hdual : ∀ yStar : StrongDual ℝ F, yStar (A d) ≤ 0 := fun yStar ↦ by
        by_contra hpos
        push Not at hpos
        have hmem : (0 : StrongDual ℝ E) + adjointCLM A ((u / yStar (A d)) • yStar) ∈
            C + Set.range (adjointCLM A) :=
          add_mem_add hC₀ ⟨(u / yStar (A d)) • yStar, rfl⟩
        have hstrict := hlt _ (subset_weakStarClosure hmem)
        change ((0 : StrongDual ℝ E) + adjointCLM A ((u / yStar (A d)) • yStar)) d < u at hstrict
        rw [add_apply, zero_apply, zero_add, adjointCLM_apply_apply,
          smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
        exact lt_irrefl u hstrict
      obtain ⟨yStar, -, hyStar⟩ := exists_dual_vector'' ℝ (A d)
      have hnorm0 : ‖A d‖ ≤ 0 := by simpa [hyStar] using hdual yStar
      exact norm_le_zero_iff.mp hnorm0
    have hdC : ∀ ξ ∈ C, ξ d ≤ 0 := fun ξ hξ ↦ by
      by_contra hpos
      push Not at hpos
      have hmem : (u / ξ d) • ξ + adjointCLM A 0 ∈ C + Set.range (adjointCLM A) :=
        add_mem_add (hC_cone (u / ξ d) (div_nonneg hu.le hpos.le) ξ hξ) ⟨0, rfl⟩
      have hstrict := hlt _ (subset_weakStarClosure hmem)
      change ((u / ξ d) • ξ + adjointCLM A 0) d < u at hstrict
      rw [add_apply, adjointCLM_apply_apply, zero_apply, add_zero,
        smul_apply, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hstrict
      exact lt_irrefl u hstrict
    have hηd : η d ≤ 0 := hη d ⟨hdA, hdC⟩
    linarith

/-- Dual bipolar theorem for convex cones in `StrongDual ℝ E`: if `C` is a convex cone
containing `0`, then `weakStarClosure C = dualPolarCone {d : E | ∀ ξ ∈ C, ξ d ≤ 0}`. -/
theorem weakStarClosure_eq_dualPolarCone {C : Set (StrongDual ℝ E)}
    (hC₀ : (0 : StrongDual ℝ E) ∈ C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ c : ℝ, 0 ≤ c → ∀ ξ ∈ C, c • ξ ∈ C) :
    weakStarClosure C = dualPolarCone {d : E | ∀ ξ ∈ C, ξ d ≤ 0} := by
  have hrange : Set.range (adjointCLM (0 : E →L[ℝ] ℝ)) = {(0 : StrongDual ℝ E)} := by
    ext ξ; simp
  have hadd : C + Set.range (adjointCLM (0 : E →L[ℝ] ℝ)) = C := by
    rw [hrange]; ext ξ; simp
  have hset : {d : E | (0 : E →L[ℝ] ℝ) d = 0 ∧ ∀ ξ ∈ C, ξ d ≤ 0} =
      {d : E | ∀ ξ ∈ C, ξ d ≤ 0} := by
    ext d; simp
  have hgoal := weakStarClosure_add_range_adjointCLM_eq_dualPolarCone
    (0 : E →L[ℝ] ℝ) hC₀ hC_conv hC_cone
  rwa [hadd, hset] at hgoal

/-- Bipolar representation for `indexedConicHull v I + Set.range (adjointCLM A)`: its weak-*
closure equals `dualPolarCone {d : E | A d = 0 ∧ ∀ t ∈ I, v t d ≤ 0}`. -/
theorem weakStarClosure_indexedConicHull_add_range_adjointCLM_eq_dualPolarCone
    {T F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (v : T → StrongDual ℝ E) (I : Set T) :
    weakStarClosure (indexedConicHull v I + Set.range (adjointCLM A)) =
      dualPolarCone {d : E | A d = 0 ∧ ∀ t ∈ I, v t d ≤ 0} := by
  rw [weakStarClosure_add_range_adjointCLM_eq_dualPolarCone A
    (zero_mem_indexedConicHull v I) (convex_indexedConicHull v I)
    (fun _ hc _ hw ↦ smul_mem_indexedConicHull hc hw)]
  congr 1
  ext d
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro _
  refine ⟨fun h t ht ↦ h (v t) (mem_indexedConicHull_of_mem ht), fun h ξ hξ ↦ ?_⟩
  rcases mem_indexedConicHull_iff.mp hξ with ⟨μ, hμ, hsupp, rfl⟩
  rw [apply_finsuppCombo]
  exact Finsupp.sum_nonpos fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (hμ t) (h t (hsupp ht))

/-- Explicit multiplier-adjoint bipolar characterization: the weak-* closure of
`{y*.comp A + finsuppCombo v μ | y* : StrongDual ℝ F, μ ≥ 0, μ.support ⊆ I}` equals
`dualPolarCone {d : E | A d = 0 ∧ ∀ t ∈ I, v t d ≤ 0}`. -/
theorem weakStarClosure_comp_add_finsuppCombo_eq_dualPolarCone
    {T F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (v : T → StrongDual ℝ E) (I : Set T) :
    weakStarClosure {ξ : StrongDual ℝ E | ∃ (yStar : StrongDual ℝ F) (μ : T →₀ ℝ),
        (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≠ 0 → t ∈ I) ∧ ξ = yStar.comp A + finsuppCombo v μ} =
      dualPolarCone {d : E | A d = 0 ∧ ∀ t ∈ I, v t d ≤ 0} := by
  have heq : {ξ : StrongDual ℝ E | ∃ (yStar : StrongDual ℝ F) (μ : T →₀ ℝ),
      (∀ t, 0 ≤ μ t) ∧ (∀ t, μ t ≠ 0 → t ∈ I) ∧ ξ = yStar.comp A + finsuppCombo v μ} =
      indexedConicHull v I + Set.range (adjointCLM A) := by
    ext ξ
    rw [mem_ofPred_eq, Set.mem_add]
    constructor
    · rintro ⟨yStar, μ, hμ, hsupp, rfl⟩
      refine ⟨finsuppCombo v μ, ⟨μ, hμ, fun t ht ↦ hsupp t (Finsupp.mem_support_iff.mp ht), rfl⟩,
        adjointCLM A yStar, ⟨yStar, rfl⟩, ?_⟩
      rw [adjointCLM_apply, add_comm]
    · rintro ⟨_, ⟨μ, hμ, hsupp, rfl⟩, _, ⟨yStar, rfl⟩, rfl⟩
      refine ⟨yStar, μ, hμ, fun t ht ↦ hsupp (Finsupp.mem_support_iff.mpr ht), ?_⟩
      rw [adjointCLM_apply, add_comm]
  rw [heq]
  exact weakStarClosure_indexedConicHull_add_range_adjointCLM_eq_dualPolarCone A v I

end Bipolar

/-! ### Weak sequential Bouligand tangent cone -/

section WeakTangentConeDefs

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The weak sequential Bouligand (contingent) tangent cone to `S : Set E` at `xBar : E`:
directions `d : E` obtained as weak limits `toWeakSpace ℝ E ((t n)⁻¹ • (u n - xBar)) →
toWeakSpace ℝ E d` for sequences `u n ∈ S` converging to `xBar` and `0 < t n → 0`. -/
def weakTangentConeAt (S : Set E) (xBar : E) : Set E :=
  {d | ∃ (u : ℕ → E) (t : ℕ → ℝ),
    (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 xBar) ∧
      (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ E ((t n)⁻¹ • (u n - xBar))) atTop
        (𝓝 (toWeakSpace ℝ E d))}

/-- Definitional unfolding of `VariationalAnalysis.weakTangentConeAt`. -/
theorem weakTangentConeAt_def (S : Set E) (xBar : E) :
    weakTangentConeAt S xBar =
      {d | ∃ (u : ℕ → E) (t : ℕ → ℝ),
        (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 xBar) ∧
          (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ E ((t n)⁻¹ • (u n - xBar))) atTop
            (𝓝 (toWeakSpace ℝ E d))} := rfl

/-- Membership characterization for `VariationalAnalysis.weakTangentConeAt`. -/
@[simp, grind =]
theorem mem_weakTangentConeAt_iff {S : Set E} {xBar d : E} :
    d ∈ weakTangentConeAt S xBar ↔
      ∃ (u : ℕ → E) (t : ℕ → ℝ),
        (∀ n, u n ∈ S) ∧ Tendsto u atTop (𝓝 xBar) ∧
          (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ E ((t n)⁻¹ • (u n - xBar))) atTop
            (𝓝 (toWeakSpace ℝ E d)) := Iff.rfl

/-- Eventual-membership characterization of `weakTangentConeAt S xBar`: replacing `∀ n, u n ∈ S` by
`∀ᶠ n in atTop, u n ∈ S` yields the same cone. -/
theorem mem_weakTangentConeAt_iff_eventually {S : Set E} {xBar d : E} :
    d ∈ weakTangentConeAt S xBar ↔
      ∃ (u : ℕ → E) (t : ℕ → ℝ),
        (∀ᶠ n in atTop, u n ∈ S) ∧ Tendsto u atTop (𝓝 xBar) ∧
          (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
          Tendsto (fun n ↦ toWeakSpace ℝ E ((t n)⁻¹ • (u n - xBar))) atTop
            (𝓝 (toWeakSpace ℝ E d)) := by
  refine ⟨fun ⟨u, t, huS, hu, htpos, ht, hw⟩ ↦ ⟨u, t, Eventually.of_forall huS, hu, htpos, ht, hw⟩,
    fun ⟨u, t, huS, hu, htpos, ht, hw⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp huS
  exact ⟨fun n ↦ u (n + N), fun n ↦ t (n + N), fun n ↦ hN (n + N) (Nat.le_add_left N n),
    hu.comp (tendsto_add_atTop_nat N), fun n ↦ htpos (n + N), ht.comp (tendsto_add_atTop_nat N),
    hw.comp (tendsto_add_atTop_nat N)⟩

/-- If `weakTangentConeAt S xBar` is nonempty, then `xBar ∈ closure S`. -/
theorem mem_closure_of_mem_weakTangentConeAt {S : Set E} {xBar d : E}
    (hd : d ∈ weakTangentConeAt S xBar) : xBar ∈ closure S := by
  rcases mem_weakTangentConeAt_iff.mp hd with ⟨u, _, huS, hu, _, _, _⟩
  exact mem_closure_of_tendsto hu (Eventually.of_forall huS)

/-- The weak tangent cone of the empty set is empty. -/
@[simp]
theorem weakTangentConeAt_empty (xBar : E) : weakTangentConeAt (∅ : Set E) xBar = ∅ := by
  ext d; simp

/-- Outside `closure S`, `weakTangentConeAt S xBar` is empty. -/
theorem weakTangentConeAt_of_notMem_closure {S : Set E} {xBar : E} (hx : xBar ∉ closure S) :
    weakTangentConeAt S xBar = ∅ :=
  eq_empty_of_forall_notMem fun _ hd ↦ hx (mem_closure_of_mem_weakTangentConeAt hd)

/-- `weakTangentConeAt` is monotone with respect to set inclusion. -/
theorem weakTangentConeAt_mono {S₁ S₂ : Set E} (h : S₁ ⊆ S₂) (xBar : E) :
    weakTangentConeAt S₁ xBar ⊆ weakTangentConeAt S₂ xBar :=
  fun _ ⟨u, t, huS, hu, htpos, ht, hw⟩ ↦ ⟨u, t, fun n ↦ h (huS n), hu, htpos, ht, hw⟩

/-- `weakTangentConeAt` depends only on the germ of `S` in `𝓝 xBar`. -/
theorem weakTangentConeAt_eq_of_eventuallyEq_nhds {S₁ S₂ : Set E} {xBar : E}
    (h : S₁ =ᶠ[𝓝 xBar] S₂) :
    weakTangentConeAt S₁ xBar = weakTangentConeAt S₂ xBar := by
  have hsub : ∀ {A B : Set E},
      A =ᶠ[𝓝 xBar] B → weakTangentConeAt A xBar ⊆ weakTangentConeAt B xBar :=
    fun hAB d hd ↦ by
      rcases mem_weakTangentConeAt_iff.mp hd with ⟨u, t, huA, hu, htpos, ht, hw⟩
      refine mem_weakTangentConeAt_iff_eventually.mpr ⟨u, t, ?_, hu, htpos, ht, hw⟩
      filter_upwards [hu.eventually hAB] with n hn
      exact hn.mp (huA n)
  exact Subset.antisymm (hsub h) (hsub h.symm)

/-- Intersecting `S` with a neighborhood `U ∈ 𝓝 xBar` does not change `weakTangentConeAt`. -/
theorem weakTangentConeAt_inter_nhds {S U : Set E} {xBar : E} (hU : U ∈ 𝓝 xBar) :
    weakTangentConeAt (S ∩ U) xBar = weakTangentConeAt S xBar := by
  refine weakTangentConeAt_eq_of_eventuallyEq_nhds ?_
  filter_upwards [hU] with y hy
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hy⟩⟩

/-- Simultaneous translation invariance of `weakTangentConeAt`. -/
theorem weakTangentConeAt_translate [IsTopologicalAddGroup E] (S : Set E) (xBar a : E) :
    weakTangentConeAt ((· + a) '' S) (xBar + a) = weakTangentConeAt S xBar := by
  ext d
  simp only [mem_weakTangentConeAt_iff]
  constructor
  · rintro ⟨u, t, huS, hu, htpos, ht, hw⟩
    choose v hvS hveq using huS
    refine ⟨v, t, hvS, ?_, htpos, ht, ?_⟩
    · have hsub : v = fun n ↦ u n - a := funext fun n ↦ eq_sub_of_add_eq (hveq n)
      rw [hsub]
      simpa using hu.sub_const a
    · refine hw.congr fun n ↦ ?_
      have hdiff : u n - (xBar + a) = v n - xBar := by
        have hv : v n + a = u n := hveq n
        rw [← hv]
        abel
      rw [hdiff]
  · rintro ⟨u, t, huS, hu, htpos, ht, hw⟩
    refine ⟨fun n ↦ u n + a, t, fun n ↦ ⟨u n, huS n, rfl⟩, hu.add_const a, htpos, ht, ?_⟩
    refine hw.congr fun n ↦ ?_
    have hdiff : u n - xBar = (u n + a) - (xBar + a) := by abel
    rw [hdiff]

end WeakTangentConeDefs

section WeakTangentConeSeminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every strong Bouligand tangent direction belongs to the weak sequential tangent cone. -/
theorem posTangentConeAt_subset_weakTangentConeAt (S : Set E) (xBar : E) :
    posTangentConeAt S xBar ⊆ weakTangentConeAt S xBar := by
  intro d hd
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hd with ⟨h, w, hhpos, hh₀, hw, hS⟩
  refine mem_weakTangentConeAt_iff.mpr ⟨fun n ↦ xBar + h n • w n, h, hS, ?_, hhpos, hh₀, ?_⟩
  · simpa using tendsto_const_nhds.add (hh₀.smul hw)
  · have hlim : Tendsto (fun n ↦ toWeakSpace ℝ E (w n)) atTop (𝓝 (toWeakSpace ℝ E d)) :=
      ((toWeakSpaceCLM ℝ E).continuous.tendsto d).comp hw
    refine hlim.congr fun n ↦ ?_
    have hnw : (h n)⁻¹ • (xBar + h n • w n - xBar) = w n := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hhpos n).ne', one_smul]
    rw [hnw]

/-- Zero belongs to `weakTangentConeAt S xBar` if and only if `xBar ∈ closure S`. -/
theorem zero_mem_weakTangentConeAt_iff {S : Set E} {xBar : E} :
    (0 : E) ∈ weakTangentConeAt S xBar ↔ xBar ∈ closure S :=
  ⟨mem_closure_of_mem_weakTangentConeAt,
    fun hx ↦ posTangentConeAt_subset_weakTangentConeAt S xBar (zero_mem_tangentConeAt hx)⟩

/-- If `xBar ∈ S`, then `0 ∈ weakTangentConeAt S xBar`. -/
theorem zero_mem_weakTangentConeAt_of_mem {S : Set E} {xBar : E} (hx : xBar ∈ S) :
    (0 : E) ∈ weakTangentConeAt S xBar :=
  zero_mem_weakTangentConeAt_iff.mpr (subset_closure hx)

/-- `weakTangentConeAt S xBar` is positively homogeneous under scaling by `c ≥ 0`. -/
theorem smul_mem_weakTangentConeAt {S : Set E} {xBar d : E}
    (hd : d ∈ weakTangentConeAt S xBar) {c : ℝ} (hc : 0 ≤ c) :
    c • d ∈ weakTangentConeAt S xBar := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · rw [zero_smul]
    exact zero_mem_weakTangentConeAt_iff.mpr (mem_closure_of_mem_weakTangentConeAt hd)
  · rcases mem_weakTangentConeAt_iff.mp hd with ⟨u, t, huS, hu, htpos, ht, hw⟩
    refine mem_weakTangentConeAt_iff.mpr ⟨u, fun n ↦ c⁻¹ * t n, huS, hu,
      fun n ↦ mul_pos (inv_pos.mpr hcpos) (htpos n), ?_, ?_⟩
    · simpa using ht.const_mul c⁻¹
    · have hlim : Tendsto (fun n ↦ c • toWeakSpace ℝ E ((t n)⁻¹ • (u n - xBar))) atTop
          (𝓝 (c • toWeakSpace ℝ E d)) := (continuous_const_smul c).tendsto _ |>.comp hw
      refine hlim.congr fun n ↦ ?_
      rw [← map_smul]
      congr 1
      dsimp only
      rw [smul_smul, mul_inv, inv_inv, mul_comm]

/-- Taking the norm closure of `S` does not change `weakTangentConeAt S xBar`. -/
@[simp]
theorem weakTangentConeAt_closure (S : Set E) (xBar : E) :
    weakTangentConeAt (closure S) xBar = weakTangentConeAt S xBar := by
  refine Subset.antisymm ?_ (weakTangentConeAt_mono subset_closure xBar)
  intro d hd
  rcases mem_weakTangentConeAt_iff.mp hd with ⟨y, t, hyS, hy, htpos, ht, hw⟩
  have hex : ∀ n : ℕ, ∃ u ∈ S, dist (y n) u < (t n) ^ 2 := fun n ↦
    Metric.mem_closure_iff.mp (hyS n) ((t n) ^ 2) (sq_pos_of_pos (htpos n))
  choose u huS hudist using hex
  have hnorm_diff : Tendsto (fun n ↦ ‖u n - y n‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using ht.pow 2)
    rw [← dist_eq_norm']
    exact (hudist n).le
  have hu_tend : Tendsto u atTop (𝓝 xBar) := by
    have hsub : Tendsto (fun n ↦ u n - y n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_diff
    simpa using hsub.add hy
  refine mem_weakTangentConeAt_iff.mpr ⟨u, t, huS, hu_tend, htpos, ht, ?_⟩
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hw ⊢
  intro ξ
  have hdiff : Tendsto (fun n ↦ ξ ((t n)⁻¹ • (u n - y n))) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun n ↦ norm_nonneg _)
      (fun n ↦ ?_) (by simpa using ht.const_mul ‖ξ‖))
    calc ‖ξ ((t n)⁻¹ • (u n - y n))‖
        ≤ ‖ξ‖ * ‖(t n)⁻¹ • (u n - y n)‖ := ξ.le_opNorm _
      _ = ‖ξ‖ * ((t n)⁻¹ * ‖u n - y n‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (htpos n).le)]
      _ ≤ ‖ξ‖ * ((t n)⁻¹ * (t n) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (inv_nonneg.mpr (htpos n).le)) (norm_nonneg _)
          rw [← dist_eq_norm']
          exact (hudist n).le
      _ = ‖ξ‖ * t n := by
          rw [sq, ← mul_assoc (t n)⁻¹, inv_mul_cancel₀ (htpos n).ne', one_mul]
  have hrewrite : ∀ n, ξ ((t n)⁻¹ • (u n - xBar)) =
      ξ ((t n)⁻¹ • (u n - y n)) + ξ ((t n)⁻¹ • (y n - xBar)) := fun n ↦ by
    rw [← map_add, ← smul_add, sub_add_sub_cancel]
  simpa [hrewrite] using hdiff.add (hw ξ)

end WeakTangentConeSeminormed

section WeakTangentConeFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In finite dimensions, `toWeakSpace ℝ E` is a homeomorphism `E ≃ₜ WeakSpace ℝ E`. -/
noncomputable def toWeakSpaceHomeomorph : E ≃ₜ WeakSpace ℝ E where
  toEquiv := (toWeakSpace ℝ E).toEquiv
  continuous_toFun := (toWeakSpaceCLM ℝ E).continuous
  continuous_invFun := by
    have : FiniteDimensional ℝ (WeakSpace ℝ E) := (toWeakSpace ℝ E).finiteDimensional
    exact (toWeakSpace ℝ E).symm.toLinearMap.continuous_of_finiteDimensional

/-- Forward evaluation of `toWeakSpaceHomeomorph`. -/
@[simp]
theorem toWeakSpaceHomeomorph_apply (x : E) :
    toWeakSpaceHomeomorph x = toWeakSpace ℝ E x := rfl

/-- Inverse evaluation of `toWeakSpaceHomeomorph`. -/
@[simp]
theorem toWeakSpaceHomeomorph_symm_apply (x : WeakSpace ℝ E) :
    (toWeakSpaceHomeomorph (E := E)).symm x = (toWeakSpace ℝ E).symm x := rfl

/-- In finite-dimensional real normed spaces, the weak sequential tangent cone coincides with
the strong positive (Bouligand) tangent cone `posTangentConeAt`. -/
theorem weakTangentConeAt_eq_posTangentConeAt_of_finiteDimensional (S : Set E) (xBar : E) :
    weakTangentConeAt S xBar = posTangentConeAt S xBar := by
  refine Subset.antisymm ?_ (posTangentConeAt_subset_weakTangentConeAt S xBar)
  intro d hd
  rcases mem_weakTangentConeAt_iff.mp hd with ⟨u, t, huS, _, htpos, ht, hw⟩
  refine mem_posTangentConeAt_iff_exists_seq_pos.mpr
    ⟨t, fun n ↦ (t n)⁻¹ • (u n - xBar), htpos, ht, ?_, fun n ↦ ?_⟩
  · have hlim : Tendsto (fun n ↦ (toWeakSpaceHomeomorph (E := E)).symm
        (toWeakSpace ℝ E ((t n)⁻¹ • (u n - xBar)))) atTop
        (𝓝 ((toWeakSpaceHomeomorph (E := E)).symm (toWeakSpace ℝ E d))) :=
      (toWeakSpaceHomeomorph (E := E)).symm.continuous.tendsto _ |>.comp hw
    simpa using hlim
  · simpa [smul_smul, mul_inv_cancel₀ (htpos n).ne'] using huS n

end WeakTangentConeFiniteDim

/-! ### Polarity between Fréchet normal cones and weak tangent cones (Corollary 1.11) -/

section Polarity

section GeneralNormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any real seminormed space, every Fréchet normal lies in the dual polar cone of
`posTangentConeAt S xBar`. -/
theorem frechetNormalCone_subset_dualPolarCone_posTangentConeAt (S : Set E) (xBar : E) :
    frechetNormalCone S xBar ⊆ dualPolarCone (posTangentConeAt S xBar) :=
  fun _ hξ _ hv ↦ apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ hv

/-- In any real seminormed space (with no completeness assumption), every Fréchet normal lies in
the dual polar cone of `weakTangentConeAt S xBar`. -/
theorem frechetNormalCone_subset_dualPolarCone_weakTangentConeAt (S : Set E) (xBar : E) :
    frechetNormalCone S xBar ⊆ dualPolarCone (weakTangentConeAt S xBar) := by
  intro ξ hξ d hd
  rcases mem_weakTangentConeAt_iff.mp hd with ⟨u, t, huS, hu, htpos, _, hw⟩
  let w : ℕ → E := fun n ↦ (t n)⁻¹ • (u n - xBar)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hw.isBounded_range_of_toWeakSpace
  have hM_nonneg : 0 ≤ M := (norm_nonneg (w 0)).trans (hM (w 0) (mem_range_self 0))
  have hξw : Tendsto (fun n ↦ ξ (w n)) atTop (𝓝 (ξ d)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) ξ
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (M + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hu_within : Tendsto u atTop (𝓝[S] xBar) :=
    tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall huS⟩
  have hev : ∀ᶠ n in atTop, ξ (u n - xBar) ≤ ε * ‖u n - xBar‖ :=
    hu_within.eventually (hξ.2 ε hε)
  have hbound : ∀ᶠ n in atTop, ξ (w n) ≤ ε * M := by
    filter_upwards [hev] with n hn
    have htn : 0 < (t n)⁻¹ := inv_pos.mpr (htpos n)
    calc ξ (w n) = (t n)⁻¹ * ξ (u n - xBar) := by simp [w, map_smul, smul_eq_mul]
      _ ≤ (t n)⁻¹ * (ε * ‖u n - xBar‖) := mul_le_mul_of_nonneg_left hn htn.le
      _ = ε * ‖w n‖ := by
          simp [w, norm_smul, Real.norm_of_nonneg htn.le]; ring
      _ ≤ ε * M := mul_le_mul_of_nonneg_left (hM (w n) (mem_range_self n)) hε.le
  have hlim : ξ d ≤ ε * M := le_of_tendsto hξw hbound
  have hεM : ε * M ≤ δ := by
    dsimp [ε]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Abadie upper-inclusion polarity: in any real seminormed space, if `Γ ⊆ posTangentConeAt S xBar`,
then `frechetNormalCone S xBar ⊆ dualPolarCone Γ`. -/
theorem frechetNormalCone_subset_dualPolarCone_of_subset_posTangentConeAt {S Γ : Set E}
    {xBar : E} (hΓ : Γ ⊆ posTangentConeAt S xBar) :
    frechetNormalCone S xBar ⊆ dualPolarCone Γ :=
  (frechetNormalCone_subset_dualPolarCone_posTangentConeAt S xBar).trans (dualPolarCone_anti hΓ)

/-- Weak Abadie upper-inclusion polarity: in any real seminormed space, if
`Γ ⊆ weakTangentConeAt S xBar`, then `frechetNormalCone S xBar ⊆ dualPolarCone Γ`. -/
theorem frechetNormalCone_subset_dualPolarCone_of_subset_weakTangentConeAt {S Γ : Set E}
    {xBar : E} (hΓ : Γ ⊆ weakTangentConeAt S xBar) :
    frechetNormalCone S xBar ⊆ dualPolarCone Γ :=
  (frechetNormalCone_subset_dualPolarCone_weakTangentConeAt S xBar).trans (dualPolarCone_anti hΓ)

end GeneralNormed

section ReflexiveAndFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Mordukhovich–Nghia polarity theorem (Corollary 1.11)**: in a reflexive real normed space, at
any `xBar ∈ S`, the Fréchet normal cone equals the dual polar cone of the weak sequential
Bouligand tangent cone `weakTangentConeAt S xBar`. -/
theorem frechetNormalCone_eq_dualPolarCone_weakTangentConeAt_of_reflexive
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S : Set E} {xBar : E} (hxBar : xBar ∈ S) :
    frechetNormalCone S xBar = dualPolarCone (weakTangentConeAt S xBar) := by
  refine Subset.antisymm (frechetNormalCone_subset_dualPolarCone_weakTangentConeAt S xBar) ?_
  intro ξ hξ
  by_contra hnot
  rw [mem_frechetNormalCone_iff_exists_pos] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hcontra⟩ := hnot hxBar
  have hex : ∀ n : ℕ, ∃ y ∈ S, ‖y - xBar‖ < 1 / ((n : ℝ) + 1) ∧
      ε * ‖y - xBar‖ < ξ (y - xBar) := fun n ↦
    hcontra (1 / ((n : ℝ) + 1)) (by positivity)
  choose u huS hunorm huξ using hex
  let t : ℕ → ℝ := fun n ↦ ‖u n - xBar‖
  have htpos : ∀ n, 0 < t n := fun n ↦ by
    by_contra hle
    have htz : t n = 0 := le_antisymm (le_of_not_gt hle) (norm_nonneg _)
    have hzero : u n - xBar = 0 := norm_eq_zero.mp htz
    have hlt := huξ n
    rw [hzero, map_zero, norm_zero, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  have ht_tend : Tendsto t atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (htpos n).le) (fun n ↦ (hunorm n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_tend : Tendsto u atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact ht_tend
  let w : ℕ → E := fun n ↦ (t n)⁻¹ • (u n - xBar)
  have hw_ball : ∀ n, w n ∈ Metric.closedBall (0 : E) 1 := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (htpos n).le)]
    change (t n)⁻¹ * t n ≤ 1
    rw [inv_mul_cancel₀ (htpos n).ne']
  have hcomp := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall hE (0 : E) 1)
  obtain ⟨_, ⟨d, -, rfl⟩, φ, hφ, hlim⟩ :=
    hcomp (x := fun n ↦ toWeakSpace ℝ E (w n)) fun n ↦ mem_image_of_mem _ (hw_ball n)
  have hd_mem : d ∈ weakTangentConeAt S xBar :=
    ⟨fun k ↦ u (φ k), fun k ↦ t (φ k), fun k ↦ huS (φ k),
      hu_tend.comp hφ.tendsto_atTop, fun k ↦ htpos (φ k), ht_tend.comp hφ.tendsto_atTop, hlim⟩
  have hξd_nonpos : ξ d ≤ 0 := hξ d hd_mem
  have hξw_tend : Tendsto (fun k ↦ ξ (w (φ k))) atTop (𝓝 (ξ d)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim) ξ
  have hξw_ge : ∀ k, ε ≤ ξ (w (φ k)) := fun k ↦ by
    have hk : 0 < (t (φ k))⁻¹ := inv_pos.mpr (htpos (φ k))
    have hlt := mul_lt_mul_of_pos_left (huξ (φ k)) hk
    have hlhs : (t (φ k))⁻¹ * (ε * t (φ k)) = ε := by
      rw [mul_left_comm, inv_mul_cancel₀ (htpos (φ k)).ne', mul_one]
    have hrhs : (t (φ k))⁻¹ * ξ (u (φ k) - xBar) = ξ (w (φ k)) := by
      simp [w, map_smul, smul_eq_mul]
    rw [hlhs, hrhs] at hlt
    exact hlt.le
  have hε_le : ε ≤ ξ d := ge_of_tendsto hξw_tend (Eventually.of_forall hξw_ge)
  linarith

/-- **Finite-dimensional polarity theorem**: in a finite-dimensional real normed space, at any
`xBar ∈ S`, the Fréchet normal cone equals the dual polar cone of `posTangentConeAt S xBar`. -/
theorem frechetNormalCone_eq_dualPolarCone_posTangentConeAt_of_finiteDimensional
    [FiniteDimensional ℝ E] {S : Set E} {xBar : E} (hxBar : xBar ∈ S) :
    frechetNormalCone S xBar = dualPolarCone (posTangentConeAt S xBar) := by
  rw [frechetNormalCone_eq_dualPolarCone_weakTangentConeAt_of_reflexive
    TauCeti.surjective_inclusionInDoubleDual_of_finiteDimensional hxBar,
    weakTangentConeAt_eq_posTangentConeAt_of_finiteDimensional]

/-- **Abadie polarity equality in reflexive spaces**: if `E` is reflexive, `xBar ∈ S`,
`Γ ⊆ posTangentConeAt S xBar`, and `weakTangentConeAt S xBar ⊆ Γ`, then
`frechetNormalCone S xBar = dualPolarCone Γ`. -/
theorem frechetNormalCone_eq_dualPolarCone_of_reflexive_of_weakTangentConeAt_subset
    (hE : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {S Γ : Set E} {xBar : E} (hxBar : xBar ∈ S)
    (hΓ_sub : Γ ⊆ posTangentConeAt S xBar) (hΓ_sup : weakTangentConeAt S xBar ⊆ Γ) :
    frechetNormalCone S xBar = dualPolarCone Γ :=
  Subset.antisymm (frechetNormalCone_subset_dualPolarCone_of_subset_posTangentConeAt hΓ_sub)
    ((dualPolarCone_anti hΓ_sup).trans
      (frechetNormalCone_eq_dualPolarCone_weakTangentConeAt_of_reflexive hE hxBar).symm.subset)

end ReflexiveAndFiniteDim

end Polarity

/-! ### Curve criterion and sharpness for `posTangentConeAt` -/

section CurveCriterion

/-- Any direction realized by a little-o perturbed curve `xBar + t • d + r t ∈ S` for
`t ∈ Set.Ioo 0 ε₀` belongs to `posTangentConeAt S xBar`. -/
theorem mem_posTangentConeAt_of_exists_curve {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] {S : Set E} {xBar d : E}
    (h : ∃ (r : ℝ → E) (ε₀ : ℝ), 0 < ε₀ ∧ Tendsto (fun t ↦ t⁻¹ • r t) (𝓝[>] 0) (𝓝 0) ∧
      ∀ t ∈ Set.Ioo 0 ε₀, xBar + t • d + r t ∈ S) :
    d ∈ posTangentConeAt S xBar := by
  rcases h with ⟨r, ε₀, hε₀, hr, hmem⟩
  refine mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi (ξ := fun t ↦ xBar + t • d + r t) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with t ht
    exact hmem t ht
  · have hlim : Tendsto (fun t : ℝ ↦ d + t⁻¹ • r t) (𝓝[>] 0) (𝓝 (d + 0)) :=
      tendsto_const_nhds.add hr
    rw [add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hdiff : xBar + t • d + r t - xBar = t • d + r t := by abel
    rw [hdiff, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Concrete 1D sharpness witness: for `S = {0} ∪ Set.range (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n)`,
`1 ∈ posTangentConeAt S 0`, yet no curve `t + r t ∈ S` with `t⁻¹ * r t → 0` exists on `(0, ε₀)`. -/
theorem one_mem_posTangentConeAt_dyadic_not_exists_curve :
    let S : Set ℝ := {0} ∪ Set.range (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n)
    (1 : ℝ) ∈ posTangentConeAt S 0 ∧
      ¬ ∃ (r : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
        Tendsto (fun t ↦ t⁻¹ • r t) (𝓝[>] 0) (𝓝 0) ∧
        ∀ t ∈ Set.Ioo 0 ε₀, (0 : ℝ) + t • (1 : ℝ) + r t ∈ S := by
  intro S
  refine ⟨?_, ?_⟩
  · rw [mem_posTangentConeAt_iff_exists_seq_pos]
    refine ⟨fun n ↦ ((2 : ℝ)⁻¹) ^ n, fun _ ↦ 1, fun n ↦ by positivity,
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      tendsto_const_nhds, fun n ↦ Or.inr ⟨n, by simp⟩⟩
  · rintro ⟨r, ε₀, hε₀, hr, hmem⟩
    obtain ⟨δ, hδ, hδball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr (1 / 4 : ℝ) (by norm_num)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hε₀ hδ) (by norm_num : (2 : ℝ)⁻¹ < 1)
    let p : ℝ := ((2 : ℝ)⁻¹) ^ n
    have hp_pos : 0 < p := by dsimp [p]; positivity
    let t : ℝ := (3 / 4 : ℝ) * p
    have ht_pos : 0 < t := by positivity
    have ht_lt_p : t < p := by dsimp [t]; linarith
    have ht_Ioo_ε₀ : t ∈ Set.Ioo 0 ε₀ := ⟨ht_pos, ht_lt_p.trans (hn.trans_le (min_le_left _ _))⟩
    have ht_lt_δ : t < δ := ht_lt_p.trans (hn.trans_le (min_le_right _ _))
    have hr_bound : |t⁻¹ * r t| < 1 / 4 := by
      have h := hδball ht_pos (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt_δ)
      simpa [Real.dist_eq, smul_eq_mul] using h
    have hr_abs : |r t| < t / 4 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)] at hr_bound
      have hmul := mul_lt_mul_of_pos_left hr_bound ht_pos
      rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
      linarith
    have hlow : (9 / 16 : ℝ) * p < t + r t := by
      have := (abs_lt.mp hr_abs).1
      dsimp [t] at this ⊢; linarith
    have hhigh : t + r t < (15 / 16 : ℝ) * p := by
      have := (abs_lt.mp hr_abs).2
      dsimp [t] at this ⊢; linarith
    have htS : t + r t ∈ S := by simpa using hmem t ht_Ioo_ε₀
    rcases htS with hzero | ⟨k, hk⟩
    · rw [mem_singleton_iff] at hzero
      linarith
    · by_cases hkn : k ≤ n
      · have hle : p ≤ ((2 : ℝ)⁻¹) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hkn
        linarith
      · have hnk : n + 1 ≤ k := Nat.lt_of_not_ge hkn
        have hle : ((2 : ℝ)⁻¹) ^ k ≤ ((2 : ℝ)⁻¹) ^ (n + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hnk
        have hhalf : ((2 : ℝ)⁻¹) ^ (n + 1) = (1 / 2 : ℝ) * p := by
          dsimp [p]; rw [pow_succ']; norm_num
        linarith

/-- Curve-realization sharpness: there exist `S : Set ℝ` and `d ∈ posTangentConeAt S 0` not
realizable by any `o(t)`-perturbed curve `xBar + t • d + r t ∈ S` on `(0, ε₀)`. -/
theorem exists_mem_posTangentConeAt_not_exists_curve :
    ∃ (S : Set ℝ) (xBar d : ℝ), d ∈ posTangentConeAt S xBar ∧
      ¬ ∃ (r : ℝ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
        Tendsto (fun t ↦ t⁻¹ • r t) (𝓝[>] 0) (𝓝 0) ∧
        ∀ t ∈ Set.Ioo 0 ε₀, xBar + t • d + r t ∈ S :=
  ⟨_, 0, 1, one_mem_posTangentConeAt_dyadic_not_exists_curve⟩

end CurveCriterion

/-! ### Infinite-dimensional separation and polarity sharpness witnesses -/

section Witnesses

private noncomputable def l2Basis (n : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n (1 : ℝ)

private lemma l2Basis_apply_self (i : ℕ) : l2Basis i i = 1 :=
  lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 i 1

private lemma l2Basis_apply_ne {i j : ℕ} (h : j ≠ i) : l2Basis i j = 0 :=
  lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 i 1 h

private lemma smul_l2Basis_add_apply_zero (c : ℝ) (k : ℕ) :
    (c • (l2Basis 0 + l2Basis (k + 1))) 0 = c := by
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
    l2Basis_apply_self, l2Basis_apply_ne (Nat.succ_ne_zero k).symm]
  simp

private lemma smul_l2Basis_add_apply_succ (c : ℝ) (k : ℕ) :
    (c • (l2Basis 0 + l2Basis (k + 1))) (k + 1) = c := by
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply,
    l2Basis_apply_ne (Nat.succ_ne_zero k), l2Basis_apply_self]
  simp

private noncomputable def l2DiagSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {0} ∪ {x | ∃ n : ℕ, x = ((n + 1 : ℝ)⁻¹) • (l2Basis 0 + l2Basis (n + 1))}

private lemma lp_single_eval_tendsto_zero (ξ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :
    Tendsto (fun n : ℕ ↦ ξ (l2Basis n)) atTop (𝓝 0) := by
  let z : lp (fun _ : ℕ ↦ ℝ) 2 := (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm ξ
  have hmem : Summable fun n : ℕ ↦ ‖z n‖ ^ (2 : ENNReal).toReal :=
    (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp z)
  have hsq : Tendsto (fun n : ℕ ↦ (z n) ^ 2) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem.tendsto_atTop_zero
  have hz_tend : Tendsto (fun n : ℕ ↦ z n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt : Tendsto (fun n : ℕ ↦ √((z n) ^ 2)) atTop (𝓝 √0) := hsq.sqrt
    simpa [Real.sqrt_sq_eq_abs] using hsqrt
  refine hz_tend.congr fun n ↦ ?_
  have hinner : ξ (l2Basis n) = ⟪z, l2Basis n⟫_ℝ := by
    dsimp [z]
    rw [InnerProductSpace.toDual_symm_apply]
  rw [hinner, l2Basis, lp.inner_single_right]
  simp

private lemma single_zero_mem_weakTangentConeAt_l2DiagSet :
    lp.single 2 0 (1 : ℝ) ∈ weakTangentConeAt l2DiagSet 0 := by
  let t : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ t n • (l2Basis 0 + l2Basis (n + 1))
  refine mem_weakTangentConeAt_iff.mpr ⟨u, t, fun n ↦ Or.inr ⟨n, rfl⟩, ?_,
    fun n ↦ by dsimp [t]; positivity, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hzero : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hzero
    have htn : 0 ≤ t n := by dsimp [t]; positivity
    have he_norm : ‖l2Basis 0 + l2Basis (n + 1)‖ ≤ 2 := by
      calc ‖l2Basis 0 + l2Basis (n + 1)‖ ≤ ‖l2Basis 0‖ + ‖l2Basis (n + 1)‖ := norm_add_le _ _
        _ = 1 + 1 := by simp [l2Basis, lp.norm_single]
        _ = 2 := by norm_num
    rw [show u n = t n • (l2Basis 0 + l2Basis (n + 1)) from rfl, norm_smul,
      Real.norm_of_nonneg htn]
    calc t n * ‖l2Basis 0 + l2Basis (n + 1)‖ ≤ t n * 2 := mul_le_mul_of_nonneg_left he_norm htn
      _ = 2 * ((n : ℝ) + 1)⁻¹ := by dsimp [t]; ring
  · simpa [t, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro ξ
    have hlim : Tendsto (fun n : ℕ ↦ ξ (l2Basis 0) + ξ (l2Basis (n + 1))) atTop
        (𝓝 (ξ (l2Basis 0) + 0)) :=
      tendsto_const_nhds.add
        ((lp_single_eval_tendsto_zero ξ).comp (tendsto_add_atTop_nat 1))
    rw [add_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    have htn : t n ≠ 0 := by dsimp [t]; positivity
    have hdiff : (t n)⁻¹ • (u n - 0) = l2Basis 0 + l2Basis (n + 1) := by
      dsimp [u]
      rw [sub_zero, smul_smul, inv_mul_cancel₀ htn, one_smul]
    rw [hdiff, map_add]

private lemma posTangentConeAt_l2DiagSet_zero_eq_singleton_zero :
    posTangentConeAt l2DiagSet 0 = {0} := by
  refine Subset.antisymm (fun v hv ↦ ?_)
    (singleton_subset_iff.2 (zero_mem_tangentConeAt (subset_closure (Or.inl rfl))))
  rw [mem_singleton_iff]
  rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with ⟨h, w, hhpos, hh₀, hw, hS⟩
  have hnorm_bound : ∀ n, ‖w n‖ ≤ 2 * |w n 0| := fun n ↦ by
    rcases hS n with hzero | ⟨k, hk⟩
    · rw [zero_add, mem_singleton_iff, smul_eq_zero] at hzero
      rcases hzero with hhn | hwn
      · exact False.elim ((hhpos n).ne' hhn)
      · simp [hwn]
    · rw [zero_add] at hk
      have h0 : h n * w n 0 = (k + 1 : ℝ)⁻¹ := by
        have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) hk
        rwa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_l2Basis_add_apply_zero] at hcoord
      have hwn_eq : w n = w n 0 • (l2Basis 0 + l2Basis (k + 1)) := by
        have h1 : w n = (h n)⁻¹ • (h n • w n) := by
          rw [smul_smul, inv_mul_cancel₀ (hhpos n).ne', one_smul]
        conv_lhs => rw [h1, hk, smul_smul]
        have hcoeff : (h n)⁻¹ * (k + 1 : ℝ)⁻¹ = w n 0 := by
          rw [← h0, ← mul_assoc, inv_mul_cancel₀ (hhpos n).ne', one_mul]
        rw [hcoeff]
      conv_lhs => rw [hwn_eq]
      rw [norm_smul, Real.norm_eq_abs, mul_comm (2 : ℝ)]
      have htri : ‖l2Basis 0 + l2Basis (k + 1)‖ ≤ 2 := by
        calc ‖l2Basis 0 + l2Basis (k + 1)‖
            ≤ ‖l2Basis 0‖ + ‖l2Basis (k + 1)‖ := norm_add_le _ _
          _ = 1 + 1 := by simp [l2Basis, lp.norm_single]
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_left htri (abs_nonneg _)
  have hw0 : Tendsto (fun n ↦ w n 0) atTop (𝓝 (v 0)) :=
    ((lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).continuous.tendsto v).comp hw
  by_cases hv0 : v 0 = 0
  · have hw_norm0 : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ norm_nonneg _) hnorm_bound
        (by simpa [hv0] using (hw0.abs.const_mul 2))
    exact tendsto_nhds_unique hw (tendsto_zero_iff_norm_tendsto_zero.mpr hw_norm0)
  · exfalso
    have hv0_pos : 0 < |v 0| := abs_pos.mpr hv0
    have hmem : Summable fun m : ℕ ↦ ‖v m‖ ^ (2 : ENNReal).toReal :=
      (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp v)
    have hv_tend : Tendsto (fun m : ℕ ↦ v m) atTop (𝓝 0) := by
      have hsq : Tendsto (fun m : ℕ ↦ (v m) ^ 2) atTop (𝓝 0) := by
        simpa [Real.norm_eq_abs, sq_abs] using hmem.tendsto_atTop_zero
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt)
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (hv_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : (0 : ℝ) < |v 0| / 4)))
    have hKpos : (0 : ℝ) < (K + 1 : ℝ)⁻¹ := by positivity
    have hstep_tend : Tendsto (fun n ↦ h n • w n) atTop (𝓝 0) := by
      simpa using hh₀.smul hw
    have hev1 : ∀ᶠ n in atTop, ‖h n • w n‖ < (K + 1 : ℝ)⁻¹ :=
      (tendsto_zero_iff_norm_tendsto_zero.mp hstep_tend).eventually (Iio_mem_nhds hKpos)
    have hev2 : ∀ᶠ n in atTop, |v 0| / 2 < |w n 0| :=
      hw0.abs.eventually (Ioi_mem_nhds (by linarith))
    have hev3 : ∀ᶠ n in atTop, ‖w n - v‖ < |v 0| / 4 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hw).eventually (Iio_mem_nhds (by positivity))
    obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := ((hev1.and hev2).and hev3).exists
    rcases hS n with hzero | ⟨k, hk⟩
    · rw [zero_add, mem_singleton_iff, smul_eq_zero] at hzero
      rcases hzero with hhn | hwn
      · exact (hhpos n).ne' hhn
      · simp [hwn] at hn2
        linarith
    · rw [zero_add] at hk
      have hk0 : (k + 1 : ℝ)⁻¹ ≤ ‖h n • w n‖ := by
        rw [hk]
        have hcoord := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (((k + 1 : ℝ)⁻¹) • (l2Basis 0 + l2Basis (k + 1))) 0
        rw [smul_l2Basis_add_apply_zero, Real.norm_eq_abs, abs_of_pos (by positivity)] at hcoord
        exact hcoord
      have hk_gt : K < k := by
        by_contra hkle
        have hk_le : (k : ℝ) + 1 ≤ (K : ℝ) + 1 := by
          exact_mod_cast Nat.succ_le_succ (not_lt.mp hkle)
        have hinv_ge : (K + 1 : ℝ)⁻¹ ≤ (k + 1 : ℝ)⁻¹ :=
          (inv_le_inv₀ (by positivity) (by positivity)).mpr hk_le
        linarith
      have hvk : |v (k + 1)| < |v 0| / 4 := by
        simpa [Real.dist_eq] using hK (k + 1) (by omega)
      have h0 : h n * w n 0 = (k + 1 : ℝ)⁻¹ := by
        have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) hk
        rwa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_l2Basis_add_apply_zero] at hcoord
      have hk1 : h n * w n (k + 1) = (k + 1 : ℝ)⁻¹ := by
        have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z (k + 1)) hk
        rwa [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_l2Basis_add_apply_succ] at hcoord
      have hweq : w n (k + 1) = w n 0 := mul_left_cancel₀ (hhpos n).ne' (hk1.trans h0.symm)
      have hcoord : |w n (k + 1) - v (k + 1)| ≤ ‖w n - v‖ := by
        simpa [Real.norm_eq_abs] using
          lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (w n - v) (k + 1)
      have htri : |w n 0| - |v (k + 1)| ≤ |w n (k + 1) - v (k + 1)| := by
        rw [hweq]; exact abs_sub_abs_le_abs_sub _ _
      linarith

/-- Explicit infinite-dimensional separation witness on `lp (fun _ : ℕ ↦ ℝ) 2`: for
`S = {0} ∪ {((n + 1 : ℝ)⁻¹) • (lp.single 2 0 1 + lp.single 2 (n + 1) 1) | n : ℕ}`,
`lp.single 2 0 1 ∈ weakTangentConeAt S 0` yet `lp.single 2 0 1 ∉ posTangentConeAt S 0`. -/
theorem single_zero_mem_weakTangentConeAt_l2_notMem_posTangentConeAt :
    let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
      {0} ∪ {x | ∃ n : ℕ, x = ((n + 1 : ℝ)⁻¹) •
        (lp.single 2 0 (1 : ℝ) + lp.single 2 (n + 1) (1 : ℝ))}
    lp.single 2 0 (1 : ℝ) ∈ weakTangentConeAt S 0 ∧
      lp.single 2 0 (1 : ℝ) ∉ posTangentConeAt S 0 := by
  refine ⟨single_zero_mem_weakTangentConeAt_l2DiagSet, fun hmem ↦ ?_⟩
  have hzero : l2Basis 0 = 0 := by
    have h := hmem
    change l2Basis 0 ∈ posTangentConeAt l2DiagSet 0 at h
    rw [posTangentConeAt_l2DiagSet_zero_eq_singleton_zero, mem_singleton_iff] at h
    exact h
  have hcoord := congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z 0) hzero
  simp [l2Basis] at hcoord

/-- Existential infinite-dimensional separation witness: on `lp (fun _ : ℕ ↦ ℝ) 2`,
`posTangentConeAt` can be strictly smaller than `weakTangentConeAt`. -/
theorem exists_mem_weakTangentConeAt_notMem_posTangentConeAt_l2 :
    ∃ (S : Set (lp (fun _ : ℕ ↦ ℝ) 2)) (xBar d : lp (fun _ : ℕ ↦ ℝ) 2),
      d ∈ weakTangentConeAt S xBar ∧ d ∉ posTangentConeAt S xBar :=
  ⟨_, 0, lp.single 2 0 (1 : ℝ), single_zero_mem_weakTangentConeAt_l2_notMem_posTangentConeAt⟩

/-- Sharpness of `[FiniteDimensional ℝ E]` in
`frechetNormalCone_eq_dualPolarCone_posTangentConeAt_of_finiteDimensional`: on the reflexive Hilbert
space `lp (fun _ : ℕ ↦ ℝ) 2`, there exists a set `S` with `0 ∈ S` such that
`frechetNormalCone S 0 = dualPolarCone (weakTangentConeAt S 0)` yet
`frechetNormalCone S 0 ≠ dualPolarCone (posTangentConeAt S 0)`. -/
theorem exists_frechetNormalCone_ne_dualPolarCone_posTangentConeAt_l2 :
    ∃ S : Set (lp (fun _ : ℕ ↦ ℝ) 2), (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ S ∧
      frechetNormalCone S 0 = dualPolarCone (weakTangentConeAt S 0) ∧
      frechetNormalCone S 0 ≠ dualPolarCone (posTangentConeAt S 0) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) :=
    fun Φ ↦ by
      let R := InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
      refine ⟨R.symm (Φ.comp (innerSL ℝ)), ContinuousLinearMap.ext fun ξ ↦ ?_⟩
      change ξ (R.symm (Φ.comp (innerSL ℝ))) = Φ ξ
      rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), real_inner_comm,
        InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)]
      change Φ (innerSL ℝ (R.symm ξ)) = Φ ξ
      have hinner : innerSL ℝ (R.symm ξ) = ξ := by
        ext y
        change ⟪R.symm ξ, y⟫_ℝ = ξ y
        exact InnerProductSpace.toDual_symm_apply
      rw [hinner]
  refine ⟨l2DiagSet, Or.inl rfl,
    frechetNormalCone_eq_dualPolarCone_weakTangentConeAt_of_reflexive hrefl (Or.inl rfl),
    fun heq ↦ ?_⟩
  let ξ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (l2Basis 0)
  have hpol : ξ ∈ dualPolarCone (posTangentConeAt l2DiagSet 0) := by
    rw [posTangentConeAt_l2DiagSet_zero_eq_singleton_zero]
    intro v hv
    rw [mem_singleton_iff.mp hv, map_zero]
  rw [← heq, frechetNormalCone_eq_dualPolarCone_weakTangentConeAt_of_reflexive hrefl (Or.inl rfl)]
    at hpol
  have hle : ξ (l2Basis 0) ≤ 0 := hpol _ single_zero_mem_weakTangentConeAt_l2DiagSet
  have hval : ξ (l2Basis 0) = 1 := by
    simp [ξ, l2Basis, InnerProductSpace.toDual_apply_apply]
  linarith

/-- Sharpness of `hxBar : xBar ∈ S` in
`frechetNormalCone_eq_dualPolarCone_weakTangentConeAt_of_reflexive`: on `ℝ`, at `xBar = 0 ∉ {(1)}`,
`frechetNormalCone {(1)} 0 = ∅` whereas `dualPolarCone (weakTangentConeAt {(1)} 0) = Set.univ`. -/
theorem exists_notMem_frechetNormalCone_ne_dualPolarCone_weakTangentConeAt :
    ∃ (S : Set ℝ) (xBar : ℝ), xBar ∉ S ∧
      frechetNormalCone S xBar ≠ dualPolarCone (weakTangentConeAt S xBar) := by
  refine ⟨{(1 : ℝ)}, 0, by norm_num, fun heq ↦ ?_⟩
  have hzero : (0 : StrongDual ℝ ℝ) ∈ dualPolarCone (weakTangentConeAt {(1 : ℝ)} 0) :=
    zero_mem_dualPolarCone _
  rw [← heq, zero_mem_frechetNormalCone_iff] at hzero
  norm_num at hzero

end Witnesses

end VariationalAnalysis
