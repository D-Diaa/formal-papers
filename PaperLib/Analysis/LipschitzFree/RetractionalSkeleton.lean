module

public import PaperLib.Analysis.LipschitzFree.Plichko

import Mathlib.Data.Finsupp.Encodable

/-!
# Skeleton Lifting, Descent, and the Hájek--Quilis Theorem

This module develops the functorial correspondence between pointed Lipschitz retractional
skeletons on a metric space `M` and projectional skeletons on `LipschitzFree M (0 : M)` preserving
`Set.range delta`, barycenter-induced Lipschitz retractions onto closed subspaces of a Banach
space `X`, and the Hájek--Quilis theorem showing that if `LipschitzFree X (0 : X)` is `r`-Plichko
(`0 < r`), then `X` satisfies the linear and metric `r`-Lipschitz Separable Retractional
Property (`r`-LSRP).

## Main declarations

* `LipschitzFree.eq_pointedMap_retraction_iff`.
* `Metric.LipschitzRetractionalSkeleton.toProjectionalSkeleton`,
  `Metric.LipschitzRetractionalSkeleton.toProjectionalSkeleton_isBoundedBy`,
  `Metric.LipschitzRetractionalSkeleton.toProjectionalSkeleton_isCommutative`.
* `NormedSpace.ProjectionalSkeleton.toLipschitzRetractionalSkeleton`,
  `NormedSpace.ProjectionalSkeleton.toLipschitzRetractionalSkeleton_zero`,
  `NormedSpace.ProjectionalSkeleton.toLipschitzRetractionalSkeleton_isBoundedBy`,
  `NormedSpace.ProjectionalSkeleton.toLipschitzRetractionalSkeleton_isCommutative`.
* `LipschitzFree.retraction_of_proj_subspace`,
  `NormedSpace.hasLipschitzSeparableRetractionWith_linear_of_isPlichkoWith_lipschitzFree`,
  `NormedSpace.hasLipschitzSeparableRetractionWith_of_isPlichkoWith_lipschitzFree`,
  `NormedSpace.hasLipschitzSeparableRetractionWith_one_of_lipschitzFree_real`.
-/

public section

open Filter Set Topology

/-! ### 1. Characterization of Retraction-Induced Projections -/

namespace LipschitzFree

section RetractionProjection

variable {M : Type*} [MetricSpace M] [Zero M]

/-- **Characterization of retraction-induced projections**: a continuous linear operator
`P : LipschitzFree M (0 : M) →L[ℝ] LipschitzFree M (0 : M)` is of the form
`LipschitzFree.pointedMap R hR hR0` for a pointed Lipschitz retraction `R : M → M` if and only if
`P.comp P = P` and `∀ x : M, P (delta x) ∈ Set.range (delta (M := M))`. -/
theorem eq_pointedMap_retraction_iff
    (P : LipschitzFree M (0 : M) →L[ℝ] LipschitzFree M (0 : M)) :
    (∃ (R : M → M) (hR : Metric.IsLipschitz R) (hR0 : R 0 = 0),
        (∀ x : M, R (R x) = R x) ∧ P = pointedMap R hR hR0) ↔
      P.comp P = P ∧ ∀ x : M, P (delta x) ∈ Set.range (delta (M := M)) := by
  constructor
  · rintro ⟨R, hR, hR0, hidem, rfl⟩
    refine ⟨(pointedMap_range_eq_subspace hR hR0 hidem).1, fun x ↦ ?_⟩
    rw [pointedMap_delta]
    exact ⟨R x, rfl⟩
  · rintro ⟨hP_idem, hP_delta⟩
    choose R hR_eq using hP_delta
    have hR_lip : Metric.IsLipschitz R := by
      refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖P‖, norm_nonneg P, fun x y ↦ ?_⟩
      calc dist (R x) (R y)
        _ = ‖delta (R x) - delta (R y)‖ := (norm_delta_sub (R x) (R y)).symm
        _ = ‖P (delta x - delta y)‖ := by rw [hR_eq x, hR_eq y, map_sub]
        _ ≤ ‖P‖ * ‖delta x - delta y‖ := P.le_opNorm _
        _ = ‖P‖ * dist x y := by rw [norm_delta_sub]
    have hR0 : R 0 = 0 := isometry_delta.injective (by
      rw [hR_eq 0, delta_zero, map_zero])
    have hidem : ∀ x : M, R (R x) = R x := fun x ↦ isometry_delta.injective (by
      rw [hR_eq (R x), hR_eq x]
      exact DFunLike.congr_fun hP_idem (delta x))
    refine ⟨R, hR_lip, hR0, hidem, ext_delta fun x ↦ ?_⟩
    rw [pointedMap_delta, hR_eq x]

end RetractionProjection

end LipschitzFree

/-! ### 2. Lifting Pointed Lipschitz Retractional Skeletons -/

namespace Metric

section LiftSkeleton

variable {M : Type*} [MetricSpace M] [Zero M] {Γ : Type*} [PartialOrder Γ]

/-- **Lifting a pointed Lipschitz retractional skeleton**: every pointed
`LipschitzRetractionalSkeleton` `S` on `M` lifts via
`P_s = LipschitzFree.pointedMap (S.retract s)` to a `NormedSpace.ProjectionalSkeleton` on
`LipschitzFree M (0 : M)`. -/
noncomputable def LipschitzRetractionalSkeleton.toProjectionalSkeleton
    (S : LipschitzRetractionalSkeleton M Γ) (h0 : ∀ s : Γ, S.retract s 0 = 0) :
    NormedSpace.ProjectionalSkeleton (LipschitzFree M (0 : M)) Γ where
  proj s := LipschitzFree.pointedMap (S.retract s) (S.isLipschitz s) (h0 s)
  directed := S.directed
  idempotent s :=
    (LipschitzFree.pointedMap_range_eq_subspace (S.isLipschitz s) (h0 s) (S.retract_retract s)).1
  separable_range s := by
    rw [(LipschitzFree.pointedMap_range_eq_subspace
      (S.isLipschitz s) (h0 s) (S.retract_retract s)).2]
    exact LipschitzFree.isSeparable_subspace_of_isSeparable (S.separable_range s)
  comp_le_left hst := by
    refine LipschitzFree.ext_delta fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LipschitzFree.pointedMap_delta]
    exact congrArg LipschitzFree.delta (congrFun (S.comp_le_left hst) x)
  comp_le_right hst := by
    refine LipschitzFree.ext_delta fun x ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, LipschitzFree.pointedMap_delta]
    exact congrArg LipschitzFree.delta (congrFun (S.comp_le_right hst) x)
  sigma_complete u hu := by
    obtain ⟨s, hs_lub, hs_range⟩ := S.sigma_complete u hu
    refine ⟨s, hs_lub, Subset.antisymm ?_ ?_⟩
    · let Umod : Submodule ℝ (LipschitzFree M (0 : M)) :=
        { carrier := ⋃ n, Set.range
            (LipschitzFree.pointedMap (S.retract (u n)) (S.isLipschitz (u n)) (h0 (u n)))
          zero_mem' := mem_iUnion.mpr ⟨0, 0, map_zero _⟩
          add_mem' := fun {a b} ha hb ↦ by
            rcases mem_iUnion.mp ha with ⟨m, hm⟩
            rcases mem_iUnion.mp hb with ⟨n, hn⟩
            have hm' : a ∈ LipschitzFree.subspace (Set.range (S.retract (u (max m n)))) := by
              rw [(LipschitzFree.pointedMap_range_eq_subspace (S.isLipschitz (u m)) (h0 (u m))
                (S.retract_retract (u m))).2] at hm
              exact Submodule.topologicalClosure_mono
                (Submodule.span_mono (image_mono (S.range_mono (hu (le_max_left m n))))) hm
            have hn' : b ∈ LipschitzFree.subspace (Set.range (S.retract (u (max m n)))) := by
              rw [(LipschitzFree.pointedMap_range_eq_subspace (S.isLipschitz (u n)) (h0 (u n))
                (S.retract_retract (u n))).2] at hn
              exact Submodule.topologicalClosure_mono
                (Submodule.span_mono (image_mono (S.range_mono (hu (le_max_right m n))))) hn
            refine mem_iUnion.mpr ⟨max m n, ?_⟩
            rw [(LipschitzFree.pointedMap_range_eq_subspace (S.isLipschitz (u (max m n)))
              (h0 (u (max m n))) (S.retract_retract (u (max m n)))).2]
            exact (LipschitzFree.subspace (Set.range (S.retract (u (max m n))))).add_mem hm' hn'
          smul_mem' := fun c {a} ha ↦ by
            rcases mem_iUnion.mp ha with ⟨n, a', rfl⟩
            exact mem_iUnion.mpr ⟨n, c • a', map_smul _ _ _⟩ }
      have hU_sub : ∀ n, LipschitzFree.delta '' Set.range (S.retract (u n)) ⊆
          (Umod.topologicalClosure : Set (LipschitzFree M (0 : M))) := fun n ↦ by
        rintro _ ⟨x, ⟨y, rfl⟩, rfl⟩
        exact Submodule.le_topologicalClosure _ (mem_iUnion.mpr ⟨n, LipschitzFree.delta y,
          LipschitzFree.pointedMap_delta _ _ _ y⟩)
      have hRange_sub : Set.range (S.retract s) ⊆
          {x : M | LipschitzFree.delta x ∈
            (Umod.topologicalClosure : Set (LipschitzFree M (0 : M)))} := by
        rw [hs_range]
        refine closure_minimal (iUnion_subset fun n x hx ↦ hU_sub n ⟨x, hx, rfl⟩)
          (Umod.isClosed_topologicalClosure.preimage LipschitzFree.isometry_delta.continuous)
      have hsub_le : LipschitzFree.subspace (Set.range (S.retract s)) ≤ Umod.topologicalClosure :=
        Submodule.topologicalClosure_minimal _
          (Submodule.span_le.mpr fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hRange_sub hx)
          Umod.isClosed_topologicalClosure
      rw [(LipschitzFree.pointedMap_range_eq_subspace
        (S.isLipschitz s) (h0 s) (S.retract_retract s)).2]
      exact hsub_le
    · refine closure_minimal (iUnion_subset fun n ↦ ?_)
        (by
          rw [(LipschitzFree.pointedMap_range_eq_subspace (S.isLipschitz s) (h0 s)
            (S.retract_retract s)).2]
          exact LipschitzFree.isClosed_subspace _)
      rintro _ ⟨μ, rfl⟩
      have hcomp := DFunLike.congr_fun
        (LipschitzFree.ext_delta
          (T₁ := (LipschitzFree.pointedMap (S.retract s) (S.isLipschitz s) (h0 s)).comp
            (LipschitzFree.pointedMap (S.retract (u n)) (S.isLipschitz (u n)) (h0 (u n))))
          (T₂ := LipschitzFree.pointedMap (S.retract (u n)) (S.isLipschitz (u n)) (h0 (u n)))
          fun x ↦ by
          change LipschitzFree.pointedMap (S.retract s) (S.isLipschitz s) (h0 s)
              (LipschitzFree.pointedMap (S.retract (u n)) (S.isLipschitz (u n)) (h0 (u n))
                (LipschitzFree.delta x)) =
            LipschitzFree.pointedMap (S.retract (u n)) (S.isLipschitz (u n)) (h0 (u n))
              (LipschitzFree.delta x)
          rw [LipschitzFree.pointedMap_delta, LipschitzFree.pointedMap_delta]
          exact congrArg LipschitzFree.delta
            (congrFun (S.comp_le_right (hs_lub.1 (mem_range_self n))) x)) μ
      exact ⟨LipschitzFree.pointedMap (S.retract (u n)) (S.isLipschitz (u n)) (h0 (u n)) μ, hcomp⟩
  iUnion_range := by
    classical
    refine eq_univ_iff_forall.mpr fun μ ↦ mem_iUnion.mpr ?_
    have h0_mem : (0 : M) ∈ ⋃ t : Γ, Set.range (S.retract t) := by
      rw [S.iUnion_range]
      trivial
    obtain ⟨t₀, _⟩ := mem_iUnion.mp h0_mem
    have _ : Nonempty Γ := ⟨t₀⟩
    have hseq : ∀ n : ℕ, ∃ ν ∈ Submodule.span ℝ (Set.range (LipschitzFree.delta (M := M))),
        dist μ ν < (1 : ℝ) / (n + 1 : ℕ) := fun n ↦
      Metric.mem_closure_iff.mp (by
        change μ ∈ (Submodule.span ℝ (Set.range (LipschitzFree.delta (M := M)))).topologicalClosure
        rw [LipschitzFree.closure_span_range_delta]
        trivial) ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
    choose ν hν_span hν_dist using hseq
    choose c hc using fun n ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hν_span n)
    let A : Set M := ⋃ n, ((c n).support : Set M)
    have hA_cnt : A.Countable := countable_iUnion fun n ↦ (c n).support.finite_toSet.countable
    obtain ⟨s, hs⟩ := S.exists_mem_range_of_countable hA_cnt
    refine ⟨s, ?_⟩
    change μ ∈ Set.range (LipschitzFree.pointedMap (S.retract s) (S.isLipschitz s) (h0 s))
    rw [(LipschitzFree.pointedMap_range_eq_subspace
      (S.isLipschitz s) (h0 s) (S.retract_retract s)).2]
    refine (LipschitzFree.isClosed_subspace _).mem_of_tendsto (f := ν) (b := atTop) ?_
      (Eventually.of_forall fun n ↦ ?_)
    · rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_comm]
      exact (hν_dist n).trans
        ((one_div_le_one_div_of_le (a := ((N + 1 : ℕ) : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
          (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt
          (by simpa using hN))
    · rw [← hc n, Finsupp.sum]
      refine SetLike.mem_coe.mpr (Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ ?_)
      exact LipschitzFree.delta_mem_subspace (hs (mem_iUnion.mpr ⟨n, hx⟩))

/-- `toProjectionalSkeleton` preserves `r`-boundedness. -/
theorem LipschitzRetractionalSkeleton.toProjectionalSkeleton_isBoundedBy
    (S : LipschitzRetractionalSkeleton M Γ) (h0 : ∀ s : Γ, S.retract s 0 = 0) {r : ℝ}
    (hS : S.IsBoundedBy r) : (S.toProjectionalSkeleton h0).IsBoundedBy r := fun s ↦ by
  change ‖LipschitzFree.pointedMap (S.retract s) (S.isLipschitz s) (h0 s)‖ ≤ r
  rw [LipschitzFree.norm_pointedMap]
  exact hS s

/-- `toProjectionalSkeleton` preserves commutativity. -/
theorem LipschitzRetractionalSkeleton.toProjectionalSkeleton_isCommutative
    (S : LipschitzRetractionalSkeleton M Γ) (h0 : ∀ s : Γ, S.retract s 0 = 0)
    (hS : S.IsCommutative) : (S.toProjectionalSkeleton h0).IsCommutative := fun s t ↦ by
  refine LipschitzFree.ext_delta fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  change LipschitzFree.pointedMap (S.retract s) (S.isLipschitz s) (h0 s)
      (LipschitzFree.pointedMap (S.retract t) (S.isLipschitz t) (h0 t) (LipschitzFree.delta x)) =
    LipschitzFree.pointedMap (S.retract t) (S.isLipschitz t) (h0 t)
      (LipschitzFree.pointedMap (S.retract s) (S.isLipschitz s) (h0 s) (LipschitzFree.delta x))
  rw [LipschitzFree.pointedMap_delta, LipschitzFree.pointedMap_delta,
    LipschitzFree.pointedMap_delta, LipschitzFree.pointedMap_delta]
  exact congrArg LipschitzFree.delta (congrFun (hS s t) x)

end LiftSkeleton

end Metric

/-! ### 3. Descending Projectional Skeletons Preserving Dirac Evaluations -/

namespace NormedSpace

section DescentSkeleton

variable {M : Type*} [MetricSpace M] [Zero M] {Γ : Type*} [PartialOrder Γ]

private lemma isSeparable_of_delta_image {A : Set M}
    (hA : TopologicalSpace.IsSeparable (LipschitzFree.delta '' A)) :
    TopologicalSpace.IsSeparable A := by
  classical
  obtain ⟨D, hDcnt, hDsub⟩ := hA
  let P (d : LipschitzFree M (0 : M)) (n : ℕ) : Prop :=
    ∃ y ∈ A, dist (LipschitzFree.delta y) d < (1 : ℝ) / (n + 1 : ℕ)
  let pick (d : D) (n : ℕ) : Set M :=
    if h : P d.1 n then {h.choose} else ∅
  let DM : Set M := ⋃ (d : D) (n : ℕ), pick d n
  have _ : Countable D := hDcnt.to_subtype
  have hDM_cnt : DM.Countable := countable_iUnion fun d ↦ countable_iUnion fun n ↦ by
    by_cases h : P d.1 n <;> simp [pick, h]
  refine ⟨DM, hDM_cnt, fun x hxA ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hdx : LipschitzFree.delta x ∈ closure D := hDsub ⟨x, hxA, rfl⟩
  obtain ⟨d, hdD, hxd⟩ := Metric.mem_closure_iff.mp hdx ((1 : ℝ) / (n + 1 : ℕ)) (by positivity)
  have hP : P d n := ⟨x, hxA, by simpa only [dist_comm] using hxd⟩
  refine ⟨hP.choose, mem_iUnion.mpr ⟨⟨d, hdD⟩, mem_iUnion.mpr ⟨n, by simp [pick, hP]⟩⟩, ?_⟩
  have hy_dist := hP.choose_spec.2
  rw [← LipschitzFree.dist_delta]
  calc dist (LipschitzFree.delta x) (LipschitzFree.delta hP.choose)
    _ ≤ dist (LipschitzFree.delta x) d + dist d (LipschitzFree.delta hP.choose) :=
      dist_triangle _ _ _
    _ = dist (LipschitzFree.delta x) d + dist (LipschitzFree.delta hP.choose) d := by
      rw [dist_comm d _]
    _ < (1 : ℝ) / (n + 1 : ℕ) + (1 : ℝ) / (n + 1 : ℕ) := add_lt_add hxd hy_dist
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa using hn) (by simpa using hn)
    _ = ε := add_halves ε

private lemma isLipschitz_choose_delta (S : ProjectionalSkeleton (LipschitzFree M (0 : M)) Γ)
    (hS : ∀ s : Γ, ∀ x : M, S.proj s (LipschitzFree.delta x) ∈
      Set.range (LipschitzFree.delta (M := M)))
    (s : Γ) : Metric.IsLipschitz (fun x : M ↦ (hS s x).choose) := by
  refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖S.proj s‖, norm_nonneg _, fun x y ↦ ?_⟩
  calc dist (hS s x).choose (hS s y).choose
    _ = ‖LipschitzFree.delta (hS s x).choose - LipschitzFree.delta (hS s y).choose‖ :=
      (LipschitzFree.norm_delta_sub _ _).symm
    _ = ‖S.proj s (LipschitzFree.delta x - LipschitzFree.delta y)‖ := by
      rw [(hS s x).choose_spec, (hS s y).choose_spec, map_sub]
    _ ≤ ‖S.proj s‖ * ‖LipschitzFree.delta x - LipschitzFree.delta y‖ := (S.proj s).le_opNorm _
    _ = ‖S.proj s‖ * dist x y := by rw [LipschitzFree.norm_delta_sub]

/-- **Descent of projectional skeletons preserving Dirac evaluations**: a `ProjectionalSkeleton`
on `LipschitzFree M (0 : M)` satisfying `S.proj s (delta x) ∈ Set.range delta` for all `s, x`
descends to a pointed `Metric.LipschitzRetractionalSkeleton` on `M`. -/
noncomputable def ProjectionalSkeleton.toLipschitzRetractionalSkeleton
    (S : ProjectionalSkeleton (LipschitzFree M (0 : M)) Γ)
    (hS : ∀ s : Γ, ∀ x : M, S.proj s (LipschitzFree.delta x) ∈
      Set.range (LipschitzFree.delta (M := M))) :
    Metric.LipschitzRetractionalSkeleton M Γ where
  retract s x := (hS s x).choose
  directed := S.directed
  isLipschitz := isLipschitz_choose_delta S hS
  idempotent s := funext fun x ↦ LipschitzFree.isometry_delta.injective (by
    dsimp only [Function.comp_apply]
    rw [(hS s _).choose_spec, (hS s x).choose_spec]
    exact S.proj_proj s (LipschitzFree.delta x))
  separable_range s := by
    have hsub : LipschitzFree.delta '' Set.range (fun x : M ↦ (hS s x).choose) ⊆
        Set.range (S.proj s) := by
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      rw [(hS s x).choose_spec]
      exact ⟨LipschitzFree.delta x, rfl⟩
    exact isSeparable_of_delta_image ((S.separable_range s).mono hsub)
  comp_le_left {s t} hst := funext fun x ↦ LipschitzFree.isometry_delta.injective (by
    dsimp only [Function.comp_apply]
    rw [(hS s (hS t x).choose).choose_spec, (hS t x).choose_spec, (hS s x).choose_spec]
    exact DFunLike.congr_fun (S.comp_le_left hst) (LipschitzFree.delta x))
  comp_le_right {s t} hst := funext fun x ↦ LipschitzFree.isometry_delta.injective (by
    dsimp only [Function.comp_apply]
    rw [(hS t (hS s x).choose).choose_spec, (hS s x).choose_spec]
    exact DFunLike.congr_fun (S.comp_le_right hst) (LipschitzFree.delta x))
  sigma_complete u hu := by
    obtain ⟨s, hs_lub, hs_range⟩ := S.sigma_complete u hu
    refine ⟨s, hs_lub, Subset.antisymm ?_ ?_⟩
    · let S_inf : Set M := closure (⋃ n, Set.range (fun x : M ↦ (hS (u n) x).choose))
      have h0_mem : (0 : M) ∈ S_inf := subset_closure (mem_iUnion.mpr ⟨0, 0,
        LipschitzFree.isometry_delta.injective (by
          rw [(hS (u 0) 0).choose_spec, LipschitzFree.delta_zero, map_zero])⟩)
      have hproj_sub : ∀ n, Set.range (S.proj (u n)) ⊆
          (LipschitzFree.subspace S_inf : Set (LipschitzFree M (0 : M))) := fun n ↦ by
        have hlift : S.proj (u n) =
            LipschitzFree.pointedMap (fun x : M ↦ (hS (u n) x).choose)
              (isLipschitz_choose_delta S hS (u n))
              (LipschitzFree.isometry_delta.injective (by
                rw [(hS (u n) 0).choose_spec, LipschitzFree.delta_zero, map_zero])) :=
          LipschitzFree.ext_delta fun x ↦ by
            rw [LipschitzFree.pointedMap_delta, (hS (u n) x).choose_spec]
        have hidem : ∀ x : M,
            (hS (u n) (hS (u n) x).choose).choose = (hS (u n) x).choose := fun x ↦
          LipschitzFree.isometry_delta.injective (by
            rw [(hS (u n) _).choose_spec, (hS (u n) x).choose_spec]
            exact S.proj_proj (u n) (LipschitzFree.delta x))
        rw [hlift, (LipschitzFree.pointedMap_range_eq_subspace _ _ hidem).2]
        exact Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono
          ((subset_iUnion (fun k ↦ Set.range (fun x : M ↦ (hS (u k) x).choose)) n).trans
            subset_closure)))
      have hPs_sub : Set.range (S.proj s) ⊆
          (LipschitzFree.subspace S_inf : Set (LipschitzFree M (0 : M))) := by
        rw [hs_range]
        exact closure_minimal (iUnion_subset hproj_sub) (LipschitzFree.isClosed_subspace S_inf)
      rintro _ ⟨x, rfl⟩
      have hx_fix : LipschitzFree.delta (hS s x).choose ∈ Set.range (S.proj s) := by
        rw [(hS s x).choose_spec]
        exact ⟨LipschitzFree.delta x, rfl⟩
      have hx_clos : (hS s x).choose ∈ closure S_inf :=
        (LipschitzFree.delta_mem_subspace_iff h0_mem).mp (hPs_sub hx_fix)
      simpa only [S_inf, closure_closure] using hx_clos
    · have hclosed_s : IsClosed (Set.range (fun x : M ↦ (hS s x).choose)) := by
        have heq : Set.range (fun x : M ↦ (hS s x).choose) =
            {x : M | (hS s x).choose = x} := Set.ext fun x ↦
          ⟨by rintro ⟨y, rfl⟩; exact LipschitzFree.isometry_delta.injective (by
            rw [(hS s _).choose_spec, (hS s y).choose_spec]
            exact S.proj_proj s (LipschitzFree.delta y)), fun hx ↦ ⟨x, hx⟩⟩
        exact heq ▸ isClosed_eq (isLipschitz_choose_delta S hS s).continuous continuous_id
      refine closure_minimal (iUnion_subset fun n ↦ ?_) hclosed_s
      rintro _ ⟨x, rfl⟩
      refine ⟨(hS (u n) x).choose, LipschitzFree.isometry_delta.injective ?_⟩
      rw [(hS s _).choose_spec, (hS (u n) x).choose_spec]
      exact DFunLike.congr_fun (S.comp_le_right (hs_lub.1 (mem_range_self n)))
        (LipschitzFree.delta x)
  iUnion_range := by
    refine eq_univ_iff_forall.mpr fun x ↦ mem_iUnion.mpr ?_
    have hcov : LipschitzFree.delta x ∈ ⋃ s : Γ, Set.range (S.proj s) := by
      rw [S.iUnion_range]
      trivial
    obtain ⟨s, μ, hμ⟩ := mem_iUnion.mp hcov
    refine ⟨s, x, LipschitzFree.isometry_delta.injective ?_⟩
    rw [(hS s x).choose_spec, ← hμ]
    exact S.proj_proj s μ

private lemma toLipschitzRetractionalSkeleton_retract_delta
    (S : ProjectionalSkeleton (LipschitzFree M (0 : M)) Γ)
    (hS : ∀ s : Γ, ∀ x : M, S.proj s (LipschitzFree.delta x) ∈
      Set.range (LipschitzFree.delta (M := M)))
    (s : Γ) (x : M) :
    LipschitzFree.delta ((S.toLipschitzRetractionalSkeleton hS).retract s x) =
      S.proj s (LipschitzFree.delta x) :=
  (hS s x).choose_spec

/-- Every descended retraction in `toLipschitzRetractionalSkeleton` fixes `0`. -/
theorem ProjectionalSkeleton.toLipschitzRetractionalSkeleton_zero
    (S : ProjectionalSkeleton (LipschitzFree M (0 : M)) Γ)
    (hS : ∀ s : Γ, ∀ x : M, S.proj s (LipschitzFree.delta x) ∈
      Set.range (LipschitzFree.delta (M := M)))
    (s : Γ) : (S.toLipschitzRetractionalSkeleton hS).retract s 0 = 0 :=
  LipschitzFree.isometry_delta.injective (by
    rw [toLipschitzRetractionalSkeleton_retract_delta, LipschitzFree.delta_zero, map_zero])

/-- `toLipschitzRetractionalSkeleton` preserves `r`-boundedness. -/
theorem ProjectionalSkeleton.toLipschitzRetractionalSkeleton_isBoundedBy
    (S : ProjectionalSkeleton (LipschitzFree M (0 : M)) Γ)
    (hS : ∀ s : Γ, ∀ x : M, S.proj s (LipschitzFree.delta x) ∈
      Set.range (LipschitzFree.delta (M := M)))
    {r : ℝ} (hb : S.IsBoundedBy r) :
    (S.toLipschitzRetractionalSkeleton hS).IsBoundedBy r := fun s ↦ by
  refine Metric.lipschitzSeminorm_le_of_forall ((norm_nonneg (S.proj s)).trans (hb s))
    fun x y ↦ ?_
  calc dist ((S.toLipschitzRetractionalSkeleton hS).retract s x)
        ((S.toLipschitzRetractionalSkeleton hS).retract s y)
    _ = ‖LipschitzFree.delta ((S.toLipschitzRetractionalSkeleton hS).retract s x) -
          LipschitzFree.delta ((S.toLipschitzRetractionalSkeleton hS).retract s y)‖ :=
      (LipschitzFree.norm_delta_sub _ _).symm
    _ = ‖S.proj s (LipschitzFree.delta x - LipschitzFree.delta y)‖ := by
      rw [toLipschitzRetractionalSkeleton_retract_delta,
        toLipschitzRetractionalSkeleton_retract_delta, map_sub]
    _ ≤ ‖S.proj s‖ * ‖LipschitzFree.delta x - LipschitzFree.delta y‖ := (S.proj s).le_opNorm _
    _ ≤ r * dist x y := by
      rw [LipschitzFree.norm_delta_sub]
      exact mul_le_mul_of_nonneg_right (hb s) dist_nonneg

/-- `toLipschitzRetractionalSkeleton` preserves commutativity. -/
theorem ProjectionalSkeleton.toLipschitzRetractionalSkeleton_isCommutative
    (S : ProjectionalSkeleton (LipschitzFree M (0 : M)) Γ)
    (hS : ∀ s : Γ, ∀ x : M, S.proj s (LipschitzFree.delta x) ∈
      Set.range (LipschitzFree.delta (M := M)))
    (hc : S.IsCommutative) :
    (S.toLipschitzRetractionalSkeleton hS).IsCommutative := fun s t ↦ funext fun x ↦
  LipschitzFree.isometry_delta.injective (by
    simp only [Function.comp_apply, toLipschitzRetractionalSkeleton_retract_delta]
    exact DFunLike.congr_fun (hc s t) (LipschitzFree.delta x))

end DescentSkeleton

end NormedSpace

/-! ### 4. Barycenter Retractions and the Hájek--Quilis Theorem -/

namespace LipschitzFree

/-- **Barycenter-induced Lipschitz retractions onto closed subspaces**: for a closed linear
subspace `Y` of a real Banach space `X`, any operator
`P : LipschitzFree X (0 : X) →L[ℝ] LipschitzFree X (0 : X)` with
`Set.range P ⊆ subspace (Y : Set X)` fixing `delta y` for all `y ∈ Y` induces a globally
Lipschitz retraction `R(x) = barycenter X (P (delta x))` of `X` onto `Y` with
`Metric.lipschitzSeminorm R ≤ ‖P‖`. -/
theorem retraction_of_proj_subspace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {Y : Submodule ℝ X} (hY : IsClosed (Y : Set X))
    {P : LipschitzFree X (0 : X) →L[ℝ] LipschitzFree X (0 : X)}
    (hPrange : Set.range P ⊆ (subspace (Y : Set X) : Set (LipschitzFree X (0 : X))))
    (hPfix : ∀ y ∈ Y, P (delta y) = delta y) :
    let R : X → X := fun x ↦ barycenter X (P (delta x))
    Metric.IsLipschitz R ∧ Metric.lipschitzSeminorm R ≤ ‖P‖ ∧ R 0 = 0 ∧
      (∀ x : X, R (R x) = R x) ∧ Set.range R = (Y : Set X) := by
  intro R
  have hmemY : ∀ x : X, R x ∈ Y := fun x ↦
    barycenter_mem_of_mem_subspace X hY (hPrange ⟨delta x, rfl⟩)
  have hfixY : ∀ y ∈ Y, R y = y := fun y hy ↦ by
    simp only [R, hPfix y hy, barycenter_delta]
  have hR_lip : Metric.IsLipschitz R := by
    refine Metric.isLipschitz_iff_exists_real.mpr ⟨‖P‖, norm_nonneg P, fun x y ↦ ?_⟩
    calc dist (R x) (R y)
      _ = ‖barycenter X (P (delta x - delta y))‖ := by
        rw [dist_eq_norm]
        simp only [R, ← map_sub]
      _ ≤ ‖barycenter X‖ * ‖P (delta x - delta y)‖ := (barycenter X).le_opNorm _
      _ ≤ 1 * (‖P‖ * ‖delta x - delta y‖) :=
        mul_le_mul (norm_barycenter_le X) (P.le_opNorm _) (norm_nonneg _) zero_le_one
      _ = ‖P‖ * dist x y := by rw [one_mul, norm_delta_sub]
  refine ⟨hR_lip, Metric.lipschitzSeminorm_le_of_forall (norm_nonneg P) fun x y ↦ ?_,
    hfixY 0 Y.zero_mem, fun x ↦ hfixY (R x) (hmemY x),
    Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact hmemY x) fun y hy ↦ ⟨y, hfixY y hy⟩⟩
  calc dist (R x) (R y)
    _ = ‖barycenter X (P (delta x - delta y))‖ := by
      rw [dist_eq_norm]
      simp only [R, ← map_sub]
    _ ≤ ‖barycenter X‖ * ‖P (delta x - delta y)‖ := (barycenter X).le_opNorm _
    _ ≤ 1 * (‖P‖ * ‖delta x - delta y‖) :=
      mul_le_mul (norm_barycenter_le X) (P.le_opNorm _) (norm_nonneg _) zero_le_one
    _ = ‖P‖ * dist x y := by rw [one_mul, norm_delta_sub]

end LipschitzFree

namespace NormedSpace

section HajekQuilis

private noncomputable def evalRatCombX {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (c : A →₀ ℚ) : X :=
  c.sum fun a q ↦ (q : ℝ) • (a : X)

private lemma evalRatCombX_add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (c₁ c₂ : A →₀ ℚ) :
    evalRatCombX (c₁ + c₂) = evalRatCombX c₁ + evalRatCombX c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])

private lemma evalRatCombX_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} : evalRatCombX (0 : A →₀ ℚ) = 0 := by simp [evalRatCombX]

private lemma evalRatCombX_single {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (a : A) (q : ℚ) :
    evalRatCombX (Finsupp.single a q) = (q : ℝ) • (a : X) := by simp [evalRatCombX]

private lemma evalRatCombX_finset_sum {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Set X} (s : Finset ι) (f : ι → A →₀ ℚ) :
    evalRatCombX (∑ i ∈ s, f i) = ∑ i ∈ s, evalRatCombX (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalRatCombX_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, evalRatCombX_add, ih, Finset.sum_insert ha]

private lemma dense_ratComb_span_closure {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : Set X) :
    ((Submodule.span ℝ A).topologicalClosure : Set X) ⊆
      closure (Set.range (evalRatCombX : (A →₀ ℚ) → X)) := by
  classical
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨z, hz_span, hz_dist⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hz_span
  have happrox : ∀ i : Fin n, ∃ q : ℚ, |f i - (q : ℝ)| * ‖(g i : X)‖ < ε / (2 * (n + 1 : ℕ)) :=
    fun i ↦ by
      have hpos : 0 < ε / (2 * (n + 1 : ℕ)) := by positivity
      by_cases hgi : ‖(g i : X)‖ = 0
      · exact ⟨0, by simpa [hgi] using hpos⟩
      · have hnp : 0 < ‖(g i : X)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgi)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (f i) (div_pos hpos hnp))
        have habs : |f i - (q : ℝ)| < ε / (2 * (n + 1 : ℕ)) / ‖(g i : X)‖ :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        exact ⟨q, (mul_lt_mul_of_pos_right habs hnp).trans_eq (div_mul_cancel₀ _ hnp.ne')⟩
  choose q hq using happrox
  refine ⟨evalRatCombX (∑ i : Fin n, Finsupp.single (g i) (q i)), mem_range_self _, ?_⟩
  simp only [evalRatCombX_finset_sum, evalRatCombX_single]
  have hdiff : ‖(∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖ < ε / 2 := by
    have hlt : (n : ℝ) < (n + 1 : ℕ) := by norm_cast; omega
    calc ‖(∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖
      _ = ‖∑ i : Fin n, (f i - (q i : ℝ)) • (g i : X)‖ := by
        rw [← Finset.sum_sub_distrib]
        exact congrArg norm (Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm)
      _ ≤ ∑ i : Fin n, |f i - (q i : ℝ)| * ‖(g i : X)‖ := (norm_sum_le _ _).trans_eq
        (Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ∑ _i : Fin n, (ε / (2 * (n + 1 : ℕ))) := Finset.sum_le_sum fun i _ ↦ (hq i).le
      _ = (n : ℝ) * (ε / (2 * (n + 1 : ℕ))) := by simp
      _ = ((n : ℝ) / (n + 1 : ℕ)) * (ε / 2) := by ring
      _ < 1 * (ε / 2) := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr hlt)
        (half_pos hε)
      _ = ε / 2 := one_mul _
  have hdist' : ‖y - ∑ i : Fin n, f i • (g i : X)‖ < ε / 2 := by simpa [dist_eq_norm] using hz_dist
  have htri : ‖y - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖ ≤ ‖y - ∑ i : Fin n, f i • (g i : X)‖ +
      ‖(∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X)‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (y - ∑ i : Fin n, f i • (g i : X))
      ((∑ i : Fin n, f i • (g i : X)) - ∑ i : Fin n, (q i : ℝ) • (g i : X))
  rw [dist_eq_norm]
  exact (htri.trans_lt (add_lt_add hdist' hdiff)).trans_eq (add_halves ε)

/-- **Hájek--Quilis theorem (linear superspace form)**: if `LipschitzFree X (0 : X)` is `r`-Plichko
(`0 < r`) for a real Banach space `X`, then every separable linear subspace `Y₀ ≤ X` is contained
in a closed separable linear subspace `Y ≤ X` admitting a globally Lipschitz retraction `R : X → X`
onto `Y` with `Metric.lipschitzSeminorm R ≤ r`. -/
theorem hasLipschitzSeparableRetractionWith_linear_of_isPlichkoWith_lipschitzFree
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {r : ℝ} (hr : 0 < r) (hpl : IsPlichkoWith r (LipschitzFree X (0 : X)))
    (Y₀ : Submodule ℝ X) (hY₀ : TopologicalSpace.IsSeparable (Y₀ : Set X)) :
    ∃ Y : Submodule ℝ X, IsClosed (Y : Set X) ∧ TopologicalSpace.IsSeparable (Y : Set X) ∧
      Y₀ ≤ Y ∧ ∃ R : X → X, Metric.IsLipschitz R ∧ Metric.lipschitzSeminorm R ≤ r ∧
        R ∘ R = R ∧ Set.range R = (Y : Set X) := by
  classical
  obtain ⟨Δ, N, hW⟩ := hpl
  have h_mu_fin : ∀ (μ : LipschitzFree X (0 : X)) (k : ℕ),
      ∃ F : Finset X, ∃ ν ∈ Submodule.span ℝ (LipschitzFree.delta '' (F : Set X)),
        dist μ ν < (1 : ℝ) / (k + 1 : ℕ) := fun μ k ↦ by
    have hmem : μ ∈ closure (Submodule.span ℝ (Set.range (LipschitzFree.delta (M := X))) :
        Set (LipschitzFree X (0 : X))) := by
      change μ ∈
        (Submodule.span ℝ (Set.range (LipschitzFree.delta (M := X)))).topologicalClosure
      rw [LipschitzFree.closure_span_range_delta]
      trivial
    obtain ⟨ν, hν_span, hν_dist⟩ := Metric.mem_closure_iff.mp hmem ((1 : ℝ) / (k + 1 : ℕ))
      (by positivity)
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hν_span
    refine ⟨c.support, ν, ?_, hν_dist⟩
    rw [← hc, Finsupp.sum]
    exact Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x, hx, rfl⟩)
  choose E hE_spec using h_mu_fin
  let A (μ : LipschitzFree X (0 : X)) : Set X := ⋃ k : ℕ, (E μ k : Set X)
  have hA_cnt : ∀ μ, (A μ).Countable := fun μ ↦
    countable_iUnion fun k ↦ (E μ k).finite_toSet.countable
  have h_mem_A : ∀ μ : LipschitzFree X (0 : X), μ ∈ LipschitzFree.subspace (A μ) := fun μ ↦ by
    rw [LipschitzFree.subspace_def]
    change μ ∈ closure (Submodule.span ℝ (LipschitzFree.delta '' A μ) :
      Set (LipschitzFree X (0 : X)))
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨ν, hν_span, hν_dist⟩ := hE_spec μ k
    refine ⟨ν, SetLike.mem_coe.mpr (Submodule.span_mono (image_mono (subset_iUnion
      (fun j ↦ (E μ j : Set X)) k)) hν_span), hν_dist.trans (by simpa using hk)⟩
  have h_x_fin : ∀ (x : X) (k : ℕ), ∃ D : Finset (LipschitzFree X (0 : X)),
      (↑D : Set (LipschitzFree X (0 : X))) ⊆ Δ ∧
      ∃ ν ∈ Submodule.span ℝ (D : Set (LipschitzFree X (0 : X))),
        dist (LipschitzFree.delta x) ν < (1 : ℝ) / (k + 1 : ℕ) := fun x k ↦ by
    have hmem : LipschitzFree.delta x ∈
        closure (Submodule.span ℝ Δ : Set (LipschitzFree X (0 : X))) := by
      change LipschitzFree.delta x ∈ (Submodule.span ℝ Δ).topologicalClosure
      rw [hW.1]
      trivial
    obtain ⟨ν, hν_span, hν_dist⟩ := Metric.mem_closure_iff.mp hmem ((1 : ℝ) / (k + 1 : ℕ))
      (by positivity)
    obtain ⟨m, fcoef, gvec, hsum⟩ := Submodule.mem_span_set'.mp hν_span
    refine ⟨Finset.univ.image (fun i : Fin m ↦ (gvec i : LipschitzFree X (0 : X))),
      fun _ hy ↦ ?_, ν, ?_, hν_dist⟩
    · rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact (gvec i).2
    · rw [← hsum]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  choose Dpt hDpt_sub hDpt_mem using h_x_fin
  let Bpt (x : X) : Set (LipschitzFree X (0 : X)) :=
    ⋃ k : ℕ, (Dpt x k : Set (LipschitzFree X (0 : X)))
  have hBpt_sub : ∀ x, Bpt x ⊆ Δ := fun x ↦ iUnion_subset fun k ↦ hDpt_sub x k
  have hBpt_cnt : ∀ x, (Bpt x).Countable := fun x ↦
    countable_iUnion fun k ↦ (Dpt x k).finite_toSet.countable
  have h_delta_mem : ∀ x,
      LipschitzFree.delta x ∈ (Submodule.span ℝ (Bpt x)).topologicalClosure :=
    fun x ↦ by
      change LipschitzFree.delta x ∈
        closure (Submodule.span ℝ (Bpt x) : Set (LipschitzFree X (0 : X)))
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨ν, hν_span, hν_dist⟩ := hDpt_mem x k
      refine ⟨ν, SetLike.mem_coe.mpr (Submodule.span_mono (subset_iUnion
        (fun j ↦ (Dpt x j : Set (LipschitzFree X (0 : X)))) k) hν_span),
        hν_dist.trans (by simpa using hk)⟩
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ := hY₀
  let qSpan (S : Set X) : Set (LipschitzFree X (0 : X)) :=
    ⋃ w ∈ Set.range (evalRatCombX : (S →₀ ℚ) → X), Bpt w
  have hqSpan_props : ∀ {S : Set X}, S.Countable →
      qSpan S ⊆ Δ ∧ (qSpan S).Countable := fun {S} hS ↦ by
    have _ : Countable S := hS.to_subtype
    have _ : Countable (S →₀ ℚ) := inferInstance
    exact ⟨iUnion₂_subset fun w _ ↦ hBpt_sub w,
      (countable_range (evalRatCombX : (S →₀ ℚ) → X)).biUnion fun w _ ↦ hBpt_cnt w⟩
  let B₀ : Set (LipschitzFree X (0 : X)) := qSpan D₀
  have hB₀_props := hqSpan_props hD₀_cnt
  let finStep (F : Finset (LipschitzFree X (0 : X))) : Set (LipschitzFree X (0 : X)) :=
    qSpan (D₀ ∪ ⋃ μ ∈ F, A μ)
  have hstep : ∀ F : Finset (LipschitzFree X (0 : X)),
      (↑F : Set (LipschitzFree X (0 : X))) ⊆ Δ → finStep F ⊆ Δ ∧ (finStep F).Countable :=
    fun F _ ↦ hqSpan_props
      (hD₀_cnt.union (F.finite_toSet.countable.biUnion fun μ _ ↦ hA_cnt μ))
  obtain ⟨B, C, -, hB_sub, hB_cnt, hB_step, -, -, hCsupp, hCnorm⟩ :=
    exists_plichko_closed_pair_of_finStep hW hr hB₀_props.1 hB₀_props.2 finStep hstep
  let genY : Set X := D₀ ∪ ⋃ μ ∈ B, A μ
  have hgenY_cnt : genY.Countable := hD₀_cnt.union (hB_cnt.biUnion fun μ _ ↦ hA_cnt μ)
  let Y : Submodule ℝ X := (Submodule.span ℝ genY).topologicalClosure
  have hY_closed : IsClosed (Y : Set X) := Submodule.isClosed_topologicalClosure _
  have hY_sep : TopologicalSpace.IsSeparable (Y : Set X) := by
    simpa only [Y, Submodule.topologicalClosure_coe] using hgenY_cnt.isSeparable.span.closure
  have hY₀Y : Y₀ ≤ Y := fun y hy ↦
    hY_closed.closure_subset_iff.mpr
      (fun d hd ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hd)))
      (hD₀_dense hy)
  have hSubY_eq :
      LipschitzFree.subspace (Y : Set X) = (Submodule.span ℝ B).topologicalClosure := by
    refine le_antisymm ?_ ?_
    · have hQ_sub : Set.range (evalRatCombX : (genY →₀ ℚ) → X) ⊆
          {x : X | LipschitzFree.delta x ∈
            ((Submodule.span ℝ B).topologicalClosure : Set (LipschitzFree X (0 : X)))} := by
        rintro _ ⟨c, rfl⟩
        let F : Finset (LipschitzFree X (0 : X)) := c.support.biUnion fun x ↦
          if hx : (x : X) ∈ D₀ then ∅ else {(mem_iUnion₂.mp (x.2.resolve_left hx)).choose}
        have hFB : (↑F : Set (LipschitzFree X (0 : X))) ⊆ B := by
          intro μ hμ
          rw [Finset.mem_coe, Finset.mem_biUnion] at hμ
          rcases hμ with ⟨x, _, hμx⟩
          by_cases hx : (x : X) ∈ D₀
          · simp [hx] at hμx
          · simp only [hx, ↓reduceDIte, Finset.mem_singleton] at hμx
            rw [hμx]
            exact (mem_iUnion₂.mp (x.2.resolve_left hx)).choose_spec.1
        have hx_in : ∀ x ∈ c.support, (x : X) ∈ D₀ ∪ ⋃ μ ∈ F, A μ := fun x hx_supp ↦ by
          by_cases hx : (x : X) ∈ D₀
          · exact Or.inl hx
          · right
            refine mem_iUnion₂.mpr ⟨(mem_iUnion₂.mp (x.2.resolve_left hx)).choose, ?_,
              (mem_iUnion₂.mp (x.2.resolve_left hx)).choose_spec.2⟩
            refine Finset.mem_biUnion.mpr ⟨x, hx_supp, ?_⟩
            simp [hx]
        let cF : ↥(D₀ ∪ ⋃ μ ∈ F, A μ) →₀ ℚ :=
          ∑ x ∈ c.support.attach,
            Finsupp.single ⟨(x.1 : X), hx_in x.1 x.2⟩ (c x.1)
        have h_eval_eq : evalRatCombX cF = evalRatCombX c := by
          rw [evalRatCombX_finset_sum]
          simp only [evalRatCombX_single]
          rw [Finset.sum_attach c.support fun x ↦ (c x : ℝ) • (x : X)]
          rfl
        have hw_Bpt : Bpt (evalRatCombX c) ⊆ B := by
          refine Subset.trans ?_ (hB_step F hFB)
          exact subset_biUnion_of_mem (u := fun w ↦ Bpt w) ⟨cF, h_eval_eq⟩
        exact Submodule.topologicalClosure_mono (Submodule.span_mono hw_Bpt)
          (h_delta_mem (evalRatCombX c))
      have hY_sub : (Y : Set X) ⊆
          {x : X | LipschitzFree.delta x ∈
            ((Submodule.span ℝ B).topologicalClosure : Set (LipschitzFree X (0 : X)))} :=
        (dense_ratComb_span_closure genY).trans (closure_minimal hQ_sub
          ((Submodule.span ℝ B).isClosed_topologicalClosure.preimage
            LipschitzFree.isometry_delta.continuous))
      exact Submodule.topologicalClosure_minimal _
        (Submodule.span_le.mpr fun _ ⟨x, hx, heq⟩ ↦ heq ▸ hY_sub hx)
        (Submodule.span ℝ B).isClosed_topologicalClosure
    · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun μ hμB ↦ ?_)
        (LipschitzFree.isClosed_subspace _)
      have hA_sub_Y : A μ ⊆ (Y : Set X) := fun x hx ↦
        Submodule.le_topologicalClosure _
          (Submodule.subset_span (Or.inr (mem_iUnion₂.mpr ⟨μ, hμB, hx⟩)))
      exact Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono hA_sub_Y))
        (h_mem_A μ)
  obtain ⟨P, hP_idem, hP_norm, hP_range, -, -, -⟩ :=
    exists_proj_of_plichko_closed_pair hW hr hB_sub hB_cnt hCsupp hCnorm
  have hP_sub : Set.range P ⊆
      (LipschitzFree.subspace (Y : Set X) : Set (LipschitzFree X (0 : X))) := by
    rw [hP_range, hSubY_eq]
  have hP_fix : ∀ y ∈ Y, P (LipschitzFree.delta y) = LipschitzFree.delta y := fun y hy ↦ by
    have hmemP : LipschitzFree.delta y ∈ Set.range P := by
      rw [hP_range, ← hSubY_eq]
      exact LipschitzFree.delta_mem_subspace hy
    rcases hmemP with ⟨ν, hν_eq⟩
    rw [← hν_eq]
    exact DFunLike.congr_fun hP_idem ν
  let R : X → X := fun x ↦ LipschitzFree.barycenter X (P (LipschitzFree.delta x))
  have hret := LipschitzFree.retraction_of_proj_subspace hY_closed hP_sub hP_fix
  dsimp only at hret
  obtain ⟨hR_lip, hR_norm, -, hR_idem, hR_range⟩ := hret
  exact ⟨Y, hY_closed, hY_sep, hY₀Y, R, hR_lip, hR_norm.trans hP_norm, funext hR_idem, hR_range⟩

/-- **Hájek--Quilis theorem (`r`-LSRP)**: if `LipschitzFree X (0 : X)` is `r`-Plichko (`0 < r`) for
a real Banach space `X`, then `X` has the `r`-Lipschitz Separable Retractional Property. -/
theorem hasLipschitzSeparableRetractionWith_of_isPlichkoWith_lipschitzFree
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {r : ℝ} (hr : 0 < r) (hpl : IsPlichkoWith r (LipschitzFree X (0 : X))) :
    Metric.HasLipschitzSeparableRetractionWith r X := by
  intro S₀ hS₀
  obtain ⟨Y, -, hY_sep, hY₀Y, R, hR_lip, hR_norm, hR_idem, hR_range⟩ :=
    hasLipschitzSeparableRetractionWith_linear_of_isPlichkoWith_lipschitzFree hr hpl
      (Submodule.span ℝ S₀) hS₀.span
  refine ⟨R, hR_lip, hR_norm, hR_idem, hR_range ▸ hY_sep, ?_⟩
  rw [hR_range]
  exact Submodule.subset_span.trans hY₀Y

/-- Concrete Hájek--Quilis witness on `ℝ`: since `LipschitzFree ℝ (0 : ℝ)` is separable and hence
`1`-Plichko, `ℝ` satisfies `1`-LSRP. -/
theorem hasLipschitzSeparableRetractionWith_one_of_lipschitzFree_real :
    Metric.HasLipschitzSeparableRetractionWith 1 ℝ := by
  have hfree_sep : TopologicalSpace.SeparableSpace (LipschitzFree ℝ (0 : ℝ)) := by
    have hsub : LipschitzFree.subspace (Set.univ : Set ℝ) = ⊤ := by
      rw [LipschitzFree.subspace_def, Set.image_univ, LipschitzFree.closure_span_range_delta]
    have hsep_top : TopologicalSpace.IsSeparable
        ((⊤ : Submodule ℝ (LipschitzFree ℝ (0 : ℝ))) : Set (LipschitzFree ℝ (0 : ℝ))) := by
      rw [← hsub]
      exact LipschitzFree.isSeparable_subspace_of_isSeparable
        (TopologicalSpace.IsSeparable.of_separableSpace _)
    obtain ⟨D, hDcnt, hDdense⟩ := hsep_top
    exact ⟨⟨D, hDcnt, fun x ↦ hDdense trivial⟩⟩
  exact hasLipschitzSeparableRetractionWith_of_isPlichkoWith_lipschitzFree one_pos
    (isPlichkoWith_one_of_separableSpace (X := LipschitzFree ℝ (0 : ℝ)))

end HajekQuilis

end NormedSpace
