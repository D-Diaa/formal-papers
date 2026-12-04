module

public import PaperLib.Analysis.Normed.WeaklyCompactGenerated.Basic

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.SetTheory.Cardinal.Ordinal
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Topological Density Character and Projective Resolutions of the Identity

This module develops the topological density character of topological and Banach sequence spaces,
the Orihuela–Valdivia / Lindenstrauss norm-one projection construction, and the existence of a
Projective Resolution of the Identity (PRI) on every non-separable weakly compactly generated (WCG)
Banach space over `[RCLike 𝕜]`.

## Main declarations

* `PaperLib.TopologicalSpace.densityCharacter`,
  `PaperLib.TopologicalSpace.exists_dense_card_eq_densityCharacter`,
  `PaperLib.TopologicalSpace.densityCharacter_le_of_dense`,
  `PaperLib.TopologicalSpace.densityCharacter_le_iff`,
  `PaperLib.TopologicalSpace.densityCharacter_le_mk`,
  `PaperLib.TopologicalSpace.separableSpace_iff_densityCharacter_le_aleph0`,
  `PaperLib.TopologicalSpace.aleph0_le_densityCharacter`,
  `PaperLib.TopologicalSpace.lift_densityCharacter_le_of_denseRange`,
  `PaperLib.TopologicalSpace.densityCharacter_le_of_denseRange`,
  `PaperLib.TopologicalSpace.densityCharacter_subtype_le`,
  `PaperLib.Submodule.densityCharacter_le`,
  `PaperLib.Submodule.densityCharacter_quotient_le`.
* `PaperLib.ZeroAtInftyContinuousMap.lift_densityCharacter_le`,
  `PaperLib.ZeroAtInftyContinuousMap.densityCharacter_le`,
  `PaperLib.ZeroAtInftyContinuousMap.lift_densityCharacter_eq`,
  `PaperLib.ZeroAtInftyContinuousMap.densityCharacter_eq`,
  `PaperLib.lp.lift_densityCharacter_eq`, `PaperLib.lp.densityCharacter_eq`.
* `PaperLib.NormedSpace.exists_norm_one_projection_of_isCompact_toWeakSpace`,
  `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.exists_norm_one_projection`.
* `PaperLib.NormedSpace.IsProjectiveResolution`,
  `PaperLib.NormedSpace.isProjectiveResolution_iff`,
  `PaperLib.NormedSpace.IsProjectiveResolution.succ_sub_comp_self`,
  `PaperLib.NormedSpace.IsProjectiveResolution.succ_sub_comp_succ_sub_eq_zero`,
  `PaperLib.NormedSpace.IsProjectiveResolution.norm_succ_sub_le_two`,
  `PaperLib.NormedSpace.IsProjectiveResolution.densityCharacter_range_succ_sub_le`,
  `PaperLib.NormedSpace.IsProjectiveResolution.finite_norm_sub_ge`,
  `PaperLib.NormedSpace.IsProjectiveResolution.eq_zero_of_forall_succ_sub_eq_zero`,
  `PaperLib.NormedSpace.IsProjectiveResolution.topologicalClosure_eq_top_of_range_succ_sub_le`.
* `PaperLib.NormedSpace.IsWeaklyCompactlyGenerated.exists_isProjectiveResolution`,
  `PaperLib.ZeroAtInftyContinuousMap.exists_isProjectiveResolution_Iio_omega_one`,
  `PaperLib.lp.exists_isProjectiveResolution_two_Iio_omega_one`.
-/

public section

open Filter Function Metric Set Topology TopologicalSpace
open scoped Cardinal ENNReal Ordinal Pointwise ZeroAtInfty

universe u v

namespace PaperLib

/-! ### Part 1: Topological Density Character -/

namespace TopologicalSpace

/-- The *topological density character* of `X` is the least cardinality `#s` of a dense subset. -/
noncomputable def densityCharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ s : Set X, Dense s ∧ #s = κ}

/-- Every topological space `X` admits a dense subset `s : Set X` with `#s = densityCharacter X`. -/
theorem exists_dense_card_eq_densityCharacter (X : Type u) [TopologicalSpace X] :
    ∃ s : Set X, Dense s ∧ #s = densityCharacter X :=
  csInf_mem (s := {κ : Cardinal.{u} | ∃ s : Set X, Dense s ∧ #s = κ})
    ⟨#(Set.univ : Set X), Set.univ, dense_univ, rfl⟩

/-- Any dense subset `s` of `X` has cardinality at least `densityCharacter X`. -/
theorem densityCharacter_le_of_dense {X : Type u} [TopologicalSpace X] {s : Set X}
    (hs : Dense s) : densityCharacter X ≤ #s := csInf_le' ⟨s, hs, rfl⟩

theorem densityCharacter_le_iff {X : Type u} [TopologicalSpace X] {κ : Cardinal.{u}} :
    densityCharacter X ≤ κ ↔ ∃ s : Set X, Dense s ∧ #s ≤ κ :=
  ⟨fun h ↦ let ⟨s, hs, hc⟩ := exists_dense_card_eq_densityCharacter X; ⟨s, hs, hc.le.trans h⟩,
    fun ⟨_, hs, hc⟩ ↦ (densityCharacter_le_of_dense hs).trans hc⟩

/-- The density character of `X` never exceeds `#X`. -/
theorem densityCharacter_le_mk (X : Type u) [TopologicalSpace X] : densityCharacter X ≤ #X :=
  (densityCharacter_le_of_dense dense_univ).trans_eq Cardinal.mk_univ

/-- A topological space `X` is separable if and only if `densityCharacter X ≤ ℵ₀`. -/
theorem separableSpace_iff_densityCharacter_le_aleph0 (X : Type u) [TopologicalSpace X] :
    SeparableSpace X ↔ densityCharacter X ≤ Cardinal.aleph0 := by
  rw [densityCharacter_le_iff]
  refine ⟨fun _ ↦ ?_, fun ⟨s, hs_dense, hs_le⟩ ↦ ?_⟩
  · obtain ⟨s, hs_cnt, hs_dense⟩ := _root_.TopologicalSpace.exists_countable_dense X
    have : Countable s := hs_cnt.to_subtype; exact ⟨s, hs_dense, Cardinal.mk_le_aleph0⟩
  · have : Countable s := Cardinal.mk_le_aleph0_iff.mp hs_le
    exact ⟨⟨s, Set.countable_coe_iff.mp inferInstance, hs_dense⟩⟩

/-- Every infinite `T₁` topological space satisfies `ℵ₀ ≤ densityCharacter X`. -/
theorem aleph0_le_densityCharacter (X : Type u) [TopologicalSpace X] [T1Space X] [Infinite X] :
    Cardinal.aleph0 ≤ densityCharacter X := by
  obtain ⟨s, hs_dense, hs_card⟩ := exists_dense_card_eq_densityCharacter X
  rw [← hs_card]; by_contra! hlt
  have hfin : s.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hlt)
  exact (Set.infinite_univ (α := X)).not_finite
    ((hfin.isClosed.closure_eq ▸ hs_dense.closure_eq) ▸ hfin)

/-- Continuous maps with dense range do not increase universe-lifted density character. -/
theorem lift_densityCharacter_le_of_denseRange {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf_cont : Continuous f) (hf_dense : DenseRange f) :
    Cardinal.lift.{u} (densityCharacter Y) ≤ Cardinal.lift.{v} (densityCharacter X) := by
  obtain ⟨s, hs_dense, hs_card⟩ := exists_dense_card_eq_densityCharacter X
  have hsurj : Surjective (fun x : s ↦ (⟨f x.1, x.1, x.2, rfl⟩ : f '' s)) := by
    rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  exact (Cardinal.lift_le.mpr (densityCharacter_le_of_dense
    (hf_dense.dense_image hf_cont hs_dense))).trans
    ((Cardinal.lift_mk_le_lift_mk_of_surjective hsurj).trans_eq (by rw [hs_card]))

/-- Same-universe form of `lift_densityCharacter_le_of_denseRange`. -/
theorem densityCharacter_le_of_denseRange {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hf_cont : Continuous f) (hf_dense : DenseRange f) :
    densityCharacter Y ≤ densityCharacter X := by
  simpa using lift_densityCharacter_le_of_denseRange hf_cont hf_dense

/-- Every subset `A : Set X` of a pseudometric space `X` satisfies
`densityCharacter A ≤ densityCharacter X`. -/
theorem densityCharacter_subtype_le {X : Type u} [PseudoMetricSpace X] (A : Set X) :
    densityCharacter A ≤ densityCharacter X := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact (densityCharacter_le_mk _).trans (by simp)
  obtain ⟨D, hD_dense, hD_card⟩ := exists_dense_card_eq_densityCharacter X
  rcases lt_or_ge #D Cardinal.aleph0 with hfin | hinf
  · have hD_fin : D.Finite := Set.finite_coe_iff.mp (Cardinal.lt_aleph0_iff_finite.mp hfin)
    let pick : D → A := fun u ↦
      if h : ∃ a : A, dist a.1 u.1 = 0 then Classical.choose h else ⟨hAne.some, hAne.some_mem⟩
    have h_dense : Dense (Set.range pick) := fun a ↦ by
      rw [Metric.mem_closure_iff]; intro ε hε
      choose u hu using fun k : ℕ ↦
        Metric.mem_closure_iff.mp (hD_dense a.1) ((k : ℝ) + 1)⁻¹ (by positivity)
      have : Finite D := hD_fin.to_subtype
      obtain ⟨d, hd_inf⟩ := Finite.exists_infinite_fiber (fun k : ℕ ↦ (⟨u k, (hu k).1⟩ : D))
      have hd_set_inf : ((fun k : ℕ ↦ (⟨u k, (hu k).1⟩ : D)) ⁻¹' {d}).Infinite :=
        Set.infinite_coe_iff.mp hd_inf
      have hdist0 : dist a.1 d.1 = 0 := by
        refine le_antisymm ?_ dist_nonneg
        by_contra! hpos
        obtain ⟨N, hN⟩ := exists_nat_gt (dist a.1 d.1)⁻¹
        obtain ⟨k, hk_mem, hk_ge⟩ := hd_set_inf.exists_gt N
        have hk_eq : u k = d.1 := congrArg Subtype.val hk_mem
        have hlt : ((k : ℝ) + 1)⁻¹ < dist a.1 d.1 :=
          (inv_lt_comm₀ (by positivity) hpos).mpr
            (hN.trans (by exact_mod_cast Nat.lt_succ_of_lt hk_ge))
        exact (hk_eq ▸ (hu k).2).not_gt hlt
      have hex : ∃ b : A, dist b.1 d.1 = 0 := ⟨a, hdist0⟩
      have hb0 : dist (pick d).1 d.1 = 0 := by
        simp only [pick, hex, ↓reduceDIte]; exact Classical.choose_spec hex
      refine ⟨pick d, Set.mem_range_self d, ?_⟩
      have hd_eq : dist a (pick d) = 0 := le_antisymm
        ((Subtype.dist_eq a (pick d)).trans_le
          ((dist_triangle a.1 d.1 (pick d).1).trans_eq (by rw [hdist0, dist_comm, hb0]; simp)))
        dist_nonneg
      rwa [hd_eq]
    exact (densityCharacter_le_of_dense h_dense).trans (Cardinal.mk_range_le.trans_eq hD_card)
  · let pick : D × ℕ → A := fun p ↦
      if h : ∃ a : A, dist a.1 p.1.1 < ((p.2 : ℝ) + 1)⁻¹ then Classical.choose h
      else ⟨hAne.some, hAne.some_mem⟩
    have h_dense : Dense (Set.range pick) := fun a ↦ by
      rw [Metric.mem_closure_iff]; intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_gt ((ε / 2)⁻¹)
      have hm_lt : 2 * ((m : ℝ) + 1)⁻¹ < ε := by
        have hlt1 : ((m : ℝ) + 1)⁻¹ < ε / 2 :=
          (inv_lt_comm₀ (by positivity) (half_pos hε)).mpr (hm.trans (by linarith))
        linarith
      obtain ⟨u, huD, hau⟩ := Metric.mem_closure_iff.mp (hD_dense a.1)
        ((m : ℝ) + 1)⁻¹ (by positivity)
      have hex : ∃ b : A, dist b.1 u < ((m : ℝ) + 1)⁻¹ := ⟨a, hau⟩
      have hbu : dist (pick (⟨u, huD⟩, m)).1 u < ((m : ℝ) + 1)⁻¹ := by
        simp only [pick, hex, ↓reduceDIte]; exact Classical.choose_spec hex
      refine ⟨pick (⟨u, huD⟩, m), Set.mem_range_self _, ?_⟩
      rw [Subtype.dist_eq]
      calc dist a.1 (pick (⟨u, huD⟩, m)).1
          ≤ dist a.1 u + dist u (pick (⟨u, huD⟩, m)).1 := dist_triangle _ _ _
        _ = dist a.1 u + dist (pick (⟨u, huD⟩, m)).1 u := by rw [dist_comm u]
        _ < ((m : ℝ) + 1)⁻¹ + ((m : ℝ) + 1)⁻¹ := add_lt_add hau hbu
        _ = 2 * ((m : ℝ) + 1)⁻¹ := by ring
        _ < ε := hm_lt
    have hprod : #(D × ℕ) ≤ #D := by
      rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact (mul_le_mul' le_rfl hinf).trans_eq (Cardinal.mul_eq_self hinf)
    exact (densityCharacter_le_of_dense h_dense).trans
      (Cardinal.mk_range_le.trans (hprod.trans_eq hD_card))

end TopologicalSpace

namespace Submodule

/-- Every submodule `Y` of a pseudometric module `X` satisfies
`densityCharacter Y ≤ densityCharacter X`. -/
theorem densityCharacter_le {R : Type*} {X : Type u} [Semiring R] [AddCommMonoid X] [Module R X]
    [PseudoMetricSpace X] (Y : Submodule R X) :
    TopologicalSpace.densityCharacter Y ≤ TopologicalSpace.densityCharacter X :=
  TopologicalSpace.densityCharacter_subtype_le (Y : Set X)

/-- Passing to the quotient `X ⧸ Y` by a submodule `Y` does not increase density character. -/
theorem densityCharacter_quotient_le {R : Type*} {X : Type u} [Ring R]
    [AddCommGroup X] [Module R X] [TopologicalSpace X] (Y : Submodule R X) :
    TopologicalSpace.densityCharacter (X ⧸ Y) ≤ TopologicalSpace.densityCharacter X :=
  TopologicalSpace.densityCharacter_le_of_denseRange Y.continuous_mkQ Y.mkQ_surjective.denseRange

end Submodule

section SpanAndSeparationHelpers

private def qLinearComb {𝕜 : Type*} {X : Type u} [Semiring 𝕜] [AddCommMonoid X] [Module 𝕜 X]
    (qSeq : ℕ → 𝕜) (S : Set X) : Set X :=
  Set.range fun L : List (S × ℕ) ↦ (L.map fun p ↦ qSeq p.2 • p.1.1).sum

private lemma subset_qLinearComb {𝕜 : Type*} {X : Type u} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] {qSeq : ℕ → 𝕜} (hq0 : qSeq 0 = 1) (S : Set X) : S ⊆ qLinearComb qSeq S :=
  fun x hx ↦ ⟨[(⟨x, hx⟩, 0)], by simp [hq0]⟩

private lemma add_mem_qLinearComb {𝕜 : Type*} {X : Type u} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] {qSeq : ℕ → 𝕜} {S : Set X} {x y : X}
    (hx : x ∈ qLinearComb qSeq S) (hy : y ∈ qLinearComb qSeq S) : x + y ∈ qLinearComb qSeq S := by
  obtain ⟨L₁, rfl⟩ := hx; obtain ⟨L₂, rfl⟩ := hy
  exact ⟨L₁ ++ L₂, by dsimp; rw [List.map_append, List.sum_append]⟩

private lemma span_subset_closure_qLinearComb {𝕜 : Type*} {X : Type u} [Semiring 𝕜]
    [TopologicalSpace 𝕜] [AddCommMonoid X] [TopologicalSpace X] [ContinuousAdd X]
    [Module 𝕜 X] [ContinuousSMul 𝕜 X] {qSeq : ℕ → 𝕜} (hq : DenseRange qSeq) (S : Set X) :
    (_root_.Submodule.span 𝕜 S : Set X) ⊆ closure (qLinearComb qSeq S) := by
  let M : Submodule 𝕜 X :=
    { carrier := {x : X | ∀ c : 𝕜, c • x ∈ closure (qLinearComb qSeq S)}
      zero_mem' := fun c ↦ by rw [smul_zero]; exact subset_closure ⟨[], rfl⟩
      add_mem' := fun {x y} hx hy c ↦ by
        rw [smul_add, mem_closure_iff_nhds]; intro U hU
        obtain ⟨V₁, hV₁, V₂, hV₂, hprod⟩ := mem_nhds_prod_iff.mp (continuous_add.continuousAt hU)
        obtain ⟨u, huV, huQ⟩ := mem_closure_iff_nhds.mp (hx c) V₁ hV₁
        obtain ⟨v, hvV, hvQ⟩ := mem_closure_iff_nhds.mp (hy c) V₂ hV₂
        exact ⟨u + v, hprod (mk_mem_prod huV hvV), add_mem_qLinearComb huQ hvQ⟩
      smul_mem' := fun a x hx c ↦ by rw [← mul_smul]; exact hx (c * a) }
  have hSM : S ⊆ (M : Set X) := fun s hs c ↦ by
    rw [mem_closure_iff_nhds]; intro U hU
    have hcs : Continuous (fun a : 𝕜 ↦ a • s) := continuous_id.smul continuous_const
    obtain ⟨k, hk⟩ := hq.exists_mem_open isOpen_interior
      ⟨c, mem_interior_iff_mem_nhds.mpr (hcs.continuousAt hU)⟩
    have hkU : qSeq k • s ∈ U := @interior_subset _ _ ((fun a : 𝕜 ↦ a • s) ⁻¹' U) _ hk
    exact ⟨qSeq k • s, hkU, ⟨[(⟨s, hs⟩, k)], by simp⟩⟩
  exact fun x hx ↦ by simpa using _root_.Submodule.span_le.mpr hSM hx (1 : 𝕜)

private lemma mk_qLinearComb_le {𝕜 : Type*} {X : Type u} [Semiring 𝕜] [AddCommMonoid X]
    [Module 𝕜 X] (qSeq : ℕ → 𝕜) (S : Set X) : #(qLinearComb qSeq S) ≤ max Cardinal.aleph0 #S := by
  let κ : Cardinal.{u} := max Cardinal.aleph0 #S
  have hκ : Cardinal.aleph0 ≤ κ := le_max_left _ _
  have hprod : #(S × ℕ) ≤ κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (mul_le_mul' (le_max_right _ _) hκ).trans_eq (Cardinal.mul_eq_self hκ)
  exact Cardinal.mk_range_le.trans ((Cardinal.mk_list_le_max (S × ℕ)).trans (max_le hκ hprod))

private lemma exists_unit_dense_seq (𝕜 : Type*) [TopologicalSpace 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] [One 𝕜] :
    ∃ qSeq : ℕ → 𝕜, qSeq 0 = 1 ∧ DenseRange qSeq := by
  have : Nonempty 𝕜 := ⟨1⟩
  obtain ⟨q₀, hq₀⟩ := _root_.TopologicalSpace.exists_dense_seq 𝕜
  refine ⟨fun n ↦ Nat.casesOn n 1 q₀, rfl, hq₀.mono ?_⟩; rintro _ ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩

private lemma densityCharacter_submodule_le_of_subset_closure
    {R : Type*} {X : Type u} [Semiring R] [AddCommMonoid X] [Module R X] [TopologicalSpace X]
    (Y : Submodule R X) {D : Set X} (hDY : D ⊆ (Y : Set X)) (hcl : (Y : Set X) ⊆ closure D) :
    TopologicalSpace.densityCharacter Y ≤ #D := by
  let DY : Set Y := {y : Y | y.1 ∈ D}
  have hdense : Dense DY := fun y ↦ by
    rw [_root_.mem_closure_iff]; intro U hU hyU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨x, hxV, hxD⟩ := _root_.mem_closure_iff.mp (hcl y.2) V hV hyU
    exact ⟨⟨x, hDY hxD⟩, hxV, hxD⟩
  exact (TopologicalSpace.densityCharacter_le_of_dense hdense).trans
    (Cardinal.mk_le_of_injective (f := fun z : DY ↦ (⟨z.1.1, z.2⟩ : D))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : D ↦ u.1) h)))

private lemma lift_densityCharacter_eq_of_dense_span_one_sep
    {𝕜 : Type v} [NontriviallyNormedField 𝕜] [TopologicalSpace.SeparableSpace 𝕜]
    {Γ : Type u} [Infinite Γ] {X : Type (max u v)}
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {e : Γ → X}
    (hdense_span : Dense (_root_.Submodule.span 𝕜 (Set.range e) : Set X))
    (hsep : ∀ γ₁ γ₂, γ₁ ≠ γ₂ → (1 : ℝ) ≤ dist (e γ₁) (e γ₂)) :
    TopologicalSpace.densityCharacter X = Cardinal.lift.{v} #Γ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨qSeq, _, hq⟩ := exists_unit_dense_seq 𝕜
    have hdense : Dense (qLinearComb qSeq (Set.range e)) :=
      dense_closure.mp (hdense_span.mono (span_subset_closure_qLinearComb hq (Set.range e)))
    have hS : #(Set.range e) ≤ Cardinal.lift.{v} #Γ := by
      have h := Cardinal.mk_range_le_lift (f := e)
      rwa [Cardinal.lift_id'.{u, max u v}, Cardinal.lift_umax.{u, v}] at h
    exact (TopologicalSpace.densityCharacter_le_of_dense hdense).trans
      ((mk_qLinearComb_le qSeq _).trans (max_le (by simp) hS))
  · obtain ⟨s, hs_dense, hs_card⟩ := TopologicalSpace.exists_dense_card_eq_densityCharacter X
    choose f hf using fun γ : Γ ↦ Metric.mem_closure_iff.mp (hs_dense (e γ)) (1 / 2) (by norm_num)
    have hfinj : Injective (fun γ : Γ ↦ (⟨f γ, (hf γ).1⟩ : s)) := fun γ₁ γ₂ hfg ↦ by
      by_contra hne; have heq : f γ₁ = f γ₂ := congrArg Subtype.val hfg
      have hlt : dist (e γ₁) (e γ₂) < 1 :=
        calc dist (e γ₁) (e γ₂)
            ≤ dist (e γ₁) (f γ₁) + dist (f γ₁) (e γ₂) := dist_triangle _ _ _
          _ = dist (e γ₁) (f γ₁) + dist (e γ₂) (f γ₂) := by rw [heq, dist_comm (f γ₂)]
          _ < 1 / 2 + 1 / 2 := add_lt_add (hf γ₁).2 (hf γ₂).2
          _ = 1 := by norm_num
      exact hlt.not_ge (hsep γ₁ γ₂ hne)
    have hlow := Cardinal.lift_mk_le_lift_mk_of_injective hfinj
    rwa [hs_card, Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, max u v}] at hlow

end SpanAndSeparationHelpers

namespace ZeroAtInftyContinuousMap

open _root_.ZeroAtInftyContinuousMap

/-- For any infinite discrete index space `Γ` and separable nontrivially normed field `𝕜`,
`densityCharacter C₀(Γ, 𝕜) = Cardinal.lift #Γ`. -/
theorem lift_densityCharacter_eq {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] (Γ : Type u)
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Infinite Γ] :
    TopologicalSpace.densityCharacter C₀(Γ, 𝕜) = Cardinal.lift.{v} #Γ := by
  classical
  refine lift_densityCharacter_eq_of_dense_span_one_sep dense_span_single_one fun γ₁ γ₂ hne ↦ ?_
  rw [dist_eq_norm]
  have heval : ‖(single γ₁ (1 : 𝕜) - single γ₂ (1 : 𝕜)) γ₁‖ = 1 := by
    simp [single_eq_same, single_eq_of_ne hne]
  exact heval ▸ norm_coe_le_norm (single γ₁ (1 : 𝕜) - single γ₂ (1 : 𝕜)) γ₁

/-- For any infinite discrete index space `Γ` and separable nontrivially normed field `𝕜`,
`densityCharacter C₀(Γ, 𝕜) ≤ Cardinal.lift #Γ`. -/
theorem lift_densityCharacter_le {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] (Γ : Type u)
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Infinite Γ] :
    TopologicalSpace.densityCharacter C₀(Γ, 𝕜) ≤ Cardinal.lift.{v} #Γ :=
  (lift_densityCharacter_eq (𝕜 := 𝕜) Γ).le

/-- For a separable nontrivially normed field `𝕜 : Type` (such as `ℝ` or `ℂ`) and infinite discrete
`Γ`, `densityCharacter C₀(Γ, 𝕜) = #Γ`. -/
theorem densityCharacter_eq {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] (Γ : Type u)
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Infinite Γ] :
    TopologicalSpace.densityCharacter C₀(Γ, 𝕜) = #Γ := by
  simpa using lift_densityCharacter_eq (𝕜 := 𝕜) Γ

/-- For a separable nontrivially normed field `𝕜 : Type` (such as `ℝ` or `ℂ`) and infinite discrete
`Γ`, `densityCharacter C₀(Γ, 𝕜) ≤ #Γ`. -/
theorem densityCharacter_le {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] (Γ : Type u)
    [TopologicalSpace Γ] [DiscreteTopology Γ] [Infinite Γ] :
    TopologicalSpace.densityCharacter C₀(Γ, 𝕜) ≤ #Γ := (densityCharacter_eq (𝕜 := 𝕜) Γ).le

end ZeroAtInftyContinuousMap

namespace lp

/-- For any infinite index type `Γ`, `1 ≤ p < ∞`, and separable nontrivially normed field `𝕜`,
`densityCharacter (lp (fun _ : Γ ↦ 𝕜) p) = Cardinal.lift #Γ`. -/
theorem lift_densityCharacter_eq {𝕜 : Type v} [NontriviallyNormedField 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] (Γ : Type u) [Infinite Γ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TopologicalSpace.densityCharacter (_root_.lp (fun _ : Γ ↦ 𝕜) p) = Cardinal.lift.{v} #Γ := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  let e : Γ → _root_.lp (fun _ : Γ ↦ 𝕜) p := fun γ ↦ _root_.lp.single p γ (1 : 𝕜)
  have hspan :
      Dense (_root_.Submodule.span 𝕜 (Set.range e) : Set (_root_.lp (fun _ : Γ ↦ 𝕜) p)) :=
    fun f ↦ by
      refine mem_closure_of_tendsto (_root_.lp.hasSum_single hp f) <|
        Filter.Eventually.of_forall fun s ↦ _root_.Submodule.sum_mem _ fun γ _ ↦ ?_
      have hsmul : _root_.lp.single p γ (f γ) = f γ • e γ := by
        ext j; simp [e, _root_.lp.single_apply, Pi.single_apply]
      exact hsmul ▸
        _root_.Submodule.smul_mem _ _ (_root_.Submodule.subset_span (Set.mem_range_self γ))
  refine lift_densityCharacter_eq_of_dense_span_one_sep hspan fun γ₁ γ₂ hne ↦ ?_
  rw [dist_eq_norm]
  have heval : ‖(e γ₁ - e γ₂) γ₁‖ = 1 := by simp [e, _root_.lp.single_apply, hne]
  exact heval ▸ _root_.lp.norm_apply_le_norm hp0 (e γ₁ - e γ₂) γ₁

/-- For a separable nontrivially normed field `𝕜 : Type` (such as `ℝ` or `ℂ`), infinite `Γ`, and
`1 ≤ p < ∞`, `densityCharacter (lp (fun _ : Γ ↦ 𝕜) p) = #Γ`. -/
theorem densityCharacter_eq {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [TopologicalSpace.SeparableSpace 𝕜] (Γ : Type u) [Infinite Γ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    TopologicalSpace.densityCharacter (_root_.lp (fun _ : Γ ↦ 𝕜) p) = #Γ := by
  simpa using lift_densityCharacter_eq (𝕜 := 𝕜) Γ hp

end lp

/-! ### Part 2: Orihuela–Valdivia / Lindenstrauss Norm-One Projection Construction -/

namespace NormedSpace

section NormOneProjectionHelpers

private lemma isClosed_toWeakSpace_submodule {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (Y : Submodule 𝕜 X) (hY : IsClosed (Y : Set X)) :
    IsClosed (toWeakSpace 𝕜 X '' (Y : Set X)) := by
  let : NormedSpace ℝ X := _root_.NormedSpace.restrictScalars ℝ 𝕜 X
  have : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X
  have hconv : Convex ℝ (Y : Set X) := (Y.restrictScalars ℝ).convex
  rw [← hY.closure_eq, hconv.toWeakSpace_closure 𝕜]; exact isClosed_closure

private lemma mem_inter_add_annihilator_of_approx {𝕜 X : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {W : Set X}
    (hW_comp : IsCompact (toWeakSpace 𝕜 X '' W)) (Y : Submodule 𝕜 X) (hY : IsClosed (Y : Set X))
    (F : Set (StrongDual 𝕜 X)) {w : X} (happrox : ∀ (S : Finset F) {ε : ℝ}, 0 < ε →
      ∃ u ∈ W ∩ (Y : Set X), ∀ f ∈ S, ‖f.1 u - f.1 w‖ ≤ ε) :
    w ∈ (W ∩ (Y : Set X)) + {z : X | ∀ f ∈ F, f z = 0} := by
  classical
  let K : Set (WeakSpace 𝕜 X) := toWeakSpace 𝕜 X '' W
  have : CompactSpace K := isCompact_iff_compactSpace.mp hW_comp
  let C : Finset F × ℕ → Set K := fun p ↦
    (Subtype.val ⁻¹' (toWeakSpace 𝕜 X '' (Y : Set X))) ∩
      ⋂ f ∈ p.1, {z : K | ‖f.1 ((toWeakSpace 𝕜 X).symm z.1) - f.1 w‖ ≤ ((p.2 : ℝ) + 1)⁻¹}
  have hC_closed : ∀ p : Finset F × ℕ, IsClosed (C p) := fun ⟨S, k⟩ ↦
    ((isClosed_toWeakSpace_submodule Y hY).preimage continuous_subtype_val).inter <|
      isClosed_biInter fun f _ ↦ isClosed_le
        ((((WeakBilin.eval_continuous (topDualPairing 𝕜 X).flip f.1).comp
          continuous_subtype_val).sub continuous_const).norm) continuous_const
  have hinv_mono : ∀ {a b : ℕ}, a ≤ b → ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ := fun {a b} hab ↦ by
    refine inv_anti₀ (by positivity) ?_
    have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab; linarith
  have hC_dir : Directed (· ⊇ ·) C := by
    rintro ⟨S₁, k₁⟩ ⟨S₂, k₂⟩
    refine ⟨(S₁ ∪ S₂, max k₁ k₂), ?_, ?_⟩ <;>
      rintro z ⟨hzY, hzS⟩ <;> refine ⟨hzY, Set.mem_iInter₂.mpr fun f hf ↦ ?_⟩
    · exact (Set.mem_iInter₂.mp hzS f (Finset.mem_union_left S₂ hf)).trans
        (hinv_mono (le_max_left k₁ k₂))
    · exact (Set.mem_iInter₂.mp hzS f (Finset.mem_union_right S₁ hf)).trans
        (hinv_mono (le_max_right k₁ k₂))
  have hC_ne : ∀ p : Finset F × ℕ, (C p).Nonempty := fun ⟨S, k⟩ ↦ by
    obtain ⟨u, ⟨huW, huY⟩, huS⟩ := happrox S (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)
    exact ⟨⟨toWeakSpace 𝕜 X u, mem_image_of_mem _ huW⟩, mem_image_of_mem _ huY,
      Set.mem_iInter₂.mpr fun f hf ↦ by simpa using huS f hf⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    hC_dir hC_ne (fun p ↦ (hC_closed p).isCompact) hC_closed
  let y : X := (toWeakSpace 𝕜 X).symm z.1
  have hyW : y ∈ W := by obtain ⟨u, huW, hu_eq⟩ := z.2; simpa [y, ← hu_eq] using huW
  have hyY : y ∈ Y := by
    obtain ⟨u, huY, hu_eq⟩ := (Set.mem_iInter.mp hz (∅, 0)).1; simpa [y, ← hu_eq] using huY
  have hker : ∀ f ∈ F, f (w - y) = 0 := fun f hf ↦ by
    have hbound : ∀ k : ℕ, ‖f y - f w‖ ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      have hzk := Set.mem_iInter₂.mp (Set.mem_iInter.mp hz ({⟨f, hf⟩}, k)).2
        ⟨f, hf⟩ (Finset.mem_singleton_self _)
      simpa [y] using hzk
    have hzero : ‖f y - f w‖ ≤ 0 := by
      by_contra! hpos; obtain ⟨k, hk⟩ := exists_nat_gt (‖f y - f w‖⁻¹)
      exact (hbound k).not_gt ((inv_lt_comm₀ (by positivity) hpos).mpr (hk.trans (by linarith)))
    simp [map_sub, sub_eq_zero.mp (norm_le_zero_iff.mp hzero)]
  exact ⟨y, ⟨hyW, hyY⟩, w - y, hker, add_sub_cancel y w⟩

private lemma one_norm_transfer {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] {g : StrongDual 𝕜 X} (hgn : ‖g‖ ≤ 1)
    {y u : X} {δ ε : ℝ} (hgu : ‖u‖ - δ ≤ ‖g u‖) (hyu : ‖y - u‖ < δ) (h3δ : 3 * δ ≤ ε) :
    ‖y‖ - ε ≤ ‖g y‖ := by
  have hdiff : ‖g u - g y‖ ≤ ‖y - u‖ :=
    calc ‖g u - g y‖ = ‖g (u - y)‖ := by rw [← map_sub]
      _ ≤ ‖g‖ * ‖u - y‖ := g.le_opNorm (u - y)
      _ ≤ 1 * ‖u - y‖ := mul_le_mul_of_nonneg_right hgn (norm_nonneg _)
      _ = ‖y - u‖ := by rw [one_mul, norm_sub_rev]
  have htri1 : ‖y‖ ≤ ‖y - u‖ + ‖u‖ := by simpa [sub_add_cancel] using norm_add_le (y - u) u
  have htri2 : ‖g u‖ ≤ ‖g u - g y‖ + ‖g y‖ := by
    simpa [sub_add_cancel] using norm_add_le (g u - g y) (g y)
  linarith

private def dualAnnihilatorSubmodule {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X] (F : Set (StrongDual 𝕜 X)) :
    Submodule 𝕜 X := ⨅ f ∈ F, LinearMap.ker (f : X →ₗ[𝕜] 𝕜)

private lemma mem_dualAnnihilatorSubmodule_iff {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X] {F : Set (StrongDual 𝕜 X)} {x : X} :
    x ∈ dualAnnihilatorSubmodule F ↔ ∀ f ∈ F, f x = 0 := by simp [dualAnnihilatorSubmodule]

private lemma isClosed_dualAnnihilatorSubmodule {𝕜 X : Type*} [Semiring 𝕜] [TopologicalSpace 𝕜]
    [T1Space 𝕜] [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X] (F : Set (StrongDual 𝕜 X)) :
    IsClosed (dualAnnihilatorSubmodule F : Set X) := by
  have hset : (dualAnnihilatorSubmodule F : Set X) = ⋂ f ∈ F, {x : X | f x = 0} := by
    ext x; simp [mem_dualAnnihilatorSubmodule_iff]
  exact hset ▸ isClosed_biInter fun f _ ↦ f.isClosed_ker

private structure ValidProjPair {𝕜 : Type v} [RCLike 𝕜] {X : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (W : Set X) (Y : Submodule 𝕜 X) (F : Set (StrongDual 𝕜 X)) : Prop where
  isClosed_sub : IsClosed (Y : Set X)
  one_norms : ∀ y ∈ Y, ∀ {ε : ℝ}, 0 < ε → ∃ g ∈ F, ‖g‖ ≤ 1 ∧ ‖y‖ - ε ≤ ‖g y‖
  decomp_W : W ⊆ (W ∩ (Y : Set X)) + (dualAnnihilatorSubmodule F : Set X)

section AlgebraicAnalyticPreComplete

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma ValidProjPair.norm_le_add {W : Set X} {Y : Submodule 𝕜 X}
    {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F)
    {y z : X} (hy : y ∈ Y) (hz : z ∈ dualAnnihilatorSubmodule F) : ‖y‖ ≤ ‖y + z‖ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨g, hgF, hgn, hgy⟩ := h.one_norms y hy hε
  have hgz : g z = 0 := mem_dualAnnihilatorSubmodule_iff.mp hz g hgF
  have hbound : ‖g y‖ ≤ ‖y + z‖ :=
    calc ‖g y‖ = ‖g (y + z)‖ := by rw [map_add, hgz, add_zero]
      _ ≤ ‖g‖ * ‖y + z‖ := g.le_opNorm (y + z)
      _ ≤ 1 * ‖y + z‖ := mul_le_mul_of_nonneg_right hgn (norm_nonneg _)
      _ = ‖y + z‖ := one_mul _
  linarith

private lemma ValidProjPair.denseRange_coprod {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F) :
    DenseRange ((Y.subtype).coprod (dualAnnihilatorSubmodule F).subtype) := by
  let e := (Y.subtype).coprod (dualAnnihilatorSubmodule F).subtype
  have hW_sub : W ⊆ (LinearMap.range e : Set X) := fun w hw ↦ by
    obtain ⟨y, ⟨_, hyY⟩, z, hzN, rfl⟩ := h.decomp_W hw; exact ⟨(⟨y, hyY⟩, ⟨z, hzN⟩), rfl⟩
  exact _root_.Submodule.dense_iff_topologicalClosure_eq_top.mpr <|
    top_unique (hW_span ▸
      _root_.Submodule.topologicalClosure_mono (_root_.Submodule.span_le.mpr hW_sub))

end AlgebraicAnalyticPreComplete

section AlgebraicAnalyticCriterion

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

private noncomputable def ValidProjPair.proj {W : Set X}
    (_hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F) : X →L[𝕜] X :=
  have : CompleteSpace Y := h.isClosed_sub.completeSpace_coe
  Y.subtypeL.comp ((LinearMap.fst 𝕜 Y (dualAnnihilatorSubmodule F)).extendOfNorm
    ((Y.subtype).coprod (dualAnnihilatorSubmodule F).subtype))

private lemma ValidProjPair.proj_add_eq {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F)
    {y z : X} (hy : y ∈ Y) (hz : z ∈ dualAnnihilatorSubmodule F) :
    h.proj hW_span (y + z) = y := by
  have : CompleteSpace Y := h.isClosed_sub.completeSpace_coe
  have hnorm : ∀ p : Y × dualAnnihilatorSubmodule F,
      ‖LinearMap.fst 𝕜 Y (dualAnnihilatorSubmodule F) p‖ ≤
        1 * ‖(Y.subtype).coprod (dualAnnihilatorSubmodule F).subtype p‖ :=
    fun p ↦ by simpa using h.norm_le_add p.1.2 p.2.2
  exact congrArg Subtype.val
    (LinearMap.extendOfNorm_eq (h.denseRange_coprod hW_span) ⟨1, hnorm⟩ (⟨y, hy⟩, ⟨z, hz⟩))

private lemma ValidProjPair.proj_mem {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F) (x : X) :
    h.proj hW_span x ∈ Y := by
  have : CompleteSpace Y := h.isClosed_sub.completeSpace_coe
  exact (((LinearMap.fst 𝕜 Y (dualAnnihilatorSubmodule F)).extendOfNorm
    ((Y.subtype).coprod (dualAnnihilatorSubmodule F).subtype)) x).2

private lemma ValidProjPair.proj_eq_self_of_mem {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F)
    {y : X} (hy : y ∈ Y) : h.proj hW_span y = y := by
  simpa using h.proj_add_eq hW_span hy (dualAnnihilatorSubmodule F).zero_mem

private lemma ValidProjPair.norm_proj_le_one {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F) :
    ‖h.proj hW_span‖ ≤ 1 := by
  have : CompleteSpace Y := h.isClosed_sub.completeSpace_coe
  have hnorm : ∀ p : Y × dualAnnihilatorSubmodule F,
      ‖LinearMap.fst 𝕜 Y (dualAnnihilatorSubmodule F) p‖ ≤
        1 * ‖(Y.subtype).coprod (dualAnnihilatorSubmodule F).subtype p‖ :=
    fun p ↦ by simpa using h.norm_le_add p.1.2 p.2.2
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    LinearMap.norm_extendOfNorm_apply_le (h.denseRange_coprod hW_span) 1 hnorm x

private lemma ValidProjPair.sub_proj_mem_annihilator {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F) (x : X) :
    x - h.proj hW_span x ∈ dualAnnihilatorSubmodule F := by
  have hcl : IsClosed {u : X | u - h.proj hW_span u ∈ dualAnnihilatorSubmodule F} :=
    (isClosed_dualAnnihilatorSubmodule F).preimage (continuous_id.sub (h.proj hW_span).continuous)
  refine (h.denseRange_coprod hW_span).induction ?_ hcl x
  rintro _ ⟨⟨y, z⟩, rfl⟩
  change (y.1 + z.1) - h.proj hW_span (y.1 + z.1) ∈ dualAnnihilatorSubmodule F
  rw [h.proj_add_eq hW_span y.2 z.2, add_sub_cancel_left]; exact z.2

private lemma ValidProjPair.range_proj {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y : Submodule 𝕜 X} {F : Set (StrongDual 𝕜 X)} (h : ValidProjPair W Y F) :
    LinearMap.range (h.proj hW_span : X →ₗ[𝕜] X) = Y :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact h.proj_mem hW_span x)
    fun y hy ↦ ⟨y, h.proj_eq_self_of_mem hW_span hy⟩

private lemma ValidProjPair.comp_of_mono {W : Set X}
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤)
    {Y₁ Y₂ : Submodule 𝕜 X} {F₁ F₂ : Set (StrongDual 𝕜 X)}
    (h₁ : ValidProjPair W Y₁ F₁) (h₂ : ValidProjPair W Y₂ F₂) (hY : Y₁ ≤ Y₂) (hF : F₁ ⊆ F₂) :
    (h₂.proj hW_span).comp (h₁.proj hW_span) = h₁.proj hW_span ∧
      (h₁.proj hW_span).comp (h₂.proj hW_span) = h₁.proj hW_span := by
  refine ⟨ContinuousLinearMap.ext fun x ↦
    h₂.proj_eq_self_of_mem hW_span (hY (h₁.proj_mem hW_span x)),
    ContinuousLinearMap.ext fun x ↦ ?_⟩
  have hz : x - h₂.proj hW_span x ∈ dualAnnihilatorSubmodule F₁ :=
    mem_dualAnnihilatorSubmodule_iff.mpr fun f hf ↦
      mem_dualAnnihilatorSubmodule_iff.mp (h₂.sub_proj_mem_annihilator hW_span x) f (hF hf)
  have h0 : h₁.proj hW_span (x - h₂.proj hW_span x) = 0 := by
    simpa using h₁.proj_add_eq hW_span Y₁.zero_mem hz
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

end AlgebraicAnalyticCriterion

section NatChainClosureStep

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma exists_seq_in_W_approx_list {W : Set X} (hW : W.Nonempty)
    (L : List (StrongDual 𝕜 X)) :
    ∃ c : ℕ → X, (∀ k, c k ∈ W) ∧
      ∀ w ∈ W, ∀ {ε : ℝ}, 0 < ε → ∃ k, ∀ i : Fin L.length, ‖L[i] (c k) - L[i] w‖ ≤ ε := by
  have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  let Φ : X → (Fin L.length → 𝕜) := fun x i ↦ L[i] x
  let T : Set (Fin L.length → 𝕜) := Φ '' W
  obtain ⟨w₀, hw₀⟩ := hW
  have : Nonempty T := ⟨⟨Φ w₀, w₀, hw₀, rfl⟩⟩
  obtain ⟨s, hs_dense⟩ := _root_.TopologicalSpace.exists_dense_seq T
  choose c hcW hcΦ using fun k : ℕ ↦ (s k).2
  refine ⟨c, hcW, fun w hw {ε} hε ↦ ?_⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := Metric.mem_closure_iff.mp (hs_dense ⟨Φ w, w, hw, rfl⟩) ε hε
  have hnorm : ‖Φ (c k) - Φ w‖ < ε := by
    rw [← dist_eq_norm, dist_comm]; simpa [Subtype.dist_eq, hcΦ k] using hk
  exact ⟨k, fun i ↦ (norm_le_pi_norm (Φ (c k) - Φ w) i).trans hnorm.le⟩

private noncomputable def natStep (W : Set X) (hW : W.Nonempty) (qSeq : ℕ → 𝕜)
    (AF : Set X × Set (StrongDual 𝕜 X)) : Set X × Set (StrongDual 𝕜 X) :=
  let cFn : List AF.2 → ℕ → X := fun L ↦
    Classical.choose (exists_seq_in_W_approx_list hW (L.map Subtype.val))
  let D : Set X := qLinearComb qSeq (AF.1 ∪ Set.range (fun p : List AF.2 × ℕ ↦ cFn p.1 p.2))
  (D, AF.2 ∪ Set.range (fun d : D ↦ Classical.choose (exists_dual_vector'' 𝕜 d.1)))

private noncomputable def omegaClosure (W : Set X) (hW : W.Nonempty) (qSeq : ℕ → 𝕜)
    (A₀ : Set X) (F₀ : Set (StrongDual 𝕜 X)) : Set X × Set (StrongDual 𝕜 X) :=
  let chain : ℕ → Set X × Set (StrongDual 𝕜 X) :=
    Nat.rec (A₀, F₀) (fun _ AF ↦ natStep W hW qSeq AF)
  (⋃ n : ℕ, (chain (n + 1)).1, ⋃ n : ℕ, (chain n).2)

private lemma omegaClosure_subset {W : Set X} (hW : W.Nonempty) {qSeq : ℕ → 𝕜} (hq0 : qSeq 0 = 1)
    (A₀ : Set X) (F₀ : Set (StrongDual 𝕜 X)) :
    A₀ ⊆ (omegaClosure W hW qSeq A₀ F₀).1 ∧ F₀ ⊆ (omegaClosure W hW qSeq A₀ F₀).2 := by
  let chain : ℕ → Set X × Set (StrongDual 𝕜 X) :=
    Nat.rec (A₀, F₀) (fun _ AF ↦ natStep W hW qSeq AF)
  exact ⟨(Set.subset_union_left.trans (subset_qLinearComb hq0 _)).trans
    (Set.subset_iUnion (fun n : ℕ ↦ (chain (n + 1)).1) 0),
    Set.subset_iUnion (fun n : ℕ ↦ (chain n).2) 0⟩

private lemma natStep_card_le {W : Set X} (hW : W.Nonempty) (qSeq : ℕ → 𝕜)
    {AF : Set X × Set (StrongDual 𝕜 X)} {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hA : #AF.1 ≤ κ) (hF : #AF.2 ≤ Cardinal.lift.{v} κ) :
    #(natStep W hW qSeq AF).1 ≤ κ ∧ #(natStep W hW qSeq AF).2 ≤ Cardinal.lift.{v} κ := by
  let cFn : List AF.2 → ℕ → X := fun L ↦
    Classical.choose (exists_seq_in_W_approx_list hW (L.map Subtype.val))
  let B : Set X := Set.range (fun p : List AF.2 × ℕ ↦ cFn p.1 p.2)
  let D : Set X := qLinearComb qSeq (AF.1 ∪ B)
  let gFn : D → StrongDual 𝕜 X := fun d ↦ Classical.choose (exists_dual_vector'' 𝕜 d.1)
  have hκ_lift : Cardinal.aleph0 ≤ Cardinal.lift.{v} κ := by simpa using hκ
  have hProdF : #(List AF.2 × ℕ) ≤ Cardinal.lift.{v} κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (mul_le_mul' ((Cardinal.mk_list_le_max AF.2).trans (max_le hκ_lift hF)) hκ_lift).trans_eq
      (Cardinal.mul_eq_self hκ_lift)
  have hB : #B ≤ κ := by
    rw [← Cardinal.lift_le.{v}]
    have hr := Cardinal.mk_range_le_lift (f := fun p : List AF.2 × ℕ ↦ cFn p.1 p.2)
    rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, max u v}] at hr; exact hr.trans hProdF
  have hA' : #(AF.1 ∪ B : Set X) ≤ κ :=
    (Cardinal.mk_union_le AF.1 B).trans ((add_le_add hA hB).trans_eq (Cardinal.add_eq_self hκ))
  have hD : #D ≤ κ := (mk_qLinearComb_le qSeq (AF.1 ∪ B)).trans (max_le hκ hA')
  have hG : #(Set.range gFn) ≤ Cardinal.lift.{v} κ := by
    have hr := Cardinal.mk_range_le_lift (f := gFn)
    rw [Cardinal.lift_id'.{u, max u v}, Cardinal.lift_umax.{u, v}] at hr
    exact hr.trans (Cardinal.lift_le.mpr hD)
  exact ⟨hD, (Cardinal.mk_union_le AF.2 (Set.range gFn)).trans
    ((add_le_add hF hG).trans_eq (Cardinal.add_eq_self hκ_lift))⟩

private lemma omegaClosure_spec {W : Set X} (hW : W.Nonempty)
    (hW_comp : IsCompact (toWeakSpace 𝕜 X '' W)) {qSeq : ℕ → 𝕜} (hq0 : qSeq 0 = 1)
    (hq : DenseRange qSeq) {A₀ : Set X} {F₀ : Set (StrongDual 𝕜 X)} {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hA₀ : #A₀ ≤ κ) (hF₀ : #F₀ ≤ Cardinal.lift.{v} κ) :
    let DF := omegaClosure W hW qSeq A₀ F₀
    let Y := (_root_.Submodule.span 𝕜 DF.1).topologicalClosure
    #DF.1 ≤ κ ∧ #DF.2 ≤ Cardinal.lift.{v} κ ∧
      DF.1 ⊆ (Y : Set X) ∧ (Y : Set X) ⊆ closure DF.1 ∧ ValidProjPair W Y DF.2 := by
  classical
  let chain : ℕ → Set X × Set (StrongDual 𝕜 X) :=
    Nat.rec (A₀, F₀) (fun _ AF ↦ natStep W hW qSeq AF)
  let D : Set X := ⋃ n : ℕ, (chain (n + 1)).1
  let F : Set (StrongDual 𝕜 X) := ⋃ n : ℕ, (chain n).2
  let Y : Submodule 𝕜 X := (_root_.Submodule.span 𝕜 D).topologicalClosure
  change #D ≤ κ ∧ #F ≤ Cardinal.lift.{v} κ ∧ D ⊆ (Y : Set X) ∧ (Y : Set X) ⊆ closure D ∧
    ValidProjPair W Y F
  have hmono_A : Monotone (fun n ↦ (chain n).1) := monotone_nat_of_le_succ fun _ ↦
    Set.subset_union_left.trans (subset_qLinearComb hq0 _)
  have hmono_F : Monotone (fun n ↦ (chain n).2) :=
    monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left
  have hcard : ∀ n : ℕ, #(chain n).1 ≤ κ ∧ #(chain n).2 ≤ Cardinal.lift.{v} κ := fun n ↦ by
    induction n with
    | zero => exact ⟨hA₀, hF₀⟩
    | succ _ ih => exact natStep_card_le hW qSeq hκ ih.1 ih.2
  have hD_card : #D ≤ κ := by
    have hu := Cardinal.mk_iUnion_le_lift (fun n : ℕ ↦ (chain (n + 1)).1)
    simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero] at hu
    exact hu.trans ((mul_le_mul' hκ (ciSup_le fun n ↦ (hcard (n + 1)).1)).trans_eq
      (Cardinal.mul_eq_self hκ))
  have hF_card : #F ≤ Cardinal.lift.{v} κ := by
    have hκ_lift : Cardinal.aleph0 ≤ Cardinal.lift.{v} κ := by simpa using hκ
    have hu := Cardinal.mk_iUnion_le_lift (fun n : ℕ ↦ (chain n).2)
    simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero] at hu
    exact hu.trans ((mul_le_mul' hκ_lift (ciSup_le fun n ↦ (hcard n).2)).trans_eq
      (Cardinal.mul_eq_self hκ_lift))
  have hDY : D ⊆ (Y : Set X) :=
    (_root_.Submodule.subset_span (R := 𝕜) (s := D)).trans
      (_root_.Submodule.le_topologicalClosure _)
  have hD_add : ∀ {x y : X}, x ∈ D → y ∈ D → x + y ∈ D := fun hx hy ↦ by
    obtain ⟨n₁, hx₁⟩ := Set.mem_iUnion.mp hx; obtain ⟨n₂, hy₂⟩ := Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨max n₁ n₂, add_mem_qLinearComb
      (hmono_A (Nat.add_le_add_right (le_max_left _ _) 1) hx₁)
      (hmono_A (Nat.add_le_add_right (le_max_right _ _) 1) hy₂)⟩
  have hqD_sub : qLinearComb qSeq D ⊆ D := by
    rintro _ ⟨L, rfl⟩; induction L with
    | nil => exact Set.mem_iUnion.mpr ⟨0, ⟨[], rfl⟩⟩
    | cons hd _ ih =>
      obtain ⟨n, hdn⟩ := Set.mem_iUnion.mp hd.1.2
      exact hD_add
        (Set.mem_iUnion.mpr ⟨n + 1, ⟨[(⟨hd.1.1, Set.mem_union_left _ hdn⟩, hd.2)], by simp⟩⟩) ih
  have hY_cl : (Y : Set X) ⊆ closure D := by
    rw [_root_.Submodule.topologicalClosure_coe]
    exact closure_minimal
      ((span_subset_closure_qLinearComb hq D).trans (closure_mono hqD_sub)) isClosed_closure
  have hone_norms : ∀ y ∈ Y, ∀ {ε : ℝ}, 0 < ε → ∃ g ∈ F, ‖g‖ ≤ 1 ∧ ‖y‖ - ε ≤ ‖g y‖ := by
    intro y hy ε hε
    obtain ⟨d, hdD, hyd⟩ := Metric.mem_closure_iff.mp (hY_cl hy) (ε / 3) (by positivity)
    obtain ⟨n, hdn⟩ := Set.mem_iUnion.mp hdD
    have hg_spec := Classical.choose_spec (exists_dual_vector'' 𝕜 d)
    have hgd : ‖d‖ - ε / 3 ≤ ‖Classical.choose (exists_dual_vector'' 𝕜 d) d‖ := by
      have heq : ‖Classical.choose (exists_dual_vector'' 𝕜 d) d‖ = ‖d‖ := by
        rw [hg_spec.2, RCLike.norm_ofReal, abs_norm]
      linarith
    exact ⟨_, Set.mem_iUnion.mpr ⟨n + 1, Set.mem_union_right _ ⟨⟨d, hdn⟩, rfl⟩⟩, hg_spec.1,
      one_norm_transfer hg_spec.1 hgd (by simpa [dist_eq_norm] using hyd) (by linarith)⟩
  have hdecomp : W ⊆ (W ∩ (Y : Set X)) + (dualAnnihilatorSubmodule F : Set X) := fun w hw ↦ by
    have hmem_eq : (dualAnnihilatorSubmodule F : Set X) = {z : X | ∀ f ∈ F, f z = 0} := by
      ext z; exact mem_dualAnnihilatorSubmodule_iff
    rw [hmem_eq]
    refine mem_inter_add_annihilator_of_approx hW_comp Y
      (_root_.Submodule.isClosed_topologicalClosure _) F fun S {ε} hε ↦ ?_
    let idxFn : F → ℕ := fun f ↦ Classical.choose (Set.mem_iUnion.mp f.2)
    let N : ℕ := S.sup idxFn
    have hSN : ∀ f ∈ S, f.1 ∈ (chain N).2 := fun f hf ↦
      hmono_F (Finset.le_sup hf) (Classical.choose_spec (Set.mem_iUnion.mp f.2))
    let L : List (chain N).2 := S.attach.toList.map fun f ↦ ⟨f.1.1, hSN f.1 f.2⟩
    let cSpec := exists_seq_in_W_approx_list hW (L.map Subtype.val)
    obtain ⟨k, hk⟩ := (Classical.choose_spec cSpec).2 w hw hε
    let u : X := Classical.choose cSpec k
    have huD : u ∈ D := Set.mem_iUnion.mpr ⟨N,
      subset_qLinearComb hq0 _ (Set.mem_union_right _ ⟨(L, k), rfl⟩)⟩
    refine ⟨u, ⟨(Classical.choose_spec cSpec).1 k, hDY huD⟩, fun f hf ↦ ?_⟩
    have hf_mem : (⟨f.1, hSN f hf⟩ : (chain N).2) ∈ L := by
      simp only [L, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
      exact ⟨⟨f, hf⟩, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hf_mem
    let idx : Fin (L.map Subtype.val).length := ⟨(i : ℕ), by simp⟩
    have hstep : ‖(L.map Subtype.val)[idx] u - (L.map Subtype.val)[idx] w‖ ≤ ε := hk idx
    have hval : (L.map Subtype.val)[idx] = f.1 := by
      change (L.map Subtype.val)[(i : ℕ)] = f.1
      rw [List.getElem_map]; exact congrArg Subtype.val hi
    rwa [hval] at hstep
  exact ⟨hD_card, hF_card, hDY, hY_cl,
    ⟨_root_.Submodule.isClosed_topologicalClosure _, hone_norms, hdecomp⟩⟩

end NatChainClosureStep

end NormOneProjectionHelpers

/-- **Orihuela–Valdivia / Lindenstrauss norm-one projection lemma** for an explicit weakly compact
generating set `W`: given an infinite cardinal `κ` and seed sets `A₀ ⊆ X` (`#A₀ ≤ κ`) and
`F₀ ⊆ X*` (`#F₀ ≤ lift κ`), there exists a norm-one continuous linear projection `P : X →L[𝕜] X`
fixing `A₀`, preserving `F₀` under right composition, mapping `W` into `W`, and having range
density character at most `κ`. -/
theorem exists_norm_one_projection_of_isCompact_toWeakSpace
    {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {W : Set X} (hW_comp : IsCompact (toWeakSpace 𝕜 X '' W))
    (hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤) {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (A₀ : Set X) (hA₀ : #A₀ ≤ κ)
    (F₀ : Set (StrongDual 𝕜 X)) (hF₀ : #F₀ ≤ Cardinal.lift.{v} κ) :
    ∃ P : X →L[𝕜] X,
      ‖P‖ ≤ 1 ∧ P.comp P = P ∧ (∀ x ∈ A₀, P x = x) ∧ (∀ f ∈ F₀, f.comp P = f) ∧
        P '' W ⊆ W ∧
        TopologicalSpace.densityCharacter (LinearMap.range (P : X →ₗ[𝕜] X)) ≤ κ := by
  rcases W.eq_empty_or_nonempty with rfl | hW_ne
  · have hzero : ∀ x : X, x = 0 := fun x ↦ by
      have hx : x ∈ ((_root_.Submodule.span 𝕜 (∅ : Set X)).topologicalClosure : Set X) := by
        rw [hW_span]; trivial
      rw [_root_.Submodule.topologicalClosure_coe, _root_.Submodule.span_empty,
        _root_.Submodule.bot_coe, isClosed_singleton.closure_eq] at hx
      exact Set.mem_singleton_iff.mp hx
    have : Subsingleton X := ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
    refine ⟨0, by simp, by simp, fun x _ ↦ (hzero x).symm,
      fun f _ ↦ ContinuousLinearMap.ext fun x ↦ by simp [hzero x], by simp,
      (TopologicalSpace.densityCharacter_le_mk _).trans (Cardinal.mk_le_aleph0.trans hκ)⟩
  · have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
    obtain ⟨qSeq, hq0, hq⟩ := exists_unit_dense_seq 𝕜
    obtain ⟨hA₀_sub, hF₀_sub⟩ := omegaClosure_subset hW_ne hq0 A₀ F₀
    obtain ⟨hD_card, _, hDY, hY_cl, hvalid⟩ := omegaClosure_spec hW_ne hW_comp hq0 hq hκ hA₀ hF₀
    refine ⟨hvalid.proj hW_span, hvalid.norm_proj_le_one hW_span,
      ContinuousLinearMap.ext fun x ↦
        hvalid.proj_eq_self_of_mem hW_span (hvalid.proj_mem hW_span x),
      fun x hx ↦ hvalid.proj_eq_self_of_mem hW_span (hDY (hA₀_sub hx)),
      fun f hf ↦ ContinuousLinearMap.ext fun x ↦ ?_, ?_, ?_⟩
    · have h0 := mem_dualAnnihilatorSubmodule_iff.mp
        (hvalid.sub_proj_mem_annihilator hW_span x) f (hF₀_sub hf)
      rw [map_sub, sub_eq_zero] at h0; exact h0.symm
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨y, ⟨hyW, hyY⟩, z, hzN, rfl⟩ := hvalid.decomp_W hw
      exact (hvalid.proj_add_eq hW_span hyY hzN).symm ▸ hyW
    · rw [hvalid.range_proj hW_span]
      exact (densityCharacter_submodule_le_of_subset_closure _ hDY hY_cl).trans hD_card

/-- **Norm-one projection theorem on weakly compactly generated Banach spaces**: for any infinite
cardinal `κ` and seed sets `A₀ ⊆ X` (`#A₀ ≤ κ`) and `F₀ ⊆ X*` (`#F₀ ≤ lift κ`), a WCG Banach space
`X` over `[RCLike 𝕜]` admits a norm-one projection `P` fixing `A₀`, preserving `F₀`, and having
range density character at most `κ`. -/
theorem IsWeaklyCompactlyGenerated.exists_norm_one_projection
    {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (hX : IsWeaklyCompactlyGenerated 𝕜 X) {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (A₀ : Set X) (hA₀ : #A₀ ≤ κ) (F₀ : Set (StrongDual 𝕜 X)) (hF₀ : #F₀ ≤ Cardinal.lift.{v} κ) :
    ∃ P : X →L[𝕜] X,
      ‖P‖ ≤ 1 ∧ P.comp P = P ∧ (∀ x ∈ A₀, P x = x) ∧ (∀ f ∈ F₀, f.comp P = f) ∧
        TopologicalSpace.densityCharacter (LinearMap.range (P : X →ₗ[𝕜] X)) ≤ κ := by
  obtain ⟨W₀, hW₀_comp, hW₀_span⟩ := isWeaklyCompactlyGenerated_iff.mp hX
  obtain ⟨P, hnorm, hidem, hA, hF, -, hdens⟩ :=
    exists_norm_one_projection_of_isCompact_toWeakSpace hW₀_comp hW₀_span hκ A₀ hA₀ F₀ hF₀
  exact ⟨P, hnorm, hidem, hA, hF, hdens⟩

/-! ### Part 3: Transfinite Projective Resolution of the Identity -/

/-- A *Projective Resolution of the Identity* (PRI) of length `μ₀` on a seminormed space `X` over
`𝕜` is a family `P : Ordinal.{u} → X →L[𝕜] X` of norm-one projections from `P 0 = 0` to
`P μ₀ = id`, commuting via `(P α).comp (P β) = P (min α β)`, satisfying
`densityCharacter (range (P α)) ≤ max ℵ₀ α.card` for `0 < α ≤ μ₀`, and converging pointwise in norm
`P α x → P β x` along `α < β` at every limit ordinal `β ≤ μ₀`. -/
def IsProjectiveResolution (𝕜 : Type*) {X : Type u} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (μ₀ : Ordinal.{u})
    (P : Ordinal.{u} → X →L[𝕜] X) : Prop :=
  P 0 = 0 ∧
  P μ₀ = ContinuousLinearMap.id 𝕜 X ∧
  (∀ α ≤ μ₀, ‖P α‖ ≤ 1) ∧
  (∀ α ≤ μ₀, ∀ β ≤ μ₀, (P α).comp (P β) = P (min α β)) ∧
  (∀ α, 0 < α → α ≤ μ₀ →
    TopologicalSpace.densityCharacter (LinearMap.range (P α : X →ₗ[𝕜] X)) ≤
      max Cardinal.aleph0 α.card) ∧
  (∀ β ≤ μ₀, Order.IsSuccLimit β → ∀ x : X,
    Filter.Tendsto (fun α : Set.Iio β ↦ P α.1 x) Filter.atTop (𝓝 (P β x)))

section PRIBasicAPI

variable {𝕜 : Type*} {X : Type u} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

@[grind =]
theorem isProjectiveResolution_iff {μ₀ : Ordinal.{u}} {P : Ordinal.{u} → X →L[𝕜] X} :
    IsProjectiveResolution 𝕜 μ₀ P ↔
      P 0 = 0 ∧ P μ₀ = ContinuousLinearMap.id 𝕜 X ∧ (∀ α ≤ μ₀, ‖P α‖ ≤ 1) ∧
        (∀ α ≤ μ₀, ∀ β ≤ μ₀, (P α).comp (P β) = P (min α β)) ∧
        (∀ α, 0 < α → α ≤ μ₀ →
          TopologicalSpace.densityCharacter (LinearMap.range (P α : X →ₗ[𝕜] X)) ≤
            max Cardinal.aleph0 α.card) ∧
        (∀ β ≤ μ₀, Order.IsSuccLimit β → ∀ x : X,
          Filter.Tendsto (fun α : Set.Iio β ↦ P α.1 x) Filter.atTop (𝓝 (P β x))) := Iff.rfl

/-- Each increment `P (Order.succ α) - P α` (`α < μ₀`) of a PRI is idempotent. -/
theorem IsProjectiveResolution.succ_sub_comp_self {μ₀ : Ordinal.{u}}
    {P : Ordinal.{u} → X →L[𝕜] X} (hP : IsProjectiveResolution 𝕜 μ₀ P)
    {α : Ordinal.{u}} (hα : α < μ₀) :
    (P (Order.succ α) - P α).comp (P (Order.succ α) - P α) = P (Order.succ α) - P α := by
  have hcomp := hP.2.2.2.1
  have hα_le : α ≤ μ₀ := hα.le; have hsα_le : Order.succ α ≤ μ₀ := Order.succ_le_of_lt hα
  have hle : α ≤ Order.succ α := Order.le_succ α
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub,
    hcomp _ hsα_le _ hsα_le, hcomp _ hsα_le _ hα_le, hcomp _ hα_le _ hsα_le, hcomp _ hα_le _ hα_le,
    min_self, min_self, min_eq_right hle, min_eq_left hle]; abel

/-- **Band orthogonality**: distinct increments `P (Order.succ α) - P α` and
`P (Order.succ β) - P β` (`α, β < μ₀`, `α ≠ β`) compose to `0`. -/
theorem IsProjectiveResolution.succ_sub_comp_succ_sub_eq_zero {μ₀ : Ordinal.{u}}
    {P : Ordinal.{u} → X →L[𝕜] X} (hP : IsProjectiveResolution 𝕜 μ₀ P)
    {α β : Ordinal.{u}} (hα : α < μ₀) (hβ : β < μ₀) (hne : α ≠ β) :
    (P (Order.succ α) - P α).comp (P (Order.succ β) - P β) = 0 := by
  have hcomp := hP.2.2.2.1
  have hα_le : α ≤ μ₀ := hα.le; have hsα_le : Order.succ α ≤ μ₀ := Order.succ_le_of_lt hα
  have hβ_le : β ≤ μ₀ := hβ.le; have hsβ_le : Order.succ β ≤ μ₀ := Order.succ_le_of_lt hβ
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub,
    hcomp _ hsα_le _ hsβ_le, hcomp _ hsα_le _ hβ_le,
    hcomp _ hα_le _ hsβ_le, hcomp _ hα_le _ hβ_le]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsα_β : Order.succ α ≤ β := Order.succ_le_of_lt hlt
    rw [min_eq_left (hsα_β.trans (Order.le_succ β)), min_eq_left hsα_β,
      min_eq_left (hlt.le.trans (Order.le_succ β)), min_eq_left hlt.le]; abel
  · have hsβ_α : Order.succ β ≤ α := Order.succ_le_of_lt hgt
    rw [min_eq_right (hsβ_α.trans (Order.le_succ α)), min_eq_right (hgt.le.trans (Order.le_succ α)),
      min_eq_right hsβ_α, min_eq_right hgt.le]; abel

/-- Each step projection `P (Order.succ α) - P α` (`α < μ₀`) of a PRI has operator norm at most `2`.
-/
theorem IsProjectiveResolution.norm_succ_sub_le_two {μ₀ : Ordinal.{u}}
    {P : Ordinal.{u} → X →L[𝕜] X} (hP : IsProjectiveResolution 𝕜 μ₀ P)
    {α : Ordinal.{u}} (hα : α < μ₀) :
    ‖P (Order.succ α) - P α‖ ≤ 2 :=
  (norm_sub_le _ _).trans <| by
    linarith [hP.2.2.1 _ (Order.succ_le_of_lt hα), hP.2.2.1 _ hα.le]

private lemma max_aleph0_card_add_one (α : Ordinal.{u}) :
    max Cardinal.aleph0 (α + 1).card = max Cardinal.aleph0 α.card := by
  rw [Ordinal.card_add_one]
  rcases lt_or_ge α.card Cardinal.aleph0 with hlt | hge
  · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
    rw [hn, ← Nat.cast_add_one, max_eq_left Cardinal.natCast_le_aleph0,
      max_eq_left Cardinal.natCast_le_aleph0]
  · rw [Cardinal.add_one_eq hge]

/-- Each step subspace `range (P (Order.succ α) - P α)` (`α < μ₀`) has topological density character
at most `max ℵ₀ α.card`. -/
theorem IsProjectiveResolution.densityCharacter_range_succ_sub_le {μ₀ : Ordinal.{u}}
    {P : Ordinal.{u} → X →L[𝕜] X} (hP : IsProjectiveResolution 𝕜 μ₀ P)
    {α : Ordinal.{u}} (hα : α < μ₀) :
    TopologicalSpace.densityCharacter
        (LinearMap.range ((P (Order.succ α) - P α : X →L[𝕜] X) : X →ₗ[𝕜] X)) ≤
      max Cardinal.aleph0 α.card := by
  have hsα_le : Order.succ α ≤ μ₀ := Order.succ_le_of_lt hα
  have hle_sub : LinearMap.range ((P (Order.succ α) - P α : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤
      LinearMap.range (P (Order.succ α) : X →ₗ[𝕜] X) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(P (Order.succ α) - P α) x, ?_⟩
    change P (Order.succ α) ((P (Order.succ α) - P α) x) = (P (Order.succ α) - P α) x
    have hcomp : (P (Order.succ α)).comp (P (Order.succ α) - P α) = P (Order.succ α) - P α := by
      rw [ContinuousLinearMap.comp_sub, hP.2.2.2.1 _ hsα_le _ hsα_le,
        hP.2.2.2.1 _ hsα_le _ hα.le, min_self, min_eq_right (Order.le_succ α)]
    exact DFunLike.congr_fun hcomp x
  let M₁ := LinearMap.range ((P (Order.succ α) - P α : X →L[𝕜] X) : X →ₗ[𝕜] X)
  let M₂ := LinearMap.range (P (Order.succ α) : X →ₗ[𝕜] X)
  let incl : M₁ → M₂ := _root_.Submodule.inclusion hle_sub
  obtain ⟨s, hs_dense, hs_card⟩ := TopologicalSpace.exists_dense_card_eq_densityCharacter
    (Set.range incl)
  let s₀ : Set M₁ := incl ⁻¹' (Subtype.val '' s)
  have hs₀_dense : Dense s₀ := fun u ↦ by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨v, hv_s, hdist⟩ := Metric.mem_closure_iff.mp (hs_dense ⟨incl u, u, rfl⟩) ε hε
    obtain ⟨w, hw⟩ := v.2
    refine ⟨w, ⟨v, hv_s, hw.symm⟩, ?_⟩
    simpa [Subtype.dist_eq, incl, ← hw] using hdist
  have hcard_le : #s₀ ≤ #s := by
    refine Cardinal.mk_le_of_injective
      (f := fun u : s₀ ↦ (⟨⟨incl u.1, u.1, rfl⟩, by
        obtain ⟨z, hz, heq⟩ := u.2
        have hzeq : z = ⟨incl u.1, u.1, rfl⟩ := Subtype.ext heq
        exact hzeq ▸ hz⟩ : s)) ?_
    intro u₁ u₂ h
    have hval : (incl u₁.1).1 = (incl u₂.1).1 := congrArg (fun z : s ↦ z.1.1.1) h
    exact Subtype.ext (Subtype.ext hval)
  have h1 : TopologicalSpace.densityCharacter M₁ ≤ TopologicalSpace.densityCharacter M₂ :=
    (TopologicalSpace.densityCharacter_le_of_dense hs₀_dense).trans
      ((hcard_le.trans_eq hs_card).trans (TopologicalSpace.densityCharacter_subtype_le _))
  refine h1.trans ((hP.2.2.2.2.1 (Order.succ α)
    ((zero_le : (0 : Ordinal.{u}) ≤ α).trans_lt (Order.lt_succ α)) hsα_le).trans_eq ?_)
  rw [Order.succ_eq_add_one]
  exact max_aleph0_card_add_one α

private lemma exists_strictMono_mem_of_infinite {S : Set Ordinal.{u}} (hS : S.Infinite) :
    ∃ α : ℕ → Ordinal.{u}, StrictMono α ∧ ∀ k, α k ∈ S := by
  classical
  let wf : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop) := wellFounded_lt
  let T : ℕ → {U : Set Ordinal.{u} // U.Infinite ∧ U ⊆ S} :=
    Nat.rec ⟨S, hS, Subset.rfl⟩ fun _ U ↦
      let m := wf.min U.1 U.2.1.nonempty
      ⟨U.1 \ {m}, U.2.1.sdiff (Set.finite_singleton m), Set.sdiff_subset.trans U.2.2⟩
  let α : ℕ → Ordinal.{u} := fun k ↦ wf.min (T k).1 (T k).2.1.nonempty
  have hanti : Antitone (fun j : ℕ ↦ (T j).1) := antitone_nat_of_succ_le fun _ ↦ Set.sdiff_subset
  refine ⟨α, strictMono_nat_of_lt_succ fun k ↦ ?_,
    fun k ↦ (T k).2.2 (wf.min_mem (T k).1 (T k).2.1.nonempty)⟩
  have hmem_next : α (k + 1) ∈ (T (k + 1)).1 := wf.min_mem (T (k + 1)).1 (T (k + 1)).2.1.nonempty
  exact lt_of_le_of_ne (le_of_not_gt (wf.not_lt_min (T k).1 (x := α (k + 1))
    (hanti (Nat.le_succ k) hmem_next))) (Ne.symm hmem_next.2)

/-- **Finite-step `c₀` property of a PRI**: for every `x : X` and `ε > 0`, the set of ordinals
`α < μ₀` where `ε ≤ ‖(P (Order.succ α) - P α) x‖` is finite. -/
theorem IsProjectiveResolution.finite_norm_sub_ge {μ₀ : Ordinal.{u}}
    {P : Ordinal.{u} → X →L[𝕜] X} (hP : IsProjectiveResolution 𝕜 μ₀ P)
    (x : X) {ε : ℝ} (hε : 0 < ε) :
    {α : Ordinal.{u} | α < μ₀ ∧ ε ≤ ‖(P (Order.succ α) - P α) x‖}.Finite := by
  by_contra hinf
  replace hinf : {α : Ordinal.{u} | α < μ₀ ∧ ε ≤ ‖(P (Order.succ α) - P α) x‖}.Infinite := hinf
  obtain ⟨α, hmono, hmem⟩ := exists_strictMono_mem_of_infinite hinf
  let f : ℕ → Ordinal.{u} := fun k ↦ Order.succ (α k)
  have hbdd : BddAbove (Set.range f) :=
    ⟨μ₀, by rintro _ ⟨k, rfl⟩; exact Order.succ_le_of_lt (hmem k).1⟩
  let β : Ordinal.{u} := ⨆ k : ℕ, f k
  have hβ_le : β ≤ μ₀ := ciSup_le fun k ↦ Order.succ_le_of_lt (hmem k).1
  have hf_lt_β : ∀ k : ℕ, f k < β := fun k ↦
    ((Order.succ_le_of_lt (hmono (Nat.lt_succ_self k))).trans_lt
      (Order.lt_succ (α (k + 1)))).trans_le (le_ciSup hbdd (k + 1))
  have hα_lt_β : ∀ k : ℕ, α k < β := fun k ↦ (Order.lt_succ (α k)).trans (hf_lt_β k)
  have hβ_lim : Order.IsSuccLimit β := by
    rw [Ordinal.isSuccLimit_iff, Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨((zero_le : (0 : Ordinal.{u}) ≤ α 0).trans_lt (hα_lt_β 0)).ne', fun γ hγ ↦ ?_⟩
    obtain ⟨k, hk⟩ := (lt_ciSup_iff hbdd).mp hγ
    exact (Order.succ_le_of_lt hk).trans_lt (hf_lt_β k)
  have hev := (Metric.tendsto_nhds.mp (hP.2.2.2.2.2 β hβ_le hβ_lim x)) (ε / 2) (half_pos hε)
  have : Nonempty (Set.Iio β) := ⟨⟨α 0, hα_lt_β 0⟩⟩
  obtain ⟨γ₀, hγ₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨k, hk⟩ := (lt_ciSup_iff hbdd).mp γ₀.2
  let m : ℕ := k + 1
  have hγ_le_αm : γ₀.1 ≤ α m := hk.le.trans (Order.succ_le_of_lt (hmono (Nat.lt_succ_self k)))
  have hd₁ : dist (P (α m) x) (P β x) < ε / 2 := hγ₀ ⟨α m, hα_lt_β m⟩ hγ_le_αm
  have hd₂ : dist (P (f m) x) (P β x) < ε / 2 :=
    hγ₀ ⟨f m, hf_lt_β m⟩ (hγ_le_αm.trans (Order.le_succ (α m)))
  have hsub_lt : ‖(P (Order.succ (α m)) - P (α m)) x‖ < ε := by
    rw [FunLike.coe_sub, Pi.sub_apply, ← dist_eq_norm]
    calc dist (P (f m) x) (P (α m) x)
        ≤ dist (P (f m) x) (P β x) + dist (P β x) (P (α m) x) := dist_triangle _ _ _
      _ = dist (P (f m) x) (P β x) + dist (P (α m) x) (P β x) := by rw [dist_comm (P β x)]
      _ < ε / 2 + ε / 2 := add_lt_add hd₂ hd₁
      _ = ε := add_halves ε
  exact hsub_lt.not_ge (hmem m).2

/-- **Transfinite totality (closed submodule criterion)**: if `M : Submodule 𝕜 X` contains the
range of every band `P (Order.succ α) - P α` (`α < μ₀`), then `M.topologicalClosure = ⊤`. -/
theorem IsProjectiveResolution.topologicalClosure_eq_top_of_range_succ_sub_le
    {μ₀ : Ordinal.{u}} {P : Ordinal.{u} → X →L[𝕜] X} (hP : IsProjectiveResolution 𝕜 μ₀ P)
    (M : Submodule 𝕜 X)
    (hM : ∀ α < μ₀, LinearMap.range ((P (Order.succ α) - P α : X →L[𝕜] X) : X →ₗ[𝕜] X) ≤ M) :
    M.topologicalClosure = ⊤ := by
  rw [eq_top_iff]; intro x _
  have hrec : ∀ β, β ≤ μ₀ → P β x ∈ M.topologicalClosure := fun β ↦ by
    induction β using Ordinal.limitRecOn with
    | zero => intro _; rw [hP.1]; exact M.topologicalClosure.zero_mem
    | add_one α ih =>
      intro hα1
      have hα_lt : α < μ₀ := (Order.lt_succ α).trans_le (Order.succ_eq_add_one α ▸ hα1)
      have hsub_mem := _root_.Submodule.le_topologicalClosure M (hM α hα_lt ⟨x, rfl⟩)
      have hsum : P (α + 1) x = (P (Order.succ α) - P α) x + P α x := by
        rw [← Order.succ_eq_add_one, FunLike.coe_sub, Pi.sub_apply, sub_add_cancel]
      exact hsum ▸ M.topologicalClosure.add_mem hsub_mem (ih hα_lt.le)
    | limit β hlim ih =>
      intro hβ
      have : Nonempty (Set.Iio β) := ⟨⟨0, pos_iff_ne_zero.mpr hlim.ne_bot⟩⟩
      exact M.isClosed_topologicalClosure.mem_of_tendsto (hP.2.2.2.2.2 β hβ hlim x)
        (Filter.Eventually.of_forall fun α ↦ ih α.1 α.2 (LT.lt.le α.2 |>.trans hβ))
  simpa [hP.2.1] using hrec μ₀ le_rfl

end PRIBasicAPI

/-- **Transfinite uniqueness (vanishing criterion)**: in a normed space `X`, if
`(P (Order.succ α) - P α) x = 0` for every `α < μ₀`, then `x = 0`. -/
theorem IsProjectiveResolution.eq_zero_of_forall_succ_sub_eq_zero
    {𝕜 : Type*} {X : Type u} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {μ₀ : Ordinal.{u}}
    {P : Ordinal.{u} → X →L[𝕜] X} (hP : IsProjectiveResolution 𝕜 μ₀ P)
    {x : X} (hx : ∀ α < μ₀, (P (Order.succ α) - P α) x = 0) : x = 0 := by
  have hrec : ∀ β, β ≤ μ₀ → P β x = 0 := fun β ↦ by
    induction β using Ordinal.limitRecOn with
    | zero => intro _; simp [hP.1]
    | add_one α ih =>
      intro hα1
      have hα_lt : α < μ₀ := (Order.lt_succ α).trans_le (Order.succ_eq_add_one α ▸ hα1)
      have hsub : P (Order.succ α) x - P α x = 0 := hx α hα_lt
      rw [← Order.succ_eq_add_one, sub_eq_zero.mp hsub, ih hα_lt.le]
    | limit β hlim ih =>
      intro hβ
      have : Nonempty (Set.Iio β) := ⟨⟨0, pos_iff_ne_zero.mpr hlim.ne_bot⟩⟩
      have hconst : (fun α : Set.Iio β ↦ P α.1 x) = fun _ ↦ (0 : X) :=
        funext fun α ↦ ih α.1 α.2 (LT.lt.le α.2 |>.trans hβ)
      have htend := hP.2.2.2.2.2 β hβ hlim x; rw [hconst] at htend
      exact tendsto_nhds_unique htend tendsto_const_nhds
  simpa [hP.2.1] using hrec μ₀ le_rfl

/-! ### Existence of a Projective Resolution of the Identity on Non-Separable WCG Banach Spaces -/

section PRIExistenceHelpers

private lemma validProjPair_limit {𝕜 : Type v} [RCLike 𝕜] {X : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {W : Set X}
    (hW_comp : IsCompact (toWeakSpace 𝕜 X '' W))
    {stage : Ordinal.{u} → Set X × Set (StrongDual 𝕜 X)}
    (hmono : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → (stage α).1 ⊆ (stage β).1 ∧ (stage α).2 ⊆ (stage β).2)
    {β : Ordinal.{u}} (hlim : Order.IsSuccLimit β)
    (hlim_eq : stage β = (⋃ γ : Set.Iio β, (stage γ.1).1, ⋃ γ : Set.Iio β, (stage γ.1).2))
    (ih : ∀ γ < β, #(stage γ).1 ≤ max Cardinal.aleph0 γ.card ∧
      #(stage γ).2 ≤ Cardinal.lift.{v} (max Cardinal.aleph0 γ.card) ∧
      (stage γ).1 ⊆ ((_root_.Submodule.span 𝕜 (stage γ).1).topologicalClosure : Set X) ∧
      ((_root_.Submodule.span 𝕜 (stage γ).1).topologicalClosure : Set X) ⊆ closure (stage γ).1 ∧
      ValidProjPair W (_root_.Submodule.span 𝕜 (stage γ).1).topologicalClosure (stage γ).2) :
    let Yβ := (_root_.Submodule.span 𝕜 (stage β).1).topologicalClosure
    #(stage β).1 ≤ max Cardinal.aleph0 β.card ∧
      #(stage β).2 ≤ Cardinal.lift.{v} (max Cardinal.aleph0 β.card) ∧
      (stage β).1 ⊆ (Yβ : Set X) ∧ (Yβ : Set X) ⊆ closure (stage β).1 ∧
      ValidProjPair W Yβ (stage β).2 := by
  classical
  let Y : Ordinal.{u} → Submodule 𝕜 X :=
    fun α ↦ (_root_.Submodule.span 𝕜 (stage α).1).topologicalClosure
  have hY_mono : ∀ ⦃α₁ α₂ : Ordinal.{u}⦄, α₁ ≤ α₂ → Y α₁ ≤ Y α₂ := fun _ _ h ↦
    _root_.Submodule.topologicalClosure_mono (_root_.Submodule.span_mono (hmono h).1)
  let κ := max Cardinal.aleph0 β.card
  have hκ : Cardinal.aleph0 ≤ κ := le_max_left _ _
  have h1 : #(⋃ γ < β, (stage γ).1) ≤ κ :=
    Cardinal.mk_biUnion_le_of_le (le_max_right _ _) hκ (fun γ ↦ (stage γ).1)
      fun γ hγ ↦ (ih γ hγ).1.trans (max_le_max_left _ (Ordinal.card_le_card hγ.le))
  have h2 : #(⋃ γ < β, (stage γ).2) ≤ Cardinal.lift.{v} κ := by
    refine Cardinal.mk_biUnion_le_of_le_lift ?_ (by simpa using hκ) (fun γ ↦ (stage γ).2)
      fun γ hγ ↦ (ih γ hγ).2.1.trans
        (Cardinal.lift_le.mpr (max_le_max_left _ (Ordinal.card_le_card hγ.le)))
    rw [Cardinal.lift_umax.{u, v}, Cardinal.lift_id'.{u, max u v}]
    exact Cardinal.lift_le.mpr (le_max_right _ _)
  have hu1 : (⋃ γ : Set.Iio β, (stage γ.1).1) = ⋃ γ < β, (stage γ).1 := by ext x; simp
  have hu2 : (⋃ γ : Set.Iio β, (stage γ.1).2) = ⋃ γ < β, (stage γ).2 := by ext f; simp
  have hcard1 : #(stage β).1 ≤ κ := by rw [hlim_eq]; dsimp; rwa [hu1]
  have hcard2 : #(stage β).2 ≤ Cardinal.lift.{v} κ := by rw [hlim_eq]; dsimp; rwa [hu2]
  have hDY : (stage β).1 ⊆ (Y β : Set X) :=
    (_root_.Submodule.subset_span (R := 𝕜)).trans (_root_.Submodule.le_topologicalClosure _)
  have hβ_pos : (0 : Ordinal.{u}) < β := pos_iff_ne_zero.mpr hlim.ne_bot
  let S_lim : Submodule 𝕜 X :=
    { carrier := ⋃ γ : Set.Iio β, (Y γ.1 : Set X)
      zero_mem' := Set.mem_iUnion.mpr ⟨⟨0, hβ_pos⟩, (Y 0).zero_mem⟩
      add_mem' := fun {x y} hx hy ↦ by
        obtain ⟨γ₁, hx₁⟩ := Set.mem_iUnion.mp hx; obtain ⟨γ₂, hy₂⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max γ₁ γ₂, (Y (max γ₁ γ₂).1).add_mem
          (hY_mono (le_max_left γ₁ γ₂) hx₁) (hY_mono (le_max_right γ₁ γ₂) hy₂)⟩
      smul_mem' := fun c x hx ↦ by
        obtain ⟨γ, hxγ⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨γ, (Y γ.1).smul_mem c hxγ⟩ }
  have hspan_le_S : (_root_.Submodule.span 𝕜 (stage β).1 : Set X) ⊆ (S_lim : Set X) :=
    _root_.Submodule.span_le.mpr
      (by rw [hlim_eq]; exact Set.iUnion_mono fun γ ↦ (ih γ.1 γ.2).2.2.1)
  have hY_sub_clU : (Y β : Set X) ⊆ closure (S_lim : Set X) := by
    rw [_root_.Submodule.topologicalClosure_coe]
    exact closure_minimal (hspan_le_S.trans subset_closure) isClosed_closure
  have hclU_sub : closure (S_lim : Set X) ⊆ closure (stage β).1 :=
    closure_minimal (Set.iUnion_subset fun γ ↦
      (ih γ.1 γ.2).2.2.2.1.trans (closure_mono (hmono (LT.lt.le γ.2)).1)) isClosed_closure
  refine ⟨hcard1, hcard2, hDY, hY_sub_clU.trans hclU_sub,
    ⟨_root_.Submodule.isClosed_topologicalClosure _, ?_, ?_⟩⟩
  · intro y hy ε hε
    obtain ⟨u, huS, hyu⟩ := Metric.mem_closure_iff.mp (hY_sub_clU hy) (ε / 3) (by positivity)
    obtain ⟨γ, huγ⟩ := Set.mem_iUnion.mp huS
    obtain ⟨g, hgγ, hgn, hgu⟩ := (ih γ.1 γ.2).2.2.2.2.one_norms u huγ (by positivity : 0 < ε / 3)
    exact ⟨g, (hmono (LT.lt.le γ.2)).2 hgγ, hgn,
      one_norm_transfer hgn hgu (by simpa [dist_eq_norm] using hyu) (by linarith)⟩
  · intro w hw
    have hmem_eq : (dualAnnihilatorSubmodule (stage β).2 : Set X) =
        {z : X | ∀ f ∈ (stage β).2, f z = 0} := by ext z; exact mem_dualAnnihilatorSubmodule_iff
    rw [hmem_eq]
    refine mem_inter_add_annihilator_of_approx hW_comp (Y β)
      (_root_.Submodule.isClosed_topologicalClosure _) (stage β).2 fun S {ε} hε ↦ ?_
    have hFβ : ∀ f : (stage β).2, ∃ γ : Set.Iio β, f.1 ∈ (stage γ.1).2 := fun f ↦ by
      have hf2 : f.1 ∈ ⋃ γ : Set.Iio β, (stage γ.1).2 := by
        have h2eq : (stage β).2 = ⋃ γ : Set.Iio β, (stage γ.1).2 := congrArg Prod.snd hlim_eq
        exact h2eq ▸ f.2
      exact Set.mem_iUnion.mp hf2
    let idxFn : (stage β).2 → Set.Iio β := fun f ↦ Classical.choose (hFβ f)
    let γ : Set.Iio β := if hSne : S.Nonempty then S.sup' hSne idxFn else ⟨0, hβ_pos⟩
    have hSγ : ∀ f ∈ S, f.1 ∈ (stage γ.1).2 := fun f hf ↦ by
      have hSne : S.Nonempty := ⟨f, hf⟩
      have hγ_eq : γ = S.sup' hSne idxFn := by simp only [γ, hSne, ↓reduceDIte]
      exact (hmono (hγ_eq ▸ Finset.le_sup' idxFn hf)).2 (Classical.choose_spec (hFβ f))
    obtain ⟨y, ⟨hyW, hyYγ⟩, z, hzN, rfl⟩ := (ih γ.1 γ.2).2.2.2.2.decomp_W hw
    refine ⟨y, ⟨hyW, hY_mono (LT.lt.le γ.2) hyYγ⟩, fun f hf ↦ ?_⟩
    have hfz : f.1 z = 0 := mem_dualAnnihilatorSubmodule_iff.mp hzN f.1 (hSγ f hf)
    simp [map_add, hfz, hε.le]

private lemma tendsto_proj_of_mem_closure_iUnion {𝕜 : Type v} [RCLike 𝕜] {X : Type u}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {P : Ordinal.{u} → X →L[𝕜] X}
    {Y : Ordinal.{u} → Submodule 𝕜 X} {β : Ordinal.{u}}
    (hY_mono : ∀ ⦃α₁ α₂ : Ordinal.{u}⦄, α₁ ≤ α₂ → Y α₁ ≤ Y α₂)
    (hnorm : ∀ α : Set.Iio β, ‖P α.1‖ ≤ 1) (hfix : ∀ α : Set.Iio β, ∀ y ∈ Y α.1, P α.1 y = y)
    {x target : X} (hagree : ∀ α : Set.Iio β, P α.1 x = P α.1 target)
    (hcl : target ∈ closure (⋃ α : Set.Iio β, (Y α.1 : Set X))) :
    Filter.Tendsto (fun α : Set.Iio β ↦ P α.1 x) Filter.atTop (𝓝 target) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨y₀, hy₀U, hdist⟩ := Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε)
  obtain ⟨α₀, hy₀⟩ := Set.mem_iUnion.mp hy₀U
  have : Nonempty (Set.Iio β) := ⟨α₀⟩
  rw [Filter.eventually_atTop]; refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [hagree α, dist_eq_norm]
  have hcalc : ‖P α.1 target - target‖ ≤ 2 * dist target y₀ :=
    calc ‖P α.1 target - target‖
        = ‖P α.1 (target - y₀) - (target - y₀)‖ := by
            rw [map_sub, hfix α y₀ (hY_mono hα hy₀), sub_sub_sub_cancel_right]
      _ ≤ ‖P α.1 (target - y₀)‖ + ‖target - y₀‖ := norm_sub_le _ _
      _ ≤ ‖P α.1‖ * ‖target - y₀‖ + ‖target - y₀‖ := add_le_add_left ((P α.1).le_opNorm _) _
      _ ≤ 1 * ‖target - y₀‖ + ‖target - y₀‖ :=
          add_le_add_left (mul_le_mul_of_nonneg_right (hnorm α) (norm_nonneg _)) _
      _ = 2 * dist target y₀ := by rw [dist_eq_norm]; ring
  linarith

end PRIExistenceHelpers

/-- **Existence of a Projective Resolution of the Identity on WCG Banach spaces**: every
non-separable (`ℵ₀ < densityCharacter X`) weakly compactly generated Banach space `X` over
`[RCLike 𝕜]` admits a Projective Resolution of the Identity of length
`(TopologicalSpace.densityCharacter X).ord`. -/
theorem IsWeaklyCompactlyGenerated.exists_isProjectiveResolution
    {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (hX : IsWeaklyCompactlyGenerated 𝕜 X)
    (hunc : Cardinal.aleph0 < TopologicalSpace.densityCharacter X) :
    ∃ P : Ordinal.{u} → X →L[𝕜] X,
      IsProjectiveResolution 𝕜 (TopologicalSpace.densityCharacter X).ord P := by
  classical
  obtain ⟨W₀, hW₀_comp, hW₀_span⟩ := isWeaklyCompactlyGenerated_iff.mp hX
  let W : Set X := insert 0 W₀
  have h0W : (0 : X) ∈ W := Set.mem_insert 0 W₀
  have hW_ne : W.Nonempty := ⟨0, h0W⟩
  have hW_comp : IsCompact (toWeakSpace 𝕜 X '' W) :=
    (Set.image_insert_eq (f := toWeakSpace 𝕜 X)).symm ▸ hW₀_comp.insert _
  have hW_span : (_root_.Submodule.span 𝕜 W).topologicalClosure = ⊤ := by
    simpa [W, _root_.Submodule.span_insert_zero] using hW₀_span
  have : ProperSpace 𝕜 := FiniteDimensional.proper ℝ 𝕜
  obtain ⟨qSeq, hq0, hq⟩ := exists_unit_dense_seq 𝕜
  let κ₀ : Cardinal.{u} := TopologicalSpace.densityCharacter X
  let μ₀ : Ordinal.{u} := κ₀.ord
  have hκ₀ : Cardinal.aleph0 ≤ κ₀ := hunc.le
  have hμ₀_lim : Order.IsSuccLimit μ₀ := Cardinal.isSuccLimit_ord hκ₀
  obtain ⟨SX, hSX_dense, hSX_card⟩ := TopologicalSpace.exists_dense_card_eq_densityCharacter X
  have heq_card : #μ₀.ToType = #SX := by rw [Cardinal.mk_toType, Cardinal.card_ord, hSX_card]
  let eS : μ₀.ToType ≃ SX := Classical.choice (Cardinal.eq.mp heq_card)
  let xEnum : Ordinal.{u} → X := fun α ↦
    if hα : α < μ₀ then (eS (Ordinal.ToType.mk ⟨α, hα⟩)).1 else 0
  let stage : Ordinal.{u} → Set X × Set (StrongDual 𝕜 X) := fun α ↦
    Ordinal.limitRecOn α (({0} : Set X), ({0} : Set (StrongDual 𝕜 X)))
      (fun β DF ↦ omegaClosure W hW_ne qSeq (insert (xEnum β) DF.1) DF.2)
      (fun β _ f ↦ (⋃ γ : Set.Iio β, (f γ.1 γ.2).1, ⋃ γ : Set.Iio β, (f γ.1 γ.2).2))
  have hstage_zero : stage 0 = (({0} : Set X), ({0} : Set (StrongDual 𝕜 X))) :=
    Ordinal.limitRecOn_zero _ _ _
  have hstage_succ : ∀ α : Ordinal.{u},
      stage (α + 1) = omegaClosure W hW_ne qSeq (insert (xEnum α) (stage α).1) (stage α).2 :=
    fun α ↦ Ordinal.limitRecOn_add_one α _ _ _
  have hstage_limit : ∀ {β : Ordinal.{u}}, Order.IsSuccLimit β →
      stage β = (⋃ γ : Set.Iio β, (stage γ.1).1, ⋃ γ : Set.Iio β, (stage γ.1).2) :=
    fun {β} hlim ↦ Ordinal.limitRecOn_limit β _ _ _ hlim
  let Y : Ordinal.{u} → Submodule 𝕜 X :=
    fun α ↦ (_root_.Submodule.span 𝕜 (stage α).1).topologicalClosure
  have hmono : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β →
      (stage α).1 ⊆ (stage β).1 ∧ (stage α).2 ⊆ (stage β).2 := fun α β ↦ by
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro hα0; obtain rfl : α = 0 := nonpos_iff_eq_zero.mp hα0; exact ⟨Subset.rfl, Subset.rfl⟩
    | add_one β ih =>
      intro hαβ1
      rcases lt_or_eq_of_le hαβ1 with hlt | rfl
      · have hle : α ≤ β := Order.le_of_lt_succ (Order.succ_eq_add_one β ▸ hlt)
        obtain ⟨hsub₁, hsub₂⟩ := omegaClosure_subset hW_ne hq0 (insert (xEnum β) (stage β).1)
          (stage β).2
        rw [hstage_succ β]
        exact ⟨(ih hle).1.trans ((Set.subset_insert _ _).trans hsub₁), (ih hle).2.trans hsub₂⟩
      · exact ⟨Subset.rfl, Subset.rfl⟩
    | limit β hlim _ =>
      intro hαβ
      rcases lt_or_eq_of_le hαβ with hlt | rfl
      · rw [hstage_limit hlim]
        exact ⟨Set.subset_iUnion (fun γ : Set.Iio β ↦ (stage γ.1).1) ⟨α, hlt⟩,
          Set.subset_iUnion (fun γ : Set.Iio β ↦ (stage γ.1).2) ⟨α, hlt⟩⟩
      · exact ⟨Subset.rfl, Subset.rfl⟩
  have hY_mono : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → Y α ≤ Y β := fun _ _ h ↦
    _root_.Submodule.topologicalClosure_mono (_root_.Submodule.span_mono (hmono h).1)
  have hY0_coe : (Y 0 : Set X) = {0} := by
    change ((_root_.Submodule.span 𝕜 (stage 0).1).topologicalClosure : Set X) = {0}
    rw [_root_.Submodule.topologicalClosure_coe, hstage_zero]
    change closure (_root_.Submodule.span 𝕜 ({0} : Set X) : Set X) = {0}
    rw [_root_.Submodule.span_zero_singleton, _root_.Submodule.bot_coe,
      isClosed_singleton.closure_eq]
  have hinv : ∀ α : Ordinal.{u},
      #(stage α).1 ≤ max Cardinal.aleph0 α.card ∧
      #(stage α).2 ≤ Cardinal.lift.{v} (max Cardinal.aleph0 α.card) ∧
      (stage α).1 ⊆ (Y α : Set X) ∧ (Y α : Set X) ⊆ closure (stage α).1 ∧
      ValidProjPair W (Y α) (stage α).2 := fun α ↦ by
    induction α using Ordinal.limitRecOn with
    | zero =>
      refine ⟨by rw [hstage_zero]; simp, by rw [hstage_zero]; simp,
        by rw [hstage_zero, hY0_coe], by rw [hstage_zero, hY0_coe]; exact subset_closure,
        ⟨_root_.Submodule.isClosed_topologicalClosure _, ?_, ?_⟩⟩
      · intro y hy ε hε
        have hy0 : y = 0 := Set.mem_singleton_iff.mp (hY0_coe ▸ hy)
        exact ⟨0, by simp [hstage_zero], by simp, by simp [hy0, hε.le]⟩
      · intro w _; refine ⟨0, ⟨h0W, (Y 0).zero_mem⟩, w, ?_, zero_add w⟩
        change w ∈ dualAnnihilatorSubmodule (stage 0).2
        rw [mem_dualAnnihilatorSubmodule_iff, hstage_zero]; rintro f rfl; simp
    | add_one α ih =>
      let κ := max Cardinal.aleph0 (α + 1).card
      have hκ : Cardinal.aleph0 ≤ κ := le_max_left _ _
      have hκ_eq : max Cardinal.aleph0 α.card = κ := (max_aleph0_card_add_one α).symm
      have hins : #(insert (xEnum α) (stage α).1 : Set X) ≤ κ :=
        Cardinal.mk_insert_le.trans <|
          (add_le_add (hκ_eq ▸ ih.1) (Cardinal.one_le_aleph0.trans hκ)).trans_eq
            (Cardinal.add_eq_self hκ)
      have hspec := omegaClosure_spec hW_ne hW_comp hq0 hq hκ hins (hκ_eq ▸ ih.2.1)
      dsimp only [Y]; rw [hstage_succ α]; exact hspec
    | limit β hlim ih => exact validProjPair_limit hW_comp hmono hlim (hstage_limit hlim) ih
  let P : Ordinal.{u} → X →L[𝕜] X := fun α ↦
    if α < μ₀ then (hinv α).2.2.2.2.proj hW_span else ContinuousLinearMap.id 𝕜 X
  have hP_lt : ∀ {α : Ordinal.{u}}, α < μ₀ → P α = (hinv α).2.2.2.2.proj hW_span :=
    fun hα ↦ by simp only [P, hα, ↓reduceIte]
  have hP_top : P μ₀ = ContinuousLinearMap.id 𝕜 X := by simp only [P, lt_irrefl μ₀, ↓reduceIte]
  have hP_zero : P 0 = 0 := by
    rw [hP_lt (pos_iff_ne_zero.mpr hμ₀_lim.ne_bot)]; ext x
    exact Set.mem_singleton_iff.mp (hY0_coe ▸ (hinv 0).2.2.2.2.proj_mem hW_span x)
  have hP_norm : ∀ α ≤ μ₀, ‖P α‖ ≤ 1 := fun α hα ↦ by
    rcases lt_or_eq_of_le hα with hlt | rfl
    · rw [hP_lt hlt]; exact (hinv α).2.2.2.2.norm_proj_le_one hW_span
    · rw [hP_top]; exact ContinuousLinearMap.norm_id_le
  have hP_comp : ∀ α ≤ μ₀, ∀ β ≤ μ₀, (P α).comp (P β) = P (min α β) := fun α hα β hβ ↦ by
    rcases lt_or_eq_of_le hα with hα_lt | rfl
    · rcases lt_or_eq_of_le hβ with hβ_lt | rfl
      · rw [hP_lt hα_lt, hP_lt hβ_lt, hP_lt (lt_of_le_of_lt (min_le_left α β) hα_lt)]
        rcases le_total α β with hle | hle
        · rw [min_eq_left hle]
          exact ((hinv α).2.2.2.2.comp_of_mono hW_span (hinv β).2.2.2.2
            (hY_mono hle) (hmono hle).2).2
        · rw [min_eq_right hle]
          exact ((hinv β).2.2.2.2.comp_of_mono hW_span (hinv α).2.2.2.2
            (hY_mono hle) (hmono hle).2).1
      · rw [hP_top, min_eq_left hα, ContinuousLinearMap.comp_id]
    · rw [hP_top, min_eq_right hβ, ContinuousLinearMap.id_comp]
  have hP_dens : ∀ α, 0 < α → α ≤ μ₀ →
      TopologicalSpace.densityCharacter (LinearMap.range (P α : X →ₗ[𝕜] X)) ≤
        max Cardinal.aleph0 α.card := fun α _ hα ↦ by
    rcases lt_or_eq_of_le hα with hlt | rfl
    · rw [hP_lt hlt, (hinv α).2.2.2.2.range_proj hW_span]
      exact (densityCharacter_submodule_le_of_subset_closure (Y α) (hinv α).2.2.1
        (hinv α).2.2.2.1).trans (hinv α).1
    · rw [hP_top]
      let toTop : X → LinearMap.range (ContinuousLinearMap.id 𝕜 X : X →ₗ[𝕜] X) :=
        fun x ↦ ⟨x, x, rfl⟩
      have hsurj : Surjective toTop := fun ⟨y, _⟩ ↦ ⟨y, rfl⟩
      have hle := TopologicalSpace.densityCharacter_le_of_denseRange
        (continuous_id.subtype_mk _) hsurj.denseRange
      simpa [μ₀, Cardinal.card_ord, max_eq_right hκ₀] using hle
  have hP_lim : ∀ β ≤ μ₀, Order.IsSuccLimit β → ∀ x : X,
      Filter.Tendsto (fun α : Set.Iio β ↦ P α.1 x) Filter.atTop (𝓝 (P β x)) := by
    intro β hβ hlim x
    have hnorm_lt : ∀ α : Set.Iio β, ‖P α.1‖ ≤ 1 := fun α ↦ hP_norm α.1 (LT.lt.le α.2 |>.trans hβ)
    have hfix_lt : ∀ α : Set.Iio β, ∀ y ∈ Y α.1, P α.1 y = y := fun α y hy ↦ by
      rw [hP_lt (LT.lt.trans_le α.2 hβ)]; exact (hinv α.1).2.2.2.2.proj_eq_self_of_mem hW_span hy
    rcases lt_or_eq_of_le hβ with hlt | rfl
    · refine tendsto_proj_of_mem_closure_iUnion hY_mono hnorm_lt hfix_lt (fun α ↦ ?_) ?_
      · have hα_le : α.1 ≤ β := LT.lt.le α.2
        have hcomp := DFunLike.congr_fun (hP_comp α.1 (hα_le.trans hβ) β hβ) x
        rw [min_eq_left hα_le] at hcomp; exact hcomp.symm
      · have hmem : P β x ∈ (Y β : Set X) := by
          rw [hP_lt hlt]; exact (hinv β).2.2.2.2.proj_mem hW_span x
        have hstage_sub : (stage β).1 ⊆ ⋃ α : Set.Iio β, (Y α.1 : Set X) := by
          rw [hstage_limit hlim]; exact Set.iUnion_mono fun α ↦ (hinv α.1).2.2.1
        exact closure_mono hstage_sub ((hinv β).2.2.2.1 hmem)
    · rw [hP_top, ContinuousLinearMap.id_apply]
      refine tendsto_proj_of_mem_closure_iUnion hY_mono hnorm_lt hfix_lt (fun _ ↦ rfl)
        (hSX_dense.mono ?_ x)
      intro s hs
      let i : μ₀.ToType := eS.symm ⟨s, hs⟩
      let γ : Ordinal.{u} := (i.toOrd : Ordinal.{u})
      have hγ : γ < μ₀ := i.toOrd.2
      have hγ1 : γ + 1 < μ₀ := Order.succ_eq_add_one γ ▸ hμ₀_lim.succ_lt hγ
      have hxE : xEnum γ = s := by
        have hmk : Ordinal.ToType.mk ⟨γ, hγ⟩ = i := Ordinal.ToType.mk.apply_symm_apply i
        simp [xEnum, hγ, hmk, i]
      have hmem_stage : xEnum γ ∈ (stage (γ + 1)).1 := by
        rw [hstage_succ γ]; exact (omegaClosure_subset hW_ne hq0 _ _).1 (Set.mem_insert _ _)
      exact Set.mem_iUnion.mpr ⟨⟨γ + 1, hγ1⟩, hxE ▸ (hinv (γ + 1)).2.2.1 hmem_stage⟩
  exact ⟨P, hP_zero, hP_top, hP_norm, hP_comp, hP_dens, hP_lim⟩

end NormedSpace

/-! ### Concrete `ω₁` Non-Vacuity Witnesses on `C₀(Set.Iio ω₁, ℝ)` and `ℓ²(Set.Iio ω₁, ℝ)` -/

namespace ZeroAtInftyContinuousMap

/-- Concrete `ω₁` witness on `C₀(Set.Iio (Ordinal.omega 1 : Ordinal.{0}), ℝ)` with the discrete
topology on `Set.Iio ω₁`: its density character equals `ℵ₁` and it admits a Projective Resolution
of the Identity of length `ω₁`. -/
theorem exists_isProjectiveResolution_Iio_omega_one :
    let _ : TopologicalSpace (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) := ⊥
    TopologicalSpace.densityCharacter
        C₀(Set.Iio (Ordinal.omega 1 : Ordinal.{0}), ℝ) = (Cardinal.aleph 1 : Cardinal.{1}) ∧
      ∃ P : Ordinal.{1} →
          C₀(Set.Iio (Ordinal.omega 1 : Ordinal.{0}), ℝ) →L[ℝ]
            C₀(Set.Iio (Ordinal.omega 1 : Ordinal.{0}), ℝ),
        NormedSpace.IsProjectiveResolution ℝ (Ordinal.omega 1 : Ordinal.{1}) P := by
  have : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    Cardinal.aleph0_lt_mk_iff.mp (by simp)
  let Γ : Type 1 := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
  let _ : TopologicalSpace Γ := ⊥
  have : DiscreteTopology Γ := ⟨rfl⟩
  have hdens : TopologicalSpace.densityCharacter C₀(Γ, ℝ) = (Cardinal.aleph 1 : Cardinal.{1}) := by
    rw [densityCharacter_eq Γ]; simp [Γ]
  have hunc : Cardinal.aleph0 < TopologicalSpace.densityCharacter C₀(Γ, ℝ) := by rw [hdens]; simp
  obtain ⟨P, hP⟩ := isWeaklyCompactlyGenerated.exists_isProjectiveResolution hunc
  have hord : (TopologicalSpace.densityCharacter C₀(Γ, ℝ)).ord =
      (Ordinal.omega 1 : Ordinal.{1}) := by rw [hdens]; simp
  exact ⟨hdens, P, hord ▸ hP⟩

end ZeroAtInftyContinuousMap

namespace lp

/-- On `Set.Iio (Ordinal.omega 1 : Ordinal.{0})`, the non-separable Hilbert sequence space
`ℓ²(Set.Iio ω₁, ℝ)` has density character `ℵ₁` and admits a Projective Resolution of the Identity of
length `ω₁`. -/
theorem exists_isProjectiveResolution_two_Iio_omega_one :
    TopologicalSpace.densityCharacter
        (_root_.lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2) =
      (Cardinal.aleph 1 : Cardinal.{1}) ∧
      ∃ P : Ordinal.{1} →
          _root_.lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2 →L[ℝ]
            _root_.lp (fun _ : Set.Iio (Ordinal.omega 1 : Ordinal.{0}) ↦ ℝ) 2,
        NormedSpace.IsProjectiveResolution ℝ (Ordinal.omega 1 : Ordinal.{1}) P := by
  have : Uncountable (Set.Iio (Ordinal.omega 1 : Ordinal.{0})) :=
    Cardinal.aleph0_lt_mk_iff.mp (by simp)
  let Γ : Type 1 := Set.Iio (Ordinal.omega 1 : Ordinal.{0})
  have hdens : TopologicalSpace.densityCharacter (_root_.lp (fun _ : Γ ↦ ℝ) 2) =
      (Cardinal.aleph 1 : Cardinal.{1}) := by
    rw [densityCharacter_eq Γ (p := 2) ENNReal.ofNat_ne_top]; simp [Γ]
  have hunc : Cardinal.aleph0 < TopologicalSpace.densityCharacter (_root_.lp (fun _ : Γ ↦ ℝ) 2)
    := by
    rw [hdens]; simp
  have hwcg : NormedSpace.IsWeaklyCompactlyGenerated ℝ (_root_.lp (fun _ : Γ ↦ ℝ) 2) :=
    isWeaklyCompactlyGenerated_of_one_lt ENNReal.one_lt_two ENNReal.ofNat_ne_top
  obtain ⟨P, hP⟩ := hwcg.exists_isProjectiveResolution hunc
  have hord : (TopologicalSpace.densityCharacter (_root_.lp (fun _ : Γ ↦ ℝ) 2)).ord =
      (Ordinal.omega 1 : Ordinal.{1}) := by rw [hdens]; simp
  exact ⟨hdens, P, hord ▸ hP⟩

end lp

end PaperLib
