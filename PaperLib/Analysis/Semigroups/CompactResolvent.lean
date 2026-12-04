module

public import PaperLib.Analysis.OperatorSemigroup.Extrapolation
public import PaperLib.Analysis.Semigroups.BochnerDuhamel
public import PaperLib.Analysis.Semigroups.Constructions
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Complexification
public import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
public import TauCeti.Analysis.Semigroups.Group.Unitary
public import TauCeti.Analysis.Semigroups.Multiplication.Lp.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.RestrictScalars
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Semigroups with Compact Resolvent, Arzelà–Ascoli Compactness, and PDE Constructors

This module develops `StronglyContinuousSemigroup.HasCompactResolventSemigroup` on real Banach and
Hilbert spaces: resolvent/graph-projection/extrapolation invariances and graph-norm precompactness;
Arzelà–Ascoli compactness and weak-to-uniform convergence for `S.duhamelBochner` on `[0, T]` (in
`X` and `ExtrapolationSpace S`); Lumer–Phillips, complex Stone unitary realification, and closed
invariant / `ker(A)ᗮ` constructors; and finite- and infinite-dimensional witnesses.

## Main declarations

* `HasCompactResolventSemigroup`, `hasCompactResolventSemigroup_def`,
  `hasCompactResolventSemigroup_iff`, `HasCompactResolventSemigroup.isCompactOperator_resolvent`,
  `hasCompactResolventSemigroup_iff_isCompactOperator_graph_fst`,
  `HasCompactResolventSemigroup.isCompactOperator_embed`,
  `HasCompactResolventSemigroup.semigroup_extrapolation`,
  `HasCompactResolventSemigroup.isCompact_closure_of_mem_domain_bound`,
  `HasCompactResolventSemigroup.isCompact_closure_range_of_norm_le`,
  `HasCompactResolventSemigroup.exists_subseq_tendstoUniformlyOn_duhamelBochner`,
  `HasCompactResolventSemigroup.tendstoUniformlyOn_duhamelBochner_of_tendsto_weak`,
  `HasCompactResolventSemigroup.tendstoUniformlyOn_embed_duhamelBochner_of_tendsto_weak`,
  `hasCompactResolventSemigroup_of_isMDissipative_isCompactOperator_resolvent`,
  `existsUnique_unitary_hasCompactResolventSemigroup_of_isSelfAdjoint`,
  `HasCompactResolventSemigroup.restrict`,
  `StronglyContinuousSemigroup.orthogonal_generatorKer_isInvariant_of_generator_adjoint_eq_neg`,
  `hasCompactResolventSemigroup_id_real`, `not_hasCompactResolventSemigroup_id_lp_two`,
  `hasCompactResolventSemigroup_ofLpMultiplication_nat_lp_two`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology NNReal ENNReal BoundedContinuousFunction lp

namespace TauCeti.Semigroups

namespace StronglyContinuousSemigroup

/-! ### 1. Compact resolvent predicate, graph projection, and precompactness -/

section Predicate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A strongly continuous semigroup `S` has **compact resolvent** when its generator admits a
compact resolvent operator `S.generator.resolvent μ` at some `μ ∈ S.generator.resolventSet`. -/
def HasCompactResolventSemigroup (S : StronglyContinuousSemigroup X) : Prop :=
  ∃ μ ∈ S.generator.resolventSet, IsCompactOperator (S.generator.resolvent μ)

/-- Definitional unfolding of `StronglyContinuousSemigroup.HasCompactResolventSemigroup`. -/
theorem hasCompactResolventSemigroup_def (S : StronglyContinuousSemigroup X) :
    S.HasCompactResolventSemigroup ↔
      ∃ μ ∈ S.generator.resolventSet, IsCompactOperator (S.generator.resolvent μ) := Iff.rfl

/-- Equivalence between `S.HasCompactResolventSemigroup` and `S.generator.HasCompactResolvent`. -/
@[simp, grind =]
theorem hasCompactResolventSemigroup_iff (S : StronglyContinuousSemigroup X) :
    S.HasCompactResolventSemigroup ↔ S.generator.HasCompactResolvent :=
  (LinearPMap.hasCompactResolvent_def (A := S.generator)).symm

/-- If `S` has compact resolvent, then `S.generator.resolvent μ` is a compact operator for every
`μ ∈ S.generator.resolventSet`. -/
theorem HasCompactResolventSemigroup.isCompactOperator_resolvent
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup) {μ : ℝ}
    (hμ : μ ∈ S.generator.resolventSet) : IsCompactOperator (S.generator.resolvent μ) :=
  (hasCompactResolventSemigroup_iff S |>.mp hS).isCompactOperator_resolvent hμ

/-- `S` has compact resolvent if and only if `S.generator.resolvent μ` is compact at a given
`μ ∈ S.generator.resolventSet`. -/
theorem hasCompactResolventSemigroup_iff_isCompactOperator_resolvent
    (S : StronglyContinuousSemigroup X) {μ : ℝ} (hμ : μ ∈ S.generator.resolventSet) :
    S.HasCompactResolventSemigroup ↔ IsCompactOperator (S.generator.resolvent μ) :=
  (hasCompactResolventSemigroup_iff S).trans
    (LinearPMap.hasCompactResolvent_iff_isCompactOperator_resolvent hμ)

end Predicate

section BanachInvariance

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- A $C_0$-semigroup on a real Banach space has compact resolvent if and only if the first
coordinate projection `S.generator.graph →L[ℝ] X` is a compact operator. -/
theorem hasCompactResolventSemigroup_iff_isCompactOperator_graph_fst
    (S : StronglyContinuousSemigroup X) :
    S.HasCompactResolventSemigroup ↔
      IsCompactOperator ((ContinuousLinearMap.fst ℝ X X).comp S.generator.graph.subtypeL) := by
  obtain ⟨ω, _, hb⟩ := S.existsGrowthBound
  have hμ : ω + 1 ∈ S.generator.resolventSet := S.mem_resolventSet_generator hb (lt_add_one ω)
  let R := S.generator.resolvent (ω + 1)
  let P : S.generator.graph →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X X).comp S.generator.graph.subtypeL
  rw [S.hasCompactResolventSemigroup_iff_isCompactOperator_resolvent hμ]
  constructor
  · intro hR
    let L : S.generator.graph →L[ℝ] X :=
      ((ω + 1) • ContinuousLinearMap.fst ℝ X X - ContinuousLinearMap.snd ℝ X X).comp
        S.generator.graph.subtypeL
    have hP : (P : S.generator.graph → X) = R ∘ L := by
      ext1 p
      obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff S.generator).mp p.2
      simp only [P, L, R, Function.comp_apply, ContinuousLinearMap.comp_apply,
        sub_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Submodule.coe_subtypeL, Submodule.coe_subtype]
      rw [← hx1, ← hx2, LinearPMap.resolvent_smul_sub_apply hμ x]
    rw [hP]; exact hR.comp_clm L
  · intro hP
    let J : X →L[ℝ] S.generator.graph :=
      ContinuousLinearMap.codRestrict (R.prod ((ω + 1) • R - ContinuousLinearMap.id ℝ X))
        S.generator.graph fun y ↦ by
          rw [LinearPMap.mem_graph_iff]
          exact ⟨⟨R y, LinearPMap.resolvent_mem_domain hμ y⟩, rfl, LinearPMap.apply_resolvent hμ y⟩
    have hR : (R : X → X) = P ∘ J := rfl
    rw [hR]; exact hP.comp_clm J

/-- If `S` has compact resolvent, then `ExtrapolationSpace.embed S : X →L[ℝ] ExtrapolationSpace S`
is a compact operator. -/
theorem HasCompactResolventSemigroup.isCompactOperator_embed {S : StronglyContinuousSemigroup X}
    (hS : S.HasCompactResolventSemigroup) : IsCompactOperator (ExtrapolationSpace.embed S) := by
  have heq : (ExtrapolationSpace.embed S : X → ExtrapolationSpace S) =
      ((ExtrapolationSpace.canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S) ∘
        (S.generator.resolvent S.extrapolationShift) := by
    ext1 x
    dsimp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [← ExtrapolationSpace.canonicalResolventLi_embed S x, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]; exact (hS.isCompactOperator_resolvent S.extrapolationShift_mem_resolventSet).clm_comp _

/-- `S` has compact resolvent if and only if `ExtrapolationSpace.embed S` is a compact operator. -/
theorem hasCompactResolventSemigroup_iff_isCompactOperator_embed
    (S : StronglyContinuousSemigroup X) :
    S.HasCompactResolventSemigroup ↔ IsCompactOperator (ExtrapolationSpace.embed S) := by
  refine ⟨HasCompactResolventSemigroup.isCompactOperator_embed, fun hemb ↦ ?_⟩
  rw [S.hasCompactResolventSemigroup_iff_isCompactOperator_resolvent
    S.extrapolationShift_mem_resolventSet]
  have heq : (S.generator.resolvent S.extrapolationShift : X → X) =
      (ExtrapolationSpace.canonicalResolventLi S : ExtrapolationSpace S →L[ℝ] X) ∘
        ExtrapolationSpace.embed S := by
    ext1 x; exact (ExtrapolationSpace.canonicalResolventLi_embed S x).symm
  rw [heq]; exact hemb.clm_comp _

/-- Compact resolvent passes from `S` to `ExtrapolationSpace.semigroup S`. -/
theorem HasCompactResolventSemigroup.semigroup_extrapolation {S : StronglyContinuousSemigroup X}
    (hS : S.HasCompactResolventSemigroup) :
    (ExtrapolationSpace.semigroup S).HasCompactResolventSemigroup := by
  obtain ⟨ω, _, hb⟩ := S.existsGrowthBound
  have hμ_ext : ω + 1 ∈ (ExtrapolationSpace.semigroup S).generator.resolventSet :=
    (ExtrapolationSpace.semigroup S).mem_resolventSet_generator
      (ExtrapolationSpace.hasGrowthBound_semigroup S hb) (lt_add_one ω)
  rw [(ExtrapolationSpace.semigroup S).hasCompactResolventSemigroup_iff_isCompactOperator_resolvent
    hμ_ext, ← ExtrapolationSpace.embed_comp_resolventEquiv S hb (lt_add_one ω)]
  exact hS.isCompactOperator_embed.comp_clm _

omit [CompleteSpace X] in
/-- For a semigroup with compact resolvent, the image of any closed ball under
`S.generator.resolvent μ` (`μ ∈ S.generator.resolventSet`) has compact closure. -/
theorem HasCompactResolventSemigroup.isCompact_closure_image_closedBall_resolvent
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup) {μ : ℝ}
    (hμ : μ ∈ S.generator.resolventSet) (r : ℝ) :
    IsCompact (closure (S.generator.resolvent μ '' Metric.closedBall 0 r)) :=
  (hS.isCompactOperator_resolvent hμ).isCompact_closure_image_closedBall r

/-- Precompactness of graph-norm bounded subsets of `S.domain`: any set `s ⊆ S.domain` uniformly
bounded in both `‖x‖` and `‖S.generator x‖` has compact closure in `X`. -/
theorem HasCompactResolventSemigroup.isCompact_closure_of_mem_domain_bound
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup) {s : Set X} {M : ℝ}
    (hs : ∀ x ∈ s, ∃ hx : x ∈ S.domain,
      ‖x‖ ≤ M ∧ ‖S.generator ⟨x, S.generator_domain.symm ▸ hx⟩‖ ≤ M) :
    IsCompact (closure s) := by
  classical
  let P : S.generator.graph →L[ℝ] X :=
    (ContinuousLinearMap.fst ℝ X X).comp S.generator.graph.subtypeL
  have hP := (hasCompactResolventSemigroup_iff_isCompactOperator_graph_fst S).mp hS
  let G : Set S.generator.graph := {p | (p.1).1 ∈ s ∧ ‖(p.1).1‖ ≤ M ∧ ‖(p.1).2‖ ≤ M}
  have hG_bdd : Bornology.IsBounded G := isBounded_iff_forall_norm_le.mpr
    ⟨max M 0, fun p hp ↦ max_le (hp.2.1.trans (le_max_left M 0)) (hp.2.2.trans (le_max_left M 0))⟩
  have hs_sub : s ⊆ P '' G := by
    intro x hx
    obtain ⟨hx_dom, hx_n, hAx_n⟩ := hs x hx
    have hmem : (x, S.generator ⟨x, S.generator_domain.symm ▸ hx_dom⟩) ∈ S.generator.graph := by
      rw [LinearPMap.mem_graph_iff]; exact ⟨⟨x, S.generator_domain.symm ▸ hx_dom⟩, rfl, rfl⟩
    exact ⟨⟨(x, S.generator ⟨x, S.generator_domain.symm ▸ hx_dom⟩), hmem⟩, ⟨hx, hx_n, hAx_n⟩, rfl⟩
  exact (hP.isCompact_closure_image_of_bounded hG_bdd).of_isClosed_subset isClosed_closure
    (closure_mono hs_sub)

/-- Precompactness of graph-norm bounded families in `S.domain`. -/
theorem HasCompactResolventSemigroup.isCompact_closure_range_of_norm_le
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup) {ι : Type*}
    {x : ι → X} {M : ℝ} (hx_dom : ∀ i, x i ∈ S.domain) (hx_norm : ∀ i, ‖x i‖ ≤ M)
    (hAx_norm : ∀ i, ‖S.generator ⟨x i, S.generator_domain.symm ▸ hx_dom i⟩‖ ≤ M) :
    IsCompact (closure (Set.range x)) :=
  hS.isCompact_closure_of_mem_domain_bound fun _ ⟨i, hi⟩ ↦ by
    subst hi; exact ⟨hx_dom i, hx_norm i, hAx_norm i⟩

end BanachInvariance

/-! ### 2. Arzelà–Ascoli compactness of Duhamel trajectories -/

section ArzelaAscoli

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma exists_subseq_duhamelBochner_of_bounds (S : StronglyContinuousSemigroup X)
    (hS : S.HasCompactResolventSemigroup) {T M : ℝ} (hT : 0 ≤ T) {fₙ : ℕ → X}
    (hfₙ_dom : ∀ n, fₙ n ∈ S.domain) (hfₙ_bdd : ∀ n, ‖fₙ n‖ ≤ M)
    (hAfₙ_bdd : ∀ n, ‖S.generator ⟨fₙ n, S.generator_domain.symm ▸ hfₙ_dom n⟩‖ ≤ M)
    {Fₙ gₙ : ℕ → ℝ → X}
    (hFₙ : ∀ n, MemLp (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hgₙ : ∀ n, MemLp (gₙ n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hFgₙ : ∀ n, ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∃ hs : Fₙ n s ∈ S.domain,
      S.generator ⟨Fₙ n s, S.generator_domain.symm ▸ hs⟩ = gₙ n s)
    (hFₙ_bdd : ∀ n, (eLpNorm (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ M)
    (hgₙ_bdd : ∀ n, (eLpNorm (gₙ n) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ M) :
    ∃ u : ℝ → X, ContinuousOn u (Set.Icc 0 T) ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      TendstoUniformlyOn (fun n t ↦ S.duhamelBochner (fₙ (k n)) (Fₙ (k n)) t)
        u atTop (Set.Icc 0 T) := by
  obtain ⟨C, hC1, hC⟩ := S.exists_bound_realOperator_Icc T
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  let M' : ℝ := max M 0
  let R : ℝ := C * M' + C * Real.sqrt T * M'
  let K : Set X := closure {x : X | ∃ hx : x ∈ S.domain,
    ‖x‖ ≤ R ∧ ‖S.generator ⟨x, S.generator_domain.symm ▸ hx⟩‖ ≤ R}
  have hK : IsCompact K := hS.isCompact_closure_of_mem_domain_bound fun _ h ↦ h
  have hf_int : ∀ n, IntegrableOn (Fₙ n) (Set.Ioc 0 T) volume := fun n ↦ by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact (hFₙ n).integrable one_le_two
  have hg_int : ∀ n, IntegrableOn (gₙ n) (Set.Ioc 0 T) volume := fun n ↦ by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact (hgₙ n).integrable one_le_two
  have hu_mem : ∀ n, ∀ t ∈ Set.Icc 0 T, S.duhamelBochner (fₙ n) (Fₙ n) t ∈ K := fun n t ht ↦ by
    refine subset_closure ⟨S.duhamelBochner_mem_domain_of_mem_domain (hfₙ_dom n)
      (hf_int n) (hg_int n) (hFgₙ n) ht, ?_, ?_⟩
    · exact (S.norm_duhamelBochner_le_sqrt_mul_eLpNorm hC (fₙ n) (hFₙ n) ht).trans
        (add_le_add (mul_le_mul_of_nonneg_left ((hfₙ_bdd n).trans (le_max_left M 0)) hC0)
          (mul_le_mul_of_nonneg_left ((hFₙ_bdd n).trans (le_max_left M 0))
            (mul_nonneg hC0 (Real.sqrt_nonneg T))))
    · rw [S.generator_duhamelBochner_of_mem_domain (hfₙ_dom n)
        (hf_int n) (hg_int n) (hFgₙ n) ht]
      exact (S.norm_duhamelBochner_le_sqrt_mul_eLpNorm hC
        (S.generator ⟨fₙ n, S.generator_domain.symm ▸ hfₙ_dom n⟩) (hgₙ n) ht).trans
        (add_le_add (mul_le_mul_of_nonneg_left ((hAfₙ_bdd n).trans (le_max_left M 0)) hC0)
          (mul_le_mul_of_nonneg_left ((hgₙ_bdd n).trans (le_max_left M 0))
            (mul_nonneg hC0 (Real.sqrt_nonneg T))))
  have hu_cont : ∀ n, ContinuousOn (S.duhamelBochner (fₙ n) (Fₙ n)) (Set.Icc 0 T) := fun n ↦
    S.continuousOn_duhamelBochner hT (fₙ n) (hf_int n)
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Φ : ℕ → (Set.Icc 0 T →ᵇ X) := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨_, (hu_cont n).domRestrict⟩
  let L₁ : ℝ := C * M' + C ^ 2 * Real.sqrt T * M'
  let L₂ : ℝ := C * M'
  have hmod_le : ∀ (s t : Set.Icc 0 T) (n : ℕ),
      dist (Φ n s) (Φ n t) ≤ L₁ * dist s t + L₂ * Real.sqrt (dist s t) := by
    have h_ord : ∀ {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (n : ℕ),
        ‖S.duhamelBochner (fₙ n) (Fₙ n) b - S.duhamelBochner (fₙ n) (Fₙ n) a‖ ≤
          L₁ * (b - a) + L₂ * Real.sqrt (b - a) := fun {a b} ha hab hb n ↦ by
      rw [S.duhamelBochner_apply (fₙ n) (Fₙ n) b, S.duhamelBochner_apply (fₙ n) (Fₙ n) a,
        ← S.duhamelBochner_zero_initial (Fₙ n) b, ← S.duhamelBochner_zero_initial (Fₙ n) a,
        show (S.realOperator b (fₙ n) + S.duhamelBochner 0 (Fₙ n) b) -
            (S.realOperator a (fₙ n) + S.duhamelBochner 0 (Fₙ n) a) =
            (S.realOperator b (fₙ n) - S.realOperator a (fₙ n)) +
              (S.duhamelBochner 0 (Fₙ n) b - S.duhamelBochner 0 (Fₙ n) a) by abel]
      have h1 : ‖S.realOperator b (fₙ n) - S.realOperator a (fₙ n)‖ ≤ C * M' * (b - a) :=
        (S.norm_realOperator_sub_le_of_mem_domain (hfₙ_dom n) hC ha hab hb).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hAfₙ_bdd n).trans (le_max_left M 0)) hC0)
            (sub_nonneg.mpr hab))
      have h2 : ‖S.duhamelBochner 0 (Fₙ n) b - S.duhamelBochner 0 (Fₙ n) a‖ ≤
          C * M' * Real.sqrt (b - a) + C ^ 2 * Real.sqrt T * M' * (b - a) :=
        (S.norm_duhamelBochner_sub_le_of_mem_domain hC (hFₙ n) (hgₙ n) (hFgₙ n)
          ha hab hb).trans (add_le_add
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hFₙ_bdd n).trans (le_max_left M 0)) hC0)
            (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hgₙ_bdd n).trans (le_max_left M 0))
              (mul_nonneg (sq_nonneg C) (Real.sqrt_nonneg T))) (sub_nonneg.mpr hab)))
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by dsimp only [L₁, L₂]; ring)
    intro s t n
    have hst : dist (Φ n s) (Φ n t) =
        ‖S.duhamelBochner (fₙ n) (Fₙ n) s.1 - S.duhamelBochner (fₙ n) (Fₙ n) t.1‖ := by
      rw [dist_eq_norm]; rfl
    rw [hst, Subtype.dist_eq, Real.dist_eq]
    rcases le_total t.1 s.1 with hts | hst_le
    · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact h_ord t.2.1 hts s.2.2 n
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst_le)]
      exact h_ord s.2.1 hst_le t.2.2 n
  have hequi : Equicontinuous (fun (p : Set.range Φ) (t : Set.Icc 0 T) ↦
      (p.1 : Set.Icc 0 T → X) t) := by
    have hmod_lim : Tendsto (fun d : ℝ ↦ L₁ * d + L₂ * Real.sqrt d) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun d : ℝ ↦ L₁ * d + L₂ * Real.sqrt d :=
        (continuous_const.mul continuous_id).add (continuous_const.mul Real.continuous_sqrt)
      simpa only [mul_zero, Real.sqrt_zero, add_zero] using hcont.continuousAt (x := 0) |>.tendsto
    have hbase : Equicontinuous (fun n (t : Set.Icc 0 T) ↦ Φ n t) :=
      Metric.equicontinuous_of_continuity_modulus (fun d ↦ L₁ * d + L₂ * Real.sqrt d)
        hmod_lim (fun n t ↦ Φ n t) hmod_le
    exact fun t U hU ↦ (hbase t U hU).mono fun y hy ⟨_, n, rfl⟩ ↦ hy n
  have hcomp_set : IsCompact (closure (Set.range Φ)) :=
    BoundedContinuousFunction.arzela_ascoli K hK (Set.range Φ)
      (by intro _ t; rintro ⟨n, rfl⟩; exact hu_mem n t.1 t.2) hequi
  obtain ⟨φ, -, k, hk, hlim⟩ := hcomp_set.isSeqCompact (fun n ↦ subset_closure ⟨n, rfl⟩)
  let clamp : ℝ → Set.Icc 0 T := fun t ↦
    ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _
  let u : ℝ → X := fun t ↦ φ (clamp t)
  refine ⟨u, (φ.continuous.comp hclamp_cont).continuousOn, k, hk, ?_⟩
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformly_iff.mp hlim) ε hε] with n hn t ht
  have hclamp_eq : clamp t = ⟨t, ht⟩ := Subtype.ext (by simp [clamp, ht.1, ht.2])
  have hval := hn ⟨t, ht⟩
  simpa only [u, hclamp_eq, Function.comp_apply, Φ, BoundedContinuousFunction.mkOfCompact_apply,
    ContinuousMap.coe_mk, Set.domRestrict_apply] using hval

/-- **Arzelà–Ascoli compactness of Duhamel trajectories (`th:CompactnessInC`)**: on `[0, T]`
(`0 ≤ T`), if `S` has compact resolvent, `(fₙ)` is bounded in graph norm on `S.domain`, and `(Fₙ)`
is bounded in `L²(0, T; dom(S.generator))`, then `S.duhamelBochner (fₙ n) (Fₙ n)` admits a
subsequence converging uniformly on `[0, T]` to a continuous limit. -/
theorem HasCompactResolventSemigroup.exists_subseq_tendstoUniformlyOn_duhamelBochner
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup) {T M : ℝ}
    (hT : 0 ≤ T) {fₙ : ℕ → X} (hfₙ_dom : ∀ n, fₙ n ∈ S.domain) (hfₙ_bdd : ∀ n, ‖fₙ n‖ ≤ M)
    (hAfₙ_bdd : ∀ n, ‖S.generator ⟨fₙ n, S.generator_domain.symm ▸ hfₙ_dom n⟩‖ ≤ M)
    {Fₙ gₙ : ℕ → ℝ → X}
    (hFₙ : ∀ n, MemLp (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hgₙ : ∀ n, MemLp (gₙ n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hFgₙ : ∀ n, ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∃ hs : Fₙ n s ∈ S.domain,
      S.generator ⟨Fₙ n s, S.generator_domain.symm ▸ hs⟩ = gₙ n s)
    (hFₙ_bdd : ∀ n, (eLpNorm (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ M)
    (hgₙ_bdd : ∀ n, (eLpNorm (gₙ n) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ M) :
    ∃ u : ℝ → X, ContinuousOn u (Set.Icc 0 T) ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      TendstoUniformlyOn (fun n t ↦ S.duhamelBochner (fₙ (k n)) (Fₙ (k n)) t)
        u atTop (Set.Icc 0 T) :=
  exists_subseq_duhamelBochner_of_bounds S hS hT hfₙ_dom hfₙ_bdd hAfₙ_bdd hFₙ hgₙ hFgₙ
    hFₙ_bdd hgₙ_bdd

end ArzelaAscoli

section HilbertCompactness

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private lemma tendstoUniformlyOn_of_subseq_tendsto {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {uₙ : ℕ → ℝ → E} {u : ℝ → E}
    (huₙ : ∀ n, ContinuousOn (uₙ n) (Set.Icc 0 T)) (hu : ContinuousOn u (Set.Icc 0 T))
    (hsub : ∀ j : ℕ → ℕ, StrictMono j → ∃ k : ℕ → ℕ, StrictMono k ∧
      TendstoUniformlyOn (fun m t ↦ uₙ (j (k m)) t) u atTop (Set.Icc 0 T)) :
    TendstoUniformlyOn uₙ u atTop (Set.Icc 0 T) := by
  have : CompactSpace (Set.Icc 0 T) := isCompact_iff_compactSpace.mp isCompact_Icc
  let φ_u : Set.Icc 0 T →ᵇ E := BoundedContinuousFunction.mkOfCompact ⟨_, hu.domRestrict⟩
  let Φ : ℕ → (Set.Icc 0 T →ᵇ E) := fun n ↦
    BoundedContinuousFunction.mkOfCompact ⟨_, (huₙ n).domRestrict⟩
  have hlim : Tendsto Φ atTop (𝓝 φ_u) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨j, hj_mono, hj_ge⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr hfreq)
    obtain ⟨k, _, hv⟩ := hsub j hj_mono
    have hΦ_tend : Tendsto (fun m ↦ Φ (j (k m))) atTop (𝓝 φ_u) := by
      rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
      intro δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hv δ hδ] with m hm t
      simpa only [φ_u, Φ, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
        Set.domRestrict_apply] using hm t.1 t.2
    obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hΦ_tend ε hε
    exact (hj_ge (k m)).not_gt (hm m le_rfl)
  rw [BoundedContinuousFunction.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hlim ε hε] with n hn t ht
  simpa only [φ_u, Φ, BoundedContinuousFunction.mkOfCompact_apply, ContinuousMap.coe_mk,
    Set.domRestrict_apply] using hn ⟨t, ht⟩

/-- **Full-sequence uniform convergence under weak convergence**: on a real Hilbert space `X`, if
`S` has compact resolvent, `(fₙ)` is graph-norm bounded and converges weakly to `f` in `X`, and
`(Fₙ)` is bounded in `L²(0, T; dom(S.generator))` and converges weakly to `F` in `L²(0, T; X)`,
then `S.duhamelBochner (fₙ n) (Fₙ n)` converges uniformly on `[0, T]` to `S.duhamelBochner f F`.
-/
theorem HasCompactResolventSemigroup.tendstoUniformlyOn_duhamelBochner_of_tendsto_weak
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup) {T M : ℝ}
    (hT : 0 ≤ T) {fₙ : ℕ → X} {f : X} (hfₙ_dom : ∀ n, fₙ n ∈ S.domain)
    (hfₙ_bdd : ∀ n, ‖fₙ n‖ ≤ M)
    (hAfₙ_bdd : ∀ n, ‖S.generator ⟨fₙ n, S.generator_domain.symm ▸ hfₙ_dom n⟩‖ ≤ M)
    (hf_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (fₙ n)) atTop (𝓝 (toWeakSpace ℝ X f)))
    {Fₙ gₙ : ℕ → ℝ → X} {F : ℝ → X}
    (hFₙ : ∀ n, MemLp (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hgₙ : ∀ n, MemLp (gₙ n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hFgₙ : ∀ n, ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), ∃ hs : Fₙ n s ∈ S.domain,
      S.generator ⟨Fₙ n s, S.generator_domain.symm ▸ hs⟩ = gₙ n s)
    (hFₙ_bdd : ∀ n, (eLpNorm (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ M)
    (hgₙ_bdd : ∀ n, (eLpNorm (gₙ n) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ M)
    (hF : MemLp F 2 (volume.restrict (Set.Ioo 0 T)))
    (hF_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T)))
      ((hFₙ n).toLp (Fₙ n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T))) (hF.toLp F)))) :
    TendstoUniformlyOn (fun n t ↦ S.duhamelBochner (fₙ n) (Fₙ n) t)
      (fun t ↦ S.duhamelBochner f F t) atTop (Set.Icc 0 T) := by
  have hf_int : ∀ n, IntegrableOn (Fₙ n) (Set.Ioc 0 T) volume := fun n ↦ by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact (hFₙ n).integrable one_le_two
  have hF_int : IntegrableOn F (Set.Ioc 0 T) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact hF.integrable one_le_two
  refine tendstoUniformlyOn_of_subseq_tendsto
    (fun n ↦ S.continuousOn_duhamelBochner hT (fₙ n) (hf_int n))
    (S.continuousOn_duhamelBochner hT f hF_int) fun j hj_mono ↦ ?_
  obtain ⟨v, _, k, hk_mono, hv⟩ := exists_subseq_duhamelBochner_of_bounds S hS hT
    (fun m ↦ hfₙ_dom (j m)) (fun m ↦ hfₙ_bdd (j m)) (fun m ↦ hAfₙ_bdd (j m))
    (fun m ↦ hFₙ (j m)) (fun m ↦ hgₙ (j m)) (fun m ↦ hFgₙ (j m))
    (fun m ↦ hFₙ_bdd (j m)) (fun m ↦ hgₙ_bdd (j m))
  refine ⟨k, hk_mono, ?_⟩
  have hv_eq : ∀ t ∈ Set.Icc 0 T, v t = S.duhamelBochner f F t := fun t ht ↦ by
    have hw_pt : Tendsto (fun m ↦ S.duhamelBochner (fₙ (j (k m))) (Fₙ (j (k m))) t)
        atTop (𝓝 (v t)) :=
      Metric.tendsto_nhds.mpr fun δ hδ ↦
        (Metric.tendstoUniformlyOn_iff.mp hv δ hδ).mono fun m hm ↦ by
          rw [dist_comm]; exact hm t ht
    have hw_w1 := (toWeakSpaceCLM ℝ X).continuous.continuousAt.tendsto.comp hw_pt
    have hw_w2 := S.tendsto_toWeakSpace_duhamelBochner_of_memLp ht
      (hf_weak.comp (hj_mono.comp hk_mono).tendsto_atTop)
      (fun m ↦ hFₙ (j (k m))) hF (hF_weak.comp (hj_mono.comp hk_mono).tendsto_atTop)
    exact (toWeakSpace ℝ X).injective (tendsto_nhds_unique hw_w1 hw_w2)
  exact hv.congr_right fun t ht ↦ hv_eq t ht

private lemma semigroup_generator_embed_eq (S : StronglyContinuousSemigroup X) (x : X) :
    (ExtrapolationSpace.semigroup S).generator ⟨ExtrapolationSpace.embed S x,
      (ExtrapolationSpace.semigroup S).generator_domain.symm ▸
        S.embed_mem_semigroup_domain x⟩ =
      (ExtrapolationSpace.canonicalResolventLi S).symm
        (S.extrapolationShift • S.generator.resolvent S.extrapolationShift x - x) := by
  let y : X := S.generator.resolvent S.extrapolationShift x
  have hy_gen : y ∈ S.generator.domain :=
    LinearPMap.resolvent_mem_domain S.extrapolationShift_mem_resolventSet x
  have hy : y ∈ S.domain := by rwa [S.generator_domain] at hy_gen
  have h_emb : ExtrapolationSpace.embed S x =
      (ExtrapolationSpace.canonicalResolventLi S).symm y := by
    dsimp only [y]
    rw [← ExtrapolationSpace.canonicalResolventLi_embed S x, LinearIsometryEquiv.symm_apply_apply]
  have htend : Tendsto (fun t : ℝ ↦ (1 / t) •
      ((ExtrapolationSpace.semigroup S).realOperator t (ExtrapolationSpace.embed S x) -
        ExtrapolationSpace.embed S x)) (𝓝[>] 0)
      (𝓝 ((ExtrapolationSpace.canonicalResolventLi S).symm (S.generator ⟨y, hy_gen⟩))) := by
    refine ((ExtrapolationSpace.canonicalResolventLi S).symm.continuous.continuousAt.tendsto.comp
      (S.generator_tendsto ⟨y, hy⟩)).congr fun t ↦ ?_
    change (ExtrapolationSpace.canonicalResolventLi S).symm ((1 / t) • (S.realOperator t y - y)) = _
    rw [_root_.map_smul, _root_.map_sub, (ExtrapolationSpace.semigroup S).realOperator_def,
      S.realOperator_def, ExtrapolationSpace.semigroup_apply, h_emb,
      LinearIsometryEquiv.apply_symm_apply]
  have heq := (ExtrapolationSpace.semigroup S).generator_eq_of_tendsto
    (S.embed_mem_semigroup_domain x) htend
  rw [heq, LinearPMap.apply_resolvent S.extrapolationShift_mem_resolventSet x]

/-- **Extrapolated Arzelà–Ascoli uniform convergence (`rem:complcont`)**: on a real Hilbert space
`X`, if `S` has compact resolvent, `(xₙ)` is bounded and converges weakly to `x` in `X`, and
`(Fₙ)` is bounded in `L²(0, T; X)` and converges weakly to `F` in `L²(0, T; X)`, then
`ExtrapolationSpace.embed S (S.duhamelBochner (xₙ n) (Fₙ n) t)` converges uniformly on `[0, T]` to
`ExtrapolationSpace.embed S (S.duhamelBochner x F t)`. -/
theorem HasCompactResolventSemigroup.tendstoUniformlyOn_embed_duhamelBochner_of_tendsto_weak
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup) {T M : ℝ}
    (hT : 0 ≤ T) {xₙ : ℕ → X} {x : X} (hxₙ_bdd : ∀ n, ‖xₙ n‖ ≤ M)
    (hx_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (xₙ n)) atTop (𝓝 (toWeakSpace ℝ X x)))
    {Fₙ : ℕ → ℝ → X} {F : ℝ → X}
    (hFₙ : ∀ n, MemLp (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T)))
    (hFₙ_bdd : ∀ n, (eLpNorm (Fₙ n) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ M)
    (hF : MemLp F 2 (volume.restrict (Set.Ioo 0 T)))
    (hF_weak : Tendsto (fun n ↦ toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T)))
      ((hFₙ n).toLp (Fₙ n))) atTop
      (𝓝 (toWeakSpace ℝ (Lp X 2 (volume.restrict (Set.Ioo 0 T))) (hF.toLp F)))) :
    TendstoUniformlyOn (fun n t ↦ ExtrapolationSpace.embed S (S.duhamelBochner (xₙ n) (Fₙ n) t))
      (fun t ↦ ExtrapolationSpace.embed S (S.duhamelBochner x F t)) atTop (Set.Icc 0 T) := by
  let S_ext := ExtrapolationSpace.semigroup S
  have hS_ext : S_ext.HasCompactResolventSemigroup := hS.semigroup_extrapolation
  let L_ext : X →L[ℝ] ExtrapolationSpace S :=
    ((ExtrapolationSpace.canonicalResolventLi S).symm : X →L[ℝ] ExtrapolationSpace S).comp
      (S.extrapolationShift • S.generator.resolvent S.extrapolationShift -
        ContinuousLinearMap.id ℝ X)
  let K_ext : ℝ := max ‖ExtrapolationSpace.embed S‖ ‖L_ext‖
  have hK_ext : 0 ≤ K_ext := le_max_of_le_left (norm_nonneg _)
  let M_ext : ℝ := K_ext * max M 0
  have hf_int : ∀ n, IntegrableOn (Fₙ n) (Set.Ioc 0 T) volume := fun n ↦ by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact (hFₙ n).integrable one_le_two
  have hF_int : IntegrableOn F (Set.Ioc 0 T) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]; exact hF.integrable one_le_two
  refine tendstoUniformlyOn_of_subseq_tendsto
    (fun n ↦ (ExtrapolationSpace.embed S).continuous.comp_continuousOn
      (S.continuousOn_duhamelBochner hT (xₙ n) (hf_int n)))
    ((ExtrapolationSpace.embed S).continuous.comp_continuousOn
      (S.continuousOn_duhamelBochner hT x hF_int)) fun j hj_mono ↦ ?_
  have h_emb_bdd : ∀ m, ‖ExtrapolationSpace.embed S (xₙ (j m))‖ ≤ M_ext := fun m ↦
    ((ExtrapolationSpace.embed S).le_opNorm _).trans <|
      mul_le_mul (le_max_left _ _) ((hxₙ_bdd _).trans (le_max_left M 0)) (norm_nonneg _) hK_ext
  have h_Aemb_bdd : ∀ m, ‖S_ext.generator ⟨ExtrapolationSpace.embed S (xₙ (j m)),
      S_ext.generator_domain.symm ▸ S.embed_mem_semigroup_domain (xₙ (j m))⟩‖ ≤ M_ext :=
    fun m ↦ by
      rw [semigroup_generator_embed_eq S (xₙ (j m))]
      exact (L_ext.le_opNorm _).trans <|
        mul_le_mul (le_max_right _ _) ((hxₙ_bdd _).trans (le_max_left M 0)) (norm_nonneg _) hK_ext
  have h_CLM_eLp : ∀ (A : X →L[ℝ] ExtrapolationSpace S) {φ : ℝ → X},
      MemLp φ 2 (volume.restrict (Set.Ioo 0 T)) →
      (eLpNorm (fun s ↦ A (φ s)) 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤
        ‖A‖ * (eLpNorm φ 2 (volume.restrict (Set.Ioo 0 T))).toReal := fun A φ hφ ↦ by
    have hle : eLpNorm (fun s ↦ A (φ s)) 2 (volume.restrict (Set.Ioo 0 T)) ≤
        eLpNorm (‖A‖ • φ) 2 (volume.restrict (Set.Ioo 0 T)) :=
      eLpNorm_mono_ae (A.continuous.comp_aestronglyMeasurable hφ.aestronglyMeasurable)
        (ae_of_all _ fun s ↦ (A.le_opNorm (φ s)).trans_eq
          (by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]))
    rw [eLpNorm_const_smul] at hle
    have h_en : (‖‖A‖‖ₑ : ℝ≥0∞) ≠ ⊤ := eNorm_ne_top
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top h_en hφ.eLpNorm_ne_top) hle
    rwa [ENNReal.toReal_mul, toReal_eNorm, norm_norm] at hreal
  obtain ⟨v, _, k, hk_mono, hv⟩ := exists_subseq_duhamelBochner_of_bounds S_ext hS_ext hT
    (fun m ↦ S.embed_mem_semigroup_domain (xₙ (j m))) h_emb_bdd h_Aemb_bdd
    (fun m ↦ (ExtrapolationSpace.embed S).comp_memLp' (hFₙ (j m)))
    (fun m ↦ L_ext.comp_memLp' (hFₙ (j m)))
    (fun m ↦ ae_of_all _ fun s ↦ ⟨S.embed_mem_semigroup_domain _,
      semigroup_generator_embed_eq S (Fₙ (j m) s)⟩)
    (fun m ↦ (h_CLM_eLp _ (hFₙ (j m))).trans <|
      mul_le_mul (le_max_left _ _) ((hFₙ_bdd _).trans (le_max_left M 0))
        ENNReal.toReal_nonneg hK_ext)
    (fun m ↦ (h_CLM_eLp _ (hFₙ (j m))).trans <|
      mul_le_mul (le_max_right _ _) ((hFₙ_bdd _).trans (le_max_left M 0))
        ENNReal.toReal_nonneg hK_ext)
  have hv_eq : ∀ t ∈ Set.Icc 0 T,
      v t = ExtrapolationSpace.embed S (S.duhamelBochner x F t) := fun t ht ↦ by
    have hw_pt : Tendsto (fun m ↦ ExtrapolationSpace.embed S
        (S.duhamelBochner (xₙ (j (k m))) (Fₙ (j (k m))) t)) atTop (𝓝 (v t)) :=
      Metric.tendsto_nhds.mpr fun δ hδ ↦
        (Metric.tendstoUniformlyOn_iff.mp hv δ hδ).mono fun m hm ↦ by
          have hm' := hm t ht
          dsimp only [Function.comp_def] at hm'
          rw [← S.embed_duhamelBochner (xₙ (j (k m)))
            ((hf_int (j (k m))).mono_set (Set.Ioc_subset_Ioc_right ht.2))] at hm'
          rwa [dist_comm] at hm'
    have hw_w1 :=
      (toWeakSpaceCLM ℝ (ExtrapolationSpace S)).continuous.continuousAt.tendsto.comp hw_pt
    have hw_X := S.tendsto_toWeakSpace_duhamelBochner_of_memLp ht
      (hx_weak.comp (hj_mono.comp hk_mono).tendsto_atTop)
      (fun m ↦ hFₙ (j (k m))) hF (hF_weak.comp (hj_mono.comp hk_mono).tendsto_atTop)
    have hw_w2 : Tendsto (fun m ↦ toWeakSpace ℝ (ExtrapolationSpace S)
        (ExtrapolationSpace.embed S (S.duhamelBochner (xₙ (j (k m))) (Fₙ (j (k m))) t)))
        atTop (𝓝 (toWeakSpace ℝ (ExtrapolationSpace S)
          (ExtrapolationSpace.embed S (S.duhamelBochner x F t)))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro ψ
      exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_X)
        (ψ.comp (ExtrapolationSpace.embed S))
    exact (toWeakSpace ℝ (ExtrapolationSpace S)).injective (tendsto_nhds_unique hw_w1 hw_w2)
  refine ⟨k, hk_mono, ?_⟩
  have hv' : TendstoUniformlyOn (fun m t ↦ S_ext.duhamelBochner
      (ExtrapolationSpace.embed S (xₙ (j (k m))))
      (fun s ↦ ExtrapolationSpace.embed S (Fₙ (j (k m)) s)) t)
      (fun t ↦ ExtrapolationSpace.embed S (S.duhamelBochner x F t)) atTop (Set.Icc 0 T) :=
    hv.congr_right fun t ht ↦ hv_eq t ht
  exact hv'.congr (Eventually.of_forall fun m t ht ↦
    (S.embed_duhamelBochner (xₙ (j (k m)))
      ((hf_int (j (k m))).mono_set (Set.Ioc_subset_Ioc_right ht.2))).symm)

end HilbertCompactness

end StronglyContinuousSemigroup

/-! ### 3. Constructors for PDE, Stone unitary, and orthogonal-complement semigroups -/

section Constructors

/-- Any semigroup whose generator equals `A` with `IsCompactOperator (A.resolvent μ)` at some
`μ ∈ A.resolventSet` satisfies `HasCompactResolventSemigroup`. -/
theorem hasCompactResolventSemigroup_of_generator_eq_of_isCompactOperator_resolvent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {S : StronglyContinuousSemigroup X}
    {A : X →ₗ.[ℝ] X} (hgen : S.generator = A) {μ : ℝ} (hμ : μ ∈ A.resolventSet)
    (hcomp : IsCompactOperator (A.resolvent μ)) : S.HasCompactResolventSemigroup :=
  ⟨μ, hgen.symm ▸ hμ, hgen.symm ▸ hcomp⟩

/-- **Lumer–Phillips compact-resolvent constructor**: if `A` is densely defined and m-dissipative
on a real Banach space and `A.resolvent μ` is compact at some `μ ∈ A.resolventSet`, then the
Yosida limit contraction semigroup `hA.yosidaLimitSemigroup hdense` has compact resolvent. -/
theorem hasCompactResolventSemigroup_of_isMDissipative_isCompactOperator_resolvent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {A : X →ₗ.[ℝ] X}
    (hA : IsMDissipative A) (hdense : Dense (A.domain : Set X)) {μ : ℝ}
    (hμ : μ ∈ A.resolventSet) (hcomp : IsCompactOperator (A.resolvent μ)) :
    (hA.yosidaLimitSemigroup hdense).toStronglyContinuousSemigroup.HasCompactResolventSemigroup :=
  hasCompactResolventSemigroup_of_generator_eq_of_isCompactOperator_resolvent
    (hA.yosidaLimitSemigroup_generator hdense) hμ hcomp

section ComplexStone

open TauCeti WithLp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma isCompactOperator_complexifyL2_clm {T : H →L[ℝ] H} (hT : IsCompactOperator T) :
    IsCompactOperator (T.complexifyL2 :
      WithLp 2 (Complexification H) → WithLp 2 (Complexification H)) := by
  let e : WithLp 2 (Complexification H) ≃L[ℝ] H × H :=
    (WithLp.complexificationEquivProd H).toContinuousLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H)
  let M : H × H →L[ℝ] H × H := T.prodMap T
  have hdecomp : (T.complexifyL2 : WithLp 2 (Complexification H) → WithLp 2 (Complexification H)) =
      (e.symm : H × H →L[ℝ] WithLp 2 (Complexification H)) ∘ M ∘
        (e : WithLp 2 (Complexification H) →L[ℝ] H × H) := by
    ext1 z
    apply ofLp_injective 2
    apply Complexification.ext <;> simp [e, M]
  have hM : IsCompactOperator (M : H × H → H × H) := by
    have hM_eq : (M : H × H → H × H) =
        ⇑((ContinuousLinearMap.inl ℝ H H).comp (T.comp (ContinuousLinearMap.fst ℝ H H))) +
          ⇑((ContinuousLinearMap.inr ℝ H H).comp (T.comp (ContinuousLinearMap.snd ℝ H H))) := by
      ext1 p; rcases p with ⟨a, b⟩; apply Prod.ext <;> simp [M]
    have h1 : IsCompactOperator ⇑((ContinuousLinearMap.inl ℝ H H).comp
        (T.comp (ContinuousLinearMap.fst ℝ H H))) :=
      (hT.comp_clm (ContinuousLinearMap.fst ℝ H H)).clm_comp (ContinuousLinearMap.inl ℝ H H)
    have h2 : IsCompactOperator ⇑((ContinuousLinearMap.inr ℝ H H).comp
        (T.comp (ContinuousLinearMap.snd ℝ H H))) :=
      (hT.comp_clm (ContinuousLinearMap.snd ℝ H H)).clm_comp (ContinuousLinearMap.inr ℝ H H)
    rw [hM_eq]; exact h1.add h2
  rw [hdecomp]; exact (hM.clm_comp _).comp_clm _

omit [CompleteSpace H] in
private lemma hasCompactResolvent_complexifyL2 {A : H →ₗ.[ℝ] H}
    (hA : A.HasCompactResolvent) : A.complexifyL2.HasCompactResolvent := by
  obtain ⟨μ, hμ, hcomp⟩ := LinearPMap.hasCompactResolvent_def.mp hA
  let Rℂ : WithLp 2 (Complexification H) →L[ℂ] WithLp 2 (Complexification H) :=
    (A.resolvent μ).complexifyL2
  have hres : LinearPMap.IsResolventAt A.complexifyL2 (μ : ℂ) Rℂ := by
    refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
    · rw [A.mem_complexifyL2_domain]
      dsimp only [Rℂ]
      rw [ContinuousLinearMap.ofLp_complexifyL2_apply, ContinuousLinearMap.complexify_apply_re,
        ContinuousLinearMap.complexify_apply_im]
      exact ⟨LinearPMap.resolvent_mem_domain hμ z.ofLp.re,
        LinearPMap.resolvent_mem_domain hμ z.ofLp.im⟩
    · apply ofLp_injective 2; apply Complexification.ext
      · simpa [Rℂ] using LinearPMap.smul_sub_apply_resolvent hμ z.ofLp.re
      · simpa [Rℂ] using LinearPMap.smul_sub_apply_resolvent hμ z.ofLp.im
    · apply ofLp_injective 2; apply Complexification.ext
      · simpa [Rℂ] using LinearPMap.resolvent_smul_sub_apply hμ
          ⟨z.val.ofLp.re, ((A.mem_complexifyL2_domain _).1 z.property).1⟩
      · simpa [Rℂ] using LinearPMap.resolvent_smul_sub_apply hμ
          ⟨z.val.ofLp.im, ((A.mem_complexifyL2_domain _).1 z.property).2⟩
  rw [LinearPMap.hasCompactResolvent_def]
  refine ⟨(μ : ℂ), hres.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres]
  exact isCompactOperator_complexifyL2_clm hcomp

private lemma hasCompactResolvent_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B : E →ₗ.[ℂ] E} (hB : B.HasCompactResolvent) {c : ℂ} (hc : c ≠ 0) :
    (c • B).HasCompactResolvent := by
  obtain ⟨μ, hμ, hcomp⟩ := LinearPMap.hasCompactResolvent_def.mp hB
  let R := c⁻¹ • B.resolvent μ
  have hres : LinearPMap.IsResolventAt (c • B) (c * μ) R := by
    refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [LinearPMap.smul_domain]
      exact Submodule.smul_mem _ _ (LinearPMap.resolvent_mem_domain hμ y)
    · have hdom2 : B.resolvent μ y ∈ B.domain := LinearPMap.resolvent_mem_domain hμ y
      have hdom1 : c⁻¹ • B.resolvent μ y ∈ (c • B).domain := by
        rw [LinearPMap.smul_domain]; exact Submodule.smul_mem _ _ hdom2
      have hlin : (c • B) ⟨c⁻¹ • B.resolvent μ y, hdom1⟩ = B ⟨B.resolvent μ y, hdom2⟩ := by
        rw [LinearPMap.smul_apply]
        change c • B (c⁻¹ • ⟨B.resolvent μ y, hdom2⟩) = B ⟨B.resolvent μ y, hdom2⟩
        rw [B.map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
      change (c * μ) • (c⁻¹ • B.resolvent μ y) - (c • B) ⟨c⁻¹ • B.resolvent μ y, hdom1⟩ = y
      rw [hlin, smul_smul, show (c * μ) * c⁻¹ = μ by field_simp [hc]]
      exact LinearPMap.smul_sub_apply_resolvent hμ y
    · have hxB : (x : E) ∈ B.domain := by simp [LinearPMap.smul_domain]
      have hlin : (c • B) x = c • B ⟨x, hxB⟩ := LinearPMap.smul_apply c B x
      change c⁻¹ • B.resolvent μ ((c * μ) • (x : E) - (c • B) x) = (x : E)
      rw [hlin, mul_smul, ← smul_sub, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      exact LinearPMap.resolvent_smul_sub_apply hμ ⟨x, hxB⟩
  rw [LinearPMap.hasCompactResolvent_def]
  refine ⟨c * μ, hres.mem_resolventSet, ?_⟩
  rw [LinearPMap.resolvent_eq_of_isResolventAt hres, FunLike.coe_smul]
  exact hcomp.smul c⁻¹

/-- **Stone unitary realification with compact resolvent**: if `A : H →ₗ.[ℝ] H` is self-adjoint
on `H` with compact resolvent (`A.HasCompactResolvent`), then `i • A.complexifyL2` generates a
unique unitary $C_0$-group `U` on `WithLp 2 (TauCeti.Complexification H)` whose forward and
backward real contraction semigroups both satisfy `HasCompactResolventSemigroup`. -/
theorem existsUnique_unitary_hasCompactResolventSemigroup_of_isSelfAdjoint
    {A : H →ₗ.[ℝ] H} (hA : IsSelfAdjoint A) (hA_comp : A.HasCompactResolvent) :
    ∃! U : StronglyContinuousGroup (WithLp 2 (Complexification H)),
      ∃ hU : U.IsUnitary, U.complexGenerator hU = Complex.I • A.complexifyL2 ∧
        U.toSemigroup.HasCompactResolventSemigroup ∧
        U.reflect.toSemigroup.HasCompactResolventSemigroup := by
  have hAℂ : IsSelfAdjoint A.complexifyL2 := (LinearPMap.isSelfAdjoint_complexifyL2_iff A).mpr hA
  have hcomp_I : (Complex.I • A.complexifyL2).HasCompactResolvent :=
    hasCompactResolvent_smul (hasCompactResolvent_complexifyL2 hA_comp) Complex.I_ne_zero
  obtain ⟨U, ⟨hU, hU_gen⟩, huniq⟩ := hAℂ.existsUnique_isUnitary_complexGenerator_eq_I_smul
  have hres_fwd : U.toSemigroup.HasCompactResolventSemigroup := by
    rw [StronglyContinuousSemigroup.hasCompactResolventSemigroup_iff]
    have hgen_eq : U.toSemigroup.generator = (Complex.I • A.complexifyL2).restrictScalars ℝ := by
      rw [← hU_gen, ← U.generator_def, U.complexGenerator_restrictScalars hU]
    rw [hgen_eq]
    have h1_mem : (1 : ℝ) ∈ ((Complex.I • A.complexifyL2).restrictScalars ℝ).resolventSet := by
      rw [LinearPMap.mem_resolventSet_restrictScalars_iff, LinearPMap.mem_resolventSet_iff]
      have hnegI_mem := hAℂ.mem_resolventSet_of_im_ne_zero (z := -Complex.I)
        (by simp : RCLike.im (-Complex.I) ≠ 0)
      refine ⟨(-Complex.I) • A.complexifyL2.resolvent (-Complex.I), fun y ↦ ?_, ?_, ?_⟩
      · rw [LinearPMap.smul_domain]
        exact Submodule.smul_mem _ _ (LinearPMap.resolvent_mem_domain hnegI_mem y)
      · intro y
        have hdom2 := LinearPMap.resolvent_mem_domain hnegI_mem y
        have hdom1 : (-Complex.I) • A.complexifyL2.resolvent (-Complex.I) y ∈
            (Complex.I • A.complexifyL2).domain := by
          rw [LinearPMap.smul_domain]; exact Submodule.smul_mem _ _ hdom2
        have hlin : (Complex.I • A.complexifyL2) ⟨_, hdom1⟩ =
            A.complexifyL2 ⟨A.complexifyL2.resolvent (-Complex.I) y, hdom2⟩ := by
          rw [LinearPMap.smul_apply]
          change Complex.I • A.complexifyL2 ((-Complex.I) • ⟨_, hdom2⟩) = _
          rw [A.complexifyL2.map_smul, smul_smul]; simp
        change (1 : ℂ) • _ - (Complex.I • A.complexifyL2) ⟨_, hdom1⟩ = y
        rw [one_smul, hlin]
        simpa [neg_smul] using LinearPMap.smul_sub_apply_resolvent hnegI_mem y
      · intro x
        have hxB : (x : WithLp 2 (Complexification H)) ∈ A.complexifyL2.domain := by
          simpa only [LinearPMap.smul_domain] using x.2
        have hlin : (Complex.I • A.complexifyL2) x = Complex.I • A.complexifyL2 ⟨x, hxB⟩ :=
          LinearPMap.smul_apply _ _ x
        change (-Complex.I) • A.complexifyL2.resolvent (-Complex.I)
          ((1 : ℂ) • (x : WithLp 2 (Complexification H)) - (Complex.I • A.complexifyL2) x) = _
        rw [one_smul, hlin]
        have heq : (x : WithLp 2 (Complexification H)) - Complex.I • A.complexifyL2 ⟨x, hxB⟩ =
            Complex.I • ((-Complex.I) • (x : WithLp 2 (Complexification H)) -
              A.complexifyL2 ⟨x, hxB⟩) := by
          rw [smul_sub, smul_smul]; simp
        rw [heq, map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
        exact LinearPMap.resolvent_smul_sub_apply hnegI_mem ⟨x, hxB⟩
    rw [LinearPMap.hasCompactResolvent_def]
    refine ⟨1, h1_mem, ?_⟩
    rw [← LinearPMap.restrictScalars_resolvent h1_mem]
    exact hcomp_I.isCompactOperator_resolvent
      (LinearPMap.mem_resolventSet_restrictScalars_iff.mp h1_mem)
  have hres_bwd : U.reflect.toSemigroup.HasCompactResolventSemigroup := by
    rw [StronglyContinuousSemigroup.hasCompactResolventSemigroup_iff]
    have hgen_refl : U.reflect.toSemigroup.generator = -U.toSemigroup.generator := by
      rw [← U.reflect.generator_def, U.reflect_generator, U.generator_def]
    rw [hgen_refl, LinearPMap.hasCompactResolvent_neg_iff]
    exact (StronglyContinuousSemigroup.hasCompactResolventSemigroup_iff _).mp hres_fwd
  exact ⟨U, ⟨hU, hU_gen, hres_fwd, hres_bwd⟩, fun V ⟨hV, hV_gen, _, _⟩ ↦ huniq V ⟨hV, hV_gen⟩⟩

end ComplexStone

section OrthogonalReduction

open scoped RealInnerProductSpace

/-- Restriction of a compact-resolvent semigroup to a closed invariant subspace preserves
`HasCompactResolventSemigroup`. -/
theorem StronglyContinuousSemigroup.HasCompactResolventSemigroup.restrict
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} (hS : S.HasCompactResolventSemigroup)
    (W : Submodule ℝ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (hWc : IsClosed (W : Set X)) :
    (S.restrict W hW).HasCompactResolventSemigroup := by
  have : CompleteSpace W := hWc.completeSpace_coe
  rw [(S.restrict W hW).hasCompactResolventSemigroup_iff_isCompactOperator_graph_fst]
  let ι : (S.restrict W hW).generator.graph →L[ℝ] S.generator.graph :=
    ContinuousLinearMap.codRestrict
      ((W.subtypeL.prodMap W.subtypeL).comp (S.restrict W hW).generator.graph.subtypeL)
      S.generator.graph fun p ↦ by
        obtain ⟨w, hw1, hw2⟩ := (LinearPMap.mem_graph_iff _).mp p.2
        rw [LinearPMap.mem_graph_iff]
        have hwX : (w.1 : X) ∈ S.generator.domain := S.generator_domain.symm ▸
          S.coe_mem_domain_of_mem_restrict_domain W hW ((S.restrict W hW).generator_domain ▸ w.2)
        refine ⟨⟨w.1, hwX⟩, ?_, ?_⟩
        · simp [← hw1]
        · have hcoe := S.coe_restrict_generator_apply W hW w
          change (S.generator ⟨w.1, hwX⟩ : X) = ((p.1.2 : W) : X)
          rw [← hw2]; exact hcoe.symm
  have hP_X := (S.hasCompactResolventSemigroup_iff_isCompactOperator_graph_fst).mp hS
  have hcomp : IsCompactOperator
      (W.subtypeL ∘ ((ContinuousLinearMap.fst ℝ W W).comp
        (S.restrict W hW).generator.graph.subtypeL)) := by
    have heq : (W.subtypeL ∘ ((ContinuousLinearMap.fst ℝ W W).comp
          (S.restrict W hW).generator.graph.subtypeL)) =
        ((ContinuousLinearMap.fst ℝ X X).comp S.generator.graph.subtypeL) ∘ ι := by ext p; rfl
    rw [heq]; exact hP_X.comp_clm ι
  have hcod : (((ContinuousLinearMap.fst ℝ W W).comp
        (S.restrict W hW).generator.graph.subtypeL : _ → _)) =
      Set.codRestrict (W.subtypeL ∘ ((ContinuousLinearMap.fst ℝ W W).comp
        (S.restrict W hW).generator.graph.subtypeL)) W (fun p ↦ (p.1.1).2) := by ext p; rfl
  rw [hcod]; exact hcomp.codRestrict _ hWc

/-- A closed `S`-invariant subspace `W` has `(S.restrict W hW).HasCompactResolventSemigroup`
whenever its restricted graph projection `(S.restrict W hW).generator.graph →L[ℝ] W` is compact. -/
theorem hasCompactResolventSemigroup_restrict_of_isCompactOperator_graph_fst
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (hWc : IsClosed (W : Set X))
    (hcomp : IsCompactOperator ((ContinuousLinearMap.fst ℝ W W).comp
      (S.restrict W hW).generator.graph.subtypeL)) :
    (S.restrict W hW).HasCompactResolventSemigroup := by
  have : CompleteSpace W := hWc.completeSpace_coe
  exact ((S.restrict W hW).hasCompactResolventSemigroup_iff_isCompactOperator_graph_fst).mpr hcomp

namespace StronglyContinuousSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The embedded kernel `ker S.generator` as a closed submodule of `H`. -/
def generatorKer (S : StronglyContinuousSemigroup H) : Submodule ℝ H :=
  (LinearMap.ker S.generator.toFun).map S.generator.domain.subtype

omit [CompleteSpace H] in
theorem mem_generatorKer_iff (S : StronglyContinuousSemigroup H) (x : H) :
    x ∈ S.generatorKer ↔ ∃ hx : x ∈ S.generator.domain, S.generator ⟨x, hx⟩ = 0 := by
  simp only [generatorKer, Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
  exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨hux ▸ u.2, by
      have : (⟨x, hux ▸ u.2⟩ : S.generator.domain) = u := Subtype.ext hux.symm
      rw [this]; exact hu⟩,
    fun ⟨hx, hAx⟩ ↦ ⟨⟨x, hx⟩, hAx, rfl⟩⟩

theorem isClosed_generatorKer (S : StronglyContinuousSemigroup H) :
    IsClosed (S.generatorKer : Set H) := by
  have heq : (S.generatorKer : Set H) =
      (fun x : H ↦ (x, (0 : H))) ⁻¹' (S.generator.graph : Set (H × H)) := by
    ext x
    simp only [SetLike.mem_coe, mem_generatorKer_iff, Set.mem_preimage, LinearPMap.mem_graph_iff]
    exact ⟨fun ⟨hx, hAx⟩ ↦ ⟨⟨x, hx⟩, rfl, hAx⟩,
      fun ⟨u, hu1, hu2⟩ ↦ ⟨hu1 ▸ u.2, by
        have : (⟨x, hu1 ▸ u.2⟩ : S.generator.domain) = u := Subtype.ext hu1.symm
        rw [this]; exact hu2⟩⟩
  rw [heq]; exact S.isClosed_generator.preimage (continuous_id.prodMk continuous_const)

theorem realOperator_eq_self_of_mem_generatorKer (S : StronglyContinuousSemigroup H)
    {x : H} (hx : x ∈ S.generatorKer) {t : ℝ} (ht : 0 ≤ t) : S.realOperator t x = x := by
  obtain ⟨hx_dom, hAx⟩ := (S.mem_generatorKer_iff x).mp hx
  obtain ⟨C, _, hC⟩ := S.exists_bound_realOperator_Icc t
  have hle := S.norm_realOperator_sub_le_of_mem_domain (S.generator_domain ▸ hx_dom) hC le_rfl ht
    le_rfl
  rw [hAx, norm_zero, mul_zero, zero_mul, S.realOperator_zero_apply] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- For a real isometric strongly continuous group `U`, `(U.toSemigroup.generatorKer)ᗮ` is
invariant under `U.toSemigroup`. -/
theorem orthogonal_generatorKer_isInvariant_of_isometric_group (U : StronglyContinuousGroup H)
    (hiso : ∀ t : ℝ, ∀ x : H, ‖U t x‖ = ‖x‖) :
    ∀ t : ℝ≥0, ∀ x ∈ U.toSemigroup.generatorKerᗮ,
      U.toSemigroup t x ∈ U.toSemigroup.generatorKerᗮ := by
  have hinner : ∀ t : ℝ, ∀ a b : H, ⟪U t a, U t b⟫ = ⟪a, b⟫ := fun t a b ↦
    ({ toLinearMap := (U t).toLinearMap, norm_map' := hiso t } : H →ₗᵢ[ℝ] H).inner_map_map a b
  intro t x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hpos : U t y = y := by
    have h := U.toSemigroup.realOperator_eq_self_of_mem_generatorKer hy t.coe_nonneg
    rwa [U.toSemigroup.realOperator_def, Real.toNNReal_coe, U.toSemigroup_apply] at h
  rw [U.toSemigroup_apply, ← hpos, hinner t y x]
  exact hx y hy

/-- For a strongly continuous semigroup `S` with skew-adjoint generator
`S.generator.adjoint = -S.generator`, `(S.generatorKer)ᗮ` is invariant under `S`. -/
theorem orthogonal_generatorKer_isInvariant_of_generator_adjoint_eq_neg
    (S : StronglyContinuousSemigroup H) (hskew : S.generator.adjoint = -S.generator) :
    ∀ t : ℝ≥0, ∀ x ∈ S.generatorKerᗮ, S t x ∈ S.generatorKerᗮ := by
  have hskew_inner : ∀ x : S.generator.domain, ⟪S.generator x, (x : H)⟫ = 0 := fun x ↦ by
    have hx_adj : (x : H) ∈ S.generator.adjoint.domain := by
      rw [hskew, LinearPMap.neg_domain]; exact x.2
    have h1 := LinearPMap.adjoint_isFormalAdjoint (S.generator_domain ▸ S.dense_domain)
      ⟨x.1, hx_adj⟩ x
    have h2 : S.generator.adjoint ⟨x.1, hx_adj⟩ = -S.generator x := by
      rw [LinearPMap.congr_fun hskew hx_adj (by rw [LinearPMap.neg_domain]; exact x.2)]
      exact LinearPMap.neg_apply S.generator x
    rw [h2, inner_neg_left] at h1
    linarith [real_inner_comm (x : H) (S.generator x)]
  have hneg_diss : IsDissipative (-S.generator) := by
    rw [isDissipative_iff_real_inner_nonpos]
    intro x
    have hx : (x : H) ∈ S.generator.domain := by simpa [LinearPMap.neg_domain] using x.2
    have hneg : (-S.generator) x = -S.generator ⟨x, hx⟩ := LinearPMap.neg_apply S.generator ⟨x, hx⟩
    rw [hneg, inner_neg_left, hskew_inner ⟨x, hx⟩, neg_zero]
  have hle : S.hilbertAdjoint.generator ≤ -S.generator := by
    rw [← hskew]
    refine ⟨fun y hy ↦ ?_, fun y z hyz ↦ ?_⟩
    · have hy' : y ∈ S.hilbertAdjoint.domain := by rwa [← S.hilbertAdjoint.generator_domain]
      refine LinearPMap.mem_adjoint_domain_of_exists _
        ⟨S.hilbertAdjoint.generator ⟨y, hy⟩, fun x ↦ ?_⟩
      have hx' : (x : H) ∈ S.domain := by rw [← S.generator_domain]; exact x.2
      have hinn := S.hilbertAdjoint_generator_inner hx' hy'
      have hcoe : ∀ h : (x : H) ∈ S.generator.domain,
          (⟨(x : H), h⟩ : S.generator.domain) = x := fun _ ↦ Subtype.ext rfl
      have hcoe_y : ∀ h : y ∈ S.hilbertAdjoint.generator.domain,
          (⟨y, h⟩ : S.hilbertAdjoint.generator.domain) = ⟨y, hy⟩ := fun _ ↦ Subtype.ext rfl
      rw [hcoe, hcoe_y] at hinn
      exact (real_inner_comm _ _).trans (hinn.symm.trans (real_inner_comm _ _))
    · have hy' : (y : H) ∈ S.hilbertAdjoint.domain := by
        rw [← S.hilbertAdjoint.generator_domain]; exact y.2
      have h1 := S.hilbertAdjoint_generator_eq_of_forall_inner hy'
        (z := S.generator.adjoint z) fun x hx ↦
          calc ⟪S.generator ⟨x, S.generator_domain.symm ▸ hx⟩, (y : H)⟫
              = ⟪(y : H), S.generator ⟨x, S.generator_domain.symm ▸ hx⟩⟫ := real_inner_comm _ _
            _ = ⟪S.generator.adjoint z, x⟫ := by
                rw [hyz]
                exact (LinearPMap.adjoint_isFormalAdjoint (S.generator_domain ▸ S.dense_domain)
                  z ⟨x, S.generator_domain.symm ▸ hx⟩).symm
            _ = ⟪x, S.generator.adjoint z⟫ := real_inner_comm _ _
      convert h1
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  let μ : ℝ := max ω 0 + 1
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith [le_max_right ω 0]
  have hμ_adj : μ ∈ S.hilbertAdjoint.generator.resolventSet :=
    S.hilbertAdjoint.mem_resolventSet_generator hb.hilbertAdjoint
      (by dsimp [μ]; linarith [le_max_left ω 0])
  have hadj_eq : S.hilbertAdjoint.generator = -S.generator := by
    refine LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun y hy ↦ ?_)
    obtain ⟨x, hx⟩ := (LinearPMap.smul_sub_bijective hμ_adj).surjective
      (μ • y - (-S.generator) ⟨y, hy⟩)
    obtain ⟨x', hx'coe, hx'val⟩ := LinearPMap.exists_of_le hle x
    have hxy : x' = ⟨y, hy⟩ := (hneg_diss.smul_sub_injective hμ_pos) <| by
      change μ • (x' : H) - (-S.generator) x' = μ • y - (-S.generator) ⟨y, hy⟩
      rw [← hx'coe, ← hx'val]; exact hx
    have hcoe : (x : H) = y := by rw [hx'coe, hxy]
    exact hcoe ▸ x.2
  intro t x hx
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro y hy
  have hy_adj_ker : y ∈ S.hilbertAdjoint.generatorKer := by
    obtain ⟨hy_dom, hAy⟩ := (S.mem_generatorKer_iff y).mp hy
    rw [S.hilbertAdjoint.mem_generatorKer_iff]
    have hy_neg : y ∈ (-S.generator).domain := by simpa [LinearPMap.neg_domain] using hy_dom
    refine ⟨hadj_eq.symm ▸ hy_neg, ?_⟩
    have hneg : (-S.generator) ⟨y, hy_neg⟩ = -S.generator ⟨y, hy_dom⟩ :=
      LinearPMap.neg_apply S.generator ⟨y, hy_dom⟩
    rw [LinearPMap.congr_fun hadj_eq (hadj_eq.symm ▸ hy_neg) hy_neg, hneg, hAy, neg_zero]
  have hy_fix : S.hilbertAdjoint t y = y := by
    have h := S.hilbertAdjoint.realOperator_eq_self_of_mem_generatorKer hy_adj_ker t.coe_nonneg
    rwa [S.hilbertAdjoint.realOperator_def, Real.toNNReal_coe] at h
  rw [real_inner_comm, ← S.inner_hilbertAdjoint_right t x y, hy_fix, real_inner_comm]
  exact hx y hy

end StronglyContinuousSemigroup

end OrthogonalReduction

end Constructors

/-! ### 4. Nontrivial finite- and infinite-dimensional witnesses -/

section Witnesses

/-- Positive finite-dimensional witness: `StronglyContinuousSemigroup.id ℝ` has compact resolvent.
-/
theorem hasCompactResolventSemigroup_id_real :
    (StronglyContinuousSemigroup.id ℝ).HasCompactResolventSemigroup := by
  let S := StronglyContinuousSemigroup.id ℝ
  have h1 : (1 : ℝ) ∈ S.generator.resolventSet :=
    S.mem_resolventSet_generator (StronglyContinuousSemigroup.id_hasGrowthBound (X := ℝ))
      (by norm_num)
  refine ⟨1, h1, ?_⟩
  rw [StronglyContinuousSemigroup.id_generator_eq_zero (X := ℝ)]
  exact isCompactOperator_of_locallyCompactSpace_dom _

private theorem not_finiteDimensional_lp_two_nat :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite

/-- Negative sharpness witness: `StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)` does
not have compact resolvent. -/
theorem not_hasCompactResolventSemigroup_id_lp_two :
    ¬ (StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)).HasCompactResolventSemigroup := by
  let S := StronglyContinuousSemigroup.id (lp (fun _ : ℕ ↦ ℝ) 2)
  have h1 : (1 : ℝ) ∈ S.generator.resolventSet :=
    S.mem_resolventSet_generator
      (StronglyContinuousSemigroup.id_hasGrowthBound (X := lp (fun _ : ℕ ↦ ℝ) 2)) (by norm_num)
  rw [S.hasCompactResolventSemigroup_iff_isCompactOperator_resolvent h1]
  intro hcomp
  have hres : S.generator.resolvent 1 = ContinuousLinearMap.id ℝ _ := by
    have hgen0 : ∀ u : S.generator.domain, S.generator u = 0 := fun u ↦ by
      rw [LinearPMap.congr_fun
        (StronglyContinuousSemigroup.id_generator_eq_zero (X := lp (fun _ : ℕ ↦ ℝ) 2))
        u.2 (by simp)]
      simp
    refine LinearPMap.resolvent_eq_of_isResolventAt ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
    · rw [S.generator_domain, StronglyContinuousSemigroup.id_domain_eq_top]; trivial
    · rw [hgen0]; simp
    · rw [hgen0]; simp
  rw [hres] at hcomp
  exact not_finiteDimensional_lp_two_nat
    ((isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).mp hcomp)

/-- Positive infinite-dimensional Hilbert-space witness: the diagonal heat semigroup `exp (-t(n+1))`
on `ℓ²(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 2`) has compact resolvent. -/
theorem hasCompactResolventSemigroup_ofLpMultiplication_nat_lp_two :
    (ContractionSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (fun n : ℕ ↦ (n : ℝ≥0) + 1)).toStronglyContinuousSemigroup.HasCompactResolventSemigroup := by
  let S := ContractionSemigroup.ofLpMultiplication (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun n : ℕ ↦ (n : ℝ≥0) + 1)
  have h1 : (1 : ℝ) ∈ S.toStronglyContinuousSemigroup.generator.resolventSet :=
    S.toStronglyContinuousSemigroup.mem_resolventSet_generator S.hasGrowthBound (by norm_num)
  refine ⟨1, h1, ?_⟩
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(1 + ((n : ℝ) + 1))⁻¹, by positivity⟩
  have hc : Antitone c := fun m n hmn ↦ by
    change (1 + ((n : ℝ) + 1))⁻¹ ≤ (1 + ((m : ℝ) + 1))⁻¹
    exact inv_anti₀ (by positivity) (by gcongr)
  let d : ℓ^∞(ℕ, ℝ) := lp.ofAntitone ℝ hc
  have hres : S.toStronglyContinuousSemigroup.generator.resolvent 1 =
      lp.diagonalCLM (p := 2) d := by
    ext x n
    rw [S.toStronglyContinuousSemigroup.generator_resolvent_eq S.hasGrowthBound (by norm_num),
      ← S.resolvent_eq_stronglyContinuousSemigroup_resolvent,
      ContractionSemigroup.ofLpMultiplication_resolvent_apply_apply _ _ (by norm_num),
      lp.diagonalCLM_apply]
    congr 1
    change (1 + ((n : ℝ) + 1))⁻¹ = d n
    dsimp only [d]; rw [lp.ofAntitone_apply]; rfl
  rw [hres]
  refine lp.isCompactOperator_diagonalCLM d ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖d n‖) = fun n : ℕ ↦ 1 / (1 + ((n : ℝ) + 1)) := by
    ext n; rw [lp.norm_ofAntitone_apply, one_div]; rfl
  rw [hnorm]
  refine tendsto_const_nhds.div_atTop ?_
  rw [Filter.tendsto_atTop]
  intro b
  rw [eventually_atTop]
  exact ⟨Nat.ceil b, fun n hn ↦ by
    have hbn : b ≤ (n : ℝ) := (Nat.le_ceil b).trans (Nat.cast_le.mpr hn)
    linarith⟩

end Witnesses

end TauCeti.Semigroups

end
