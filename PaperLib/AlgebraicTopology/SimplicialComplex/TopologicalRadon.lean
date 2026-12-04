/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.BorsukUlam.OctahedralTucker
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Closed Face Subspaces and the Bajmóczy–Bárány Topological Radon Theorem

This module develops closed face subspaces `AbstractSimplicialComplex.closedSimplex`
inside weak geometric realizations `K.Realization` and proves the Bajmóczy–Bárány Topological Radon
Theorem (1979) under standard Lean axioms, together with all-dimension vertex-bound sharpness
witnesses and a concrete `d = 1` non-vacuity witness.

Given any continuous map `f : |(⊤ : AbstractSimplicialComplex ι)| → EuclideanSpace ℝ (Fin d)` on
a finite simplex with `d + 2 ≤ Fintype.card ι`, we construct a continuous odd test map on the unit
sphere `S^(d+1) ⊂ ℝ^(d+2)` by homogeneous cone extension of the positive and negative parts of a
sphere point, apply the Borsuk–Ulam odd-map zero theorem (`exists_zero_of_continuous_odd_sphere`),
and extract two points with nonempty disjoint supports having equal image under `f`.

## Main definitions

All public declarations live in `namespace AbstractSimplicialComplex`:

* `closedSimplex`, `closedSimplex_def`, `mem_closedSimplex_iff`: closed face subspaces
  `{x | x.1.support ⊆ σ}` in `K.Realization`.

## Main results

* `closedSimplex_empty`, `closedSimplex_mono`, `closedSimplex_inter`, `disjoint_closedSimplex`,
  `range_faceInclusion_eq_closedSimplex`, `closedSimplex_nonempty_of_mem`,
  `isClosed_closedSimplex`, `isCompact_closedSimplex`, `closedSimplex_top_univ`: monotonicity,
  disjointness, closedness, and compactness of closed face subspaces.
* `topological_radon_eq_support`, `topological_radon`, `topological_radon_inter_nonempty`,
  `topological_radon_fin`, `topological_radon_finrank`: Bajmóczy–Bárány Topological Radon Theorem
  for continuous maps out of finite simplices into `EuclideanSpace ℝ (Fin d)` and
  finite-dimensional real normed spaces.
* `exists_continuous_injective_top_fin_succ`, `not_topological_radon_fin_succ`,
  `exists_topological_radon_witness_one`: all-dimension sharpness of the vertex bound `d + 2` and
  a concrete `d = 1` non-vacuity witness.

## References

* E. G. Bajmóczy and I. Bárány, *On a common generalization of Borsuk's and Radon's theorem*,
  Acta Mathematica Academiae Scientiarum Hungaricae **34** (1979), 347–350,
  doi:10.1007/bf01896131.
* J. Matoušek, *Using the Borsuk–Ulam Theorem*, Universitext, Springer-Verlag, Berlin, 2008,
  doi:10.1007/978-3-540-76649-0.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics
  **21**, Springer-Verlag, Berlin, 2007, doi:10.1007/978-3-540-71962-5.
* J. R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018,
  doi:10.1201/9780429493911.

## Tags

simplicial complex, topological Radon theorem, Borsuk-Ulam, closed simplex
-/

public section

open Set TauCeti.SetLike
open scoped Topology

namespace AbstractSimplicialComplex

section ClosedSimplex

variable {ι : Type*}

/-- The closed face subspace in `K.Realization` spanned by a finite vertex set `σ : Finset ι`,
consisting of all realization points whose barycentric support is contained in `σ`. -/
@[expose]
def closedSimplex (K : AbstractSimplicialComplex ι) (σ : Finset ι) : Set K.Realization :=
  {x : K.Realization | x.1.support ⊆ σ}

/-- Definitional unfolding of `AbstractSimplicialComplex.closedSimplex`. -/
theorem closedSimplex_def (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    closedSimplex K σ = {x : K.Realization | x.1.support ⊆ σ} := rfl

@[simp, grind =]
theorem mem_closedSimplex_iff {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    {x : K.Realization} : x ∈ closedSimplex K σ ↔ x.1.support ⊆ σ := Iff.rfl

@[simp]
theorem closedSimplex_empty (K : AbstractSimplicialComplex ι) :
    closedSimplex K ∅ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
  exact Finset.notMem_empty v (hx hv)

/-- Closed face subspaces are monotone under inclusion of vertex sets. -/
@[gcongr]
theorem closedSimplex_mono {K : AbstractSimplicialComplex ι} {σ τ : Finset ι} (h : σ ⊆ τ) :
    closedSimplex K σ ⊆ closedSimplex K τ := fun _ hx ↦ hx.trans h

@[simp]
theorem closedSimplex_inter [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (σ τ : Finset ι) :
    closedSimplex K (σ ∩ τ) = closedSimplex K σ ∩ closedSimplex K τ := by
  ext x
  simp [Finset.subset_inter_iff]

/-- Disjoint vertex sets span disjoint closed face subspaces in `K.Realization`. -/
theorem disjoint_closedSimplex {K : AbstractSimplicialComplex ι} {σ τ : Finset ι}
    (h : Disjoint σ τ) : Disjoint (closedSimplex K σ) (closedSimplex K τ) :=
  Set.disjoint_left.mpr fun x hxσ hxτ ↦ by
    obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K x)
    exact Finset.disjoint_left.mp h (hxσ hv) (hxτ hv)

/-- For any abstract face `σ : Face K`, the range of `faceInclusion K σ` equals
`closedSimplex K σ.1`. -/
theorem range_faceInclusion_eq_closedSimplex {K : AbstractSimplicialComplex ι} (σ : Face K) :
    Set.range (faceInclusion K σ) = closedSimplex K σ.1 := by
  classical
  ext x
  simp only [Set.mem_range, mem_closedSimplex_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨y, rfl⟩
    simpa only [faceInclusion_val] using StandardSimplex.support_subset y
  · refine ⟨⟨x.1, ?_⟩, Subtype.ext (faceInclusion_val K σ _)⟩
    rw [Finset.coe_image, mem_standardSimplex_iff]
    exact ⟨Realization.nonneg K x, Realization.sum_eq_one K x, hx⟩

/-- Every face `σ ∈ K` has nonempty closed face subspace `closedSimplex K σ`. -/
theorem closedSimplex_nonempty_of_mem {K : AbstractSimplicialComplex ι} {σ : Finset ι}
    (hσ : σ ∈ K) : (closedSimplex K σ).Nonempty := by
  obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem hσ
  exact ⟨K.vertex v, by simp [hv]⟩

/-- Every closed face subspace `closedSimplex K σ` is closed in the weak realization topology,
even when `σ` is not a face of `K` or `ι` is infinite. -/
theorem isClosed_closedSimplex (K : AbstractSimplicialComplex ι) (σ : Finset ι) :
    IsClosed (closedSimplex K σ) := by
  have heq : closedSimplex K σ =
      ⋂ (v : {v : ι // v ∉ σ}), (fun x : K.Realization ↦ x.1 v.1) ⁻¹' {0} := by
    ext x
    simp only [mem_closedSimplex_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h v
      by_contra hne
      exact v.2 (h (Finsupp.mem_support_iff.mpr hne))
    · intro h v hv
      by_contra hvσ
      exact Finsupp.mem_support_iff.mp hv (h ⟨v, hvσ⟩)
  rw [heq]
  exact isClosed_iInter fun v ↦
    isClosed_singleton.preimage ((continuous_apply v.1).comp (continuous_realization_coe K))

/-- For every face `σ ∈ K`, the closed face subspace `closedSimplex K σ` is compact. -/
theorem isCompact_closedSimplex {K : AbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ K) :
    IsCompact (closedSimplex K σ) :=
  (range_faceInclusion_eq_closedSimplex ⟨σ, hσ⟩) ▸
    isCompact_range (continuous_faceInclusion K ⟨σ, hσ⟩)

/-- On a finite vertex type `ι`, the closed face subspace of `Finset.univ` in `⊤` is all of
`(⊤ : AbstractSimplicialComplex ι).Realization`. -/
@[simp]
theorem closedSimplex_top_univ [Fintype ι] :
    closedSimplex (⊤ : AbstractSimplicialComplex ι) Finset.univ = Set.univ :=
  Set.eq_univ_of_forall fun _ _ _ ↦ Finset.mem_univ _

end ClosedSimplex

section TopologicalRadon

private noncomputable def stdSimplexOfNonneg {d : ℕ} (u : Fin (d + 2) → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : 0 < ∑ i, u i) : Convexity.StdSimplex ℝ (Fin (d + 2)) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ u i / ∑ j, u j),
   fun i ↦ by simpa using div_nonneg (hu i) hs.le,
   by
     rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
     simp only [Finsupp.coe_equivFunOnFinite_symm, ← Finset.sum_div]
     exact div_self hs.ne'⟩

private noncomputable def posConePoint {d : ℕ} (u : Fin (d + 2) → ℝ) :
    (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization :=
  if h : (∀ i, 0 ≤ u i) ∧ 0 < ∑ i, u i then
    realizationTopHomeomorphStdSimplex.symm (stdSimplexOfNonneg u h.1 h.2)
  else
    (⊤ : AbstractSimplicialComplex (Fin (d + 2))).vertex 0

private lemma posConePoint_val {d : ℕ} {u : Fin (d + 2) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hs : 0 < ∑ i, u i) (i : Fin (d + 2)) :
    (posConePoint u).1 i = u i / ∑ j, u j := by
  rw [posConePoint]
  split_ifs with h
  · rw [realizationTopHomeomorphStdSimplex_symm_apply_val]
    rfl
  · exact absurd ⟨hu, hs⟩ h

private noncomputable def posConeExtend {d : ℕ}
    (f : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization → EuclideanSpace ℝ (Fin d))
    (u : Fin (d + 2) → ℝ) : Fin (d + 1) → ℝ :=
  if (∀ i, 0 ≤ u i) ∧ 0 < ∑ i, u i then
    Fin.cons (∑ i, u i) fun j : Fin d ↦ (∑ i, u i) * (f (posConePoint u)).ofLp j
  else 0

private lemma continuousOn_posConeExtend_pos {d : ℕ}
    {f : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) {u₀ : Fin (d + 2) → ℝ} (hu₀ : ∀ i, 0 ≤ u₀ i)
    (hpos : 0 < ∑ i, u₀ i) :
    ContinuousWithinAt (posConeExtend f) {u : Fin (d + 2) → ℝ | ∀ i, 0 ≤ u i} u₀ := by
  let C : Set (Fin (d + 2) → ℝ) := {u : Fin (d + 2) → ℝ | ∀ i, 0 ≤ u i}
  let U : Set (Fin (d + 2) → ℝ) := {u | 0 < ∑ i, u i}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
  rw [← continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hpos))]
  let g : {u : Fin (d + 2) → ℝ // u ∈ C ∩ U} → Convexity.StdSimplex ℝ (Fin (d + 2)) :=
    fun u ↦ stdSimplexOfNonneg u.1 u.2.1 u.2.2
  have hg_cont : Continuous g := by
    rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 2))).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    have hdiv : Continuous fun u : {u : Fin (d + 2) → ℝ // u ∈ C ∩ U} ↦
        u.1 i / ∑ j, u.1 j :=
      ((continuous_apply i).comp continuous_subtype_val).div
        (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_subtype_val)
        fun u ↦ u.2.2.ne'
    exact hdiv.congr fun u ↦ by simp [g, stdSimplexOfNonneg]
  have hpt_cont : Continuous
      (fun u : {u : Fin (d + 2) → ℝ // u ∈ C ∩ U} ↦ posConePoint u.1) :=
    (realizationTopHomeomorphStdSimplex.symm.continuous.comp hg_cont).congr fun u ↦ by
      dsimp only [Function.comp_apply]
      rw [posConePoint]
      split_ifs with h
      · rfl
      · exact absurd ⟨u.2.1, u.2.2⟩ h
  have hsum_cont : Continuous (fun u : {u : Fin (d + 2) → ℝ // u ∈ C ∩ U} ↦ ∑ i, u.1 i) :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_subtype_val
  have hF_cont : Continuous (fun u : {u : Fin (d + 2) → ℝ // u ∈ C ∩ U} ↦
      posConeExtend f u.1) := by
    have hcons_cont : Continuous (fun u : {u : Fin (d + 2) → ℝ // u ∈ C ∩ U} ↦
        (Fin.cons (∑ i, u.1 i)
          fun j : Fin d ↦ (∑ i, u.1 i) * (f (posConePoint u.1)).ofLp j :
            Fin (d + 1) → ℝ)) := by
      refine continuous_pi fun k ↦ ?_
      cases k using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using hsum_cont
      | succ j =>
        have hf_j : Continuous fun u : {u : Fin (d + 2) → ℝ // u ∈ C ∩ U} ↦
            (f (posConePoint u.1)).ofLp j :=
          (EuclideanSpace.proj j).continuous.comp (hf.comp hpt_cont)
        simp only [Fin.cons_succ]
        exact hsum_cont.mul hf_j
    exact hcons_cont.congr fun u ↦ by
      rw [posConeExtend]
      split_ifs with h
      · rfl
      · exact absurd ⟨u.2.1, u.2.2⟩ h
  exact (continuousOn_iff_continuous_domRestrict.mpr hF_cont).continuousWithinAt ⟨hu₀, hpos⟩

private lemma continuousOn_posConeExtend {d : ℕ}
    {f : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    ContinuousOn (posConeExtend f) {u : Fin (d + 2) → ℝ | ∀ i, 0 ≤ u i} := by
  let C : Set (Fin (d + 2) → ℝ) := {u : Fin (d + 2) → ℝ | ∀ i, 0 ≤ u i}
  have hcomp : IsCompact
      (Set.univ : Set (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization) := by
    rw [← closedSimplex_top_univ]
    exact isCompact_closedSimplex (K := ⊤) Finset.univ_nonempty
  obtain ⟨M, hM⟩ := (hcomp.image hf.norm).bddAbove
  let B : ℝ := max 1 M
  have hB1 : 1 ≤ B := le_max_left 1 M
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hbound : ∀ z, ‖f z‖ ≤ B := fun z ↦
    (hM (Set.mem_image_of_mem _ (Set.mem_univ z))).trans (le_max_right 1 M)
  intro u₀ hu₀
  have hsum_nonneg : 0 ≤ ∑ i, u₀ i := Finset.sum_nonneg fun i _ ↦ hu₀ i
  rcases hsum_nonneg.lt_or_eq with hpos | hzero
  · exact continuousOn_posConeExtend_pos hf hu₀ hpos
  · have hu₀_ext : posConeExtend f u₀ = 0 := by
      rw [posConeExtend]
      split_ifs with h
      · exact absurd hzero.symm h.2.ne'
      · rfl
    have hnorm_le : ∀ u ∈ C, ‖posConeExtend f u‖ ≤ B * ∑ i, u i := by
      intro u hu
      have hsu : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ ↦ hu i
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB0 hsu)]
      intro k
      rw [posConeExtend]
      split_ifs with hpos_u
      · cases k using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Real.norm_eq_abs, abs_of_nonneg hsu]
          exact le_mul_of_one_le_left hsu hB1
        | succ j =>
          simp only [Fin.cons_succ, Real.norm_eq_abs, abs_mul, abs_of_nonneg hsu]
          have hj : |(f (posConePoint u)).ofLp j| ≤ B :=
            (PiLp.norm_apply_le (f (posConePoint u)) j).trans (hbound _)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hj hsu
      · simp only [Pi.zero_apply, norm_zero]
        exact mul_nonneg hB0 hsu
    have htend : Filter.Tendsto (fun u : Fin (d + 2) → ℝ ↦ B * ∑ i, u i) (𝓝[C] u₀) (𝓝 0) := by
      have hcont_s : Continuous fun u : Fin (d + 2) → ℝ ↦ B * ∑ i, u i :=
        continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
      have h0 : B * ∑ i, u₀ i = 0 := by rw [← hzero, mul_zero]
      rw [← h0]
      exact hcont_s.continuousWithinAt
    rw [ContinuousWithinAt, hu₀_ext, tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hnorm_le u hu

private lemma posConeExtend_apply_zero {d : ℕ}
    {f : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization → EuclideanSpace ℝ (Fin d)}
    {u : Fin (d + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) :
    posConeExtend f u 0 = ∑ i, u i := by
  have hsum : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ ↦ hu i
  rcases hsum.lt_or_eq with hpos | hzero
  · simp [posConeExtend, hu, hpos]
  · simp [posConeExtend, ← hzero]

private lemma posConeExtend_apply_succ {d : ℕ}
    {f : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization → EuclideanSpace ℝ (Fin d)}
    {u : Fin (d + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (hs : 0 < ∑ i, u i) (j : Fin d) :
    posConeExtend f u j.succ = (∑ i, u i) * (f (posConePoint u)).ofLp j := by
  rw [posConeExtend]
  split_ifs with h
  · simp only [Fin.cons_succ]
  · exact absurd ⟨hu, hs⟩ h

private lemma topological_radon_fin_aux (d : ℕ)
    {f : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    ∃ x y : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization,
      Disjoint x.1.support y.1.support ∧ f x = f y := by
  -- Step 1: Build continuous odd cone-difference map ψ : S^(d+1) → ℝ^(d+1).
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 2))) 1
  let uPos : S → Fin (d + 2) → ℝ := fun y i ↦ max (y.1 i) 0
  let uNeg : S → Fin (d + 2) → ℝ := fun y i ↦ max (-y.1 i) 0
  have huPos_mem : ∀ y, uPos y ∈ {u : Fin (d + 2) → ℝ | ∀ i, 0 ≤ u i} := fun _ _ ↦ le_max_right _ _
  have huNeg_mem : ∀ y, uNeg y ∈ {u : Fin (d + 2) → ℝ | ∀ i, 0 ≤ u i} := fun _ _ ↦ le_max_right _ _
  have huPos_cont : Continuous uPos := continuous_pi fun i ↦
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).max continuous_const
  have huNeg_cont : Continuous uNeg := continuous_pi fun i ↦
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).neg.max continuous_const
  let ψ : S → (Fin (d + 1) → ℝ) := fun y ↦ posConeExtend f (uPos y) - posConeExtend f (uNeg y)
  have hψ_cont : Continuous ψ :=
    ((continuousOn_posConeExtend hf).comp_continuous huPos_cont huPos_mem).sub
      ((continuousOn_posConeExtend hf).comp_continuous huNeg_cont huNeg_mem)
  have hψ_odd : ∀ y, ψ (-y) = -ψ y := fun y ↦ by
    have h1 : uPos (-y) = uNeg y := funext fun i ↦ rfl
    have h2 : uNeg (-y) = uPos y := funext fun i ↦ by
      change max (-((-y.1) i)) 0 = max (y.1 i) 0
      rw [show (-y.1) i = -y.1 i from rfl, neg_neg]
    simp [ψ, h1, h2]
  -- Step 2: Apply Borsuk–Ulam to find a zero y₀ and prove both part sums are positive.
  obtain ⟨y₀, hy₀⟩ := exists_zero_of_continuous_odd_sphere (r := d + 1) (m := d + 1)
    le_rfl hψ_cont hψ_odd
  have hsum_eq : ∑ i, uPos y₀ i = ∑ i, uNeg y₀ i := by
    have h0 := congrFun hy₀ 0
    simp only [ψ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h0
    rwa [posConeExtend_apply_zero (huPos_mem y₀), posConeExtend_apply_zero (huNeg_mem y₀)] at h0
  have hnorm : ‖y₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp y₀.2
  have hne0 : y₀.1 ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hcoord_ne : ∃ i₀, y₀.1 i₀ ≠ 0 := by
    by_contra! h
    exact hne0 (by ext i; exact h i)
  obtain ⟨i₀, hi₀⟩ := hcoord_ne
  have hsum_add_pos : 0 < ∑ i, uPos y₀ i + ∑ i, uNeg y₀ i := by
    have hadd : ∀ i, uPos y₀ i + uNeg y₀ i = |y₀.1 i| := fun i ↦ by
      dsimp [uPos, uNeg]
      rcases le_total (y₀.1 i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    rw [← Finset.sum_add_distrib]
    simp_rw [hadd]
    exact lt_of_lt_of_le (abs_pos.mpr hi₀)
      (Finset.single_le_sum (fun i _ ↦ abs_nonneg (y₀.1 i)) (Finset.mem_univ i₀))
  have hsPos : 0 < ∑ i, uPos y₀ i := by linarith
  have hsNeg : 0 < ∑ i, uNeg y₀ i := by linarith
  -- Step 3: Extract disjoint-support points with equal f-images.
  refine ⟨posConePoint (uPos y₀), posConePoint (uNeg y₀), ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
    rw [Finsupp.mem_support_iff, posConePoint_val (huPos_mem y₀) hsPos] at hi₁
    rw [Finsupp.mem_support_iff, posConePoint_val (huNeg_mem y₀) hsNeg] at hi₂
    have hpos_i : 0 < y₀.1 i := by
      have hu : uPos y₀ i ≠ 0 := fun h0 ↦ hi₁ (by simp [h0])
      dsimp [uPos] at hu
      by_contra! hle
      exact hu (max_eq_right hle)
    have hneg_i : y₀.1 i < 0 := by
      have hu : uNeg y₀ i ≠ 0 := fun h0 ↦ hi₂ (by simp [h0])
      dsimp [uNeg] at hu
      by_contra! hge
      exact hu (max_eq_right (neg_nonpos.mpr hge))
    linarith
  · ext j
    have hj := congrFun hy₀ j.succ
    simp only [ψ, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hj
    rw [posConeExtend_apply_succ (huPos_mem y₀) hsPos,
      posConeExtend_apply_succ (huNeg_mem y₀) hsNeg, ← hsum_eq] at hj
    exact mul_left_cancel₀ hsPos.ne' hj

private noncomputable def mapDomainTop {d : ℕ} {ι : Type*}
    (e : Fin (d + 2) ↪ ι) (x : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization) :
    (⊤ : AbstractSimplicialComplex ι).Realization :=
  ⟨Finsupp.mapDomain e x.1, by
    classical
    rw [mem_realization_iff]
    refine ⟨x.1.support.image e, ?_, ?_⟩
    · rw [TauCeti.AbstractSimplicialComplex.mem_top_iff]
      exact ((⊤ : AbstractSimplicialComplex (Fin (d + 2))).isRelLowerSet_faces.prop_of_mem
        (support_mem _ x)).image e
    · rw [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ Finsupp.mapDomain_nonneg (Realization.nonneg _ x) v, ?_, ?_⟩
      · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact Realization.sum_eq_one _ x
      · rw [Finsupp.mapDomain_support_of_injective e.injective]⟩

private lemma continuous_mapDomainTop {d : ℕ} {ι : Type*}
    (e : Fin (d + 2) ↪ ι) : Continuous (mapDomainTop e) := by
  classical
  rw [continuous_iff_faceInclusion]
  intro σ
  have hmem : σ.1.image e ∈ (⊤ : AbstractSimplicialComplex ι) :=
    ((⊤ : AbstractSimplicialComplex (Fin (d + 2))).isRelLowerSet_faces.prop_of_mem σ.2).image e
  let g : StandardSimplex σ.1 → StandardSimplex (σ.1.image e) := fun y ↦
    ⟨Finsupp.mapDomain e y.1, by
      rw [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ Finsupp.mapDomain_nonneg (StandardSimplex.nonneg y) v, ?_, ?_⟩
      · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact StandardSimplex.sum_eq_one y
      · rw [Finsupp.mapDomain_support_of_injective e.injective]
        exact Finset.image_subset_image (StandardSimplex.support_subset y)⟩
  have hg : Continuous g := by
    rw [continuous_induced_rng]
    refine continuous_pi fun v ↦ ?_
    by_cases hv : ∃ i, e i = v
    · obtain ⟨i, rfl⟩ := hv
      have hcoord : (fun y : StandardSimplex σ.1 ↦ (g y).1 (e i)) = fun y ↦ y.1 i :=
        funext fun y ↦ Finsupp.mapDomain_apply_of_injective e.injective y.1 i
      simpa only [Function.comp_def, hcoord] using
        (continuous_apply i).comp continuous_induced_dom
    · have hcoord : (fun y : StandardSimplex σ.1 ↦ (g y).1 v) = fun _ ↦ 0 :=
        funext fun y ↦ Finsupp.mapDomain_of_notMem_range y.1 v (Set.mem_range.not.mpr hv)
      simpa only [Function.comp_def, hcoord] using continuous_const
  exact ((continuous_faceInclusion _ ⟨σ.1.image e, hmem⟩).comp hg).congr fun y ↦
    Subtype.ext (by simp only [Function.comp_apply, faceInclusion_val, g, mapDomainTop])

/-- **Bajmóczy–Bárány Topological Radon Theorem (support form)**: for any finite type `ι` with
`d + 2 ≤ Fintype.card ι` and any continuous map
`f : |(⊤ : AbstractSimplicialComplex ι)| → EuclideanSpace ℝ (Fin d)`, there exist two points
`x, y` with disjoint barycentric supports such that `f x = f y`. -/
theorem topological_radon_eq_support {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : d + 2 ≤ Fintype.card ι)
    {f : (⊤ : AbstractSimplicialComplex ι).Realization → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    ∃ x y : (⊤ : AbstractSimplicialComplex ι).Realization,
      Disjoint x.1.support y.1.support ∧ f x = f y := by
  let e : Fin (d + 2) ↪ ι := (Fin.castLEEmb hcard).trans (Fintype.equivFin ι).symm.toEmbedding
  obtain ⟨x, y, hdisj, hxy⟩ := topological_radon_fin_aux d (hf.comp (continuous_mapDomainTop e))
  refine ⟨mapDomainTop e x, mapDomainTop e y, ?_, hxy⟩
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
  classical
  have hv1' : v ∈ x.1.support.image e := by
    simpa only [mapDomainTop, Finsupp.mapDomain_support_of_injective e.injective] using hv₁
  have hv2' : v ∈ y.1.support.image e := by
    simpa only [mapDomainTop, Finsupp.mapDomain_support_of_injective e.injective] using hv₂
  obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hv1'
  obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hv2'
  have hi : i₂ = i₁ := e.injective heq
  exact Finset.disjoint_left.mp hdisj hi₁ (hi ▸ hi₂)

/-- **Bajmóczy–Bárány Topological Radon Theorem (1979)**: for any finite type `ι` with
`d + 2 ≤ Fintype.card ι` and any continuous map
`f : |(⊤ : AbstractSimplicialComplex ι)| → EuclideanSpace ℝ (Fin d)`, there exist nonempty disjoint
vertex subsets `σ, τ : Finset ι` whose closed face images meet: there are points
`x ∈ closedSimplex ⊤ σ` and `y ∈ closedSimplex ⊤ τ` with `f x = f y`. -/
theorem topological_radon {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : d + 2 ≤ Fintype.card ι)
    {f : (⊤ : AbstractSimplicialComplex ι).Realization → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    ∃ σ τ : Finset ι, σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
      ∃ x ∈ closedSimplex (⊤ : AbstractSimplicialComplex ι) σ,
      ∃ y ∈ closedSimplex (⊤ : AbstractSimplicialComplex ι) τ, f x = f y := by
  obtain ⟨x, y, hdisj, hxy⟩ := topological_radon_eq_support hcard hf
  exact ⟨x.1.support, y.1.support,
    (⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces.prop_of_mem (support_mem _ x),
    (⊤ : AbstractSimplicialComplex ι).isRelLowerSet_faces.prop_of_mem (support_mem _ y),
    hdisj, x, Finset.Subset.rfl, y, Finset.Subset.rfl, hxy⟩

/-- **Bajmóczy–Bárány Topological Radon Theorem (nonempty image-intersection form)**: for any
finite type `ι` with `d + 2 ≤ Fintype.card ι` and any continuous map
`f : |(⊤ : AbstractSimplicialComplex ι)| → EuclideanSpace ℝ (Fin d)`, there exist nonempty disjoint
`σ, τ : Finset ι` with `(f '' closedSimplex ⊤ σ ∩ f '' closedSimplex ⊤ τ).Nonempty`. -/
theorem topological_radon_inter_nonempty {ι : Type*} [Fintype ι] {d : ℕ}
    (hcard : d + 2 ≤ Fintype.card ι)
    {f : (⊤ : AbstractSimplicialComplex ι).Realization → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    ∃ σ τ : Finset ι, σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
      (f '' closedSimplex (⊤ : AbstractSimplicialComplex ι) σ ∩
        f '' closedSimplex (⊤ : AbstractSimplicialComplex ι) τ).Nonempty := by
  obtain ⟨σ, τ, hσ, hτ, hdisj, x, hx, y, hy, hxy⟩ := topological_radon hcard hf
  exact ⟨σ, τ, hσ, hτ, hdisj, f x, ⟨x, hx, rfl⟩, ⟨y, hy, hxy.symm⟩⟩

/-- **Bajmóczy–Bárány Topological Radon Theorem on `Fin (d + 2)`**: direct specialization to the
standard `d + 1`-simplex on `d + 2` vertices. -/
theorem topological_radon_fin (d : ℕ)
    {f : (⊤ : AbstractSimplicialComplex (Fin (d + 2))).Realization → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    ∃ σ τ : Finset (Fin (d + 2)), σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
      ∃ x ∈ closedSimplex (⊤ : AbstractSimplicialComplex (Fin (d + 2))) σ,
      ∃ y ∈ closedSimplex (⊤ : AbstractSimplicialComplex (Fin (d + 2))) τ, f x = f y :=
  topological_radon (by simp) hf

/-- **Bajmóczy–Bárány Topological Radon Theorem in finite-dimensional normed spaces**: for any
finite-dimensional real normed space `E` and finite vertex type `ι` with
`Module.finrank ℝ E + 2 ≤ Fintype.card ι`, every continuous map
`f : |(⊤ : AbstractSimplicialComplex ι)| → E` identifies points on two nonempty disjoint closed
faces. -/
theorem topological_radon_finrank {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hcard : Module.finrank ℝ E + 2 ≤ Fintype.card ι)
    {f : (⊤ : AbstractSimplicialComplex ι).Realization → E} (hf : Continuous f) :
    ∃ σ τ : Finset ι, σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
      ∃ x ∈ closedSimplex (⊤ : AbstractSimplicialComplex ι) σ,
      ∃ y ∈ closedSimplex (⊤ : AbstractSimplicialComplex ι) τ, f x = f y := by
  have hfin : Module.finrank ℝ E =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by simp
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq hfin
  obtain ⟨σ, τ, hσ, hτ, hdisj, x, hx, y, hy, hxy⟩ :=
    topological_radon hcard (e.continuous.comp hf)
  exact ⟨σ, τ, hσ, hτ, hdisj, x, hx, y, hy, e.injective hxy⟩

end TopologicalRadon

section SharpnessAndWitnesses

/-- **Sharpness embedding on `d + 1` vertices**: for every `d : ℕ`, there exists a continuous
injective map `|(⊤ : AbstractSimplicialComplex (Fin (d + 1)))| → EuclideanSpace ℝ (Fin d)`. -/
theorem exists_continuous_injective_top_fin_succ (d : ℕ) :
    ∃ f : (⊤ : AbstractSimplicialComplex (Fin (d + 1))).Realization → EuclideanSpace ℝ (Fin d),
      Continuous f ∧ Function.Injective f := by
  let f : (⊤ : AbstractSimplicialComplex (Fin (d + 1))).Realization → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ WithLp.toLp 2 fun j : Fin d ↦ x.1 j.succ
  refine ⟨f, ?_, ?_⟩
  · rw [← (EuclideanSpace.equiv (Fin d) ℝ).comp_continuous_iff]
    exact continuous_pi fun j ↦
      (continuous_apply j.succ).comp (continuous_realization_coe _)
  · intro x y hxy
    have hsucc : ∀ j : Fin d, x.1 j.succ = y.1 j.succ := fun j ↦ by
      simpa [f] using congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp j) hxy
    have hsum : ∀ z : (⊤ : AbstractSimplicialComplex (Fin (d + 1))).Realization,
        z.1 0 + ∑ j : Fin d, z.1 j.succ = 1 := fun z ↦ by
      have hs := Realization.sum_eq_one _ z
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_succ] at hs
      exact hs
    have hx_sum := hsum x
    have hy_sum := hsum y
    have hsum_tail : ∑ j : Fin d, x.1 j.succ = ∑ j : Fin d, y.1 j.succ :=
      Finset.sum_congr rfl fun j _ ↦ hsucc j
    have h0 : x.1 0 = y.1 0 := by linarith
    exact Subtype.ext <| Finsupp.ext <| Fin.forall_fin_succ.mpr ⟨h0, hsucc⟩

/-- **All-dimension sharpness of the vertex bound `d + 2`**: for every `d : ℕ`, dropping one vertex
to `Fin (d + 1)` admits a continuous map into `EuclideanSpace ℝ (Fin d)` for which no two nonempty
disjoint closed faces have intersecting images. -/
theorem not_topological_radon_fin_succ (d : ℕ) :
    ∃ f : (⊤ : AbstractSimplicialComplex (Fin (d + 1))).Realization → EuclideanSpace ℝ (Fin d),
      Continuous f ∧
        ¬ ∃ σ τ : Finset (Fin (d + 1)), σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
          (f '' closedSimplex (⊤ : AbstractSimplicialComplex (Fin (d + 1))) σ ∩
            f '' closedSimplex (⊤ : AbstractSimplicialComplex (Fin (d + 1))) τ).Nonempty := by
  obtain ⟨f, hf, hinj⟩ := exists_continuous_injective_top_fin_succ d
  refine ⟨f, hf, ?_⟩
  rintro ⟨σ, τ, _, _, hdisj, _, ⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
  have heq : y = x := hinj hyx
  exact (disjoint_closedSimplex
    (K := (⊤ : AbstractSimplicialComplex (Fin (d + 1)))) hdisj).notMem_of_mem_left hx (heq ▸ hy)

/-- **Concrete `d = 1` non-vacuity witness**: an explicit non-constant continuous map on the
`2`-simplex `|(⊤ : AbstractSimplicialComplex (Fin 3))|` into `EuclideanSpace ℝ (Fin 1)` together
with a pair of nonempty disjoint closed faces whose images intersect. -/
theorem exists_topological_radon_witness_one :
    ∃ f : (⊤ : AbstractSimplicialComplex (Fin 3)).Realization → EuclideanSpace ℝ (Fin 1),
      Continuous f ∧ (∃ a b, f a ≠ f b) ∧
        ∃ σ τ : Finset (Fin 3), σ.Nonempty ∧ τ.Nonempty ∧ Disjoint σ τ ∧
          ∃ x ∈ closedSimplex (⊤ : AbstractSimplicialComplex (Fin 3)) σ,
          ∃ y ∈ closedSimplex (⊤ : AbstractSimplicialComplex (Fin 3)) τ, f x = f y := by
  let f : (⊤ : AbstractSimplicialComplex (Fin 3)).Realization → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x.1 1 + 2 * x.1 2
  have hf : Continuous f := by
    rw [← (EuclideanSpace.equiv (Fin 1) ℝ).comp_continuous_iff]
    exact continuous_pi fun _ ↦
      ((continuous_apply 1).comp (continuous_realization_coe _)).add
        (continuous_const.mul ((continuous_apply 2).comp (continuous_realization_coe _)))
  have hne : f ((⊤ : AbstractSimplicialComplex (Fin 3)).vertex 0) ≠
      f ((⊤ : AbstractSimplicialComplex (Fin 3)).vertex 2) := by
    intro heq
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) heq
    simp [f] at h0
  exact ⟨f, hf, ⟨_, _, hne⟩, topological_radon_fin 1 hf⟩

end SharpnessAndWitnesses

end AbstractSimplicialComplex
