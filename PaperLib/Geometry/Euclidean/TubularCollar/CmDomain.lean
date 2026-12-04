module

public import PaperLib.Analysis.Convex.OrientedDistance
public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Bounded $C^m$ Domains, Tubular Neighborhoods, and Boundary Regularity

Foundational theory for bounded nonempty domains $\Omega \subset \mathbb{R}^n$ with $C^m$
boundary (`EuclideanGeometry.IsBoundedCmDomain`), built directly on
`EuclideanGeometry.HasSmoothBoundary` / `EuclideanGeometry.boundaryOuterNormal`
(`PaperLib.Geometry.Euclidean.SmoothBoundary`) and `Metric.orientedDist`
(`PaperLib.Analysis.Convex.OrientedDistance`), together with open tubular neighborhoods
`EuclideanGeometry.tubularNeighborhood`, regular openness $\mathrm{int}(\overline{\Omega}) =
\Omega$, signed-distance boundary identities, local $C^{m-1}$ extensions of the outward unit
normal, Lebesgue nullity of $\partial\Omega$, and canonical bounded $C^\infty$ domain models.

## Main declarations

- `EuclideanGeometry.IsBoundedCmDomain`: predicate asserting that $\Omega \subset \mathbb{R}^n$ is
  bounded, nonempty, and has a $C^m$ boundary (`EuclideanGeometry.HasSmoothBoundary m Ω`).
- `EuclideanGeometry.tubularNeighborhood`: open $r$-tubular neighborhood
  $B_r(S) = \{x \mid d(x, S) < r\}$ in a pseudo-metric space.
- `EuclideanGeometry.IsBoundedCmDomain.compl_nonempty`,
  `EuclideanGeometry.IsBoundedCmDomain.frontier_nonempty`,
  `EuclideanGeometry.IsBoundedCmDomain.isCompact_frontier`,
  `EuclideanGeometry.IsBoundedCmDomain.interior_closure_eq`,
  `EuclideanGeometry.IsBoundedCmDomain.orientedDist_of_mem_closure`,
  `EuclideanGeometry.IsBoundedCmDomain.orientedDist_of_mem_compl`,
  `EuclideanGeometry.IsBoundedCmDomain.abs_orientedDist_eq_infDist`,
  `EuclideanGeometry.IsBoundedCmDomain.exists_contDiffOn_boundaryOuterNormal_extension`,
  `EuclideanGeometry.IsBoundedCmDomain.continuousOn_boundaryOuterNormal`,
  `EuclideanGeometry.IsBoundedCmDomain.volume_frontier_eq_zero`: topological, metric, normal,
  and Lebesgue-nullity properties of bounded $C^m$ domains.
- `EuclideanGeometry.isBoundedCmDomain_ball`, `EuclideanGeometry.isBoundedCmDomain_Ioo_fin_one`,
  `EuclideanGeometry.not_isBoundedCmDomain_univ`,
  `EuclideanGeometry.not_isBoundedCmDomain_empty`: canonical models and non-examples.
-/

@[expose] public section

open Filter Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Bounded $C^m$ domains and tubular neighborhoods -/

section Definitions

variable {n : ℕ}

/-- Predicate asserting that $\Omega \subset \mathbb{R}^n$ is a bounded $C^m$ domain: bounded,
nonempty, and open with $C^m$ boundary (`EuclideanGeometry.HasSmoothBoundary m Ω`). -/
def IsBoundedCmDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : WithTop ℕ∞) : Prop :=
  Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ HasSmoothBoundary m Ω

lemma isBoundedCmDomain_def (Ω : Set (EuclideanSpace ℝ (Fin n))) (m : WithTop ℕ∞) :
    IsBoundedCmDomain Ω m =
      (Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ HasSmoothBoundary m Ω) := rfl

lemma isBoundedCmDomain_iff {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : WithTop ℕ∞} :
    IsBoundedCmDomain Ω m ↔
      Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ HasSmoothBoundary m Ω := Iff.rfl

lemma IsBoundedCmDomain.isOpen {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : WithTop ℕ∞}
    (hΩ : IsBoundedCmDomain Ω m) : IsOpen Ω := hΩ.2.2.1

lemma IsBoundedCmDomain.isBounded {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : WithTop ℕ∞}
    (hΩ : IsBoundedCmDomain Ω m) : Bornology.IsBounded Ω := hΩ.1

lemma IsBoundedCmDomain.nonempty {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : WithTop ℕ∞}
    (hΩ : IsBoundedCmDomain Ω m) : Ω.Nonempty := hΩ.2.1

lemma IsBoundedCmDomain.hasSmoothBoundary {Ω : Set (EuclideanSpace ℝ (Fin n))} {m : WithTop ℕ∞}
    (hΩ : IsBoundedCmDomain Ω m) : HasSmoothBoundary m Ω := hΩ.2.2

lemma IsBoundedCmDomain.of_le {Ω : Set (EuclideanSpace ℝ (Fin n))} {m₁ m₂ : WithTop ℕ∞}
    (h : IsBoundedCmDomain Ω m₂) (hm : m₁ ≤ m₂) : IsBoundedCmDomain Ω m₁ :=
  ⟨h.1, h.2.1, h.2.2.of_le hm⟩

/-- The open $r$-tubular neighborhood $B_r(S) = \{x \mid d(x, S) < r\}$ in a pseudo-metric
space. -/
def tubularNeighborhood {α : Type*} [PseudoMetricSpace α] (S : Set α) (r : ℝ) : Set α :=
  {x | Metric.infDist x S < r}

lemma tubularNeighborhood_def {α : Type*} [PseudoMetricSpace α] (S : Set α) (r : ℝ) :
    tubularNeighborhood S r = {x | Metric.infDist x S < r} := rfl

@[simp, grind =]
lemma mem_tubularNeighborhood_iff {α : Type*} [PseudoMetricSpace α] {S : Set α} {r : ℝ}
    {x : α} : x ∈ tubularNeighborhood S r ↔ Metric.infDist x S < r := Iff.rfl

lemma isOpen_tubularNeighborhood {α : Type*} [PseudoMetricSpace α] (S : Set α) (r : ℝ) :
    IsOpen (tubularNeighborhood S r) :=
  isOpen_lt (Metric.continuous_infDist_pt S) continuous_const

end Definitions

/-! ### Topological, metric, normal, and measure regularity of bounded $C^m$ domains -/

section BasicProperties

variable {n : ℕ} {m : WithTop ℕ∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma segment_meets_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsOpen S) {x y : E} (hx : x ∈ closure S) (hy : y ∈ Sᶜ) :
    ∃ z ∈ frontier S, dist x z + dist z y = dist x y := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hγ : Continuous γ := by dsimp [γ]; fun_prop
  let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ closure S}
  have h0A : (0 : ℝ) ∈ A := ⟨left_mem_Icc.mpr zero_le_one, by simpa [γ] using hx⟩
  have hA_comp : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_closure.preimage hγ)
  obtain ⟨t₀, ht₀A, ht₀_max⟩ := hA_comp.exists_isMaxOn ⟨0, h0A⟩ continuousOn_id
  have hγt₀_cl : γ t₀ ∈ closure S := ht₀A.2
  have hγt₀_not_S : γ t₀ ∉ S := by
    by_cases ht₁ : t₀ = 1
    · simpa [γ, ht₁] using hy
    · have ht_lt : t₀ < 1 := lt_of_le_of_ne ht₀A.1.2 ht₁
      have hseq : ∀ k : ℕ, γ (min 1 (t₀ + ((k : ℝ) + 1)⁻¹)) ∈ Sᶜ := fun k ↦ by
        let u := min 1 (t₀ + ((k : ℝ) + 1)⁻¹)
        have hu_le1 : u ≤ 1 := min_le_left _ _
        have hu_gt : t₀ < u :=
          lt_min ht_lt (by linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity])
        have hu_not_cl : γ u ∉ closure S := fun hmem ↦
          not_lt_of_ge (ht₀_max ⟨⟨by linarith [ht₀A.1.1], hu_le1⟩, hmem⟩) hu_gt
        exact fun hS_mem ↦ hu_not_cl (subset_closure hS_mem)
      have ht_tend : Tendsto (fun k : ℕ ↦ min 1 (t₀ + ((k : ℝ) + 1)⁻¹)) atTop (𝓝 t₀) := by
        have h0 : Tendsto (fun k : ℕ ↦ t₀ + ((k : ℝ) + 1)⁻¹) atTop (𝓝 (t₀ + 0)) := by
          simpa only [one_div] using
            tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [add_zero] at h0
        simpa [min_eq_right ht_lt.le] using (tendsto_const_nhds (x := (1 : ℝ))).min h0
      exact hS.isClosed_compl.mem_of_tendsto (hγ.continuousAt.tendsto.comp ht_tend)
        (Eventually.of_forall hseq)
  refine ⟨γ t₀, ?_, ?_⟩
  · rw [hS.frontier_eq]; exact ⟨hγt₀_cl, hγt₀_not_S⟩
  · have hsub : y - (x + t₀ • (y - x)) = (1 - t₀) • (y - x) := by
      rw [sub_smul, one_smul]; abel
    calc dist x (γ t₀) + dist (γ t₀) y
        = ‖t₀ • (y - x)‖ + ‖(1 - t₀) • (y - x)‖ := by
          dsimp [γ]
          rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x (x + t₀ • (y - x)),
            add_sub_cancel_left, norm_sub_rev (x + t₀ • (y - x)) y, hsub]
      _ = t₀ * ‖y - x‖ + (1 - t₀) * ‖y - x‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht₀A.1.1, abs_of_nonneg (sub_nonneg.mpr ht₀A.1.2)]
      _ = dist x y := by rw [dist_comm, dist_eq_norm]; ring

private lemma fderiv_ne_zero_of_grad_ne_zero {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hg : gradient φ ξ ≠ 0) : fderiv ℝ φ ξ ≠ 0 := by
  intro h0
  apply hg
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient, h0, map_zero]

/-- On an open set $\Omega$ with a local $C^1$ defining function $(U, \varphi)$ around $\xi_0$
where $\nabla\varphi$ is nowhere vanishing on $U$, both $\Omega \cap U$ and $\partial\Omega \cap U$
are characterized by $\varphi < 0$ and $\varphi = 0$. -/
theorem IsBoundedCmDomain.exists_definingFun_eq_sets (hm : 1 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ frontier Ω) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ ξ₀ ∈ U ∧ ContDiffOn ℝ m φ U ∧
      (∀ x ∈ U, gradient φ x ≠ 0 ∧ fderiv ℝ φ x ≠ 0) ∧
      Ω ∩ U = {x ∈ U | φ x < 0} ∧ frontier Ω ∩ U = {x ∈ U | φ x = 0} := by
  obtain ⟨_, U₀, φ, hU₀, hξ₀U₀, hφ, hg₀, hsign⟩ := hΩ.hasSmoothBoundary.2 ξ₀ hξ₀
  have hm_sub : (m - 1) + 1 ≤ m := by
    cases m with
    | top => simp
    | coe m' =>
      cases m' with
      | top => simp
      | coe k =>
        norm_cast at hm ⊢
        omega
  have hfd_C : ContDiffOn ℝ (m - 1) (fderiv ℝ φ) U₀ := hφ.fderiv_of_isOpen hU₀ hm_sub
  let toVec :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_C : ContDiffOn ℝ (m - 1) (gradient φ) U₀ :=
    toVec.contDiff.comp_contDiffOn hfd_C
  let U := U₀ ∩ (gradient φ) ⁻¹' ({0}ᶜ)
  have hU : IsOpen U := hgrad_C.continuousOn.isOpen_inter_preimage hU₀ isOpen_compl_singleton
  have hξ₀U : ξ₀ ∈ U := ⟨hξ₀U₀, hg₀⟩
  have hφU : ContDiffOn ℝ m φ U := hφ.mono inter_subset_left
  have hφ_cont : ContinuousOn φ U := (hφU.of_le hm).continuousOn
  refine ⟨U, φ, hU, hξ₀U, hφU, fun x hx ↦ ⟨hx.2, fderiv_ne_zero_of_grad_ne_zero hx.2⟩, ?_, ?_⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun ⟨hxΩ, hxU⟩ ↦ ⟨hxU, (hsign x hxU.1).mp hxΩ⟩,
      fun ⟨hxU, hφx⟩ ↦ ⟨(hsign x hxU.1).mpr hφx, hxU⟩⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hxfr, hxU⟩
      refine ⟨hxU, ?_⟩
      rw [hΩ.isOpen.frontier_eq] at hxfr
      have hnot_lt : ¬ φ x < 0 := fun hlt ↦ hxfr.2 ((hsign x hxU.1).mpr hlt)
      have hnot_gt : ¬ 0 < φ x := by
        intro hgt
        have hW : IsOpen (U ∩ φ ⁻¹' Ioi 0) := hφ_cont.isOpen_inter_preimage hU isOpen_Ioi
        obtain ⟨y, hyW, hyΩ⟩ := mem_closure_iff.mp hxfr.1 (U ∩ φ ⁻¹' Ioi 0) hW ⟨hxU, hgt⟩
        have hlt : φ y < 0 := (hsign y hyW.1.1).mp hyΩ
        linarith [show 0 < φ y from hyW.2]
      linarith
    · rintro ⟨hxU, hφx⟩
      refine ⟨?_, hxU⟩
      rw [hΩ.isOpen.frontier_eq]
      refine ⟨?_, fun hxΩ ↦ by linarith [(hsign x hxU.1).mp hxΩ]⟩
      by_contra hnot_cl
      have hW : IsOpen (U ∩ (closure Ω)ᶜ) := hU.inter isClosed_closure.isOpen_compl
      have hxW : x ∈ U ∩ (closure Ω)ᶜ := ⟨hxU, hnot_cl⟩
      have hmin : IsLocalMin φ x := by
        rw [IsLocalMin, IsMinFilter, eventually_nhds_iff]
        refine ⟨U ∩ (closure Ω)ᶜ, fun y hyW ↦ ?_, hW, hxW⟩
        have hy_notΩ : y ∉ Ω := fun hyΩ ↦ hyW.2 (subset_closure hyΩ)
        have hnonneg : 0 ≤ φ y := not_lt.mp fun hlt ↦ hy_notΩ ((hsign y hyW.1.1).mpr hlt)
        linarith
      have hfd0 : fderiv ℝ φ x = 0 := IsLocalMin.fderiv_eq_zero hmin
      apply hxU.2
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      rw [toDual_gradient, hfd0, map_zero]

/-- For $n \ge 1$, the complement $\Omega^c$ of a bounded $C^m$ domain $\Omega \subset
\mathbb{R}^n$ is nonempty. -/
theorem IsBoundedCmDomain.compl_nonempty (hn : 1 ≤ n) (hΩ : IsBoundedCmDomain Ω m) :
    Ωᶜ.Nonempty := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnot_univ : Ω ≠ Set.univ := fun huniv ↦
    NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin n)) (huniv ▸ hΩ.isBounded)
  exact Set.nonempty_compl.mpr hnot_univ

/-- For $n \ge 1$, the boundary $\partial\Omega$ of a bounded $C^m$ domain $\Omega \subset
\mathbb{R}^n$ is nonempty. -/
theorem IsBoundedCmDomain.frontier_nonempty (hn : 1 ≤ n) (hΩ : IsBoundedCmDomain Ω m) :
    (frontier Ω).Nonempty := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    infer_instance
  exact nonempty_frontier_of_isOpen_isBounded hΩ.isOpen hΩ.isBounded hΩ.nonempty

/-- The boundary $\partial\Omega$ of a bounded $C^m$ domain $\Omega \subset \mathbb{R}^n$ is
compact. -/
theorem IsBoundedCmDomain.isCompact_frontier (hΩ : IsBoundedCmDomain Ω m) :
    IsCompact (frontier Ω) :=
  isCompact_frontier_of_isBounded hΩ.isBounded

/-- Regular openness: for $m \ge 1$, every bounded $C^m$ domain $\Omega \subset \mathbb{R}^n$
satisfies $\mathrm{int}(\overline{\Omega}) = \Omega$. -/
theorem IsBoundedCmDomain.interior_closure_eq (hm : 1 ≤ m) (hΩ : IsBoundedCmDomain Ω m) :
    interior (closure Ω) = Ω := by
  apply Subset.antisymm _ (interior_maximal subset_closure hΩ.isOpen)
  intro ξ hξ
  by_contra hnotΩ
  have hξ_fr : ξ ∈ frontier Ω := by
    rw [hΩ.isOpen.frontier_eq]; exact ⟨interior_subset hξ, hnotΩ⟩
  obtain ⟨U, φ, hU, hξU, hφ, hgrad, hΩU, hfrU⟩ := hΩ.exists_definingFun_eq_sets hm hξ_fr
  have hd : fderiv ℝ φ ξ ≠ 0 := (hgrad ξ hξU).2
  have hφ_ξ : φ ξ = 0 := (hfrU ▸ ⟨hξ_fr, hξU⟩ : ξ ∈ {x ∈ U | φ x = 0}).2
  obtain ⟨v₀, hv₀⟩ := ContinuousLinearMap.exists_ne_zero hd
  obtain ⟨v, hv_pos⟩ : ∃ v, 0 < fderiv ℝ φ ξ v := by
    rcases lt_or_gt_of_ne hv₀ with hlt | hgt
    · exact ⟨-v₀, by rw [map_neg]; linarith⟩
    · exact ⟨v₀, hgt⟩
  have hfd : HasFDerivAt φ (fderiv ℝ φ ξ) ξ :=
    ((hφ.of_le hm).differentiableOn one_ne_zero).hasFDerivAt (hU.mem_nhds hξU)
  have hfd₀ : HasFDerivAt φ (fderiv ℝ φ ξ) (ξ + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hfd
  have hd_ray : HasDerivAt (fun τ : ℝ ↦ φ (ξ + τ • v)) (fderiv ℝ φ ξ v) 0 := by
    simpa only [Function.comp_def, one_smul] using
      hfd₀.comp_hasDerivAt 0 (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add ξ)
  have hslope : Tendsto (fun τ : ℝ ↦ τ⁻¹ * φ (ξ + τ • v)) (𝓝[>] 0) (𝓝 (fderiv ℝ φ ξ v)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd_ray
    have h' : Tendsto (fun τ : ℝ ↦ τ⁻¹ * φ (ξ + τ • v)) (𝓝[≠] 0) (𝓝 (fderiv ℝ φ ξ v)) := by
      refine h.congr fun τ ↦ ?_
      simp [slope_def_field, hφ_ξ, div_eq_inv_mul]
    exact h'.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)
  have hray : Continuous (fun τ : ℝ ↦ ξ + τ • v) := by fun_prop
  have hW : IsOpen (interior (closure Ω) ∩ U) := isOpen_interior.inter hU
  have hmemW : interior (closure Ω) ∩ U ∈ 𝓝 ξ := hW.mem_nhds ⟨hξ, hξU⟩
  have hevW : ∀ᶠ τ : ℝ in 𝓝[>] 0, ξ + τ • v ∈ interior (closure Ω) ∩ U :=
    nhdsWithin_le_nhds (hray.continuousAt.preimage_mem_nhds (by simpa using hmemW))
  have hself : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ := self_mem_nhdsWithin
  have hslope_ev : ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < τ⁻¹ * φ (ξ + τ • v) := hslope (Ioi_mem_nhds hv_pos)
  have hall : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      0 < τ ∧ 0 < τ⁻¹ * φ (ξ + τ • v) ∧ ξ + τ • v ∈ interior (closure Ω) ∩ U :=
    hself.and (hslope_ev.and hevW)
  obtain ⟨τ, hτ_pos, hτ_slope, hτW⟩ := hall.exists
  have hφ_pos : 0 < φ (ξ + τ • v) := by
    have := mul_pos hτ_pos hτ_slope
    rwa [← mul_assoc, mul_inv_cancel₀ hτ_pos.ne', one_mul] at this
  have hcl_U : ξ + τ • v ∈ closure Ω ∩ U := ⟨interior_subset hτW.1, hτW.2⟩
  have hor : ξ + τ • v ∈ (Ω ∩ U) ∪ (frontier Ω ∩ U) := by
    rw [← Set.union_inter_distrib_right, hΩ.isOpen.frontier_eq,
      Set.union_sdiff_cancel subset_closure]
    exact hcl_U
  rcases hor with h1 | h2
  · have : φ (ξ + τ • v) < 0 := (hΩU ▸ h1 : ξ + τ • v ∈ {x ∈ U | φ x < 0}).2; linarith
  · have : φ (ξ + τ • v) = 0 := (hfrU ▸ h2 : ξ + τ • v ∈ {x ∈ U | φ x = 0}).2; linarith

/-- For $x \in \overline{\Omega}$, the oriented distance satisfies
$t_\Omega(x) = -d(x, \partial\Omega)$. -/
theorem IsBoundedCmDomain.orientedDist_of_mem_closure (hn : 1 ≤ n)
    (hΩ : IsBoundedCmDomain Ω m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    Metric.orientedDist Ω x = -Metric.infDist x (frontier Ω) := by
  have h1 : Metric.infDist x Ω = 0 := by
    rw [← Metric.infDist_closure, Metric.infDist_zero_of_mem hx]
  have hfr_ne : (frontier Ω).Nonempty := hΩ.frontier_nonempty hn
  have h2 : Metric.infDist x Ωᶜ = Metric.infDist x (frontier Ω) := by
    refine le_antisymm ?_ ?_
    · refine Metric.infDist_le_infDist_of_subset (fun z hz ↦ ?_) hfr_ne
      rw [hΩ.isOpen.frontier_eq] at hz; exact hz.2
    · refine (Metric.le_infDist (hΩ.compl_nonempty hn)).mpr fun y hy ↦ ?_
      obtain ⟨z, hz, hsum⟩ := segment_meets_frontier hΩ.isOpen hx hy
      exact (Metric.infDist_le_dist_of_mem hz).trans (by linarith [dist_nonneg (x := z) (y := y)])
  rw [Metric.orientedDist_def, h1, h2, zero_sub]

/-- For $x \in \Omega^c$, the oriented distance satisfies
$t_\Omega(x) = d(x, \partial\Omega)$. -/
theorem IsBoundedCmDomain.orientedDist_of_mem_compl (hn : 1 ≤ n)
    (hΩ : IsBoundedCmDomain Ω m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ωᶜ) :
    Metric.orientedDist Ω x = Metric.infDist x (frontier Ω) := by
  have h1 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem hx
  have hfr_ne : (frontier Ω).Nonempty := hΩ.frontier_nonempty hn
  have h2 : Metric.infDist x Ω = Metric.infDist x (frontier Ω) := by
    refine le_antisymm ?_ ?_
    · rw [← Metric.infDist_closure]
      exact Metric.infDist_le_infDist_of_subset frontier_subset_closure hfr_ne
    · refine (Metric.le_infDist hΩ.nonempty).mpr fun y hy ↦ ?_
      obtain ⟨z, hz, hsum⟩ := segment_meets_frontier hΩ.isOpen (subset_closure hy) hx
      exact (Metric.infDist_le_dist_of_mem hz).trans
        (by linarith [dist_nonneg (x := y) (y := z), dist_comm x y, dist_comm x z])
  rw [Metric.orientedDist_def, h1, h2, sub_zero]

/-- Globally on $\mathbb{R}^n$, $|t_\Omega(x)| = d(x, \partial\Omega)$. -/
theorem IsBoundedCmDomain.abs_orientedDist_eq_infDist (hn : 1 ≤ n)
    (hΩ : IsBoundedCmDomain Ω m) (x : EuclideanSpace ℝ (Fin n)) :
    |Metric.orientedDist Ω x| = Metric.infDist x (frontier Ω) := by
  by_cases hx : x ∈ Ω
  · rw [hΩ.orientedDist_of_mem_closure hn (subset_closure hx), abs_neg,
      abs_of_nonneg Metric.infDist_nonneg]
  · rw [hΩ.orientedDist_of_mem_compl hn hx, abs_of_nonneg Metric.infDist_nonneg]

/-- Chart independence of `EuclideanGeometry.boundaryOuterNormal`: for any local $C^1$ defining
function $(U, \varphi)$ around $\xi \in \partial\Omega$,
$N(\xi) = \|\nabla\varphi(\xi)\|^{-1}\nabla\varphi(\xi)$. -/
theorem IsBoundedCmDomain.boundaryOuterNormal_eq_of_definingFun (hΩ : IsBoundedCmDomain Ω m)
    {U : Set (EuclideanSpace ℝ (Fin n))} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ frontier Ω)
    (hU : IsOpen U) (hξU : ξ ∈ U) (hφ : ContDiffOn ℝ 1 φ U) (hd : fderiv ℝ φ ξ ≠ 0)
    (hΩU : Ω ∩ U = {x ∈ U | φ x < 0}) (_hfrU : frontier Ω ∩ U = {x ∈ U | φ x = 0}) :
    boundaryOuterNormal Ω ξ = ‖gradient φ ξ‖⁻¹ • gradient φ ξ := by
  have hg : gradient φ ξ ≠ 0 := by
    intro h0
    apply hd
    ext v
    have hv := DFunLike.congr_fun (congrArg (InnerProductSpace.toDual ℝ _) h0) v
    rwa [toDual_gradient, map_zero] at hv
  have hloc : IsLocalDefiningFun 1 Ω U φ ξ := ⟨hU, hξU, hφ, hg, fun x hxU ↦ by
    have : x ∈ Ω ∩ U ↔ x ∈ {y ∈ U | φ y < 0} := by rw [hΩU]
    simpa [hxU] using this⟩
  exact boundaryOuterNormal_eq_of_isLocalDefiningFun hΩ.isOpen hξ hloc

/-- At every boundary point $\xi \in \partial\Omega$ ($m \ge 1$), $\|N(\xi)\| = 1$. -/
theorem IsBoundedCmDomain.norm_boundaryOuterNormal_eq_one (hm : 1 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ∈ frontier Ω) :
    ‖boundaryOuterNormal Ω ξ‖ = 1 :=
  norm_boundaryOuterNormal hΩ.isOpen ((hΩ.hasSmoothBoundary.of_le hm).2 ξ hξ)

/-- Local $C^{m-1}$ extension of `EuclideanGeometry.boundaryOuterNormal` near any boundary point
$\xi_0 \in \partial\Omega$. -/
theorem IsBoundedCmDomain.exists_contDiffOn_boundaryOuterNormal_extension (hm : 1 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) {ξ₀ : EuclideanSpace ℝ (Fin n)} (hξ₀ : ξ₀ ∈ frontier Ω) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      ∃ ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        IsOpen U ∧ ξ₀ ∈ U ∧ ContDiffOn ℝ (m - 1) ν U ∧
        EqOn (boundaryOuterNormal Ω) ν (frontier Ω ∩ U) := by
  obtain ⟨U, φ, hU, hξ₀U, hφ, hgrad, hΩU, _⟩ := hΩ.exists_definingFun_eq_sets hm hξ₀
  have hm_sub : (m - 1) + 1 ≤ m := by
    cases m with
    | top => simp
    | coe m' =>
      cases m' with
      | top => simp
      | coe k =>
        norm_cast at hm ⊢
        omega
  have hfd_C : ContDiffOn ℝ (m - 1) (fderiv ℝ φ) U := hφ.fderiv_of_isOpen hU hm_sub
  let toVec :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin n))).symm.toLinearIsometry.toContinuousLinearMap
  have hgrad_C : ContDiffOn ℝ (m - 1) (gradient φ) U :=
    toVec.contDiff.comp_contDiffOn hfd_C
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ ‖gradient φ x‖⁻¹ • gradient φ x
  have hnorm_C : ContDiffOn ℝ (m - 1) (fun x ↦ ‖gradient φ x‖) U :=
    ContDiffOn.norm ℝ hgrad_C fun x hx ↦ (hgrad x hx).1
  have hinv_C : ContDiffOn ℝ (m - 1) (fun x ↦ ‖gradient φ x‖⁻¹) U :=
    hnorm_C.inv fun x hx ↦ norm_ne_zero_iff.mpr (hgrad x hx).1
  refine ⟨U, ν, hU, hξ₀U, hinv_C.smul hgrad_C, fun ξ hξ ↦ ?_⟩
  have hloc : IsLocalDefiningFun 1 Ω U φ ξ :=
    ⟨hU, hξ.2, hφ.of_le hm, (hgrad ξ hξ.2).1, fun x hxU ↦ by
      have : x ∈ Ω ∩ U ↔ x ∈ {y ∈ U | φ y < 0} := by rw [hΩU]
      simpa [hxU] using this⟩
  exact boundaryOuterNormal_eq_of_isLocalDefiningFun hΩ.isOpen hξ.1 hloc

/-- The outward unit normal `EuclideanGeometry.boundaryOuterNormal` is continuous on
$\partial\Omega$. -/
theorem IsBoundedCmDomain.continuousOn_boundaryOuterNormal (hm : 1 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) : ContinuousOn (boundaryOuterNormal Ω) (frontier Ω) := by
  intro ξ₀ hξ₀
  obtain ⟨U, ν, hU, hξ₀U, hνC, heq⟩ :=
    hΩ.exists_contDiffOn_boundaryOuterNormal_extension hm hξ₀
  have hν_cont : ContinuousWithinAt ν (frontier Ω) ξ₀ :=
    (hνC.continuousOn.continuousAt (hU.mem_nhds hξ₀U)).continuousWithinAt
  have hev : boundaryOuterNormal Ω =ᶠ[𝓝[frontier Ω] ξ₀] ν := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [hU.mem_nhds hξ₀U] with x hxU hxfr
    exact heq ⟨hxfr, hxU⟩
  exact hν_cont.congr_of_eventuallyEq hev (heq ⟨hξ₀, hξ₀U⟩)

/-- Lebesgue nullity of the boundary: for $n \ge 1$ and $m \ge 1$, the boundary
$\partial\Omega$ of a bounded $C^m$ domain $\Omega \subset \mathbb{R}^n$ has $n$-dimensional
Lebesgue measure zero. -/
theorem IsBoundedCmDomain.volume_frontier_eq_zero (_hn : 1 ≤ n) (hm : 1 ≤ m)
    (hΩ : IsBoundedCmDomain Ω m) : MeasureTheory.volume (frontier Ω) = 0 := by
  have hlocal : ∀ ξ₀ : EuclideanSpace ℝ (Fin n),
      ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ ξ₀ ∈ W ∧
        MeasureTheory.volume (frontier Ω ∩ W) = 0 := by
    intro ξ₀
    by_cases hξ₀ : ξ₀ ∈ frontier Ω
    · obtain ⟨U₀, φ, hU₀, hξ₀U₀, hφ, hgrad, _, hfrU₀⟩ := hΩ.exists_definingFun_eq_sets hm hξ₀
      have hd₀ : fderiv ℝ φ ξ₀ ≠ 0 := (hgrad ξ₀ hξ₀U₀).2
      have hφ1 : ContDiffOn ℝ 1 φ U₀ := hφ.of_le hm
      have hφAt : ∀ z ∈ U₀, ContDiffAt ℝ 1 φ z := fun z hz ↦ hφ1.contDiffAt (hU₀.mem_nhds hz)
      have hstrict : HasStrictFDerivAt φ (fderiv ℝ φ ξ₀) ξ₀ :=
        (hφAt ξ₀ hξ₀U₀).hasStrictFDerivAt_fderiv one_ne_zero
      obtain ⟨v₀, hv₀⟩ := ContinuousLinearMap.exists_ne_zero hd₀
      have hrange : (fderiv ℝ φ ξ₀).range = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro y
        refine ⟨(y / fderiv ℝ φ ξ₀ v₀) • v₀, ?_⟩
        simp [div_mul_cancel₀ _ hv₀]
      have hker : (fderiv ℝ φ ξ₀).ker.ClosedComplemented :=
        (fderiv ℝ φ ξ₀).ker_closedComplemented_of_finiteDimensional_range
      obtain ⟨e, hξ₀_src, he_src_sub, _, he_symm_C, hslice⟩ :=
        hstrict.exists_isSliceChart_preimage_zero hrange hker hU₀ hξ₀U₀ hφAt
      refine ⟨e.source, e.open_source, hξ₀_src, ?_⟩
      have hker_ne_top : (fderiv ℝ φ ξ₀).ker ≠ ⊤ := fun htop ↦ hd₀ (by
        ext v
        have : v ∈ (fderiv ℝ φ ξ₀).ker := htop ▸ Submodule.mem_top
        exact this)
      have hvol_ker :
          MeasureTheory.volume ((fderiv ℝ φ ξ₀).ker : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
        MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hker_ne_top
      have hvol_inter : MeasureTheory.volume
          (e.target ∩ ((fderiv ℝ φ ξ₀).ker : Set (EuclideanSpace ℝ (Fin n)))) = 0 :=
        MeasureTheory.measure_mono_null inter_subset_right hvol_ker
      have hdiff_symm : DifferentiableOn ℝ e.symm
          (e.target ∩ ((fderiv ℝ φ ξ₀).ker : Set (EuclideanSpace ℝ (Fin n)))) :=
        fun y hy ↦ (he_symm_C y hy.1).differentiableAt one_ne_zero |>.differentiableWithinAt
      have hvol_img : MeasureTheory.volume
          (e.symm '' (e.target ∩ ((fderiv ℝ φ ξ₀).ker : Set (EuclideanSpace ℝ (Fin n))))) = 0 :=
        MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
          MeasureTheory.volume hdiff_symm hvol_inter
      have hsub : frontier Ω ∩ e.source ⊆
          e.symm '' (e.target ∩ ((fderiv ℝ φ ξ₀).ker : Set (EuclideanSpace ℝ (Fin n)))) := by
        intro x ⟨hxfr, hxsrc⟩
        have hxU₀ : x ∈ U₀ := he_src_sub hxsrc
        have hφx : φ x = 0 := (hfrU₀ ▸ ⟨hxfr, hxU₀⟩ : x ∈ {y ∈ U₀ | φ y = 0}).2
        have hex_mem : e x ∈ e.target ∩ ((fderiv ℝ φ ξ₀).ker : Set (EuclideanSpace ℝ (Fin n))) :=
          ⟨e.map_source hxsrc, (hslice.mem_iff hxsrc).mp hφx⟩
        exact ⟨e x, hex_mem, e.left_inv hxsrc⟩
      exact MeasureTheory.measure_mono_null hsub hvol_img
    · refine ⟨(frontier Ω)ᶜ, isClosed_frontier.isOpen_compl, hξ₀, ?_⟩
      simp
  choose W hW_open hξ_W hW_vol using hlocal
  obtain ⟨s, hs⟩ := hΩ.isCompact_frontier.elim_finite_subcover W hW_open fun ξ _ ↦
    mem_iUnion.mpr ⟨ξ, hξ_W ξ⟩
  have hcover : frontier Ω ⊆ ⋃ ξ ∈ s, (frontier Ω ∩ W ξ) := by
    intro x hx
    obtain ⟨ξ, hξs, hxW⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr ⟨ξ, hξs, hx, hxW⟩
  exact nonpos_iff_eq_zero.mp
    ((MeasureTheory.measure_mono hcover).trans ((MeasureTheory.measure_biUnion_finset_le s _).trans
      (by simp [hW_vol])))

end BasicProperties

/-! ### Canonical bounded $C^\infty$ domain models and sharpness witnesses -/

section CanonicalModels

/-- For every $n \ge 1$, center $c \in \mathbb{R}^n$, radius $\rho > 0$, and regularity order
$m$, the open Euclidean ball $B_\rho(c)$ is a bounded $C^m$ domain. -/
theorem isBoundedCmDomain_ball {n : ℕ} {m : WithTop ℕ∞} (_hn : 1 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {ρ : ℝ} (hρ : 0 < ρ) :
    IsBoundedCmDomain (Metric.ball c ρ) m :=
  ⟨Metric.isBounded_ball, ⟨c, Metric.mem_ball_self hρ⟩, (hasSmoothBoundary_ball c hρ).of_le le_top⟩

/-- For every $a < b$ in $\mathbb{R}$ and every regularity order $m$, the bounded open interval
$(a, b) \subset \mathbb{R}^1$ is a bounded $C^m$ domain. -/
theorem isBoundedCmDomain_Ioo_fin_one {m : WithTop ℕ∞} {a b : ℝ} (hab : a < b) :
    IsBoundedCmDomain {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} m := by
  let c : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 ((a + b) / 2)
  let ρ : ℝ := (b - a) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have heq : {x : EuclideanSpace ℝ (Fin 1) | a < x 0 ∧ x 0 < b} = Metric.ball c ρ := by
    ext x
    simp only [mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, c, ρ]
    rw [EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
      PiLp.single_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs, Finset.sum_singleton,
      Real.sqrt_sq_eq_abs, abs_lt]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [heq]
  exact isBoundedCmDomain_ball le_rfl c hρ

/-- For $n \ge 1$, the entire space $\mathbb{R}^n$ is not a bounded $C^m$ domain. -/
theorem not_isBoundedCmDomain_univ {n : ℕ} {m : WithTop ℕ∞} (hn : 1 ≤ n) :
    ¬ IsBoundedCmDomain (Set.univ : Set (EuclideanSpace ℝ (Fin n))) m :=
  fun h ↦ by obtain ⟨x, hx⟩ := h.compl_nonempty hn; simp at hx

/-- The empty set $\emptyset \subset \mathbb{R}^n$ is not a bounded $C^m$ domain. -/
theorem not_isBoundedCmDomain_empty {n : ℕ} {m : WithTop ℕ∞} :
    ¬ IsBoundedCmDomain (∅ : Set (EuclideanSpace ℝ (Fin n))) m :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

end CanonicalModels

end EuclideanGeometry
