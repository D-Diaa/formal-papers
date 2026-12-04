/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

import PaperLib.MeasureTheory.Function.Lp.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving

/-!
# Lipschitz Geometry of Truncated Exterior Domains and Sequential Rellich--Kondrachov Compactness

This module establishes uniform Lipschitz regularity for ball-truncated exterior domains
`Ω ∩ ball 0 R` (`Ωᶜ ⊆ ball 0 R`, `R > 0`) both in coordinate-free Hilbert product spaces
`WithLp 2 (ℝ × E)` and in finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin n)`
(`n > 0`), together with compact Sobolev value inclusions and general-dimension sequential
Rellich--Kondrachov compactness in `L^r` (`1 ≤ r < ∞`) for real-valued and finite-dimensional
complex-vector-valued functions defined via directional weak derivatives.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main results

* `PaperLib.Analysis.Sobolev.frontier_inter_ball_subset`: frontier inclusion
  `frontier (Ω ∩ ball 0 R) ⊆ frontier Ω ∪ sphere 0 R` for open `Ω` and `R > 0`.
* `PaperLib.Analysis.Sobolev.isLipschitzDomainWith_inter_ball`: if `Ω ⊆ WithLp 2 (ℝ × E)` is an
  `L`-Lipschitz domain with `Ωᶜ ⊆ ball 0 R` (`R > 0`), then `Ω ∩ ball 0 R` is a
  `(max L 1)`-Lipschitz domain.
* `PaperLib.Analysis.Sobolev.isLipschitzDomainWith_image_inter_ball`: image of `Ω ∩ ball 0 R`
  under `TauCeti.PDE.euclideanSplitEquiv hn` is a Lipschitz domain whenever `Ω ⊆ ℝⁿ` (`n > 0`)
  has `HasLipschitzBoundary r₀ M Ω` and `Ωᶜ ⊆ ball 0 R`.
* `PaperLib.Analysis.Sobolev.isCompactOperator_valueL_inter_ball`: compactness of
  `TauCeti.W1p.valueL` on `Ω ∩ ball 0 R` in finite-dimensional `WithLp 2 (ℝ × E)`.
* `PaperLib.Analysis.Sobolev.exists_w1p_of_hasWeakLineDerivOn_euclidean`: realization in
  `TauCeti.W1p` on the coordinate-split image of an open set `U ⊆ ℝⁿ` from coordinate
  directional weak derivatives, with norm control.
* `PaperLib.Analysis.Sobolev.rellich_kondrachov_real_of_isLipschitzDomainWith_image`,
  `PaperLib.Analysis.Sobolev.rellich_kondrachov_real_inter_ball`: sequential `L^r`
  Rellich--Kondrachov compactness (`1 ≤ r < ∞`) for real-valued functions on Lipschitz-image and
  truncated exterior domains in `ℝⁿ` (`n > 0`).
* `PaperLib.Analysis.Sobolev.rellich_kondrachov_complex_vec_of_isLipschitzDomainWith_image`,
  `PaperLib.Analysis.Sobolev.rellich_kondrachov_complex_vec_inter_ball`: sequential `L^r`
  Rellich--Kondrachov compactness (`1 ≤ r < ∞`) for `EuclideanSpace ℂ ι`-valued functions on
  Lipschitz-image and truncated exterior domains in `ℝⁿ` (`n > 0`).

## References

* M. S. Agranovich, *Sobolev Spaces, Their Generalizations and Elliptic Problems in Smooth and
  Lipschitz Domains*, Springer, 2015 (`doi:10.1007/978-3-319-14648-5`).
* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics 181,
  American Mathematical Society, 2017 (`doi:10.1090/gsm/181`).
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003
  (`ISBN 978-0-12-044143-3`).
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010 (`doi:10.1007/978-0-387-70914-7`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.Analysis.Sobolev

/-! ### Truncated Exterior Lipschitz Geometry and Compact Embeddings -/

/-- The topological frontier of `Ω ∩ ball (0 : E) R` for open `Ω` and `R > 0` is contained in
`frontier Ω ∪ sphere (0 : E) R`. -/
theorem frontier_inter_ball_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {R : ℝ} (hΩ : IsOpen Ω) (hR : 0 < R) :
    frontier (Ω ∩ ball (0 : E) R) ⊆ frontier Ω ∪ sphere (0 : E) R := by
  intro x hx
  have hclΩ : x ∈ closure Ω := closure_mono inter_subset_left hx.1
  have hclB : x ∈ closedBall (0 : E) R := by
    rw [← closure_ball (0 : E) hR.ne']
    exact closure_mono inter_subset_right hx.1
  have hnot : x ∉ Ω ∩ ball (0 : E) R := by
    simpa only [(hΩ.inter isOpen_ball).interior_eq] using hx.2
  by_cases hxΩ : x ∈ Ω
  · right
    have hxB : x ∉ ball (0 : E) R := fun h ↦ hnot ⟨hxΩ, h⟩
    rw [mem_sphere_zero_iff_norm]
    rw [mem_closedBall_zero_iff] at hclB
    rw [mem_ball_zero_iff] at hxB
    linarith
  · left
    exact ⟨hclΩ, by rwa [hΩ.interior_eq]⟩

/-- If `Ω ⊆ WithLp 2 (ℝ × E)` is an `L`-Lipschitz domain with `Ωᶜ ⊆ ball 0 R` (`R > 0`), then
`Ω ∩ ball 0 R` is a `(max L 1)`-Lipschitz domain. -/
theorem isLipschitzDomainWith_inter_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} {R : ℝ}
    (hΩ : Ω.IsLipschitzDomainWith L) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    (Ω ∩ ball 0 R).IsLipschitzDomainWith (max L 1) := by
  have hΩ_open : IsOpen Ω := ((Set.isLipschitzDomainWith_iff Ω L).mp hΩ).1
  rw [Set.isLipschitzDomainWith_iff]
  refine ⟨hΩ_open.inter isOpen_ball, fun x hx ↦ ?_⟩
  rcases frontier_inter_ball_subset hΩ_open hR hx with hxΩ | hxS
  · have hx_notΩ : x ∉ Ω := by simpa only [hΩ_open.interior_eq] using hxΩ.2
    have hx_ball : ‖x‖ < R := by simpa only [mem_ball_zero_iff] using hcompl hx_notΩ
    set δ : ℝ := R - ‖x‖
    have hδ : 0 < δ := sub_pos.mpr hx_ball
    obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff Ω L x).mp
      (((Set.isLipschitzDomainWith_iff Ω L).mp hΩ).2 x hxΩ)
    obtain ⟨ha, hb, hφ0, hLipφ, hmem⟩ := (Set.isLipschitzChartWith_iff Ω L e φ a b).mp hchart
    set a' : ℝ := min a (δ / 2)
    set b' : ℝ := min b (δ / 2)
    have ha' : 0 < a' := lt_min ha (half_pos hδ)
    have hb' : 0 < b' := lt_min hb (half_pos hδ)
    refine (Set.isLipschitzDomainAtWith_iff (Ω ∩ ball 0 R) (max L 1) x).mpr
      ⟨e, φ, a', b', hex,
        (Set.isLipschitzChartWith_iff (Ω ∩ ball 0 R) (max L 1) e φ a' b').mpr
          ⟨ha', hb', hφ0, hLipφ.weaken (le_max_left L 1), fun z hz ↦ ?_⟩⟩
    have hz₀ : z ∈ TauCeti.normalCylinder a b :=
      TauCeti.normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz
    rw [TauCeti.mem_normalCylinder] at hz
    have hznorm : ‖z‖ < δ := by
      have h1 : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
        nlinarith [WithLp.prod_norm_sq_eq_of_L2 z, norm_nonneg z,
          norm_nonneg z.fst, norm_nonneg z.snd]
      rw [Real.norm_eq_abs] at h1
      linarith [abs_lt.mpr ⟨hz.1, hz.2.1⟩, min_le_right a (δ / 2),
        min_le_right b (δ / 2), hz.2.2]
    have hdist : dist (e.symm z) x < δ := by
      rw [← e.symm_apply_apply x, hex, e.symm.isometry.dist_eq, dist_zero_right]
      exact hznorm
    have hnorm_lt : ‖e.symm z‖ < R := by
      rw [dist_eq_norm] at hdist
      linarith [norm_sub_norm_le (e.symm z) x]
    have hmemΩ : e.symm z ∈ Ω ↔ φ z.snd < z.fst := hmem z hz₀
    exact ⟨fun h ↦ hmemΩ.mp h.1,
      fun h ↦ ⟨hmemΩ.mpr h, by simpa only [mem_ball_zero_iff] using hnorm_lt⟩⟩
  · have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hxS
    have hxΩ : x ∈ Ω := by
      by_contra hnot
      have hlt : ‖x‖ < R := by simpa only [mem_ball_zero_iff] using hcompl hnot
      linarith
    obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
    have hball_lip := TauCeti.isLipschitzDomainWith_ball (E := E)
      (0 : WithLp 2 (ℝ × E)) hR (by positivity : (0 : ℝ≥0) < max L 1)
    have hfx : x ∈ frontier (ball (0 : WithLp 2 (ℝ × E)) R) := by
      rwa [frontier_ball (0 : WithLp 2 (ℝ × E)) hR.ne']
    obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp
      (((Set.isLipschitzDomainWith_iff ..).mp hball_lip).2 x hfx)
    obtain ⟨ha, hb, hφ0, hLipφ, hmem⟩ := (Set.isLipschitzChartWith_iff ..).mp hchart
    set a' : ℝ := min a (δ / 2)
    set b' : ℝ := min b (δ / 2)
    have ha' : 0 < a' := lt_min ha (half_pos hδ)
    have hb' : 0 < b' := lt_min hb (half_pos hδ)
    refine (Set.isLipschitzDomainAtWith_iff (Ω ∩ ball 0 R) (max L 1) x).mpr
      ⟨e, φ, a', b', hex,
        (Set.isLipschitzChartWith_iff (Ω ∩ ball 0 R) (max L 1) e φ a' b').mpr
          ⟨ha', hb', hφ0, hLipφ, fun z hz ↦ ?_⟩⟩
    have hz₀ : z ∈ TauCeti.normalCylinder a b :=
      TauCeti.normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz
    rw [TauCeti.mem_normalCylinder] at hz
    have hznorm : ‖z‖ < δ := by
      have h1 : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
        nlinarith [WithLp.prod_norm_sq_eq_of_L2 z, norm_nonneg z,
          norm_nonneg z.fst, norm_nonneg z.snd]
      rw [Real.norm_eq_abs] at h1
      linarith [abs_lt.mpr ⟨hz.1, hz.2.1⟩, min_le_right a (δ / 2),
        min_le_right b (δ / 2), hz.2.2]
    have hdist : dist (e.symm z) x < δ := by
      rw [← e.symm_apply_apply x, hex, e.symm.isometry.dist_eq, dist_zero_right]
      exact hznorm
    have hmemΩ : e.symm z ∈ Ω := hball_sub hdist
    have hiff := hmem z hz₀
    exact ⟨fun h ↦ hiff.mp h.2, fun h ↦ ⟨hmemΩ, hiff.mpr h⟩⟩

/-- Any exterior-type domain `Ω ⊆ ℝⁿ` (`n > 0`) with uniformly Lipschitz boundary and
`Ωᶜ ⊆ ball 0 R` (`R > 0`) maps under `TauCeti.PDE.euclideanSplitEquiv` on `Ω ∩ ball 0 R` to a
`TauCeti` Lipschitz domain. -/
theorem isLipschitzDomainWith_image_inter_ball {n : ℕ} (hn : 0 < n) {r₀ M : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ} (hΩ : MeasureTheory.HasLipschitzBoundary r₀ M Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) :
    ∃ L : ℝ≥0, (TauCeti.PDE.euclideanSplitEquiv hn '' (Ω ∩ ball 0 R)).IsLipschitzDomainWith L := by
  let e := TauCeti.PDE.euclideanSplitEquiv hn
  obtain ⟨L, hL⟩ := TauCeti.PDE.HasLipschitzBoundary.isLipschitzDomainWith_image hΩ hn
  have heq : e '' (Ω ∩ ball 0 R) = (e '' Ω) ∩ ball 0 R := by
    ext y
    simp only [mem_image, mem_inter_iff, mem_ball_zero_iff]
    constructor
    · rintro ⟨x, ⟨hxΩ, hxB⟩, rfl⟩
      exact ⟨⟨x, hxΩ, rfl⟩, by simpa only [e.norm_map] using hxB⟩
    · rintro ⟨⟨x, hxΩ, rfl⟩, hyB⟩
      exact ⟨x, ⟨hxΩ, by simpa only [e.norm_map] using hyB⟩, rfl⟩
  have hcompl' : (e '' Ω)ᶜ ⊆ ball 0 R := by
    intro y hy
    have hnot : e.symm y ∉ Ω := fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩
    have hyB := hcompl hnot
    rw [mem_ball_zero_iff] at hyB ⊢
    rwa [e.symm.norm_map] at hyB
  rw [heq]
  exact ⟨max L 1, isLipschitzDomainWith_inter_ball hL hR hcompl'⟩

/-- Compactness of the canonical Sobolev value inclusion `TauCeti.W1p.valueL` on a ball-truncated
exterior Lipschitz domain `Ω ∩ ball 0 R` in finite-dimensional `WithLp 2 (ℝ × E)`. -/
theorem isCompactOperator_valueL_inter_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0} {R : ℝ} (hΩ : Ω.IsLipschitzDomainWith L)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsCompactOperator (TauCeti.W1p.valueL
      (mu := (volume : Measure (WithLp 2 (ℝ × E))))
      (Omega := ⟨Ω ∩ ball 0 R, ((Set.isLipschitzDomainWith_iff _ _).mp hΩ).1.inter isOpen_ball⟩)
      (p := p)) := by
  have hLip : (Ω ∩ ball 0 R).IsLipschitzDomainWith (max L 1) :=
    isLipschitzDomainWith_inter_ball hΩ hR hcompl
  have hbdd : Bornology.IsBounded (Ω ∩ ball (0 : WithLp 2 (ℝ × E)) R) :=
    isBounded_ball.subset inter_subset_right
  have _ := hp
  exact TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hLip hbdd

/-! ### General-Dimension Sequential Rellich--Kondrachov Compactness -/

private lemma measurePreserving_split_symm_restrict {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    MeasurePreserving (TauCeti.PDE.euclideanSplitEquiv hn).symm
      (volume.restrict (TauCeti.PDE.euclideanSplitEquiv hn '' U))
      (volume.restrict U) := by
  let e := TauCeti.PDE.euclideanSplitEquiv hn
  have hpre : e.symm ⁻¹' U = e '' U := by
    ext y
    exact ⟨fun h ↦ ⟨_, h, e.apply_symm_apply y⟩,
      fun ⟨x, hx, hxy⟩ ↦ by simp only [mem_preimage, ← hxy, e.symm_apply_apply]; exact hx⟩
  simpa only [hpre] using e.symm.measurePreserving.restrict_preimage hU.measurableSet

private lemma hasWeakFDerivOn_of_coord_weakLineDerivOn {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hweak : ∀ k : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (g k) (EuclideanSpace.single k 1)) :
    TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ f fun x ↦
      ∑ k : Fin n, g k x • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := by
  have hloc : LocallyIntegrableOn f U volume := (hweak ⟨0, hn⟩).locallyIntegrableOn
  refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc fun k ↦ ?_
  have hval : (fun x ↦
      (∑ j : Fin n, g j x • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis k)) = g k := by
    ext x
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.proj_apply, PiLp.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hval]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact hweak k

private lemma exists_w1p_of_hasWeakLineDerivOn_opens {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 ≤ p)
    (U' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))
    (hU'_eq : (U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) =
      TauCeti.PDE.euclideanSplitEquiv hn '' U)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hweak : ∀ k : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (g k) (EuclideanSpace.single k 1))
    (hf : MemLp f p (volume.restrict U)) (hg : ∀ k : Fin n, MemLp (g k) p (volume.restrict U)) :
    ∃ v : TauCeti.W1p volume U' p,
      TauCeti.W1p.value v =ᵐ[volume.restrict (U' : Set _)]
        (f ∘ (TauCeti.PDE.euclideanSplitEquiv hn).symm) ∧
      ‖v‖ ≤ lpNorm f p (volume.restrict U) + ∑ k : Fin n, lpNorm (g k) p (volume.restrict U) := by
  let e := TauCeti.PDE.euclideanSplitEquiv hn
  let Model := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))
  set μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.restrict U
  set μ' : Measure Model := volume.restrict (U' : Set Model)
  have hmp_symm : MeasurePreserving e.symm μ' μ := by
    change MeasurePreserving e.symm (volume.restrict (U' : Set Model)) μ
    rw [hU'_eq]
    exact measurePreserving_split_symm_restrict hn hU
  let D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun x ↦
    ∑ k : Fin n, g k x • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let eCLE : Model ≃L[ℝ] EuclideanSpace ℝ (Fin n) := e.symm.toContinuousLinearEquiv
  let D' : Model → Model →L[ℝ] ℝ :=
    fun y ↦ (D (eCLE y)).comp (eCLE : Model →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hD_weak : TauCeti.HasWeakFDerivOn volume ⟨U, hU⟩ f D :=
    hasWeakFDerivOn_of_coord_weakLineDerivOn hn hU hweak
  have hD'_weak : TauCeti.HasWeakFDerivOn volume U' (f ∘ eCLE) D' :=
    hD_weak.comp_continuousLinearEquiv eCLE e.symm.measurePreserving fun y hy ↦ by
      have hy' : y ∈ (U' : Set Model) := hy
      rw [hU'_eq] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      change eCLE (e x) ∈ U
      simpa only [eCLE, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply] using hx
  have hf'_mem : MemLp (f ∘ e.symm) p μ' := hf.comp_measurePreserving hmp_symm
  have hterm_mem : ∀ k : Fin n,
      MemLp (fun x ↦ g k x • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) p μ :=
    fun k ↦ (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).comp_memLp' (hg k)
  have hD_mem : MemLp D p μ :=
    PaperLib.MeasureTheory.Lp.memLp_finset_sum Finset.univ fun k _ ↦ hterm_mem k
  have hD'_mem : MemLp D' p μ' :=
    ((ContinuousLinearMap.compL ℝ Model (EuclideanSpace ℝ (Fin n)) ℝ).flip
      (eCLE : Model →L[ℝ] EuclideanSpace ℝ (Fin n))).comp_memLp'
      (hD_mem.comp_measurePreserving hmp_symm)
  obtain ⟨v, hv_val, hv_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hf'_mem hD'_mem hD'_weak
  refine ⟨v, hv_val, ?_⟩
  have hnorm_val : ‖TauCeti.W1p.value v‖ = lpNorm f p μ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hv_val,
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp_symm, lpNorm]
  have hnorm_grad : ‖TauCeti.W1p.gradient v‖ ≤ ∑ k : Fin n, lpNorm (g k) p μ := by
    have hg_eq : ‖TauCeti.W1p.gradient v‖ = lpNorm D' p μ' := by
      rw [Lp.norm_def, eLpNorm_congr_ae hv_grad, lpNorm]
      congr 1
      refine eLpNorm_congr_norm_ae
        ((InnerProductSpace.toDual ℝ Model).symm.continuous.comp_aestronglyMeasurable
          hD'_mem.aestronglyMeasurable)
        hD'_mem.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      exact (InnerProductSpace.toDual ℝ Model).symm.norm_map (D' y)
    rw [hg_eq]
    have hD'_le : lpNorm D' p μ' ≤ lpNorm D p μ := by
      have hcomp : lpNorm D' p μ' ≤ 1 * lpNorm (D ∘ e.symm) p μ' := by
        refine PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul zero_le_one
          hD'_mem.aestronglyMeasurable (hD_mem.comp_measurePreserving hmp_symm)
          (Eventually.of_forall fun y ↦ ?_)
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
        simpa only [D', eCLE, Function.comp_apply, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          ContinuousLinearEquiv.coe_coe, e.symm.norm_map] using
          (D (e.symm y)).le_opNorm (e.symm w)
      rw [one_mul] at hcomp
      refine hcomp.trans_eq ?_
      rw [lpNorm, lpNorm, eLpNorm_comp_measurePreserving hD_mem.aestronglyMeasurable hmp_symm]
    refine hD'_le.trans ((PaperLib.MeasureTheory.Lp.lpNorm_finset_sum_le hp1 Finset.univ
      fun k _ ↦ hterm_mem k).trans ?_)
    refine Finset.sum_le_sum fun k _ ↦ ?_
    refine (PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul zero_le_one
      (hterm_mem k).aestronglyMeasurable (hg k) (Eventually.of_forall fun x ↦ ?_)).trans_eq
      (one_mul _)
    rw [one_mul, norm_smul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    rw [one_mul]
    exact PiLp.norm_apply_le w k
  calc
    ‖v‖ ≤ ‖TauCeti.W1p.value v‖ + ‖TauCeti.W1p.gradient v‖ :=
      TauCeti.W1p.norm_le_norm_value_add_norm_gradient v
    _ ≤ lpNorm f p μ + ∑ k : Fin n, lpNorm (g k) p μ :=
      add_le_add hnorm_val.le hnorm_grad

/-- Realizing a function `f ∈ L^p(U)` on an open set `U ⊆ ℝⁿ` (`n > 0`) with directional weak
derivatives `g k ∈ L^p(U)` along the standard coordinate vectors as an element of `TauCeti.W1p`
on the coordinate-split image of `U`, with explicit `W^{1,p}` norm bound. -/
theorem exists_w1p_of_hasWeakLineDerivOn_euclidean {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 ≤ p) (f : EuclideanSpace ℝ (Fin n) → ℝ) (g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
    (hweak : ∀ k : Fin n,
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (g k) (EuclideanSpace.single k 1))
    (hf : MemLp f p (volume.restrict U)) (hg : ∀ k : Fin n, MemLp (g k) p (volume.restrict U)) :
    ∃ v : TauCeti.W1p volume
        ⟨TauCeti.PDE.euclideanSplitEquiv hn '' U,
          (TauCeti.PDE.euclideanSplitEquiv hn).toHomeomorph.isOpenMap _ hU⟩ p,
      TauCeti.W1p.value v =ᵐ[volume.restrict (TauCeti.PDE.euclideanSplitEquiv hn '' U)]
        (f ∘ (TauCeti.PDE.euclideanSplitEquiv hn).symm) ∧
      ‖v‖ ≤ lpNorm f p (volume.restrict U) + ∑ k : Fin n, lpNorm (g k) p (volume.restrict U) :=
  exists_w1p_of_hasWeakLineDerivOn_opens hn hU hp1
    ⟨TauCeti.PDE.euclideanSplitEquiv hn '' U,
      (TauCeti.PDE.euclideanSplitEquiv hn).toHomeomorph.isOpenMap _ hU⟩
    rfl f g hweak hf hg

private lemma w1p_valueL_subseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U' : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hU_lip : (U' : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hU_bdd : Bornology.IsBounded (U' : Set (WithLp 2 (ℝ × E))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (v : ℕ → TauCeti.W1p volume U' p) {M : ℝ}
    (hv_norm : ∀ m, ‖v m‖ ≤ M) :
    ∃ (y₀ : Lp ℝ p (volume.restrict (U' : Set (WithLp 2 (ℝ × E))))) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun k ↦ ‖TauCeti.W1p.valueL (v (φ k)) - y₀‖) atTop (𝓝 0) := by
  have hcomp : IsCompactOperator (TauCeti.W1p.valueL (mu := volume) (Omega := U') (p := p)) :=
    TauCeti.W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hU_lip hU_bdd
  obtain ⟨y₀, φ, hφ, htend⟩ := hcomp.exists_subseq_tendsto hv_norm
  exact ⟨y₀, φ, hφ, tendsto_iff_norm_sub_tendsto_zero.mp htend⟩

private lemma lpNorm_sub_eq_of_ae_comp {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {U' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))}
    (hU'_eq : (U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) =
      TauCeti.PDE.euclideanSplitEquiv hn '' U)
    {f₀ : EuclideanSpace ℝ (Fin n) → ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (volume.restrict U)) (hf₀ : MemLp f₀ p (volume.restrict U))
    {v : TauCeti.W1p volume U' p}
    (hv_val : TauCeti.W1p.value v =ᵐ[volume.restrict (U' : Set _)]
      (f ∘ (TauCeti.PDE.euclideanSplitEquiv hn).symm))
    (y₀ : Lp ℝ p (volume.restrict (U' : Set _)))
    (hy₀ : f₀ = fun x ↦ (y₀ : _ → ℝ) (TauCeti.PDE.euclideanSplitEquiv hn x)) :
    ‖TauCeti.W1p.valueL v - y₀‖ = lpNorm (f - f₀) p (volume.restrict U) := by
  set e := TauCeti.PDE.euclideanSplitEquiv hn
  have hmp_symm : MeasurePreserving e.symm (volume.restrict (U' : Set _)) (volume.restrict U) := by
    rw [hU'_eq]
    exact measurePreserving_split_symm_restrict hn hU_open
  have hae : ((TauCeti.W1p.valueL v - y₀ :
        Lp ℝ p (volume.restrict (U' : Set _))) : _ → ℝ)
      =ᵐ[volume.restrict (U' : Set _)] ((f - f₀) ∘ e.symm) := by
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.valueL v) y₀, hv_val] with y hy1 hy2
    rw [hy1, Pi.sub_apply, TauCeti.W1p.valueL_apply, hy2, hy₀]
    simp only [Function.comp_apply, Pi.sub_apply, e, LinearIsometryEquiv.apply_symm_apply]
  rw [Lp.norm_def, lpNorm]
  exact congrArg ENNReal.toReal
    ((eLpNorm_congr_ae hae).trans
      (eLpNorm_comp_measurePreserving (hf.sub hf₀).aestronglyMeasurable hmp_symm))

private lemma rellich_kondrachov_real_aux {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ≥0} {r : ℝ} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U)
    (U' : Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))
    (hU'_eq : (U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) =
      TauCeti.PDE.euclideanSplitEquiv hn '' U)
    (hU_lip : (U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))).IsLipschitzDomainWith L)
    (hr : 1 ≤ r) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (hweak : ∀ m k,
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU_open⟩ (f m) (g m k) (EuclideanSpace.single k 1))
    (hf : ∀ m, MemLp (f m) (ENNReal.ofReal r) (volume.restrict U))
    (hg : ∀ m k, MemLp (g m k) (ENNReal.ofReal r) (volume.restrict U))
    (hbdd : ∀ m, lpNorm (f m) (ENNReal.ofReal r) (volume.restrict U) +
      ∑ k : Fin n, lpNorm (g m k) (ENNReal.ofReal r) (volume.restrict U) ≤ M) :
    ∃ (φ : ℕ → ℕ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono φ ∧ MemLp f₀ (ENNReal.ofReal r) (volume.restrict U) ∧
      Tendsto (fun k ↦ lpNorm (f (φ k) - f₀) (ENNReal.ofReal r) (volume.restrict U))
        atTop (𝓝 0) := by
  let e := TauCeti.PDE.euclideanSplitEquiv hn
  set p := ENNReal.ofReal r
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hr
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hbdd' : Bornology.IsBounded (U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) := by
    rw [hU'_eq]
    exact e.isometry.lipschitzWith.isBounded_image hU_bdd
  have hmp_fwd : MeasurePreserving e (volume.restrict U)
      (volume.restrict (U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))))) := by
    have hpre : e ⁻¹' (U' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))))) = U := by
      rw [hU'_eq]
      exact e.injective.preimage_image U
    simpa only [hpre] using e.measurePreserving.restrict_preimage U'.isOpen.measurableSet
  have hv_ex : ∀ m, ∃ v : TauCeti.W1p volume U' p,
      TauCeti.W1p.value v =ᵐ[volume.restrict (U' : Set _)] (f m ∘ e.symm) ∧ ‖v‖ ≤ M :=
    fun m ↦ by
      obtain ⟨v, hv_val, hv_le⟩ := exists_w1p_of_hasWeakLineDerivOn_opens hn hU_open hp1 U' hU'_eq
        (f m) (g m) (hweak m) (hf m) (hg m)
      exact ⟨v, hv_val, hv_le.trans (hbdd m)⟩
  choose v hv_val hv_norm using hv_ex
  obtain ⟨y₀, φ, hφ, htend⟩ := w1p_valueL_subseq hU_lip hbdd' v hv_norm
  let f₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (y₀ : _ → ℝ) (e x)
  have hf₀ : MemLp f₀ p (volume.restrict U) := (Lp.memLp y₀).comp_measurePreserving hmp_fwd
  refine ⟨φ, f₀, hφ, hf₀, ?_⟩
  refine htend.congr fun k ↦ ?_
  exact lpNorm_sub_eq_of_ae_comp hn hU_open hU'_eq (hf (φ k)) hf₀ (hv_val (φ k)) y₀ rfl

/-- Real-valued sequential Rellich--Kondrachov compactness in `L^r(U)` (`1 ≤ r < ∞`) on any
bounded open set `U ⊆ ℝⁿ` (`n > 0`) whose coordinate-split image is a Lipschitz domain. -/
theorem rellich_kondrachov_real_of_isLipschitzDomainWith_image {n : ℕ} (hn : 0 < n)
    {U : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ≥0} {r : ℝ} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U)
    (hU_lip : (TauCeti.PDE.euclideanSplitEquiv hn '' U).IsLipschitzDomainWith L)
    (hr : 1 ≤ r) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (hweak : ∀ m k,
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU_open⟩ (f m) (g m k) (EuclideanSpace.single k 1))
    (hf : ∀ m, MemLp (f m) (ENNReal.ofReal r) (volume.restrict U))
    (hg : ∀ m k, MemLp (g m k) (ENNReal.ofReal r) (volume.restrict U))
    (hbdd : ∀ m, lpNorm (f m) (ENNReal.ofReal r) (volume.restrict U) +
      ∑ k : Fin n, lpNorm (g m k) (ENNReal.ofReal r) (volume.restrict U) ≤ M) :
    ∃ (φ : ℕ → ℕ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono φ ∧ MemLp f₀ (ENNReal.ofReal r) (volume.restrict U) ∧
      Tendsto (fun k ↦ lpNorm (f (φ k) - f₀) (ENNReal.ofReal r) (volume.restrict U))
        atTop (𝓝 0) :=
  rellich_kondrachov_real_aux hn hU_open hU_bdd
    ⟨TauCeti.PDE.euclideanSplitEquiv hn '' U,
      (TauCeti.PDE.euclideanSplitEquiv hn).toHomeomorph.isOpenMap _ hU_open⟩
    rfl hU_lip hr f g M hweak hf hg hbdd

/-- Real-valued sequential Rellich--Kondrachov compactness in `L^r(Ω ∩ ball 0 R)` (`1 ≤ r < ∞`)
for any exterior-type domain `Ω ⊆ ℝⁿ` (`n > 0`) with uniformly Lipschitz boundary and
`Ωᶜ ⊆ ball 0 R` (`R > 0`). -/
theorem rellich_kondrachov_real_inter_ball {n : ℕ} (hn : 0 < n) {r₀ M_lip R r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.HasLipschitzBoundary r₀ M_lip Ω)
    (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hr : 1 ≤ r) (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (g : ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ)
    (hweak : ∀ m k, TauCeti.HasWeakLineDerivOn volume
      ⟨Ω ∩ ball 0 R, (MeasureTheory.hasLipschitzBoundary_iff.mp hΩ).2.2.2.1.inter isOpen_ball⟩
      (f m) (g m k) (EuclideanSpace.single k 1))
    (hf : ∀ m, MemLp (f m) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)))
    (hg : ∀ m k, MemLp (g m k) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)))
    (hbdd : ∀ m, lpNorm (f m) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)) +
      ∑ k : Fin n, lpNorm (g m k) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)) ≤ M) :
    ∃ (φ : ℕ → ℕ) (f₀ : EuclideanSpace ℝ (Fin n) → ℝ),
      StrictMono φ ∧ MemLp f₀ (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)) ∧
      Tendsto (fun k ↦ lpNorm (f (φ k) - f₀) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)))
        atTop (𝓝 0) := by
  obtain ⟨_, hLip⟩ := isLipschitzDomainWith_image_inter_ball hn hΩ hR hcompl
  have hbdd_U : Bornology.IsBounded (Ω ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isBounded_ball.subset inter_subset_right
  exact rellich_kondrachov_real_of_isLipschitzDomainWith_image hn
    (hΩ.isOpen.inter isOpen_ball) hbdd_U hLip hr f g M hweak hf hg hbdd

private lemma norm_euclideanSpace_le_sum_re_im {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℂ ι) :
    ‖v‖ ≤ ∑ i : ι, (|(v i).re| + |(v i).im|) := by
  have h1 : ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
    have hsq : ‖v‖ ^ 2 ≤ (∑ i : ι, ‖v i‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    nlinarith [norm_nonneg v,
      Finset.sum_nonneg (s := Finset.univ) fun (i : ι) _ ↦ norm_nonneg (v i)]
  exact h1.trans (Finset.sum_le_sum fun i _ ↦ Complex.norm_le_abs_re_add_abs_im (v i))

private lemma exists_subseq_forall_fin {m : ℕ} (P : Fin m → (ℕ → ℕ) → Prop)
    (hmono : ∀ (i : Fin m) (φ ψ : ℕ → ℕ), StrictMono ψ → P i φ → P i (φ ∘ ψ))
    (hex : ∀ (i : Fin m) (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ, StrictMono ψ ∧ P i (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i : Fin m, P i φ := by
  induction m with
  | zero => exact ⟨id, strictMono_id, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨φ₁, hφ₁, hP₁⟩ := ih (fun i ↦ P i.castSucc)
      (fun i ↦ hmono i.castSucc) (fun i ↦ hex i.castSucc)
    obtain ⟨ψ, hψ, hPlast⟩ := hex (Fin.last m) φ₁ hφ₁
    refine ⟨φ₁ ∘ ψ, hφ₁.comp hψ, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact hPlast
    · exact hmono j.castSucc φ₁ ψ hψ (hP₁ j)

/-- Complex vector-valued sequential Rellich--Kondrachov compactness in
`L^r(U; EuclideanSpace ℂ ι)` (`1 ≤ r < ∞`) on any bounded open set `U ⊆ ℝⁿ` (`n > 0`) whose
coordinate-split image is a Lipschitz domain. -/
theorem rellich_kondrachov_complex_vec_of_isLipschitzDomainWith_image {n : ℕ} (hn : 0 < n)
    {ι : Type*} [Fintype ι] {U : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ≥0} {r : ℝ}
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hU_lip : (TauCeti.PDE.euclideanSplitEquiv hn '' U).IsLipschitzDomainWith L)
    (hr : 1 ≤ r) (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ ι)
    (G : ℕ → ι → Fin n → EuclideanSpace ℝ (Fin n) → ℂ) (M : ℝ)
    (hweak_re : ∀ m i k, TauCeti.HasWeakLineDerivOn volume ⟨U, hU_open⟩
      (fun x ↦ (F m x i).re) (fun x ↦ (G m i k x).re) (EuclideanSpace.single k 1))
    (hweak_im : ∀ m i k, TauCeti.HasWeakLineDerivOn volume ⟨U, hU_open⟩
      (fun x ↦ (F m x i).im) (fun x ↦ (G m i k x).im) (EuclideanSpace.single k 1))
    (hF : ∀ m, MemLp (F m) (ENNReal.ofReal r) (volume.restrict U))
    (hG : ∀ m i k, MemLp (G m i k) (ENNReal.ofReal r) (volume.restrict U))
    (hbdd : ∀ m, lpNorm (F m) (ENNReal.ofReal r) (volume.restrict U) +
      ∑ i : ι, ∑ k : Fin n, lpNorm (G m i k) (ENNReal.ofReal r) (volume.restrict U) ≤ M) :
    ∃ (φ : ℕ → ℕ) (F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ ι),
      StrictMono φ ∧ MemLp F₀ (ENNReal.ofReal r) (volume.restrict U) ∧
      Tendsto (fun k ↦ lpNorm (F (φ k) - F₀) (ENNReal.ofReal r) (volume.restrict U))
        atTop (𝓝 0) := by
  set p := ENNReal.ofReal r
  set μ := volume.restrict U
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mpr hr
  let eIdx : ι × Bool ≃ Fin (Fintype.card (ι × Bool)) := Fintype.equivFin (ι × Bool)
  let compF : ι × Bool → ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun ⟨i, b⟩ m x ↦
    if b then (F m x i).im else (F m x i).re
  let compG : ι × Bool → ℕ → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun ⟨i, b⟩ m k x ↦
    if b then (G m i k x).im else (G m i k x).re
  have hcomp_weak : ∀ ib m k,
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU_open⟩ (compF ib m) (compG ib m k)
        (EuclideanSpace.single k 1) := fun ⟨i, b⟩ m k ↦ by
    cases b
    · exact hweak_re m i k
    · exact hweak_im m i k
  have hcompF_mem : ∀ ib m, MemLp (compF ib m) p μ := fun ⟨i, b⟩ m ↦ by
    cases b
    · exact Complex.reCLM.comp_memLp' (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean (hF m) i)
    · exact Complex.imCLM.comp_memLp' (PaperLib.MeasureTheory.Lp.memLp_coord_euclidean (hF m) i)
  have hcompG_mem : ∀ ib m k, MemLp (compG ib m k) p μ := fun ⟨i, b⟩ m k ↦ by
    cases b
    · exact Complex.reCLM.comp_memLp' (hG m i k)
    · exact Complex.imCLM.comp_memLp' (hG m i k)
  have hcomp_bdd : ∀ ib m, lpNorm (compF ib m) p μ +
      ∑ k : Fin n, lpNorm (compG ib m k) p μ ≤ M := fun ⟨i, b⟩ m ↦ by
    have h1 : lpNorm (compF (i, b) m) p μ ≤ lpNorm (F m) p μ := by
      refine (PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul zero_le_one
        (hcompF_mem (i, b) m).aestronglyMeasurable (hF m)
        (Eventually.of_forall fun x ↦ ?_)).trans_eq (one_mul _)
      rw [one_mul]
      cases b
      · exact (Complex.abs_re_le_norm _).trans (PiLp.norm_apply_le (F m x) i)
      · exact (Complex.abs_im_le_norm _).trans (PiLp.norm_apply_le (F m x) i)
    have h2 : ∑ k : Fin n, lpNorm (compG (i, b) m k) p μ ≤
        ∑ j : ι, ∑ k : Fin n, lpNorm (G m j k) p μ := by
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans
        (Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg)
          (Finset.mem_univ i))
      refine (PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul zero_le_one
        (hcompG_mem (i, b) m k).aestronglyMeasurable
        (hG m i k) (Eventually.of_forall fun x ↦ ?_)).trans_eq (one_mul _)
      rw [one_mul]
      cases b
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_im_le_norm _
    linarith [hbdd m]
  let P : Fin (Fintype.card (ι × Bool)) → (ℕ → ℕ) → Prop := fun m φ ↦
    ∃ f₀ : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f₀ p μ ∧
      Tendsto (fun k ↦ lpNorm (compF (eIdx.symm m) (φ k) - f₀) p μ) atTop (𝓝 0)
  obtain ⟨φ, hφ, hP⟩ := exists_subseq_forall_fin P
    (fun m φ ψ hψ ⟨f₀, hf₀, ht⟩ ↦ ⟨f₀, hf₀, ht.comp hψ.tendsto_atTop⟩)
    (fun m φ _ ↦ by
      obtain ⟨ψ, f₀, hψ, hf₀, ht⟩ := rellich_kondrachov_real_of_isLipschitzDomainWith_image
        hn hU_open hU_bdd hU_lip hr
        (fun k ↦ compF (eIdx.symm m) (φ k)) (fun k l ↦ compG (eIdx.symm m) (φ k) l) M
        (fun k l ↦ hcomp_weak _ (φ k) l) (fun k ↦ hcompF_mem _ (φ k))
        (fun k l ↦ hcompG_mem _ (φ k) l) (fun k ↦ hcomp_bdd _ (φ k))
      exact ⟨ψ, hψ, f₀, hf₀, ht⟩)
  choose lim hlim_mem hlim_tend using hP
  let F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ ι := fun x ↦ WithLp.toLp 2 fun i : ι ↦
    (lim (eIdx (i, false)) x : ℂ) + Complex.I * (lim (eIdx (i, true)) x : ℂ)
  have hF₀_mem : MemLp F₀ p μ := by
    classical
    have hF₀_eq : F₀ = fun x ↦ ∑ i : ι,
        (((lim (eIdx (i, false)) x : ℂ) + Complex.I * (lim (eIdx (i, true)) x : ℂ)) •
          EuclideanSpace.single i (1 : ℂ)) := by
      ext x i
      simp [F₀, Pi.single_apply]
    rw [hF₀_eq]
    refine PaperLib.MeasureTheory.Lp.memLp_finset_sum Finset.univ fun i _ ↦ ?_
    have hre : MemLp (fun x ↦ (lim (eIdx (i, false)) x : ℂ)) p μ :=
      Complex.ofRealCLM.comp_memLp' (hlim_mem (eIdx (i, false)))
    have him : MemLp (fun x ↦ Complex.I * (lim (eIdx (i, true)) x : ℂ)) p μ :=
      (Complex.ofRealCLM.comp_memLp' (hlim_mem (eIdx (i, true)))).const_mul Complex.I
    exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
      (EuclideanSpace.single i (1 : ℂ))).comp_memLp' (hre.add him)
  refine ⟨φ, F₀, hφ, hF₀_mem, ?_⟩
  have hsum_tend : Tendsto (fun k ↦ ∑ i : ι,
      (lpNorm (compF (i, false) (φ k) - lim (eIdx (i, false))) p μ +
        lpNorm (compF (i, true) (φ k) - lim (eIdx (i, true))) p μ)) atTop (𝓝 0) := by
    classical
    suffices ∀ s : Finset ι, Tendsto (fun k ↦ ∑ i ∈ s,
        (lpNorm (compF (i, false) (φ k) - lim (eIdx (i, false))) p μ +
          lpNorm (compF (i, true) (φ k) - lim (eIdx (i, true))) p μ)) atTop (𝓝 0) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hterm : Tendsto (fun k ↦
          lpNorm (compF (a, false) (φ k) - lim (eIdx (a, false))) p μ +
            lpNorm (compF (a, true) (φ k) - lim (eIdx (a, true))) p μ) atTop (𝓝 0) := by
        have ht0 : Tendsto (fun k ↦
            lpNorm (compF (a, false) (φ k) - lim (eIdx (a, false))) p μ) atTop (𝓝 0) := by
          simpa only [eIdx.symm_apply_apply] using hlim_tend (eIdx (a, false))
        have ht1 : Tendsto (fun k ↦
            lpNorm (compF (a, true) (φ k) - lim (eIdx (a, true))) p μ) atTop (𝓝 0) := by
          simpa only [eIdx.symm_apply_apply] using hlim_tend (eIdx (a, true))
        simpa only [add_zero] using ht0.add ht1
      simpa only [Finset.sum_insert ha, add_zero] using hterm.add ih
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun k ↦ ?_) hsum_tend
  have hpt : ∀ x, ‖(F (φ k) - F₀) x‖ ≤ ∑ i : ι,
      (‖(compF (i, false) (φ k) - lim (eIdx (i, false))) x‖ +
        ‖(compF (i, true) (φ k) - lim (eIdx (i, true))) x‖) := fun x ↦ by
    simpa [F₀, compF, Real.norm_eq_abs] using
      norm_euclideanSpace_le_sum_re_im ((F (φ k) - F₀) x)
  have hsum_mem : MemLp (fun x ↦ ∑ i : ι,
      (‖(compF (i, false) (φ k) - lim (eIdx (i, false))) x‖ +
        ‖(compF (i, true) (φ k) - lim (eIdx (i, true))) x‖)) p μ :=
    PaperLib.MeasureTheory.Lp.memLp_finset_sum Finset.univ fun i _ ↦
      ((hcompF_mem (i, false) (φ k)).sub (hlim_mem _)).norm.add
        ((hcompF_mem (i, true) (φ k)).sub (hlim_mem _)).norm
  have hstep1 : lpNorm (F (φ k) - F₀) p μ ≤
      lpNorm (fun x ↦ ∑ i : ι,
        (‖(compF (i, false) (φ k) - lim (eIdx (i, false))) x‖ +
          ‖(compF (i, true) (φ k) - lim (eIdx (i, true))) x‖)) p μ := by
    refine (PaperLib.MeasureTheory.Lp.lpNorm_mono_ae_mul zero_le_one
      ((hF (φ k)).sub hF₀_mem).aestronglyMeasurable hsum_mem
      (Eventually.of_forall fun x ↦ ?_)).trans_eq (one_mul _)
    rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact hpt x
  refine hstep1.trans ((PaperLib.MeasureTheory.Lp.lpNorm_finset_sum_le hp1 Finset.univ fun i _ ↦
    ((hcompF_mem (i, false) (φ k)).sub (hlim_mem _)).norm.add
      ((hcompF_mem (i, true) (φ k)).sub (hlim_mem _)).norm).trans ?_)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (PaperLib.MeasureTheory.Lp.lpNorm_add_le_of_memLp hp1
    ((hcompF_mem (i, false) (φ k)).sub (hlim_mem _)).norm
    ((hcompF_mem (i, true) (φ k)).sub (hlim_mem _)).norm).trans_eq ?_
  rw [lpNorm_norm ((hcompF_mem (i, false) (φ k)).sub (hlim_mem _)).aestronglyMeasurable,
    lpNorm_norm ((hcompF_mem (i, true) (φ k)).sub (hlim_mem _)).aestronglyMeasurable]

/-- Complex vector-valued sequential Rellich--Kondrachov compactness in
`L^r(Ω ∩ ball 0 R; EuclideanSpace ℂ ι)` (`1 ≤ r < ∞`) for any exterior-type domain `Ω ⊆ ℝⁿ`
(`n > 0`) with uniformly Lipschitz boundary and `Ωᶜ ⊆ ball 0 R` (`R > 0`). -/
theorem rellich_kondrachov_complex_vec_inter_ball {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    {r₀ M_lip R r : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.HasLipschitzBoundary r₀ M_lip Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hr : 1 ≤ r) (F : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ ι)
    (G : ℕ → ι → Fin n → EuclideanSpace ℝ (Fin n) → ℂ) (M : ℝ)
    (hweak_re : ∀ m i k, TauCeti.HasWeakLineDerivOn volume
      ⟨Ω ∩ ball 0 R, (MeasureTheory.hasLipschitzBoundary_iff.mp hΩ).2.2.2.1.inter isOpen_ball⟩
      (fun x ↦ (F m x i).re) (fun x ↦ (G m i k x).re) (EuclideanSpace.single k 1))
    (hweak_im : ∀ m i k, TauCeti.HasWeakLineDerivOn volume
      ⟨Ω ∩ ball 0 R, (MeasureTheory.hasLipschitzBoundary_iff.mp hΩ).2.2.2.1.inter isOpen_ball⟩
      (fun x ↦ (F m x i).im) (fun x ↦ (G m i k x).im) (EuclideanSpace.single k 1))
    (hF : ∀ m, MemLp (F m) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)))
    (hG : ∀ m i k, MemLp (G m i k) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)))
    (hbdd : ∀ m, lpNorm (F m) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)) +
      ∑ i : ι, ∑ k : Fin n,
        lpNorm (G m i k) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)) ≤ M) :
    ∃ (φ : ℕ → ℕ) (F₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ ι),
      StrictMono φ ∧ MemLp F₀ (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)) ∧
      Tendsto (fun k ↦ lpNorm (F (φ k) - F₀) (ENNReal.ofReal r) (volume.restrict (Ω ∩ ball 0 R)))
        atTop (𝓝 0) := by
  obtain ⟨_, hLip⟩ := isLipschitzDomainWith_image_inter_ball hn hΩ hR hcompl
  have hbdd_U : Bornology.IsBounded (Ω ∩ ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isBounded_ball.subset inter_subset_right
  exact rellich_kondrachov_complex_vec_of_isLipschitzDomainWith_image hn
    (hΩ.isOpen.inter isOpen_ball) hbdd_U hLip hr F G M hweak_re hweak_im hF hG hbdd

end PaperLib.Analysis.Sobolev

end
