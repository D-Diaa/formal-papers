/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.PL.Map

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Topology.PL.Algebra
import PaperLib.Topology.PL.Gluing
import PaperLib.Topology.PL.Homeomorph
import PaperLib.Topology.PL.Lattice
import PaperLib.Topology.PL.Lipschitz

/-!
# Piecewise-Linear Ambient Isotopies and Small-Step Factorizations

This module defines compactly supported jointly piecewise-linear ambient isotopies
(`PaperLib.KnotTheory.PLAmbientIsotopy`), slicewise piecewise-linear ambient isotopies continuous
in the incremental Lipschitz topology (`PaperLib.KnotTheory.SlicePLAmbientIsotopy`), and
small-step piecewise-linear homeomorphisms (`PaperLib.KnotTheory.SmallStepPLHomeo`) on real normed
spaces `V`. It establishes global Lipschitz regularity of compactly supported piecewise-linear
maps, groupoid closure and automatic inverse PL regularity, and uniform-mesh factorization of
slicewise PL ambient isotopies into finite chains of small-step PL homeomorphisms.

## References

* G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Stud. Math. 5 (2003), Chapter 1.
* R. H. Crowell and R. H. Fox, *Introduction to Knot Theory*, Springer GTM 57 (1977), Chapter I.
* J. F. P. Hudson, *Piecewise Linear Topology*, W. A. Benjamin (1969), Chapter 6.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972).
-/

public section

open Set Function Filter Topology Metric Module TauCeti PiecewiseLinear
open scoped NNReal unitInterval

namespace PaperLib.KnotTheory

/-! ### 1. Global Lipschitz Regularity and Surrounding Polyhedral Cubes -/

section PLSupportLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma exists_closedBall_subset_of_isCompact {K : Set E} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ K ⊆ closedBall (0 : E) R := by
  rcases hK.isBounded.subset_closedBall (0 : E) with ⟨R, hR⟩
  exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left R 1))⟩

private lemma exists_cube_superset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K : Set V} (hK : IsCompact K) :
    ∃ (d : ℕ) (b : Basis (Fin d) ℝ V) (R : ℝ), 0 < R ∧
      K ⊆ {x : V | ∀ i : Fin d, |b.repr x i| ≤ R} := by
  let d := Module.finrank ℝ V
  let b : Basis (Fin d) ℝ V := Module.finBasis ℝ V
  have hcont : Continuous (fun x : V ↦ ‖b.equivFun x‖) := b.equivFunL.continuous.norm
  have hK' : IsCompact ((fun x : V ↦ ‖b.equivFun x‖) '' K) := hK.image hcont
  rcases hK'.isBounded.subset_closedBall (0 : ℝ) with ⟨R, hR⟩
  refine ⟨d, b, max R 1, by positivity, fun x hx i ↦ ?_⟩
  have hx' : ‖b.equivFun x‖ ≤ R := by
    have := hR (mem_image_of_mem _ hx)
    simpa [Real.norm_eq_abs] using this
  have hcoord : |b.repr x i| ≤ ‖b.equivFun x‖ := norm_le_pi_norm (b.equivFun x) i
  exact hcoord.trans (hx'.trans (le_max_left R 1))

private lemma isCompact_cube {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d : ℕ} (b : Basis (Fin d) ℝ V) (R : ℝ) :
    IsCompact {x : V | ∀ i : Fin d, |b.repr x i| ≤ R} := by
  have heq : {x : V | ∀ i : Fin d, |b.repr x i| ≤ R} =
      b.equivFun ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Icc (-R) R) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, mem_Icc, abs_le, mem_ofPred_eq, Basis.equivFun_apply]
  rw [heq]
  have hpi : IsCompact (Set.univ.pi fun _ : Fin d ↦ Icc (-R) R) :=
    isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := -R) (b := R)
  exact b.equivFunL.toHomeomorph.isCompact_preimage.mpr hpi

private lemma isConvexPolyhedron_cube {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} (b : Basis (Fin d) ℝ V) (R : ℝ) :
    IsConvexPolyhedron {x : V | ∀ i : Fin d, |b.repr x i| ≤ R} := by
  have hset : {x : V | ∀ i : Fin d, |b.repr x i| ≤ R} =
      ⋂ i : Fin d, ({x : V | b.coord i x - R ≤ 0} ∩ {x : V | -b.coord i x - R ≤ 0}) := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_inter_iff, abs_le, sub_nonpos, Basis.coord_apply]
    exact ⟨fun h i ↦ ⟨(h i).2, by linarith [(h i).1]⟩,
      fun h i ↦ ⟨by linarith [(h i).2], (h i).1⟩⟩
  rw [hset]
  classical
  have hfin : ∀ s : Finset (Fin d),
      IsConvexPolyhedron (⋂ i ∈ s, ({x : V | b.coord i x - R ≤ 0} ∩
        {x : V | -b.coord i x - R ≤ 0})) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
      have h0 : (Set.univ : Set V) =
          {x : V | (ContinuousAffineMap.const ℝ V (0 : ℝ)) x ≤ 0} := by
        ext x; simp
      rw [h0]
      exact isConvexPolyhedron_setOf_le _
    | insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      let fLin : V →L[ℝ] ℝ := (b.coord a).toContinuousLinearMap
      let g₁ : V →ᴬ[ℝ] ℝ := fLin.toContinuousAffineMap + ContinuousAffineMap.const ℝ V (-R)
      let g₂ : V →ᴬ[ℝ] ℝ := (-fLin).toContinuousAffineMap + ContinuousAffineMap.const ℝ V (-R)
      have h1 : {x : V | b.coord a x - R ≤ 0} = {x : V | g₁ x ≤ 0} := by
        ext x; simp [g₁, fLin, sub_eq_add_neg]
      have h2 : {x : V | -b.coord a x - R ≤ 0} = {x : V | g₂ x ≤ 0} := by
        ext x; simp [g₂, fLin, sub_eq_add_neg]
      rw [h1, h2]
      exact ((isConvexPolyhedron_setOf_le g₁).inter (isConvexPolyhedron_setOf_le g₂)).inter ih
  convert hfin Finset.univ using 1
  simp

private lemma isConvexPolyhedron_prod_Icc_cube {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {d : ℕ} (b : Basis (Fin d) ℝ V) (R : ℝ) :
    IsConvexPolyhedron (Icc (0 : ℝ) 1 ×ˢ {x : V | ∀ i : Fin d, |b.repr x i| ≤ R}) := by
  have hIcc : IsConvexPolyhedron (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) := by
    let g₁ : ℝ × V →ᴬ[ℝ] ℝ := (-(ContinuousLinearMap.fst ℝ ℝ V)).toContinuousAffineMap
    let g₂ : ℝ × V →ᴬ[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ V).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (ℝ × V) (-1)
    have hset : Icc (0 : ℝ) 1 ×ˢ (univ : Set V) =
        {p : ℝ × V | g₁ p ≤ 0} ∩ {p : ℝ × V | g₂ p ≤ 0} := by
      ext ⟨t, x⟩
      simp only [mem_prod, mem_Icc, mem_univ, and_true, mem_inter_iff, mem_ofPred_eq, g₁, g₂,
        ContinuousAffineMap.add_apply, ContinuousLinearMap.coe_toContinuousAffineMap,
        neg_apply, ContinuousLinearMap.coe_fst', ContinuousAffineMap.coe_const,
        Function.const_apply]
      constructor
      · rintro ⟨ht0, ht1⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨ht0, ht1⟩; exact ⟨by linarith, by linarith⟩
    rw [hset]
    exact (isConvexPolyhedron_setOf_le g₁).inter (isConvexPolyhedron_setOf_le g₂)
  have hcube : IsConvexPolyhedron
      ((univ : Set ℝ) ×ˢ {x : V | ∀ i : Fin d, |b.repr x i| ≤ R}) := by
    let π : (ℝ × V) →L[ℝ] V := ContinuousLinearMap.snd ℝ ℝ V
    have hset : ((univ : Set ℝ) ×ˢ {x : V | ∀ i : Fin d, |b.repr x i| ≤ R}) =
        ⋂ i : Fin d, ({p : ℝ × V | b.coord i (π p) - R ≤ 0} ∩
          {p : ℝ × V | -b.coord i (π p) - R ≤ 0}) := by
      ext ⟨t, x⟩
      simp only [mem_prod, mem_univ, true_and, mem_ofPred_eq, mem_iInter, mem_inter_iff, abs_le,
        sub_nonpos, Basis.coord_apply, π, ContinuousLinearMap.coe_snd']
      exact ⟨fun h i ↦ ⟨(h i).2, by linarith [(h i).1]⟩,
        fun h i ↦ ⟨by linarith [(h i).2], (h i).1⟩⟩
    rw [hset]
    classical
    have hfin : ∀ s : Finset (Fin d),
        IsConvexPolyhedron (⋂ i ∈ s, ({p : ℝ × V | b.coord i (π p) - R ≤ 0} ∩
          {p : ℝ × V | -b.coord i (π p) - R ≤ 0})) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
        have h0 : (Set.univ : Set (ℝ × V)) =
            {p : ℝ × V | (ContinuousAffineMap.const ℝ (ℝ × V) (0 : ℝ)) p ≤ 0} := by
          ext p; simp
        rw [h0]
        exact isConvexPolyhedron_setOf_le _
      | insert a s _ ih =>
        rw [Finset.set_biInter_insert]
        let fLin : (ℝ × V) →L[ℝ] ℝ := (b.coord a).toContinuousLinearMap ∘L π
        let g₁ : (ℝ × V) →ᴬ[ℝ] ℝ :=
          fLin.toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × V) (-R)
        let g₂ : (ℝ × V) →ᴬ[ℝ] ℝ :=
          (-fLin).toContinuousAffineMap + ContinuousAffineMap.const ℝ (ℝ × V) (-R)
        have h1 : {p : ℝ × V | b.coord a (π p) - R ≤ 0} = {p : ℝ × V | g₁ p ≤ 0} := by
          ext p; simp [g₁, fLin, sub_eq_add_neg]
        have h2 : {p : ℝ × V | -b.coord a (π p) - R ≤ 0} = {p : ℝ × V | g₂ p ≤ 0} := by
          ext p; simp [g₂, fLin, sub_eq_add_neg]
        rw [h1, h2]
        exact ((isConvexPolyhedron_setOf_le g₁).inter (isConvexPolyhedron_setOf_le g₂)).inter ih
    convert hfin Finset.univ using 1
    simp
  have hinter : Icc (0 : ℝ) 1 ×ˢ {x : V | ∀ i : Fin d, |b.repr x i| ≤ R} =
      (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) ∩
        ((univ : Set ℝ) ×ˢ {x : V | ∀ i : Fin d, |b.repr x i| ≤ R}) := by
    ext ⟨t, x⟩; simp
  rw [hinter]
  exact hIcc.inter hcube

/-- Any compactly supported self-homeomorphism `e : V ≃ₜ V` that is piecewise linear on `Set.univ`
on a finite-dimensional real normed space has a globally piecewise-linear inverse `e.symm`. -/
theorem isPLOn_homeomorph_symm_of_hasCompactSupport {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (e : V ≃ₜ V) (he : IsPLOn e univ)
    {K : Set V} (hK : IsCompact K) (hout : ∀ x ∉ K, e x = x) :
    IsPLOn e.symm univ := by
  rcases exists_cube_superset hK with ⟨d, b, R, _, hKC⟩
  let C : Set V := {x : V | ∀ i : Fin d, |b.repr x i| ≤ R + 1}
  have hKC' : K ⊆ C := fun x hx i ↦ (hKC hx i).trans (by linarith)
  have hKint : K ⊆ interior C := by
    let U : Set V := {x : V | ∀ i : Fin d, |b.repr x i| < R + 1}
    have hUopen : IsOpen U := by
      have hUe : U = ⋂ i : Fin d, (fun x : V ↦ |b.repr x i|) ⁻¹' Iio (R + 1) := by
        ext x; simp [U]
      rw [hUe]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage
        (continuous_abs.comp ((continuous_apply i).comp b.equivFunL.continuous))
    have hUC : U ⊆ C := fun x hx i ↦ le_of_lt (hx i)
    exact fun x hx ↦ hUopen.subset_interior_iff.mpr hUC fun i ↦
      lt_of_le_of_lt (hKC hx i) (by linarith)
  have hC_poly : IsConvexPolyhedron C := isConvexPolyhedron_cube b (R + 1)
  have hC_cpt : IsCompact C := isCompact_cube b (R + 1)
  have hmaps : MapsTo e C C := by
    intro x hx
    by_contra hnot
    have hnotK : e x ∉ K := fun hm ↦ hnot (hKC' hm)
    have heq : e x = x := e.injective (by simpa using hout (e x) hnotK)
    rw [heq] at hnot
    exact hnot hx
  have hmapsInv : MapsTo e.symm C C := by
    intro y hy
    by_contra hnot
    have hnotK : e.symm y ∉ K := fun hm ↦ hnot (hKC' hm)
    have hfix : e (e.symm y) = e.symm y := hout _ hnotK
    have heq : e.symm y = y := hfix.symm.trans (e.apply_symm_apply y)
    rw [heq] at hnot
    exact hnot hy
  have hleft : LeftInvOn e.symm e C := fun x _ ↦ e.symm_apply_apply x
  have him : e '' C = C := by
    apply Subset.antisymm hmaps.image_subset
    intro y hy
    exact ⟨e.symm y, hmapsInv hy, e.apply_symm_apply y⟩
  let eqv := PLEquivOn.ofIsCompactIsConvexPolyhedron hC_poly hC_cpt (he.mono (subset_univ C))
    him hmapsInv hleft
  have hPL_C : IsPLOn e.symm C := by
    refine eqv.isPLOn_invFun.congr fun y _ ↦ ?_
    rw [eqv.invFun_eq_symm]
    exact (PLEquivOn.ofIsCompactIsConvexPolyhedron_symm_apply hC_poly hC_cpt
      (he.mono (subset_univ C)) him hmapsInv hleft y).symm
  refine (isPLOn_iff_of_isOpen_cover (U := ![interior C, Kᶜ]) ?_ ?_).mpr fun i ↦ ?_
  · intro i; fin_cases i
    · exact isOpen_interior
    · exact hK.isClosed.isOpen_compl
  · intro y _
    by_cases hy : y ∈ K
    · exact mem_iUnion.mpr ⟨0, hKint hy⟩
    · exact mem_iUnion.mpr ⟨1, hy⟩
  · fin_cases i
    · exact hPL_C.mono (inter_subset_right.trans interior_subset)
    · have heq : EqOn e.symm id (univ ∩ Kᶜ) := fun y hy ↦
        e.symm_apply_eq.mpr (hout y hy.2).symm
      exact (isPLOn_id _).congr heq

/-- Any map `f : E → F` on a finite-dimensional real normed space that is piecewise linear on
`Set.univ` and constant outside a compact set is globally Lipschitz on `E`. -/
theorem isPLOn_lipschitzWith_of_const_outside_compact {f : E → F} {c : F}
    (hf : IsPLOn f univ) {K : Set E} (hK : IsCompact K)
    (hout : ∀ x ∉ K, f x = c) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  rcases exists_closedBall_subset_of_isCompact hK with ⟨R, hRpos, hKR⟩
  have hB : IsCompact (closedBall (0 : E) (R + 1)) := isCompact_closedBall 0 (R + 1)
  have hconv : Convex ℝ (closedBall (0 : E) (R + 1)) := convex_closedBall 0 (R + 1)
  rcases (hf.mono (subset_univ _)).exists_lipschitzOnWith_of_isCompact_of_finiteDimensional hB hconv
    with ⟨L₁, hL₁⟩
  have hcont : Continuous f := continuousOn_univ.mp hf.continuousOn
  have hIm : IsCompact ((fun x ↦ dist (f x) c) '' closedBall (0 : E) R) :=
    (isCompact_closedBall 0 R).image (hcont.dist continuous_const)
  rcases hIm.bddAbove with ⟨M₀, hM₀⟩
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  refine ⟨max L₁ M, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [NNReal.coe_max]
  have hM : (M : ℝ) = max M₀ 0 := rfl
  rw [hM]
  by_cases hx : x ∈ closedBall (0 : E) (R + 1) <;> by_cases hy : y ∈ closedBall (0 : E) (R + 1)
  · have hxy := hL₁.dist_le_mul x hx y hy
    exact hxy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · have hyK : y ∉ K := fun hyK ↦ hy (closedBall_subset_closedBall (by linarith) (hKR hyK))
    have hfy : f y = c := hout y hyK
    by_cases hxK : x ∈ K
    · have hxR : x ∈ closedBall (0 : E) R := hKR hxK
      have hdist : 1 ≤ dist x y := by
        have h1 : R + 1 < dist 0 y := by
          simpa [mem_closedBall, dist_zero_right, not_le, dist_comm] using hy
        have h2 : dist 0 x ≤ R := by simpa [mem_closedBall, dist_zero_right, dist_comm] using hxR
        linarith [dist_triangle 0 x y]
      have hfx : dist (f x) c ≤ M₀ := hM₀ (mem_image_of_mem _ hxR)
      calc dist (f x) (f y) = dist (f x) c := by rw [hfy]
        _ ≤ max M₀ 0 := hfx.trans (le_max_left _ _)
        _ ≤ max M₀ 0 * dist x y := le_mul_of_one_le_right (le_max_right _ _) hdist
        _ ≤ max (L₁ : ℝ) (max M₀ 0) * dist x y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · rw [hout x hxK, hfy, dist_self]
      positivity
  · have hxK : x ∉ K := fun hxK ↦ hx (closedBall_subset_closedBall (by linarith) (hKR hxK))
    have hfx : f x = c := hout x hxK
    by_cases hyK : y ∈ K
    · have hyR : y ∈ closedBall (0 : E) R := hKR hyK
      have hdist : 1 ≤ dist x y := by
        have h1 : R + 1 < dist 0 x := by
          simpa [mem_closedBall, dist_zero_right, not_le, dist_comm] using hx
        have h2 : dist 0 y ≤ R := by simpa [mem_closedBall, dist_zero_right, dist_comm] using hyR
        linarith [dist_triangle 0 y x, dist_comm x y]
      have hfy : dist (f y) c ≤ M₀ := hM₀ (mem_image_of_mem _ hyR)
      calc dist (f x) (f y) = dist (f y) c := by rw [hfx, dist_comm]
        _ ≤ max M₀ 0 := hfy.trans (le_max_left _ _)
        _ ≤ max M₀ 0 * dist x y := le_mul_of_one_le_right (le_max_right _ _) hdist
        _ ≤ max (L₁ : ℝ) (max M₀ 0) * dist x y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · rw [hfx, hout y hyK, dist_self]
      positivity
  · have hxK : x ∉ K := fun hxK ↦ hx (closedBall_subset_closedBall (by linarith) (hKR hxK))
    have hyK : y ∉ K := fun hyK ↦ hy (closedBall_subset_closedBall (by linarith) (hKR hyK))
    rw [hout x hxK, hout y hyK, dist_self]
    positivity

/-- Any map `f : E → E` on a finite-dimensional real normed space that is piecewise linear on
`Set.univ` and equals `id` outside a compact set is globally Lipschitz on `E`. -/
theorem isPLOn_lipschitzWith_of_hasCompactSupport {f : E → E} (hf : IsPLOn f univ)
    {K : Set E} (hK : IsCompact K) (hout : ∀ x ∉ K, f x = x) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  have hsub : IsPLOn (fun x ↦ f x - x) univ := hf.sub (isPLOn_id univ)
  have hout' : ∀ x ∉ K, f x - x = 0 := fun x hx ↦ by simp [hout x hx]
  rcases isPLOn_lipschitzWith_of_const_outside_compact hsub hK hout' with ⟨L, hL⟩
  refine ⟨L + 1, fun x y ↦ ?_⟩
  have h1 := hL.add (LipschitzWith.id (α := E)) x y
  simpa using h1

end PLSupportLipschitz

/-! ### 2. Compactly Supported Jointly Piecewise-Linear Ambient Isotopies -/

section JointPLIsotopy

/-- A compactly supported **jointly piecewise-linear ambient isotopy** on a real normed
space `V`. -/
@[ext]
structure PLAmbientIsotopy (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The underlying continuous ambient isotopy of `V`. -/
  toAmbientIsotopy : TauCeti.AmbientIsotopy V
  /-- Joint piecewise linearity in `(t, x)` on `[0, 1] × V`. -/
  isPLOn_toFun : IsPLOn
    (fun p : ℝ × V ↦ toAmbientIsotopy.toContinuousMap (Set.projIcc 0 1 zero_le_one p.1, p.2))
    (Icc (0 : ℝ) 1 ×ˢ univ)
  /-- Existence of a compact set outside which every time slice acts as the identity. -/
  hasCompactSupport : ∃ K : Set V, IsCompact K ∧
    ∀ (t : I) (x : V), x ∉ K → toAmbientIsotopy.toContinuousMap (t, x) = x

namespace PLAmbientIsotopy

/-- The identity `PLAmbientIsotopy` on `V`. -/
def refl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : PLAmbientIsotopy V where
  toAmbientIsotopy := TauCeti.AmbientIsotopy.refl V
  isPLOn_toFun := by
    have hsnd : IsPLOn (fun p : ℝ × V ↦ p.2) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ ℝ V).toContinuousAffineMap _).isPLOn
    exact hsnd.congr fun p _ ↦ by
      simp [TauCeti.AmbientIsotopy.refl_apply]
  hasCompactSupport :=
    ⟨∅, isCompact_empty, fun t x _ ↦ TauCeti.AmbientIsotopy.refl_apply (t, x)⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coercion to `I × V → V`. -/
instance instCoeFun : CoeFun (PLAmbientIsotopy V) (fun _ ↦ I × V → V) :=
  ⟨fun Φ p ↦ Φ.toAmbientIsotopy.toContinuousMap p⟩

/-- Evaluation formula for `PLAmbientIsotopy` coercion. -/
@[simp, grind =]
theorem coe_apply (Φ : PLAmbientIsotopy V) (p : I × V) :
    Φ p = Φ.toAmbientIsotopy.toContinuousMap p :=
  (rfl)

/-- Every `PLAmbientIsotopy` acts as the identity at `t = 0`. -/
@[grind =]
theorem map_zero (Φ : PLAmbientIsotopy V) (x : V) : Φ (0, x) = x :=
  Φ.toAmbientIsotopy.map_zero_left x

/-- The final homeomorphism `Φ(1, ·)` of a `PLAmbientIsotopy`. -/
noncomputable def finalHomeomorph (Φ : PLAmbientIsotopy V) : V ≃ₜ V :=
  Φ.toAmbientIsotopy.finalHomeomorph

/-- Definitional unfolding of `PLAmbientIsotopy.finalHomeomorph`. -/
theorem finalHomeomorph_def (Φ : PLAmbientIsotopy V) :
    Φ.finalHomeomorph = Φ.toAmbientIsotopy.finalHomeomorph :=
  (rfl)

/-- Evaluation of `Φ.finalHomeomorph` at `x`. -/
@[simp, grind =]
theorem finalHomeomorph_apply (Φ : PLAmbientIsotopy V) (x : V) :
    Φ.finalHomeomorph x = Φ (1, x) := by
  rw [finalHomeomorph, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
    TauCeti.AmbientIsotopy.final_apply, coe_apply]

/-- Every time-slice `x ↦ Φ (t, x)` of a `PLAmbientIsotopy` is globally piecewise linear on `V`. -/
theorem isPLOn_slice (Φ : PLAmbientIsotopy V) (t : I) :
    IsPLOn (fun x : V ↦ Φ (t, x)) univ := by
  have ht : IsPLOn (fun x : V ↦ ((t : ℝ), x)) univ :=
    (isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousAffineMap.const ℝ V (t : ℝ)).prod
        (ContinuousLinearMap.id ℝ V).toContinuousAffineMap) univ).isPLOn
  have hsub : (univ : Set V) ⊆ (fun x : V ↦ ((t : ℝ), x)) ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) := by
    intro x _; exact ⟨t.2, trivial⟩
  refine (Φ.isPLOn_toFun.comp ht hsub).congr fun x _ ↦ ?_
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (t : ℝ) = t :=
    Set.projIcc_of_mem zero_le_one t.2
  simp [hproj]

/-- The time-slice `t = 1` map `x ↦ Φ (1, x)` is globally piecewise linear on `V`. -/
theorem isPLOn_final (Φ : PLAmbientIsotopy V) :
    IsPLOn (fun x : V ↦ Φ (1, x)) univ :=
  Φ.isPLOn_slice 1

/-- Evaluation of `PLAmbientIsotopy.refl`. -/
@[simp, grind =]
theorem refl_apply (p : I × V) : refl V p = p.2 :=
  TauCeti.AmbientIsotopy.refl_apply p

/-- Final homeomorphism of `PLAmbientIsotopy.refl` is the identity. -/
@[grind =]
theorem refl_final_apply (x : V) : (refl V).toAmbientIsotopy.final x = x := by
  rw [TauCeti.AmbientIsotopy.final_apply]
  exact TauCeti.AmbientIsotopy.refl_apply (1, x)

/-- Slicewise composition `Ψ(t, Φ(t, x))` of two `PLAmbientIsotopy`s. -/
def trans (Φ Ψ : PLAmbientIsotopy V) : PLAmbientIsotopy V where
  toAmbientIsotopy := Φ.toAmbientIsotopy.trans Ψ.toAmbientIsotopy
  isPLOn_toFun := by
    have hfst : IsPLOn (fun p : ℝ × V ↦ p.1) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ ℝ V).toContinuousAffineMap _).isPLOn
    have hpair : IsPLOn (fun p : ℝ × V ↦
        (p.1, Φ.toAmbientIsotopy.toContinuousMap (Set.projIcc 0 1 zero_le_one p.1, p.2)))
        (Icc (0 : ℝ) 1 ×ˢ univ) :=
      hfst.prodMk Φ.isPLOn_toFun
    have hsub : (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) ⊆
        (fun p : ℝ × V ↦
          (p.1, Φ.toAmbientIsotopy.toContinuousMap (Set.projIcc 0 1 zero_le_one p.1, p.2))) ⁻¹'
          (Icc (0 : ℝ) 1 ×ˢ univ) := by
      rintro ⟨t, x⟩ ⟨ht, _⟩
      exact ⟨ht, trivial⟩
    exact (Ψ.isPLOn_toFun.comp hpair hsub).congr fun p _ ↦ by
      simp [TauCeti.AmbientIsotopy.trans_apply]
  hasCompactSupport := by
    rcases Φ.hasCompactSupport with ⟨K₁, hK₁, hout₁⟩
    rcases Ψ.hasCompactSupport with ⟨K₂, hK₂, hout₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun t x hx ↦ ?_⟩
    rw [TauCeti.AmbientIsotopy.trans_apply]
    rw [mem_union, not_or] at hx
    rw [hout₁ t x hx.1, hout₂ t x hx.2]

/-- Evaluation of `Φ.trans Ψ`. -/
@[simp, grind =]
theorem trans_apply (Φ Ψ : PLAmbientIsotopy V) (p : I × V) :
    (Φ.trans Ψ) p = Ψ (p.1, Φ p) :=
  TauCeti.AmbientIsotopy.trans_apply Φ.toAmbientIsotopy Ψ.toAmbientIsotopy p

/-- Final homeomorphism of `PLAmbientIsotopy.trans Φ Ψ` equals `Ψ.final ∘ Φ.final`. -/
@[grind =]
theorem trans_final_apply (Φ Ψ : PLAmbientIsotopy V) (x : V) :
    (Φ.trans Ψ).toAmbientIsotopy.final x =
      Ψ.toAmbientIsotopy.final (Φ.toAmbientIsotopy.final x) := by
  rw [TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.final_apply,
    TauCeti.AmbientIsotopy.final_apply]
  exact TauCeti.AmbientIsotopy.trans_apply Φ.toAmbientIsotopy Ψ.toAmbientIsotopy (1, x)

private lemma symm_fixes_outside (Φ : PLAmbientIsotopy V)
    {K : Set V} (hout : ∀ (t : I) (x : V), x ∉ K → Φ (t, x) = x) (t : I) {y : V}
    (hy : y ∉ K) :
    Φ.toAmbientIsotopy.symm.toContinuousMap (t, y) = y := by
  have h1 : Φ.toAmbientIsotopy.totalHomeomorph (t, y) = (t, y) := by
    rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply]
    ext
    · rfl
    · exact hout t y hy
  have h2 : Φ.toAmbientIsotopy.totalHomeomorph.symm (t, y) = (t, y) :=
    Φ.toAmbientIsotopy.totalHomeomorph.symm_apply_eq.mpr h1.symm
  rw [TauCeti.AmbientIsotopy.symm_apply, h2]

private lemma mapsTo_cube_total (Φ : PLAmbientIsotopy V)
    {K : Set V} {C : Set V} (hKC : K ⊆ C)
    (hout : ∀ (t : I) (x : V), x ∉ K → Φ (t, x) = x) :
    MapsTo (fun p : ℝ × V ↦ (p.1, Φ.toAmbientIsotopy.toContinuousMap
        (Set.projIcc 0 1 zero_le_one p.1, p.2)))
      (Icc (0 : ℝ) 1 ×ˢ C) (Icc (0 : ℝ) 1 ×ˢ C) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  refine ⟨ht, ?_⟩
  by_contra hnot
  let t' : I := Set.projIcc 0 1 zero_le_one t
  let y : V := Φ.toAmbientIsotopy.toContinuousMap (t', x)
  have hnotK : y ∉ K := fun hm ↦ hnot (hKC hm)
  have hy_fix : Φ.toAmbientIsotopy.toContinuousMap (t', y) = y := hout t' y hnotK
  have hinj := (Φ.toAmbientIsotopy.homeomorph t').injective
  have heq : y = x := hinj (by
    rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
    exact hy_fix)
  dsimp only at hnot
  change y ∉ C at hnot
  rw [heq] at hnot
  exact hnot hx

/-- Inverse `PLAmbientIsotopy` on a finite-dimensional real normed space `V`. -/
noncomputable def symm [FiniteDimensional ℝ V] (Φ : PLAmbientIsotopy V) : PLAmbientIsotopy V where
  toAmbientIsotopy := Φ.toAmbientIsotopy.symm
  isPLOn_toFun := by
    rcases Φ.hasCompactSupport with ⟨K, hK, hout⟩
    rcases exists_cube_superset hK with ⟨d, b, R, _, hKC⟩
    let C : Set V := {x : V | ∀ i : Fin d, |b.repr x i| ≤ R + 1}
    let P : Set (ℝ × V) := Icc (0 : ℝ) 1 ×ˢ C
    have hKC' : K ⊆ C := fun x hx i ↦ (hKC hx i).trans (by linarith)
    have hKint : K ⊆ interior C := by
      let U : Set V := {x : V | ∀ i : Fin d, |b.repr x i| < R + 1}
      have hUopen : IsOpen U := by
        have hUe : U = ⋂ i : Fin d, (fun x : V ↦ |b.repr x i|) ⁻¹' Iio (R + 1) := by
          ext x; simp [U]
        rw [hUe]
        exact isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage
          (continuous_abs.comp ((continuous_apply i).comp b.equivFunL.continuous))
      have hUC : U ⊆ C := fun x hx i ↦ le_of_lt (hx i)
      exact fun x hx ↦ hUopen.subset_interior_iff.mpr hUC fun i ↦
        lt_of_le_of_lt (hKC hx i) (by linarith)
    have hP_poly : IsConvexPolyhedron P := isConvexPolyhedron_prod_Icc_cube b (R + 1)
    have hP_cpt : IsCompact P := isCompact_Icc.prod (isCompact_cube b (R + 1))
    let F : ℝ × V → ℝ × V := fun p ↦
      (p.1, Φ.toAmbientIsotopy.toContinuousMap (Set.projIcc 0 1 zero_le_one p.1, p.2))
    let G : ℝ × V → ℝ × V := fun p ↦
      (p.1, Φ.toAmbientIsotopy.symm.toContinuousMap (Set.projIcc 0 1 zero_le_one p.1, p.2))
    have hF_PL : IsPLOn F P :=
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ ℝ V).toContinuousAffineMap _).isPLOn.prodMk
        (Φ.isPLOn_toFun.mono (prod_mono Subset.rfl (subset_univ C)))
    have hF_maps : MapsTo F P P := mapsTo_cube_total Φ hKC' hout
    have hG_maps : MapsTo G P P := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      refine ⟨ht, ?_⟩
      by_contra hnot
      let t' : I := Set.projIcc 0 1 zero_le_one t
      let x : V := Φ.toAmbientIsotopy.symm.toContinuousMap (t', y)
      have hnotK : x ∉ K := fun hm ↦ hnot (hKC' hm)
      have hx_fix : Φ.toAmbientIsotopy.toContinuousMap (t', x) = x := hout t' x hnotK
      have hxy : Φ.toAmbientIsotopy.toContinuousMap (t', x) = y :=
        Φ.toAmbientIsotopy.apply_symm_apply_slice t' y
      have heq : x = y := hx_fix.symm.trans hxy
      dsimp only [G] at hnot
      change x ∉ C at hnot
      rw [heq] at hnot
      exact hnot hy
    have hleft : LeftInvOn G F P := by
      rintro ⟨t, x⟩ ⟨_, _⟩
      ext
      · rfl
      · exact Φ.toAmbientIsotopy.symm_apply_apply_slice (Set.projIcc 0 1 zero_le_one t) x
    have him : F '' P = P := by
      apply Subset.antisymm hF_maps.image_subset
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      refine ⟨G (t, y), hG_maps ⟨ht, hy⟩, ?_⟩
      ext
      · rfl
      · exact Φ.toAmbientIsotopy.apply_symm_apply_slice (Set.projIcc 0 1 zero_le_one t) y
    let eqv := PLEquivOn.ofIsCompactIsConvexPolyhedron hP_poly hP_cpt hF_PL him hG_maps hleft
    have hG_PL : IsPLOn G P := by
      refine eqv.isPLOn_invFun.congr fun q _ ↦ ?_
      rw [eqv.invFun_eq_symm]
      exact (PLEquivOn.ofIsCompactIsConvexPolyhedron_symm_apply hP_poly hP_cpt hF_PL him
        hG_maps hleft q).symm
    let U₀ : Set (ℝ × V) := univ ×ˢ interior C
    let U₁ : Set (ℝ × V) := univ ×ˢ Kᶜ
    have hcov : Icc (0 : ℝ) 1 ×ˢ (univ : Set V) ⊆ ⋃ i : Fin 2, ![U₀, U₁] i := by
      rintro ⟨t, y⟩ ⟨_, _⟩
      by_cases hyK : y ∈ K
      · exact mem_iUnion.mpr ⟨0, ⟨trivial, hKint hyK⟩⟩
      · exact mem_iUnion.mpr ⟨1, ⟨trivial, hyK⟩⟩
    have hG_PL_full : IsPLOn G (Icc (0 : ℝ) 1 ×ˢ univ) := by
      refine (isPLOn_iff_of_isOpen_cover ?_ hcov).mpr fun i ↦ ?_
      · intro i; fin_cases i
        · exact isOpen_univ.prod isOpen_interior
        · exact isOpen_univ.prod hK.isClosed.isOpen_compl
      · fin_cases i
        · exact hG_PL.mono fun ⟨t, y⟩ ⟨⟨ht, _⟩, ⟨_, hy⟩⟩ ↦ ⟨ht, interior_subset hy⟩
        · have heq : EqOn G id ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ U₁) := by
            rintro ⟨t, y⟩ ⟨⟨_, _⟩, ⟨_, hy⟩⟩
            ext
            · rfl
            · exact symm_fixes_outside Φ hout (Set.projIcc 0 1 zero_le_one t) hy
          exact (isPLOn_id _).congr heq
    have hsnd : IsPLOn (ContinuousLinearMap.snd ℝ ℝ V) (Icc (0 : ℝ) 1 ×ˢ univ) :=
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ ℝ V).toContinuousAffineMap _).isPLOn
    have hsub : (Icc (0 : ℝ) 1 ×ˢ (univ : Set V)) ⊆ G ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) := by
      rintro ⟨t, y⟩ ⟨ht, _⟩; exact ⟨ht, trivial⟩
    exact (hsnd.comp hG_PL_full hsub).congr fun p _ ↦ rfl
  hasCompactSupport := by
    rcases Φ.hasCompactSupport with ⟨K, hK, hout⟩
    exact ⟨K, hK, fun t x hx ↦ symm_fixes_outside Φ hout t hx⟩

/-- Evaluation of `Φ.symm` at `p = (t, y)` agrees with `(Φ.toAmbientIsotopy.homeomorph t).symm y`.
-/
@[grind =]
theorem symm_apply [FiniteDimensional ℝ V] (Φ : PLAmbientIsotopy V) (p : I × V) :
    Φ.symm p = (Φ.toAmbientIsotopy.homeomorph p.1).symm p.2 := by
  apply (Φ.toAmbientIsotopy.homeomorph p.1).injective
  rw [Homeomorph.apply_symm_apply, TauCeti.AmbientIsotopy.homeomorph_apply, coe_apply]
  exact Φ.toAmbientIsotopy.apply_symm_apply_slice p.1 p.2

/-- Evaluation of `Φ.symm` at `t = 1` agrees with `Φ.finalHomeomorph.symm`. -/
@[simp, grind =]
theorem symm_final_apply [FiniteDimensional ℝ V] (Φ : PLAmbientIsotopy V) (x : V) :
    Φ.symm (1, x) = Φ.finalHomeomorph.symm x := by
  rw [coe_apply, finalHomeomorph_def]
  change Φ.toAmbientIsotopy.symm.toContinuousMap (1, x) = Φ.toAmbientIsotopy.finalHomeomorph.symm x
  apply (Φ.toAmbientIsotopy.finalHomeomorph).injective
  rw [Homeomorph.apply_symm_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
    TauCeti.AmbientIsotopy.final_apply]
  exact Φ.toAmbientIsotopy.apply_symm_apply_slice 1 x

/-- Final homeomorphism of `Φ.symm` agrees with `Φ.toAmbientIsotopy.finalHomeomorph.symm`. -/
@[grind =]
theorem symm_toAmbientIsotopy_final [FiniteDimensional ℝ V] (Φ : PLAmbientIsotopy V) (x : V) :
    Φ.symm.toAmbientIsotopy.final x = Φ.toAmbientIsotopy.finalHomeomorph.symm x := by
  rw [TauCeti.AmbientIsotopy.final_apply, ← coe_apply, symm_final_apply, finalHomeomorph_def]

/-- The inverse of `Φ.finalHomeomorph` is globally piecewise linear on `V`. -/
theorem isPLOn_final_symm [FiniteDimensional ℝ V] (Φ : PLAmbientIsotopy V) :
    IsPLOn (Φ.finalHomeomorph.symm) univ :=
  (isPLOn_final Φ.symm).congr fun x _ ↦ (symm_final_apply Φ x).symm

/-- Every inverse time-slice `(Φ.toAmbientIsotopy.homeomorph t).symm` is globally piecewise linear
on `V`. -/
theorem isPLOn_slice_symm [FiniteDimensional ℝ V] (Φ : PLAmbientIsotopy V) (t : I) :
    IsPLOn (Φ.toAmbientIsotopy.homeomorph t).symm univ := by
  refine (Φ.symm.isPLOn_slice t).congr fun y _ ↦ ?_
  apply (Φ.toAmbientIsotopy.homeomorph t).injective
  rw [Homeomorph.apply_symm_apply, TauCeti.AmbientIsotopy.homeomorph_apply, coe_apply]
  exact (Φ.toAmbientIsotopy.apply_symm_apply_slice t y).symm

end PLAmbientIsotopy

end JointPLIsotopy

/-! ### 3. Small-Step PL Homeomorphisms and Slicewise PL Ambient Isotopies -/

section SmallStepAndSlicePL

/-- A compactly supported piecewise-linear map `h : V → V` with `Lip(h - id) < 1`. -/
@[ext]
structure SmallStepPLHomeo (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The underlying map `V → V`. -/
  toFun : V → V
  /-- Global piecewise linearity on `V`. -/
  isPLOn_toFun : IsPLOn toFun univ
  /-- Compact support outside which `toFun` acts as the identity. -/
  hasCompactSupport : ∃ K : Set V, IsCompact K ∧ ∀ x ∉ K, toFun x = x
  /-- Lipschitz bound for `x ↦ toFun x - x`. -/
  lipBound : ℝ≥0
  /-- Strict contraction condition `lipBound < 1`. -/
  lipBound_lt_one : lipBound < 1
  /-- Global Lipschitz bound on `fun x ↦ toFun x - x`. -/
  lipschitzWith_sub : LipschitzWith lipBound (fun x ↦ toFun x - x)

namespace SmallStepPLHomeo

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coercion to `V → V`. -/
instance instCoeFun : CoeFun (SmallStepPLHomeo V) (fun _ ↦ V → V) :=
  ⟨fun h x ↦ h.toFun x⟩

/-- Evaluation formula for `SmallStepPLHomeo` coercion. -/
@[simp, grind =]
theorem coe_apply (h : SmallStepPLHomeo V) (x : V) : (h : V → V) x = h.toFun x :=
  (rfl)

/-- Lower bi-Lipschitz bound `1 - lipBound` for any `SmallStepPLHomeo`. -/
theorem one_sub_lipBound_mul_le (h : SmallStepPLHomeo V) (x y : V) :
    (1 - (h.lipBound : ℝ)) * ‖x - y‖ ≤ ‖h x - h y‖ := by
  have hsub : ‖(h x - x) - (h y - y)‖ ≤ (h.lipBound : ℝ) * ‖x - y‖ :=
    h.lipschitzWith_sub.norm_sub_le x y
  have htri : ‖x - y‖ ≤ ‖h x - h y‖ + ‖(h x - x) - (h y - y)‖ := by
    have heq : x - y = (h x - h y) - ((h x - x) - (h y - y)) := by abel
    calc ‖x - y‖ = ‖(h x - h y) - ((h x - x) - (h y - y))‖ := by rw [heq]
      _ ≤ ‖h x - h y‖ + ‖(h x - x) - (h y - y)‖ := norm_sub_le _ _
  linarith

/-- Every `SmallStepPLHomeo` is globally Lipschitz with constant `1 + lipBound`. -/
theorem lipschitzWith (h : SmallStepPLHomeo V) : LipschitzWith (1 + h.lipBound) h := by
  intro x y
  have h1 := (h.lipschitzWith_sub.add (LipschitzWith.id (α := V))) x y
  simpa [add_comm] using h1

/-- Every `SmallStepPLHomeo` is bijective on complete `V` (via Banach contraction). -/
theorem bijective [CompleteSpace V] (h : SmallStepPLHomeo V) : Function.Bijective h := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hle := h.one_sub_lipBound_mul_le x y
    rw [hxy, sub_self, norm_zero] at hle
    have hpos : (0 : ℝ) < 1 - (h.lipBound : ℝ) := sub_pos.mpr h.lipBound_lt_one
    have hzero : ‖x - y‖ ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _)))
  · let T : V → V := fun x ↦ y - (h x - x)
    have hT : ContractingWith h.lipBound T := by
      refine ⟨h.lipBound_lt_one, fun x₁ x₂ ↦ ?_⟩
      simpa [T, dist_eq_norm, sub_sub_sub_cancel_left] using h.lipschitzWith_sub x₁ x₂
    rcases hT.exists_fixedPoint y (edist_ne_top y (T y)) with ⟨x, hfx, _⟩
    refine ⟨x, ?_⟩
    have h1 : y - (h x - x) = x := hfx
    calc h x = x + (h x - x) := (add_sub_cancel x (h x)).symm
      _ = (y - (h x - x)) + (h x - x) := by rw [h1]
      _ = y := sub_add_cancel y (h x - x)

/-- The homeomorphism `V ≃ₜ V` induced by a `SmallStepPLHomeo` on finite-dimensional `V`. -/
noncomputable def toHomeomorph [FiniteDimensional ℝ V] (h : SmallStepPLHomeo V) : V ≃ₜ V where
  toEquiv := Equiv.ofBijective h h.bijective
  continuous_toFun := h.lipschitzWith.continuous
  continuous_invFun := by
    have hc : (0 : ℝ) < 1 - (h.lipBound : ℝ) := sub_pos.mpr h.lipBound_lt_one
    let invLip : ℝ≥0 := ⟨(1 - (h.lipBound : ℝ))⁻¹, by positivity⟩
    have hlipInv : LipschitzWith invLip (Equiv.ofBijective h h.bijective).symm := by
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hinv : (invLip : ℝ) = (1 - (h.lipBound : ℝ))⁻¹ := rfl
      rw [hinv]
      set x₁ := (Equiv.ofBijective h h.bijective).symm y₁
      set x₂ := (Equiv.ofBijective h h.bijective).symm y₂
      have hy₁ : h x₁ = y₁ := (Equiv.ofBijective h h.bijective).apply_symm_apply y₁
      have hy₂ : h x₂ = y₂ := (Equiv.ofBijective h h.bijective).apply_symm_apply y₂
      have hbd := h.one_sub_lipBound_mul_le x₁ x₂
      rw [hy₁, hy₂] at hbd
      rw [← le_div_iff₀' hc, div_eq_mul_inv, mul_comm] at hbd
      exact hbd
    exact hlipInv.continuous

/-- Evaluation of `h.toHomeomorph`. -/
@[simp, grind =]
theorem toHomeomorph_apply [FiniteDimensional ℝ V] (h : SmallStepPLHomeo V) (x : V) :
    h.toHomeomorph x = h x :=
  (rfl)

/-- The inverse of a `SmallStepPLHomeo` on finite-dimensional `V` is piecewise linear on `V`. -/
theorem isPLOn_symm [FiniteDimensional ℝ V] (h : SmallStepPLHomeo V) :
    IsPLOn (h.toHomeomorph.symm) univ := by
  rcases h.hasCompactSupport with ⟨K, hK, hout⟩
  exact isPLOn_homeomorph_symm_of_hasCompactSupport h.toHomeomorph h.isPLOn_toFun hK hout

end SmallStepPLHomeo

/-- A compactly supported **slicewise piecewise-linear ambient isotopy** on `V`. -/
@[ext]
structure SlicePLAmbientIsotopy (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  /-- The underlying continuous ambient isotopy of `V`. -/
  toAmbientIsotopy : TauCeti.AmbientIsotopy V
  /-- Every time slice `Φ(t, ·)` is globally piecewise linear on `V`. -/
  isPLOn_slice : ∀ t : I, IsPLOn (toAmbientIsotopy.homeomorph t) univ
  /-- Existence of a compact set outside which every time slice fixes `V`. -/
  hasCompactSupport : ∃ K : Set V, IsCompact K ∧
    ∀ (t : I) (x : V), x ∉ K → toAmbientIsotopy.toContinuousMap (t, x) = x
  /-- Incremental-Lipschitz continuity in time. -/
  incrementalLip : ∀ (t₀ : I) (ε : ℝ≥0), 0 < ε → ∃ δ > 0, ∀ t : I, dist t t₀ < δ →
    LipschitzWith ε (fun y ↦
      toAmbientIsotopy.homeomorph t ((toAmbientIsotopy.homeomorph t₀).symm y) - y)

namespace SlicePLAmbientIsotopy

/-- The identity `SlicePLAmbientIsotopy` on `V`. -/
def refl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : SlicePLAmbientIsotopy V where
  toAmbientIsotopy := TauCeti.AmbientIsotopy.refl V
  isPLOn_slice _ := (isPLOn_id univ).congr fun x _ ↦ by
    simp [TauCeti.AmbientIsotopy.homeomorph_refl]
  hasCompactSupport :=
    ⟨∅, isCompact_empty, fun t x _ ↦ TauCeti.AmbientIsotopy.refl_apply (t, x)⟩
  incrementalLip _ _ _ := ⟨1, one_pos, fun _ _ x y ↦ by
    simp [TauCeti.AmbientIsotopy.homeomorph_refl]⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coercion to `I × V → V`. -/
instance instCoeFun : CoeFun (SlicePLAmbientIsotopy V) (fun _ ↦ I × V → V) :=
  ⟨fun Φ p ↦ Φ.toAmbientIsotopy.toContinuousMap p⟩

/-- Evaluation formula for `SlicePLAmbientIsotopy` coercion. -/
@[simp, grind =]
theorem coe_apply (Φ : SlicePLAmbientIsotopy V) (p : I × V) :
    Φ p = Φ.toAmbientIsotopy.toContinuousMap p :=
  (rfl)

/-- Evaluation of `SlicePLAmbientIsotopy.refl`. -/
@[simp, grind =]
theorem refl_apply (p : I × V) : refl V p = p.2 :=
  TauCeti.AmbientIsotopy.refl_apply p

/-- Final homeomorphism of `SlicePLAmbientIsotopy.refl` is the identity. -/
@[grind =]
theorem refl_final_apply (x : V) : (refl V).toAmbientIsotopy.final x = x := by
  rw [TauCeti.AmbientIsotopy.final_apply]
  exact TauCeti.AmbientIsotopy.refl_apply (1, x)

private def revTime (t : I) : I :=
  ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩

private lemma revTime_zero : revTime 0 = 1 := by ext; simp [revTime]

private lemma revTime_one : revTime 1 = 0 := by ext; simp [revTime]

private lemma revTime_revTime (t : I) : revTime (revTime t) = t := by ext; simp [revTime]

private lemma continuous_revTime : Continuous revTime :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

private lemma dist_revTime (s t : I) : dist (revTime s) (revTime t) = dist s t := by
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
  change |(1 - (s : ℝ)) - (1 - (t : ℝ))| = |(s : ℝ) - (t : ℝ)|
  rw [show (1 - (s : ℝ)) - (1 - (t : ℝ)) = -((s : ℝ) - (t : ℝ)) by ring, abs_neg]

private noncomputable def reverseAmbientIsotopy (Φ : TauCeti.AmbientIsotopy V) :
    TauCeti.AmbientIsotopy V where
  toContinuousMap :=
    { toFun := fun p ↦ Φ.toContinuousMap (revTime p.1, Φ.finalHomeomorph.symm p.2)
      continuous_toFun := Φ.toContinuousMap.continuous.comp
        ((continuous_revTime.comp continuous_fst).prodMk
          (Φ.finalHomeomorph.symm.continuous.comp continuous_snd)) }
  isHomeomorph_total' := by
    let fwd : I × V → I × V := fun p ↦
      (p.1, Φ.toContinuousMap (revTime p.1, Φ.finalHomeomorph.symm p.2))
    let bwd : I × V → I × V := fun p ↦
      (p.1, Φ.finalHomeomorph (Φ.symm.toContinuousMap (revTime p.1, p.2)))
    have hcont_fwd : Continuous fwd :=
      continuous_fst.prodMk (Φ.toContinuousMap.continuous.comp
        ((continuous_revTime.comp continuous_fst).prodMk
          (Φ.finalHomeomorph.symm.continuous.comp continuous_snd)))
    have hcont_bwd : Continuous bwd :=
      continuous_fst.prodMk (Φ.finalHomeomorph.continuous.comp
        (Φ.symm.toContinuousMap.continuous.comp
          ((continuous_revTime.comp continuous_fst).prodMk continuous_snd)))
    let H : (I × V) ≃ₜ (I × V) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun ⟨t, y⟩ ↦ by
          ext
          · rfl
          · dsimp [fwd, bwd]
            rw [Φ.symm_apply_apply_slice (revTime t), Homeomorph.apply_symm_apply]
        right_inv := fun ⟨t, x⟩ ↦ by
          ext
          · rfl
          · dsimp [fwd, bwd]
            rw [Homeomorph.symm_apply_apply, Φ.apply_symm_apply_slice (revTime t)]
        continuous_toFun := hcont_fwd
        continuous_invFun := hcont_bwd }
    exact Homeomorph.isHomeomorph H
  map_zero_left' y := by
    simp only [revTime_zero]
    rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    exact Φ.finalHomeomorph.apply_symm_apply y

omit [NormedSpace ℝ V] in
private lemma reverseAmbientIsotopy_homeomorph (Φ : TauCeti.AmbientIsotopy V) (t : I) :
    (reverseAmbientIsotopy Φ).homeomorph t =
      Φ.finalHomeomorph.symm.trans (Φ.homeomorph (revTime t)) := by
  ext y
  rw [TauCeti.AmbientIsotopy.homeomorph_apply, Homeomorph.trans_apply]
  change Φ.toContinuousMap (revTime t, Φ.finalHomeomorph.symm y) =
    Φ.homeomorph (revTime t) (Φ.finalHomeomorph.symm y)
  rw [TauCeti.AmbientIsotopy.homeomorph_apply]

omit [NormedSpace ℝ V] in
private lemma reverseAmbientIsotopy_final (Φ : TauCeti.AmbientIsotopy V) (y : V) :
    (reverseAmbientIsotopy Φ).final y = Φ.finalHomeomorph.symm y := by
  rw [TauCeti.AmbientIsotopy.final_apply]
  change Φ.toContinuousMap (revTime 1, Φ.finalHomeomorph.symm y) = Φ.finalHomeomorph.symm y
  rw [revTime_one, Φ.map_zero_left]

/-- Time-reversal inverse of a `SlicePLAmbientIsotopy` on finite-dimensional `V`:
`t ↦ Φ(1 - t, Φ₁⁻¹(y))`. -/
noncomputable def symm [FiniteDimensional ℝ V] (Φ : SlicePLAmbientIsotopy V) :
    SlicePLAmbientIsotopy V where
  toAmbientIsotopy := reverseAmbientIsotopy Φ.toAmbientIsotopy
  isPLOn_slice t := by
    rcases Φ.hasCompactSupport with ⟨K, hK, hout⟩
    have hPL_inv : IsPLOn Φ.toAmbientIsotopy.finalHomeomorph.symm univ := by
      refine isPLOn_homeomorph_symm_of_hasCompactSupport
        Φ.toAmbientIsotopy.finalHomeomorph ?_ hK fun x hx ↦ ?_
      · exact (Φ.isPLOn_slice 1).congr fun x _ ↦ by
          rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
            TauCeti.AmbientIsotopy.final_apply]
      · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        exact hout 1 x hx
    refine ((Φ.isPLOn_slice (revTime t)).comp hPL_inv (subset_univ _)).congr fun y _ ↦ ?_
    rw [TauCeti.AmbientIsotopy.homeomorph_apply]
    change Φ.toAmbientIsotopy.toContinuousMap
        (revTime t, Φ.toAmbientIsotopy.finalHomeomorph.symm y) =
      Φ.toAmbientIsotopy.homeomorph (revTime t) (Φ.toAmbientIsotopy.finalHomeomorph.symm y)
    rw [TauCeti.AmbientIsotopy.homeomorph_apply]
  hasCompactSupport := by
    rcases Φ.hasCompactSupport with ⟨K, hK, hout⟩
    refine ⟨K, hK, fun t y hy ↦ ?_⟩
    have hfix1 : Φ.toAmbientIsotopy.finalHomeomorph.symm y = y := by
      apply Φ.toAmbientIsotopy.finalHomeomorph.symm_apply_eq.mpr
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      exact (hout 1 y hy).symm
    change Φ.toAmbientIsotopy.toContinuousMap
        (revTime t, Φ.toAmbientIsotopy.finalHomeomorph.symm y) = y
    rw [hfix1]
    exact hout (revTime t) y hy
  incrementalLip t₀ ε hε := by
    rcases Φ.incrementalLip (revTime t₀) ε hε with ⟨δ, hδpos, hδ⟩
    refine ⟨δ, hδpos, fun t ht ↦ LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
    have hdt : dist (revTime t) (revTime t₀) < δ := by rwa [dist_revTime]
    have hhomeo : ∀ s y,
        (reverseAmbientIsotopy Φ.toAmbientIsotopy).homeomorph s y =
          Φ.toAmbientIsotopy.homeomorph (revTime s)
            (Φ.toAmbientIsotopy.finalHomeomorph.symm y) := by
      intro s y
      rw [reverseAmbientIsotopy_homeomorph]
      rfl
    have hsymm0 : ∀ y,
        ((reverseAmbientIsotopy Φ.toAmbientIsotopy).homeomorph t₀).symm y =
          Φ.toAmbientIsotopy.finalHomeomorph
            ((Φ.toAmbientIsotopy.homeomorph (revTime t₀)).symm y) := by
      intro y
      apply ((reverseAmbientIsotopy Φ.toAmbientIsotopy).homeomorph t₀).injective
      rw [Homeomorph.apply_symm_apply, hhomeo, Homeomorph.symm_apply_apply,
        Homeomorph.apply_symm_apply]
    have hcomp : ∀ y,
        (reverseAmbientIsotopy Φ.toAmbientIsotopy).homeomorph t
            (((reverseAmbientIsotopy Φ.toAmbientIsotopy).homeomorph t₀).symm y) - y =
          Φ.toAmbientIsotopy.homeomorph (revTime t)
            ((Φ.toAmbientIsotopy.homeomorph (revTime t₀)).symm y) - y := by
      intro y
      rw [hhomeo, hsymm0, Homeomorph.symm_apply_apply]
    simpa only [hcomp] using (hδ (revTime t) hdt).dist_le_mul y₁ y₂

/-- Evaluation of `SlicePLAmbientIsotopy.symm` at `p = (t, y)`. -/
@[grind =]
theorem symm_apply [FiniteDimensional ℝ V] (Φ : SlicePLAmbientIsotopy V) (p : I × V) :
    Φ.symm p =
      Φ (⟨1 - (p.1 : ℝ), sub_nonneg.mpr p.1.2.2, sub_le_self 1 p.1.2.1⟩,
        Φ.toAmbientIsotopy.finalHomeomorph.symm p.2) := by
  rfl

/-- Final map of `Φ.symm` agrees with `Φ.toAmbientIsotopy.finalHomeomorph.symm`. -/
@[grind =]
theorem symm_final_apply [FiniteDimensional ℝ V] (Φ : SlicePLAmbientIsotopy V) (y : V) :
    Φ.symm.toAmbientIsotopy.final y = Φ.toAmbientIsotopy.finalHomeomorph.symm y :=
  reverseAmbientIsotopy_final Φ.toAmbientIsotopy y

private noncomputable def concatAmbientIsotopy (Φ Ψ : TauCeti.AmbientIsotopy V) :
    TauCeti.AmbientIsotopy V where
  toContinuousMap :=
    { toFun := fun p ↦
        if (p.1 : ℝ) ≤ 1 / 2 then
          Φ.toContinuousMap (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
        else
          Ψ.toContinuousMap (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), Φ.final p.2)
      continuous_toFun := by
        let f₁ : I × V → I × V := fun p ↦
          (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
        let f₂ : I × V → I × V := fun p ↦
          (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), Φ.final p.2)
        have hf₁ : Continuous fun p : I × V ↦ Φ.toContinuousMap (f₁ p) :=
          Φ.toContinuousMap.continuous.comp
            ((continuous_projIcc.comp (continuous_const.mul continuous_subtype_val.fst')).prodMk
              continuous_snd)
        have hf₂ : Continuous fun p : I × V ↦ Ψ.toContinuousMap (f₂ p) :=
          Ψ.toContinuousMap.continuous.comp
            ((continuous_projIcc.comp ((continuous_const.mul
              continuous_subtype_val.fst').sub continuous_const)).prodMk
              (Φ.final.continuous.comp continuous_snd))
        exact Continuous.if_le hf₁ hf₂ (continuous_subtype_val.comp continuous_fst)
          continuous_const fun p hp ↦ by
          have hp1 : (p.1 : ℝ) = 1 / 2 := hp
          have h1 : f₁ p = (1, p.2) := by ext <;> simp [f₁, hp1]
          have h2 : f₂ p = (0, Φ.final p.2) := by ext <;> simp [f₂, hp1]
          change Φ.toContinuousMap (f₁ p) = Ψ.toContinuousMap (f₂ p)
          rw [h1, h2, Ψ.map_zero_left]
          exact (TauCeti.AmbientIsotopy.final_apply Φ p.2).symm }
  isHomeomorph_total' := by
    let f₁ : I × V → I × V := fun p ↦
      (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
    let f₂ : I × V → I × V := fun p ↦
      (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), Φ.final p.2)
    let g₁ : I × V → V := fun p ↦
      Φ.symm.toContinuousMap (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
    let g₂ : I × V → V := fun p ↦
      Φ.finalHomeomorph.symm
        (Ψ.symm.toContinuousMap (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), p.2))
    let fwd : I × V → I × V := fun p ↦
      (p.1, if (p.1 : ℝ) ≤ 1 / 2 then Φ.toContinuousMap (f₁ p) else Ψ.toContinuousMap (f₂ p))
    let bwd : I × V → I × V := fun p ↦
      (p.1, if (p.1 : ℝ) ≤ 1 / 2 then g₁ p else g₂ p)
    have hf₁ : Continuous fun p : I × V ↦ Φ.toContinuousMap (f₁ p) :=
      Φ.toContinuousMap.continuous.comp
        ((continuous_projIcc.comp (continuous_const.mul continuous_subtype_val.fst')).prodMk
          continuous_snd)
    have hf₂ : Continuous fun p : I × V ↦ Ψ.toContinuousMap (f₂ p) :=
      Ψ.toContinuousMap.continuous.comp
        ((continuous_projIcc.comp ((continuous_const.mul
          continuous_subtype_val.fst').sub continuous_const)).prodMk
          (Φ.final.continuous.comp continuous_snd))
    have hg₁ : Continuous g₁ :=
      Φ.symm.toContinuousMap.continuous.comp
        ((continuous_projIcc.comp (continuous_const.mul continuous_subtype_val.fst')).prodMk
          continuous_snd)
    have hg₂ : Continuous g₂ :=
      Φ.finalHomeomorph.symm.continuous.comp (Ψ.symm.toContinuousMap.continuous.comp
        ((continuous_projIcc.comp ((continuous_const.mul
          continuous_subtype_val.fst').sub continuous_const)).prodMk continuous_snd))
    have hcont_fwd : Continuous fwd :=
      continuous_fst.prodMk (Continuous.if_le hf₁ hf₂ (continuous_subtype_val.comp continuous_fst)
        continuous_const fun p hp ↦ by
        have hp1 : (p.1 : ℝ) = 1 / 2 := hp
        have h1 : f₁ p = (1, p.2) := by ext <;> simp [f₁, hp1]
        have h2 : f₂ p = (0, Φ.final p.2) := by ext <;> simp [f₂, hp1]
        change Φ.toContinuousMap (f₁ p) = Ψ.toContinuousMap (f₂ p)
        rw [h1, h2, Ψ.map_zero_left]
        exact (TauCeti.AmbientIsotopy.final_apply Φ p.2).symm)
    have hcont_bwd : Continuous bwd :=
      continuous_fst.prodMk (Continuous.if_le hg₁ hg₂ (continuous_subtype_val.comp continuous_fst)
        continuous_const fun p hp ↦ by
        have hp1 : (p.1 : ℝ) = 1 / 2 := hp
        have h1 : Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)) = (1 : I) := by ext; simp [hp1]
        have h2 : Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1) = (0 : I) := by ext; simp [hp1]
        simp only [g₁, g₂, h1, h2, Ψ.symm.map_zero_left]
        apply Φ.finalHomeomorph.injective
        rw [Homeomorph.apply_symm_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply]
        exact Φ.apply_symm_apply_slice 1 p.2)
    let H : (I × V) ≃ₜ (I × V) :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun ⟨t, x⟩ ↦ by
          ext
          · rfl
          · dsimp [fwd, bwd]
            split_ifs with h
            · exact Φ.symm_apply_apply_slice _ x
            · dsimp [g₂, f₂]
              rw [Ψ.symm_apply_apply_slice]
              rw [← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
              exact Φ.finalHomeomorph.symm_apply_apply x
        right_inv := fun ⟨t, y⟩ ↦ by
          ext
          · rfl
          · dsimp [fwd, bwd]
            split_ifs with h
            · exact Φ.apply_symm_apply_slice _ y
            · dsimp [f₂, g₂]
              have hfin : Φ.final (Φ.finalHomeomorph.symm
                  (Ψ.symm.toContinuousMap
                    (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), y))) =
                  Ψ.symm.toContinuousMap
                    (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1), y) := by
                rw [← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
                exact Φ.finalHomeomorph.apply_symm_apply _
              rw [hfin, Ψ.apply_symm_apply_slice]
        continuous_toFun := hcont_fwd
        continuous_invFun := hcont_bwd }
    exact Homeomorph.isHomeomorph H
  map_zero_left' x := by
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = x
    have h0 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    split_ifs
    have h0' : Set.projIcc 0 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by ext; simp
    rw [h0', Φ.map_zero_left]

omit [NormedSpace ℝ V] in
private lemma concatAmbientIsotopy_homeomorph (Φ Ψ : TauCeti.AmbientIsotopy V) (s : I) (x : V) :
    (concatAmbientIsotopy Φ Ψ).homeomorph s x =
      if (s : ℝ) ≤ 1 / 2 then
        Φ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ))) x
      else
        Ψ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1)) (Φ.final x) := by
  rw [TauCeti.AmbientIsotopy.homeomorph_apply]
  change (if (s : ℝ) ≤ 1 / 2 then _ else _) = _
  split_ifs <;> simp only [TauCeti.AmbientIsotopy.homeomorph_apply]

omit [NormedSpace ℝ V] in
private lemma concatAmbientIsotopy_homeomorph_symm (Φ Ψ : TauCeti.AmbientIsotopy V)
    (s : I) (y : V) :
    ((concatAmbientIsotopy Φ Ψ).homeomorph s).symm y =
      if (s : ℝ) ≤ 1 / 2 then
        (Φ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)))).symm y
      else
        Φ.finalHomeomorph.symm
          ((Ψ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1))).symm y) := by
  apply ((concatAmbientIsotopy Φ Ψ).homeomorph s).injective
  rw [Homeomorph.apply_symm_apply, concatAmbientIsotopy_homeomorph]
  split_ifs with hs
  · exact ((Φ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)))).apply_symm_apply y).symm
  · have hfin : Φ.final (Φ.finalHomeomorph.symm
        ((Ψ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1))).symm y)) =
        (Ψ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1))).symm y := by
      rw [← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
      exact Φ.finalHomeomorph.apply_symm_apply _
    rw [hfin]
    exact ((Ψ.homeomorph (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1))).apply_symm_apply y).symm

omit [NormedSpace ℝ V] in
private lemma concatAmbientIsotopy_final (Φ Ψ : TauCeti.AmbientIsotopy V) :
    (concatAmbientIsotopy Φ Ψ).final = Ψ.final.comp Φ.final := by
  ext x
  rw [ContinuousMap.comp_apply, TauCeti.AmbientIsotopy.final_apply,
    TauCeti.AmbientIsotopy.final_apply]
  change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = Ψ.toContinuousMap (1, Φ.final x)
  have hnot : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
  split_ifs
  congr 1
  ext <;> [norm_num; rfl]

/-- Time-concatenation composition of two `SlicePLAmbientIsotopy`s on `[0, 1/2]` and `[1/2, 1]`. -/
noncomputable def trans (Φ Ψ : SlicePLAmbientIsotopy V) : SlicePLAmbientIsotopy V where
  toAmbientIsotopy := concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy
  isPLOn_slice t := by
    by_cases h : (t : ℝ) ≤ 1 / 2
    · let t' : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
      refine (Φ.isPLOn_slice t').congr fun x _ ↦ ?_
      rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = Φ.toAmbientIsotopy.toContinuousMap (t', x)
      split_ifs
      rfl
    · let t' : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
      have h1 : IsPLOn (Φ.toAmbientIsotopy.homeomorph 1) univ := Φ.isPLOn_slice 1
      have h2 : IsPLOn (Ψ.toAmbientIsotopy.homeomorph t') univ := Ψ.isPLOn_slice t'
      refine (h2.comp h1 (subset_univ _)).congr fun x _ ↦ ?_
      rw [TauCeti.AmbientIsotopy.homeomorph_apply]
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) =
        (Ψ.toAmbientIsotopy.homeomorph t') ((Φ.toAmbientIsotopy.homeomorph 1) x)
      split_ifs
      rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.homeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply]
  hasCompactSupport := by
    rcases Φ.hasCompactSupport with ⟨K₁, hK₁, hout₁⟩
    rcases Ψ.hasCompactSupport with ⟨K₂, hK₂, hout₂⟩
    refine ⟨K₁ ∪ K₂, hK₁.union hK₂, fun t x hx ↦ ?_⟩
    rw [mem_union, not_or] at hx
    simp only [concatAmbientIsotopy, ContinuousMap.coe_mk]
    split_ifs with h
    · exact hout₁ _ x hx.1
    · rw [TauCeti.AmbientIsotopy.final_apply, hout₁ 1 x hx.1, hout₂ _ x hx.2]
  incrementalLip t₀ ε hε := by
    have hproj1 : ∀ (s : I), (s : ℝ) ≤ 1 / 2 →
        (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) := fun s hs ↦ by
      have hs' : 2 * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [s.2.1], by linarith⟩
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs')
    have hproj2 : ∀ (s : I), ¬ (s : ℝ) ≤ 1 / 2 →
        (Set.projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1) : ℝ) = 2 * (s : ℝ) - 1 := fun s hs ↦ by
      have hs' : 2 * (s : ℝ) - 1 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [not_le.mp hs], by linarith [s.2.2]⟩
      exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hs')
    rcases lt_trichotomy (t₀ : ℝ) (1 / 2) with ht₀ | ht₀ | ht₀
    · let t₀' : I := Set.projIcc 0 1 zero_le_one (2 * (t₀ : ℝ))
      rcases Φ.incrementalLip t₀' ε hε with ⟨δ₁, hδ₁pos, hδ₁⟩
      refine ⟨min ((1 / 2 - (t₀ : ℝ)) / 2) (δ₁ / 2), lt_min (by linarith) (by linarith),
        fun t ht ↦ ?_⟩
      have ht_half : (t : ℝ) ≤ 1 / 2 := by
        have h1 : dist (t : ℝ) (t₀ : ℝ) < (1 / 2 - (t₀ : ℝ)) / 2 :=
          lt_of_lt_of_le (by simpa [Subtype.dist_eq] using ht) (min_le_left _ _)
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      let t' : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
      have hdt' : dist t' t₀' < δ₁ := by
        have h1 : dist (t : ℝ) (t₀ : ℝ) < δ₁ / 2 :=
          lt_of_lt_of_le (by simpa [Subtype.dist_eq] using ht) (min_le_right _ _)
        rw [Real.dist_eq] at h1
        rw [Subtype.dist_eq, Real.dist_eq, hproj1 t ht_half, hproj1 t₀ (le_of_lt ht₀), ← mul_sub,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      have heq : ∀ y,
          (concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t
            (((concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t₀).symm y) -
            y =
          Φ.toAmbientIsotopy.homeomorph t' ((Φ.toAmbientIsotopy.homeomorph t₀').symm y) - y := by
        intro y
        rw [concatAmbientIsotopy_homeomorph, concatAmbientIsotopy_homeomorph_symm]
        have ht₀_le : (t₀ : ℝ) ≤ 1 / 2 := le_of_lt ht₀
        split_ifs
        rfl
      simpa only [heq] using (hδ₁ t' hdt').dist_le_mul y₁ y₂
    · have h0 : Set.projIcc 0 1 zero_le_one (2 * (t₀ : ℝ) - 1) = (0 : I) := by ext; simp [ht₀]
      have h1 : Set.projIcc 0 1 zero_le_one (2 * (t₀ : ℝ)) = (1 : I) := by ext; simp [ht₀]
      rcases Φ.incrementalLip 1 ε hε with ⟨δ₁, hδ₁pos, hδ₁⟩
      rcases Ψ.incrementalLip 0 ε hε with ⟨δ₂, hδ₂pos, hδ₂⟩
      refine ⟨min (δ₁ / 2) (δ₂ / 2), lt_min (by linarith) (by linarith), fun t ht ↦ ?_⟩
      by_cases ht_half : (t : ℝ) ≤ 1 / 2
      · let t' : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))
        have hdt' : dist t' 1 < δ₁ := by
          have h1' : dist (t : ℝ) (t₀ : ℝ) < δ₁ / 2 :=
            lt_of_lt_of_le (by simpa [Subtype.dist_eq] using ht) (min_le_left _ _)
          rw [Real.dist_eq] at h1'
          rw [Subtype.dist_eq, Real.dist_eq, hproj1 t ht_half]
          change |2 * (t : ℝ) - 1| < δ₁
          rw [show (1 : ℝ) = 2 * (t₀ : ℝ) by linarith, ← mul_sub, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
        have heq : ∀ y,
            (concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t
              (((concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t₀).symm
                y) - y =
            Φ.toAmbientIsotopy.homeomorph t' ((Φ.toAmbientIsotopy.homeomorph 1).symm y) - y := by
          intro y
          rw [concatAmbientIsotopy_homeomorph, concatAmbientIsotopy_homeomorph_symm]
          have ht₀_le : (t₀ : ℝ) ≤ 1 / 2 := le_of_eq ht₀
          split_ifs
          rw [h1]
        simpa only [heq] using (hδ₁ t' hdt').dist_le_mul y₁ y₂
      · let t' : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
        have hdt' : dist t' 0 < δ₂ := by
          have h2' : dist (t : ℝ) (t₀ : ℝ) < δ₂ / 2 :=
            lt_of_lt_of_le (by simpa [Subtype.dist_eq] using ht) (min_le_right _ _)
          rw [Real.dist_eq] at h2'
          rw [Subtype.dist_eq, Real.dist_eq, hproj2 t ht_half]
          change |2 * (t : ℝ) - 1 - 0| < δ₂
          rw [show (1 : ℝ) = 2 * (t₀ : ℝ) by linarith, sub_zero, ← mul_sub, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
        have heq : ∀ y,
            (concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t
              (((concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t₀).symm
                y) - y =
            Ψ.toAmbientIsotopy.homeomorph t' ((Ψ.toAmbientIsotopy.homeomorph 0).symm y) - y := by
          intro y
          rw [concatAmbientIsotopy_homeomorph, concatAmbientIsotopy_homeomorph_symm]
          have ht₀_le : (t₀ : ℝ) ≤ 1 / 2 := le_of_eq ht₀
          split_ifs
          rw [h1]
          have hsymm : (Φ.toAmbientIsotopy.homeomorph 1).symm y =
              Φ.toAmbientIsotopy.finalHomeomorph.symm y := by
            apply (Φ.toAmbientIsotopy.homeomorph 1).injective
            rw [Homeomorph.apply_symm_apply, TauCeti.AmbientIsotopy.homeomorph_apply,
              ← TauCeti.AmbientIsotopy.final_apply,
              ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, Homeomorph.apply_symm_apply]
          rw [hsymm]
          have hzero : (Ψ.toAmbientIsotopy.homeomorph 0).symm y = y := by
            apply (Ψ.toAmbientIsotopy.homeomorph 0).symm_apply_eq.mpr
            rw [TauCeti.AmbientIsotopy.homeomorph_apply]
            exact (Ψ.toAmbientIsotopy.map_zero_left y).symm
          have hfin' : Φ.toAmbientIsotopy.final (Φ.toAmbientIsotopy.finalHomeomorph.symm y) =
            y := by
            rw [← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
            exact Φ.toAmbientIsotopy.finalHomeomorph.apply_symm_apply _
          rw [hzero, hfin']
        simpa only [heq] using (hδ₂ t' hdt').dist_le_mul y₁ y₂
    · let t₀' : I := Set.projIcc 0 1 zero_le_one (2 * (t₀ : ℝ) - 1)
      rcases Ψ.incrementalLip t₀' ε hε with ⟨δ₂, hδ₂pos, hδ₂⟩
      refine ⟨min (((t₀ : ℝ) - 1 / 2) / 2) (δ₂ / 2), lt_min (by linarith) (by linarith),
        fun t ht ↦ ?_⟩
      have ht_half : ¬ (t : ℝ) ≤ 1 / 2 := by
        have h1 : dist (t : ℝ) (t₀ : ℝ) < ((t₀ : ℝ) - 1 / 2) / 2 :=
          lt_of_lt_of_le (by simpa [Subtype.dist_eq] using ht) (min_le_left _ _)
        rw [Real.dist_eq, abs_lt] at h1
        linarith
      let t' : I := Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
      have hdt' : dist t' t₀' < δ₂ := by
        have h1 : dist (t : ℝ) (t₀ : ℝ) < δ₂ / 2 :=
          lt_of_lt_of_le (by simpa [Subtype.dist_eq] using ht) (min_le_right _ _)
        rw [Real.dist_eq] at h1
        rw [Subtype.dist_eq, Real.dist_eq, hproj2 t ht_half, hproj2 t₀ (not_le.mpr ht₀)]
        rw [show (2 * (t : ℝ) - 1) - (2 * (t₀ : ℝ) - 1) = 2 * ((t : ℝ) - (t₀ : ℝ)) by ring,
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
      have heq : ∀ y,
          (concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t
            (((concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).homeomorph t₀).symm y) -
            y =
          Ψ.toAmbientIsotopy.homeomorph t' ((Ψ.toAmbientIsotopy.homeomorph t₀').symm y) - y := by
        intro y
        rw [concatAmbientIsotopy_homeomorph, concatAmbientIsotopy_homeomorph_symm]
        have ht₀_not : ¬ (t₀ : ℝ) ≤ 1 / 2 := not_le.mpr ht₀
        split_ifs
        have hfin : Φ.toAmbientIsotopy.final (Φ.toAmbientIsotopy.finalHomeomorph.symm
            ((Ψ.toAmbientIsotopy.homeomorph t₀').symm y)) =
            (Ψ.toAmbientIsotopy.homeomorph t₀').symm y := by
          rw [← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
          exact Φ.toAmbientIsotopy.finalHomeomorph.apply_symm_apply _
        rw [hfin]
      simpa only [heq] using (hδ₂ t' hdt').dist_le_mul y₁ y₂

/-- Evaluation of `SlicePLAmbientIsotopy.trans` at `p = (t, x)`. -/
@[grind =]
theorem trans_apply (Φ Ψ : SlicePLAmbientIsotopy V) (p : I × V) :
    (Φ.trans Ψ) p =
      if (p.1 : ℝ) ≤ 1 / 2 then
        Φ (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ)), p.2)
      else
        Ψ (Set.projIcc 0 1 zero_le_one (2 * (p.1 : ℝ) - 1), Φ.toAmbientIsotopy.final p.2) := by
  rfl

/-- Final homeomorphism of `Φ.trans Ψ` equals `Ψ.final ∘ Φ.final`. -/
@[grind =]
theorem trans_final_apply (Φ Ψ : SlicePLAmbientIsotopy V) (x : V) :
    (Φ.trans Ψ).toAmbientIsotopy.final x =
      Ψ.toAmbientIsotopy.final (Φ.toAmbientIsotopy.final x) := by
  change (concatAmbientIsotopy Φ.toAmbientIsotopy Ψ.toAmbientIsotopy).final x = _
  rw [concatAmbientIsotopy_final]
  rfl

/-- Every slicewise PL ambient isotopy factors at `t = 1` into a finite composition of
`SmallStepPLHomeo`s. -/
theorem exists_smallStepPLHomeo_chain [FiniteDimensional ℝ V] (Φ : SlicePLAmbientIsotopy V) :
    ∃ gs : List (SmallStepPLHomeo V),
      (gs.foldl (fun acc (g : SmallStepPLHomeo V) ↦ g.toFun ∘ acc) id) =
        Φ.toAmbientIsotopy.final := by
  classical
  let ε₀ : ℝ≥0 := ⟨1 / 6, by norm_num⟩
  have hε₀ : (0 : ℝ≥0) < ε₀ := by change (0 : ℝ) < 1 / 6; norm_num
  have hcov : ∀ t₀ : I, ∃ δ > 0, ∀ t : I, dist t t₀ < δ →
      LipschitzWith ε₀ (fun y ↦
        Φ.toAmbientIsotopy.homeomorph t ((Φ.toAmbientIsotopy.homeomorph t₀).symm y) - y) :=
    fun t₀ ↦ Φ.incrementalLip t₀ ε₀ hε₀
  choose δ hδpos hδspec using hcov
  have hopen : (univ : Set I) ⊆ ⋃ t₀ : I, ball t₀ (δ t₀) := fun t _ ↦
    mem_iUnion.mpr ⟨t, mem_ball_self (hδpos t)⟩
  rcases lebesgue_number_lemma_of_metric (isCompact_univ (X := I))
      (fun t₀ ↦ isOpen_ball) hopen with ⟨r, hrpos, hrspec⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hrpos
  let tPt : ℕ → I := fun k ↦
    ⟨min ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) 1, by positivity, min_le_right _ _⟩
  have ht0 : tPt 0 = 0 := by ext; simp [tPt]
  have htN : tPt (N + 1) = 1 := by
    ext
    dsimp [tPt]
    push_cast
    rw [div_self (by positivity), min_self]
  rcases Φ.hasCompactSupport with ⟨K, hK, hout⟩
  have hstep : ∀ k : ℕ, ∃ g : SmallStepPLHomeo V,
      g.toFun = fun y ↦
        Φ.toAmbientIsotopy.homeomorph (tPt (k + 1))
          ((Φ.toAmbientIsotopy.homeomorph (tPt k)).symm y) := by
    intro k
    have hdist : dist (tPt (k + 1)) (tPt k) < r := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hposN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hmono : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) := by
        gcongr; simp
      have hle : |((tPt (k + 1) : ℝ) - (tPt k : ℝ))| ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
        dsimp [tPt]
        have hm : min ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) 1 ≤
            min (((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) 1 := min_le_min_right 1 hmono
        rw [abs_of_nonneg (sub_nonneg.mpr hm)]
        by_cases hA : ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 <;>
          by_cases hB : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1
        · rw [min_eq_left hA, min_eq_left hB, ← sub_div]
          push_cast; ring_nf; exact le_rfl
        · exfalso; exact hB (hmono.trans hA)
        · rw [min_eq_right (le_of_not_ge hA), min_eq_left hB]
          have : 1 - (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤
              ((k + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) - (k : ℝ) / ((N + 1 : ℕ) : ℝ) := by
            linarith [not_le.mp hA]
          refine this.trans_eq ?_
          rw [← sub_div]; push_cast; ring
        · rw [min_eq_right (le_of_not_ge hA), min_eq_right (le_of_not_ge hB), sub_self]
          positivity
      have hN' : 1 / (((N + 1 : ℕ) : ℝ)) < r := by push_cast; exact hN
      exact hle.trans_lt hN'
    rcases hrspec (tPt k) (mem_univ _) with ⟨t₀, ht₀⟩
    have hk0 : tPt k ∈ ball t₀ (δ t₀) := ht₀ (mem_ball_self hrpos)
    have hk1 : tPt (k + 1) ∈ ball t₀ (δ t₀) := ht₀ (mem_ball.mpr hdist)
    have hL0 := hδspec t₀ (tPt k) (mem_ball.mp hk0)
    have hL1 := hδspec t₀ (tPt (k + 1)) (mem_ball.mp hk1)
    let gFun : V → V := fun y ↦
      Φ.toAmbientIsotopy.homeomorph (tPt (k + 1)) ((Φ.toAmbientIsotopy.homeomorph (tPt k)).symm y)
    have hPL_inv : IsPLOn ((Φ.toAmbientIsotopy.homeomorph (tPt k)).symm) univ := by
      refine isPLOn_homeomorph_symm_of_hasCompactSupport _ (Φ.isPLOn_slice (tPt k)) hK ?_
      intro x hx
      rw [TauCeti.AmbientIsotopy.homeomorph_apply]
      exact hout (tPt k) x hx
    let c25 : ℝ≥0 := ⟨2 / 5, by norm_num⟩
    refine ⟨{
      toFun := gFun
      isPLOn_toFun := (Φ.isPLOn_slice (tPt (k + 1))).comp hPL_inv (subset_univ _)
      hasCompactSupport := by
        refine ⟨K, hK, fun y hy ↦ ?_⟩
        have hfix0 : (Φ.toAmbientIsotopy.homeomorph (tPt k)).symm y = y :=
          (Φ.toAmbientIsotopy.homeomorph (tPt k)).symm_apply_eq.mpr
            (by rw [TauCeti.AmbientIsotopy.homeomorph_apply]; exact (hout (tPt k) y hy).symm)
        dsimp [gFun]
        rw [hfix0, TauCeti.AmbientIsotopy.homeomorph_apply]
        exact hout (tPt (k + 1)) y hy
      lipBound := c25
      lipBound_lt_one := by change (2 / 5 : ℝ) < 1; norm_num
      lipschitzWith_sub := by
        refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
        simp only [dist_eq_norm]
        change ‖gFun y₁ - y₁ - (gFun y₂ - y₂)‖ ≤ (2 / 5 : ℝ) * ‖y₁ - y₂‖
        let f₀ : V → V := fun z ↦
          Φ.toAmbientIsotopy.homeomorph (tPt k) ((Φ.toAmbientIsotopy.homeomorph t₀).symm z)
        let f₁ : V → V := fun z ↦
          Φ.toAmbientIsotopy.homeomorph (tPt (k + 1)) ((Φ.toAmbientIsotopy.homeomorph t₀).symm z)
        set x₁ := Φ.toAmbientIsotopy.homeomorph t₀ ((Φ.toAmbientIsotopy.homeomorph (tPt k)).symm y₁)
        set x₂ := Φ.toAmbientIsotopy.homeomorph t₀ ((Φ.toAmbientIsotopy.homeomorph (tPt k)).symm y₂)
        have hf0x1 : f₀ x₁ = y₁ := by
          dsimp [f₀, x₁]
          simp only [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
        have hf0x2 : f₀ x₂ = y₂ := by
          dsimp [f₀, x₂]
          simp only [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
        have hf1x1 : f₁ x₁ = gFun y₁ := by
          dsimp [f₁, gFun, x₁]
          simp only [Homeomorph.symm_apply_apply]
        have hf1x2 : f₁ x₂ = gFun y₂ := by
          dsimp [f₁, gFun, x₂]
          simp only [Homeomorph.symm_apply_apply]
        have h0 : ‖(f₀ x₁ - x₁) - (f₀ x₂ - x₂)‖ ≤ (1 / 6 : ℝ) * ‖x₁ - x₂‖ := hL0.norm_sub_le x₁ x₂
        have h1 : ‖(f₁ x₁ - x₁) - (f₁ x₂ - x₂)‖ ≤ (1 / 6 : ℝ) * ‖x₁ - x₂‖ := hL1.norm_sub_le x₁ x₂
        have htri : ‖x₁ - x₂‖ ≤ ‖y₁ - y₂‖ + ‖(f₀ x₁ - x₁) - (f₀ x₂ - x₂)‖ := by
          have heq : x₁ - x₂ = (y₁ - y₂) - ((f₀ x₁ - x₁) - (f₀ x₂ - x₂)) := by
            rw [← hf0x1, ← hf0x2]; abel
          calc ‖x₁ - x₂‖ = ‖(y₁ - y₂) - ((f₀ x₁ - x₁) - (f₀ x₂ - x₂))‖ := by rw [heq]
            _ ≤ ‖y₁ - y₂‖ + ‖(f₀ x₁ - x₁) - (f₀ x₂ - x₂)‖ := norm_sub_le _ _
        have hxbd : ‖x₁ - x₂‖ ≤ (6 / 5 : ℝ) * ‖y₁ - y₂‖ := by linarith
        have hgd : (gFun y₁ - y₁) - (gFun y₂ - y₂) =
            ((f₁ x₁ - x₁) - (f₁ x₂ - x₂)) - ((f₀ x₁ - x₁) - (f₀ x₂ - x₂)) := by
          rw [← hf1x1, ← hf1x2, ← hf0x1, ← hf0x2]; abel
        calc ‖(gFun y₁ - y₁) - (gFun y₂ - y₂)‖
            ≤ ‖(f₁ x₁ - x₁) - (f₁ x₂ - x₂)‖ + ‖(f₀ x₁ - x₁) - (f₀ x₂ - x₂)‖ := by
              rw [hgd]; exact norm_sub_le _ _
          _ ≤ (1 / 3 : ℝ) * ‖x₁ - x₂‖ := by linarith
          _ ≤ (1 / 3 : ℝ) * ((6 / 5 : ℝ) * ‖y₁ - y₂‖) := by gcongr
          _ = (2 / 5 : ℝ) * ‖y₁ - y₂‖ := by ring }, rfl⟩
  choose g hg using hstep
  refine ⟨(List.range (N + 1)).map g, ?_⟩
  have hind : ∀ m : ℕ, (((List.range m).map g).foldl
      (fun acc (h : SmallStepPLHomeo V) ↦ h.toFun ∘ acc) id) =
      Φ.toAmbientIsotopy.homeomorph (tPt m) := by
    intro m
    induction m with
    | zero =>
      ext x
      simp [ht0, TauCeti.AmbientIsotopy.homeomorph_apply]
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
      rw [ih, hg m]
      ext x
      simp only [Function.comp_apply, TauCeti.AmbientIsotopy.homeomorph_apply]
      rw [← TauCeti.AmbientIsotopy.homeomorph_apply Φ.toAmbientIsotopy (tPt m) x,
        Homeomorph.symm_apply_apply]
  rw [hind (N + 1), htN]
  ext x
  rw [TauCeti.AmbientIsotopy.homeomorph_apply, TauCeti.AmbientIsotopy.final_apply]

end SlicePLAmbientIsotopy

end SmallStepAndSlicePL

end PaperLib.KnotTheory
